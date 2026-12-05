module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel B. Hopkins, Anqi Li,
   "Adversarially-Robust Inference on Trees via Belief Propagation", arXiv:2404.00768 (v1),
   https://arxiv.org/abs/2404.00768v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00768.LargeEps

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Set.Card
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Misspecified Inference Corollary for Belief Propagation

Formalization of Corollary 1.6 (`\label{cor:intro-misspecification}`, `main.tex:417-420`,
deferred proof `main.tex:1957-1988`) of `arXiv:2404.00768v1`, proved under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2404_00768.probTvDist_bool_eq`: normalized TV distance on `Bool` probability
  measures equals `|P.real {true} - Q.real {true}|`.
* `Papers.arxiv_2404_00768.complementMask`, `Papers.arxiv_2404_00768.maskAdvTvError`:
  complement corruption mask of a subset `S` and worst-case expected TV error under a fixed mask.
* `Papers.arxiv_2404_00768.solvesMisspecifiedInference_of_maskAdvTvError_le`: convexity
  reduction from fixed-mask semirandom adversarial TV error to `SolvesMisspecifiedInference`.
* `Papers.arxiv_2404_00768.integral_maskAdvTvError_bpBelief`,
  `Papers.arxiv_2404_00768.toReal_coinFlipPMF_le_one_sub_pow`,
  `Papers.arxiv_2404_00768.exists_misspecified_family_of_expectedAdvMax_le`: Fubini, Markov,
  and point-mass lower bound yielding an exponentially large misspecification family `S_fam`.
* `Papers.arxiv_2404_00768.cor_intro_misspecification_of_semirandom`,
  `Papers.arxiv_2404_00768.cor_intro_misspecification`: main misspecified inference corollary.

## Source correspondence
* `\label{cor:intro-misspecification}` (`main.tex:417-420`, proof `1957-1988`):
  `cor_intro_misspecification_of_semirandom`, `cor_intro_misspecification`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2404_00768

open ProbabilityTheory MeasureTheory
open scoped BigOperators ENNReal NNReal

/-! ### 1. Total variation distance on `Bool` probability measures -/

/-- Normalized total variation distance between two probability measures on `Bool` equals
`|P.real {true} - Q.real {true}|`. -/
theorem probTvDist_bool_eq (P Q : Measure Bool) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    probTvDist P Q = |P.real {true} - Q.real {true}| := by
  have huniv (M : Measure Bool) [IsProbabilityMeasure M] : M.real Set.univ = 1 := by
    rw [Measure.real, measure_univ, ENNReal.toReal_one]
  have hfalse (M : Measure Bool) [IsProbabilityMeasure M] :
      M.real {false} = 1 - M.real {true} := by
    have hunion : ({true} : Set Bool) ∪ {false} = Set.univ := by
      ext b; cases b <;> simp
    have hdisj : Disjoint ({true} : Set Bool) {false} := by simp
    have hadd := measureReal_union hdisj (measurableSet_singleton false) (μ := M)
    rw [hunion, huniv M] at hadd
    linarith
  have hsing_false : |P.real {false} - Q.real {false}| = |P.real {true} - Q.real {true}| := by
    rw [hfalse P, hfalse Q,
      show (1 - P.real {true}) - (1 - Q.real {true}) = -(P.real {true} - Q.real {true}) by ring,
      abs_neg]
  have hub (B : Set Bool) :
      (⨆ (_ : MeasurableSet B), |P.real B - Q.real B|) ≤ |P.real {true} - Q.real {true}| := by
    rw [ciSup_pos (MeasurableSet.of_discrete (s := B))]
    by_cases ht : true ∈ B <;> by_cases hf : false ∈ B
    · rw [show B = Set.univ by ext b; cases b <;> simp [ht, hf],
        huniv P, huniv Q, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [show B = {true} by ext b; cases b <;> simp [ht, hf]]
    · rw [show B = {false} by ext b; cases b <;> simp [ht, hf], hsing_false]
    · rw [show B = ∅ by ext b; cases b <;> simp [ht, hf],
        measureReal_empty, measureReal_empty, sub_self, abs_zero]
      exact abs_nonneg _
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine le_antisymm (ciSup_le hub) ?_
  refine le_trans (le_of_eq ?_) (le_ciSup ⟨|P.real {true} - Q.real {true}|, by
    rintro _ ⟨B, rfl⟩; exact hub B⟩ {true})
  rw [ciSup_pos (measurableSet_singleton true)]

/-! ### 2. Fixed-mask adversarial error implies `SolvesMisspecifiedInference` -/

/-- Corruption mask supported on the complement of `S`: `true` outside `S` (corruptible),
`false` on `S` (preserved). -/
noncomputable def complementMask {d t : ℕ} (S : Set (Fin t → Fin d)) : LeafVec d t := by
  classical exact fun v ↦ decide (v ∉ S)

@[simp] theorem complementMask_eq_false_iff {d t : ℕ} (S : Set (Fin t → Fin d))
    (v : Fin t → Fin d) : complementMask S v = false ↔ v ∈ S := by
  classical simp [complementMask]

@[simp] theorem complementMask_eq_true_iff {d t : ℕ} (S : Set (Fin t → Fin d))
    (v : Fin t → Fin d) : complementMask S v = true ↔ v ∉ S := by
  classical simp [complementMask]

/-- Recovering a leaf mask from its set of uncorrupted (`false`) sites. -/
theorem complementMask_setOf_eq_false {d t : ℕ} (x : LeafVec d t) :
    complementMask {v : Fin t → Fin d | x v = false} = x := by
  funext v
  cases hx : x v
  · exact (complementMask_eq_false_iff _ _).mpr hx
  · exact (complementMask_eq_true_iff _ _).mpr (by simp [hx])

/-- Worst-case expected TV error of `ALG` against a fixed corruption mask `x : LeafVec d t`
(sites with `x v = true` may be arbitrarily corrupted; sites with `x v = false` are unchanged). -/
noncomputable def maskAdvTvError (d t : ℕ) (ε : ℝ) (ALG : LeafVec d t → Measure Bool)
    (x : LeafVec d t) : ℝ :=
  ∫ p, advMax (fun σ_L' ↦ probTvDist (posteriorRootGivenLeaves (Fin d) ε t p.2) (ALG σ_L'))
    p.2 x ∂(rootLeafBroadcastMeasure (Fin d) ε t)

theorem maskAdvTvError_def (d t : ℕ) (ε : ℝ) (ALG : LeafVec d t → Measure Bool)
    (x : LeafVec d t) :
    maskAdvTvError d t ε ALG x =
      ∫ p, advMax (fun σ_L' ↦ probTvDist (posteriorRootGivenLeaves (Fin d) ε t p.2) (ALG σ_L'))
        p.2 x ∂(rootLeafBroadcastMeasure (Fin d) ε t) := by rfl

private lemma isProbabilityMeasure_map_fst {α : Type*} [MeasurableSpace α]
    (ν : Measure (Bool × α)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ν.map Prod.fst) :=
  ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma measureReal_coe_finset {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] (s : Finset α) :
    ν.real (s : Set α) = ∑ x ∈ s, ν.real {x} := by
  have h : (s : Set α) = ⋃ x ∈ s, ({x} : Set α) := by ext y; simp
  rw [h, measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun _ _ ↦ MeasurableSet.of_discrete)]

private lemma cond_map_fst_real_true_mul {α : Type*} [MeasurableSpace α]
    (μ : Measure (Bool × α)) [IsFiniteMeasure μ] {E : Set (Bool × α)}
    (hE_meas : MeasurableSet E) :
    μ.real E * ((μ[|E]).map Prod.fst).real {true} = μ.real (E ∩ Prod.fst ⁻¹' {true}) := by
  by_cases hE : μ E = 0
  · have hsub : μ (E ∩ Prod.fst ⁻¹' {true}) = 0 :=
      measure_mono_null Set.inter_subset_left hE
    simp [Measure.real, hE, hsub]
  · have hE_pos : 0 < μ.real E := ENNReal.toReal_pos hE (measure_ne_top μ E)
    have hmap : ((μ[|E]).map Prod.fst) {true} = (μ E)⁻¹ * μ (E ∩ Prod.fst ⁻¹' {true}) := by
      rw [Measure.map_apply measurable_fst (measurableSet_singleton true),
        ProbabilityTheory.cond_apply hE_meas]
    have hreal : ((μ[|E]).map Prod.fst).real {true} =
        (μ.real E)⁻¹ * μ.real (E ∩ Prod.fst ⁻¹' {true}) := by
      simp only [Measure.real, hmap, ENNReal.toReal_mul, ENNReal.toReal_inv]
    rw [hreal, mul_inv_cancel_left₀ hE_pos.ne']

private lemma fiber_tv_le_weighted_advMax {d t : ℕ} (ε : ℝ)
    {ALG : LeafVec d t → Measure Bool} (hALG : ∀ σ, IsProbabilityMeasure (ALG σ))
    (S : Set (Fin t → Fin d)) (a : S → Bool)
    (A : Finset (LeafVec d t)) (hA : ∀ σ, σ ∈ A ↔ ∀ v : S, σ v.1 = a v)
    (hFa : rootLeafBroadcastMeasure (Fin d) ε t {q | ∀ v : S, q.2 v.1 = a v} ≠ 0)
    {σ' : LeafVec d t} (hσ' : ∀ v : S, σ' v.1 = a v) :
    let μ := rootLeafBroadcastMeasure (Fin d) ε t
    let F : Set (Bool × LeafVec d t) := {q | ∀ v : S, q.2 v.1 = a v}
    probTvDist (ALG σ') ((μ[|F]).map Prod.fst) ≤
      (μ.real F)⁻¹ * ∑ σ ∈ A, μ.real (Prod.snd ⁻¹' {σ}) *
        advMax (fun τ' ↦ probTvDist (posteriorRootGivenLeaves (Fin d) ε t σ) (ALG τ'))
          σ (complementMask S) := by
  classical
  dsimp only
  set μ := rootLeafBroadcastMeasure (Fin d) ε t
  set F : Set (Bool × LeafVec d t) := {q | ∀ v : S, q.2 v.1 = a v}
  have hA_eq : A = Finset.univ.filter (fun σ ↦ ∀ v : S, σ v.1 = a v) := by
    ext σ; simp [hA]
  have hFa_pos : 0 < μ.real F := ENNReal.toReal_pos hFa (measure_ne_top μ F)
  have hprob_cond : IsProbabilityMeasure (μ[|F]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hFa
  have hprob_Q : IsProbabilityMeasure ((μ[|F]).map Prod.fst) :=
    isProbabilityMeasure_map_fst (μ[|F])
  have hprob_ALG : IsProbabilityMeasure (ALG σ') := hALG σ'
  have hsum_mass : ∑ σ ∈ A, μ.real (Prod.snd ⁻¹' {σ}) = μ.real F := by
    have hF_eq : F = ((Finset.univ.filter (fun p : Bool × LeafVec d t ↦ ∀ v : S, p.2 v.1 = a v) :
        Finset (Bool × LeafVec d t)) : Set (Bool × LeafVec d t)) := by
      ext p; simp [F]
    rw [hF_eq, measureReal_coe_finset]
    have hE_eq (σ : LeafVec d t) :
        μ.real (Prod.snd ⁻¹' {σ}) = μ.real {(true, σ)} + μ.real {(false, σ)} := by
      have hset : (Prod.snd ⁻¹' {σ} : Set (Bool × LeafVec d t)) = {(true, σ)} ∪ {(false, σ)} := by
        ext ⟨b, τ⟩; cases b <;> simp [Prod.ext_iff]
      rw [hset, measureReal_union (by simp) (measurableSet_singleton _)]
    simp_rw [hE_eq, Finset.sum_add_distrib]
    have hsplit : ∑ x ∈ Finset.univ.filter (fun p : Bool × LeafVec d t ↦ ∀ v : S, p.2 v.1 = a v),
        μ.real {x} = ∑ p : Bool × LeafVec d t,
          if ∀ v : S, p.2 v.1 = a v then μ.real {p} else 0 := by
      rw [Finset.sum_filter]
    rw [hsplit, Fintype.sum_prod_type, Fintype.sum_bool]
    have hfilter (b : Bool) :
        ∑ σ : LeafVec d t, (if ∀ v : S, σ v.1 = a v then μ.real {(b, σ)} else 0) =
          ∑ σ ∈ A, μ.real {(b, σ)} := by
      rw [hA_eq, ← Finset.sum_filter]
    rw [hfilter true, hfilter false]
  have hsum_true :
      ∑ σ ∈ A, μ.real (Prod.snd ⁻¹' {σ}) * (posteriorRootGivenLeaves (Fin d) ε t σ).real {true} =
        μ.real F * ((μ[|F]).map Prod.fst).real {true} := by
    rw [cond_map_fst_real_true_mul μ MeasurableSet.of_discrete]
    have hterm (σ : LeafVec d t) :
        μ.real (Prod.snd ⁻¹' {σ}) * (posteriorRootGivenLeaves (Fin d) ε t σ).real {true} =
          μ.real {(true, σ)} := by
      rw [posteriorRootGivenLeaves_def, cond_map_fst_real_true_mul μ MeasurableSet.of_discrete]
      congr 1; ext ⟨b, τ⟩; simp [Prod.ext_iff, and_comm]
    simp_rw [hterm]
    have hFt_eq : F ∩ Prod.fst ⁻¹' {true} =
        ((A.image (fun σ ↦ (true, σ)) : Finset (Bool × LeafVec d t)) :
          Set (Bool × LeafVec d t)) := by
      ext ⟨b, τ⟩; simp [F, hA, Prod.ext_iff, and_comm]
    rw [hFt_eq, measureReal_coe_finset, Finset.sum_image (fun σ₁ _ σ₂ _ h ↦ by cases h; rfl)]
  have hdiff :
      (ALG σ').real {true} - ((μ[|F]).map Prod.fst).real {true} =
        (μ.real F)⁻¹ * ∑ σ ∈ A, μ.real (Prod.snd ⁻¹' {σ}) *
          ((ALG σ').real {true} - (posteriorRootGivenLeaves (Fin d) ε t σ).real {true}) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_mass, hsum_true]
    field_simp [hFa_pos.ne']
  rw [probTvDist_bool_eq (ALG σ') ((μ[|F]).map Prod.fst), hdiff, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hFa_pos.le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hFa_pos.le)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun σ hσ ↦ ?_
  rw [abs_mul, abs_of_nonneg measureReal_nonneg]
  by_cases hE0 : μ (Prod.snd ⁻¹' {σ}) = 0
  · simp [Measure.real, hE0]
  · have hprob_post : IsProbabilityMeasure (posteriorRootGivenLeaves (Fin d) ε t σ) := by
      rw [posteriorRootGivenLeaves_def]
      have : IsProbabilityMeasure (μ[|Prod.snd ⁻¹' {σ}]) :=
        ProbabilityTheory.cond_isProbabilityMeasure hE0
      exact isProbabilityMeasure_map_fst (μ[|Prod.snd ⁻¹' {σ}])
    have hadm : SemirandomAdmissible σ (complementMask S) σ' := by
      rw [semirandomAdmissible_iff]
      intro v hv
      have hvS : v ∈ S := (complementMask_eq_false_iff S v).mp hv
      have hσ_mem : ∀ w : S, σ w.1 = a w := (hA σ).mp hσ
      rw [hσ' ⟨v, hvS⟩, hσ_mem ⟨v, hvS⟩]
    rw [abs_sub_comm, ← probTvDist_bool_eq (posteriorRootGivenLeaves (Fin d) ε t σ) (ALG σ')]
    exact mul_le_mul_of_nonneg_left
      (le_advMax
        (f := fun τ' ↦ probTvDist (posteriorRootGivenLeaves (Fin d) ε t σ) (ALG τ')) hadm)
      measureReal_nonneg

/-- Bounding the fixed-mask worst-case expected TV error on every `S ∈ S_fam` implies `ALG`
solves the `S_fam`-misspecified inference problem with error `δ`. -/
theorem solvesMisspecifiedInference_of_maskAdvTvError_le {d t : ℕ} {ε δ : ℝ}
    {S_fam : Set (Set (Fin t → Fin d))} {ALG : LeafVec d t → Measure Bool}
    (hALG : ∀ σ, IsProbabilityMeasure (ALG σ))
    (h_mask : ∀ S ∈ S_fam, maskAdvTvError d t ε ALG (complementMask S) ≤ δ) :
    SolvesMisspecifiedInference (rootLeafBroadcastMeasure (Fin d) ε t) S_fam ALG δ := by
  classical
  rw [solvesMisspecifiedInference_iff]
  intro S hS μ' hμ' hmarg
  set μ := rootLeafBroadcastMeasure (Fin d) ε t
  set π : Bool × LeafVec d t → (S → Bool) := fun p v ↦ p.2 v.1
  set g : Bool × LeafVec d t → ℝ :=
    fun p ↦ probTvDist (ALG p.2) ((μ[|{q | ∀ v : S, q.2 v.1 = p.2 v.1}]).map Prod.fst)
  set h : LeafVec d t → ℝ :=
    fun σ ↦ advMax (fun τ' ↦ probTvDist (posteriorRootGivenLeaves (Fin d) ε t σ) (ALG τ'))
      σ (complementMask S)
  have hF_marg (a : S → Bool) :
      μ' {q | ∀ v : S, q.2 v.1 = a v} = μ {q | ∀ v : S, q.2 v.1 = a v} := by
    have hpre : {q : Bool × LeafVec d t | ∀ v : S, q.2 v.1 = a v} = π ⁻¹' {a} := by
      ext q; simp [π, funext_iff]
    rw [hpre, ← Measure.map_apply (measurable_of_finite π) (measurableSet_singleton a),
      hmarg, Measure.map_apply (measurable_of_finite π) (measurableSet_singleton a)]
  have hint_μ' : ∫ p, g p ∂μ' = ∑ p : Bool × LeafVec d t, μ'.real {p} * g p := by
    rw [integral_fintype .of_finite]
    simp [smul_eq_mul]
  have hint_μ : maskAdvTvError d t ε ALG (complementMask S) =
      ∑ σ : LeafVec d t, μ.real (Prod.snd ⁻¹' {σ}) * h σ := by
    rw [maskAdvTvError_def, integral_fintype .of_finite]
    simp only [smul_eq_mul]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Fintype.sum_bool, ← add_mul]
    congr 1
    have hset : (Prod.snd ⁻¹' {σ} : Set (Bool × LeafVec d t)) = {(true, σ)} ∪ {(false, σ)} := by
      ext ⟨b, τ⟩; cases b <;> simp [Prod.ext_iff]
    rw [hset, measureReal_union (by simp) (measurableSet_singleton _)]
  rw [hint_μ']
  refine le_trans ?_ (h_mask S hS)
  rw [hint_μ]
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _),
    ← Finset.sum_fiberwise_of_maps_to (g := fun σ : LeafVec d t ↦ fun v : S ↦ σ v.1)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  set F : Set (Bool × LeafVec d t) := {q | ∀ v : S, q.2 v.1 = a v}
  set A : Finset (LeafVec d t) := Finset.univ.filter (fun σ ↦ ∀ v : S, σ v.1 = a v)
  have hA_eq : Finset.univ.filter (fun σ : LeafVec d t ↦ (fun v : S ↦ σ v.1) = a) = A := by
    ext σ; simp [A, funext_iff]
  rw [hA_eq]
  by_cases hFa : μ F = 0
  · have hFa' : μ' F = 0 := by rw [hF_marg a]; exact hFa
    have hlhs : ∑ p ∈ Finset.univ.filter (fun p ↦ π p = a), μ'.real {p} * g p = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hpF : p ∈ F := fun v ↦ congrFun (Finset.mem_filter.mp hp).2 v
      have hp0 : μ' {p} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hpF) hFa'
      simp [Measure.real, hp0]
    have hrhs : ∑ σ ∈ A, μ.real (Prod.snd ⁻¹' {σ}) * h σ = 0 := by
      refine Finset.sum_eq_zero fun σ hσ ↦ ?_
      have hsub : (Prod.snd ⁻¹' {σ} : Set (Bool × LeafVec d t)) ⊆ F := by
        rintro ⟨b, τ⟩ hτ v
        have hτ' : τ = σ := hτ
        rw [hτ']
        exact (Finset.mem_filter.mp hσ).2 v
      have hσ0 : μ (Prod.snd ⁻¹' {σ}) = 0 := measure_mono_null hsub hFa
      simp [Measure.real, hσ0]
    rw [hlhs, hrhs]
  · have hFa_pos : 0 < μ.real F := ENNReal.toReal_pos hFa (measure_ne_top μ F)
    set B : ℝ := (μ.real F)⁻¹ * ∑ σ ∈ A, μ.real (Prod.snd ⁻¹' {σ}) * h σ
    have hpt :
        ∀ p ∈ Finset.univ.filter (fun p ↦ π p = a), μ'.real {p} * g p ≤ μ'.real {p} * B := by
      intro p hp
      have hp_eq : ∀ v : S, p.2 v.1 = a v := fun v ↦ congrFun (Finset.mem_filter.mp hp).2 v
      have hset_eq : {q : Bool × LeafVec d t | ∀ v : S, q.2 v.1 = p.2 v.1} = F := by
        ext q; simp [F, hp_eq]
      refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      dsimp only [g]
      rw [hset_eq]
      exact fiber_tv_le_weighted_advMax ε hALG S a A (fun σ ↦ by simp [A]) hFa hp_eq
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_mul]
    have hsum_μ' : ∑ p ∈ Finset.univ.filter (fun p ↦ π p = a), μ'.real {p} = μ'.real F := by
      rw [← measureReal_coe_finset]
      congr 1; ext p; simp [F, π, funext_iff]
    rw [hsum_μ', show μ'.real F = μ.real F by rw [Measure.real, Measure.real, hF_marg a]]
    dsimp only [B]
    rw [mul_inv_cancel_left₀ hFa_pos.ne']

/-! ### 3. Fubini, Bernoulli Markov, and point-mass cardinality lower bound -/

/-- Expected fixed-mask adversarial TV error of belief propagation over `Ber(ρ)` masks equals
half of `expectedAdvMax` of `|bpBelief ε t σ_L - bpBelief ε t σ_L'|`. -/
theorem integral_maskAdvTvError_bpBelief (d t : ℕ) {ε : ℝ} (hε : ε ∈ Set.Ioo (-1 : ℝ) 1)
    (ρ : ℝ) :
    ∫ x, maskAdvTvError d t ε (fun σ ↦ biasMeasure (bpBelief ε t σ)) x
        ∂(coinFlipMeasure d t ρ) =
      (1 / 2 : ℝ) *
        expectedAdvMax d ε ρ t (fun σ_L σ_L' ↦ |bpBelief ε t σ_L - bpBelief ε t σ_L'|) := by
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨hε.1.le, hε.2.le⟩
  have htv (σ_L σ_L' : LeafVec d t) :
      probTvDist (posteriorRootGivenLeaves (Fin d) ε t σ_L) (biasMeasure (bpBelief ε t σ_L')) =
        (1 / 2 : ℝ) * |bpBelief ε t σ_L - bpBelief ε t σ_L'| := by
    rw [posteriorRootGivenLeaves_eq_biasMeasure (Fin d) hε t σ_L,
      probTvDist_biasMeasure (bpBelief_mem_Icc hε_icc t σ_L) (bpBelief_mem_Icc hε_icc t σ_L')]
    ring
  set h : LeafVec d t → LeafVec d t → ℝ :=
    fun σ_L x ↦ advMax (fun σ_L' ↦ |bpBelief ε t σ_L - bpBelief ε t σ_L'|) σ_L x
  have hmask (x : LeafVec d t) :
      maskAdvTvError d t ε (fun σ ↦ biasMeasure (bpBelief ε t σ)) x =
        (1 / 2 : ℝ) * ∑ p : Bool × LeafVec d t,
          (rootLeafBroadcastPMF (Fin d) ε t p).toReal * h p.2 x := by
    rw [maskAdvTvError_def]
    simp_rw [htv, advMax_const_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [integral_const_mul, rootLeafBroadcastMeasure_def, integral_fintype .of_finite]
    simp [Measure.real, smul_eq_mul, h]
  simp_rw [hmask]
  rw [integral_const_mul, coinFlipMeasure_def, integral_fintype .of_finite,
    expectedAdvMax_def, rootLeafCoinsMeasure_def, integral_fintype .of_finite]
  congr 1
  simp only [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    smul_eq_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ_L _ ↦ ?_
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [rootLeafCoinsPMF_apply, ← rootLeafBroadcastPMF_apply, ENNReal.toReal_mul]
  ring

/-- Point-mass upper bound for `Ber(ρ)` leaf masks when `ρ ∈ [0, 1 / 2]`. -/
theorem toReal_coinFlipPMF_le_one_sub_pow (d t : ℕ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 / 2)) (x : LeafVec d t) :
    (coinFlipPMF d t ρ x).toReal ≤ (1 - ρ) ^ (d ^ t) := by
  have hρ_icc : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ.1, by linarith [hρ.2]⟩
  rw [coinFlipPMF_apply, ENNReal.toReal_prod]
  have hle : ∀ v : Fin t → Fin d, (coinFlipBitPMF ρ (x v)).toReal ≤ 1 - ρ := by
    intro v
    cases hx : x v
    · rw [toReal_coinFlipBitPMF_false hρ_icc]
    · rw [toReal_coinFlipBitPMF_true hρ_icc]; linarith [hρ.2]
  calc
    ∏ v : Fin t → Fin d, (coinFlipBitPMF ρ (x v)).toReal
        ≤ ∏ _v : Fin t → Fin d, (1 - ρ) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) (fun v _ ↦ hle v)
    _ = (1 - ρ) ^ (Fintype.card (Fin t → Fin d)) := by
      rw [Finset.prod_const, Finset.card_univ]
    _ = (1 - ρ) ^ (d ^ t) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Markov + point-mass cardinality lower bound: if belief propagation has `expectedAdvMax ≤ δ`
under `Ber(ρ)` masks with `ρ ∈ (0, 1 / 2)`, then there exists a family `S_fam` of size at least
`(1 / 2) * (1 - ρ)⁻¹ ^ (d ^ t)` for which BP solves the `S_fam`-misspecified inference problem
with error `δ`. -/
theorem exists_misspecified_family_of_expectedAdvMax_le {d t : ℕ} {ε ρ δ : ℝ}
    (hε : ε ∈ Set.Ioo (-1 : ℝ) 1) (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hδ : 0 < δ)
    (h_exp : expectedAdvMax d ε ρ t
      (fun σ_L σ_L' ↦ |bpBelief ε t σ_L - bpBelief ε t σ_L'|) ≤ δ) :
    ∃ S_fam : Set (Set (Fin t → Fin d)),
      (1 / 2 : ℝ) * (1 - ρ)⁻¹ ^ (d ^ t) ≤ (Nat.card S_fam : ℝ) ∧
      SolvesMisspecifiedInference (rootLeafBroadcastMeasure (Fin d) ε t) S_fam
        (fun σ ↦ biasMeasure (bpBelief ε t σ)) δ := by
  classical
  set ALG : LeafVec d t → Measure Bool := fun σ ↦ biasMeasure (bpBelief ε t σ)
  set f : LeafVec d t → ℝ := fun x ↦ maskAdvTvError d t ε ALG x
  set G : Finset (LeafVec d t) := Finset.univ.filter (fun x ↦ f x ≤ δ)
  set Gc : Finset (LeafVec d t) := Finset.univ.filter (fun x ↦ ¬ f x ≤ δ)
  have hf_nonneg (x : LeafVec d t) : 0 ≤ f x := by
    dsimp only [f]
    rw [maskAdvTvError_def]
    refine integral_nonneg fun p ↦ advMax_nonneg fun σ_L' _ ↦ ?_
    have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨hε.1.le, hε.2.le⟩
    rw [posteriorRootGivenLeaves_eq_biasMeasure (Fin d) hε t p.2,
      probTvDist_biasMeasure (bpBelief_mem_Icc hε_icc t p.2) (bpBelief_mem_Icc hε_icc t σ_L')]
    positivity
  have hint_le : ∫ x, f x ∂(coinFlipMeasure d t ρ) ≤ (1 / 2 : ℝ) * δ := by
    rw [integral_maskAdvTvError_bpBelief d t hε ρ]
    linarith
  have hmarkov_bad : ∑ x ∈ Gc, (coinFlipPMF d t ρ x).toReal ≤ 1 / 2 := by
    have hmul : δ * ∑ x ∈ Gc, (coinFlipPMF d t ρ x).toReal ≤ (1 / 2 : ℝ) * δ := by
      calc
        δ * ∑ x ∈ Gc, (coinFlipPMF d t ρ x).toReal
            = ∑ x ∈ Gc, (coinFlipPMF d t ρ x).toReal * δ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ ≤ ∑ x ∈ Gc, (coinFlipPMF d t ρ x).toReal * f x :=
            Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left
              (le_of_lt (not_le.mp (Finset.mem_filter.mp hx).2)) ENNReal.toReal_nonneg
        _ ≤ ∑ x : LeafVec d t, (coinFlipPMF d t ρ x).toReal * f x :=
            Finset.sum_le_univ_sum_of_nonneg fun x ↦
              mul_nonneg ENNReal.toReal_nonneg (hf_nonneg x)
        _ = ∫ x, f x ∂(coinFlipMeasure d t ρ) := by
            rw [coinFlipMeasure_def, integral_fintype .of_finite]
            simp [Measure.real, smul_eq_mul]
        _ ≤ (1 / 2 : ℝ) * δ := hint_le
    nlinarith
  have hsum_total :
      (∑ x ∈ G, (coinFlipPMF d t ρ x).toReal) + ∑ x ∈ Gc, (coinFlipPMF d t ρ x).toReal = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, PMF.sum_toReal_eq_one]
  have hgood_mass : (1 / 2 : ℝ) ≤ ∑ x ∈ G, (coinFlipPMF d t ρ x).toReal := by linarith
  have h1m_pos : 0 < 1 - ρ := by linarith [hρ.2]
  have hcard_G : (1 / 2 : ℝ) * (1 - ρ)⁻¹ ^ (d ^ t) ≤ (G.card : ℝ) := by
    have hmass_ub : ∑ x ∈ G, (coinFlipPMF d t ρ x).toReal ≤ (G.card : ℝ) * (1 - ρ) ^ (d ^ t) := by
      calc
        ∑ x ∈ G, (coinFlipPMF d t ρ x).toReal
            ≤ ∑ _x ∈ G, (1 - ρ) ^ (d ^ t) :=
          Finset.sum_le_sum fun x _ ↦
            toReal_coinFlipPMF_le_one_sub_pow d t ⟨hρ.1.le, hρ.2.le⟩ x
        _ = (G.card : ℝ) * (1 - ρ) ^ (d ^ t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have h12 : (1 / 2 : ℝ) ≤ (G.card : ℝ) * (1 - ρ) ^ (d ^ t) := hgood_mass.trans hmass_ub
    calc
      (1 / 2 : ℝ) * (1 - ρ)⁻¹ ^ (d ^ t)
          ≤ ((G.card : ℝ) * (1 - ρ) ^ (d ^ t)) * (1 - ρ)⁻¹ ^ (d ^ t) :=
        mul_le_mul_of_nonneg_right h12 (pow_nonneg (inv_nonneg.mpr h1m_pos.le) _)
      _ = (G.card : ℝ) * ((1 - ρ) * (1 - ρ)⁻¹) ^ (d ^ t) := by
        rw [mul_assoc, ← mul_pow]
      _ = (G.card : ℝ) := by
        rw [mul_inv_cancel₀ h1m_pos.ne', one_pow, mul_one]
  set S_fam : Set (Set (Fin t → Fin d)) :=
    {S | maskAdvTvError d t ε ALG (complementMask S) ≤ δ}
  refine ⟨S_fam, ?_, solvesMisspecifiedInference_of_maskAdvTvError_le
    (fun σ ↦ instIsProbabilityMeasureBiasMeasure (bpBelief ε t σ)) (fun S hS ↦ hS)⟩
  set φ : LeafVec d t → Set (Fin t → Fin d) := fun x ↦ {v | x v = false}
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ h
    funext v
    have hv : (x₁ v = false) ↔ (x₂ v = false) := by
      simpa [φ] using Set.ext_iff.mp h v
    cases h1 : x₁ v <;> cases h2 : x₂ v <;> simp_all
  have hsub : G.image φ ⊆ S_fam.toFinset := by
    intro S hS
    obtain ⟨x, hxG, rfl⟩ := Finset.mem_image.mp hS
    rw [Set.mem_toFinset]
    change maskAdvTvError d t ε ALG (complementMask (φ x)) ≤ δ
    rw [complementMask_setOf_eq_false x]
    exact (Finset.mem_filter.mp hxG).2
  have hcard_le : G.card ≤ Nat.card S_fam := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card' S_fam]
    exact (Finset.card_image_of_injective G hφ_inj).symm.le.trans (Finset.card_le_card hsub)
  exact hcard_G.trans (by exact_mod_cast hcard_le)

/-! ### 4. Main misspecified inference corollary (`cor:intro-misspecification`) -/

private lemma two_le_d_of_log_div_lt {C : ℝ} (hC1 : 1 ≤ C) {d : ℕ} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hd : C * Real.log ((d : ℝ) / (1 - ε)) < ε ^ 2 * (d : ℝ)) :
    2 ≤ d := by
  by_contra hlt
  have hcases : d = 0 ∨ d = 1 := by omega
  rcases hcases with rfl | rfl
  · simp at hd
  · have h1m_pos : 0 < 1 - ε := by linarith [hε.2]
    have hlog_le : Real.log (1 - ε) ≤ -ε := by
      linarith [Real.log_le_sub_one_of_pos h1m_pos]
    have hlog_ge : ε ≤ Real.log ((1 : ℝ) / (1 - ε)) := by
      rw [one_div, Real.log_inv]
      linarith
    have hmul : ε ≤ C * Real.log ((1 : ℝ) / (1 - ε)) := by
      nlinarith [hε.1]
    have hsq : ε ^ 2 < ε := by nlinarith [hε.1, hε.2]
    simp only [Nat.cast_one, mul_one] at hd
    linarith

private lemma two_rpow_le_half_inv_pow {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {d : ℕ} (hd2 : 2 ≤ d) :
    let c := (1 / 2 : ℝ) * Real.logb 2 (1 - ρ)⁻¹
    0 < c ∧ ∃ t_1 : ℕ, ∀ t ≥ t_1,
      (2 : ℝ) ^ (c * (d : ℝ) ^ t) ≤ (1 / 2 : ℝ) * (1 - ρ)⁻¹ ^ (d ^ t) := by
  dsimp only
  have h1m_pos : 0 < 1 - ρ := by linarith [hρ.2]
  have hinv_gt1 : (1 : ℝ) < (1 - ρ)⁻¹ := one_lt_inv₀ h1m_pos |>.mpr (by linarith [hρ.1])
  set c : ℝ := (1 / 2 : ℝ) * Real.logb 2 (1 - ρ)⁻¹
  have hc_pos : 0 < c := by
    have hlog_pos : 0 < Real.logb 2 (1 - ρ)⁻¹ := Real.logb_pos (by norm_num) hinv_gt1
    positivity
  refine ⟨hc_pos, Nat.ceil (1 / c), fun t ht ↦ ?_⟩
  have hcd_ge1 : 1 ≤ c * (d : ℝ) ^ t := by
    have ht_ge : 1 / c ≤ (t : ℝ) := (Nat.le_ceil (1 / c)).trans (by exact_mod_cast ht)
    have hpow_ge_nat : t ≤ d ^ t :=
      (Nat.lt_two_pow_self (n := t)).le.trans (Nat.pow_le_pow_left hd2 t)
    have hpow_ge : (t : ℝ) ≤ (d : ℝ) ^ t := by exact_mod_cast hpow_ge_nat
    have h1 : 1 / c ≤ (d : ℝ) ^ t := ht_ge.trans hpow_ge
    have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
    rwa [mul_one_div_cancel hc_pos.ne'] at h2
  have h2c : (2 : ℝ) ^ (2 * c) = (1 - ρ)⁻¹ := by
    rw [show 2 * c = Real.logb 2 (1 - ρ)⁻¹ by dsimp only [c]; ring]
    exact Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr h1m_pos)
  have hpow_eq : (1 - ρ)⁻¹ ^ (d ^ t) = (2 : ℝ) ^ (2 * c * (d : ℝ) ^ t) := by
    rw [← h2c, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_pow]
  have hexp : c * (d : ℝ) ^ t + 1 ≤ 2 * c * (d : ℝ) ^ t := by linarith
  have hstep : (2 : ℝ) ^ (c * (d : ℝ) ^ t) * 2 ≤ (1 - ρ)⁻¹ ^ (d ^ t) := by
    calc
      (2 : ℝ) ^ (c * (d : ℝ) ^ t) * 2
          = (2 : ℝ) ^ (c * (d : ℝ) ^ t) * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (c * (d : ℝ) ^ t + 1) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ ≤ (2 : ℝ) ^ (2 * c * (d : ℝ) ^ t) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (1 - ρ)⁻¹ ^ (d ^ t) := hpow_eq.symm
  linarith

/-- Semirandom-parameterized form of the misspecified inference corollary: under the hypotheses
of the constant-corruption semirandom theorem with `ρ ∈ (0, ε / 4)`, belief propagation solves
the `S_fam`-misspecified inference problem with error `δ` for a family `S_fam` of size at least
`2 ^ (c * d ^ t)` with `c = (1 / 2) * log₂ ((1 - ρ)⁻¹) > 0`. -/
theorem cor_intro_misspecification_of_semirandom :
    ∃ C > 0, ∀ (d : ℕ) (ε : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 →
      C * Real.log ((d : ℝ) / (1 - ε)) < ε ^ 2 * (d : ℝ) →
      ∃ ρ_0 > 0, ρ_0 = ε / 4 ∧ ∀ ρ ∈ Set.Ioo (0 : ℝ) ρ_0,
        ∃ c > 0, ∀ δ > 0, ∃ t_0 : ℕ, ∀ t ≥ t_0,
          ∃ S_fam : Set (Set (Fin t → Fin d)),
            (2 : ℝ) ^ (c * (d : ℝ) ^ t) ≤ (Nat.card S_fam : ℝ) ∧
            SolvesMisspecifiedInference (rootLeafBroadcastMeasure (Fin d) ε t) S_fam
              (fun σ ↦ biasMeasure (bpBelief ε t σ)) δ := by
  obtain ⟨C, hC, hmain⟩ := expectedAdvMax_bpBelief_le_of_log_div
  refine ⟨max C 1, lt_of_lt_of_le hC (le_max_left _ _), fun d ε hε hd ↦ ?_⟩
  have hd2 : 2 ≤ d := two_le_d_of_log_div_lt (le_max_right C 1) hε hd
  have h1m_pos : 0 < 1 - ε := by linarith [hε.2]
  have hlog_pos : 0 < Real.log ((d : ℝ) / (1 - ε)) := by
    refine Real.log_pos ?_
    rw [one_lt_div h1m_pos]
    have hd1 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    linarith [hε.1]
  have hdC : C * Real.log ((d : ℝ) / (1 - ε)) < ε ^ 2 * (d : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left C 1) hlog_pos.le) hd
  refine ⟨ε / 4, by linarith [hε.1], rfl, fun ρ hρ ↦ ?_⟩
  have hρ_half : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hρ.1, by linarith [hρ.2, hε.2]⟩
  obtain ⟨hc_pos, t_1, ht_1⟩ := two_rpow_le_half_inv_pow hρ_half hd2
  refine ⟨(1 / 2 : ℝ) * Real.logb 2 (1 - ρ)⁻¹, hc_pos, fun δ hδ ↦ ?_⟩
  obtain ⟨t_2, _, ht_2⟩ := hmain d ε ρ δ hε hdC hρ.1.le hρ.2.le hδ
  refine ⟨max t_1 t_2, fun t ht ↦ ?_⟩
  obtain ⟨S_fam, hcard, hsolve⟩ := exists_misspecified_family_of_expectedAdvMax_le
    ⟨by linarith [hε.1], hε.2⟩ hρ_half hδ (ht_2 t ((le_max_right t_1 t_2).trans ht))
  exact ⟨S_fam, (ht_1 t ((le_max_left t_1 t_2).trans ht)).trans hcard, hsolve⟩

/-- Main misspecified inference corollary: under `C * log (d / (1 - ε)) < ε ^ 2 * d` with
`ε ∈ (0, 1)`, there exists `c > 0` (depending only on `ε`) such that for every `δ > 0` and all
sufficiently large `t`, belief propagation solves the `S_fam`-misspecified inference problem with
error `δ` for some family `S_fam` of cardinality at least `2 ^ (c * d ^ t)`. -/
theorem cor_intro_misspecification :
    ∃ C > 0, ∀ (d : ℕ) (ε : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 →
      C * Real.log ((d : ℝ) / (1 - ε)) < ε ^ 2 * (d : ℝ) →
      ∃ c > 0, ∀ δ > 0, ∃ t_0 : ℕ, ∀ t ≥ t_0,
        ∃ (S_fam : Set (Set (Fin t → Fin d))) (ALG : LeafVec d t → Measure Bool),
          (∀ σ_L', IsProbabilityMeasure (ALG σ_L')) ∧
          (2 : ℝ) ^ (c * (d : ℝ) ^ t) ≤ (Nat.card S_fam : ℝ) ∧
          SolvesMisspecifiedInference (rootLeafBroadcastMeasure (Fin d) ε t) S_fam ALG δ := by
  obtain ⟨C, hC, hsemi⟩ := cor_intro_misspecification_of_semirandom
  refine ⟨C, hC, fun d ε hε hd ↦ ?_⟩
  obtain ⟨ρ_0, _, hρ0_eq, hρ⟩ := hsemi d ε hε hd
  obtain ⟨c, hc, hδ⟩ := hρ (ε / 8) ⟨by linarith [hε.1], by rw [hρ0_eq]; linarith [hε.1]⟩
  refine ⟨c, hc, fun δ hδ_pos ↦ ?_⟩
  obtain ⟨t_0, ht_0⟩ := hδ δ hδ_pos
  refine ⟨t_0, fun t ht ↦ ?_⟩
  obtain ⟨S_fam, hcard, hsolve⟩ := ht_0 t ht
  exact ⟨S_fam, fun σ ↦ biasMeasure (bpBelief ε t σ),
    fun σ ↦ instIsProbabilityMeasureBiasMeasure (bpBelief ε t σ), hcard, hsolve⟩

end Papers.arxiv_2404_00768
