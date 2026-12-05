module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuetian Luo, Rina Foygel Barber, "Is
   Algorithmic Stability Testable? A Unified Framework under Computational Constraints",
   arXiv:2405.15107 (v1), https://arxiv.org/abs/2405.15107. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2405_15107.MixtureCoupling

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Coordinate-Avoiding Perturbation Lemmas for Power Upper Bounds

Formalization of the response-avoiding and feature-avoiding
event-restricted perturbation lemmas from Yuetian Luo and Rina Foygel Barber, *Is Algorithmic
Stability Testable? A Unified Framework under Computational Constraints* (`arXiv:2405.15107v1`):
1. `lem_Y` and `lem_Y_deter`: response-avoiding power upper bound on $\mathcal{E}_y$ (Section 5.1
   and Appendix B).
2. `lem_X`, `lem_X_deter`, `lem_X_at_zero_samples`, and `lem_X_at_zero_samples_deter`:
   feature-avoiding power upper bounds on $\mathcal{E}_x$ (Section 5.2 and Appendix C).

## Main declarations

- `lem_Y`, `lem_Y_deter`.
- `lem_X`, `lem_X_deter`, `lem_X_at_zero_samples`, `lem_X_at_zero_samples_deter`.

## Source correspondence

`arXiv:2405.15107v1` (`alg_stability_comp.tex`):
- Section 5.1 (`\label{lem:Y}`, line 463) and Appendix B (lines 644–694): `lem_Y`, `lem_Y_deter`.
- Section 5.2 (`\label{lem:X}`, line 499) and Appendix C (lines 697–735): `lem_X`, `lem_X_deter`,
  `lem_X_at_zero_samples`, `lem_X_at_zero_samples_deter`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_15107

private lemma probMeasure_subsingleton_eq {α : Type*} [MeasurableSpace α] [Subsingleton α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext s _
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · simp
  · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
    rw [hs, measure_univ, measure_univ]

private lemma measure_map_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a : ℝ≥0∞) (μ : Measure α) {f : α → β} (hf : Measurable f) :
    (a • μ).map f = a • (μ.map f) := by
  ext s hs
  simp [Measure.map_apply hf hs]

private lemma measure_map_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) {f : α → β} (hf : Measurable f) :
    (μ + ν).map f = μ.map f + ν.map f := by
  ext s hs
  simp [Measure.map_apply hf hs]

private lemma nnreal_smul_prod_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a b : ℝ≥0) (μ : Measure α) (ν : Measure β) [SigmaFinite ν] :
    (a • μ).prod (b • ν) = (a * b) • (μ.prod ν) := by
  ext s hs
  rw [Measure.prod_apply hs, ENNReal.smul_def, lintegral_smul_measure]
  simp only [ENNReal.smul_def, smul_apply, smul_eq_mul,
    lintegral_const_mul _ (measurable_measure_prodMk_left hs), ← Measure.prod_apply hs,
    ENNReal.coe_mul, mul_assoc]

private lemma measure_prod_restrict_univ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite ν] {E : Set α} (hE : MeasurableSet E) :
    (μ.prod ν).restrict (E ×ˢ Set.univ) = (μ.restrict E).prod ν := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.prod_apply (hs.inter (hE.prod MeasurableSet.univ)),
    Measure.prod_apply hs, ← lintegral_indicator hE]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ E
  · have hpre : Prod.mk x ⁻¹' (s ∩ (E ×ˢ Set.univ)) = Prod.mk x ⁻¹' s := by
      ext y; simp [hx]
    rw [hpre, Set.indicator_of_mem hx]
  · have hpre : Prod.mk x ⁻¹' (s ∩ (E ×ˢ Set.univ)) = ∅ := by
      ext y; simp [hx]
    rw [hpre, measure_empty, Set.indicator_of_notMem hx]

private lemma pi_eval_null {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (n : ℕ) (i : Fin n) {s : Set α} (hs : μ s = 0) :
    (Measure.pi (fun _ : Fin n ↦ μ)) {w : Fin n → α | w i ∈ s} = 0 := by
  have heq : {w : Fin n → α | w i ∈ s} =
      Set.univ.pi (Function.update (fun _ : Fin n ↦ Set.univ) i s) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun h j ↦ ?_, fun h ↦ by simpa using h i⟩
    by_cases hji : j = i
    · subst hji; simpa using h
    · simp [hji]
  rw [heq, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [Function.update_self, hs]

section PerturbationLemmas

private noncomputable def predDiffSplit {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) {n : ℕ} (hn : 1 ≤ n)
    (D_n : Fin n → X × Y) (x_last : X) (ξ : Set.Icc (0 : ℝ) 1) : ℝ :=
  |A.run n D_n ξ x_last - A.run (n - 1) (fun i : Fin (n - 1) ↦ D_n ⟨i.1, by omega⟩) ξ x_last|

private theorem measurable_predDiffSplit {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) {n : ℕ} (hn : 1 ≤ n) :
    Measurable (fun q : (Fin n → X × Y) × X × Set.Icc (0 : ℝ) 1 ↦
      predDiffSplit A hn q.1 q.2.1 q.2.2) := by
  have hx : Measurable (fun q : (Fin n → X × Y) × X × Set.Icc (0 : ℝ) 1 ↦ q.2.1) :=
    measurable_fst.comp measurable_snd
  have hξ : Measurable (fun q : (Fin n → X × Y) × X × Set.Icc (0 : ℝ) 1 ↦ q.2.2) :=
    measurable_snd.comp measurable_snd
  have h1 := measurable_fst.prodMk (hξ.prodMk hx)
  have h2 := (Measurable.of_eval fun i : Fin (n - 1) ↦
    (measurable_pi_apply (⟨i.1, by omega⟩ : Fin n)).comp measurable_fst).prodMk (hξ.prodMk hx)
  exact (((A.measurable_run n).comp h1).sub ((A.measurable_run (n - 1)).comp h2)).norm

private noncomputable def splitStabMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (n : ℕ) :
    Measure ((Fin n → X × Y) × X × Set.Icc (0 : ℝ) 1) :=
  (Measure.pi (fun _ : Fin n ↦ P)).prod ((P.map Prod.fst).prod unitUniform)

private theorem instabilityProb_eq_splitStabMeasure {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (A : Algorithm X Y) (P : Measure (X × Y)) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    instabilityProb A P hn ε =
      (splitStabMeasure P n).real
        {q : (Fin n → X × Y) × X × Set.Icc (0 : ℝ) 1 | ε < predDiffSplit A hn q.1 q.2.1 q.2.2} := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X × Y) (Fin.last n)
  let φ : (Fin (n + 1) → X × Y) × Set.Icc (0 : ℝ) 1 →
      (Fin n → X × Y) × X × Set.Icc (0 : ℝ) 1 :=
    fun ω ↦ (trainPrefixN n ω.1, (ω.1 (Fin.last n)).1, ω.2)
  have hφ : Measurable φ :=
    (Measurable.of_eval fun i : Fin n ↦
      (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk
      ((measurable_fst.comp ((measurable_pi_apply (Fin.last n)).comp measurable_fst)).prodMk
        measurable_snd)
  have hmap : (stabMeasure P n).map φ = splitStabMeasure P n := by
    let ψ : ((X × Y) × (Fin n → X × Y)) × Set.Icc (0 : ℝ) 1 →
        (Fin n → X × Y) × X × Set.Icc (0 : ℝ) 1 :=
      fun z ↦ (z.1.2, z.1.1.1, z.2)
    have hψ_meas : Measurable ψ :=
      (measurable_snd.comp measurable_fst).prodMk
        ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
    have hcomp : φ = ψ ∘ Prod.map e id := by
      funext ⟨D, ξ⟩
      simp [φ, ψ, e, trainPrefixN_def, Fin.init_def]
    have hmp1 : (stabMeasure P n).map (Prod.map e id) =
        (P.prod (Measure.pi (fun _ : Fin n ↦ P))).prod unitUniform := by
      rw [stabMeasure_def, ← Measure.map_prod_map _ _ e.measurable measurable_id,
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P) (Fin.last n)).map_eq,
        Measure.map_id]
    have hmp2 : ((P.prod (Measure.pi (fun _ : Fin n ↦ P))).prod unitUniform).map ψ =
        splitStabMeasure P n := by
      refine Measure.ext_prod₃ fun {s t u} hs ht hu ↦ ?_
      rw [Measure.map_apply hψ_meas (hs.prod (ht.prod hu))]
      have hpre : ψ ⁻¹' (s ×ˢ t ×ˢ u) = ((Prod.fst ⁻¹' t) ×ˢ s) ×ˢ u := by
        ext ⟨⟨z, D⟩, ξ⟩
        simp only [Set.mem_preimage, Set.mem_prod, ψ]
        tauto
      rw [hpre, Measure.prod_prod, Measure.prod_prod, ← Measure.map_apply measurable_fst ht,
        splitStabMeasure, Measure.prod_prod, Measure.prod_prod, mul_comm (P.map Prod.fst t),
        mul_assoc]
    rw [hcomp, ← Measure.map_map hψ_meas (e.measurable.prodMap measurable_id), hmp1, hmp2]
  have hpre : φ ⁻¹' {q : (Fin n → X × Y) × X × Set.Icc (0 : ℝ) 1 |
        ε < predDiffSplit A hn q.1 q.2.1 q.2.2} =
      {ω : (Fin (n + 1) → X × Y) × Set.Icc (0 : ℝ) 1 | ε < predDiff A hn ω} := by
    ext ⟨D, ξ⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, φ, predDiffSplit, predDiff_def,
      trainPrefixN_def, trainPrefixPred_def, Fin.castSucc_mk]
  have hs : MeasurableSet {q : (Fin n → X × Y) × X × Set.Icc (0 : ℝ) 1 |
      ε < predDiffSplit A hn q.1 q.2.1 q.2.2} :=
    measurableSet_lt measurable_const (measurable_predDiffSplit A hn)
  rw [instabilityProb_def, ← hpre, Measure.real_def, ← Measure.map_apply hφ hs, hmap,
    Measure.real_def]

private noncomputable def avoidCoordAlg {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (A : Algorithm X Y) (ε : ℝ) (n : ℕ) (proj : X × Y → Z) (hproj : Measurable proj) (z₀ : Z) :
    Algorithm X Y :=
  overrideAlg A (adversarialBaseAlg A ε)
    (fun m D _ _ ↦ m = n ∧ ∃ i : Fin m, proj (D i) = z₀)
    (fun m ↦ by
      by_cases hmn : m = n
      · have heq : {p : (Fin m → X × Y) × Set.Icc (0 : ℝ) 1 × X |
            m = n ∧ ∃ i : Fin m, proj (p.1 i) = z₀} =
            ⋃ i : Fin m, (fun p : (Fin m → X × Y) × Set.Icc (0 : ℝ) 1 × X ↦ proj (p.1 i)) ⁻¹'
              {z₀} := by
          ext p; simp [hmn]
        rw [heq]
        exact MeasurableSet.iUnion fun i ↦
          (hproj.comp ((measurable_pi_apply i).comp measurable_fst)) (measurableSet_singleton z₀)
      · have heq : {p : (Fin m → X × Y) × Set.Icc (0 : ℝ) 1 × X |
            m = n ∧ ∃ i : Fin m, proj (p.1 i) = z₀} = ∅ := by
          ext p; simp [hmn]
        rw [heq]
        exact MeasurableSet.empty)

private theorem avoidCoordAlg_isSymmetric {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {A : Algorithm X Y} (hA : A.IsSymmetric) (ε : ℝ) (n : ℕ)
    (proj : X × Y → Z) (hproj : Measurable proj) (z₀ : Z) :
    (avoidCoordAlg A ε n proj hproj z₀).IsSymmetric := by
  refine overrideAlg_isSymmetric hA (adversarialBaseAlg_isSymmetric A ε) _ ?_
  intro m D σ ξ x
  simp only [Function.comp_apply, and_congr_right_iff]
  intro _
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩⟩

private theorem avoidCoordAlg_isDeterministic {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {A : Algorithm X Y} (hA : A.IsDeterministic) (ε : ℝ) (n : ℕ)
    (proj : X × Y → Z) (hproj : Measurable proj) (z₀ : Z) :
    (avoidCoordAlg A ε n proj hproj z₀).IsDeterministic :=
  overrideAlg_isDeterministic hA (adversarialBaseAlg_isDeterministic hA ε) _
    fun _ _ _ _ _ ↦ Iff.rfl

private theorem avoidCoordAlg_run_on {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (A : Algorithm X Y) (ε : ℝ) (n : ℕ) (proj : X × Y → Z) (hproj : Measurable proj) (z₀ : Z)
    {D : Fin n → X × Y} (hD : ∃ i : Fin n, proj (D i) = z₀) (ξ : Set.Icc (0 : ℝ) 1) :
    (avoidCoordAlg A ε n proj hproj z₀).run n D ξ = (adversarialBaseAlg A ε).run n D ξ := by
  funext x
  exact overrideAlg_run_of_pos _ _ _ _ ⟨rfl, hD⟩

private theorem avoidCoordAlg_run_else {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (A : Algorithm X Y) (ε : ℝ) (n : ℕ) (proj : X × Y → Z) (hproj : Measurable proj) (z₀ : Z)
    {D : Fin n → X × Y} (hD : ¬ ∃ i : Fin n, proj (D i) = z₀) (ξ : Set.Icc (0 : ℝ) 1) :
    (avoidCoordAlg A ε n proj hproj z₀).run n D ξ = A.run n D ξ := by
  funext x
  exact overrideAlg_run_of_neg _ _ _ _ (fun h ↦ hD h.2)

private theorem avoidCoordAlg_run_pred {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (A : Algorithm X Y) (ε : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (proj : X × Y → Z) (hproj : Measurable proj) (z₀ : Z)
    (D : Fin (n - 1) → X × Y) (ξ : Set.Icc (0 : ℝ) 1) :
    (avoidCoordAlg A ε n proj hproj z₀).run (n - 1) D ξ = A.run (n - 1) D ξ := by
  funext x
  exact overrideAlg_run_of_neg _ _ _ _ (fun h ↦ by have h1 := h.1; omega)

private theorem avoidCoordAlg_output_congr {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {B_train : ℝ} (T : BlackBoxTest X Y B_train) (A : Algorithm X Y) (ε : ℝ) (n : ℕ)
    (proj : X × Y → Z) (hproj : Measurable proj) (z₀ : Z) {N_ℓ N_u : ℕ} :
    {ω : TestSample X Y N_ℓ N_u | T.output A ω = true ∧
      ∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) →
        D.1 = n → ∀ i, proj (D.2 i) ≠ z₀} ⊆
      {ω | T.output (avoidCoordAlg A ε n proj hproj z₀) ω = true} := by
  intro ω ⟨hout, havoid⟩
  have hcongr := (T.output_congr_of_agree (A := A)
    (A' := avoidCoordAlg A ε n proj hproj z₀) (ω := ω) fun r hr D ξ hq _ ↦ by
    by_cases hDn : D.1 = n
    · rcases D with ⟨m, D⟩
      dsimp only at hDn
      subst hDn
      exact avoidCoordAlg_run_else A ε m proj hproj z₀
        (fun ⟨i, hi⟩ ↦ havoid r hr ⟨m, D⟩ ξ hq rfl i hi) ξ
    · funext x
      exact overrideAlg_run_of_neg _ _ _ _ (fun h ↦ hDn h.1)).2.2
  simp only [Set.mem_ofPred_eq] at hout ⊢
  rw [hcongr, hout]

private theorem instabilityProb_mixture_lower_bound {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (Q P : Measure (X × Y))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) (ε : ℝ)
    (A A' : Algorithm X Y) (condN : (Fin n → X × Y) → Prop)
    (Good : Set (Fin n → Bool × (X × Y))) (hGood_meas : MeasurableSet Good)
    (hGood_sub : Good ⊆ {w : Fin n → Bool × (X × Y) | ∃ i : Fin n, (w i).1 = true})
    (hGood_null : (Measure.pi (fun _ : Fin n ↦ coupledMixtureMeasure c Q P))
      ({w : Fin n → Bool × (X × Y) | ∃ i : Fin n, (w i).1 = true} \ Good) = 0)
    (hGood_cond : ∀ w ∈ Good, condN (fun i ↦ (w i).2))
    (hA'_on : ∀ D : Fin n → X × Y, ∀ ξ, condN D →
      A'.run n D ξ = (adversarialBaseAlg A ε).run n D ξ)
    (hA'_else : ∀ D : Fin n → X × Y, ∀ ξ, ¬ condN D → A'.run n D ξ = A.run n D ξ)
    (hA'_off : ∀ D : Fin (n - 1) → X × Y, ∀ ξ, A'.run (n - 1) D ξ = A.run (n - 1) D ξ)
    (k : ℕ) (hlast : ENNReal.ofReal ((1 - c) ^ k) • (P.map Prod.fst) ≤
      (mixtureMeasure c Q P).map Prod.fst) :
    (1 - (1 - c) ^ n) + (1 - c) ^ (n + k) * instabilityProb A P hn ε ≤
      instabilityProb A' (mixtureMeasure c Q P) hn ε := by
  let P' := mixtureMeasure c Q P
  have hP' : IsProbabilityMeasure P' := isProbabilityMeasure_mixtureMeasure hc Q P
  have hcoup : IsProbabilityMeasure (coupledMixtureMeasure c Q P) :=
    isProbabilityMeasure_coupledMixtureMeasure hc Q P
  let μ_n := Measure.pi (fun _ : Fin n ↦ coupledMixtureMeasure c Q P)
  let ν_rest := (P'.map Prod.fst).prod unitUniform
  let sndFn : (Fin n → Bool × (X × Y)) → (Fin n → X × Y) := fun w i ↦ (w i).2
  have hsnd_meas : Measurable sndFn :=
    Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  let E_true : Set (Fin n → Bool × (X × Y)) := {w | ∃ i : Fin n, (w i).1 = true}
  let E_false : Set (Fin n → Bool × (X × Y)) := {w | ∀ i : Fin n, (w i).1 = false}
  have hE_false_meas : MeasurableSet E_false := by
    have heq : E_false = ⋂ i : Fin n, (fun w : Fin n → Bool × (X × Y) ↦ (w i).1) ⁻¹' {false} := by
      ext w; simp [E_false]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton false)
  let S : Set ((Fin n → X × Y) × X × Set.Icc (0 : ℝ) 1) :=
    {q | ε < predDiffSplit A hn q.1 q.2.1 q.2.2}
  let S' : Set ((Fin n → X × Y) × X × Set.Icc (0 : ℝ) 1) :=
    {q | ε < predDiffSplit A' hn q.1 q.2.1 q.2.2}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_predDiffSplit A hn)
  have hS'_meas : MeasurableSet S' :=
    measurableSet_lt measurable_const (measurable_predDiffSplit A' hn)
  let W₁ : Set ((Fin n → Bool × (X × Y)) × X × Set.Icc (0 : ℝ) 1) := Good ×ˢ Set.univ
  let W₂ : Set ((Fin n → Bool × (X × Y)) × X × Set.Icc (0 : ℝ) 1) :=
    (E_false ×ˢ Set.univ) ∩ (Prod.map sndFn id ⁻¹' S)
  have hW₂_meas : MeasurableSet W₂ :=
    (hE_false_meas.prod MeasurableSet.univ).inter
      ((hsnd_meas.prodMap measurable_id) hS_meas)
  have hdisj : Disjoint W₁ W₂ := by
    rw [Set.disjoint_left]
    rintro ⟨w, x, ξ⟩ hw₁ ⟨hw₂, _⟩
    obtain ⟨i, hi⟩ := hGood_sub hw₁.1
    have hfalse := hw₂.1 i
    rw [hi] at hfalse
    cases hfalse
  have hpred_on : ∀ D : Fin n → X × Y, ∀ x ξ, condN D → ε < predDiffSplit A' hn D x ξ := by
    intro D x ξ hD
    rcases n with _ | m
    · omega
    · have hprefix : (fun i : Fin m ↦ D ((1 : Equiv.Perm (Fin (m + 1))) i.castSucc)) =
          fun i : Fin m ↦ D ⟨i.1, by omega⟩ := by
        funext i; rw [Equiv.Perm.one_apply]; rfl
      have hsup : A.run m (fun i : Fin m ↦ D ⟨i.1, by omega⟩) ξ x ≤
          Finset.univ.sup' Finset.univ_nonempty
            (fun σ : Equiv.Perm (Fin (m + 1)) ↦
              A.run m (fun i : Fin m ↦ D (σ i.castSucc)) ξ x) := by
        rw [← hprefix]
        exact Finset.le_sup'
          (fun σ : Equiv.Perm (Fin (m + 1)) ↦ A.run m (fun i : Fin m ↦ D (σ i.castSucc)) ξ x)
          (Finset.mem_univ (1 : Equiv.Perm (Fin (m + 1))))
      have hrun : 1 + ε +
          A'.run ((m + 1) - 1) (fun i : Fin ((m + 1) - 1) ↦ D ⟨i.1, by omega⟩) ξ x ≤
          A'.run (m + 1) D ξ x := by
        rw [congrFun (hA'_on D ξ hD) x, adversarialBaseAlg_run_succ]
        have hoff : A'.run ((m + 1) - 1) (fun i : Fin ((m + 1) - 1) ↦ D ⟨i.1, by omega⟩) ξ x =
            A.run m (fun i : Fin m ↦ D ⟨i.1, by omega⟩) ξ x := congrFun (hA'_off _ ξ) x
        rw [hoff]
        linarith
      have hdiff : ε < A'.run (m + 1) D ξ x -
          A'.run ((m + 1) - 1) (fun i : Fin ((m + 1) - 1) ↦ D ⟨i.1, by omega⟩) ξ x := by linarith
      exact lt_of_lt_of_le hdiff (le_abs_self _)
  have hsub : W₁ ∪ W₂ ⊆ Prod.map sndFn id ⁻¹' S' := by
    rintro ⟨w, x, ξ⟩ (hw₁ | ⟨_, hw₂⟩)
    · exact hpred_on (sndFn w) x ξ (hGood_cond w hw₁.1)
    · by_cases hD : condN (sndFn w)
      · exact hpred_on (sndFn w) x ξ hD
      · simp only [Set.mem_preimage, Prod.map_apply, id_eq, S', S, Set.mem_ofPred_eq,
          predDiffSplit, congrFun (hA'_else (sndFn w) ξ hD) x,
          congrFun (hA'_off _ ξ) x] at hw₂ ⊢
        exact hw₂
  have hGood_meas_eq : μ_n Good = ENNReal.ofReal (1 - (1 - c) ^ n) := by
    have heq : E_true = Good ∪ (E_true \ Good) := (Set.union_sdiff_cancel hGood_sub).symm
    have hle1 : μ_n E_true ≤ μ_n Good := by
      calc μ_n E_true = μ_n (Good ∪ (E_true \ Good)) := by rw [← heq]
        _ ≤ μ_n Good + μ_n (E_true \ Good) := measure_union_le _ _
        _ = μ_n Good := by rw [hGood_null, add_zero]
    exact (le_antisymm (measure_mono hGood_sub) hle1).trans
      (pi_coupledMixtureMeasure_anyTrue hc Q P n)
  have hW₁_val : (μ_n.prod ν_rest) W₁ = ENNReal.ofReal (1 - (1 - c) ^ n) := by
    rw [Measure.prod_prod, hGood_meas_eq, measure_univ, mul_one]
  have hW₂_val : ENNReal.ofReal ((1 - c) ^ (n + k)) * splitStabMeasure P n S ≤
      (μ_n.prod ν_rest) W₂ := by
    have hW₂_eq : W₂ = (Prod.map sndFn id ⁻¹' S) ∩ (E_false ×ˢ Set.univ) := Set.inter_comm _ _
    have hrest : (μ_n.prod ν_rest) W₂ =
        (((μ_n.restrict E_false).map sndFn).prod ν_rest) S := by
      rw [hW₂_eq, ← Measure.restrict_apply ((hsnd_meas.prodMap measurable_id) hS_meas),
        measure_prod_restrict_univ μ_n ν_rest hE_false_meas,
        ← Measure.map_apply (hsnd_meas.prodMap measurable_id) hS_meas,
        ← Measure.map_prod_map _ _ hsnd_meas measurable_id, Measure.map_id]
    rw [hrest, pi_coupledMixtureMeasure_restrict_allFalse_map_snd hc Q P n]
    let qn : ℝ≥0 := ⟨(1 - c) ^ n, pow_nonneg (sub_nonneg.mpr hc.2) n⟩
    let qk : ℝ≥0 := ⟨(1 - c) ^ k, pow_nonneg (sub_nonneg.mpr hc.2) k⟩
    have hqn : ENNReal.ofReal ((1 - c) ^ n) = (qn : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal _
    have hqk : ENNReal.ofReal ((1 - c) ^ k) = (qk : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal _
    have hlast_nn : qk • (P.map Prod.fst) ≤ P'.map Prod.fst := by
      rw [ENNReal.smul_def, ← hqk]; exact hlast
    have hsmul1 : (qk • (P.map Prod.fst)).prod unitUniform =
        qk • ((P.map Prod.fst).prod unitUniform) := by
      have heq := nnreal_smul_prod_smul qk 1 (P.map Prod.fst) unitUniform
      rwa [mul_one, one_smul] at heq
    have hprod_le : (qn • Measure.pi (fun _ : Fin n ↦ P)).prod
        (qk • ((P.map Prod.fst).prod unitUniform)) ≤
        (qn • Measure.pi (fun _ : Fin n ↦ P)).prod ν_rest := by
      rw [← hsmul1]
      exact measure_prod_mono le_rfl (measure_prod_mono hlast_nn le_rfl)
    have hsmul2 : (qn • Measure.pi (fun _ : Fin n ↦ P)).prod
        (qk • ((P.map Prod.fst).prod unitUniform)) =
        ENNReal.ofReal ((1 - c) ^ (n + k)) • splitStabMeasure P n := by
      rw [nnreal_smul_prod_smul qn qk, ENNReal.smul_def, ENNReal.coe_mul, ← hqn, ← hqk,
        ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hc.2) n), ← pow_add]
      rfl
    rw [hsmul2] at hprod_le
    rw [hqn, ← ENNReal.smul_def]
    exact hprod_le S
  have hmap_split : (μ_n.prod ν_rest).map (Prod.map sndFn id) = splitStabMeasure P' n := by
    rw [← Measure.map_prod_map _ _ hsnd_meas measurable_id, Measure.map_id,
      pi_coupledMixtureMeasure_map_snd hc Q P n]
    rfl
  have htot : ENNReal.ofReal (1 - (1 - c) ^ n) +
      ENNReal.ofReal ((1 - c) ^ (n + k)) * splitStabMeasure P n S ≤ splitStabMeasure P' n S' := by
    calc ENNReal.ofReal (1 - (1 - c) ^ n) +
          ENNReal.ofReal ((1 - c) ^ (n + k)) * splitStabMeasure P n S
        ≤ (μ_n.prod ν_rest) W₁ + (μ_n.prod ν_rest) W₂ := add_le_add (le_of_eq hW₁_val.symm) hW₂_val
      _ = (μ_n.prod ν_rest) (W₁ ∪ W₂) := (measure_union hdisj hW₂_meas).symm
      _ ≤ (μ_n.prod ν_rest) (Prod.map sndFn id ⁻¹' S') := measure_mono hsub
      _ = splitStabMeasure P' n S' := by
          rw [← Measure.map_apply (hsnd_meas.prodMap measurable_id) hS'_meas, hmap_split]
  have h_isProb_split : IsProbabilityMeasure (splitStabMeasure P' n) :=
    inferInstanceAs (IsProbabilityMeasure
      ((Measure.pi (fun _ : Fin n ↦ P')).prod ((P'.map Prod.fst).prod unitUniform)))
  have h_isProb_splitP : IsProbabilityMeasure (splitStabMeasure P n) :=
    inferInstanceAs (IsProbabilityMeasure
      ((Measure.pi (fun _ : Fin n ↦ P)).prod ((P.map Prod.fst).prod unitUniform)))
  rw [instabilityProb_eq_splitStabMeasure A P hn ε, instabilityProb_eq_splitStabMeasure A' P' hn ε]
  have htr := ENNReal.toReal_mono (measure_ne_top (splitStabMeasure P' n) S') htot
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hc.2) (n + k)),
    ← Measure.real_def, ← Measure.real_def,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hc.2)
      (sub_le_self 1 hc.1)))] at htr
  exact htr

private theorem real_pow_mul_one_sub_le_inv_exp_mul {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) : t ^ n * (1 - t) ≤ 1 / (Real.exp 1 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
  have h2 : t ^ n ≤ Real.exp ((n : ℝ) * (t - 1)) := by
    calc t ^ n ≤ Real.exp (t - 1) ^ n := pow_le_pow_left₀ ht.1 h1 n
      _ = Real.exp ((n : ℝ) * (t - 1)) := (Real.exp_nat_mul (t - 1) n).symm
  have h3 : (n : ℝ) * (1 - t) ≤ Real.exp ((n : ℝ) * (1 - t) - 1) := by
    linarith [Real.add_one_le_exp ((n : ℝ) * (1 - t) - 1)]
  have hexp_eq : Real.exp ((n : ℝ) * (t - 1)) * Real.exp ((n : ℝ) * (1 - t) - 1) =
      (Real.exp 1)⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
  have h4 : t ^ n * ((n : ℝ) * (1 - t)) ≤ (Real.exp 1)⁻¹ := by
    calc t ^ n * ((n : ℝ) * (1 - t))
        ≤ Real.exp ((n : ℝ) * (t - 1)) * Real.exp ((n : ℝ) * (1 - t) - 1) :=
          mul_le_mul h2 h3 (mul_nonneg hn_pos.le (sub_nonneg.mpr ht.2)) (Real.exp_nonneg _)
      _ = (Real.exp 1)⁻¹ := hexp_eq
  calc t ^ n * (1 - t) = (t ^ n * ((n : ℝ) * (1 - t))) / (n : ℝ) := by field_simp [hn_pos.ne']
    _ ≤ (Real.exp 1)⁻¹ / (n : ℝ) := div_le_div_of_nonneg_right h4 hn_pos.le
    _ = 1 / (Real.exp 1 * (n : ℝ)) := by rw [div_eq_mul_inv, ← mul_inv, one_div]

private theorem le_mul_inv_pow_of_forall_lt {lhs α r₀ : ℝ} {m : ℕ} (hr₀ : 0 < r₀)
    (h : ∀ t : ℝ, 0 < t → t < r₀ → lhs ≤ α * (t ^ m)⁻¹) :
    lhs ≤ α * (r₀ ^ m)⁻¹ := by
  let g : ℝ → ℝ := fun t ↦ α * (t ^ m)⁻¹
  have hg_cont : ContinuousAt g r₀ :=
    continuousAt_const.mul ((continuous_pow m).continuousAt.inv₀ (pow_ne_zero m hr₀.ne'))
  let u : ℕ → ℝ := fun k ↦ r₀ * (1 - 1 / ((k : ℝ) + 2))
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds r₀) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have hshift := (Filter.tendsto_add_atTop_iff_nat 1).2 h1
      simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using hshift
    have h3 : Filter.Tendsto (fun k : ℕ ↦ r₀ * (1 - 1 / ((k : ℝ) + 2))) Filter.atTop
        (nhds (r₀ * (1 - 0))) :=
      (tendsto_const_nhds.sub h2).const_mul r₀
    have h4 : r₀ * (1 - 0) = r₀ := by ring
    rwa [h4] at h3
  have hu_bound : ∀ k : ℕ, lhs ≤ g (u k) := by
    intro k
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hfrac_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
    have hfrac_lt : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact h (u k) (mul_pos hr₀ (sub_pos.mpr hfrac_lt))
      (mul_lt_of_lt_one_right hr₀ (sub_lt_self 1 hfrac_pos))
  exact ge_of_tendsto' (hg_cont.tendsto.comp hu_tendsto) hu_bound

private theorem lem_avoid_coord {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {B_train : ℝ} (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ δ_tilde α : ℝ}
    (hδ_le : δ ≤ δ_tilde) (hδ_tilde : δ_tilde < 1)
    (hstab : IsAlgStable A P hn ε δ) {N_ℓ N_u : ℕ}
    (hvalid : ∀ (P' : Measure (X × Y)) [IsProbabilityMeasure P'] (A' : Algorithm X Y),
      A'.IsSymmetric → (A.IsDeterministic → A'.IsDeterministic) →
      ¬ IsAlgStable A' P' hn ε δ → testPower T A' P' N_ℓ N_u ≤ α)
    (proj : X × Y → Z) (hproj : Measurable proj) (z₀ : Z)
    (Q : Measure (X × Y)) [IsProbabilityMeasure Q] (hQ_null : Q (proj ⁻¹' {z₀}ᶜ) = 0)
    (k m_exp : ℕ)
    (hP'_fst : ∀ c ∈ Set.Icc (0 : ℝ) 1,
      ENNReal.ofReal ((1 - c) ^ k) • (P.map Prod.fst) ≤ (mixtureMeasure c Q P).map Prod.fst)
    (hinstab_gap : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      t ^ n < (1 - δ_tilde) / (1 - instabilityProb A P hn ε) →
        δ < (1 - t ^ n) + t ^ (n + k) * instabilityProb A P hn ε)
    (hmix : ∀ c : ℝ, 0 ≤ c → c < 1 → ∀ A' : Algorithm X Y,
      testPower T A' P N_ℓ N_u ≤
        ((1 - c) ^ m_exp)⁻¹ * testPower T A' (mixtureMeasure c Q P) N_ℓ N_u) :
    (testMeasure P N_ℓ N_u).real {ω | T.output A ω = true ∧
      ∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) →
        D.1 = n → ∀ i, proj (D.2 i) ≠ z₀} ≤
      α * ((1 - instabilityProb A P hn ε) / (1 - δ_tilde)) ^ ((m_exp : ℝ) / (n : ℝ)) := by
  classical
  let δ_star := instabilityProb A P hn ε
  have hδ_star_le : δ_star ≤ δ := hstab.2
  have h1_sub_tilde : 0 < 1 - δ_tilde := sub_pos.mpr hδ_tilde
  have h1_sub_star : 0 < 1 - δ_star := by linarith
  have hratio_pos : 0 < (1 - δ_tilde) / (1 - δ_star) := div_pos h1_sub_tilde h1_sub_star
  have hratio_le : (1 - δ_tilde) / (1 - δ_star) ≤ 1 :=
    (div_le_one h1_sub_star).mpr (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let r₀ : ℝ := ((1 - δ_tilde) / (1 - δ_star)) ^ (1 / (n : ℝ))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hratio_pos _
  have hr₀_le : r₀ ≤ 1 := Real.rpow_le_one hratio_pos.le hratio_le (by positivity)
  let A' : Algorithm X Y := avoidCoordAlg A ε n proj hproj z₀
  have hA'_sym : A'.IsSymmetric := avoidCoordAlg_isSymmetric hstab.1 ε n proj hproj z₀
  have hA'_det : A.IsDeterministic → A'.IsDeterministic :=
    fun hdet ↦ avoidCoordAlg_isDeterministic hdet ε n proj hproj z₀
  let E_z : Set (TestSample X Y N_ℓ N_u) :=
    {ω | T.output A ω = true ∧ ∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) →
      D.1 = n → ∀ i, proj (D.2 i) ≠ z₀}
  have hEz_sub : E_z ⊆ {ω | T.output A' ω = true} :=
    avoidCoordAlg_output_congr T A ε n proj hproj z₀
  have hbound_t : ∀ t : ℝ, 0 < t → t < r₀ →
      (testMeasure P N_ℓ N_u).real E_z ≤ α * (t ^ m_exp)⁻¹ := by
    intro t ht0 htr
    let c := 1 - t
    have hc0 : 0 ≤ c := by linarith [htr.trans_le hr₀_le]
    have hc1 : c < 1 := by linarith
    have hc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc0, hc1.le⟩
    have h1c : 1 - c = t := by ring
    let P' := mixtureMeasure c Q P
    have hP' : IsProbabilityMeasure P' := isProbabilityMeasure_mixtureMeasure hc Q P
    let Good : Set (Fin n → Bool × (X × Y)) :=
      {w | ∃ i : Fin n, (w i).1 = true ∧ proj (w i).2 = z₀}
    have hGood_meas : MeasurableSet Good := by
      have heq : Good = ⋃ i : Fin n,
          ((fun w : Fin n → Bool × (X × Y) ↦ (w i).1) ⁻¹' {true}) ∩
          ((fun w : Fin n → Bool × (X × Y) ↦ proj (w i).2) ⁻¹' {z₀}) := by
        ext w; simp [Good]
      rw [heq]
      exact MeasurableSet.iUnion fun i ↦
        ((measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton true)).inter
          ((hproj.comp (measurable_snd.comp (measurable_pi_apply i)))
            (measurableSet_singleton z₀))
    have hGood_sub : Good ⊆ {w : Fin n → Bool × (X × Y) | ∃ i : Fin n, (w i).1 = true} := by
      rintro w ⟨i, hi, _⟩; exact ⟨i, hi⟩
    have hcoup : IsProbabilityMeasure (coupledMixtureMeasure c Q P) :=
      isProbabilityMeasure_coupledMixtureMeasure hc Q P
    have hGood_null : (Measure.pi (fun _ : Fin n ↦ coupledMixtureMeasure c Q P))
        ({w : Fin n → Bool × (X × Y) | ∃ i : Fin n, (w i).1 = true} \ Good) = 0 := by
      let Bad := ⋃ i : Fin n,
        {w : Fin n → Bool × (X × Y) | w i ∈ ({true} : Set Bool) ×ˢ (proj ⁻¹' ({z₀}ᶜ : Set Z))}
      have hdiff_sub : ({w : Fin n → Bool × (X × Y) | ∃ i : Fin n, (w i).1 = true} \ Good) ⊆
          Bad := by
        rintro w ⟨⟨i, hi⟩, hnot⟩
        simp only [Bad, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff,
          Set.mem_preimage, Set.mem_compl_iff]
        refine ⟨i, hi, fun hz ↦ hnot ⟨i, hi, hz⟩⟩
      refine measure_mono_null hdiff_sub ?_
      rw [measure_iUnion_null_iff]
      intro i
      refine pi_eval_null (coupledMixtureMeasure c Q P) n i ?_
      rw [coupledMixtureMeasure_apply_true_prod, hQ_null, mul_zero]
    have hinstab := instabilityProb_mixture_lower_bound hc Q P hn ε A A'
      (fun D ↦ ∃ i : Fin n, proj (D i) = z₀)
      Good hGood_meas hGood_sub hGood_null (fun w ⟨i, _, hz⟩ ↦ ⟨i, hz⟩)
      (fun D ξ hD ↦ avoidCoordAlg_run_on A ε n proj hproj z₀ hD ξ)
      (fun D ξ hD ↦ avoidCoordAlg_run_else A ε n proj hproj z₀ hD ξ)
      (fun D ξ ↦ avoidCoordAlg_run_pred A ε hn proj hproj z₀ D ξ)
      k (hP'_fst c hc)
    rw [h1c] at hinstab
    have htn_lt : t ^ n < (1 - δ_tilde) / (1 - δ_star) := by
      have hrpow : t ^ n < r₀ ^ (n : ℝ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_lt_rpow ht0.le htr hn_pos
      have hr₀_pow : r₀ ^ (n : ℝ) = (1 - δ_tilde) / (1 - δ_star) := by
        dsimp only [r₀]
        rw [← Real.rpow_mul hratio_pos.le, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
      rwa [hr₀_pow] at hrpow
    have hgap := hinstab_gap t ⟨ht0, htr.trans_le hr₀_le⟩ htn_lt
    have hnot_stab : ¬ IsAlgStable A' P' hn ε δ := by
      rw [isAlgStable_iff, not_and_or, not_le]
      exact Or.inr (lt_of_lt_of_le hgap hinstab)
    have hpow_le : testPower T A' P' N_ℓ N_u ≤ α := hvalid P' A' hA'_sym hA'_det hnot_stab
    have hmix_le : testPower T A' P N_ℓ N_u ≤ (t ^ m_exp)⁻¹ * testPower T A' P' N_ℓ N_u := by
      have h := hmix c hc0 hc1 A'
      rwa [h1c] at h
    have hEz_le : (testMeasure P N_ℓ N_u).real E_z ≤ testPower T A' P N_ℓ N_u := by
      rw [testPower_def]
      exact measureReal_mono hEz_sub
    calc (testMeasure P N_ℓ N_u).real E_z
        ≤ testPower T A' P N_ℓ N_u := hEz_le
      _ ≤ (t ^ m_exp)⁻¹ * testPower T A' P' N_ℓ N_u := hmix_le
      _ ≤ (t ^ m_exp)⁻¹ * α :=
          mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr (pow_nonneg ht0.le _))
      _ = α * (t ^ m_exp)⁻¹ := mul_comm _ _
  have hlim := le_mul_inv_pow_of_forall_lt hr₀_pos hbound_t
  have hr₀_eq : (r₀ ^ m_exp)⁻¹ =
      ((1 - δ_star) / (1 - δ_tilde)) ^ ((m_exp : ℝ) / (n : ℝ)) := by
    dsimp only [r₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le,
      ← Real.inv_rpow hratio_pos.le, inv_div]
    ring_nf
  rwa [hr₀_eq] at hlim

private theorem lem_Y_aux {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {B_train : ℝ} (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδ : δ < 1)
    (hstab : IsAlgStable A P hn ε δ) {N_ℓ N_u : ℕ}
    (hvalid : ∀ (P' : Measure (X × Y)) [IsProbabilityMeasure P'] (A' : Algorithm X Y),
      A'.IsSymmetric → (A.IsDeterministic → A'.IsDeterministic) →
      ¬ IsAlgStable A' P' hn ε δ → testPower T A' P' N_ℓ N_u ≤ α)
    (y : Y) :
    (testMeasure P N_ℓ N_u).real {ω | T.output A ω = true ∧
      ∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) →
        D.1 = n → ∀ i, (D.2 i).2 ≠ y} ≤
      α * ((1 - instabilityProb A P hn ε) / (1 - δ)) ^ ((N_ℓ : ℝ) / (n : ℝ)) := by
  let Q : Measure (X × Y) := (P.map Prod.fst).prod (Measure.dirac y)
  have hQ : IsProbabilityMeasure Q :=
    inferInstanceAs (IsProbabilityMeasure ((P.map Prod.fst).prod (Measure.dirac y)))
  have hQ_fst : Q.map Prod.fst = P.map Prod.fst := by
    ext s hs
    rw [Measure.map_apply measurable_fst hs]
    have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set Y) := by ext p; simp
    rw [hpre, Measure.prod_prod]
    simp
  have hQ_null : Q (Prod.snd ⁻¹' ({y}ᶜ : Set Y)) = 0 := by
    have hpre : Prod.snd ⁻¹' ({y}ᶜ : Set Y) = (Set.univ : Set X) ×ˢ ({y}ᶜ : Set Y) := by
      ext p; simp
    rw [hpre, Measure.prod_prod]
    simp
  have h1_sub_star : 0 < 1 - instabilityProb A P hn ε := by linarith [hstab.2]
  exact lem_avoid_coord T hn le_rfl hδ hstab hvalid Prod.snd measurable_snd y Q hQ_null 0 N_ℓ
    (fun c hc ↦ by
      rw [pow_zero, ENNReal.ofReal_one, one_smul]
      exact le_of_eq (mixtureMeasure_map_fst_eq hc hQ_fst).symm)
    (fun t _ hlt ↦ by
      have hmul := (lt_div_iff₀ h1_sub_star).mp hlt
      rw [add_zero]
      linarith)
    (fun c hc0 hc1 A' ↦
      testPower_le_inv_pow_mul_testPower_mixture_of_map_fst T A' hc0 hc1 hQ_fst N_ℓ N_u)

private theorem lem_X_aux {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] {B_train : ℝ} (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ}
    (hδn : δ * (1 + 1 / (Real.exp 1 * (n : ℝ))) < 1)
    (hstab : IsAlgStable A P hn ε δ) {N_ℓ N_u : ℕ}
    (hvalid : ∀ (P' : Measure (X × Y)) [IsProbabilityMeasure P'] (A' : Algorithm X Y),
      A'.IsSymmetric → (A.IsDeterministic → A'.IsDeterministic) →
      ¬ IsAlgStable A' P' hn ε δ → testPower T A' P' N_ℓ N_u ≤ α)
    (x : X) :
    (testMeasure P N_ℓ N_u).real {ω | T.output A ω = true ∧
      ∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) →
        D.1 = n → ∀ i, (D.2 i).1 ≠ x} ≤
      α * ((1 - instabilityProb A P hn ε) /
        (1 - δ * (1 + 1 / (Real.exp 1 * (n : ℝ))))) ^ (((N_ℓ + N_u : ℕ) : ℝ) / (n : ℝ)) := by
  let δ_star := instabilityProb A P hn ε
  have hδ_star_nonneg : 0 ≤ δ_star := instabilityProb_nonneg A P hn ε
  have hδ_star_le : δ_star ≤ δ := hstab.2
  have hδ0 : 0 ≤ δ := hδ_star_nonneg.trans hδ_star_le
  have hδ_le_tilde : δ ≤ δ * (1 + 1 / (Real.exp 1 * (n : ℝ))) :=
    le_mul_of_one_le_right hδ0 (by linarith [show 0 < 1 / (Real.exp 1 * (n : ℝ)) by positivity])
  have h1_sub_star : 0 < 1 - δ_star := by linarith
  let Q : Measure (X × Y) := (Measure.dirac x).prod (P.map Prod.snd)
  have hQ_null : Q (Prod.fst ⁻¹' ({x}ᶜ : Set X)) = 0 := by
    have hpre : Prod.fst ⁻¹' ({x}ᶜ : Set X) = ({x}ᶜ : Set X) ×ˢ (Set.univ : Set Y) := by ext p; simp
    rw [hpre, Measure.prod_prod]
    simp
  exact lem_avoid_coord T hn hδ_le_tilde hδn hstab hvalid Prod.fst measurable_fst x Q hQ_null
    1 (N_ℓ + N_u)
    (fun c _ ↦ by
      rw [pow_one, ← measure_map_smul _ _ measurable_fst]
      refine Measure.map_mono ?_ measurable_fst
      rw [mixtureMeasure_def]
      exact le_add_of_nonneg_left (Measure.zero_le _))
    (fun t ht hlt ↦ by
      have hexp := real_pow_mul_one_sub_le_inv_exp_mul ⟨ht.1.le, ht.2.le⟩ hn
      have hterm : (t ^ n * (1 - t)) * δ_star ≤ δ * (1 / (Real.exp 1 * (n : ℝ))) := by
        calc (t ^ n * (1 - t)) * δ_star
            ≤ (1 / (Real.exp 1 * (n : ℝ))) * δ :=
              mul_le_mul hexp hδ_star_le hδ_star_nonneg (by positivity)
          _ = δ * (1 / (Real.exp 1 * (n : ℝ))) := mul_comm _ _
      have hmul := (lt_div_iff₀ h1_sub_star).mp hlt
      have hring : (1 - t ^ n) + t ^ (n + 1) * δ_star =
          1 - t ^ n * (1 - δ_star) - (t ^ n * (1 - t)) * δ_star := by ring
      have htilde : δ * (1 + 1 / (Real.exp 1 * (n : ℝ))) =
          δ + δ * (1 / (Real.exp 1 * (n : ℝ))) := by ring
      linarith)
    (fun c hc0 hc1 A' ↦ testPower_le_inv_pow_mul_testPower_mixture T A' hc0 hc1 Q P N_ℓ N_u)

private theorem lem_X_at_zero_samples_aux {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] {B_train : ℝ} (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδ : δ < 1)
    (hstab : IsAlgStable A P hn ε δ)
    (hvalid : ∀ (P' : Measure (X × Y)) [IsProbabilityMeasure P'] (A' : Algorithm X Y),
      A'.IsSymmetric → (A.IsDeterministic → A'.IsDeterministic) →
      ¬ IsAlgStable A' P' hn ε δ → testPower T A' P' 0 0 ≤ α)
    (x : X) :
    (testMeasure P 0 0).real {ω | T.output A ω = true ∧
      ∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) →
        D.1 = n → ∀ i, (D.2 i).1 ≠ x} ≤ α := by
  classical
  let A' : Algorithm X Y := avoidCoordAlg A ε n Prod.fst measurable_fst x
  have hA'_sym : A'.IsSymmetric := avoidCoordAlg_isSymmetric hstab.1 ε n Prod.fst measurable_fst x
  have hA'_det : A.IsDeterministic → A'.IsDeterministic :=
    fun hdet ↦ avoidCoordAlg_isDeterministic hdet ε n Prod.fst measurable_fst x
  let Q : Measure (X × Y) := (Measure.dirac x).prod (P.map Prod.snd)
  have hinstab_one : instabilityProb A' Q hn ε = 1 := by
    let S' := {ω : (Fin (n + 1) → X × Y) × Set.Icc (0 : ℝ) 1 | ε < predDiff A' hn ω}
    have hS'_meas : MeasurableSet S' :=
      measurableSet_lt measurable_const (measurable_predDiff A' hn)
    let i₀ : Fin n := ⟨0, by omega⟩
    let Bad := {D : Fin (n + 1) → X × Y | D i₀.castSucc ∈ ({x}ᶜ : Set X) ×ˢ (Set.univ : Set Y)} ×ˢ
      (Set.univ : Set (Set.Icc (0 : ℝ) 1))
    have hcompl_sub : S'ᶜ ⊆ Bad := by
      rintro ⟨D, ξ⟩ hnot
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, S'] at hnot
      refine ⟨?_, Set.mem_univ ξ⟩
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_compl_iff, Set.mem_singleton_iff,
        Set.mem_univ, and_true]
      intro hx
      have hD : ∃ i : Fin n, (trainPrefixN n D i).1 = x := ⟨i₀, hx⟩
      have hgt : ε < predDiff A' hn (D, ξ) := by
        rw [predDiff_def, congrFun (avoidCoordAlg_run_on A ε n Prod.fst measurable_fst x hD ξ) _]
        exact adversarialBaseAlg_predDiff_gt_eps A ε hn
          (congrFun (avoidCoordAlg_run_pred A ε hn Prod.fst measurable_fst x _ ξ) _)
      exact not_lt_of_ge hnot hgt
    have hBad_null : stabMeasure Q n Bad = 0 := by
      rw [stabMeasure_def, Measure.prod_prod]
      have hnull1 : (Measure.pi (fun _ : Fin (n + 1) ↦ Q))
          {D : Fin (n + 1) → X × Y | D i₀.castSucc ∈ ({x}ᶜ : Set X) ×ˢ (Set.univ : Set Y)} = 0 := by
        refine pi_eval_null Q (n + 1) i₀.castSucc ?_
        rw [Measure.prod_prod]; simp
      rw [hnull1, zero_mul]
    rw [instabilityProb_def, Measure.real_def]
    change (stabMeasure Q n S').toReal = 1
    rw [← compl_compl S', measure_compl hS'_meas.compl (measure_ne_top _ _), measure_univ,
      measure_mono_null hcompl_sub hBad_null, tsub_zero, ENNReal.toReal_one]
  have hnot_stab : ¬ IsAlgStable A' Q hn ε δ := by
    rw [isAlgStable_iff, not_and_or, not_le, hinstab_one]
    exact Or.inr hδ
  have htm_eq : testMeasure P 0 0 = testMeasure Q 0 0 := by
    rw [testMeasure_def, testMeasure_def,
      probMeasure_subsingleton_eq (Measure.pi (fun _ : Fin 0 ↦ P)) (Measure.pi (fun _ : Fin 0 ↦ Q)),
      probMeasure_subsingleton_eq (Measure.pi (fun _ : Fin 0 ↦ P.map Prod.fst))
        (Measure.pi (fun _ : Fin 0 ↦ Q.map Prod.fst))]
  let E_x : Set (TestSample X Y 0 0) :=
    {ω | T.output A ω = true ∧ ∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) →
      D.1 = n → ∀ i, (D.2 i).1 ≠ x}
  calc (testMeasure P 0 0).real E_x
      ≤ (testMeasure P 0 0).real {ω | T.output A' ω = true} :=
        measureReal_mono (avoidCoordAlg_output_congr T A ε n Prod.fst measurable_fst x)
    _ = testPower T A' Q 0 0 := by rw [testPower_def, htm_eq]
    _ ≤ α := hvalid Q A' hA'_sym hA'_det hnot_stab

/-- **Response-avoiding perturbation lemma**: for any valid black-box test
$\hat{T}$, $(\epsilon, \delta)$-stable $(\mathcal{A}, P, n)$, and $y \in \mathcal{Y}$,
$\mathbb{P}_P\{\hat{T} = 1; \mathcal{E}_y\} \le
\alpha ((1 - \delta^*_\epsilon) / (1 - \delta))^{N_\ell / n}$. -/
theorem lem_Y {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {B_train : ℝ} (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδ : δ < 1)
    (hstab : IsAlgStable A P hn ε δ)
    (hT : IsAssumpFreeValid T n hn ε δ α) {N_ℓ N_u : ℕ} (y : Y) :
    (testMeasure P N_ℓ N_u).real {ω | T.output A ω = true ∧ eventAvoidY T A ω y} ≤
      α * ((1 - instabilityProb A P hn ε) / (1 - δ)) ^ ((N_ℓ : ℝ) / (n : ℝ)) := by
  refine le_trans ?_ (lem_Y_aux T hn hδ hstab
    (fun P' _ A' hsym _ huns ↦ hT P' A' hsym huns N_ℓ N_u) y)
  exact measureReal_mono fun ω ⟨hout, havoid⟩ ↦ ⟨hout, fun r hr D ξ hq _ i ↦ havoid r hr D ξ hq i⟩

/-- Deterministic-validity counterpart of `lem_Y` under `IsAssumpFreeValidDeter` and
`A.IsDeterministic`. -/
theorem lem_Y_deter {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {B_train : ℝ} (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} (hdet : A.IsDeterministic) {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδ : δ < 1)
    (hstab : IsAlgStable A P hn ε δ)
    (hT : IsAssumpFreeValidDeter T n hn ε δ α) {N_ℓ N_u : ℕ} (y : Y) :
    (testMeasure P N_ℓ N_u).real {ω | T.output A ω = true ∧ eventAvoidY T A ω y} ≤
      α * ((1 - instabilityProb A P hn ε) / (1 - δ)) ^ ((N_ℓ : ℝ) / (n : ℝ)) := by
  refine le_trans ?_ (lem_Y_aux T hn hδ hstab
    (fun P' _ A' hsym hdet' huns ↦ hT P' A' hsym (hdet' hdet) huns N_ℓ N_u) y)
  exact measureReal_mono fun ω ⟨hout, havoid⟩ ↦ ⟨hout, fun r hr D ξ hq _ i ↦ havoid r hr D ξ hq i⟩

/-- **Feature-avoiding perturbation lemma**: when
$\delta(1 + 1 / (en)) < 1$, for any valid black-box test $\hat{T}$, $(\epsilon, \delta)$-stable
$(\mathcal{A}, P, n)$, and $x \in \mathcal{X}$,
$\mathbb{P}_P\{\hat{T} = 1; \mathcal{E}_x\} \le
\alpha ((1 - \delta^*_\epsilon) / (1 - \delta(1 + 1 / (en))))^{(N_\ell + N_u) / n}$. -/
theorem lem_X {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] {B_train : ℝ} (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ}
    (hδn : δ * (1 + 1 / (Real.exp 1 * (n : ℝ))) < 1)
    (hstab : IsAlgStable A P hn ε δ)
    (hT : IsAssumpFreeValid T n hn ε δ α) {N_ℓ N_u : ℕ} (x : X) :
    (testMeasure P N_ℓ N_u).real {ω | T.output A ω = true ∧ eventAvoidX T A ω x} ≤
      α * ((1 - instabilityProb A P hn ε) /
        (1 - δ * (1 + 1 / (Real.exp 1 * (n : ℝ))))) ^ (((N_ℓ + N_u : ℕ) : ℝ) / (n : ℝ)) := by
  refine le_trans ?_ (lem_X_aux T hn hδn hstab
    (fun P' _ A' hsym _ huns ↦ hT P' A' hsym huns N_ℓ N_u) x)
  exact measureReal_mono fun ω ⟨hout, havoid⟩ ↦ ⟨hout, fun r hr D ξ hq _ i ↦ havoid r hr D ξ hq i⟩

/-- Deterministic-validity counterpart of `lem_X` under `IsAssumpFreeValidDeter` and
`A.IsDeterministic`. -/
theorem lem_X_deter {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] {B_train : ℝ} (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} (hdet : A.IsDeterministic) {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ}
    (hδn : δ * (1 + 1 / (Real.exp 1 * (n : ℝ))) < 1)
    (hstab : IsAlgStable A P hn ε δ)
    (hT : IsAssumpFreeValidDeter T n hn ε δ α) {N_ℓ N_u : ℕ} (x : X) :
    (testMeasure P N_ℓ N_u).real {ω | T.output A ω = true ∧ eventAvoidX T A ω x} ≤
      α * ((1 - instabilityProb A P hn ε) /
        (1 - δ * (1 + 1 / (Real.exp 1 * (n : ℝ))))) ^ (((N_ℓ + N_u : ℕ) : ℝ) / (n : ℝ)) := by
  refine le_trans ?_ (lem_X_aux T hn hδn hstab
    (fun P' _ A' hsym hdet' huns ↦ hT P' A' hsym (hdet' hdet) huns N_ℓ N_u) x)
  exact measureReal_mono fun ω ⟨hout, havoid⟩ ↦ ⟨hout, fun r hr D ξ hq _ i ↦ havoid r hr D ξ hq i⟩

/-- Zero-sample specialization ($N_\ell = N_u = 0$) of the feature-avoiding perturbation bound,
valid for all $\delta < 1$. -/
theorem lem_X_at_zero_samples {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] {B_train : ℝ} (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδ : δ < 1)
    (hstab : IsAlgStable A P hn ε δ)
    (hT : IsAssumpFreeValid T n hn ε δ α) (x : X) :
    (testMeasure P 0 0).real {ω | T.output A ω = true ∧ eventAvoidX T A ω x} ≤ α := by
  refine le_trans ?_ (lem_X_at_zero_samples_aux T hn hδ hstab
    (fun P' _ A' hsym _ huns ↦ hT P' A' hsym huns 0 0) x)
  exact measureReal_mono fun ω ⟨hout, havoid⟩ ↦ ⟨hout, fun r hr D ξ hq _ i ↦ havoid r hr D ξ hq i⟩

/-- Deterministic-validity zero-sample feature-avoiding bound. -/
theorem lem_X_at_zero_samples_deter {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] {B_train : ℝ} (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} (hdet : A.IsDeterministic) {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδ : δ < 1)
    (hstab : IsAlgStable A P hn ε δ)
    (hT : IsAssumpFreeValidDeter T n hn ε δ α) (x : X) :
    (testMeasure P 0 0).real {ω | T.output A ω = true ∧ eventAvoidX T A ω x} ≤ α := by
  refine le_trans ?_ (lem_X_at_zero_samples_aux T hn hδ hstab
    (fun P' _ A' hsym hdet' huns ↦ hT P' A' hsym (hdet' hdet) huns 0 0) x)
  exact measureReal_mono fun ω ⟨hout, havoid⟩ ↦ ⟨hout, fun r hr D ξ hq _ i ↦ havoid r hr D ξ hq i⟩

end PerturbationLemmas

end Papers.arxiv_2405_15107
