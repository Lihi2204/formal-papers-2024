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

public import Papers.arxiv_2407_09324.CorollaryAndRemarks

import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Joint Non-Vacuity Witnesses for Privacy Gap, Remarks, and Theorem 1

Constructs explicit non-degenerate probability models and protocol executions jointly witnessing
all hypotheses and non-trivial mutual-information inequalities for Corollary 1, Remark 3, Remark
5, Theorem 1, Gaussian
AWGN convergence, and single-sample logistic regression under standard
Lean axioms.

## Source correspondence

* `\label{cor.mi}`, `\label{eq.miGap}` (`main.tex:432-441`): `exists_privacyGap_pos_threeNode`.
* `\label{rm.dpcase}` (`main.tex:446-448`): `exists_rm_dpcase_gap_zero_twoNode`.
* `\label{rm.graVh1}` (`main.tex:537-539`): `exists_rm_graVh1_strict_mono_threeNode`.
* `\label{thm_pas2}` (`main.tex:398-412`): `exists_thm_pas2_upper_bound_nonvacuous`,
  `exists_thm_pas2_gaussian_nonvacuous`.
* `\label{sec:experimentI}` (`main.tex:484-488`): `exists_logistic_cor_mi_gap_eq_zero_nonvacuous`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2407_09324

section WitnessHelpers

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (Prod.fst : α × β → α) ⟂ᵢ[μ.prod ν] Prod.snd := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable]
  have hid : (fun p : α × β ↦ (p.1, p.2)) = id := rfl
  rw [hid, Measure.map_id, ← Measure.fst, ← Measure.snd, Measure.fst_prod, Measure.snd_prod]

private lemma mutualInfoRV_self_uniformBool {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Bool} (hX : Measurable X)
    (hlaw : P.map X = uniformBoolMeasure) :
    mutualInfoRV X X P = ENNReal.ofReal (Real.log 2) := by
  have hmap : P.map (fun ω ↦ (X ω, X ω)) = diagonalBoolMeasure := by
    have hcomp : (fun ω ↦ (X ω, X ω)) = (fun b : Bool ↦ (b, b)) ∘ X := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) hX, hlaw, diagonalBoolMeasure_def]
  rw [mutualInfoRV_def, hmap, mutualInfo_diagonalBoolMeasure]

private lemma measure_map_singleton_of_fintype {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β] [DecidableEq β]
    (P : Measure α) (f : α → β) (y : β) :
    (P.map f) {y} = ∑ x : α, if f x = y then P {x} else 0 := by
  classical
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton y)]
  have hpre : f ⁻¹' {y} = ↑(Finset.univ.filter (fun x : α ↦ f x = y)) := by
    ext x; simp
  rw [hpre, ← sum_measure_singleton, Finset.sum_filter]

private lemma uniformBoolProd_singleton (p : Bool × Bool) :
    (uniformBoolMeasure.prod uniformBoolMeasure) {p} = (4 : ℝ≥0∞)⁻¹ := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

private lemma uniformBoolTriple_singleton (p : (Bool × Bool) × Bool) :
    ((uniformBoolMeasure.prod uniformBoolMeasure).prod uniformBoolMeasure) {p} =
      (8 : ℝ≥0∞)⁻¹ := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolProd_singleton,
    uniformBoolMeasure_singleton, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

private noncomputable def boolSum3 (p : Bool × Bool) : Fin 3 :=
  (if p.1 then 1 else 0) + (if p.2 then 1 else 0)

private lemma mutualInfoRV_fst_boolSum3 :
    mutualInfoRV (Prod.fst : Bool × Bool → Bool) boolSum3
      (uniformBoolMeasure.prod uniformBoolMeasure) =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log 2) := by
  let P2 : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  let μ : Measure (Bool × Fin 3) := P2.map (fun p ↦ (p.1, boolSum3 p))
  have hfst : μ.fst = uniformBoolMeasure := by
    have h1 : μ.fst = P2.map Prod.fst :=
      Measure.fst_map_prodMk measurable_fst Measurable.of_discrete
    rw [h1, ← Measure.fst, Measure.fst_prod]
  have hsnd_sing : ∀ s : Fin 3, μ.snd {s} = if s = 1 then (2 : ℝ≥0∞)⁻¹ else (4 : ℝ≥0∞)⁻¹ := by
    intro s
    have h2 : μ.snd = P2.map boolSum3 :=
      Measure.snd_map_prodMk measurable_fst Measurable.of_discrete
    rw [h2, measure_map_singleton_of_fintype]
    have h4_half : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← two_mul,
        ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    fin_cases s
    · simp [boolSum3, uniformBoolProd_singleton, P2, Fintype.sum_prod_type]
    · simp [boolSum3, uniformBoolProd_singleton, P2, Fintype.sum_prod_type, h4_half]
    · simp [boolSum3, uniformBoolProd_singleton, P2, Fintype.sum_prod_type]
  have hμ_sing : ∀ p : Bool × Fin 3, μ {p} =
      if (p.1 = false ∧ p.2 = 0) ∨ (p.1 = false ∧ p.2 = 1) ∨
          (p.1 = true ∧ p.2 = 1) ∨ (p.1 = true ∧ p.2 = 2)
      then (4 : ℝ≥0∞)⁻¹ else 0 := by
    intro ⟨b, s⟩
    rw [measure_map_singleton_of_fintype]
    cases b <;> fin_cases s <;>
      simp [boolSum3, uniformBoolProd_singleton, P2, Fintype.sum_prod_type]
  have hne : ∀ p : Bool × Fin 3, (μ.fst.prod μ.snd) {p} ≠ 0 := by
    intro ⟨b, s⟩
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, hfst,
      uniformBoolMeasure_singleton, hsnd_sing]
    cases b <;> fin_cases s <;> simp
  have hprod_real : ∀ (b : Bool) (s : Fin 3),
      (μ.fst.prod μ.snd).real {(b, s)} =
        if s = 1 then (1 / 4 : ℝ) else (1 / 8 : ℝ) := by
    intro b s
    rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, hfst,
      uniformBoolMeasure_singleton, hsnd_sing]
    cases b <;> fin_cases s <;> simp [ENNReal.toReal_inv] <;> norm_num
  have hμ_real : ∀ (b : Bool) (s : Fin 3),
      μ.real {(b, s)} =
        if (b = false ∧ s = 0) ∨ (b = false ∧ s = 1) ∨
            (b = true ∧ s = 1) ∨ (b = true ∧ s = 2)
        then (1 / 4 : ℝ) else 0 := by
    intro b s
    rw [Measure.real, hμ_sing (b, s)]
    cases b <;> fin_cases s <;> simp [ENNReal.toReal_inv]
  rw [mutualInfoRV_def]
  change mutualInfo μ = _
  rw [mutualInfo_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton hne]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three,
    hμ_real, hprod_real]
  norm_num
  rw [← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

private lemma half_log2_pos : 0 < ENNReal.ofReal ((1 / 2 : ℝ) * Real.log 2) := by
  rw [ENNReal.ofReal_pos]
  exact mul_pos (by norm_num) (Real.log_pos one_lt_two)

private lemma half_log2_lt_log2 :
    ENNReal.ofReal ((1 / 2 : ℝ) * Real.log 2) < ENNReal.ofReal (Real.log 2) :=
  (ENNReal.ofReal_lt_ofReal_iff (Real.log_pos one_lt_two)).mpr
    (by linarith [Real.log_pos one_lt_two])

private lemma threeQuarter_log2_lt_log2 :
    ENNReal.ofReal ((3 / 4 : ℝ) * Real.log 2) < ENNReal.ofReal (Real.log 2) :=
  (ENNReal.ofReal_lt_ofReal_iff (Real.log_pos one_lt_two)).mpr
    (by linarith [Real.log_pos one_lt_two])

private lemma path3_honestComponentNodes_eq
    (C : HonestComponent (SimpleGraph.pathGraph 3) ({0, 1} : Finset (Fin 3))) :
    honestComponentNodes (SimpleGraph.pathGraph 3) ({0, 1} : Finset (Fin 3)) C = {0, 1} := by
  obtain ⟨⟨v, hv⟩, hrep⟩ := Quot.exists_rep C
  have hrep' : (honestSubgraph (SimpleGraph.pathGraph 3)
      ({0, 1} : Finset (Fin 3))).connectedComponentMk ⟨v, hv⟩ = C := hrep
  have hadj01 : (honestSubgraph (SimpleGraph.pathGraph 3) ({0, 1} : Finset (Fin 3))).Adj
      ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    rw [honestSubgraph_adj, SimpleGraph.pathGraph_adj]; decide
  have hC : (honestSubgraph (SimpleGraph.pathGraph 3)
      ({0, 1} : Finset (Fin 3))).connectedComponentMk ⟨v, hv⟩ =
      (honestSubgraph (SimpleGraph.pathGraph 3) {0, 1}).connectedComponentMk
      ⟨0, by decide⟩ := by
    fin_cases v
    · rfl
    · exact (SimpleGraph.ConnectedComponent.sound hadj01.reachable).symm
    · simp at hv
  rw [← hrep', hC]
  ext j
  rw [mem_honestComponentNodes]
  fin_cases j
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨by decide, rfl⟩⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦
      ⟨by decide, (SimpleGraph.ConnectedComponent.sound hadj01.reachable).symm⟩⟩
  · exact ⟨fun ⟨hj, _⟩ ↦ absurd hj (by decide), fun hj ↦ absurd hj (by decide)⟩

private lemma bot3_honestComponentNodes_eq (k : Fin 3) (hk : k ∈ ({0, 1} : Finset (Fin 3))) :
    honestComponentNodes (⊥ : SimpleGraph (Fin 3)) ({0, 1} : Finset (Fin 3))
        ((honestSubgraph (⊥ : SimpleGraph (Fin 3)) {0, 1}).connectedComponentMk ⟨k, hk⟩) =
      {k} := by
  ext j
  rw [mem_honestComponentNodes]
  refine ⟨fun ⟨hj, hC⟩ ↦ ?_, fun hj ↦ ?_⟩
  · obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hC
    cases w with
    | nil => simp
    | cons hadj _ => rw [honestSubgraph_adj] at hadj; exact absurd hadj (by simp)
  · rcases Finset.mem_singleton.mp hj with rfl
    exact ⟨hk, rfl⟩

private def threeNodeX (p : Bool × Bool) (j : Fin 3) : Bool :=
  if j = 0 then p.1 else if j = 1 then p.2 else false

private def threeNodeW (_ : Bool × Bool) (_ : ℕ) (_ : Fin 3) : ℝ := 0

private def threeNodeGrad (p : Bool × Bool) (_ : ℕ) (j : Fin 3) : ℝ :=
  if j = 0 then (if p.1 then 1 else 0) else if j = 1 then (if p.2 then 1 else 0) else 0

private lemma threeNode_cfl_mi :
    let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
    let honest : Finset (Fin 3) := {0, 1}
    mutualInfoRV (fun ω ↦ threeNodeX ω 0)
        (fun ω ↦ cflObs honest 0 (threeNodeX ω) (threeNodeW ω) (threeNodeGrad ω)) P =
      ENNReal.ofReal (Real.log 2) := by
  intro P honest
  have hX : Measurable threeNodeX := Measurable.of_discrete
  have hW : Measurable threeNodeW := measurable_const
  have hg : Measurable threeNodeGrad := Measurable.of_discrete
  let g₁ : Bool × Bool → CflObsSpace (Fin 3) Bool ℝ honest 0 := fun p ↦
    cflObs honest 0 (threeNodeX p) (threeNodeW p) (threeNodeGrad p)
  let g₂ : CflObsSpace (Fin 3) Bool ℝ honest 0 → Bool × Bool := fun obs ↦
    (if obs.2.2 0 0 = 1 then true else false, if obs.2.2 0 1 = 1 then true else false)
  have hm0 : Measurable fun obs : CflObsSpace (Fin 3) Bool ℝ honest 0 ↦ obs.2.2 0 0 :=
    (measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd))
  have hm1 : Measurable fun obs : CflObsSpace (Fin 3) Bool ℝ honest 0 ↦ obs.2.2 0 1 :=
    (measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd))
  have hg₂ : Measurable g₂ :=
    (Measurable.ite ((measurableSet_singleton (1 : ℝ)).preimage hm0) measurable_const
      measurable_const).prodMk
      (Measurable.ite ((measurableSet_singleton (1 : ℝ)).preimage hm1) measurable_const
        measurable_const)
  have hX0_eq : (fun ω : Bool × Bool ↦ threeNodeX ω 0) = Prod.fst := rfl
  have hcfl_eq : mutualInfoRV (fun ω ↦ threeNodeX ω 0)
      (fun ω ↦ cflObs honest 0 (threeNodeX ω) (threeNodeW ω) (threeNodeGrad ω)) P =
      mutualInfoRV (Prod.fst : Bool × Bool → Bool) id P := by
    rw [hX0_eq]
    exact mutualInfoRV_eq_of_ae_factors measurable_fst.aemeasurable measurable_id.aemeasurable
      (Measurable.cflObs hX hW hg).aemeasurable (g₁ := g₁) (Measurable.cflObs hX hW hg) hg₂
      Filter.EventuallyEq.rfl (Filter.Eventually.of_forall fun ⟨b₀, b₁⟩ ↦ by
        dsimp [Function.comp_apply, g₂]; rw [cflObs_def]
        cases b₀ <;> cases b₁ <;> simp [threeNodeGrad])
  have hid_eq : mutualInfoRV (Prod.fst : Bool × Bool → Bool) id P =
      mutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.fst P := by
    have hid : (id : Bool × Bool → Bool × Bool) = fun p ↦ (p.1, p.2) := rfl
    rw [hid]
    exact mutualInfoRV_prod_eq_left_of_indepFun measurable_fst.aemeasurable
      measurable_fst.aemeasurable measurable_snd.aemeasurable
      ((indepFun_fst_snd_prod uniformBoolMeasure uniformBoolMeasure).symm.comp
        measurable_id (measurable_id.prodMk measurable_id))
  rw [hcfl_eq, hid_eq]
  exact mutualInfoRV_self_uniformBool measurable_fst (by rw [← Measure.fst, Measure.fst_prod])

private lemma threeNode_path3_low_mi :
    let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
    let G := SimpleGraph.pathGraph 3
    let honest : Finset (Fin 3) := {0, 1}
    mutualInfoRV (fun ω ↦ threeNodeX ω 0)
        (fun ω ↦ dflLowerObs G honest 0 (threeNodeX ω) (threeNodeW ω) (threeNodeGrad ω)) P =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log 2) := by
  intro P G honest
  have hX : Measurable threeNodeX := Measurable.of_discrete
  have hW : Measurable threeNodeW := measurable_const
  have hg : Measurable threeNodeGrad := Measurable.of_discrete
  let C₀ : HonestComponent G honest :=
    (honestSubgraph G honest).connectedComponentMk ⟨0, by decide⟩
  let φ₁ : Fin 3 → DflLowerObsSpace G Bool ℝ honest 0 := fun s ↦
    (fun _ ↦ false, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ (s.1 : ℝ))
  let φ₂ : DflLowerObsSpace G Bool ℝ honest 0 → Fin 3 := fun obs ↦
    if obs.2.2.2.2 0 C₀ = 0 then 0 else if obs.2.2.2.2 0 C₀ = 1 then 1 else 2
  have hmC : Measurable fun obs : DflLowerObsSpace G Bool ℝ honest 0 ↦ obs.2.2.2.2 0 C₀ :=
    (measurable_pi_apply C₀).comp ((measurable_pi_apply 0).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hφ₂ : Measurable φ₂ :=
    Measurable.ite ((measurableSet_singleton (0 : ℝ)).preimage hmC) measurable_const
      (Measurable.ite ((measurableSet_singleton (1 : ℝ)).preimage hmC) measurable_const
        measurable_const)
  have heq1 : (fun ω ↦ dflLowerObs G honest 0 (threeNodeX ω) (threeNodeW ω) (threeNodeGrad ω)) =
      φ₁ ∘ boolSum3 := by
    funext ⟨b₀, b₁⟩
    dsimp only [Function.comp_apply, φ₁, boolSum3]
    rw [dflLowerObs_def]
    refine Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun _ ↦ funext fun _ ↦ rfl)
      (Prod.ext (funext fun _ ↦ funext fun j ↦ ?_)
        (Prod.ext (funext fun t ↦ Fin.elim0 t) (funext fun _ ↦ funext fun C ↦ ?_))))
    · have hj2 : j.1 = 2 := by have := j.2; fin_cases j; simp_all [honest]
      simp [threeNodeX, hj2]
    · have hj2 : j.1 = 2 := by have := j.2; fin_cases j; simp_all [honest]
      simp [threeNodeGrad, hj2]
    · dsimp only
      rw [path3_honestComponentNodes_eq C, Finset.sum_pair (by decide)]
      cases b₀ <;> cases b₁ <;> simp [threeNodeGrad]; norm_num
  have heq2 : boolSum3 =
      φ₂ ∘ fun ω ↦ dflLowerObs G honest 0 (threeNodeX ω) (threeNodeW ω) (threeNodeGrad ω) := by
    funext ⟨b₀, b₁⟩
    dsimp only [Function.comp_apply, φ₂, boolSum3]
    rw [dflLowerObs_def]
    dsimp only
    let s0 := ∑ j ∈ honestComponentNodes G honest C₀, threeNodeGrad (b₀, b₁) (0 : Fin 1) j
    have hs0 : s0 = (if b₀ then 1 else 0) + (if b₁ then 1 else 0) := by
      dsimp only [s0]
      rw [path3_honestComponentNodes_eq C₀, Finset.sum_pair (by decide)]
      simp [threeNodeGrad]
    change _ = if s0 = 0 then (0 : Fin 3) else if s0 = 1 then 1 else 2
    rw [hs0]
    cases b₀ <;> cases b₁ <;> norm_num
  have hX0_eq : (fun ω : Bool × Bool ↦ threeNodeX ω 0) = Prod.fst := rfl
  rw [hX0_eq, mutualInfoRV_eq_of_ae_factors measurable_fst.aemeasurable
    Measurable.of_discrete.aemeasurable (Measurable.dflLowerObs hX hW hg).aemeasurable
    measurable_from_top hφ₂ (Filter.Eventually.of_forall (congrFun heq1))
    (Filter.Eventually.of_forall (congrFun heq2))]
  exact mutualInfoRV_fst_boolSum3

private def pas2WitnessQ : (Bool × Bool) × Bool → Fin 7
  | ((false, false), false) => 0
  | ((false, false), true)  => 1
  | ((false, true),  true)  => 2
  | ((true,  false), false) => 3
  | ((true,  true),  false) => 4
  | ((true,  true),  true)  => 5
  | ((false, true),  false) => 6
  | ((true,  false), true)  => 6

private lemma mutualInfoRV_fst_fst_pas2WitnessQ :
    let P3 : Measure ((Bool × Bool) × Bool) :=
      (uniformBoolMeasure.prod uniformBoolMeasure).prod uniformBoolMeasure
    mutualInfoRV (fun ω : (Bool × Bool) × Bool ↦ ω.1.1) pas2WitnessQ P3 =
      ENNReal.ofReal ((3 / 4 : ℝ) * Real.log 2) := by
  intro P3
  let μ : Measure (Bool × Fin 7) := P3.map (fun ω ↦ (ω.1.1, pas2WitnessQ ω))
  have hfst : μ.fst = uniformBoolMeasure := by
    have h1 : μ.fst = P3.map (fun ω : (Bool × Bool) × Bool ↦ ω.1.1) :=
      Measure.fst_map_prodMk (measurable_fst.comp measurable_fst) Measurable.of_discrete
    have hcomp : (fun ω : (Bool × Bool) × Bool ↦ ω.1.1) = Prod.fst ∘ Prod.fst := rfl
    have hP3_fst : P3.map Prod.fst = uniformBoolMeasure.prod uniformBoolMeasure := by
      rw [← Measure.fst, Measure.fst_prod]
    rw [h1, hcomp, ← Measure.map_map measurable_fst measurable_fst, hP3_fst, ← Measure.fst,
      Measure.fst_prod]
  have hsnd_sing : ∀ k : Fin 7,
      μ.snd {k} = if k = 6 then (4 : ℝ≥0∞)⁻¹ else (8 : ℝ≥0∞)⁻¹ := by
    intro k
    have h2 : μ.snd = P3.map pas2WitnessQ :=
      Measure.snd_map_prodMk (measurable_fst.comp measurable_fst) Measurable.of_discrete
    rw [h2, measure_map_singleton_of_fintype]
    have h8_quarter : (8 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
      rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← two_mul,
        ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    fin_cases k <;>
      first
      | (simp [pas2WitnessQ, uniformBoolTriple_singleton, P3, Fintype.sum_prod_type]; done)
      | simp [pas2WitnessQ, uniformBoolTriple_singleton, P3, Fintype.sum_prod_type, h8_quarter]
  have hμ_sing : ∀ p : Bool × Fin 7, μ {p} =
      if (p.1 = false ∧ (p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2 ∨ p.2 = 6)) ∨
          (p.1 = true ∧ (p.2 = 3 ∨ p.2 = 4 ∨ p.2 = 5 ∨ p.2 = 6))
      then (8 : ℝ≥0∞)⁻¹ else 0 := by
    intro ⟨b, k⟩
    rw [measure_map_singleton_of_fintype]
    cases b <;> fin_cases k <;>
      simp [pas2WitnessQ, uniformBoolTriple_singleton, P3, Fintype.sum_prod_type]
  have hne : ∀ p : Bool × Fin 7, (μ.fst.prod μ.snd) {p} ≠ 0 := by
    intro ⟨b, k⟩
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, hfst,
      uniformBoolMeasure_singleton, hsnd_sing]
    cases b <;> fin_cases k <;> simp
  have hprod_real : ∀ (b : Bool) (k : Fin 7),
      (μ.fst.prod μ.snd).real {(b, k)} =
        if k = 6 then (1 / 8 : ℝ) else (1 / 16 : ℝ) := by
    intro b k
    rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, hfst,
      uniformBoolMeasure_singleton, hsnd_sing]
    cases b <;> fin_cases k <;> simp [ENNReal.toReal_inv] <;> norm_num
  have hμ_real : ∀ (b : Bool) (k : Fin 7),
      μ.real {(b, k)} =
        if (b = false ∧ (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 6)) ∨
            (b = true ∧ (k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6))
        then (1 / 8 : ℝ) else 0 := by
    intro b k
    rw [Measure.real, hμ_sing (b, k)]
    cases b <;> fin_cases k <;> simp [ENNReal.toReal_inv]
  have hfin7 : ∀ f : Fin 7 → ℝ,
      ∑ k : Fin 7, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := fun f ↦ by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) = _; ring
  rw [mutualInfoRV_def]
  change mutualInfo μ = _
  rw [mutualInfo_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton hne]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hfin7, hμ_real, hprod_real]
  norm_num
  rw [← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

end WitnessHelpers

section JointWitnesses

/-- **Corollary 1 non-vacuity and strict positive privacy gap witness**: on the 3-node path graph
`0 - 1 - 2` with `honest = {0, 1}` and independent uniform `Bool` data `(X_0, X_1)`,
`I(X_0; dflLowerObs) = (1/2) log 2 > 0`, `I(X_0; cflObs) = log 2 < ∞`, and the Corollary 1
conditional mutual information privacy gap is strictly positive (`(1/2) log 2`). -/
theorem exists_privacyGap_pos_threeNode :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Fin 3 → Bool) (W gradVal : Ω → ℕ → Fin 3 → ℝ),
      let G := SimpleGraph.pathGraph 3
      let honest : Finset (Fin 3) := {0, 1}
      Measurable X ∧ Measurable W ∧ Measurable gradVal ∧
      0 < mutualInfoRV (fun ω ↦ X ω 0)
        (fun ω ↦ dflLowerObs G honest 0 (X ω) (W ω) (gradVal ω)) P ∧
      mutualInfoRV (fun ω ↦ X ω 0)
        (fun ω ↦ dflLowerObs G honest 0 (X ω) (W ω) (gradVal ω)) P <
        mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ cflObs honest 0 (X ω) (W ω) (gradVal ω)) P ∧
      mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ cflObs honest 0 (X ω) (W ω) (gradVal ω)) P =
        ENNReal.ofReal (Real.log 2) ∧
      mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ cflObs honest 0 (X ω) (W ω) (gradVal ω)) P ≠ ∞ ∧
      0 < condMutualInfoRV (fun ω ↦ X ω 0)
        (fun ω (t : Fin 1) (j : {j : Fin 3 // j ∈ honest}) ↦ gradVal ω t.1 j.1)
        (fun ω ↦ dflLowerObs G honest 0 (X ω) (W ω) (gradVal ω)) P ∧
      0 < condMutualInfoRV (fun ω ↦ X ω 0)
        (fun ω (t : Fin 1) (j : {j : Fin 3 // j ∈ honest}) ↦ gradVal ω t.1 j.1)
        (fun ω ↦ dflLowerNoCorruptGradObs G honest 0 (X ω) (W ω) (gradVal ω)) P := by
  let Ω := Bool × Bool
  let P : Measure Ω := uniformBoolMeasure.prod uniformBoolMeasure
  have hP : IsProbabilityMeasure P := inferInstance
  let G := SimpleGraph.pathGraph 3
  let honest : Finset (Fin 3) := {0, 1}
  have hX : Measurable threeNodeX := Measurable.of_discrete
  have hW : Measurable threeNodeW := measurable_const
  have hg : Measurable threeNodeGrad := Measurable.of_discrete
  have hcfl_mi := threeNode_cfl_mi
  have hlow_mi := threeNode_path3_low_mi
  have hcfl_fin : mutualInfoRV (fun ω ↦ threeNodeX ω 0)
      (fun ω ↦ cflObs honest 0 (threeNodeX ω) (threeNodeW ω) (threeNodeGrad ω)) P ≠ ∞ := by
    rw [hcfl_mi]; exact ENNReal.ofReal_ne_top
  have hdec := cflObs_mi_eq_dflLower_add_gap (P := P) G honest 0 hX hW hg 0
  have hgap_pos : 0 < condMutualInfoRV (fun ω ↦ threeNodeX ω 0)
      (fun ω (t : Fin 1) (j : {j : Fin 3 // j ∈ honest}) ↦ threeNodeGrad ω t.1 j.1)
      (fun ω ↦ dflLowerObs G honest 0 (threeNodeX ω) (threeNodeW ω) (threeNodeGrad ω)) P := by
    rw [pos_iff_ne_zero]
    intro hz
    rw [hz, add_zero, hcfl_mi, hlow_mi] at hdec
    exact half_log2_lt_log2.ne' hdec
  have hno_cor : condMutualInfoRV (fun ω ↦ threeNodeX ω 0)
      (fun ω (t : Fin 1) (j : {j : Fin 3 // j ∈ honest}) ↦ threeNodeGrad ω t.1 j.1)
      (fun ω ↦ dflLowerNoCorruptGradObs G honest 0 (threeNodeX ω) (threeNodeW ω)
        (threeNodeGrad ω)) P =
      condMutualInfoRV (fun ω ↦ threeNodeX ω 0)
        (fun ω (t : Fin 1) (j : {j : Fin 3 // j ∈ honest}) ↦ threeNodeGrad ω t.1 j.1)
        (fun ω ↦ dflLowerObs G honest 0 (threeNodeX ω) (threeNodeW ω) (threeNodeGrad ω)) P :=
    (condMutualInfoRV_dflLowerObs_eq_noCorruptGrad G honest 0 (fun _ _ _ ↦ (0 : ℝ)) hX hW hg
      (fun _ _ ↦ measurable_const) (Filter.Eventually.of_forall fun _ _ _ j hj ↦ by
        have hj2 : j = 2 := by fin_cases j <;> simp_all [honest]
        simp [threeNodeGrad, hj2]) 0).symm
  refine ⟨Ω, inferInstance, P, hP, threeNodeX, threeNodeW, threeNodeGrad, hX, hW, hg, ?_, ?_,
    hcfl_mi, hcfl_fin, hgap_pos, hno_cor ▸ hgap_pos⟩
  · rw [hlow_mi]; exact half_log2_pos
  · rw [hlow_mi, hcfl_mi]; exact half_log2_lt_log2

/-- **Remark 3 non-vacuity witness**: on `K₂ = (⊤ : SimpleGraph (Fin 2))`
with a single honest node `honest = {0}` and uniform `Bool` data, the privacy gap vanishes
identically while `I(X_0; cflObs) = I(X_0; dflLowerObs) = log 2 > 0` (`≠ ∞`). -/
theorem exists_rm_dpcase_gap_zero_twoNode :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Fin 2 → Bool) (W gradVal : Ω → ℕ → Fin 2 → ℝ),
      let G : SimpleGraph (Fin 2) := ⊤
      let honest : Finset (Fin 2) := {0}
      Measurable X ∧ Measurable W ∧ Measurable gradVal ∧
      condMutualInfoRV (fun ω ↦ X ω 0)
        (fun ω (t : Fin 1) (j : {j : Fin 2 // j ∈ honest}) ↦ gradVal ω t.1 j.1)
        (fun ω ↦ dflLowerObs G honest 0 (X ω) (W ω) (gradVal ω)) P = 0 ∧
      condMutualInfoRV (fun ω ↦ X ω 0)
        (fun ω (t : Fin 1) (j : {j : Fin 2 // j ∈ honest}) ↦ gradVal ω t.1 j.1)
        (fun ω ↦ dflLowerNoCorruptGradObs G honest 0 (X ω) (W ω) (gradVal ω)) P = 0 ∧
      mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ cflObs honest 0 (X ω) (W ω) (gradVal ω)) P =
        mutualInfoRV (fun ω ↦ X ω 0)
          (fun ω ↦ dflLowerObs G honest 0 (X ω) (W ω) (gradVal ω)) P ∧
      0 < mutualInfoRV (fun ω ↦ X ω 0)
        (fun ω ↦ cflObs honest 0 (X ω) (W ω) (gradVal ω)) P ∧
      mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ cflObs honest 0 (X ω) (W ω) (gradVal ω)) P ≠ ∞ := by
  let Ω := Bool
  let P : Measure Ω := uniformBoolMeasure
  have hP : IsProbabilityMeasure P := inferInstance
  let G : SimpleGraph (Fin 2) := ⊤
  let honest : Finset (Fin 2) := {0}
  let X : Ω → Fin 2 → Bool := fun ω j ↦ if j = 0 then ω else false
  let W : Ω → ℕ → Fin 2 → ℝ := fun _ _ _ ↦ 0
  let gradVal : Ω → ℕ → Fin 2 → ℝ := fun ω _ j ↦ if j = 0 then (if ω then 1 else 0) else 0
  have hX : Measurable X := Measurable.of_discrete
  have hW : Measurable W := measurable_const
  have hg : Measurable gradVal := Measurable.of_discrete
  have hX0_eq : (fun ω : Ω ↦ X ω 0) = id := funext fun ω ↦ rfl
  have hcfl_mi : mutualInfoRV (fun ω ↦ X ω 0)
      (fun ω ↦ cflObs honest 0 (X ω) (W ω) (gradVal ω)) P = ENNReal.ofReal (Real.log 2) := by
    let g₂ : CflObsSpace (Fin 2) Bool ℝ honest 0 → Bool := fun obs ↦
      if obs.2.2 0 0 = 1 then true else false
    have hm0 : Measurable fun obs : CflObsSpace (Fin 2) Bool ℝ honest 0 ↦ obs.2.2 0 0 :=
      (measurable_pi_apply 0).comp
        ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd))
    have hg₂ : Measurable g₂ :=
      Measurable.ite ((measurableSet_singleton (1 : ℝ)).preimage hm0) measurable_const
        measurable_const
    let g₁ : Bool → CflObsSpace (Fin 2) Bool ℝ honest 0 := fun b ↦
      cflObs honest 0 (X b) (W b) (gradVal b)
    rw [hX0_eq, mutualInfoRV_eq_of_ae_factors measurable_id.aemeasurable measurable_id.aemeasurable
      (Measurable.cflObs hX hW hg).aemeasurable (g₁ := g₁) (Measurable.cflObs hX hW hg) hg₂
      Filter.EventuallyEq.rfl (Filter.Eventually.of_forall fun b ↦ by
        dsimp [Function.comp_apply, g₂]; rw [cflObs_def]; cases b <;> simp [gradVal])]
    exact mutualInfoRV_self_uniformBool measurable_id Measure.map_id
  refine ⟨Ω, inferInstance, P, hP, X, W, gradVal, hX, hW, hg,
    rm_dpcase_privacyGap_eq_zero G 0 hX hW hg 0,
    rm_dpcase_privacyGap_eq_zero_noCorruptGrad G 0 hX hW hg 0,
    rm_dpcase_cfl_eq_dflLower G 0 hX hW hg 0, ?_, ?_⟩
  · rw [hcfl_mi, ENNReal.ofReal_pos]; exact Real.log_pos one_lt_two
  · rw [hcfl_mi]; exact ENNReal.ofReal_ne_top

/-- **Remark 5 strict monotonicity witness**: for `⊥ ≤ pathGraph 3` on
`Fin 3` with `honest = {0, 1}`, merging the two singleton honest components `{0}` and `{1}`
strictly decreases `I(X_0; dflLowerObs)` from `log 2` to `(1/2) log 2` and strictly increases the
privacy gap from `0` to `(1/2) log 2`. -/
theorem exists_rm_graVh1_strict_mono_threeNode :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Fin 3 → Bool) (W gradVal : Ω → ℕ → Fin 3 → ℝ),
      let G₁ : SimpleGraph (Fin 3) := ⊥
      let G₂ : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
      let honest : Finset (Fin 3) := {0, 1}
      G₁ ≤ G₂ ∧ Measurable X ∧ Measurable W ∧ Measurable gradVal ∧
      mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ dflLowerObs G₂ honest 0 (X ω) (W ω) (gradVal ω)) P <
        mutualInfoRV (fun ω ↦ X ω 0)
          (fun ω ↦ dflLowerObs G₁ honest 0 (X ω) (W ω) (gradVal ω)) P ∧
      condMutualInfoRV (fun ω ↦ X ω 0)
        (fun ω (t : Fin 1) (j : {j : Fin 3 // j ∈ honest}) ↦ gradVal ω t.1 j.1)
        (fun ω ↦ dflLowerObs G₁ honest 0 (X ω) (W ω) (gradVal ω)) P = 0 ∧
      0 < condMutualInfoRV (fun ω ↦ X ω 0)
        (fun ω (t : Fin 1) (j : {j : Fin 3 // j ∈ honest}) ↦ gradVal ω t.1 j.1)
        (fun ω ↦ dflLowerObs G₂ honest 0 (X ω) (W ω) (gradVal ω)) P := by
  let Ω := Bool × Bool
  let P : Measure Ω := uniformBoolMeasure.prod uniformBoolMeasure
  have hP : IsProbabilityMeasure P := inferInstance
  let G₁ : SimpleGraph (Fin 3) := ⊥
  let G₂ : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
  let honest : Finset (Fin 3) := {0, 1}
  have hX : Measurable threeNodeX := Measurable.of_discrete
  have hW : Measurable threeNodeW := measurable_const
  have hg : Measurable threeNodeGrad := Measurable.of_discrete
  have hcfl_mi := threeNode_cfl_mi
  have hlow2_mi := threeNode_path3_low_mi
  have hcfl_le_low1 : mutualInfoRV (fun ω ↦ threeNodeX ω 0)
      (fun ω ↦ cflObs honest 0 (threeNodeX ω) (threeNodeW ω) (threeNodeGrad ω)) P ≤
      mutualInfoRV (fun ω ↦ threeNodeX ω 0)
        (fun ω ↦ dflLowerObs G₁ honest 0 (threeNodeX ω) (threeNodeW ω) (threeNodeGrad ω)) P := by
    let C₀ : HonestComponent G₁ honest :=
      (honestSubgraph G₁ honest).connectedComponentMk ⟨0, by decide⟩
    let C₁ : HonestComponent G₁ honest :=
      (honestSubgraph G₁ honest).connectedComponentMk ⟨1, by decide⟩
    let dec : DflLowerObsSpace G₁ Bool ℝ honest 0 → CflObsSpace (Fin 3) Bool ℝ honest 0 :=
      fun obs ↦ (obs.1, obs.2.1, fun _ j ↦
        if j = 0 then obs.2.2.2.2 0 C₀ else if j = 1 then obs.2.2.2.2 0 C₁ else 0)
    have hmC : ∀ C, Measurable fun obs : DflLowerObsSpace G₁ Bool ℝ honest 0 ↦
        obs.2.2.2.2 0 C := fun C ↦ (measurable_pi_apply C).comp ((measurable_pi_apply 0).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    have hdec : Measurable dec :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun j ↦ by
          fin_cases j
          · exact hmC C₀
          · exact hmC C₁
          · exact measurable_const))
    have hcomp : dec ∘
        (fun ω ↦ dflLowerObs G₁ honest 0 (threeNodeX ω) (threeNodeW ω) (threeNodeGrad ω)) =
        fun ω ↦ cflObs honest 0 (threeNodeX ω) (threeNodeW ω) (threeNodeGrad ω) := by
      have hC0 : honestComponentNodes G₁ honest C₀ = {0} :=
        bot3_honestComponentNodes_eq 0 (by decide)
      have hC1 : honestComponentNodes G₁ honest C₁ = {1} :=
        bot3_honestComponentNodes_eq 1 (by decide)
      funext ω
      dsimp only [Function.comp_apply, dec]
      rw [dflLowerObs_def, cflObs_def]
      refine Prod.ext rfl (Prod.ext rfl (funext fun t ↦ funext fun j ↦ ?_))
      have ht : t = 0 := Fin.eq_zero t
      subst ht; dsimp only
      fin_cases j
      · change (∑ j ∈ honestComponentNodes G₁ honest C₀, threeNodeGrad ω 0 j) = threeNodeGrad ω 0 0
        rw [hC0, Finset.sum_singleton]
      · change (∑ j ∈ honestComponentNodes G₁ honest C₁, threeNodeGrad ω 0 j) = threeNodeGrad ω 0 1
        rw [hC1, Finset.sum_singleton]
      · simp [threeNodeGrad]
    rw [← hcomp]
    exact mutualInfoRV_comp_le ((measurable_pi_apply 0).comp hX).aemeasurable
      (Measurable.dflLowerObs hX hW hg).aemeasurable measurable_id hdec
  have hdec1 := cflObs_mi_eq_dflLower_add_gap (P := P) G₁ honest 0 hX hW hg 0
  have hlow1_mi : mutualInfoRV (fun ω ↦ threeNodeX ω 0)
      (fun ω ↦ dflLowerObs G₁ honest 0 (threeNodeX ω) (threeNodeW ω) (threeNodeGrad ω)) P =
      ENNReal.ofReal (Real.log 2) := by
    refine le_antisymm ?_ (hcfl_mi ▸ hcfl_le_low1)
    rw [← hcfl_mi, hdec1]; exact le_self_add
  have hgap1_zero : condMutualInfoRV (fun ω ↦ threeNodeX ω 0)
      (fun ω (t : Fin 1) (j : {j : Fin 3 // j ∈ honest}) ↦ threeNodeGrad ω t.1 j.1)
      (fun ω ↦ dflLowerObs G₁ honest 0 (threeNodeX ω) (threeNodeW ω) (threeNodeGrad ω)) P = 0 := by
    have hfin1 : mutualInfoRV (fun ω ↦ threeNodeX ω 0)
        (fun ω ↦ dflLowerObs G₁ honest 0 (threeNodeX ω) (threeNodeW ω) (threeNodeGrad ω))
        P ≠ ∞ := by
      rw [hlow1_mi]; exact ENNReal.ofReal_ne_top
    rw [hcfl_mi, hlow1_mi] at hdec1
    let g := condMutualInfoRV (fun ω ↦ threeNodeX ω 0)
      (fun ω (t : Fin 1) (j : {j : Fin 3 // j ∈ honest}) ↦ threeNodeGrad ω t.1 j.1)
      (fun ω ↦ dflLowerObs G₁ honest 0 (threeNodeX ω) (threeNodeW ω) (threeNodeGrad ω)) P
    change ENNReal.ofReal (Real.log 2) = ENNReal.ofReal (Real.log 2) + g at hdec1
    have hg_fin : g ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdec1 ▸ le_add_self)
    have htr : (ENNReal.ofReal (Real.log 2)).toReal =
        (ENNReal.ofReal (Real.log 2)).toReal + g.toReal := by
      rw [← ENNReal.toReal_add ENNReal.ofReal_ne_top hg_fin, ← hdec1]
    have hgt0 : g.toReal = 0 := by linarith
    change g = 0
    rw [← ENNReal.ofReal_toReal hg_fin, hgt0, ENNReal.ofReal_zero]
  have hdec2 := cflObs_mi_eq_dflLower_add_gap (P := P) G₂ honest 0 hX hW hg 0
  have hgap2_pos : 0 < condMutualInfoRV (fun ω ↦ threeNodeX ω 0)
      (fun ω (t : Fin 1) (j : {j : Fin 3 // j ∈ honest}) ↦ threeNodeGrad ω t.1 j.1)
      (fun ω ↦ dflLowerObs G₂ honest 0 (threeNodeX ω) (threeNodeW ω) (threeNodeGrad ω)) P := by
    rw [pos_iff_ne_zero]; intro hz; rw [hz, add_zero, hcfl_mi, hlow2_mi] at hdec2
    exact half_log2_lt_log2.ne' hdec2
  refine ⟨Ω, inferInstance, P, hP, threeNodeX, threeNodeW, threeNodeGrad, bot_le, hX, hW, hg,
    ?_, hgap1_zero, hgap2_pos⟩
  rw [hlow2_mi, hlow1_mi]; exact half_log2_lt_log2

/-- **Theorem 1 joint non-vacuity witness**: on
`K₃ = (⊤ : SimpleGraph (Fin 3))` with `honest = {0, 1}`, `tMax = 1`, `θ = 1`, `ρ = 1`, all
hypotheses of `thm_pas2_upper_bound`, `thm_pas2_lower_bound`, and `thm_pas2_inter_eq`
(connectedness, `IsDflAuxUpdate`, `IsDflStationary`, exact 1-step `IsConsensusConstraints`,
`Z 0 ⟂ᵢ X`, and deterministic `localUpdate` factorization) hold simultaneously with strictly ordered
non-degenerate mutual informations
`0 < I(X_0; dflLowerObs) ≤ I(X_0; dflObs) < I(X_0; cflObs) = log 2 ≠ ∞`. -/
theorem exists_thm_pas2_upper_bound_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (localUpdate : (Fin 3 → Bool) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (gradFn : Fin 3 → Bool → ℝ → ℝ)
      (X : Ω → Fin 3 → Bool) (W gradVal : Ω → ℕ → Fin 3 → ℝ) (Z : Ω → ℕ → Fin 3 → Fin 3 → ℝ),
      let G : SimpleGraph (Fin 3) := ⊤
      let honest : Finset (Fin 3) := {0, 1}
      Measurable X ∧ Measurable W ∧ Measurable gradVal ∧ Measurable Z ∧
      Measurable (Function.uncurry localUpdate) ∧ (∀ j, Measurable (Function.uncurry (gradFn j))) ∧
      G.Connected ∧ ((fun ω ↦ Z ω 0) ⟂ᵢ[P] X) ∧
      (∀ ω, IsDflAuxUpdate G 1 1 (W ω) (Z ω)) ∧
      (∀ ω, IsDflStationary G 1 (fun j w ↦ gradFn j (X ω j) w) (W ω) (Z ω)) ∧
      (∀ ω t, W ω t = localUpdate (X ω) (auxInitNodeSums G (Z ω t)).1) ∧
      (∀ ω t j, gradVal ω t j = gradFn j (X ω j) (W ω t j)) ∧
      (∀ ω, IsConsensusConstraints G (W ω 1)) ∧
      0 < mutualInfoRV (fun ω ↦ X ω 0)
        (fun ω ↦ dflLowerObs G honest 1 (X ω) (W ω) (gradVal ω)) P ∧
      mutualInfoRV (fun ω ↦ X ω 0)
        (fun ω ↦ dflLowerObs G honest 1 (X ω) (W ω) (gradVal ω)) P ≤
        mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ dflObs G honest 1 (X ω) (W ω) (Z ω)) P ∧
      mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ dflObs G honest 1 (X ω) (W ω) (Z ω)) P <
        mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ cflObs honest 1 (X ω) (W ω) (gradVal ω)) P ∧
      mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ cflObs honest 1 (X ω) (W ω) (gradVal ω)) P =
        ENNReal.ofReal (Real.log 2) ∧
      mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ cflObs honest 1 (X ω) (W ω) (gradVal ω)) P ≠ ∞ := by
  let Ω := (Bool × Bool) × Bool
  let P : Measure Ω := (uniformBoolMeasure.prod uniformBoolMeasure).prod uniformBoolMeasure
  have hP : IsProbabilityMeasure P := inferInstance
  let G : SimpleGraph (Fin 3) := ⊤
  let honest : Finset (Fin 3) := {0, 1}
  let gBit : Bool → ℝ := fun b ↦ if b then 1 else 0
  let gradFn : Fin 3 → Bool → ℝ → ℝ := fun j d _ ↦ -(if j = 2 then 0 else gBit d)
  let localUpdate : (Fin 3 → Bool) → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x s j ↦
    (1 / 2 : ℝ) * ((if j = 2 then 0 else gBit (x j)) - s j)
  let X : Ω → Fin 3 → Bool := fun ω ↦ threeNodeX ω.1
  let zInit : Ω → Fin 3 → Fin 3 → ℝ := fun ω i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then gBit ω.2 else 0
  let zStep : (Fin 3 → Bool) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) := fun x z j i ↦
    z i j + (2 * 1 * edgeSign i j) * localUpdate x (auxInitNodeSums G z).1 i
  let Z : Ω → ℕ → Fin 3 → Fin 3 → ℝ := fun ω t ↦ Nat.rec (zInit ω) (fun _ z ↦ zStep (X ω) z) t
  let W : Ω → ℕ → Fin 3 → ℝ := fun ω t ↦ localUpdate (X ω) (auxInitNodeSums G (Z ω t)).1
  let gradVal : Ω → ℕ → Fin 3 → ℝ := fun ω t j ↦ gradFn j (X ω j) (W ω t j)
  have hX : Measurable X := Measurable.of_discrete
  have hW : Measurable W := Measurable.of_discrete
  have hg : Measurable gradVal := Measurable.of_discrete
  have hZ : Measurable Z := Measurable.of_discrete
  have hloc_meas : Measurable (Function.uncurry localUpdate) := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    dsimp only [Function.uncurry_def, localUpdate]
    refine Measurable.const_mul (Measurable.sub ?_ ?_) _
    · by_cases hj : j = 2
      · simp only [hj, ↓reduceIte]; exact measurable_const
      · simp only [hj, ↓reduceIte]
        exact (Measurable.of_discrete (f := fun x : Fin 3 → Bool ↦ gBit (x j))).comp measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd
  have hgradFn_meas : ∀ j, Measurable (Function.uncurry (gradFn j)) := fun j ↦ by
    dsimp only [Function.uncurry_def, gradFn]
    exact (Measurable.of_discrete (f := fun b : Bool ↦
      -(if j = 2 then 0 else gBit b))).comp measurable_fst
  have hG : G.Connected := ⟨fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable huv⟩
  have hind : (fun ω ↦ Z ω 0) ⟂ᵢ[P] X := by
    let fZ0 : Bool → Fin 3 → Fin 3 → ℝ := fun η i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then gBit η else 0
    have hZ0 : (fun ω ↦ Z ω 0) = fZ0 ∘ Prod.snd := rfl
    have hXf : X = threeNodeX ∘ Prod.fst := rfl
    rw [hZ0, hXf]
    exact (indepFun_fst_snd_prod _ _).symm.comp Measurable.of_discrete Measurable.of_discrete
  have haux : ∀ ω, IsDflAuxUpdate G 1 1 (W ω) (Z ω) := fun ω ↦ by
    rw [isDflAuxUpdate_def]; intro t i j _
    change zStep (X ω) (Z ω t) j i = _
    dsimp only [zStep, W]; simp
  have hsum_top : ∀ (z : Fin 3 → Fin 3 → ℝ) (k : Fin 3),
      (auxInitNodeSums G z).1 k = ∑ l : Fin 3, if k ≠ l then edgeSign k l * z k l else 0 :=
    fun z k ↦ by
      rw [auxInitNodeSums_fst_apply, ← Finset.sum_filter]
      simp only [smul_eq_mul]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext l; simp [G, ne_comm]
  have hstat : ∀ ω, IsDflStationary G 1 (fun j w ↦ gradFn j (X ω j) w) (W ω) (Z ω) := fun ω ↦ by
    rw [isDflStationary_def]; intro t i
    have hdeg_nat : G.degree i = 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hf : G.neighborFinset i = Finset.univ.filter (fun l : Fin 3 ↦ i ≠ l) := by
        ext l; simp [G, ne_comm]
      rw [hf]; fin_cases i <;> decide
    have hdeg : (G.degree i : ℝ) = 2 := by rw [hdeg_nat]; norm_num
    have hsum : ∑ j ∈ G.neighborFinset i, edgeSign i j • Z ω t i j =
        (auxInitNodeSums G (Z ω t)).1 i := (auxInitNodeSums_fst_apply G (Z ω t) i).symm
    rw [hsum, hdeg]
    dsimp only [gradFn, W, localUpdate]
    rw [smul_eq_mul]; ring
  have hcons : ∀ ω, IsConsensusConstraints G (W ω 1) := fun ω ↦ by
    rw [isConsensusConstraints_iff]; intro i j _
    have hZ1 : ∀ k : Fin 3, (auxInitNodeSums G (Z ω 1)).1 k =
        if k = 0 then -gBit ω.1.2 else
          if k = 1 then -gBit ω.1.1 else -(gBit ω.1.1 + gBit ω.1.2) := by
      intro k
      have hrec : Z ω 1 = zStep (X ω) (zInit ω) := rfl
      rw [hrec]
      simp only [zStep]
      simp_rw [hsum_top, Fin.sum_univ_three]
      fin_cases k <;> simp [G, zInit, localUpdate, X, threeNodeX, gBit, edgeSign_def] <;>
        split_ifs <;> norm_num
    have hW1 : ∀ k : Fin 3, W ω 1 k = (1 / 2 : ℝ) * (gBit ω.1.1 + gBit ω.1.2) := fun k ↦ by
      dsimp only [W, localUpdate]; rw [hZ1 k]
      fin_cases k <;> simp [X, threeNodeX]; ring
    rw [hW1 i, hW1 j]
  have hcfl_mi : mutualInfoRV (fun ω ↦ X ω 0)
      (fun ω ↦ cflObs honest 1 (X ω) (W ω) (gradVal ω)) P = ENNReal.ofReal (Real.log 2) := by
    have hX0_eq : (fun ω : Ω ↦ X ω 0) = fun ω ↦ ω.1.1 := rfl
    have hlaw_X0 : P.map (fun ω : Ω ↦ X ω 0) = uniformBoolMeasure := by
      have h1 : (fun ω : Ω ↦ X ω 0) = Prod.fst ∘ Prod.fst := rfl
      have hP_fst : P.map Prod.fst = uniformBoolMeasure.prod uniformBoolMeasure := by
        rw [← Measure.fst, Measure.fst_prod]
      rw [h1, ← Measure.map_map measurable_fst measurable_fst, hP_fst, ← Measure.fst,
        Measure.fst_prod]
    have hge : mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ X ω 0) P ≤
        mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ cflObs honest 1 (X ω) (W ω) (gradVal ω)) P := by
      let dec : CflObsSpace (Fin 3) Bool ℝ honest 1 → Bool := fun obs ↦
        if obs.2.2 0 0 = -1 then true else false
      have hm0 : Measurable fun obs : CflObsSpace (Fin 3) Bool ℝ honest 1 ↦ obs.2.2 0 0 :=
        (measurable_pi_apply 0).comp
          ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd))
      have hdec : Measurable dec :=
        Measurable.ite ((measurableSet_singleton (-1 : ℝ)).preimage hm0) measurable_const
          measurable_const
      have hcomp : dec ∘ (fun ω ↦ cflObs honest 1 (X ω) (W ω) (gradVal ω)) = fun ω ↦ X ω 0 := by
        funext ⟨⟨b₀, b₁⟩, η⟩
        dsimp only [Function.comp_apply, dec]
        rw [cflObs_def]
        cases b₀ <;> simp [gradVal, gradFn, gBit, X, threeNodeX]
      nth_rw 2 [← hcomp]
      exact mutualInfoRV_comp_le ((measurable_pi_apply 0).comp hX).aemeasurable
        (Measurable.cflObs hX hW hg).aemeasurable measurable_id hdec
    have hle : mutualInfoRV (fun ω ↦ X ω 0)
        (fun ω ↦ cflObs honest 1 (X ω) (W ω) (gradVal ω)) P ≤
        mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ X ω 0) P := by
      let wrap : Bool × (Bool × Bool) → CflObsSpace (Fin 3) Bool ℝ honest 1 := fun p ↦
        cflObs honest 1 (X ((p.1, p.2.1), p.2.2)) (W ((p.1, p.2.1), p.2.2))
          (gradVal ((p.1, p.2.1), p.2.2))
      have hind_tail : (fun ω : Ω ↦ (ω.1.2, ω.2)) ⟂ᵢ[P] fun ω ↦ (X ω 0, X ω 0) := by
        let e : Ω → Bool × (Bool × Bool) := fun ω ↦ (ω.1.1, (ω.1.2, ω.2))
        have he_meas : Measurable e := (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
        have hmap_e : P.map e =
            uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure) := by
          have he_eq : e = ⇑MeasurableEquiv.prodAssoc := rfl
          rw [he_eq, Measure.prodAssoc_prod]
        have hind_prod : (Prod.snd ∘ e) ⟂ᵢ[P] (Prod.fst ∘ e) := by
          rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_snd.comp he_meas).aemeasurable
            (measurable_fst.comp he_meas).aemeasurable]
          have hpair : (fun ω ↦ ((Prod.snd ∘ e) ω, (Prod.fst ∘ e) ω)) = Prod.swap ∘ e := rfl
          rw [hpair, ← Measure.map_map measurable_swap he_meas, hmap_e,
            Measure.measurePreserving_swap.map_eq, ← Measure.map_map measurable_snd he_meas,
            ← Measure.map_map measurable_fst he_meas, hmap_e, ← Measure.snd, ← Measure.fst,
            Measure.snd_prod, Measure.fst_prod]
        exact hind_prod.comp measurable_id (measurable_id.prodMk measurable_id)
      calc mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ cflObs honest 1 (X ω) (W ω) (gradVal ω)) P
          = mutualInfoRV (fun ω ↦ X ω 0) (wrap ∘ fun ω ↦ (X ω 0, (ω.1.2, ω.2))) P := rfl
        _ ≤ mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ (X ω 0, (ω.1.2, ω.2))) P :=
            mutualInfoRV_comp_le ((measurable_pi_apply 0).comp hX).aemeasurable
              ((measurable_fst.comp measurable_fst).prodMk
                ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).aemeasurable
              measurable_id Measurable.of_discrete
        _ = mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ X ω 0) P :=
            mutualInfoRV_prod_eq_left_of_indepFun ((measurable_pi_apply 0).comp hX).aemeasurable
              ((measurable_pi_apply 0).comp hX).aemeasurable
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd).aemeasurable hind_tail
    rw [le_antisymm hle hge]
    exact mutualInfoRV_self_uniformBool ((measurable_pi_apply 0).comp hX) hlaw_X0
  have hlow_pos : 0 < mutualInfoRV (fun ω ↦ X ω 0)
      (fun ω ↦ dflLowerObs G honest 1 (X ω) (W ω) (gradVal ω)) P := by
    let C₀ : HonestComponent G honest :=
      (honestSubgraph G honest).connectedComponentMk ⟨0, by decide⟩
    let toSum3 : DflLowerObsSpace G Bool ℝ honest 1 → Fin 3 := fun obs ↦
      if obs.2.2.2.2 0 C₀ = 0 then 0 else if obs.2.2.2.2 0 C₀ = -1 then 1 else 2
    have hmC : Measurable fun obs : DflLowerObsSpace G Bool ℝ honest 1 ↦ obs.2.2.2.2 0 C₀ :=
      (measurable_pi_apply C₀).comp ((measurable_pi_apply 0).comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    have htoSum3 : Measurable toSum3 :=
      Measurable.ite ((measurableSet_singleton (0 : ℝ)).preimage hmC) measurable_const
        (Measurable.ite ((measurableSet_singleton (-1 : ℝ)).preimage hmC) measurable_const
          measurable_const)
    have hcomp_sum : toSum3 ∘ (fun ω ↦ dflLowerObs G honest 1 (X ω) (W ω) (gradVal ω)) =
        boolSum3 ∘ Prod.fst := by
      funext ⟨⟨b₀, b₁⟩, η⟩
      dsimp only [Function.comp_apply, toSum3, boolSum3]
      rw [dflLowerObs_def]
      dsimp only
      have hnodes : honestComponentNodes G honest C₀ = {0, 1} := by
        have hadj01 : (honestSubgraph G honest).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
          rw [honestSubgraph_adj]; decide
        ext j
        rw [mem_honestComponentNodes]
        fin_cases j
        · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨by decide, rfl⟩⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦
            ⟨by decide, (SimpleGraph.ConnectedComponent.sound hadj01.reachable).symm⟩⟩
        · exact ⟨fun ⟨hj, _⟩ ↦ absurd hj (by decide), fun hj ↦ absurd hj (by decide)⟩
      let s0 := ∑ j ∈ honestComponentNodes G honest C₀, gradVal ((b₀, b₁), η) (0 : Fin 2) j
      have hs0 : s0 = -((if b₀ then (1 : ℝ) else 0) + (if b₁ then 1 else 0)) := by
        dsimp only [s0]
        rw [hnodes, Finset.sum_pair (by decide)]
        simp [gradVal, gradFn, gBit, X, threeNodeX]; ring
      change (if s0 = 0 then (0 : Fin 3) else if s0 = -1 then 1 else 2) = _
      rw [hs0]
      cases b₀ <;> cases b₁ <;> norm_num
    have hle_sum : mutualInfoRV (fun ω : Ω ↦ ω.1.1) (boolSum3 ∘ Prod.fst) P ≤
        mutualInfoRV (fun ω ↦ X ω 0)
          (fun ω ↦ dflLowerObs G honest 1 (X ω) (W ω) (gradVal ω)) P := by
      rw [← hcomp_sum]
      exact mutualInfoRV_comp_le ((measurable_pi_apply 0).comp hX).aemeasurable
        (Measurable.dflLowerObs hX hW hg).aemeasurable measurable_id htoSum3
    have hmap_sum : mutualInfoRV (fun ω : Ω ↦ ω.1.1) (boolSum3 ∘ Prod.fst) P =
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.log 2) := by
      have hP1 : P.map Prod.fst = uniformBoolMeasure.prod uniformBoolMeasure := by
        rw [← Measure.fst, Measure.fst_prod]
      have hcomp : (fun ω : Ω ↦ (ω.1.1, (boolSum3 ∘ Prod.fst) ω)) =
          (fun p : Bool × Bool ↦ (p.1, boolSum3 p)) ∘ Prod.fst := rfl
      rw [mutualInfoRV_def, hcomp, ← Measure.map_map (measurable_fst.prodMk Measurable.of_discrete)
        measurable_fst, hP1]
      have h := mutualInfoRV_fst_boolSum3
      rw [mutualInfoRV_def] at h
      exact h
    exact lt_of_lt_of_le (hmap_sum ▸ half_log2_pos) hle_sum
  have hdfl_lt_cfl : mutualInfoRV (fun ω ↦ X ω 0)
      (fun ω ↦ dflObs G honest 1 (X ω) (W ω) (Z ω)) P <
      mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ cflObs honest 1 (X ω) (W ω) (gradVal ω)) P := by
    let rep : Fin 7 → Ω
      | 0 => ((false, false), false)
      | 1 => ((false, false), true)
      | 2 => ((false, true),  true)
      | 3 => ((true,  false), false)
      | 4 => ((true,  true),  false)
      | 5 => ((true,  true),  true)
      | 6 => ((false, true),  false)
    let toObs : Fin 7 → DflObsSpace G Bool ℝ honest 1 := fun k ↦
      dflObs G honest 1 (X (rep k)) (W (rep k)) (Z (rep k))
    have hfac : (fun ω ↦ dflObs G honest 1 (X ω) (W ω) (Z ω)) = toObs ∘ pas2WitnessQ := by
      funext ⟨⟨b₀, b₁⟩, η⟩
      cases b₀ <;> cases b₁ <;> cases η
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · dsimp only [Function.comp_apply, toObs, pas2WitnessQ, rep]
        rw [dflObs_def, dflObs_def]
        refine Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun e ↦ ?_)
          (Prod.ext (funext fun t ↦ funext fun e ↦ ?_) (funext fun j ↦ ?_)))
        · have hj2 : j.1 = 2 := by have := j.2; fin_cases j; simp_all [honest]
          simp [X, threeNodeX, hj2]
        · obtain ⟨⟨⟨a, b⟩, _⟩, he⟩ := e
          rw [mem_corruptEdges] at he
          dsimp only
          have hzero : ∀ ω', Z ω' 0 a b = 0 := fun ω' ↦ by
            change zInit ω' a b = 0
            have ha2_or_b2 : a = 2 ∨ b = 2 := by
              rcases he with ha | hb
              · left; fin_cases a <;> simp [honest] at ha ⊢
              · right; fin_cases b <;> simp [honest] at hb ⊢
            rcases ha2_or_b2 with rfl | rfl <;> simp [zInit]
          rw [hzero _, hzero _]
        · obtain ⟨⟨a, b⟩, _⟩ := e
          have hZ0 : ∀ ω', Z ω' 0 = zInit ω' := fun _ ↦ rfl
          have hZ1 : ∀ ω', Z ω' 1 = zStep (X ω') (zInit ω') := fun _ ↦ rfl
          have hZ2 : ∀ ω', Z ω' 2 = zStep (X ω') (Z ω' 1) := fun _ ↦ rfl
          dsimp only
          simp only [deltaZ_apply]
          fin_cases t
          · change Z _ 1 a b - Z _ 0 a b = Z _ 1 a b - Z _ 0 a b
            simp only [hZ0, hZ1, zStep, localUpdate]
            simp_rw [hsum_top, Fin.sum_univ_three]
            fin_cases a <;> fin_cases b <;>
              simp [zInit, X, threeNodeX, gBit, edgeSign_def]
          · change Z _ 2 a b - Z _ 1 a b = Z _ 2 a b - Z _ 1 a b
            simp only [hZ2, hZ1, zStep, localUpdate]
            simp_rw [hsum_top, Fin.sum_univ_three]
            fin_cases a <;> fin_cases b <;>
              simp [zInit, X, threeNodeX, gBit, edgeSign_def]
        · have hj2 : j.1 = 2 := by have := j.2; fin_cases j; simp_all [honest]
          have hZ1 : ∀ ω', Z ω' 1 = zStep (X ω') (zInit ω') := fun _ ↦ rfl
          dsimp only
          simp only [W, localUpdate, hZ1, zStep, hj2]
          simp_rw [hsum_top, Fin.sum_univ_three]
          simp [zInit, X, threeNodeX, gBit, edgeSign_def]
      · rfl
      · rfl
    have hle_q : mutualInfoRV (fun ω ↦ X ω 0)
        (fun ω ↦ dflObs G honest 1 (X ω) (W ω) (Z ω)) P ≤
        mutualInfoRV (fun ω ↦ ω.1.1) pas2WitnessQ P := by
      rw [hfac]
      exact mutualInfoRV_comp_le ((measurable_pi_apply 0).comp hX).aemeasurable
        Measurable.of_discrete.aemeasurable measurable_id Measurable.of_discrete
    rw [hcfl_mi]
    exact lt_of_le_of_lt (hle_q.trans_eq mutualInfoRV_fst_fst_pas2WitnessQ)
      threeQuarter_log2_lt_log2
  have hlow_le_dfl : mutualInfoRV (fun ω ↦ X ω 0)
      (fun ω ↦ dflLowerObs G honest 1 (X ω) (W ω) (gradVal ω)) P ≤
      mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ dflObs G honest 1 (X ω) (W ω) (Z ω)) P :=
    thm_pas2_lower_bound G honest 1 gradFn hX hW hg hZ
      (Filter.Eventually.of_forall haux) (Filter.Eventually.of_forall hstat)
      (Filter.Eventually.of_forall fun _ _ _ _ ↦ rfl) one_ne_zero one_ne_zero hG
      (Filter.Eventually.of_forall hcons) ⟨0, by decide⟩ (c := 2) (by decide) 0
  have hcfl_fin : mutualInfoRV (fun ω ↦ X ω 0)
      (fun ω ↦ cflObs honest 1 (X ω) (W ω) (gradVal ω)) P ≠ ∞ := by
    rw [hcfl_mi]; exact ENNReal.ofReal_ne_top
  exact ⟨Ω, inferInstance, P, hP, localUpdate, gradFn, X, W, gradVal, Z,
    hX, hW, hg, hZ, hloc_meas, hgradFn_meas, hG, hind, haux, hstat,
    fun ω t ↦ rfl, fun ω t j ↦ rfl, hcons, hlow_pos, hlow_le_dfl, hdfl_lt_cfl, hcfl_mi, hcfl_fin⟩

/-- **Theorem 1(b) Gaussian AWGN joint non-vacuity witness**: on the 3-node path graph `0 - 1 - 2`
with `honest = {0, 1}`, i.i.d. `N(0, I)` edge noise `Z_unit` independent of uniform `Bool`
data `(X_0, X_1)`, all hypotheses of `thm_pas2_gaussian_upper_bound` and
`thm_pas2_tendsto_lower_gaussian` hold jointly with
`0 < I(X_0; dflLowerObs) < I(X_0; cflObs) = log 2 ≠ ∞`. -/
theorem exists_thm_pas2_gaussian_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Fin 3 → Bool)
      (W gradVal : Ω → ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1))
      (Z_unit : Ω → (SimpleGraph.pathGraph 3).Dart → EuclideanSpace ℝ (Fin 1)),
      let G := SimpleGraph.pathGraph 3
      let honest : Finset (Fin 3) := {0, 1}
      Measurable X ∧ Measurable W ∧ Measurable gradVal ∧ Measurable Z_unit ∧
      iIndepFun (fun e ω ↦ Z_unit ω e) P ∧
      (∀ e : G.Dart, HasLaw (fun ω ↦ Z_unit ω e) (stdGaussian (EuclideanSpace ℝ (Fin 1))) P) ∧
      (Z_unit ⟂ᵢ[P] fun ω ↦ (X ω, W ω, gradVal ω)) ∧
      (∀ j : {j : Fin 3 // j ∈ honest}, ∀ c : Fin 1, MemLp (fun ω ↦ gradVal ω 0 j.1 c) 2 P) ∧
      0 < mutualInfoRV (fun ω ↦ X ω 0)
        (fun ω ↦ dflLowerObs G honest 0 (X ω) (W ω) (gradVal ω)) P ∧
      mutualInfoRV (fun ω ↦ X ω 0)
        (fun ω ↦ dflLowerObs G honest 0 (X ω) (W ω) (gradVal ω)) P <
        mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ cflObs honest 0 (X ω) (W ω) (gradVal ω)) P ∧
      mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ cflObs honest 0 (X ω) (W ω) (gradVal ω)) P ≠ ∞ ∧
      (∃ (d : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ v : ℝ≥0, v ≠ 0 →
        let Zv : Ω → ℕ → Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 1) := fun ω _ a b ↦
          if h : G.Adj a b then √(v : ℝ) • Z_unit ω ⟨(a, b), h⟩ else 0
        mutualInfoRV (fun ω ↦ X ω 0)
            (fun ω ↦ dflInterObs G honest 0 (X ω) (W ω) (gradVal ω) (Zv ω)) P ≤
          mutualInfoRV (fun ω ↦ X ω 0)
            (fun ω ↦ dflLowerObs G honest 0 (X ω) (W ω) (gradVal ω)) P +
            ENNReal.ofReal ((d : ℝ) / 2 * Real.log (1 + M / (v : ℝ)))) ∧
      Tendsto (fun v : ℝ≥0 ↦
          let Zv : Ω → ℕ → Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 1) := fun ω _ a b ↦
            if h : G.Adj a b then √(v : ℝ) • Z_unit ω ⟨(a, b), h⟩ else 0
          mutualInfoRV (fun ω ↦ X ω 0)
            (fun ω ↦ dflInterObs G honest 0 (X ω) (W ω) (gradVal ω) (Zv ω)) P)
        atTop (𝓝 (mutualInfoRV (fun ω ↦ X ω 0)
          (fun ω ↦ dflLowerObs G honest 0 (X ω) (W ω) (gradVal ω)) P)) := by
  let G := SimpleGraph.pathGraph 3
  let honest : Finset (Fin 3) := {0, 1}
  let μData : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  let μNoise : Measure (G.Dart → EuclideanSpace ℝ (Fin 1)) :=
    Measure.pi fun _ : G.Dart ↦ stdGaussian (EuclideanSpace ℝ (Fin 1))
  let Ω := (Bool × Bool) × (G.Dart → EuclideanSpace ℝ (Fin 1))
  let P : Measure Ω := μData.prod μNoise
  have hP : IsProbabilityMeasure P := inferInstance
  let X : Ω → Fin 3 → Bool := fun ω ↦ threeNodeX ω.1
  let W : Ω → ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
  let gradVal : Ω → ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1) := fun ω t j ↦
    WithLp.toLp 2 fun _ ↦ threeNodeGrad ω.1 t j
  let Z_unit : Ω → G.Dart → EuclideanSpace ℝ (Fin 1) := fun ω ↦ ω.2
  have hX : Measurable X := (Measurable.of_discrete (f := threeNodeX)).comp measurable_fst
  have hW : Measurable W := measurable_const
  have hg : Measurable gradVal :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun _ ↦
          (Measurable.of_discrete (f := fun p : Bool × Bool ↦ threeNodeGrad p t j)).comp
            measurable_fst)
  have hZ : Measurable Z_unit := measurable_snd
  have hmap_snd : P.map Prod.snd = μNoise := by rw [← Measure.snd, Measure.snd_prod]
  have hZ_law : ∀ e : G.Dart,
      HasLaw (fun ω ↦ Z_unit ω e) (stdGaussian (EuclideanSpace ℝ (Fin 1))) P := fun e ↦ by
    refine ⟨((measurable_pi_apply e).comp hZ).aemeasurable, ?_⟩
    have h1 : (fun ω : Ω ↦ Z_unit ω e) = (Function.eval e) ∘ Prod.snd := rfl
    rw [h1, ← Measure.map_map (measurable_pi_apply e) measurable_snd, hmap_snd,
      (measurePreserving_eval _ e).map_eq]
  have hZ_indep : iIndepFun (fun e ω ↦ Z_unit ω e) P := by
    have hm : ∀ e, AEMeasurable (fun ω ↦ Z_unit ω e) P := fun e ↦
      ((measurable_pi_apply e).comp hZ).aemeasurable
    rw [iIndepFun_iff_map_fun_eq_pi_map hm]
    simp_rw [fun e ↦ (hZ_law e).map_eq]
    exact hmap_snd
  have hZ_data : Z_unit ⟂ᵢ[P] (fun ω ↦ (X ω, W ω, gradVal ω)) := by
    let fData : Bool × Bool → (Fin 3 → Bool) × (ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1)) ×
        (ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1)) := fun p ↦
      (threeNodeX p, fun _ _ ↦ 0, fun t j ↦ WithLp.toLp 2 fun _ ↦ threeNodeGrad p t j)
    have hfData : Measurable fData := Measurable.of_discrete
    exact (indepFun_fst_snd_prod μData μNoise).symm.comp measurable_id hfData
  have hgrad_mem : ∀ j : {j : Fin 3 // j ∈ honest}, ∀ c : Fin 1,
      MemLp (fun ω ↦ gradVal ω 0 j.1 c) 2 P := fun j c ↦ by
    have hm : Measurable fun ω : Ω ↦ gradVal ω 0 j.1 c :=
      (continuous_apply c |>.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ))).measurable.comp
        ((measurable_pi_apply j.1).comp ((measurable_pi_apply 0).comp hg))
    refine MemLp.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ⟨⟨b₀, b₁⟩, _⟩ ↦ ?_)
    rcases j with ⟨j, hj⟩
    fin_cases j <;> cases b₀ <;> cases b₁ <;>
      simp [gradVal, threeNodeGrad]
  have hmap_fst : P.map Prod.fst = μData := by rw [← Measure.fst, Measure.fst_prod]
  have hlow_eq : mutualInfoRV (fun ω ↦ X ω 0)
      (fun ω ↦ dflLowerObs G honest 0 (X ω) (W ω) (gradVal ω)) P =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log 2) := by
    let wrap : DflLowerObsSpace G Bool ℝ honest 0 →
        DflLowerObsSpace G Bool (EuclideanSpace ℝ (Fin 1)) honest 0 := fun obs ↦
      (obs.1, fun t j ↦ WithLp.toLp 2 fun _ ↦ obs.2.1 t j,
        fun t j ↦ WithLp.toLp 2 fun _ ↦ obs.2.2.1 t j,
        fun t j ↦ WithLp.toLp 2 fun _ ↦ obs.2.2.2.1 t j,
        fun t C ↦ WithLp.toLp 2 fun _ ↦ obs.2.2.2.2 t C)
    let unwrap : DflLowerObsSpace G Bool (EuclideanSpace ℝ (Fin 1)) honest 0 →
        DflLowerObsSpace G Bool ℝ honest 0 := fun obs ↦
      (obs.1, fun t j ↦ obs.2.1 t j 0, fun t j ↦ obs.2.2.1 t j 0,
        fun t j ↦ obs.2.2.2.1 t j 0, fun t C ↦ obs.2.2.2.2 t C 0)
    have hwrap : Measurable wrap := by
      have hm_to : Measurable (WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1)) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable
      refine measurable_fst.prodMk ((measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦
        hm_to.comp (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply j).comp
          ((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)))).prodMk
        ((measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦ hm_to.comp
          (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply j).comp ((measurable_pi_apply t).comp
            (measurable_fst.comp (measurable_snd.comp measurable_snd))))).prodMk
          ((measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦ hm_to.comp
            (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply j).comp
              ((measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp
                (measurable_snd.comp measurable_snd)))))).prodMk
            (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun C ↦ hm_to.comp
              (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply C).comp
                ((measurable_pi_apply t).comp (measurable_snd.comp (measurable_snd.comp
                  (measurable_snd.comp measurable_snd)))))))))
    have hunwrap : Measurable unwrap := by
      have hm_of : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
        (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ))).measurable
      refine measurable_fst.prodMk ((measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦
        hm_of.comp ((measurable_pi_apply j).comp ((measurable_pi_apply t).comp
          (measurable_fst.comp measurable_snd)))).prodMk
        ((measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦ hm_of.comp
          ((measurable_pi_apply j).comp ((measurable_pi_apply t).comp
            (measurable_fst.comp (measurable_snd.comp measurable_snd))))).prodMk
          ((measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦ hm_of.comp
            ((measurable_pi_apply j).comp ((measurable_pi_apply t).comp (measurable_fst.comp
              (measurable_snd.comp (measurable_snd.comp measurable_snd)))))).prodMk
            (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun C ↦ hm_of.comp
              ((measurable_pi_apply C).comp ((measurable_pi_apply t).comp (measurable_snd.comp
                (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))))
    have hinv : Function.LeftInverse unwrap wrap := fun obs ↦ by
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl rfl)))
    have heq_w : (fun ω ↦ dflLowerObs G honest 0 (X ω) (W ω) (gradVal ω)) =
        wrap ∘ fun ω ↦ dflLowerObs G honest 0 (threeNodeX ω.1) (threeNodeW ω.1)
          (threeNodeGrad ω.1) := by
      funext ω
      dsimp only [Function.comp_apply, wrap]
      rw [dflLowerObs_def, dflLowerObs_def]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (Prod.ext (funext fun t ↦ Fin.elim0 t) ?_)))
      · ext t j c; rfl
      · ext t C c; dsimp only
        have hsum_eq : ∀ f : Fin 3 → ℝ, (∑ j ∈ honestComponentNodes G honest C,
            (WithLp.toLp 2 (fun _ : Fin 1 ↦ f j))).ofLp c =
            ∑ j ∈ honestComponentNodes G honest C, f j := fun f ↦ by
          rw [WithLp.ofLp_sum, Finset.sum_apply]
        exact hsum_eq _
    have hm_low1 : Measurable fun p : Bool × Bool ↦
        dflLowerObs G honest 0 (threeNodeX p) (threeNodeW p) (threeNodeGrad p) :=
      Measurable.of_discrete
    have hX0_ae : AEMeasurable (fun ω ↦ X ω 0) P :=
      ((measurable_pi_apply 0).comp hX).aemeasurable
    have hlow_ae : AEMeasurable
        (fun ω ↦ dflLowerObs G honest 0 (threeNodeX ω.1) (threeNodeW ω.1) (threeNodeGrad ω.1))
        P := (hm_low1.comp measurable_fst).aemeasurable
    rw [heq_w, mutualInfoRV_comp_right_eq hX0_ae hlow_ae hwrap hunwrap hinv]
    have hlow_map : mutualInfoRV (fun ω ↦ threeNodeX ω.1 0)
        (fun ω ↦ dflLowerObs G honest 0 (threeNodeX ω.1) (threeNodeW ω.1) (threeNodeGrad ω.1))
        P =
        mutualInfoRV (fun p ↦ threeNodeX p 0)
          (fun p ↦ dflLowerObs G honest 0 (threeNodeX p) (threeNodeW p) (threeNodeGrad p))
          μData := by
      rw [mutualInfoRV_def, mutualInfoRV_def, ← hmap_fst]
      have hcomp : (fun ω : Ω ↦ (threeNodeX ω.1 0, dflLowerObs G honest 0 (threeNodeX ω.1)
          (threeNodeW ω.1) (threeNodeGrad ω.1))) =
          (fun p : Bool × Bool ↦ (threeNodeX p 0, dflLowerObs G honest 0 (threeNodeX p)
            (threeNodeW p) (threeNodeGrad p))) ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map (Measurable.of_discrete.prodMk hm_low1) measurable_fst]
    rw [hlow_map]; exact threeNode_path3_low_mi
  have hcfl_eq : mutualInfoRV (fun ω ↦ X ω 0)
      (fun ω ↦ cflObs honest 0 (X ω) (W ω) (gradVal ω)) P = ENNReal.ofReal (Real.log 2) := by
    let wrap : CflObsSpace (Fin 3) Bool ℝ honest 0 →
        CflObsSpace (Fin 3) Bool (EuclideanSpace ℝ (Fin 1)) honest 0 := fun obs ↦
      (obs.1, fun t j ↦ WithLp.toLp 2 fun _ ↦ obs.2.1 t j,
        fun t j ↦ WithLp.toLp 2 fun _ ↦ obs.2.2 t j)
    let unwrap : CflObsSpace (Fin 3) Bool (EuclideanSpace ℝ (Fin 1)) honest 0 →
        CflObsSpace (Fin 3) Bool ℝ honest 0 := fun obs ↦
      (obs.1, fun t j ↦ obs.2.1 t j 0, fun t j ↦ obs.2.2 t j 0)
    have hm_to : Measurable (WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable
    have hm_of : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
      (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ))).measurable
    have hwrap : Measurable wrap := measurable_fst.prodMk
      ((measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦ hm_to.comp
        (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply j).comp
          ((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)))).prodMk
        (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦ hm_to.comp
          (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply j).comp
            ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)))))
    have hunwrap : Measurable unwrap := measurable_fst.prodMk
      ((measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦ hm_of.comp
        ((measurable_pi_apply j).comp ((measurable_pi_apply t).comp
          (measurable_fst.comp measurable_snd)))).prodMk
        (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦ hm_of.comp
          ((measurable_pi_apply j).comp ((measurable_pi_apply t).comp
            (measurable_snd.comp measurable_snd)))))
    have heq_w : (fun ω ↦ cflObs honest 0 (X ω) (W ω) (gradVal ω)) =
        wrap ∘ fun ω ↦ cflObs honest 0 (threeNodeX ω.1) (threeNodeW ω.1) (threeNodeGrad ω.1) := by
      funext ω
      dsimp only [Function.comp_apply, wrap]
      rw [cflObs_def, cflObs_def]
      rfl
    have hm_cfl1 : Measurable fun p : Bool × Bool ↦
        cflObs honest 0 (threeNodeX p) (threeNodeW p) (threeNodeGrad p) :=
      Measurable.of_discrete
    have hX0_ae : AEMeasurable (fun ω ↦ X ω 0) P :=
      ((measurable_pi_apply 0).comp hX).aemeasurable
    have hcfl_ae : AEMeasurable
        (fun ω ↦ cflObs honest 0 (threeNodeX ω.1) (threeNodeW ω.1) (threeNodeGrad ω.1)) P :=
      (hm_cfl1.comp measurable_fst).aemeasurable
    rw [heq_w, mutualInfoRV_comp_right_eq hX0_ae hcfl_ae hwrap hunwrap (fun _ ↦ rfl)]
    have hcfl_map : mutualInfoRV (fun ω ↦ threeNodeX ω.1 0)
        (fun ω ↦ cflObs honest 0 (threeNodeX ω.1) (threeNodeW ω.1) (threeNodeGrad ω.1)) P =
        mutualInfoRV (fun p ↦ threeNodeX p 0)
          (fun p ↦ cflObs honest 0 (threeNodeX p) (threeNodeW p) (threeNodeGrad p)) μData := by
      rw [mutualInfoRV_def, mutualInfoRV_def, ← hmap_fst]
      have hcomp : (fun ω : Ω ↦ (threeNodeX ω.1 0, cflObs honest 0 (threeNodeX ω.1)
          (threeNodeW ω.1) (threeNodeGrad ω.1))) =
          (fun p : Bool × Bool ↦ (threeNodeX p 0, cflObs honest 0 (threeNodeX p)
            (threeNodeW p) (threeNodeGrad p))) ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map (Measurable.of_discrete.prodMk hm_cfl1) measurable_fst]
    rw [hcfl_map]; exact threeNode_cfl_mi
  refine ⟨Ω, inferInstance, P, hP, X, W, gradVal, Z_unit, hX, hW, hg, hZ, hZ_indep, hZ_law,
    hZ_data, hgrad_mem, ?_, ?_, ?_,
    thm_pas2_gaussian_upper_bound G honest 0 1 hX hW hg hZ hZ_indep hZ_law hZ_data hgrad_mem 0,
    thm_pas2_tendsto_lower_gaussian G honest 0 1 hX hW hg hZ hZ_indep hZ_law hZ_data hgrad_mem 0⟩
  · rw [hlow_eq]; exact half_log2_pos
  · rw [hlow_eq, hcfl_eq]; exact half_log2_lt_log2
  · rw [hcfl_eq]; exact ENNReal.ofReal_ne_top

/-- **Logistic regression zero-gap non-vacuity witness** (`\label{sec:experimentI}` /
`logistic_cor_mi_gap_eq_zero`): on `pathGraph 3` with `honest = {0, 1}`, `tMax = 1`, and a
single sample `X_0 ∈ {1, 2}` at node `0` with nonzero logit change at step `0`, all hypotheses of
`logistic_privacyGap_eq_zero_of_ne` and `logistic_cor_mi_gap_eq_zero` hold while
`0 < I(X_0; cflObs) = I(X_0; dflLowerObs) = log 2 ≠ ∞` and the privacy gap is `0`. -/
theorem exists_logistic_cor_mi_gap_eq_zero_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Fin 3 → ℝ) (W gradVal : Ω → ℕ → Fin 3 → ℝ × ℝ) (lbl : Ω → ℝ),
      let G := SimpleGraph.pathGraph 3
      let honest : Finset (Fin 3) := {0, 1}
      Measurable X ∧ Measurable W ∧ Measurable gradVal ∧
      (∀ ω s, gradVal ω s 0 =
        (logisticWeightGrad (fun _ : Fin 1 ↦ X ω 0) (fun _ ↦ lbl ω) (W ω s 0).1 (W ω s 0).2,
          logisticBiasGrad (fun _ : Fin 1 ↦ X ω 0) (fun _ ↦ lbl ω) (W ω s 0).1 (W ω s 0).2)) ∧
      (∀ ω, inner ℝ (W ω 1 0).1 (X ω 0) + (W ω 1 0).2 ≠
        inner ℝ (W ω 0 0).1 (X ω 0) + (W ω 0 0).2) ∧
      condMutualInfoRV (fun ω ↦ X ω 0)
        (fun ω (t : Fin 2) (j : {j : Fin 3 // j ∈ honest}) ↦ gradVal ω t.1 j.1)
        (fun ω ↦ dflLowerObs G honest 1 (X ω) (W ω) (gradVal ω)) P = 0 ∧
      mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ cflObs honest 1 (X ω) (W ω) (gradVal ω)) P =
        mutualInfoRV (fun ω ↦ X ω 0)
          (fun ω ↦ dflLowerObs G honest 1 (X ω) (W ω) (gradVal ω)) P ∧
      0 < mutualInfoRV (fun ω ↦ X ω 0)
        (fun ω ↦ cflObs honest 1 (X ω) (W ω) (gradVal ω)) P ∧
      mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ cflObs honest 1 (X ω) (W ω) (gradVal ω)) P ≠ ∞ := by
  let Ω := Bool
  let P : Measure Ω := uniformBoolMeasure
  have hP : IsProbabilityMeasure P := inferInstance
  let G := SimpleGraph.pathGraph 3
  let honest : Finset (Fin 3) := {0, 1}
  let X : Ω → Fin 3 → ℝ := fun ω j ↦ if j = 0 then (if ω then 2 else 1) else 0
  let lbl : Ω → ℝ := fun _ ↦ 1
  let W : Ω → ℕ → Fin 3 → ℝ × ℝ := fun _ s _ ↦ if s = 0 then (0, 0) else (1, 0)
  let gradVal : Ω → ℕ → Fin 3 → ℝ × ℝ := fun ω s j ↦
    (logisticWeightGrad (fun _ : Fin 1 ↦ X ω j) (fun _ ↦ lbl ω) (W ω s j).1 (W ω s j).2,
      logisticBiasGrad (fun _ : Fin 1 ↦ X ω j) (fun _ ↦ lbl ω) (W ω s j).1 (W ω s j).2)
  have hX : Measurable X := Measurable.of_discrete
  have hW : Measurable W := measurable_const
  have hg : Measurable gradVal := Measurable.of_discrete
  have hne : ∀ ω, inner ℝ (W ω 1 0).1 (X ω 0) + (W ω 1 0).2 ≠
      inner ℝ (W ω 0 0).1 (X ω 0) + (W ω 0 0).2 := fun ω ↦ by
    cases ω <;> simp [W, X]
  have hgap : condMutualInfoRV (fun ω ↦ X ω 0)
      (fun ω (t : Fin 2) (j : {j : Fin 3 // j ∈ honest}) ↦ gradVal ω t.1 j.1)
      (fun ω ↦ dflLowerObs G honest 1 (X ω) (W ω) (gradVal ω)) P = 0 :=
    logistic_privacyGap_eq_zero_of_ne G honest 1 0 Nat.zero_lt_one 0 (by decide) X W gradVal
      (fun ω ↦ X ω 0) lbl
      (fun ω (t : Fin 2) (j : {j : Fin 3 // j ∈ honest}) ↦ gradVal ω t.1 j.1)
      hX hW hg ((measurable_pi_apply 0).comp hX)
      (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦
        (measurable_pi_apply j.1).comp ((measurable_pi_apply t.1).comp hg))
      (fun _ _ ↦ rfl) hne
  have hcfl_eq_low : mutualInfoRV (fun ω ↦ X ω 0)
      (fun ω ↦ cflObs honest 1 (X ω) (W ω) (gradVal ω)) P =
      mutualInfoRV (fun ω ↦ X ω 0)
        (fun ω ↦ dflLowerObs G honest 1 (X ω) (W ω) (gradVal ω)) P := by
    rw [cflObs_mi_eq_dflLower_add_gap (P := P) G honest 1 hX hW hg 0, hgap, add_zero]
  have hcfl_mi : mutualInfoRV (fun ω ↦ X ω 0)
      (fun ω ↦ cflObs honest 1 (X ω) (W ω) (gradVal ω)) P = ENNReal.ofReal (Real.log 2) := by
    let XOf : ℝ → Fin 3 → ℝ := fun x j ↦ if j = 0 then x else 0
    let gradOf : ℝ → ℕ → Fin 3 → ℝ × ℝ := fun x s j ↦
      (logisticWeightGrad (fun _ : Fin 1 ↦ XOf x j) (fun _ ↦ 1) (W true s j).1 (W true s j).2,
        logisticBiasGrad (fun _ : Fin 1 ↦ XOf x j) (fun _ ↦ 1) (W true s j).1 (W true s j).2)
    have hXOf : Measurable XOf := measurable_pi_iff.mpr fun j ↦ by
      by_cases hj : j = 0 <;> simp only [XOf, hj, ↓reduceIte] <;> fun_prop
    have hgradOf : Measurable gradOf := by
      refine measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun j ↦ ?_
      dsimp only [gradOf]
      simp only [logisticWeightGrad_apply, logisticBiasGrad_apply, Fin.sum_univ_one]
      have hXj : Measurable fun x : ℝ ↦ XOf x j := (measurable_pi_apply j).comp hXOf
      refine (((continuous_sigmoid.measurable.comp ?_).sub measurable_const).smul hXj).prodMk
        ((continuous_sigmoid.measurable.comp ?_).sub measurable_const) <;>
        exact (continuous_inner.measurable.comp (measurable_const.prodMk hXj)).add measurable_const
    let g₁ : ℝ → CflObsSpace (Fin 3) ℝ (ℝ × ℝ) honest 1 := fun x ↦
      cflObs honest 1 (XOf x) (W true) (gradOf x)
    have hg₁ : Measurable g₁ := Measurable.cflObs hXOf measurable_const hgradOf
    let g₂ : CflObsSpace (Fin 3) ℝ (ℝ × ℝ) honest 1 → ℝ := fun obs ↦
      (obs.2.2 1 0 - obs.2.2 0 0).2⁻¹ • (obs.2.2 1 0 - obs.2.2 0 0).1
    have hdiff_meas : Measurable fun obs : CflObsSpace (Fin 3) ℝ (ℝ × ℝ) honest 1 ↦
        obs.2.2 1 0 - obs.2.2 0 0 := by fun_prop
    have hg₂ : Measurable g₂ :=
      (measurable_inv.comp (measurable_snd.comp hdiff_meas)).smul (measurable_fst.comp hdiff_meas)
    have hcomp1 : (fun ω ↦ cflObs honest 1 (X ω) (W ω) (gradVal ω)) =ᵐ[P]
        g₁ ∘ (fun ω ↦ X ω 0) := Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Function.comp_apply, g₁]
      have hX_eq : XOf (X ω 0) = X ω := funext fun j ↦ by
        fin_cases j <;> simp [XOf, X]
      have hW_eq : W true = W ω := rfl
      have hg_eq : gradOf (X ω 0) = gradVal ω := funext fun s ↦ funext fun j ↦ by
        simp [gradOf, gradVal, hX_eq, hW_eq, lbl]
      rw [hX_eq, hW_eq, hg_eq]
    have hcomp2 : g₂ ∘ (fun ω ↦ cflObs honest 1 (X ω) (W ω) (gradVal ω)) = fun ω ↦ X ω 0 := by
      funext ω
      dsimp only [Function.comp_apply, g₂]
      rw [cflObs_def]
      exact (logistic_recover_sample_of_ne (fun _ : Fin 1 ↦ X ω 0) (fun _ ↦ lbl ω)
        (fun s _ ↦ (W ω s 0).1) (fun s _ ↦ (W ω s 0).2) 0 (0 : Fin 3) (hne ω)).2
    have heq_id : mutualInfoRV (fun ω ↦ X ω 0)
        (fun ω ↦ cflObs honest 1 (X ω) (W ω) (gradVal ω)) P =
        mutualInfoRV (fun ω ↦ X ω 0) (fun ω ↦ X ω 0) P :=
      mutualInfoRV_eq_of_ae_factors ((measurable_pi_apply 0).comp hX).aemeasurable
        ((measurable_pi_apply 0).comp hX).aemeasurable
        (Measurable.cflObs hX hW hg).aemeasurable hg₁ hg₂ hcomp1
        (Filter.Eventually.of_forall (congrFun hcomp2.symm))
    let enc : Bool → ℝ := fun b ↦ if b then 2 else 1
    let dec : ℝ → Bool := fun r ↦ if r = 2 then true else false
    have henc : Measurable enc := Measurable.of_discrete
    have hdec : Measurable dec :=
      Measurable.ite ((measurableSet_singleton (2 : ℝ)).preimage measurable_id)
        measurable_const measurable_const
    have henc_dec : ∀ b : Bool, dec (enc b) = b := fun b ↦ by cases b <;> norm_num [enc, dec]
    have hX_comp : (fun ω : Bool ↦ X ω 0) = enc ∘ id := funext fun b ↦ rfl
    rw [heq_id, hX_comp,
      mutualInfoRV_comp_left_eq measurable_id.aemeasurable
        (henc.comp measurable_id).aemeasurable henc hdec henc_dec,
      mutualInfoRV_comp_right_eq measurable_id.aemeasurable measurable_id.aemeasurable
        henc hdec henc_dec]
    exact mutualInfoRV_self_uniformBool measurable_id Measure.map_id
  refine ⟨Ω, inferInstance, P, hP, X, W, gradVal, lbl, hX, hW, hg, fun _ _ ↦ rfl, hne,
    hgap, hcfl_eq_low, ?_, ?_⟩
  · rw [hcfl_mi, ENNReal.ofReal_pos]; exact Real.log_pos one_lt_two
  · rw [hcfl_mi]; exact ENNReal.ofReal_ne_top

end JointWitnesses

end Papers.arxiv_2407_09324
