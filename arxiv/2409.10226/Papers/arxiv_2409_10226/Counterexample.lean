module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenrui Yu, Richard Heusdens, Jun Pang,
   Qiongxiu Li, "Privacy-Preserving Distributed Maximum Consensus Without Accuracy Loss",
   arXiv:2409.10226 (v1), https://arxiv.org/abs/2409.10226. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10226.Privacy

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity Witness and Necessity of All-Honest No-Exchange Condition

This module provides two concrete constructions on the 2-node connected graph
`K₂ = (⊤ : SimpleGraph (Fin 2))` with penalty `c = 1` and horizon `tMax = 1`:

1. **Intended-domain non-vacuity witness (`theorem_1_nonvacuity_witness`)**: a non-degenerate
   probability space `(Ω, P)` with mutually independent initial secrets and duals, non-constant
   honest secret $S_0 \in \{-4, -3\}$ (`Var[S_0; P] = 1/4 > 0`), and initial dummy dual
   $Z_{0|0'}^{(0)} \in \{-20, -10\}$ such that the no-exchange condition (`\eqref{eq:cond}`) holds
   almost surely at the honest node `0` for all $t \le 1$, witnessing every hypothesis of
   `theorem_1_mutualInfo_eq` jointly on a genuine connected graph.
2. **Necessity of `\eqref{eq:cond}` across all honest nodes
   (`step_c_factorization_counterexample`)**:
   when both nodes `0` and `1` are honest (`isCorrupt = fun _ ↦ false`), node `0` satisfies
   `\eqref{eq:cond}` for all $t \le 1$, while node `1` violates `\eqref{eq:cond}` at $t = 0$.
   Two distinct secret profiles $s^{(A)} = (-4, 10)$ and $s^{(B)} = (-4, 20)$ yield the exact
   same sufficient statistic $\mathcal{W}$ (`sufficientStatistic`) yet distinct adversary
   observations $\mathcal{O}$ (since $x_1^{(2)}$ equals $195/4$ vs $105/2$), proving
   that no decoder (in particular, not `pf.thm1` step `(c)`) can recover $\mathcal{O}$ from
   $\mathcal{W}$ under the single-node hypothesis `\eqref{eq:cond}` at node `0` alone.

## Main declarations

* `Papers.«arxiv-2409.10226».twoNodeGraph`: the connected 2-vertex complete graph on `Fin 2`.
* `Papers.«arxiv-2409.10226».twoNodeGraph_connected`: proof that `twoNodeGraph` is connected.
* `Papers.«arxiv-2409.10226».theorem_1_nonvacuity_witness`: joint intended-domain satisfaction of
  the hypotheses and conclusion of `theorem_1_mutualInfo_eq` with non-zero secret variance.
* `Papers.«arxiv-2409.10226».step_c_factorization_counterexample`: explicit proof that
  single-node `\eqref{eq:cond}` at node `0` does not suffice to determine $\mathcal{O}$ from
  $\mathcal{W}$ when honest node `1` violates `\eqref{eq:cond}`.

## Source correspondence

* Section III.B & Appendix A (`\label{thm.1}`, `\label{pf.thm1}` step `(c)`):
  `theorem_1_nonvacuity_witness`, `step_c_factorization_counterexample`.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal

namespace Papers.arxiv_2409_10226

/-- The 2-node connected complete graph $K_2$ on `Fin 2`. -/
abbrev twoNodeGraph : SimpleGraph (Fin 2) := ⊤

/-- `twoNodeGraph` is connected. -/
theorem twoNodeGraph_connected : twoNodeGraph.Connected where
  preconnected u v := by
    fin_cases u <;> fin_cases v
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Reachable.refl 1

/-- Two-node dual state with zero regular-edge duals and explicit regular-dummy / dummy-regular
values `(zRD0, zRD1)` and `(zDR0, zDR1)`. -/
@[expose] def twoNodeDualState (zRD0 zRD1 zDR0 zDR1 : ℝ) : DualState (Fin 2) where
  zReg _ _ := 0
  zRegDum := ![zRD0, zRD1]
  zDumReg := ![zDR0, zDR1]

/-! ### Deterministic 2-Node Trajectory Calculations -/

section TwoNodeCalculations

private lemma twoNode_neighborFinset_zero :
    twoNodeGraph.neighborFinset 0 = {1} := by
  ext x
  fin_cases x <;> decide

private lemma twoNode_neighborFinset_one :
    twoNodeGraph.neighborFinset 1 = {0} := by
  ext x
  fin_cases x <;> decide

private lemma twoNode_degree_zero : twoNodeGraph.degree 0 = 1 := by
  rw [← card_neighborFinset_eq_degree, twoNode_neighborFinset_zero, Finset.card_singleton]

private lemma twoNode_degree_one : twoNodeGraph.degree 1 = 1 := by
  rw [← card_neighborFinset_eq_degree, twoNode_neighborFinset_one, Finset.card_singleton]

private lemma twoNode_xNext_zero (s0 s1 : ℝ) (st : DualState (Fin 2)) :
    xNext twoNodeGraph 1 ![s0, s1] st 0 =
      (-1 - st.zReg 0 1 + (st.zRegDum 0 + (1 / 2 : ℝ) * s0)) / 2 := by
  rw [xNext_def, twoNode_neighborFinset_zero, twoNode_degree_zero, Finset.sum_singleton]
  have he : edgeSign (0 : Fin 2) 1 = 1 := edgeSign_of_lt (by decide)
  rw [he]
  norm_num

private lemma twoNode_xNext_one (s0 s1 : ℝ) (st : DualState (Fin 2)) :
    xNext twoNodeGraph 1 ![s0, s1] st 1 =
      (-1 + st.zReg 1 0 + (st.zRegDum 1 + (1 / 2 : ℝ) * s1)) / 2 := by
  rw [xNext_def, twoNode_neighborFinset_one, twoNode_degree_one, Finset.sum_singleton]
  have he : edgeSign (1 : Fin 2) 0 = -1 := edgeSign_of_gt (by decide)
  rw [he]
  norm_num

private lemma twoNode_noExchange_zero_t0 {s0 s1 zRD0 zRD1 zDR0 zDR1 : ℝ}
    (hs0 : s0 ≤ -3) (hzDR0 : zDR0 ≤ -10) :
    noExchangeCond twoNodeGraph 1 ![s0, s1]
      (dualIter twoNodeGraph 1 ![s0, s1] (twoNodeDualState zRD0 zRD1 zDR0 zDR1) 0) 0 := by
  rw [noExchangeCond_iff, yRegDum_def, yDumReg_def, dualIter_zero, twoNode_xNext_zero]
  simp only [twoNodeDualState, Matrix.cons_val_zero]
  linarith

private lemma twoNode_noExchange_zero_t1 {s0 s1 zRD0 zRD1 zDR0 zDR1 : ℝ}
    (hs0 : s0 ≤ -3) (hzDR0 : zDR0 ≤ -10) (hz1 : 0 ≤ zRD1 + (1 / 2 : ℝ) * s1) :
    noExchangeCond twoNodeGraph 1 ![s0, s1]
      (dualIter twoNodeGraph 1 ![s0, s1] (twoNodeDualState zRD0 zRD1 zDR0 zDR1) 1) 0 := by
  have hnex0 := twoNode_noExchange_zero_t0 (s1 := s1) (zRD0 := zRD0) (zRD1 := zRD1)
    (zDR1 := zDR1) hs0 hzDR0
  have he10 : edgeSign (1 : Fin 2) 0 = -1 := edgeSign_of_gt (by decide)
  have h_st1_zRD := stepDual_zRegDum_of_noExchange _ _ _ _ hnex0
  have h_st1_zDR := stepDual_zDumReg_of_noExchange _ _ _ _ hnex0
  simp only [dualIter_zero, twoNode_xNext_zero, twoNodeDualState, Matrix.cons_val_zero]
    at h_st1_zRD h_st1_zDR
  simp only [noExchangeCond_iff, yRegDum_def, yDumReg_def, dualIter_succ, h_st1_zRD, h_st1_zDR,
    twoNode_xNext_zero, stepDual_zReg, he10, dualIter_zero, twoNode_xNext_one,
    twoNodeDualState, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linarith

private lemma twoNode_not_noExchange_one_t0 {s0 s1 zRD0 zRD1 zDR0 zDR1 : ℝ}
    (hs1 : 10 ≤ s1) (hzRD1 : zRD1 = 100) (hzDR1 : zDR1 = 100) :
    ¬noExchangeCond twoNodeGraph 1 ![s0, s1]
      (dualIter twoNodeGraph 1 ![s0, s1] (twoNodeDualState zRD0 zRD1 zDR0 zDR1) 0) 1 := by
  rw [noExchangeCond_iff, yRegDum_def, yDumReg_def, dualIter_zero, twoNode_xNext_one]
  simp only [twoNodeDualState, Matrix.cons_val_one, Matrix.cons_val_fin_one, hzRD1, hzDR1]
  linarith

end TwoNodeCalculations

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

private noncomputable def twoPointMeasure (a b : ℝ) : Measure ℝ :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac a) + ((1 / 2 : ℝ≥0∞) • Measure.dirac b)

private instance instIsProbabilityMeasure_twoPoint (a b : ℝ) :
    IsProbabilityMeasure (twoPointMeasure a b) where
  measure_univ := by
    simp only [twoPointMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      one_div]
    exact ENNReal.inv_two_add_inv_two

private lemma memLp_id_twoPoint (a b : ℝ) : MemLp (id : ℝ → ℝ) 2 (twoPointMeasure a b) := by
  refine memLp_two_iff_integrable_sq aestronglyMeasurable_id |>.mpr ?_
  simp only [twoPointMeasure, id_eq]
  exact ((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by norm_num))

private lemma integral_id_twoPoint (a b : ℝ) :
    ∫ x : ℝ, x ∂(twoPointMeasure a b) = (a + b) / 2 := by
  rw [twoPointMeasure,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
      ((integrable_dirac (by simp)).smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num
  ring

private lemma variance_id_twoPoint (a b : ℝ) :
    Var[(id : ℝ → ℝ); twoPointMeasure a b] = ((a - b) / 2) ^ 2 := by
  rw [variance_eq_integral aemeasurable_id]
  simp only [id_eq]
  rw [integral_id_twoPoint, twoPointMeasure,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
      ((integrable_dirac (by simp)).smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num
  ring

private noncomputable def witnessCoordMeasure :
    InitVarIndex (Fin 2) twoNodeGraph → Measure ℝ
  | Sum.inl 0 => twoPointMeasure (-4) (-3)
  | Sum.inl 1 => Measure.dirac 0
  | Sum.inr (Sum.inl 0) => twoPointMeasure (-20) (-10)
  | Sum.inr (Sum.inl 1) => Measure.dirac 0
  | Sum.inr (Sum.inr (Sum.inl 0)) => Measure.dirac (-10)
  | Sum.inr (Sum.inr (Sum.inl 1)) => Measure.dirac 0
  | Sum.inr (Sum.inr (Sum.inr _)) => Measure.dirac 0

private instance instIsProbabilityMeasure_witnessCoord
    (idx : InitVarIndex (Fin 2) twoNodeGraph) :
    IsProbabilityMeasure (witnessCoordMeasure idx) := by
  rcases idx with (j | j | j | e)
  · fin_cases j
    · exact instIsProbabilityMeasure_twoPoint (-4) (-3)
    · dsimp only [witnessCoordMeasure]; infer_instance
  · fin_cases j
    · exact instIsProbabilityMeasure_twoPoint (-20) (-10)
    · dsimp only [witnessCoordMeasure]; infer_instance
  · fin_cases j <;> (dsimp only [witnessCoordMeasure]; infer_instance)
  · dsimp only [witnessCoordMeasure]; infer_instance

/-- **Intended-domain non-vacuity witness for `theorem_1_mutualInfo_eq`**:
On the 2-node connected graph `twoNodeGraph` with penalty `c = 1`, horizon `tMax = 1`, honest node
`0`, and corrupt node `1`, there exists a probability measure `P` on the canonical product space of
initial variables `InitVarIndex (Fin 2) twoNodeGraph → ℝ` with mutually independent coordinates,
non-degenerate secret `S 0` (`Var[S 0; P] = 1/4 > 0`), and honest no-exchange condition
`\eqref{eq:cond}` satisfied at all `t ≤ 1`, for which `theorem_1_mutualInfo_eq` holds
non-trivially. -/
theorem theorem_1_nonvacuity_witness :
    ∃ (P : Measure (InitVarIndex (Fin 2) twoNodeGraph → ℝ)) (_ : IsProbabilityMeasure P),
      let isCorrupt : Fin 2 → Bool := fun j ↦ decide (j = 1)
      let S : Fin 2 → (InitVarIndex (Fin 2) twoNodeGraph → ℝ) → ℝ := fun j ω ↦ ω (Sum.inl j)
      let z₀_regDum : Fin 2 → (InitVarIndex (Fin 2) twoNodeGraph → ℝ) → ℝ :=
        fun j ω ↦ ω (Sum.inr (Sum.inl j))
      let z₀_dumReg : Fin 2 → (InitVarIndex (Fin 2) twoNodeGraph → ℝ) → ℝ :=
        fun j ω ↦ ω (Sum.inr (Sum.inr (Sum.inl j)))
      let z₀_reg : {e : Fin 2 × Fin 2 // twoNodeGraph.Adj e.1 e.2} →
          (InitVarIndex (Fin 2) twoNodeGraph → ℝ) → ℝ :=
        fun e ω ↦ ω (Sum.inr (Sum.inr (Sum.inr e)))
      MemLp (S 0) 2 P ∧
      0 < Var[S 0; P] ∧
      iIndepFun (fun idx ω ↦
        packInitVars twoNodeGraph (fun j ↦ S j ω) (fun j ↦ z₀_regDum j ω)
          (fun j ↦ z₀_dumReg j ω) (fun e ↦ z₀_reg e ω) idx) P ∧
      mutualInfoRV (S 0)
        (fun ω ↦ adversaryObs twoNodeGraph isCorrupt 1 1 (fun v ↦ S v ω)
          (initDualState twoNodeGraph (fun e ↦ z₀_reg e ω) (fun v ↦ z₀_regDum v ω)
            (fun v ↦ z₀_dumReg v ω))) P =
        mutualInfoRV (S 0) (fun ω ↦ z₀_regDum 0 ω + (1 / 2 : ℝ) * 1 * S 0 ω) P := by
  let P : Measure (InitVarIndex (Fin 2) twoNodeGraph → ℝ) := Measure.pi witnessCoordMeasure
  refine ⟨P, inferInstance, ?_⟩
  dsimp only
  let isCorrupt : Fin 2 → Bool := fun j ↦ decide (j = 1)
  let S : Fin 2 → (InitVarIndex (Fin 2) twoNodeGraph → ℝ) → ℝ := fun j ω ↦ ω (Sum.inl j)
  let z₀_regDum : Fin 2 → (InitVarIndex (Fin 2) twoNodeGraph → ℝ) → ℝ :=
    fun j ω ↦ ω (Sum.inr (Sum.inl j))
  let z₀_dumReg : Fin 2 → (InitVarIndex (Fin 2) twoNodeGraph → ℝ) → ℝ :=
    fun j ω ↦ ω (Sum.inr (Sum.inr (Sum.inl j)))
  let z₀_reg : {e : Fin 2 × Fin 2 // twoNodeGraph.Adj e.1 e.2} →
      (InitVarIndex (Fin 2) twoNodeGraph → ℝ) → ℝ :=
    fun e ω ↦ ω (Sum.inr (Sum.inr (Sum.inr e)))
  have hS_meas : ∀ j, Measurable (S j) := fun j ↦ measurable_pi_apply (Sum.inl j)
  have hRegDum_meas : ∀ j, Measurable (z₀_regDum j) :=
    fun j ↦ measurable_pi_apply (Sum.inr (Sum.inl j))
  have hDumReg_meas : ∀ j, Measurable (z₀_dumReg j) :=
    fun j ↦ measurable_pi_apply (Sum.inr (Sum.inr (Sum.inl j)))
  have hReg_meas : ∀ e, Measurable (z₀_reg e) :=
    fun e ↦ measurable_pi_apply (Sum.inr (Sum.inr (Sum.inr e)))
  have hmapS0 : P.map (S 0) = twoPointMeasure (-4) (-3) :=
    (measurePreserving_eval witnessCoordMeasure (Sum.inl 0)).map_eq
  have hmem : MemLp (S 0) 2 P := by
    have h := (memLp_map_measure_iff aestronglyMeasurable_id
      (hS_meas 0).aemeasurable (μ := P)).mp
      (hmapS0.symm ▸ memLp_id_twoPoint (-4) (-3))
    exact h
  have hvar_pos : 0 < Var[S 0; P] := by
    have hv : Var[S 0; P] = Var[(id : ℝ → ℝ); twoPointMeasure (-4) (-3)] := by
      rw [← hmapS0, variance_eq_integral aemeasurable_id,
        variance_eq_integral (hS_meas 0).aemeasurable,
        integral_map (hS_meas 0).aemeasurable aestronglyMeasurable_id,
        integral_map (hS_meas 0).aemeasurable (by fun_prop)]
      rfl
    rw [hv, variance_id_twoPoint]
    norm_num
  have hindep : iIndepFun (fun idx ω ↦
      packInitVars twoNodeGraph (fun j ↦ S j ω) (fun j ↦ z₀_regDum j ω)
        (fun j ↦ z₀_dumReg j ω) (fun e ↦ z₀_reg e ω) idx) P := by
    have heq : (fun idx (ω : InitVarIndex (Fin 2) twoNodeGraph → ℝ) ↦
        packInitVars twoNodeGraph (fun j ↦ S j ω) (fun j ↦ z₀_regDum j ω)
          (fun j ↦ z₀_dumReg j ω) (fun e ↦ z₀_reg e ω) idx) =
        fun idx ω ↦ id (ω idx) := by
      ext idx ω
      rcases idx with (j | j | j | e) <;> rfl
    rw [heq]
    exact iIndepFun_pi fun _ ↦ aemeasurable_id
  let goodSet : Set (InitVarIndex (Fin 2) twoNodeGraph → ℝ) :=
    {ω | S 0 ω ≤ -3 ∧ z₀_dumReg 0 ω ≤ -10 ∧ S 1 ω = 0 ∧ z₀_regDum 1 ω = 0 ∧
      ∀ e, z₀_reg e ω = 0}
  have hgood_ae : ∀ᵐ ω ∂P, ω ∈ goodSet := by
    rw [ae_iff]
    have hsub : goodSetᶜ ⊆
        {ω | ¬(S 0 ω ≤ -3)} ∪ ({ω | ¬(z₀_dumReg 0 ω ≤ -10)} ∪
          ({ω | S 1 ω ≠ 0} ∪ ({ω | z₀_regDum 1 ω ≠ 0} ∪ ⋃ e, {ω | z₀_reg e ω ≠ 0}))) := by
      intro ω hω
      simp only [goodSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_forall] at hω
      rcases hω with h1 | h2 | h3 | h4 | ⟨e, he⟩
      · exact Set.mem_union_left _ h1
      · exact Set.mem_union_right _ (Set.mem_union_left _ h2)
      · exact Set.mem_union_right _ (Set.mem_union_right _ (Set.mem_union_left _ h3))
      · exact Set.mem_union_right _
          (Set.mem_union_right _ (Set.mem_union_right _ (Set.mem_union_left _ h4)))
      · exact Set.mem_union_right _
          (Set.mem_union_right _ (Set.mem_union_right _ (Set.mem_union_right _
            (Set.mem_iUnion.mpr ⟨e, he⟩))))
    refine measure_mono_null hsub
      (measure_union_null ?_ (measure_union_null ?_
        (measure_union_null ?_ (measure_union_null ?_ ?_))))
    · have hm1 : MeasurableSet {x : ℝ | ¬(x ≤ -3)} :=
        (measurableSet_le measurable_id measurable_const).compl
      have h1 : {ω : InitVarIndex (Fin 2) twoNodeGraph → ℝ | ¬(S 0 ω ≤ -3)} =
          (S 0) ⁻¹' {x : ℝ | ¬(x ≤ -3)} := rfl
      rw [h1, ← Measure.map_apply (hS_meas 0) hm1, hmapS0]
      simp [twoPointMeasure]
      norm_num
    · have hm2 : MeasurableSet {x : ℝ | ¬(x ≤ -10)} :=
        (measurableSet_le measurable_id measurable_const).compl
      have hmapZ : P.map (z₀_dumReg 0) = Measure.dirac (-10) :=
        (measurePreserving_eval witnessCoordMeasure (Sum.inr (Sum.inr (Sum.inl 0)))).map_eq
      have h2 : {ω : InitVarIndex (Fin 2) twoNodeGraph → ℝ | ¬(z₀_dumReg 0 ω ≤ -10)} =
          (z₀_dumReg 0) ⁻¹' {x : ℝ | ¬(x ≤ -10)} := rfl
      rw [h2, ← Measure.map_apply (hDumReg_meas 0) hm2, hmapZ]
      simp
    · have hmS1 : MeasurableSet {x : ℝ | x ≠ (0 : ℝ)} := (measurableSet_singleton 0).compl
      have hmapS1 : P.map (S 1) = Measure.dirac 0 :=
        (measurePreserving_eval witnessCoordMeasure (Sum.inl 1)).map_eq
      have h3 : {ω : InitVarIndex (Fin 2) twoNodeGraph → ℝ | S 1 ω ≠ 0} =
          (S 1) ⁻¹' {x : ℝ | x ≠ 0} := rfl
      rw [h3, ← Measure.map_apply (hS_meas 1) hmS1, hmapS1]
      simp
    · have hmR1 : MeasurableSet {x : ℝ | x ≠ (0 : ℝ)} := (measurableSet_singleton 0).compl
      have hmapR1 : P.map (z₀_regDum 1) = Measure.dirac 0 :=
        (measurePreserving_eval witnessCoordMeasure (Sum.inr (Sum.inl 1))).map_eq
      have h4 : {ω : InitVarIndex (Fin 2) twoNodeGraph → ℝ | z₀_regDum 1 ω ≠ 0} =
          (z₀_regDum 1) ⁻¹' {x : ℝ | x ≠ 0} := rfl
      rw [h4, ← Measure.map_apply (hRegDum_meas 1) hmR1, hmapR1]
      simp
    · refine measure_iUnion_null fun e ↦ ?_
      have hm3 : MeasurableSet {x : ℝ | x ≠ (0 : ℝ)} := (measurableSet_singleton 0).compl
      have hmapE : P.map (z₀_reg e) = Measure.dirac 0 :=
        (measurePreserving_eval witnessCoordMeasure (Sum.inr (Sum.inr (Sum.inr e)))).map_eq
      have h3 : {ω : InitVarIndex (Fin 2) twoNodeGraph → ℝ | z₀_reg e ω ≠ 0} =
          (z₀_reg e) ⁻¹' {x : ℝ | x ≠ 0} := rfl
      rw [h3, ← Measure.map_apply (hReg_meas e) hm3, hmapE]
      simp
  let obs : (InitVarIndex (Fin 2) twoNodeGraph → ℝ) →
      AdversaryObs (Fin 2) twoNodeGraph isCorrupt 1 := fun ω ↦
    adversaryObs twoNodeGraph isCorrupt 1 1 (fun v ↦ S v ω)
      (initDualState twoNodeGraph (fun e ↦ z₀_reg e ω) (fun v ↦ z₀_regDum v ω)
        (fun v ↦ z₀_dumReg v ω))
  let suff : (InitVarIndex (Fin 2) twoNodeGraph → ℝ) →
      SufficientStatistic (Fin 2) twoNodeGraph isCorrupt := fun ω ↦
    sufficientStatistic twoNodeGraph isCorrupt 1 (fun v ↦ S v ω)
      (initDualState twoNodeGraph (fun e ↦ z₀_reg e ω) (fun v ↦ z₀_regDum v ω)
        (fun v ↦ z₀_dumReg v ω))
  have hae_obs : obs =ᵐ[P] reconstructObs twoNodeGraph isCorrupt 1 1 ∘ suff := by
    filter_upwards [hgood_ae] with ω ⟨hs0, hzDR0, hs1, hzRD1, hzReg⟩
    refine (reconstructObs_eq_adversaryObs twoNodeGraph isCorrupt one_ne_zero 1
      (fun v ↦ S v ω) (initDualState twoNodeGraph (fun e ↦ z₀_reg e ω)
        (fun v ↦ z₀_regDum v ω) (fun v ↦ z₀_dumReg v ω)) ?_).symm
    intro j hj t ht
    have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · simp [isCorrupt] at hj
    subst hj0
    have hvec : (fun v : Fin 2 ↦ S v ω) = ![S 0 ω, S 1 ω] := by
      ext v; fin_cases v <;> rfl
    have hst : initDualState twoNodeGraph (fun e ↦ z₀_reg e ω) (fun v ↦ z₀_regDum v ω)
        (fun v ↦ z₀_dumReg v ω) =
        twoNodeDualState (z₀_regDum 0 ω) (z₀_regDum 1 ω) (z₀_dumReg 0 ω) (z₀_dumReg 1 ω) := by
      ext
      · rename_i u v
        fin_cases u <;> fin_cases v
        · rfl
        · rw [initDualState_zReg _ _ _ _ (by decide), hzReg]; rfl
        · rw [initDualState_zReg _ _ _ _ (by decide), hzReg]; rfl
        · rfl
      · rename_i u
        fin_cases u <;> rfl
      · rename_i u
        fin_cases u <;> rfl
    rw [hvec, hst]
    interval_cases t
    · exact twoNode_noExchange_zero_t0 (s1 := S 1 ω) (zRD0 := z₀_regDum 0 ω)
        (zRD1 := z₀_regDum 1 ω) (zDR1 := z₀_dumReg 1 ω) hs0 hzDR0
    · exact twoNode_noExchange_zero_t1 (s1 := S 1 ω) (zRD0 := z₀_regDum 0 ω)
        (zRD1 := z₀_regDum 1 ω) (zDR1 := z₀_dumReg 1 ω) hs0 hzDR0 (by linarith)
  have hsuff_meas : Measurable suff := by
    refine Measurable.prodMk (measurable_pi_iff.mpr fun j ↦ hS_meas j.1)
      (Measurable.prodMk
        (measurable_pi_iff.mpr fun j ↦ (hRegDum_meas j.1).prodMk (hDumReg_meas j.1))
        (Measurable.prodMk (measurable_pi_iff.mpr fun e ↦ ?_)
          (measurable_pi_iff.mpr fun j ↦ ?_)))
    · have hze : (fun x ↦ (initDualState twoNodeGraph (fun e ↦ z₀_reg e x)
          (fun v ↦ z₀_regDum v x) (fun v ↦ z₀_dumReg v x)).zReg e.1.1 e.1.2) = z₀_reg e :=
        funext fun x ↦ initDualState_zReg _ _ _ _ e.2
      rw [hze]
      exact hReg_meas e
    · dsimp only [suff]
      simp only [initDualState_zRegDum]
      exact (hRegDum_meas j.1).add (measurable_const.mul (hS_meas j.1))
  have hobs_aemeas : AEMeasurable obs P :=
    ((measurable_reconstructObs twoNodeGraph isCorrupt 1 1).comp hsuff_meas).aemeasurable.congr
      hae_obs.symm
  have hmi_eq_reconstruct :
      mutualInfoRV (S 0) obs P =
        mutualInfoRV (S 0) (reconstructObs twoNodeGraph isCorrupt 1 1 ∘ suff) P := by
    rw [mutualInfoRV_def, mutualInfoRV_def]
    congr 1
    refine Measure.map_congr ?_
    filter_upwards [hae_obs] with ω hω
    simp [hω]
  have hmasked_eq : (fun ω ↦ z₀_regDum 0 ω + (1 / 2 : ℝ) * 1 * S 0 ω) =
      extractMaskedSecret twoNodeGraph isCorrupt 1 1 0 ∘ obs := by
    ext ω
    exact (extractMaskedSecret_eq twoNodeGraph isCorrupt one_ne_zero 1 0 (fun v ↦ S v ω)
      (initDualState twoNodeGraph (fun e ↦ z₀_reg e ω) (fun v ↦ z₀_regDum v ω)
        (fun v ↦ z₀_dumReg v ω))).symm
  have h1 : mutualInfoRV (S 0) (fun ω ↦ z₀_regDum 0 ω + (1 / 2 : ℝ) * 1 * S 0 ω) P ≤
      mutualInfoRV (S 0) obs P := by
    rw [hmasked_eq]
    have hle := mutualInfoRV_comp_le (P := P) (hS_meas 0).aemeasurable hobs_aemeas
      measurable_id (measurable_extractMaskedSecret twoNodeGraph isCorrupt 1 1 0)
    simpa [Function.comp_def] using hle
  have h2 : mutualInfoRV (S 0) obs P ≤ mutualInfoRV (S 0) suff P := by
    rw [hmi_eq_reconstruct]
    have hle := mutualInfoRV_comp_le (P := P) (hS_meas 0).aemeasurable hsuff_meas.aemeasurable
      measurable_id (measurable_reconstructObs twoNodeGraph isCorrupt 1 1)
    simpa [Function.comp_def] using hle
  let idxLeft : Set (InitVarIndex (Fin 2) twoNodeGraph) := {Sum.inl 0, Sum.inr (Sum.inl 0)}
  let idxRight : Set (InitVarIndex (Fin 2) twoNodeGraph) := Set.univ \ idxLeft
  have hdisj : Disjoint idxLeft idxRight := disjoint_sdiff_self_right
  have hindep_blocks := iIndepFun.indepFun_subtypes
    (by rintro (j | j | j | e) <;> simp only [packInitVars_inl, packInitVars_inr_inl,
      packInitVars_inr_inr_inl, packInitVars_inr_inr_inr] <;> fun_prop) hindep hdisj
  have hindep_blocks' : (fun ω (i : idxLeft) ↦ ω i.1) ⟂ᵢ[P] (fun ω (j : idxRight) ↦ ω j.1) := by
    have hL : (fun ω (i : idxLeft) ↦ packInitVars twoNodeGraph (fun j ↦ S j ω)
        (fun j ↦ z₀_regDum j ω) (fun j ↦ z₀_dumReg j ω) (fun e ↦ z₀_reg e ω) i.1) =
        fun ω (i : idxLeft) ↦ ω i.1 := by
      ext ω ⟨(_ | _ | _ | _), _⟩ <;> rfl
    have hR : (fun ω (j : idxRight) ↦ packInitVars twoNodeGraph (fun j ↦ S j ω)
        (fun j ↦ z₀_regDum j ω) (fun j ↦ z₀_dumReg j ω) (fun e ↦ z₀_reg e ω) j.1) =
        fun ω (j : idxRight) ↦ ω j.1 := by
      ext ω ⟨(_ | _ | _ | _), _⟩ <;> rfl
    rwa [hL, hR] at hindep_blocks
  let rest : (InitVarIndex (Fin 2) twoNodeGraph → ℝ) → (idxRight → ℝ) := fun ω k ↦ ω k.1
  have hrest_meas : Measurable rest := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1
  have hindep_pair :
      (fun ω ↦ (S 0 ω, z₀_regDum 0 ω + (1 / 2 : ℝ) * 1 * S 0 ω)) ⟂ᵢ[P] rest :=
    hindep_blocks'.comp
      ((measurable_pi_apply (⟨Sum.inl 0, by simp [idxLeft]⟩ : idxLeft)).prodMk
        ((measurable_pi_apply (⟨Sum.inr (Sum.inl 0), by simp [idxLeft]⟩ : idxLeft)).add
          (measurable_const.mul (measurable_pi_apply (⟨Sum.inl 0, by simp [idxLeft]⟩ : idxLeft)))))
      measurable_id
  let decSuff : ℝ × (idxRight → ℝ) → SufficientStatistic (Fin 2) twoNodeGraph isCorrupt :=
    fun q ↦
      (fun j ↦ q.2 ⟨Sum.inl j.1, by
         have hj1 : j.1 = 1 := of_decide_eq_true j.2
         simp [idxRight, idxLeft, hj1]⟩,
       fun j ↦
         (q.2 ⟨Sum.inr (Sum.inl j.1), by
            have hj1 : j.1 = 1 := of_decide_eq_true j.2
            simp [idxRight, idxLeft, hj1]⟩,
          q.2 ⟨Sum.inr (Sum.inr (Sum.inl j.1)), by
            have hj1 : j.1 = 1 := of_decide_eq_true j.2
            simp [idxRight, idxLeft, hj1]⟩),
       fun e ↦ q.2 ⟨Sum.inr (Sum.inr (Sum.inr e)), by simp [idxRight, idxLeft]⟩,
       fun j ↦ if h : j.1 = 0 then q.1 else
         q.2 ⟨Sum.inr (Sum.inl j.1), by simp [idxRight, idxLeft, h]⟩ +
           (1 / 2 : ℝ) * 1 * q.2 ⟨Sum.inl j.1, by simp [idxRight, idxLeft, h]⟩)
  have hdecSuff_meas : Measurable decSuff := by
    refine Measurable.prodMk
      (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_snd)
      (Measurable.prodMk
        (measurable_pi_iff.mpr fun _ ↦
          ((measurable_pi_apply _).comp measurable_snd).prodMk
            ((measurable_pi_apply _).comp measurable_snd))
        (Measurable.prodMk
          (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_snd)
          (measurable_pi_iff.mpr fun j ↦ ?_)))
    by_cases h : j.1 = 0 <;> simp only [h, ↓reduceDIte] <;> fun_prop
  have hsuff_eq_dec : suff = decSuff ∘ (fun ω ↦
      (z₀_regDum 0 ω + (1 / 2 : ℝ) * 1 * S 0 ω, rest ω)) := by
    ext ω <;> rename_i j
    · rfl
    · rfl
    · rfl
    · dsimp only [suff, decSuff, rest, z₀_reg, Function.comp_apply]
      simp only [sufficientStatistic_def, initDualState_zReg _ _ _ _ j.2]
    · by_cases h : j.1 = 0
      · dsimp only [suff, decSuff, rest, S, z₀_regDum, Function.comp_apply]
        simp only [sufficientStatistic_def, initDualState_zRegDum, h, ↓reduceDIte]
      · dsimp only [suff, decSuff, rest, S, z₀_regDum, Function.comp_apply]
        simp only [sufficientStatistic_def, initDualState_zRegDum, h, ↓reduceDIte]
  have h3 : mutualInfoRV (S 0) suff P ≤
      mutualInfoRV (S 0) (fun ω ↦ (z₀_regDum 0 ω + (1 / 2 : ℝ) * 1 * S 0 ω, rest ω)) P := by
    rw [hsuff_eq_dec]
    have hle := mutualInfoRV_comp_le (P := P) (hS_meas 0).aemeasurable
      ((by fun_prop : Measurable (fun ω ↦ z₀_regDum 0 ω + (1 / 2 : ℝ) * 1 * S 0 ω)).prodMk
        hrest_meas).aemeasurable
      measurable_id hdecSuff_meas
    simpa [Function.comp_def] using hle
  have h4 := mutualInfoRV_eq_of_indepFun_rest (hS_meas 0)
    (by fun_prop : Measurable (fun ω ↦ z₀_regDum 0 ω + (1 / 2 : ℝ) * 1 * S 0 ω))
    hrest_meas hindep_pair
  refine ⟨hmem, hvar_pos, hindep, le_antisymm (h2.trans (h3.trans (le_of_eq h4))) h1⟩

end NonVacuityWitness

/-! ### Counterexample to Trajectory Factorization Under Single-Node `\eqref{eq:cond}` -/

section Counterexample

/-- **Counterexample demonstrating why `\eqref{eq:cond}` is required at all honest nodes**:
On `twoNodeGraph` with both nodes honest (`isCorrupt = fun _ ↦ false`), penalty `c = 1`, horizon
`tMax = 1`, and two configurations `(sA, stA)` and `(sB, stB)` with `sA = (-4, 10)`,
`zRegDum_A = (-20, 100)`, `sB = (-4, 20)`, `zRegDum_B = (-20, 95)`, `zReg = 0`, and
`zDumReg = (-10, 100)`:
1. Target honest node `0` satisfies `noExchangeCond` for all $t \le 1$ under both configurations.
2. Honest node `1` violates `noExchangeCond` at $t = 0$ under `(sA, stA)`.
3. Both configurations induce the exact same sufficient statistic $\mathcal{W}$, yet distinct
   adversary observations $\mathcal{O}$ (since $x_1^{(2)}$ equals $195/4$ under `(sA, stA)` vs
   $105/2$ under `(sB, stB)`). Thus no function of $\mathcal{W}$ alone can reconstruct
   $\mathcal{O}$. -/
theorem step_c_factorization_counterexample :
    let isCorrupt : Fin 2 → Bool := fun _ ↦ false
    let sA : Fin 2 → ℝ := ![(-4 : ℝ), 10]
    let sB : Fin 2 → ℝ := ![(-4 : ℝ), 20]
    let stA : DualState (Fin 2) := twoNodeDualState (-20) 100 (-10) 100
    let stB : DualState (Fin 2) := twoNodeDualState (-20) 95 (-10) 100
    (∀ t ≤ 1, noExchangeCond twoNodeGraph 1 sA (dualIter twoNodeGraph 1 sA stA t) 0) ∧
    (∀ t ≤ 1, noExchangeCond twoNodeGraph 1 sB (dualIter twoNodeGraph 1 sB stB t) 0) ∧
    ¬noExchangeCond twoNodeGraph 1 sA (dualIter twoNodeGraph 1 sA stA 0) 1 ∧
    sufficientStatistic twoNodeGraph isCorrupt 1 sA stA =
      sufficientStatistic twoNodeGraph isCorrupt 1 sB stB ∧
    adversaryObs twoNodeGraph isCorrupt 1 1 sA stA ≠
      adversaryObs twoNodeGraph isCorrupt 1 1 sB stB := by
  dsimp only
  let isCorrupt : Fin 2 → Bool := fun _ ↦ false
  let sA : Fin 2 → ℝ := ![(-4 : ℝ), 10]
  let sB : Fin 2 → ℝ := ![(-4 : ℝ), 20]
  let stA : DualState (Fin 2) := twoNodeDualState (-20) 100 (-10) 100
  let stB : DualState (Fin 2) := twoNodeDualState (-20) 95 (-10) 100
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    interval_cases t
    · exact twoNode_noExchange_zero_t0 (s1 := 10) (zRD0 := -20) (zRD1 := 100) (zDR1 := 100)
        (by norm_num) (by norm_num)
    · exact twoNode_noExchange_zero_t1 (s1 := 10) (zRD0 := -20) (zRD1 := 100) (zDR1 := 100)
        (by norm_num) (by norm_num) (by norm_num)
  · intro t ht
    interval_cases t
    · exact twoNode_noExchange_zero_t0 (s1 := 20) (zRD0 := -20) (zRD1 := 95) (zDR1 := 100)
        (by norm_num) (by norm_num)
    · exact twoNode_noExchange_zero_t1 (s1 := 20) (zRD0 := -20) (zRD1 := 95) (zDR1 := 100)
        (by norm_num) (by norm_num) (by norm_num)
  · exact twoNode_not_noExchange_one_t0 (s0 := -4) (zRD0 := -20) (zDR0 := -10)
      (by norm_num) rfl rfl
  · refine Prod.ext (funext fun j ↦ ?_)
      (Prod.ext (funext fun j ↦ ?_) (Prod.ext rfl (funext fun j ↦ ?_)))
    · exact absurd j.2 (by simp)
    · exact absurd j.2 (by simp)
    · rcases j with ⟨j, hj⟩
      fin_cases j
      · simp only [sufficientStatistic_def, twoNodeDualState, Fin.zero_eta, Matrix.cons_val_zero]
      · simp only [sufficientStatistic_def, twoNodeDualState, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
  · intro heq
    have hx1 := congr_fun
      (congr_arg (fun o : AdversaryObs (Fin 2) twoNodeGraph isCorrupt 1 ↦ o.2.1) heq) (1, 1)
    simp only [adversaryObs_def] at hx1
    have hnexA : noExchangeCond twoNodeGraph 1 sA (dualIter twoNodeGraph 1 sA stA 0) 0 :=
      twoNode_noExchange_zero_t0 (s1 := 10) (zRD0 := -20) (zRD1 := 100) (zDR1 := 100)
        (by norm_num) (by norm_num)
    have hnexB : noExchangeCond twoNodeGraph 1 sB (dualIter twoNodeGraph 1 sB stB 0) 0 :=
      twoNode_noExchange_zero_t0 (s1 := 20) (zRD0 := -20) (zRD1 := 95) (zDR1 := 100)
        (by norm_num) (by norm_num)
    have hnotA : ¬noExchangeCond twoNodeGraph 1 sA (dualIter twoNodeGraph 1 sA stA 0) 1 :=
      twoNode_not_noExchange_one_t0 (s0 := -4) (zRD0 := -20) (zDR0 := -10)
        (by norm_num) rfl rfl
    have hnotB : ¬noExchangeCond twoNodeGraph 1 sB (dualIter twoNodeGraph 1 sB stB 0) 1 := by
      rw [noExchangeCond_iff, yRegDum_def, yDumReg_def, dualIter_zero, twoNode_xNext_one]
      simp only [stB, twoNodeDualState, sB, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
    have he01 : edgeSign (0 : Fin 2) 1 = 1 := edgeSign_of_lt (by decide)
    simp only [Fin.val_one, primalIter_def, dualIter_succ, twoNode_xNext_one, stepDual_zReg] at hx1
    rw [stepDual_zRegDum_of_not_noExchange _ _ _ _ hnotA,
      stepDual_zRegDum_of_not_noExchange _ _ _ _ hnotB] at hx1
    simp only [he01, dualIter_zero, twoNode_xNext_zero, stA, stB, sA, sB, twoNodeDualState,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx1
    norm_num at hx1

end Counterexample

end Papers.arxiv_2409_10226
