module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Yang Zhang, Feng-Lian Dong, Zhi-Wei
   Wei, Yan-Ru Wang, Ze-Jin Xu, Wei-Kun Chen, Yu-Hong Dai, "Distributed Recursion Revisited",
   arXiv:2411.09554, https://arxiv.org/abs/2411.09554. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_09554/README.md.
-/

public import Papers.arxiv_2411_09554.PenaltyDR

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Formalization Notes Counterexamples and Repaired Results for `arXiv:2411.09554`

This module formalizes counterexamples and repaired formulations for the two statement discrepancies
in the compiled source `arXiv:2411.09554` (`section_analysis-arXiv.tex`):

1. **Erratum 1 — Exact penalty statement on `(P)` vs. `(P^p)` (`section_analysis-arXiv.tex:335`)**:
   The text asserts that under mild conditions, a local minimum of `(P)` is also a local minimum of
   `(P^p)` when `μ_{jk}` and `ν_{jk}` exceed the optimal Lagrange multipliers of
   `\eqref{cons:material-balance-j-lb}` and `\eqref{cons:material-balance-j-ub}`. Because both `(P)`
   and `(P^p)` are maximization
   programs whose penalty term `- ∑_{j,k} (μ_{jk} s^{min}_{jk} + ν_{jk} s^{max}_{jk})` is
   subtracted (`s^{min}_{jk}, s^{max}_{jk} ≥ 0`), no feasible point of `(P^p)` can be a local
   minimizer when any `μ_{jk} > 0` or `ν_{jk} > 0` (`not_isLocalMinOn_pPenalty`).
   We exhibit two non-degenerate intended-domain pooling witnesses:
   - `haverlyNetwork`: a global maximizer `(haverlyYStar, haverlyAlphaStar)` of `(P)` with
     positive pool outflow and LICQ, which becomes a local maximizer of `(P^p)` for `μ > 0`,
     `ν > 1` (`haverly_isLocalMaxOn_pPenalty`), yet is not a local minimizer of `(P^p)`
     (`haverly_not_isLocalMinOn_pPenalty`).
   - `err1Network`: a well-posed network satisfying standard input-cost/output-revenue weight signs
     (`w_{in} ≤ 0`, `w_{out} ≥ 0`), positive pool outflow, LICQ, and unique KKT multipliers on
     `(toNLP_P err1Network)` (`λ^{lb} = 0`, `λ^{ub} = 1`), where `(err1YStar, err1AlphaStar)` is a
     genuine global minimizer of `(P)` and yet for `μ > 0`, `ν > 1`, `((err1YStar, err1AlphaStar),
     0, 0)` is still not a local minimizer of `(P^p)`.
   The repaired maximization theorem is `isLocalMaxOn_pPenalty_of_hasLICQ`.

2. **Erratum 2 — Swapped penalty update in Algorithm 4 (`section_analysis-arXiv.tex:394–395`,
   `alg:PSLP-y`)**:
   In `(PSLP(y^t))` (`\eqref{prob:pooling-F-PSLP}`), `μ_{jk}` penalizes `s^{min}_{jk}` and `ν_{jk}`
   penalizes `s^{max}_{jk}`. However, lines 394–395 of Algorithm 4 update `μ_{jk} ← δ μ_{jk}` when
   `[s^{t+1}]^{max}_{jk} > 0` and `ν_{jk} ← δ ν_{jk}` when `[s^{t+1}]^{min}_{jk} > 0`
   (`alg4VerbatimUpdate`). Starting from the paper's Section 4 parameters (`μ₀ = ν₀ = 1`, `δ = 10`)
   on the well-posed network `err2Network`, the verbatim update leaves `μ_t = 1` unchanged for all
   `t` while `ν_t = 10^t`, causing `(PSLP)` to stall indefinitely at the `(F)`-infeasible flow
   `err2Y0` with `sMin = 1 > 0` at every iteration (`err2_verbatim_stalls`). Replacing
   `alg4VerbatimUpdate` with `pslpMatchedUpdate` increases `μ₁ = 10` at `t = 0`, immediately
   recovering the unique global maximizer `err2YOpt` of `(F)` and `(P)` with `s = 0` at `t = 1`
   (`err2_matched_recovers_global_opt`).

## Main declarations

* `err1Network`, `err1YStar`, `err1AlphaStar`, `err1_isMinOn_P`, `err1_hasLICQ`,
  `err1_isKKTPoint`, `err1_not_isLocalMinOn_pPenalty`, `erratum1_counterexamples_and_repair`:
  counterexamples and repaired local maximization theorem for `section_analysis-arXiv.tex:335`.
* `alg4VerbatimUpdate`, `err2Network`, `err2Y0`, `err2YOpt`, `err2_step0_unique_max`,
  `err2_verbatim_stalls`, `err2_matched_recovers_global_opt`,
  `erratum2_counterexample_and_repair`: counterexample and repaired update theorem for Algorithm 4
  (`section_analysis-arXiv.tex:394–395`).

## Source correspondence

Compiled source `arXiv:2411.09554` (`section_analysis-arXiv.tex`):
* `section_analysis-arXiv.tex:335`: exact penalty claim for `(P)` vs. `(P^p)`.
* `\label{alg:PSLP-y}`, `section_analysis-arXiv.tex:394–395`: Algorithm 4 penalty update lines.

## Formalization Notes

Both items above are formalized with full counterexamples on non-degenerate pooling networks and
proven repaired formulations; see also `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2411_09554

open Finset Optimization

/-! ### 1. Erratum 1: Exact Penalty on `(P)` vs. `(P^p)` (`section_analysis-arXiv.tex:335`) -/

section Erratum1

/-- Non-degenerate well-posed 2-input, 1-pool, 1-output pooling network with standard
input-cost/output-revenue weight signs (`w_{in} = (-4, -6) ≤ 0`, `w_{out} = 3 ≥ 0`) on which
`(err1YStar, err1AlphaStar)` is a genuine global minimizer of `(P)` satisfying LICQ. -/
def err1Network : Network (Fin 2) (Fin 1) (Fin 1) (Fin 1) where
  arcs := {havA0, havA1, havB0}
  nodeCap
    | .input _ => 10
    | .pool _ => 10
    | .output _ => 2
  arcCap _ := 10
  arcWeight a := if a = havA0 then -4 else if a = havA1 then -6 else 3
  inputQuality i _ := if i = 0 then 1 else 3
  outputMinQuality _ _ := 0
  outputMaxQuality _ _ := 2

theorem err1A0_mem : havA0 ∈ err1Network.arcs := by simp [err1Network]
theorem err1A1_mem : havA1 ∈ err1Network.arcs := by simp [err1Network]
theorem err1B0_mem : havB0 ∈ err1Network.arcs := by simp [err1Network]

theorem err1IJ_notMem (i : Fin 2) : CandidateArc.inToOut i 0 ∉ err1Network.arcs := by
  intro h; simp only [err1Network, mem_insert, mem_singleton] at h
  rcases h with h | h | h <;> cases h

/-- Flow vector `(1, 1, 2)` on `err1Network`. -/
noncomputable def err1YStar : err1Network.Arc → ℝ :=
  fun e ↦ if e.1 = havB0 then 2 else 1

/-- Pool attribute quality `α* = 2` on `err1Network`. -/
def err1AlphaStar : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 2

theorem err1Network_isWellPosed : err1Network.IsWellPosed :=
  ⟨fun v ↦ by cases v <;> norm_num [err1Network], fun _ _ ↦ by norm_num [err1Network],
    fun _ _ ↦ by norm_num [err1Network]⟩

theorem err1Network_standard_arcWeights :
    (∀ i l, CandidateArc.inToPool i l ∈ err1Network.arcs →
      err1Network.arcWeight (.inToPool i l) ≤ 0) ∧
    (∀ l j, CandidateArc.poolToOut l j ∈ err1Network.arcs →
      0 ≤ err1Network.arcWeight (.poolToOut l j)) := by
  refine ⟨fun i l _ ↦ ?_, fun l j _ ↦ ?_⟩
  · obtain rfl := Subsingleton.elim l 0
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hi with rfl | rfl
    · have hw : err1Network.arcWeight (.inToPool 0 0) = -4 := by simp [err1Network]
      rw [hw]; norm_num
    · have hw : err1Network.arcWeight (.inToPool 1 0) = -6 := by
        simp [err1Network, havA0_ne_A1.symm]
      rw [hw]; norm_num
  · obtain rfl := Subsingleton.elim l 0
    obtain rfl := Subsingleton.elim j 0
    have hw : err1Network.arcWeight (.poolToOut 0 0) = 3 := by
      simp [err1Network, havA0_ne_B0.symm, havA1_ne_B0.symm]
    rw [hw]; norm_num

@[simp] theorem err1YStar_flowIL_0 : err1Network.flowIL err1YStar 0 0 = 1 := by
  rw [err1Network.flowIL_of_mem _ err1A0_mem]
  exact ite_eq_right havA0_ne_B0

@[simp] theorem err1YStar_flowIL_1 : err1Network.flowIL err1YStar 1 0 = 1 := by
  rw [err1Network.flowIL_of_mem _ err1A1_mem]
  exact ite_eq_right havA1_ne_B0

@[simp] theorem err1YStar_flowLJ : err1Network.flowLJ err1YStar 0 0 = 2 := by
  rw [err1Network.flowLJ_of_mem _ err1B0_mem]
  exact ite_eq_left rfl

@[simp] theorem err1YStar_flowIJ (i : Fin 2) : err1Network.flowIJ err1YStar i 0 = 0 :=
  err1Network.flowIJ_of_notMem _ (err1IJ_notMem i)

@[simp] theorem err1_poolOutflow_eq : err1Network.poolOutflow err1YStar 0 = 2 := by
  simp [Network.poolOutflow_def]

theorem err1_poolOutflow_pos : 0 < err1Network.poolOutflow err1YStar 0 := by
  rw [err1_poolOutflow_eq]; norm_num

theorem err1_objective_eq : err1Network.objective err1YStar = -4 := by
  rw [err1Network.objective_eq_sum]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, err1YStar_flowIL_0, err1YStar_flowIL_1,
    err1YStar_flowLJ, err1YStar_flowIJ, mul_zero, add_zero]
  have hw0 : err1Network.arcWeight (.inToPool 0 0) = -4 := by simp [err1Network]
  have hw1 : err1Network.arcWeight (.inToPool 1 0) = -6 := by
    simp [err1Network, havA0_ne_A1.symm]
  have hw2 : err1Network.arcWeight (.poolToOut 0 0) = 3 := by
    simp [err1Network, havA0_ne_B0.symm, havA1_ne_B0.symm]
  rw [hw0, hw1, hw2]; ring

theorem err1_isLinearFlowFeasible : err1Network.IsLinearFlowFeasible err1YStar := by
  refine ⟨fun l ↦ ?_, fun i ↦ ?_, fun l ↦ ?_, fun j ↦ ?_, fun e ↦ ?_⟩
  · fin_cases l
    simp only [Network.poolInflow_def, Network.poolOutflow_def, Fin.sum_univ_two, Fin.sum_univ_one,
      Fin.zero_eta, err1YStar_flowIL_0, err1YStar_flowIL_1, err1YStar_flowLJ]
    norm_num
  · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hi with rfl | rfl
    · simp only [Network.inputOutflow_def, Fin.sum_univ_one, err1YStar_flowIL_0,
        err1YStar_flowIJ, add_zero]
      norm_num [err1Network]
    · simp only [Network.inputOutflow_def, Fin.sum_univ_one, err1YStar_flowIL_1,
        err1YStar_flowIJ, add_zero]
      norm_num [err1Network]
  · fin_cases l
    simp only [Network.poolOutflow_def, Fin.sum_univ_one, Fin.zero_eta, err1YStar_flowLJ]
    norm_num [err1Network]
  · fin_cases j
    simp only [Network.outputInflow_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.zero_eta,
      err1YStar_flowIJ, err1YStar_flowLJ, add_zero, zero_add]
    norm_num [err1Network]
  · dsimp [err1YStar, err1Network]; split_ifs <;> norm_num

theorem err1_isPFeasible : err1Network.IsPFeasible err1YStar err1AlphaStar := by
  refine ⟨err1_isLinearFlowFeasible, fun l k ↦ ?_, fun j k ↦ ?_, fun j k ↦ ?_⟩
  · fin_cases l; fin_cases k
    simp only [Fin.sum_univ_two, Fin.zero_eta, err1YStar_flowIL_0, err1YStar_flowIL_1,
      err1AlphaStar, err1_poolOutflow_eq]
    norm_num [err1Network]
  · fin_cases j; fin_cases k
    simp only [Network.outputInflow_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.zero_eta,
      err1YStar_flowIJ, err1YStar_flowLJ, add_zero, zero_add, err1AlphaStar]
    norm_num [err1Network]
  · fin_cases j; fin_cases k
    simp only [Network.outputInflow_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.zero_eta,
      err1YStar_flowIJ, err1YStar_flowLJ, add_zero, zero_add, err1AlphaStar]
    norm_num [err1Network]

private lemma err1_objective_ge_neg_four {y : err1Network.Arc → ℝ}
    {αL : Fin 1 → Fin 1 → ℝ} (hfeas : err1Network.IsPFeasible y αL) :
    -4 ≤ err1Network.objective y := by
  have hcons : err1Network.flowIL y 0 0 + err1Network.flowIL y 1 0 =
      err1Network.flowLJ y 0 0 := by
    have h := hfeas.1.conserve 0
    simpa [Network.poolInflow_def, Network.poolOutflow_def, Fin.sum_univ_two] using h
  have hIJ : ∀ i : Fin 2, err1Network.flowIJ y i 0 = 0 :=
    fun i ↦ err1Network.flowIJ_of_notMem y (err1IJ_notMem i)
  have hcap : err1Network.flowLJ y 0 0 ≤ 2 := by
    have h := hfeas.1.outputInflow_le 0
    simp only [Network.outputInflow_def, Fin.sum_univ_two, Fin.sum_univ_one, hIJ 0, hIJ 1] at h
    simpa [err1Network] using h
  have hbal := hfeas.2.1 0 0
  have hub := hfeas.2.2.2 0 0
  have hbal' : err1Network.flowIL y 0 0 + 3 * err1Network.flowIL y 1 0 =
      αL 0 0 * err1Network.flowLJ y 0 0 := by
    simp only [Network.poolOutflow_def, Fin.sum_univ_two, Fin.sum_univ_one] at hbal
    simpa [err1Network] using hbal
  have hub' : αL 0 0 * err1Network.flowLJ y 0 0 ≤ 2 * err1Network.flowLJ y 0 0 := by
    simp only [Network.outputInflow_def, Fin.sum_univ_two, Fin.sum_univ_one, hIJ 0, hIJ 1] at hub
    simpa [err1Network] using hub
  have hobj : err1Network.objective y =
      -(err1Network.flowIL y 0 0 + 3 * err1Network.flowIL y 1 0) := by
    rw [err1Network.objective_eq_sum]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, hIJ 0, hIJ 1, mul_zero, add_zero]
    have hw0 : err1Network.arcWeight (.inToPool 0 0) = -4 := by simp [err1Network]
    have hw1 : err1Network.arcWeight (.inToPool 1 0) = -6 := by
      simp [err1Network, havA0_ne_A1.symm]
    have hw2 : err1Network.arcWeight (.poolToOut 0 0) = 3 := by
      simp [err1Network, havA0_ne_B0.symm, havA1_ne_B0.symm]
    rw [hw0, hw1, hw2]; linarith [hcons]
  linarith

/-- `(err1YStar, err1AlphaStar)` is a genuine global (hence local) minimizer of `(P)` on
`err1Network`. -/
theorem err1_isMinOn_P :
    IsMinOn (fun z : (err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
        err1Network.objective z.1)
      {z | err1Network.IsPFeasible z.1 z.2} (err1YStar, err1AlphaStar) := by
  rintro ⟨y, αL⟩ hy
  simpa [err1_objective_eq] using err1_objective_ge_neg_four hy

private noncomputable def err1V0 : (err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) :=
  (Pi.single ⟨havA0, err1A0_mem⟩ 1, 0)
private noncomputable def err1V1 : (err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) :=
  (Pi.single ⟨havA1, err1A1_mem⟩ 1, 0)
private noncomputable def err1V2 : (err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) :=
  (Pi.single ⟨havB0, err1B0_mem⟩ 1, 0)
private def err1V3 : (err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) :=
  (0, fun _ _ ↦ 1)

private lemma err1_decomp (v : (err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ)) :
    v = v.1 ⟨havA0, err1A0_mem⟩ • err1V0 + v.1 ⟨havA1, err1A1_mem⟩ • err1V1 +
      v.1 ⟨havB0, err1B0_mem⟩ • err1V2 + v.2 0 0 • err1V3 := by
  refine Prod.ext ?_ ?_
  · ext ⟨a, ha⟩
    have ha' : a = havA0 ∨ a = havA1 ∨ a = havB0 := by simpa [err1Network] using ha
    rcases ha' with rfl | rfl | rfl <;>
      simp [err1V0, err1V1, err1V2, err1V3, havA0_ne_A1.symm,
        havA0_ne_B0, havA0_ne_B0.symm, havA1_ne_B0, havA1_ne_B0.symm]
  · ext l k; fin_cases l; fin_cases k
    simp [err1V0, err1V1, err1V2, err1V3]

private lemma err1_dual_eq_zero_iff
    (L : StrongDual ℝ ((err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ))) :
    L = 0 ↔ L err1V0 = 0 ∧ L err1V1 = 0 ∧ L err1V2 = 0 ∧ L err1V3 = 0 := by
  refine ⟨fun h ↦ by simp [h], fun ⟨h0, h1, h2, h3⟩ ↦ ?_⟩
  refine ContinuousLinearMap.ext fun v ↦ ?_
  conv_lhs => rw [err1_decomp v]
  simp [map_add, map_smul, h0, h1, h2, h3]

private lemma err1_flowIL_err1V (e : err1Network.Arc) (i : Fin 2) :
    err1Network.flowIL (Pi.single e (1 : ℝ)) i 0 =
      if e.1 = CandidateArc.inToPool i 0 then 1 else 0 := by
  by_cases ha : CandidateArc.inToPool i 0 ∈ err1Network.arcs
  · rw [err1Network.flowIL_of_mem _ ha, Pi.single_apply]
    by_cases he : e = ⟨CandidateArc.inToPool i 0, ha⟩
    · subst he; simp
    · rw [ite_eq_right (fun h ↦ he h.symm), ite_eq_right (fun h ↦ he (Subtype.ext h))]
  · rw [err1Network.flowIL_of_notMem _ ha]
    rw [ite_eq_right (fun h ↦ ha (by rw [← h]; exact e.2))]

private lemma err1_flowLJ_err1V (e : err1Network.Arc) :
    err1Network.flowLJ (Pi.single e (1 : ℝ)) 0 0 =
      if e.1 = havB0 then 1 else 0 := by
  rw [err1Network.flowLJ_of_mem _ err1B0_mem, Pi.single_apply]
  by_cases he : e = ⟨havB0, err1B0_mem⟩
  · subst he; simp
  · rw [ite_eq_right (fun h ↦ he h.symm), ite_eq_right (fun h ↦ he (Subtype.ext h))]

private lemma err1_fderiv_poolBal (z : (err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ)) :
    HasFDerivAt (fun w : (err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
        (∑ i : Fin 2, err1Network.inputQuality i 0 * err1Network.flowIL w.1 i 0) -
          w.2 0 0 * err1Network.poolOutflow w.1 0)
      ((∑ i : Fin 2, err1Network.inputQuality i 0 •
          ((err1Network.flowILCLM i 0).comp
            (ContinuousLinearMap.fst ℝ (err1Network.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)))) -
        (z.2 0 0 • ((err1Network.poolOutflowCLM 0).comp
            (ContinuousLinearMap.fst ℝ (err1Network.Arc → ℝ) (Fin 1 → Fin 1 → ℝ))) +
          err1Network.poolOutflow z.1 0 •
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Fin 1 → ℝ)
                (0 : Fin 1))).comp
              (ContinuousLinearMap.snd ℝ (err1Network.Arc → ℝ) (Fin 1 → Fin 1 → ℝ))))) z := by
  have h1 : HasFDerivAt (fun w : (err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
      ∑ i : Fin 2, err1Network.inputQuality i 0 * err1Network.flowIL w.1 i 0)
      (∑ i : Fin 2, err1Network.inputQuality i 0 •
        ((err1Network.flowILCLM i 0).comp
          (ContinuousLinearMap.fst ℝ (err1Network.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)))) z :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((err1Network.hasFDerivAt_flowIL i 0 z.1).comp z hasFDerivAt_fst).const_mul _
  have h2a : HasFDerivAt (fun w : (err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦ w.2 0 0)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Fin 1 → ℝ) (0 : Fin 1))).comp
        (ContinuousLinearMap.snd ℝ (err1Network.Arc → ℝ) (Fin 1 → Fin 1 → ℝ))) z :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Fin 1 → ℝ) (0 : Fin 1))).comp
      (ContinuousLinearMap.snd ℝ (err1Network.Arc → ℝ) (Fin 1 → Fin 1 → ℝ))).hasFDerivAt
  have h2b : HasFDerivAt (fun w : (err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
      err1Network.poolOutflow w.1 0)
      ((err1Network.poolOutflowCLM 0).comp
        (ContinuousLinearMap.fst ℝ (err1Network.Arc → ℝ) (Fin 1 → Fin 1 → ℝ))) z :=
    (err1Network.hasFDerivAt_poolOutflow 0 z.1).comp z hasFDerivAt_fst
  exact h1.fun_sub (h2a.fun_mul h2b)

private lemma err1_fderiv_pOutUB (z : (err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ)) :
    HasFDerivAt (pOutputBalanceIneq err1Network (Sum.inr (0, 0)))
      ((err1Network.outputMaxQuality 0 0 •
          ((err1Network.outputInflowCLM 0).comp
            (ContinuousLinearMap.fst ℝ (err1Network.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)))) -
        ((∑ i : Fin 2, err1Network.inputQuality i 0 •
            ((err1Network.flowIJCLM i 0).comp
              (ContinuousLinearMap.fst ℝ (err1Network.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)))) +
          (z.2 0 0 • ((err1Network.flowLJCLM 0 0).comp
              (ContinuousLinearMap.fst ℝ (err1Network.Arc → ℝ) (Fin 1 → Fin 1 → ℝ))) +
            err1Network.flowLJ z.1 0 0 •
              (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Fin 1 → ℝ)
                  (0 : Fin 1))).comp
                (ContinuousLinearMap.snd ℝ (err1Network.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)))))) z := by
  have heq : pOutputBalanceIneq err1Network (Sum.inr (0, 0)) =
      fun w : (err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
        err1Network.outputMaxQuality 0 0 * err1Network.outputInflow w.1 0 -
          ((∑ i : Fin 2, err1Network.inputQuality i 0 * err1Network.flowIJ w.1 i 0) +
            w.2 0 0 * err1Network.flowLJ w.1 0 0) := by
    ext w; simp
  rw [heq]
  have h1 : HasFDerivAt (fun w : (err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
      err1Network.outputMaxQuality 0 0 * err1Network.outputInflow w.1 0)
      (err1Network.outputMaxQuality 0 0 •
        ((err1Network.outputInflowCLM 0).comp
          (ContinuousLinearMap.fst ℝ (err1Network.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)))) z :=
    ((err1Network.hasFDerivAt_outputInflow 0 z.1).comp z hasFDerivAt_fst).const_mul _
  have h2a : HasFDerivAt (fun w : (err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
      ∑ i : Fin 2, err1Network.inputQuality i 0 * err1Network.flowIJ w.1 i 0)
      (∑ i : Fin 2, err1Network.inputQuality i 0 •
        ((err1Network.flowIJCLM i 0).comp
          (ContinuousLinearMap.fst ℝ (err1Network.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)))) z :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((err1Network.hasFDerivAt_flowIJ i 0 z.1).comp z hasFDerivAt_fst).const_mul _
  have h2b := hasFDerivAt_bilinearTerm err1Network 0 0 0 z
  exact h1.fun_sub (h2a.fun_add h2b)

private lemma err1_activeSet_eq :
    ∀ j, j ∉ (toNLP_P err1Network).activeSet (err1YStar, err1AlphaStar) ↔
      j ≠ Sum.inl (Sum.inr (Sum.inr (Sum.inl 0))) ∧ j ≠ Sum.inr (Sum.inr (0, 0)) := by
  intro j
  rw [NonlinearProgram.mem_activeSet_iff]
  rcases j with (i | l | j | e | e) | (⟨j, k⟩ | ⟨j, k⟩)
  · fin_cases i
    · simp [Network.inputOutflow_def]
      norm_num [err1Network]
    · simp [Network.inputOutflow_def]
      norm_num [err1Network]
  · fin_cases l
    simp
    norm_num [err1Network]
  · fin_cases j
    simp [Network.outputInflow_def]
    norm_num [err1Network]
  · rcases e with ⟨a, ha⟩
    have ha' : a = havA0 ∨ a = havA1 ∨ a = havB0 := by simpa [err1Network] using ha
    rcases ha' with rfl | rfl | rfl
    · simp only [toNLP_P_ineqCon_inl, pHardProgram_ineqCon_apply,
        mcfHardProgram_ineqCon_inr_inr_inr_inl, err1YStar, havA0_ne_B0, ↓reduceIte]
      norm_num
    · simp only [toNLP_P_ineqCon_inl, pHardProgram_ineqCon_apply,
        mcfHardProgram_ineqCon_inr_inr_inr_inl, err1YStar, havA1_ne_B0, ↓reduceIte]
      norm_num
    · simp only [toNLP_P_ineqCon_inl, pHardProgram_ineqCon_apply,
        mcfHardProgram_ineqCon_inr_inr_inr_inl, err1YStar, ↓reduceIte]
      norm_num
  · rcases e with ⟨a, ha⟩
    have ha' : a = havA0 ∨ a = havA1 ∨ a = havB0 := by simpa [err1Network] using ha
    rcases ha' with rfl | rfl | rfl
    · simp only [toNLP_P_ineqCon_inl, pHardProgram_ineqCon_apply,
        mcfHardProgram_ineqCon_inr_inr_inr_inr, err1YStar, havA0_ne_B0, ↓reduceIte]
      norm_num [err1Network]
    · simp only [toNLP_P_ineqCon_inl, pHardProgram_ineqCon_apply,
        mcfHardProgram_ineqCon_inr_inr_inr_inr, err1YStar, havA1_ne_B0, ↓reduceIte]
      norm_num [err1Network]
    · simp only [toNLP_P_ineqCon_inl, pHardProgram_ineqCon_apply,
        mcfHardProgram_ineqCon_inr_inr_inr_inr, err1YStar, ↓reduceIte]
      norm_num [err1Network]
  · fin_cases j; fin_cases k
    simp [Network.outputInflow_def, err1AlphaStar]
    norm_num [err1Network]
  · fin_cases j; fin_cases k
    simp [Network.outputInflow_def, err1AlphaStar]
    norm_num [err1Network]

/-- `(err1YStar, err1AlphaStar)` satisfies LICQ on `toNLP_P err1Network`. -/
theorem err1_hasLICQ :
    (toNLP_P err1Network).HasLICQ (err1YStar, err1AlphaStar) := by
  rw [(toNLP_P err1Network).hasLICQ_iff_forall_sum_eq_zero]
  intro μ lam hzero hsum
  let z := (err1YStar, err1AlphaStar)
  have hlam : ∀ j, j ≠ Sum.inl (Sum.inr (Sum.inr (Sum.inl 0))) →
      j ≠ Sum.inr (Sum.inr (0, 0)) → lam j = 0 := fun j h1 h2 ↦
    hzero j ((err1_activeSet_eq j).2 ⟨h1, h2⟩)
  have hsum' : μ (Sum.inl (Sum.inl 0)) •
        fderiv ℝ ((toNLP_P err1Network).eqCon (Sum.inl (Sum.inl 0))) z +
      μ (Sum.inl (Sum.inr (0, 0))) •
        fderiv ℝ ((toNLP_P err1Network).eqCon (Sum.inl (Sum.inr (0, 0)))) z +
      lam (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0)))) •
        fderiv ℝ ((toNLP_P err1Network).ineqCon
          (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0))))) z +
      lam (Sum.inr (Sum.inr (0, 0))) •
        fderiv ℝ ((toNLP_P err1Network).ineqCon (Sum.inr (Sum.inr (0, 0)))) z = 0 := by
    have hE1 : ∑ i, μ i • fderiv ℝ ((toNLP_P err1Network).eqCon i) z =
        μ (Sum.inl (Sum.inl 0)) •
          fderiv ℝ ((toNLP_P err1Network).eqCon (Sum.inl (Sum.inl 0))) z +
        μ (Sum.inl (Sum.inr (0, 0))) •
          fderiv ℝ ((toNLP_P err1Network).eqCon (Sum.inl (Sum.inr (0, 0)))) z := by
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_empty,
        add_zero]
    have h1 : ∀ i : Fin 2, lam (Sum.inl (Sum.inl i)) = 0 := fun i ↦
      hlam _ (by simp) (by simp)
    have h2 : ∀ l : Fin 1, lam (Sum.inl (Sum.inr (Sum.inl l))) = 0 := fun l ↦
      hlam _ (by simp) (by simp)
    have h3 : ∀ e : err1Network.Arc,
        lam (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl e))))) = 0 := fun e ↦
      hlam _ (by simp) (by simp)
    have h4 : ∀ e : err1Network.Arc,
        lam (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr e))))) = 0 := fun e ↦
      hlam _ (by simp) (by simp)
    have h5 : ∀ jk : Fin 1 × Fin 1, lam (Sum.inr (Sum.inl jk)) = 0 := fun jk ↦
      hlam _ (by simp) (by simp)
    have hI1 : ∑ j, lam j • fderiv ℝ ((toNLP_P err1Network).ineqCon j) z =
        lam (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0)))) •
          fderiv ℝ ((toNLP_P err1Network).ineqCon
            (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0))))) z +
        lam (Sum.inr (Sum.inr (0, 0))) •
          fderiv ℝ ((toNLP_P err1Network).ineqCon (Sum.inr (Sum.inr (0, 0)))) z := by
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one,
        h1, h2, h3, h4, h5, zero_smul, Finset.sum_const_zero, add_zero, zero_add]
    rw [hE1, hI1] at hsum
    abel_nf at hsum ⊢
    exact hsum
  have hd_cons : fderiv ℝ ((toNLP_P err1Network).eqCon (Sum.inl (Sum.inl 0))) z =
      (err1Network.poolInflowCLM 0 - err1Network.poolOutflowCLM 0).comp
        (ContinuousLinearMap.fst ℝ (err1Network.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)) := by
    have h : (toNLP_P err1Network).eqCon (Sum.inl (Sum.inl 0)) =
        fun w : (err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
          err1Network.poolInflow w.1 0 - err1Network.poolOutflow w.1 0 := rfl
    rw [h]
    exact (((err1Network.hasFDerivAt_poolInflow 0 z.1).fun_sub
      (err1Network.hasFDerivAt_poolOutflow 0 z.1)).comp z hasFDerivAt_fst).fderiv
  have hd_bal : fderiv ℝ ((toNLP_P err1Network).eqCon (Sum.inl (Sum.inr (0, 0)))) z = _ :=
    (err1_fderiv_poolBal z).fderiv
  have hd_out : fderiv ℝ ((toNLP_P err1Network).ineqCon
      (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0))))) z =
      -(err1Network.outputInflowCLM 0).comp
        (ContinuousLinearMap.fst ℝ (err1Network.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)) := by
    have h : (toNLP_P err1Network).ineqCon (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0)))) =
        fun w : (err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
          err1Network.nodeCap (.output 0) - err1Network.outputInflow w.1 0 := rfl
    rw [h]
    exact (((err1Network.hasFDerivAt_outputInflow 0 z.1).comp z hasFDerivAt_fst).const_sub
      _).fderiv
  have hd_ub : fderiv ℝ ((toNLP_P err1Network).ineqCon (Sum.inr (Sum.inr (0, 0)))) z =
      _ := (err1_fderiv_pOutUB z).fderiv
  have hv := (err1_dual_eq_zero_iff _).1 hsum'
  have ev0 := hv.1; have ev1 := hv.2.1; have ev2 := hv.2.2.1; have ev3 := hv.2.2.2
  simp only [add_apply, smul_apply, hd_cons, hd_bal, hd_out, hd_ub, sub_apply, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
    Network.poolInflowCLM_apply, Network.poolOutflowCLM_apply, Network.outputInflowCLM_apply,
    Network.flowILCLM_apply, Network.flowIJCLM_apply, Network.flowLJCLM_apply,
    err1V0, err1V1, err1V2, err1V3, err1_flowIL_err1V, err1_flowLJ_err1V, Network.poolInflow_def,
    Network.poolOutflow_def, Network.outputInflow_def, Network.flowIL_zero, Network.flowLJ_zero,
    Network.flowIJ_zero, Fin.sum_univ_two, Fin.sum_univ_one, havA0_def, havA1_def, havB0_def,
    havA0_ne_A1, havA0_ne_A1.symm, havA0_ne_B0, havA0_ne_B0.symm, havA1_ne_B0,
    havA1_ne_B0.symm, smul_eq_mul,
    err1Network.flowIJ_of_notMem _ (err1IJ_notMem 0),
    err1Network.flowIJ_of_notMem _ (err1IJ_notMem 1), z, err1AlphaStar] at ev0 ev1 ev2 ev3
  norm_num [err1Network, err1YStar_flowLJ] at ev0 ev1 ev2 ev3
  have hμ1 : μ (Sum.inl (Sum.inl 0)) = 0 := by linarith
  have hμ2 : μ (Sum.inl (Sum.inr (0, 0))) = 0 := by linarith
  have hl1 : lam (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0)))) = 0 := by linarith
  have hl2 : lam (Sum.inr (Sum.inr (0, 0))) = 0 := by linarith
  refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
  · rcases i with (l | ⟨l, k⟩) | e
    · fin_cases l; exact hμ1
    · fin_cases l; fin_cases k; exact hμ2
    · exact e.elim
  · by_cases h1 : j = Sum.inl (Sum.inr (Sum.inr (Sum.inl 0)))
    · subst h1; exact hl1
    · by_cases h2 : j = Sum.inr (Sum.inr (0, 0))
      · subst h2; exact hl2
      · exact hlam j h1 h2

/-- Unique equality KKT multipliers for `toNLP_P err1Network` at `(err1YStar, err1AlphaStar)`:
`μ = (-3, -1)`. -/
def err1KKTEqMult : (Fin 1 ⊕ (Fin 1 × Fin 1)) ⊕ Empty → ℝ
  | .inl (.inl _) => -3
  | .inl (.inr _) => -1
  | .inr e => e.elim

/-- Unique inequality KKT multipliers for `toNLP_P err1Network` at `(err1YStar, err1AlphaStar)`:
`λ_out = 2`, `λ_lb = 0`, `λ_ub = 1`, and `0` elsewhere. -/
def err1KKTIneqMult :
    (Fin 2 ⊕ Fin 1 ⊕ Fin 1 ⊕ err1Network.Arc ⊕ err1Network.Arc) ⊕
      ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) → ℝ
  | .inl (.inr (.inr (.inl _))) => 2
  | .inr (.inr _) => 1
  | _ => 0

/-- `(err1YStar, err1AlphaStar)` is a KKT point of `toNLP_P err1Network` with optimal Lagrange
multipliers `0` and `1` on the lower- and upper-bound output balance constraints
`\eqref{cons:material-balance-j-lb}` and `\eqref{cons:material-balance-j-ub}`. -/
theorem err1_isKKTPoint :
    (toNLP_P err1Network).IsKKTPoint (err1YStar, err1AlphaStar) err1KKTEqMult err1KKTIneqMult := by
  let z := (err1YStar, err1AlphaStar)
  have hfeas : (toNLP_P err1Network).IsFeasible z :=
    (isFeasible_toNLP_P_iff err1Network z).2 err1_isPFeasible
  have hdual : ∀ j, 0 ≤ err1KKTIneqMult j := by
    rintro ((i | l | j | e | e) | (jk | jk)) <;> simp [err1KKTIneqMult]
  have hcompl : ∀ j, err1KKTIneqMult j * (toNLP_P err1Network).ineqCon j z = 0 := by
    rintro ((i | l | j | e | e) | (⟨j, k⟩ | ⟨j, k⟩))
    · simp [err1KKTIneqMult]
    · simp [err1KKTIneqMult]
    · obtain rfl := Subsingleton.elim j 0
      simp [err1KKTIneqMult, Network.outputInflow_def, z]
      norm_num [err1Network]
    · simp [err1KKTIneqMult]
    · simp [err1KKTIneqMult]
    · simp [err1KKTIneqMult]
    · obtain rfl := Subsingleton.elim j 0
      obtain rfl := Subsingleton.elim k 0
      simp [err1KKTIneqMult, Network.outputInflow_def, err1AlphaStar, z]
      norm_num [err1Network]
  have hd_obj : fderiv ℝ (toNLP_P err1Network).obj z =
      (err1Network.objectiveCLM).comp
        (ContinuousLinearMap.fst ℝ (err1Network.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)) := by
    have h : (toNLP_P err1Network).obj = fun w : (err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
        err1Network.objective w.1 := rfl
    rw [h]
    exact ((err1Network.hasFDerivAt_objective z.1).comp z hasFDerivAt_fst).fderiv
  have hd_cons : fderiv ℝ ((toNLP_P err1Network).eqCon (Sum.inl (Sum.inl 0))) z =
      (err1Network.poolInflowCLM 0 - err1Network.poolOutflowCLM 0).comp
        (ContinuousLinearMap.fst ℝ (err1Network.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)) := by
    have h : (toNLP_P err1Network).eqCon (Sum.inl (Sum.inl 0)) =
        fun w : (err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
          err1Network.poolInflow w.1 0 - err1Network.poolOutflow w.1 0 := rfl
    rw [h]
    exact (((err1Network.hasFDerivAt_poolInflow 0 z.1).fun_sub
      (err1Network.hasFDerivAt_poolOutflow 0 z.1)).comp z hasFDerivAt_fst).fderiv
  have hd_bal : fderiv ℝ ((toNLP_P err1Network).eqCon (Sum.inl (Sum.inr (0, 0)))) z = _ :=
    (err1_fderiv_poolBal z).fderiv
  have hd_out : fderiv ℝ ((toNLP_P err1Network).ineqCon
      (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0))))) z =
      -(err1Network.outputInflowCLM 0).comp
        (ContinuousLinearMap.fst ℝ (err1Network.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)) := by
    have h : (toNLP_P err1Network).ineqCon (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0)))) =
        fun w : (err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
          err1Network.nodeCap (.output 0) - err1Network.outputInflow w.1 0 := rfl
    rw [h]
    exact (((err1Network.hasFDerivAt_outputInflow 0 z.1).comp z hasFDerivAt_fst).const_sub
      _).fderiv
  have hd_ub : fderiv ℝ ((toNLP_P err1Network).ineqCon (Sum.inr (Sum.inr (0, 0)))) z = _ :=
    (err1_fderiv_pOutUB z).fderiv
  have hstat : fderiv ℝ (toNLP_P err1Network).obj z -
      (∑ i, err1KKTEqMult i • fderiv ℝ ((toNLP_P err1Network).eqCon i) z) -
      (∑ j, err1KKTIneqMult j • fderiv ℝ ((toNLP_P err1Network).ineqCon j) z) = 0 := by
    have hE : ∑ i, err1KKTEqMult i • fderiv ℝ ((toNLP_P err1Network).eqCon i) z =
        (-3 : ℝ) • fderiv ℝ ((toNLP_P err1Network).eqCon (Sum.inl (Sum.inl 0))) z +
          (-1 : ℝ) • fderiv ℝ ((toNLP_P err1Network).eqCon (Sum.inl (Sum.inr (0, 0)))) z := by
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_empty,
        add_zero, err1KKTEqMult]
    have hI : ∑ j, err1KKTIneqMult j • fderiv ℝ ((toNLP_P err1Network).ineqCon j) z =
        (2 : ℝ) • fderiv ℝ ((toNLP_P err1Network).ineqCon
          (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0))))) z +
          (1 : ℝ) • fderiv ℝ ((toNLP_P err1Network).ineqCon (Sum.inr (Sum.inr (0, 0)))) z := by
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one, err1KKTIneqMult,
        zero_smul, Finset.sum_const_zero, add_zero, zero_add]
    rw [hE, hI, hd_obj, hd_cons, hd_bal, hd_out, hd_ub]
    rw [err1_dual_eq_zero_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [sub_apply, add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
        Network.objectiveCLM_apply, Network.poolInflowCLM_apply, Network.poolOutflowCLM_apply,
        Network.outputInflowCLM_apply, Network.flowILCLM_apply, Network.flowIJCLM_apply,
        Network.flowLJCLM_apply, err1V0, err1V1, err1V2, err1V3, err1_flowIL_err1V,
        err1_flowLJ_err1V, Network.objective_eq_sum, Network.poolInflow_def,
        Network.poolOutflow_def, Network.outputInflow_def, Network.flowIL_zero,
        Network.flowLJ_zero, Network.flowIJ_zero, Fin.sum_univ_two, Fin.sum_univ_one,
        havA0_def, havA1_def, havB0_def, havA0_ne_A1, havA0_ne_A1.symm, havA0_ne_B0,
        havA0_ne_B0.symm, havA1_ne_B0, havA1_ne_B0.symm, smul_eq_mul,
        err1Network.flowIJ_of_notMem _ (err1IJ_notMem 0),
        err1Network.flowIJ_of_notMem _ (err1IJ_notMem 1), z, err1AlphaStar]
      norm_num [err1Network, err1YStar_flowLJ]
  exact ⟨hfeas, hdual, hcompl, hstat⟩

/-- Even at the genuine global minimizer `(err1YStar, err1AlphaStar)` of `(P)` satisfying LICQ and
KKT conditions on `err1Network`, `((err1YStar, err1AlphaStar), 0, 0)` fails to be a local minimizer
of `(P^p)` whenever `0 < μ 0 0 ∨ 0 < ν 0 0` (in particular when `μ > 0` and `ν > 1`). -/
theorem err1_not_isLocalMinOn_pPenalty {μ ν : Fin 1 → Fin 1 → ℝ}
    (hpos : 0 < μ 0 0 ∨ 0 < ν 0 0) :
    ¬ IsLocalMinOn
      (fun z : ((err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ)) ×
          (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
        fpObjective err1Network μ ν z.1.1 z.2.1 z.2.2)
      {z | err1Network.IsPPenaltyFeasible z.1.1 z.1.2 z.2.1 z.2.2}
      ((err1YStar, err1AlphaStar), 0, 0) :=
  not_isLocalMinOn_pPenalty err1Network ⟨0, 0, hpos⟩
    ((err1Network.isPPenaltyFeasible_zero_iff err1YStar err1AlphaStar).2 err1_isPFeasible)

/-- **Summary of Erratum 1 (`section_analysis-arXiv.tex:335`)**:
(1) On `err1Network` (well-posed, standard input/output weight signs), `(err1YStar, err1AlphaStar)`
is a global minimizer of `(P)` with `poolOutflow > 0`, LICQ, and unique KKT multipliers `(0, 1)` on
the output balance inequalities, yet for `μ = 1 > 0` and `ν = 2 > 1`, `((err1YStar, err1AlphaStar),
0, 0)` is not a local minimizer of `(P^p)`.
(2) On `haverlyNetwork`, `(haverlyYStar, haverlyAlphaStar)` is a global maximizer of `(P)` with
LICQ; under the repaired theorem `isLocalMaxOn_pPenalty_of_hasLICQ`, `((haverlyYStar,
haverlyAlphaStar), 0, 0)` is a local maximizer of `(P^p)` for `μ = 1 > 0`, `ν = 2 > 1`, while
still failing to be a local minimizer. -/
theorem erratum1_counterexamples_and_repair :
    let μ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let ν : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 2
    (err1Network.IsWellPosed ∧
      0 < err1Network.poolOutflow err1YStar 0 ∧
      err1Network.IsPFeasible err1YStar err1AlphaStar ∧
      IsMinOn (fun z : (err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
          err1Network.objective z.1)
        {z | err1Network.IsPFeasible z.1 z.2} (err1YStar, err1AlphaStar) ∧
      (toNLP_P err1Network).HasLICQ (err1YStar, err1AlphaStar) ∧
      (toNLP_P err1Network).IsKKTPoint (err1YStar, err1AlphaStar) err1KKTEqMult err1KKTIneqMult ∧
      err1KKTIneqMult (Sum.inr (Sum.inl (0, 0))) < μ 0 0 ∧
      err1KKTIneqMult (Sum.inr (Sum.inr (0, 0))) < ν 0 0 ∧
      ¬ IsLocalMinOn
        (fun z : ((err1Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ)) ×
            (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
          fpObjective err1Network μ ν z.1.1 z.2.1 z.2.2)
        {z | err1Network.IsPPenaltyFeasible z.1.1 z.1.2 z.2.1 z.2.2}
        ((err1YStar, err1AlphaStar), 0, 0)) ∧
    (haverlyNetwork.IsWellPosed ∧
      0 < haverlyNetwork.poolOutflow haverlyYStar 0 ∧
      haverlyNetwork.IsPFeasible haverlyYStar haverlyAlphaStar ∧
      IsMaxOn (fun z : (haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
          haverlyNetwork.objective z.1)
        {z | haverlyNetwork.IsPFeasible z.1 z.2} (haverlyYStar, haverlyAlphaStar) ∧
      (toNLP_P haverlyNetwork).HasLICQ (haverlyYStar, haverlyAlphaStar) ∧
      IsLocalMaxOn
        (fun z : ((haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ)) ×
            (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
          fpObjective haverlyNetwork μ ν z.1.1 z.2.1 z.2.2)
        {z | haverlyNetwork.IsPPenaltyFeasible z.1.1 z.1.2 z.2.1 z.2.2}
        ((haverlyYStar, haverlyAlphaStar), 0, 0) ∧
      ¬ IsLocalMinOn
        (fun z : ((haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ)) ×
            (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
          fpObjective haverlyNetwork μ ν z.1.1 z.2.1 z.2.2)
        {z | haverlyNetwork.IsPPenaltyFeasible z.1.1 z.1.2 z.2.1 z.2.2}
        ((haverlyYStar, haverlyAlphaStar), 0, 0)) := by
  refine ⟨⟨err1Network_isWellPosed, err1_poolOutflow_pos, err1_isPFeasible, err1_isMinOn_P,
      err1_hasLICQ, err1_isKKTPoint, by simp [err1KKTIneqMult], by simp [err1KKTIneqMult],
      err1_not_isLocalMinOn_pPenalty (Or.inl zero_lt_one)⟩,
    ⟨haverlyNetwork_isWellPosed, haverly_poolOutflow_pos, haverly_isPFeasible, haverly_isMaxOn_P,
      haverly_hasLICQ, haverly_isLocalMaxOn_pPenalty zero_lt_one (by norm_num),
      haverly_not_isLocalMinOn_pPenalty (Or.inl zero_lt_one)⟩⟩

end Erratum1

/-! ### 2. Erratum 2: Algorithm 4 Penalty Update (`section_analysis-arXiv.tex:394–395`) -/

section Erratum2

section VerbatimUpdate

variable {J K : Type*}

/-- Verbatim penalty update written in lines 394–395 of Algorithm 4:
multiplies `μ_{jk}` by `δ` when `sMax_{jk} > 0` and `ν_{jk}` by `δ` when `sMin_{jk} > 0`,
swapping `μ` and `ν` relative to `(PSLP(y^t))` (`\eqref{prob:pooling-F-PSLP}`). -/
noncomputable def alg4VerbatimUpdate (δ : ℝ) (sMin sMax μ ν : J → K → ℝ) :
    (J → K → ℝ) × (J → K → ℝ) :=
  (fun j k ↦ if 0 < sMax j k then δ * μ j k else μ j k,
   fun j k ↦ if 0 < sMin j k then δ * ν j k else ν j k)

theorem alg4VerbatimUpdate_fst (δ : ℝ) (sMin sMax μ ν : J → K → ℝ) (j : J) (k : K) :
    (alg4VerbatimUpdate δ sMin sMax μ ν).1 j k =
      if 0 < sMax j k then δ * μ j k else μ j k := rfl

theorem alg4VerbatimUpdate_snd (δ : ℝ) (sMin sMax μ ν : J → K → ℝ) (j : J) (k : K) :
    (alg4VerbatimUpdate δ sMin sMax μ ν).2 j k =
      if 0 < sMin j k then δ * ν j k else ν j k := rfl

end VerbatimUpdate

/-- Non-degenerate well-posed 2-input, 1-pool, 1-output pooling network exposing the
swapped-penalty stalling of `alg4VerbatimUpdate`. -/
def err2Network : Network (Fin 2) (Fin 1) (Fin 1) (Fin 1) where
  arcs := {havA0, havA1, havB0}
  nodeCap _ := 1
  arcCap _ := 1
  arcWeight a := if a = havA0 then 0 else if a = havA1 then -5 else 6
  inputQuality i _ := if i = 0 then 0 else 2
  outputMinQuality _ _ := 1
  outputMaxQuality _ _ := 2

theorem err2A0_mem : havA0 ∈ err2Network.arcs := by simp [err2Network]
theorem err2A1_mem : havA1 ∈ err2Network.arcs := by simp [err2Network]
theorem err2B0_mem : havB0 ∈ err2Network.arcs := by simp [err2Network]

theorem err2IJ_notMem (i : Fin 2) : CandidateArc.inToOut i 0 ∉ err2Network.arcs := by
  intro h; simp only [err2Network, mem_insert, mem_singleton] at h
  rcases h with h | h | h <;> cases h

theorem err2Network_isWellPosed : err2Network.IsWellPosed :=
  ⟨fun _ ↦ zero_le_one, fun _ _ ↦ zero_le_one, fun _ _ ↦ by norm_num [err2Network]⟩

/-- Initial flow `y⁰ = (1, 0, 1)` on `err2Network` (infeasible for `(F)`). -/
noncomputable def err2Y0 : err2Network.Arc → ℝ :=
  fun e ↦ if e.1 = havA0 ∨ e.1 = havB0 then 1 else 0

/-- Unique global optimal flow `y* = (1/2, 1/2, 1)` for `(F)` and `(P)` on `err2Network`. -/
noncomputable def err2YOpt : err2Network.Arc → ℝ :=
  fun e ↦ if e.1 = havB0 then 1 else (1 / 2 : ℝ)

/-- Slack `sMin = 1` at `err2Y0`. -/
def err2SMin1 : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1

/-- Section 4 default initial penalty weights `μ₀ = ν₀ = 1`. -/
def err2UnitPenalty : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1

private lemma err2_eq_of_flows {y₁ y₂ : err2Network.Arc → ℝ}
    (h0 : err2Network.flowIL y₁ 0 0 = err2Network.flowIL y₂ 0 0)
    (h1 : err2Network.flowIL y₁ 1 0 = err2Network.flowIL y₂ 1 0)
    (hb : err2Network.flowLJ y₁ 0 0 = err2Network.flowLJ y₂ 0 0) : y₁ = y₂ := by
  ext ⟨a, ha⟩
  have ha' : a = havA0 ∨ a = havA1 ∨ a = havB0 := by simpa [err2Network] using ha
  rcases ha' with rfl | rfl | rfl
  · simpa [err2Network.flowIL_of_mem _ err2A0_mem] using h0
  · simpa [err2Network.flowIL_of_mem _ err2A1_mem] using h1
  · simpa [err2Network.flowLJ_of_mem _ err2B0_mem] using hb

@[simp] theorem err2Y0_flowIL_0 : err2Network.flowIL err2Y0 0 0 = 1 := by
  rw [err2Network.flowIL_of_mem _ err2A0_mem]
  exact ite_eq_left (Or.inl rfl)

@[simp] theorem err2Y0_flowIL_1 : err2Network.flowIL err2Y0 1 0 = 0 := by
  rw [err2Network.flowIL_of_mem _ err2A1_mem]
  refine ite_eq_right fun h ↦ ?_
  rcases h with h | h
  · exact havA0_ne_A1 h.symm
  · exact havA1_ne_B0 h

@[simp] theorem err2Y0_flowLJ : err2Network.flowLJ err2Y0 0 0 = 1 := by
  rw [err2Network.flowLJ_of_mem _ err2B0_mem]
  exact ite_eq_left (Or.inr rfl)

@[simp] theorem err2YOpt_flowIL_0 : err2Network.flowIL err2YOpt 0 0 = 1 / 2 := by
  rw [err2Network.flowIL_of_mem _ err2A0_mem]
  exact ite_eq_right havA0_ne_B0

@[simp] theorem err2YOpt_flowIL_1 : err2Network.flowIL err2YOpt 1 0 = 1 / 2 := by
  rw [err2Network.flowIL_of_mem _ err2A1_mem]
  exact ite_eq_right havA1_ne_B0

@[simp] theorem err2YOpt_flowLJ : err2Network.flowLJ err2YOpt 0 0 = 1 := by
  rw [err2Network.flowLJ_of_mem _ err2B0_mem]
  exact ite_eq_left rfl

@[simp] theorem err2_flowIJ_zero (y : err2Network.Arc → ℝ) (i : Fin 2) :
    err2Network.flowIJ y i 0 = 0 :=
  err2Network.flowIJ_of_notMem y (err2IJ_notMem i)

@[simp] theorem err2Y0_poolOutflow_eq : err2Network.poolOutflow err2Y0 0 = 1 := by
  simp [Network.poolOutflow_def]

@[simp] theorem err2YOpt_poolOutflow_eq : err2Network.poolOutflow err2YOpt 0 = 1 := by
  simp [Network.poolOutflow_def]

theorem err2_y0_not_isFFeasible : ¬ err2Network.IsFFeasible err2Y0 := by
  intro hf
  have hlb := hf.2.1 0 0
  have hq : err2Network.poolQuality err2Y0 0 0 = 0 := by
    rw [err2Network.poolQuality_of_pos (by simp : 0 < err2Network.poolOutflow err2Y0 0),
      err2Y0_poolOutflow_eq, Fin.sum_univ_two]
    simp only [err2Y0_flowIL_0, err2Y0_flowIL_1]
    norm_num [err2Network]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, err2_flowIJ_zero, err2Y0_flowLJ, hq,
    Network.outputInflow_def, mul_zero, zero_mul, add_zero, zero_add] at hlb
  norm_num [err2Network] at hlb

private lemma err2_tauApprox_of_pos {yt y : err2Network.Arc → ℝ}
    (hp : 0 < err2Network.poolOutflow yt 0) :
    tauApprox err2Network yt y 0 0 0 = 2 * err2Network.flowIL y 1 0 := by
  rw [← sigmaApprox_eq_tauApprox, sigmaApprox_of_pos err2Network hp]
  have hout : err2Network.poolOutflow yt 0 = err2Network.flowLJ yt 0 0 := by
    simp [Network.poolOutflow_def]
  have hdiv : err2Network.flowLJ yt 0 0 / err2Network.poolOutflow yt 0 = 1 := by
    rw [hout, div_self (by simpa [hout] using hp.ne')]
  have houty : err2Network.poolOutflow y 0 = err2Network.flowLJ y 0 0 := by
    simp [Network.poolOutflow_def]
  have hq0 : err2Network.inputQuality 0 0 = 0 := by simp [err2Network]
  have hq1 : err2Network.inputQuality 1 0 = 2 := by simp [err2Network]
  rw [hdiv, one_mul, Fin.sum_univ_two, houty, hq0, hq1]
  ring

private lemma err2_objective_formula (y : err2Network.Arc → ℝ) :
    err2Network.objective y = -5 * err2Network.flowIL y 1 0 + 6 * err2Network.flowLJ y 0 0 := by
  rw [err2Network.objective_eq_sum]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, err2_flowIJ_zero, mul_zero, add_zero]
  have hw0 : err2Network.arcWeight (.inToPool 0 0) = 0 := by simp [err2Network]
  have hw1 : err2Network.arcWeight (.inToPool 1 0) = -5 := by
    simp [err2Network, havA0_ne_A1.symm]
  have hw2 : err2Network.arcWeight (.poolToOut 0 0) = 6 := by
    simp [err2Network, havA0_ne_B0.symm, havA1_ne_B0.symm]
  rw [hw0, hw1, hw2]; ring

private lemma err2_y0_isLinearFlowFeasible : err2Network.IsLinearFlowFeasible err2Y0 := by
  refine ⟨fun l ↦ ?_, fun i ↦ ?_, fun l ↦ ?_, fun j ↦ ?_, fun e ↦ ?_⟩
  · fin_cases l; simp [Network.poolInflow_def, Network.poolOutflow_def, Fin.sum_univ_two]
  · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hi with rfl | rfl
    · simp only [Network.inputOutflow_def, Fin.sum_univ_one, err2Y0_flowIL_0, err2_flowIJ_zero,
        add_zero]
      norm_num [err2Network]
    · simp only [Network.inputOutflow_def, Fin.sum_univ_one, err2Y0_flowIL_1, err2_flowIJ_zero,
        add_zero]
      norm_num [err2Network]
  · fin_cases l
    simp only [Network.poolOutflow_def, Fin.sum_univ_one, Fin.zero_eta, err2Y0_flowLJ]
    norm_num [err2Network]
  · fin_cases j
    simp only [Network.outputInflow_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.zero_eta,
      err2_flowIJ_zero, err2Y0_flowLJ, add_zero, zero_add]
    norm_num [err2Network]
  · dsimp [err2Y0, err2Network]; split_ifs <;> norm_num

private lemma err2_yOpt_isLinearFlowFeasible : err2Network.IsLinearFlowFeasible err2YOpt := by
  refine ⟨fun l ↦ ?_, fun i ↦ ?_, fun l ↦ ?_, fun j ↦ ?_, fun e ↦ ?_⟩
  · fin_cases l
    simp only [Network.poolInflow_def, Network.poolOutflow_def, Fin.sum_univ_two, Fin.sum_univ_one,
      Fin.zero_eta, err2YOpt_flowIL_0, err2YOpt_flowIL_1, err2YOpt_flowLJ]
    norm_num
  · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hi with rfl | rfl
    · simp only [Network.inputOutflow_def, Fin.sum_univ_one, err2YOpt_flowIL_0, err2_flowIJ_zero,
        add_zero]
      norm_num [err2Network]
    · simp only [Network.inputOutflow_def, Fin.sum_univ_one, err2YOpt_flowIL_1, err2_flowIJ_zero,
        add_zero]
      norm_num [err2Network]
  · fin_cases l
    simp only [Network.poolOutflow_def, Fin.sum_univ_one, Fin.zero_eta, err2YOpt_flowLJ]
    norm_num [err2Network]
  · fin_cases j
    simp only [Network.outputInflow_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.zero_eta,
      err2_flowIJ_zero, err2YOpt_flowLJ, add_zero, zero_add]
    norm_num [err2Network]
  · dsimp [err2YOpt, err2Network]; split_ifs <;> norm_num

theorem err2_yOpt_isFFeasible : err2Network.IsFFeasible err2YOpt := by
  refine ⟨err2_yOpt_isLinearFlowFeasible, fun j k ↦ ?_, fun j k ↦ ?_⟩
  · obtain rfl := Subsingleton.elim j 0; obtain rfl := Subsingleton.elim k 0
    have hq : err2Network.poolQuality err2YOpt 0 0 = 1 := by
      rw [err2Network.poolQuality_of_pos (by simp : 0 < err2Network.poolOutflow err2YOpt 0),
        err2YOpt_poolOutflow_eq, Fin.sum_univ_two]
      simp only [err2YOpt_flowIL_0, err2YOpt_flowIL_1]
      norm_num [err2Network]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, err2_flowIJ_zero, err2YOpt_flowLJ, hq,
      Network.outputInflow_def, mul_zero, add_zero, zero_add]
    norm_num [err2Network]
  · obtain rfl := Subsingleton.elim j 0; obtain rfl := Subsingleton.elim k 0
    have hq : err2Network.poolQuality err2YOpt 0 0 = 1 := by
      rw [err2Network.poolQuality_of_pos (by simp : 0 < err2Network.poolOutflow err2YOpt 0),
        err2YOpt_poolOutflow_eq, Fin.sum_univ_two]
      simp only [err2YOpt_flowIL_0, err2YOpt_flowIL_1]
      norm_num [err2Network]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, err2_flowIJ_zero, err2YOpt_flowLJ, hq,
      Network.outputInflow_def, mul_zero, add_zero, zero_add]
    norm_num [err2Network]

/-- `err2YOpt` is the unique global maximizer of `(F)` on `err2Network` (objective `7/2`). -/
theorem err2_yOpt_isMaxOn_F :
    IsMaxOn err2Network.objective {y | err2Network.IsFFeasible y} err2YOpt ∧
      (∀ y, err2Network.IsFFeasible y → err2Network.objective y = 7 / 2 → y = err2YOpt) := by
  have hobj_opt : err2Network.objective err2YOpt = 7 / 2 := by
    rw [err2_objective_formula, err2YOpt_flowIL_1, err2YOpt_flowLJ]; norm_num
  have hbound : ∀ y, err2Network.IsFFeasible y →
      err2Network.objective y ≤ 7 / 2 ∧
      (err2Network.objective y = 7 / 2 →
        err2Network.flowIL y 0 0 = 1 / 2 ∧ err2Network.flowIL y 1 0 = 1 / 2 ∧
        err2Network.flowLJ y 0 0 = 1) := by
    intro y hy
    have hcons : err2Network.flowIL y 0 0 + err2Network.flowIL y 1 0 =
        err2Network.flowLJ y 0 0 := by
      have h := hy.1.conserve 0
      simpa [Network.poolInflow_def, Network.poolOutflow_def, Fin.sum_univ_two] using h
    have hcap : err2Network.flowLJ y 0 0 ≤ 1 := by
      have h := hy.1.outputInflow_le 0
      simp only [Network.outputInflow_def, Fin.sum_univ_two, Fin.sum_univ_one, err2_flowIJ_zero,
        add_zero, zero_add] at h
      simpa [err2Network] using h
    have hq_mul := err2Network.poolQuality_mul_poolOutflow hy.1 0 0
    have hp_eq : err2Network.poolOutflow y 0 = err2Network.flowLJ y 0 0 := by
      simp [Network.poolOutflow_def]
    have hq_bal : err2Network.poolQuality y 0 0 * err2Network.flowLJ y 0 0 =
        2 * err2Network.flowIL y 1 0 := by
      rw [← hp_eq, hq_mul, Fin.sum_univ_two]
      simp [err2Network]
    have hlb := hy.2.1 0 0
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, err2_flowIJ_zero, Network.outputInflow_def,
      mul_zero, add_zero, zero_add, hq_bal] at hlb
    have hlb' : err2Network.flowLJ y 0 0 ≤ 2 * err2Network.flowIL y 1 0 := by
      simpa [err2Network] using hlb
    have hobj := err2_objective_formula y
    refine ⟨by linarith, fun heq ↦ ?_⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨fun y hy ↦ by rw [hobj_opt]; exact (hbound y hy).1, fun y hy heq ↦ ?_⟩
  obtain ⟨h0, h1, hb⟩ := (hbound y hy).2 heq
  exact err2_eq_of_flows (h0.trans err2YOpt_flowIL_0.symm) (h1.trans err2YOpt_flowIL_1.symm)
    (hb.trans err2YOpt_flowLJ.symm)

private lemma err2_pslp_y0_feasible_of_pos {yt : err2Network.Arc → ℝ}
    (hp : 0 < err2Network.poolOutflow yt 0) :
    err2Network.IsPSLPFeasible yt err2Y0 err2SMin1 0 := by
  refine ⟨err2_y0_isLinearFlowFeasible, fun j k ↦ by simp [err2SMin1], fun j k ↦ ?_,
    fun j k ↦ ?_⟩
  · obtain rfl := Subsingleton.elim j 0; obtain rfl := Subsingleton.elim k 0
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, err2_flowIJ_zero, err2_tauApprox_of_pos hp,
      err2Y0_flowIL_1, Network.outputInflow_def, err2Y0_flowLJ, err2SMin1, mul_zero, add_zero]
    norm_num [err2Network]
  · obtain rfl := Subsingleton.elim j 0; obtain rfl := Subsingleton.elim k 0
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, err2_flowIJ_zero, err2_tauApprox_of_pos hp,
      err2Y0_flowIL_1, Network.outputInflow_def, err2Y0_flowLJ, Pi.zero_apply, mul_zero, add_zero]
    norm_num [err2Network]

private lemma err2_pslp_yOpt_feasible_of_pos {yt : err2Network.Arc → ℝ}
    (hp : 0 < err2Network.poolOutflow yt 0) :
    err2Network.IsPSLPFeasible yt err2YOpt 0 0 := by
  refine ⟨err2_yOpt_isLinearFlowFeasible, fun j k ↦ ⟨le_rfl, le_rfl⟩, fun j k ↦ ?_,
    fun j k ↦ ?_⟩
  · obtain rfl := Subsingleton.elim j 0; obtain rfl := Subsingleton.elim k 0
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, err2_flowIJ_zero, err2_tauApprox_of_pos hp,
      err2YOpt_flowIL_1, Network.outputInflow_def, err2YOpt_flowLJ, Pi.zero_apply, mul_zero,
      add_zero]
    norm_num [err2Network]
  · obtain rfl := Subsingleton.elim j 0; obtain rfl := Subsingleton.elim k 0
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, err2_flowIJ_zero, err2_tauApprox_of_pos hp,
      err2YOpt_flowIL_1, Network.outputInflow_def, err2YOpt_flowLJ, Pi.zero_apply, mul_zero,
      add_zero]
    norm_num [err2Network]

/-- Under `μ 0 0 = 1` and any `0 < ν 0 0`, `(err2Y0, err2SMin1, 0)` is the unique global
maximizer of `(PSLP(yt))` on `err2Network` whenever `0 < poolOutflow yt 0`. -/
theorem err2_verbatim_unique_max {yt : err2Network.Arc → ℝ}
    (hp : 0 < err2Network.poolOutflow yt 0) {μ ν : Fin 1 → Fin 1 → ℝ}
    (hμ : μ 0 0 = 1) (hν : 0 < ν 0 0) :
    err2Network.IsPSLPFeasible yt err2Y0 err2SMin1 0 ∧
      fpObjective err2Network μ ν err2Y0 err2SMin1 0 = 5 ∧
      (∀ y sMin sMax, err2Network.IsPSLPFeasible yt y sMin sMax →
        fpObjective err2Network μ ν y sMin sMax ≤ 5) ∧
      (∀ y sMin sMax, err2Network.IsPSLPFeasible yt y sMin sMax →
        fpObjective err2Network μ ν y sMin sMax = 5 →
        y = err2Y0 ∧ sMin = err2SMin1 ∧ sMax = 0) := by
  have hfeas0 := err2_pslp_y0_feasible_of_pos hp
  have hfp0 : fpObjective err2Network μ ν err2Y0 err2SMin1 0 = 5 := by
    rw [fpObjective_def, err2_objective_formula, err2Y0_flowIL_1, err2Y0_flowLJ]
    simp only [Fin.sum_univ_one, hμ, err2SMin1, Pi.zero_apply, mul_zero, add_zero, mul_one]
    ring
  refine ⟨hfeas0, hfp0, ?_⟩
  have hmain : ∀ y sMin sMax, err2Network.IsPSLPFeasible yt y sMin sMax →
      fpObjective err2Network μ ν y sMin sMax ≤ 5 ∧
      (fpObjective err2Network μ ν y sMin sMax = 5 →
        y = err2Y0 ∧ sMin = err2SMin1 ∧ sMax = 0) := by
    intro y sMin sMax hfeas
    have hcons : err2Network.flowIL y 0 0 + err2Network.flowIL y 1 0 =
        err2Network.flowLJ y 0 0 := by
      have h := hfeas.1.conserve 0
      simpa [Network.poolInflow_def, Network.poolOutflow_def, Fin.sum_univ_two] using h
    have hcap : err2Network.flowLJ y 0 0 ≤ 1 := by
      have h := hfeas.1.outputInflow_le 0
      simp only [Network.outputInflow_def, Fin.sum_univ_two, Fin.sum_univ_one, err2_flowIJ_zero,
        add_zero, zero_add] at h
      simpa [err2Network] using h
    have ha1_nonneg : 0 ≤ err2Network.flowIL y 1 0 := err2Network.flowIL_nonneg hfeas.1.nonneg 1 0
    have hsmin_nn : 0 ≤ sMin 0 0 := (hfeas.2.1 0 0).1
    have hsmax_nn : 0 ≤ sMax 0 0 := (hfeas.2.1 0 0).2
    have hlb := hfeas.2.2.1 0 0
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, err2_flowIJ_zero, err2_tauApprox_of_pos hp,
      Network.outputInflow_def, mul_zero, add_zero, zero_add] at hlb
    have hlb' : err2Network.flowLJ y 0 0 ≤ 2 * err2Network.flowIL y 1 0 + sMin 0 0 := by
      simpa [err2Network] using hlb
    have hfp_eq : fpObjective err2Network μ ν y sMin sMax =
        -5 * err2Network.flowIL y 1 0 + 6 * err2Network.flowLJ y 0 0 -
          (sMin 0 0 + ν 0 0 * sMax 0 0) := by
      rw [fpObjective_def, err2_objective_formula]
      simp [hμ]
    have hns_nn : 0 ≤ ν 0 0 * sMax 0 0 := mul_nonneg hν.le hsmax_nn
    refine ⟨by linarith, fun heq ↦ ?_⟩
    have ha1_0 : err2Network.flowIL y 1 0 = 0 := by linarith
    have hLJ_1 : err2Network.flowLJ y 0 0 = 1 := by linarith
    have ha0_1 : err2Network.flowIL y 0 0 = 1 := by linarith
    have hsmin_1 : sMin 0 0 = 1 := by linarith
    have hsmax_0 : sMax 0 0 = 0 := by
      have hz : ν 0 0 * sMax 0 0 = 0 := by linarith
      exact (mul_eq_zero.1 hz).resolve_left hν.ne'
    refine ⟨err2_eq_of_flows (ha0_1.trans err2Y0_flowIL_0.symm)
        (ha1_0.trans err2Y0_flowIL_1.symm) (hLJ_1.trans err2Y0_flowLJ.symm),
      funext fun j ↦ funext fun k ↦ ?_, funext fun j ↦ funext fun k ↦ ?_⟩
    · obtain rfl := Subsingleton.elim j 0; obtain rfl := Subsingleton.elim k 0
      exact hsmin_1
    · obtain rfl := Subsingleton.elim j 0; obtain rfl := Subsingleton.elim k 0
      exact hsmax_0
  exact ⟨fun y sMin sMax h ↦ (hmain y sMin sMax h).1, fun y sMin sMax h ↦ (hmain y sMin sMax h).2⟩

/-- At `t = 0` under Section 4 defaults (`μ₀ = ν₀ = 1`), `(err2Y0, err2SMin1, 0)` is the unique
global maximizer of `(PSLP(err2Y0))`. -/
theorem err2_step0_unique_max :
    err2Network.IsPSLPFeasible err2Y0 err2Y0 err2SMin1 0 ∧
      fpObjective err2Network err2UnitPenalty err2UnitPenalty err2Y0 err2SMin1 0 = 5 ∧
      (∀ y sMin sMax, err2Network.IsPSLPFeasible err2Y0 y sMin sMax →
        fpObjective err2Network err2UnitPenalty err2UnitPenalty y sMin sMax ≤ 5) ∧
      (∀ y sMin sMax, err2Network.IsPSLPFeasible err2Y0 y sMin sMax →
        fpObjective err2Network err2UnitPenalty err2UnitPenalty y sMin sMax = 5 →
        y = err2Y0 ∧ sMin = err2SMin1 ∧ sMax = 0) :=
  err2_verbatim_unique_max (by simp : 0 < err2Network.poolOutflow err2Y0 0)
    (by rfl) zero_lt_one

/-- **Counterexample to Algorithm 4 (`alg:PSLP-y`, `section_analysis-arXiv.tex:394–395`)**:
starting from `y⁰ = err2Y0`, `μ₀ = ν₀ = 1`, and `δ = 10`, every optimal trajectory driven by
`alg4VerbatimUpdate` fixes `μ_t = 1` and `ν_t = 10^t` for all `t : ℕ`, stalls permanently at
the `(F)`-infeasible iterate `y_t = err2Y0` with `sMin_{t+1} = 1 ≠ 0` (so the termination criterion
`s^{t+1} = 0` is never reached). Moreover, such a trajectory exists canonically. -/
theorem err2_verbatim_stalls :
    (∀ (ySeq : ℕ → err2Network.Arc → ℝ) (sMinSeq sMaxSeq μSeq νSeq : ℕ → Fin 1 → Fin 1 → ℝ),
      ySeq 0 = err2Y0 →
      μSeq 0 = err2UnitPenalty →
      νSeq 0 = err2UnitPenalty →
      (∀ t, err2Network.IsPSLPFeasible (ySeq t) (ySeq (t + 1)) (sMinSeq (t + 1))
          (sMaxSeq (t + 1)) ∧
        IsMaxOn (fun z : (err2Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
            fpObjective err2Network (μSeq t) (νSeq t) z.1 z.2.1 z.2.2)
          {z | err2Network.IsPSLPFeasible (ySeq t) z.1 z.2.1 z.2.2}
          (ySeq (t + 1), sMinSeq (t + 1), sMaxSeq (t + 1)) ∧
        (μSeq (t + 1), νSeq (t + 1)) =
          alg4VerbatimUpdate 10 (sMinSeq (t + 1)) (sMaxSeq (t + 1)) (μSeq t) (νSeq t)) →
      ∀ t : ℕ,
        μSeq t 0 0 = 1 ∧
        νSeq t 0 0 = (10 : ℝ) ^ t ∧
        ySeq t = err2Y0 ∧
        ¬ err2Network.IsFFeasible (ySeq t) ∧
        sMinSeq (t + 1) = err2SMin1 ∧
        sMinSeq (t + 1) ≠ 0) ∧
    (∃ (ySeq : ℕ → err2Network.Arc → ℝ) (sMinSeq sMaxSeq μSeq νSeq : ℕ → Fin 1 → Fin 1 → ℝ),
      ySeq 0 = err2Y0 ∧
      μSeq 0 = err2UnitPenalty ∧
      νSeq 0 = err2UnitPenalty ∧
      ∀ t, err2Network.IsPSLPFeasible (ySeq t) (ySeq (t + 1)) (sMinSeq (t + 1))
          (sMaxSeq (t + 1)) ∧
        IsMaxOn (fun z : (err2Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
            fpObjective err2Network (μSeq t) (νSeq t) z.1 z.2.1 z.2.2)
          {z | err2Network.IsPSLPFeasible (ySeq t) z.1 z.2.1 z.2.2}
          (ySeq (t + 1), sMinSeq (t + 1), sMaxSeq (t + 1)) ∧
        (μSeq (t + 1), νSeq (t + 1)) =
          alg4VerbatimUpdate 10 (sMinSeq (t + 1)) (sMaxSeq (t + 1)) (μSeq t) (νSeq t)) := by
  constructor
  · intro ySeq sMinSeq sMaxSeq μSeq νSeq hy0 hμ0 hν0 hstep
    have hind : ∀ t : ℕ, μSeq t 0 0 = 1 ∧ νSeq t 0 0 = (10 : ℝ) ^ t ∧ ySeq t = err2Y0 := by
      intro t
      induction t with
      | zero => exact ⟨by simp [hμ0, err2UnitPenalty], by simp [hν0, err2UnitPenalty], hy0⟩
      | succ t ih =>
        obtain ⟨hμt, hνt, hyt⟩ := ih
        obtain ⟨hfeas, hmax, hupd⟩ := hstep t
        have hpos_out : 0 < err2Network.poolOutflow (ySeq t) 0 := by rw [hyt]; simp
        have hpos_nu : 0 < νSeq t 0 0 := by rw [hνt]; positivity
        obtain ⟨hfeas0, hfp0, _, huniq⟩ := err2_verbatim_unique_max hpos_out hμt hpos_nu
        have hmem0 : (err2Y0, err2SMin1, (0 : Fin 1 → Fin 1 → ℝ)) ∈
            {z | err2Network.IsPSLPFeasible (ySeq t) z.1 z.2.1 z.2.2} := hfeas0
        have hge : 5 ≤ fpObjective err2Network (μSeq t) (νSeq t)
            (ySeq (t + 1)) (sMinSeq (t + 1)) (sMaxSeq (t + 1)) := by
          simpa [hfp0] using hmax hmem0
        have hle : fpObjective err2Network (μSeq t) (νSeq t)
            (ySeq (t + 1)) (sMinSeq (t + 1)) (sMaxSeq (t + 1)) ≤ 5 :=
          (err2_verbatim_unique_max hpos_out hμt hpos_nu).2.2.1 _ _ _ hfeas
        obtain ⟨hy_next, hsmin_next, hsmax_next⟩ := huniq _ _ _ hfeas (le_antisymm hle hge)
        have hμ_next : μSeq (t + 1) 0 0 = 1 := by
          have h := congrArg (fun p ↦ p.1 0 0) hupd
          simpa [alg4VerbatimUpdate_fst, hsmax_next, hμt] using h
        have hν_next : νSeq (t + 1) 0 0 = (10 : ℝ) ^ (t + 1) := by
          have h := congrArg (fun p ↦ p.2 0 0) hupd
          simp only [alg4VerbatimUpdate_snd, hsmin_next, err2SMin1, zero_lt_one, ↓reduceIte,
            hνt] at h
          rw [h, pow_succ']
        exact ⟨hμ_next, hν_next, hy_next⟩
    intro t
    obtain ⟨hμt, hνt, hyt⟩ := hind t
    obtain ⟨hfeas, hmax, _⟩ := hstep t
    have hpos_out : 0 < err2Network.poolOutflow (ySeq t) 0 := by rw [hyt]; simp
    have hpos_nu : 0 < νSeq t 0 0 := by rw [hνt]; positivity
    obtain ⟨hfeas0, hfp0, hle, huniq⟩ := err2_verbatim_unique_max hpos_out hμt hpos_nu
    have hmem0 : (err2Y0, err2SMin1, (0 : Fin 1 → Fin 1 → ℝ)) ∈
        {z | err2Network.IsPSLPFeasible (ySeq t) z.1 z.2.1 z.2.2} := hfeas0
    have heq : fpObjective err2Network (μSeq t) (νSeq t)
        (ySeq (t + 1)) (sMinSeq (t + 1)) (sMaxSeq (t + 1)) = 5 :=
      le_antisymm (hle _ _ _ hfeas) (by simpa [hfp0] using hmax hmem0)
    obtain ⟨_, hsmin_next, _⟩ := huniq _ _ _ hfeas heq
    have hs_ne : sMinSeq (t + 1) ≠ 0 := by
      intro h0
      have h1 : (1 : ℝ) = 0 := by simpa [hsmin_next, err2SMin1] using congrFun (congrFun h0 0) 0
      norm_num at h1
    exact ⟨hμt, hνt, hyt, hyt ▸ err2_y0_not_isFFeasible, hsmin_next, hs_ne⟩
  · refine ⟨fun _ ↦ err2Y0, fun _ ↦ err2SMin1, fun _ ↦ 0,
      fun _ ↦ err2UnitPenalty, fun t _ _ ↦ (10 : ℝ) ^ t, rfl, rfl, ?_, fun t ↦ ?_⟩
    · ext j k; simp [err2UnitPenalty]
    · have hμt : (err2UnitPenalty : Fin 1 → Fin 1 → ℝ) 0 0 = 1 := rfl
      have hνt : (0 : ℝ) < (fun _ _ : Fin 1 ↦ (10 : ℝ) ^ t) 0 0 := by dsimp; positivity
      obtain ⟨hfeas0, hfp0, hle, _⟩ := @err2_verbatim_unique_max err2Y0
        (by simp : 0 < err2Network.poolOutflow err2Y0 0) err2UnitPenalty
        (fun _ _ ↦ (10 : ℝ) ^ t) hμt hνt
      refine ⟨hfeas0, ?_, ?_⟩
      · rintro ⟨y, sMin, sMax⟩ hy
        simpa [hfp0] using hle y sMin sMax hy
      · ext j k
        · obtain rfl := Subsingleton.elim j 0; obtain rfl := Subsingleton.elim k 0
          simp [alg4VerbatimUpdate_fst]
        · obtain rfl := Subsingleton.elim j 0; obtain rfl := Subsingleton.elim k 0
          simp [alg4VerbatimUpdate_snd, err2SMin1, pow_succ']

/-- **Repaired update `pslpMatchedUpdate` recovers the global optimum in one step**:
starting from `(y⁰ = err2Y0, μ₀ = ν₀ = 1, δ = 10)` after step 0 (`sMin¹ = 1`, `sMax¹ = 0`),
`pslpMatchedUpdate` produces `μ₁ = 10, ν₁ = 1`, under which `(err2YOpt, 0, 0)` is the unique
global maximizer of `(PSLP(yt))` at any `yt` with `0 < poolOutflow yt 0` (covering both `t = 1`
from `err2Y0` and `t = 2` at `err2YOpt`), terminating at the unique global optimum of `(F)` and
`(P)`. -/
theorem err2_matched_recovers_global_opt :
    let μ₁ := (pslpMatchedUpdate 10 err2SMin1 (0 : Fin 1 → Fin 1 → ℝ)
      err2UnitPenalty err2UnitPenalty).1
    let ν₁ := (pslpMatchedUpdate 10 err2SMin1 (0 : Fin 1 → Fin 1 → ℝ)
      err2UnitPenalty err2UnitPenalty).2
    μ₁ 0 0 = 10 ∧ ν₁ 0 0 = 1 ∧
      (∀ yt : err2Network.Arc → ℝ, 0 < err2Network.poolOutflow yt 0 →
        err2Network.IsPSLPFeasible yt err2YOpt 0 0 ∧
        fpObjective err2Network μ₁ ν₁ err2YOpt 0 0 = 7 / 2 ∧
        (∀ y sMin sMax, err2Network.IsPSLPFeasible yt y sMin sMax →
          fpObjective err2Network μ₁ ν₁ y sMin sMax ≤ 7 / 2) ∧
        (∀ y sMin sMax, err2Network.IsPSLPFeasible yt y sMin sMax →
          fpObjective err2Network μ₁ ν₁ y sMin sMax = 7 / 2 →
          y = err2YOpt ∧ sMin = 0 ∧ sMax = 0)) ∧
      err2Network.IsFFeasible err2YOpt ∧
      IsMaxOn err2Network.objective {y | err2Network.IsFFeasible y} err2YOpt ∧
      err2Network.IsPFeasible err2YOpt (err2Network.poolQuality err2YOpt) := by
  let μ₁ := (pslpMatchedUpdate 10 err2SMin1 (0 : Fin 1 → Fin 1 → ℝ)
    err2UnitPenalty err2UnitPenalty).1
  let ν₁ := (pslpMatchedUpdate 10 err2SMin1 (0 : Fin 1 → Fin 1 → ℝ)
    err2UnitPenalty err2UnitPenalty).2
  have hμ₁ : μ₁ 0 0 = 10 := by simp [μ₁, pslpMatchedUpdate_fst, err2SMin1, err2UnitPenalty]
  have hν₁ : ν₁ 0 0 = 1 := by simp [ν₁, pslpMatchedUpdate_snd, err2UnitPenalty]
  refine ⟨hμ₁, hν₁, fun yt hp ↦ ?_, err2_yOpt_isFFeasible, err2_yOpt_isMaxOn_F.1,
    err2_yOpt_isFFeasible.to_isPFeasible⟩
  have hfeas_opt := err2_pslp_yOpt_feasible_of_pos hp
  have hfp_opt : fpObjective err2Network μ₁ ν₁ err2YOpt 0 0 = 7 / 2 := by
    rw [fpObjective_zero, err2_objective_formula, err2YOpt_flowIL_1, err2YOpt_flowLJ]
    norm_num
  have hmain : ∀ y sMin sMax, err2Network.IsPSLPFeasible yt y sMin sMax →
      fpObjective err2Network μ₁ ν₁ y sMin sMax ≤ 7 / 2 ∧
      (fpObjective err2Network μ₁ ν₁ y sMin sMax = 7 / 2 →
        y = err2YOpt ∧ sMin = 0 ∧ sMax = 0) := by
    intro y sMin sMax hfeas
    have hcons : err2Network.flowIL y 0 0 + err2Network.flowIL y 1 0 =
        err2Network.flowLJ y 0 0 := by
      have h := hfeas.1.conserve 0
      simpa [Network.poolInflow_def, Network.poolOutflow_def, Fin.sum_univ_two] using h
    have hcap : err2Network.flowLJ y 0 0 ≤ 1 := by
      have h := hfeas.1.outputInflow_le 0
      simp only [Network.outputInflow_def, Fin.sum_univ_two, Fin.sum_univ_one, err2_flowIJ_zero,
        add_zero, zero_add] at h
      simpa [err2Network] using h
    have hsmin_nn : 0 ≤ sMin 0 0 := (hfeas.2.1 0 0).1
    have hsmax_nn : 0 ≤ sMax 0 0 := (hfeas.2.1 0 0).2
    have hlb := hfeas.2.2.1 0 0
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, err2_flowIJ_zero, err2_tauApprox_of_pos hp,
      Network.outputInflow_def, mul_zero, add_zero, zero_add] at hlb
    have hlb' : err2Network.flowLJ y 0 0 ≤ 2 * err2Network.flowIL y 1 0 + sMin 0 0 := by
      simpa [err2Network] using hlb
    have hfp_eq : fpObjective err2Network μ₁ ν₁ y sMin sMax =
        -5 * err2Network.flowIL y 1 0 + 6 * err2Network.flowLJ y 0 0 -
          (10 * sMin 0 0 + sMax 0 0) := by
      rw [fpObjective_def, err2_objective_formula]
      simp [hμ₁, hν₁]
    refine ⟨by linarith, fun heq ↦ ?_⟩
    have hLJ_1 : err2Network.flowLJ y 0 0 = 1 := by linarith
    have hsmin_0 : sMin 0 0 = 0 := by linarith
    have hsmax_0 : sMax 0 0 = 0 := by linarith
    have ha1_half : err2Network.flowIL y 1 0 = 1 / 2 := by linarith
    have ha0_half : err2Network.flowIL y 0 0 = 1 / 2 := by linarith
    refine ⟨err2_eq_of_flows (ha0_half.trans err2YOpt_flowIL_0.symm)
        (ha1_half.trans err2YOpt_flowIL_1.symm) (hLJ_1.trans err2YOpt_flowLJ.symm),
      funext fun j ↦ funext fun k ↦ ?_, funext fun j ↦ funext fun k ↦ ?_⟩
    · obtain rfl := Subsingleton.elim j 0; obtain rfl := Subsingleton.elim k 0
      exact hsmin_0
    · obtain rfl := Subsingleton.elim j 0; obtain rfl := Subsingleton.elim k 0
      exact hsmax_0
  exact ⟨hfeas_opt, hfp_opt, fun y sMin sMax h ↦ (hmain y sMin sMax h).1,
    fun y sMin sMax h ↦ (hmain y sMin sMax h).2⟩

/-- Combined summary of Erratum 2 (`alg:PSLP-y`, `section_analysis-arXiv.tex:394–395`):
at `t = 0` (`err2Y0`, `μ₀ = ν₀ = 1`), Algorithm 4 selects `err2SMin1` (`sMin = 1 > 0, sMax = 0`),
after which `alg4VerbatimUpdate` stalls permanently at `err2Y0` (`¬ IsFFeasible err2Y0`), while
`pslpMatchedUpdate` immediately updates `μ₁ = 10` and recovers the unique global optimum `err2YOpt`
with `s = 0`. -/
theorem erratum2_counterexample_and_repair :
    (∀ (ySeq : ℕ → err2Network.Arc → ℝ) (sMinSeq sMaxSeq μSeq νSeq : ℕ → Fin 1 → Fin 1 → ℝ),
      ySeq 0 = err2Y0 → μSeq 0 = err2UnitPenalty → νSeq 0 = err2UnitPenalty →
      (∀ t, err2Network.IsPSLPFeasible (ySeq t) (ySeq (t + 1)) (sMinSeq (t + 1))
          (sMaxSeq (t + 1)) ∧
        IsMaxOn (fun z : (err2Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
            fpObjective err2Network (μSeq t) (νSeq t) z.1 z.2.1 z.2.2)
          {z | err2Network.IsPSLPFeasible (ySeq t) z.1 z.2.1 z.2.2}
          (ySeq (t + 1), sMinSeq (t + 1), sMaxSeq (t + 1)) ∧
        (μSeq (t + 1), νSeq (t + 1)) =
          alg4VerbatimUpdate 10 (sMinSeq (t + 1)) (sMaxSeq (t + 1)) (μSeq t) (νSeq t)) →
      ∀ t, ¬ err2Network.IsFFeasible (ySeq t) ∧ sMinSeq (t + 1) ≠ 0) ∧
    (let μ₁ := (pslpMatchedUpdate 10 err2SMin1 (0 : Fin 1 → Fin 1 → ℝ)
      err2UnitPenalty err2UnitPenalty).1
    let ν₁ := (pslpMatchedUpdate 10 err2SMin1 (0 : Fin 1 → Fin 1 → ℝ)
      err2UnitPenalty err2UnitPenalty).2
    (∀ y sMin sMax, err2Network.IsPSLPFeasible err2Y0 y sMin sMax →
      IsMaxOn (fun z : (err2Network.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
          fpObjective err2Network μ₁ ν₁ z.1 z.2.1 z.2.2)
        {z | err2Network.IsPSLPFeasible err2Y0 z.1 z.2.1 z.2.2} (y, sMin, sMax) →
      y = err2YOpt ∧ sMin = 0 ∧ sMax = 0) ∧
    IsMaxOn err2Network.objective {y | err2Network.IsFFeasible y} err2YOpt) := by
  refine ⟨fun ySeq sMinSeq sMaxSeq μSeq νSeq hy0 hμ0 hν0 hstep t ↦
      ⟨(err2_verbatim_stalls.1 ySeq sMinSeq sMaxSeq μSeq νSeq hy0 hμ0 hν0 hstep t).2.2.2.1,
       (err2_verbatim_stalls.1 ySeq sMinSeq sMaxSeq μSeq νSeq hy0 hμ0 hν0 hstep t).2.2.2.2.2⟩,
    ?_⟩
  let μ₁ := (pslpMatchedUpdate 10 err2SMin1 (0 : Fin 1 → Fin 1 → ℝ)
    err2UnitPenalty err2UnitPenalty).1
  let ν₁ := (pslpMatchedUpdate 10 err2SMin1 (0 : Fin 1 → Fin 1 → ℝ)
    err2UnitPenalty err2UnitPenalty).2
  obtain ⟨_, _, hsub, _, hmaxF, _⟩ := err2_matched_recovers_global_opt
  obtain ⟨hfeas_opt, hfp_opt, _, huniq⟩ :=
    hsub err2Y0 (by simp : 0 < err2Network.poolOutflow err2Y0 0)
  refine ⟨fun y sMin sMax hy hy_max ↦ huniq y sMin sMax hy ?_, hmaxF⟩
  have hmem_opt : (err2YOpt, (0 : Fin 1 → Fin 1 → ℝ), (0 : Fin 1 → Fin 1 → ℝ)) ∈
      {z | err2Network.IsPSLPFeasible err2Y0 z.1 z.2.1 z.2.2} := hfeas_opt
  have h1 : fpObjective err2Network μ₁ ν₁ err2YOpt 0 0 ≤
      fpObjective err2Network μ₁ ν₁ y sMin sMax := hy_max hmem_opt
  rw [hfp_opt] at h1
  have h2 : fpObjective err2Network μ₁ ν₁ y sMin sMax ≤ 7 / 2 :=
    (hsub err2Y0 (by simp : 0 < err2Network.poolOutflow err2Y0 0)).2.2.1 y sMin sMax hy
  exact le_antisymm h2 h1

end Erratum2

end Papers.arxiv_2411_09554
