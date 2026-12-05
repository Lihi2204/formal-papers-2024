module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorit S. Hochbaum, Philipp Baumann, Olivier
   Goldschmidt, Yiqing Zhang, "A Fast and Effective Breakpoints Heuristic Algorithm for the
   Quadratic Knapsack Problem", arXiv:2408.12183v2, https://arxiv.org/abs/2408.12183v2, DOI:
   https://doi.org/10.1016/j.ejor.2024.12.019. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2408_12183.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lagrangian Relaxation, Weak Duality, and the Concave Envelope of QKP

This module develops the Lagrangian relaxation theory, the piecewise-linear concave envelope
$\hat{f}(B)$ of optimal budget values, binary-vector formulation equivalences for `(QKP)` and
`(\lambda-QKP)`, weighted densest-subgraph optimality at the first positive breakpoint, and the
formal Lean counterexamples documenting the two source discrepancies in `arXiv:2408.12183`.

## Main declarations

- **Weak duality and binary bridges**: `Papers.arxiv_2408_12183.qkpObj_le_lagrangianObj`,
  `Papers.arxiv_2408_12183.qkpOptVal_le_lagrangianRelaxation`,
  `Papers.arxiv_2408_12183.qkpOptVal_eq_sSup_binary`,
  `Papers.arxiv_2408_12183.relaxedQKPVal_eq_sSup_binary`,
  `Papers.arxiv_2408_12183.lagrangianRelaxation_eq_sSup_binary`.
- **Statement counterexamples**: `Papers.arxiv_2408_12183.erratum_neg_lambda_weak_duality_fails`
  (disproving unconditional upper bound for $\lambda < 0$) and
  `Papers.arxiv_2408_12183.erratum_eqn1_proper_subset_fails_full`,
  `Papers.arxiv_2408_12183.erratum_eqn1_proper_subset_fails_empty`,
  `Papers.arxiv_2408_12183.erratum_eqn2_proper_subset_fails_full`,
  `Papers.arxiv_2408_12183.erratum_eqn2_eqn4_proper_subset_fails_empty` (disproving strict proper
  nonempty restriction $\emptyset \subset S \subset V$ in equations `(1)`, `(2)`, and `(4)`).
- **Concave envelope and Lagrangian dual**: `Papers.arxiv_2408_12183.firstBreakpointSlope`,
  `concaveEnvelope`, `concaveEnvelope_eq_sInf_affine_upper`,
  `exists_lagrangianDual_min`, `qkpOptVal_le_concaveEnvelope`,
  `Papers.arxiv_2408_12183.concaveEnvelope_zero`, `Papers.arxiv_2408_12183.concaveEnvelope_mono`,
  `concaveOn_concaveEnvelope`, `continuousOn_concaveEnvelope`.
- **Breakpoints, segments, and densest subgraph**: `IsRelaxedQKPOpt.isQKPOptimal`,
  `Papers.arxiv_2408_12183.IsRelaxedQKPOpt.qkpOptVal_eq_concaveEnvelope`,
  `Papers.arxiv_2408_12183.concaveEnvelope_eq_on_segment`,
  `Papers.arxiv_2408_12183.exists_concaveEnvelope_bracket_or_full`,
  `Papers.arxiv_2408_12183.costSum_le_of_isRelaxedQKPOpt`,
  `Papers.arxiv_2408_12183.isRelaxedQKPOpt_empty_iff`,
  `Papers.arxiv_2408_12183.exists_densest_at_firstBreakpointSlope`.

## Source correspondence

Corresponds to Section 1 (`(QKP)`, $L_B(\lambda)$), Section 3 (`\label{eqn:QKP}`,
`\label{eqn:lambda-QKP}`), and Section 4 (`\label{sec:Lagrange-envelope}`) of
Hochbaum–Baumann–Goldschmidt–Zhang (`arXiv:2408.12183`).
-/

@[expose] public section

namespace Papers.arxiv_2408_12183

open Finset

/-! ### Weak duality and binary QKP equivalences -/

section WeakDuality

variable {V : Type*}

/-- Pointwise Lagrangian weak duality: for `0 ≤ lam` and any `B`-feasible subset `S`,
`qkpObj inst S ≤ lagrangianObj inst B lam S`. -/
theorem qkpObj_le_lagrangianObj (inst : QKPInstance V) {B lam : ℝ} (hlam : 0 ≤ lam)
    {S : Finset V} (hS : IsQKPFeasible inst B S) :
    qkpObj inst S ≤ lagrangianObj inst B lam S := by
  rw [lagrangianObj_def]
  exact le_add_of_nonneg_right (mul_nonneg hlam (sub_nonneg.mpr hS))

/-- Weak duality for nonnegative multipliers: whenever `0 ≤ B` and `0 ≤ lam`,
`qkpOptVal inst B ≤ lagrangianRelaxation inst B lam`. -/
theorem qkpOptVal_le_lagrangianRelaxation [Finite V] (inst : QKPInstance V) {B lam : ℝ}
    (hB : 0 ≤ B) (hlam : 0 ≤ lam) :
    qkpOptVal inst B ≤ lagrangianRelaxation inst B lam :=
  qkpOptVal_le_of_forall inst hB fun S hS ↦
    (qkpObj_le_lagrangianObj inst hlam hS).trans
      (lagrangianObj_le_lagrangianRelaxation inst B lam S)

/-- Equivalence of `qkpOptVal` with the binary-variable `(QKP)` formulation `(x_i ∈ {0, 1})`. -/
theorem qkpOptVal_eq_sSup_binary [Fintype V] (inst : QKPInstance V) (B : ℝ) :
    qkpOptVal inst B =
      sSup (qkpBinaryObj inst ''
        {x : V → ℝ | IsBinaryVec x ∧ (∑ i : V, inst.cost i * x i) ≤ B}) := by
  classical
  have himg : qkpBinaryObj inst ''
      {x : V → ℝ | IsBinaryVec x ∧ (∑ i : V, inst.cost i * x i) ≤ B} =
      qkpObj inst '' {S : Finset V | IsQKPFeasible inst B S} := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hcost⟩, rfl⟩
      refine ⟨supportFinset x, ?_, (qkpBinaryObj_of_isBinaryVec inst hx).symm⟩
      rw [Set.mem_ofPred_eq, isQKPFeasible_iff, ← sum_cost_mul_of_isBinaryVec inst hx]
      exact hcost
    · rintro ⟨S, hS, rfl⟩
      refine ⟨indicatorVec S, ⟨isBinaryVec_indicatorVec S, ?_⟩, qkpBinaryObj_indicatorVec inst S⟩
      rw [sum_cost_mul_indicatorVec]
      exact hS
  rw [qkpOptVal_def, himg]

/-- Equivalence of `relaxedQKPVal` with the binary-variable `(\lambda-QKP)` formulation. -/
theorem relaxedQKPVal_eq_sSup_binary [Fintype V] (inst : QKPInstance V) (lam : ℝ) :
    relaxedQKPVal inst lam =
      sSup ((fun x : V → ℝ ↦ qkpBinaryObj inst x - lam * ∑ i : V, inst.cost i * x i) ''
        {x : V → ℝ | IsBinaryVec x}) := by
  classical
  have himg : (fun x : V → ℝ ↦ qkpBinaryObj inst x - lam * ∑ i : V, inst.cost i * x i) ''
      {x : V → ℝ | IsBinaryVec x} = Set.range (relaxedQKPObj inst lam) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨supportFinset x, ?_⟩
      dsimp only
      rw [relaxedQKPObj_def, qkpBinaryObj_of_isBinaryVec inst hx,
        sum_cost_mul_of_isBinaryVec inst hx]
    · rintro ⟨S, rfl⟩
      refine ⟨indicatorVec S, isBinaryVec_indicatorVec S, ?_⟩
      dsimp only
      rw [relaxedQKPObj_def, qkpBinaryObj_indicatorVec, sum_cost_mul_indicatorVec]
  rw [relaxedQKPVal_def, himg]

/-- Equivalence of `lagrangianRelaxation inst B lam` with the binary-variable Lagrangian
formulation `L_B(\lambda)`. -/
theorem lagrangianRelaxation_eq_sSup_binary [Fintype V] (inst : QKPInstance V) (B lam : ℝ) :
    lagrangianRelaxation inst B lam =
      sSup ((fun x : V → ℝ ↦
        qkpBinaryObj inst x + lam * (B - ∑ i : V, inst.cost i * x i)) ''
        {x : V → ℝ | IsBinaryVec x}) := by
  classical
  have himg : (fun x : V → ℝ ↦
      qkpBinaryObj inst x + lam * (B - ∑ i : V, inst.cost i * x i)) ''
      {x : V → ℝ | IsBinaryVec x} = Set.range (lagrangianObj inst B lam) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨supportFinset x, ?_⟩
      dsimp only
      rw [lagrangianObj_def, qkpBinaryObj_of_isBinaryVec inst hx,
        sum_cost_mul_of_isBinaryVec inst hx]
    · rintro ⟨S, rfl⟩
      refine ⟨indicatorVec S, isBinaryVec_indicatorVec S, ?_⟩
      dsimp only
      rw [lagrangianObj_def, qkpBinaryObj_indicatorVec, sum_cost_mul_indicatorVec]
  rw [lagrangianRelaxation_def, himg]

end WeakDuality

/-! ### Source discrepancies formal counterexamples on `erratumWitnessInst` -/

section SourceErrata

private lemma erratumWitnessInst_qkpObj_univ :
    qkpObj erratumWitnessInst Finset.univ = 6 :=
  erratumWitnessInst_sanity.2

private lemma erratumWitnessInst_qkpObj_card_le_two {S : Finset (Fin 3)} (hcard : S.card ≤ 2) :
    qkpObj erratumWitnessInst S ≤ 3 := by
  have h1 : ∀ S : Finset (Fin 3), S.card = 0 → qkpObj erratumWitnessInst S = 0 := fun S h0 ↦ by
    rw [Finset.card_eq_zero.mp h0, qkpObj_empty]
  have h2 : ∀ i : Fin 3, qkpObj erratumWitnessInst {i} = 1 := fun i ↦ by
    rw [qkpObj_def, pairUtilSum_singleton_self, zero_add, diagUtilSum_def, sum_singleton,
      erratumWitnessInst_diagUtil]
  have h3 : ∀ i j : Fin 3, i ≠ j → qkpObj erratumWitnessInst {i, j} = 3 := by
    intro i j hij
    classical
    rw [qkpObj_def, pairUtilSum_eq_sum, diagUtilSum_def, sum_pair hij, sum_pair hij]
    simp_rw [sum_pair hij]
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (simp; norm_num)
  rcases Nat.lt_or_eq_of_le hcard with hlt | h2eq
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h0 | h1eq
    · rw [h1 S (Nat.lt_one_iff.mp h0)]; norm_num
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1eq
      rw [h2 i]; norm_num
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2eq
    rw [h3 i j hij]

private lemma erratumWitnessInst_qkpOptVal_five :
    qkpOptVal erratumWitnessInst 5 = 6 := by
  refine le_antisymm ?_ ?_
  · refine qkpOptVal_le_of_forall erratumWitnessInst (by norm_num) fun S _ ↦ ?_
    by_cases hfull : S = Finset.univ
    · rw [hfull, erratumWitnessInst_qkpObj_univ]
    · have hcard : S.card < 3 := by
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hfull)
        simpa using this
      exact (erratumWitnessInst_qkpObj_card_le_two (Nat.lt_succ_iff.mp hcard)).trans (by norm_num)
  · rw [← erratumWitnessInst_qkpObj_univ]
    refine qkpObj_le_qkpOptVal erratumWitnessInst ?_
    rw [isQKPFeasible_def, erratumWitnessInst_sanity.1]
    simp; norm_num

/-- Counterexample showing that Lagrangian weak duality fails for negative multipliers: for
`λ = -1 < 0` and budget `B = 5`, `lagrangianRelaxation erratumWitnessInst 5 (-1) = 4 < 6 =
qkpOptVal erratumWitnessInst 5`. -/
theorem erratum_neg_lambda_weak_duality_fails :
    lagrangianRelaxation erratumWitnessInst 5 (-1) = 4 ∧
      qkpOptVal erratumWitnessInst 5 = 6 ∧
      lagrangianRelaxation erratumWitnessInst 5 (-1) < qkpOptVal erratumWitnessInst 5 := by
  have hL : lagrangianRelaxation erratumWitnessInst 5 (-1) = 4 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨4, Finset.univ, ?_⟩ ?_
      · rw [lagrangianObj_def, erratumWitnessInst_qkpObj_univ, erratumWitnessInst_sanity.1]
        simp; norm_num
      · rintro _ ⟨S, rfl⟩
        rw [lagrangianObj_def, erratumWitnessInst_sanity.1]
        by_cases hfull : S = Finset.univ
        · rw [hfull, erratumWitnessInst_qkpObj_univ]
          simp; norm_num
        · have hcard : S.card ≤ 2 := by
            have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hfull)
            have h3 : S.card < 3 := by simpa using this
            omega
          have hobj := erratumWitnessInst_qkpObj_card_le_two hcard
          have hsc : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard
          linarith
    · have huniv := lagrangianObj_le_lagrangianRelaxation erratumWitnessInst 5 (-1) Finset.univ
      rw [lagrangianObj_def, erratumWitnessInst_qkpObj_univ, erratumWitnessInst_sanity.1] at huniv
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at huniv
      linarith
  refine ⟨hL, erratumWitnessInst_qkpOptVal_five, ?_⟩
  rw [hL, erratumWitnessInst_qkpOptVal_five]
  norm_num

/-- Counterexample at budget `B = 5` on `erratumWitnessInst`: every proper nonempty subset `S`
satisfies `qkpObj S ≤ 3`, strictly below the true feasible optimum `V = Finset.univ`
(`qkpObj V = 6`). -/
theorem erratum_eqn1_proper_subset_fails_full :
    IsQKPFeasible erratumWitnessInst 5 Finset.univ ∧
      qkpObj erratumWitnessInst Finset.univ = 6 ∧
      ∀ S : Finset (Fin 3), S.Nonempty → S ≠ Finset.univ →
        qkpObj erratumWitnessInst S ≤ 3 := by
  refine ⟨?_, erratumWitnessInst_qkpObj_univ, fun S _ hne ↦ ?_⟩
  · rw [isQKPFeasible_def, erratumWitnessInst_sanity.1]
    simp; norm_num
  · have hlt : S.card < 3 := by simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
    exact erratumWitnessInst_qkpObj_card_le_two (Nat.lt_succ_iff.mp hlt)

/-- Counterexample at budget `B = 1 / 2` on `erratumWitnessInst`: `∅` is feasible
(`qkpObj ∅ = 0`), whereas no proper nonempty subset `S` is feasible. -/
theorem erratum_eqn1_proper_subset_fails_empty :
    IsQKPFeasible erratumWitnessInst (1 / 2) ∅ ∧
      qkpObj erratumWitnessInst ∅ = 0 ∧
      ∀ S : Finset (Fin 3), S.Nonempty → ¬IsQKPFeasible erratumWitnessInst (1 / 2) S := by
  refine ⟨isQKPFeasible_empty (by norm_num), qkpObj_empty _, fun S hne hfeas ↦ ?_⟩
  rw [isQKPFeasible_def, erratumWitnessInst_sanity.1] at hfeas
  have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hne.card_pos
  linarith

/-- Counterexample at `λ = 0` on `erratumWitnessInst`: every proper nonempty subset has
`relaxedQKPObj 0 S ≤ 3 < 6`, failing to attain the true optimum `V = Finset.univ`. -/
theorem erratum_eqn2_proper_subset_fails_full :
    relaxedQKPObj erratumWitnessInst 0 Finset.univ = 6 ∧
      ∀ S : Finset (Fin 3), S.Nonempty → S ≠ Finset.univ →
        relaxedQKPObj erratumWitnessInst 0 S ≤ 3 := by
  refine ⟨?_, fun S hne hne_u ↦ ?_⟩
  · rw [relaxedQKPObj_def, zero_mul, sub_zero, erratumWitnessInst_qkpObj_univ]
  · rw [relaxedQKPObj_def, zero_mul, sub_zero]
    exact erratum_eqn1_proper_subset_fails_full.2.2 S hne hne_u

/-- Counterexample at `λ = 10` on `erratumWitnessInst`: `∅` attains `0`, whereas every nonempty
subset has `relaxedQKPObj 10 S ≤ -7` (equivalently `∑ i ∈ S, nodeExcessWeight ... - C(S, Sᶜ) ≤
-7`). -/
theorem erratum_eqn2_eqn4_proper_subset_fails_empty :
    relaxedQKPObj erratumWitnessInst 10 ∅ = 0 ∧
      ∀ S : Finset (Fin 3), S.Nonempty →
        relaxedQKPObj erratumWitnessInst 10 S ≤ -7 := by
  refine ⟨relaxedQKPObj_empty _ _, fun S hne ↦ ?_⟩
  rw [relaxedQKPObj_def, erratumWitnessInst_sanity.1]
  have hle6 : qkpObj erratumWitnessInst S ≤ 6 := by
    by_cases hfull : S = Finset.univ
    · rw [hfull, erratumWitnessInst_qkpObj_univ]
    · have hlt : S.card < 3 := by
        simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hfull)
      exact (erratumWitnessInst_qkpObj_card_le_two (Nat.lt_succ_iff.mp hlt)).trans (by norm_num)
  have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hne.card_pos
  by_cases h3 : S.card = 3
  · have h3r : (S.card : ℝ) = 3 := by exact_mod_cast h3
    linarith
  · have h2 : S.card ≤ 2 := by
      have : S.card ≤ 3 := by simpa using S.card_le_univ
      omega
    have hobj3 := erratumWitnessInst_qkpObj_card_le_two h2
    linarith

end SourceErrata

/-! ### Lagrangian cutoff, concave envelope, and geometric upper-line duality -/

section ConcaveEnvelope

variable {V : Type*}

/-- First positive breakpoint slope (and uniform cutoff) `λ₁ = max 0 (max_{q(S)>0} qkpObj S/q(S))`
governing the densest subgraph ratio and above which positive-cost sets have nonpositive `λ`-QKP
objective. -/
noncomputable def firstBreakpointSlope [Finite V] (inst : QKPInstance V) : ℝ :=
  let _ : Fintype V := Fintype.ofFinite V
  max 0 (Finset.univ.sup' ⟨∅, mem_univ _⟩ fun S ↦
    if 0 < costSum inst S then qkpObj inst S / costSum inst S else 0)

lemma firstBreakpointSlope_def [Finite V] (inst : QKPInstance V) :
    firstBreakpointSlope inst =
      let _ : Fintype V := Fintype.ofFinite V
      max 0 (Finset.univ.sup' ⟨∅, mem_univ _⟩ fun S ↦
        if 0 < costSum inst S then qkpObj inst S / costSum inst S else 0) := rfl

lemma firstBreakpointSlope_nonneg [Finite V] (inst : QKPInstance V) :
    0 ≤ firstBreakpointSlope inst :=
  le_max_left _ _

lemma firstBreakpointSlope_ge_div [Finite V] (inst : QKPInstance V) {S : Finset V}
    (hS : 0 < costSum inst S) :
    qkpObj inst S / costSum inst S ≤ firstBreakpointSlope inst := by
  let _ : Fintype V := Fintype.ofFinite V
  refine le_trans ?_ (le_max_right _ _)
  have hle : (if 0 < costSum inst S then qkpObj inst S / costSum inst S else 0) ≤
      Finset.univ.sup' ⟨∅, mem_univ _⟩ fun T ↦
        if 0 < costSum inst T then qkpObj inst T / costSum inst T else 0 :=
    Finset.le_sup' (f := fun T ↦
      if 0 < costSum inst T then qkpObj inst T / costSum inst T else 0) (mem_univ S)
  simpa [hS] using hle

/-- Above `firstBreakpointSlope inst`, every positive-cost subset has nonpositive `λ`-QKP
objective, so `relaxedQKPVal inst lam = qkpOptVal inst 0`. -/
theorem relaxedQKPVal_eq_qkpOptVal_zero_of_ge [Finite V] (inst : QKPInstance V) {lam : ℝ}
    (hlam : firstBreakpointSlope inst ≤ lam) :
    relaxedQKPVal inst lam = qkpOptVal inst 0 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, ∅, relaxedQKPObj_empty inst lam⟩ ?_
    rintro _ ⟨S, rfl⟩
    have h0 : 0 ≤ costSum inst S := costSum_nonneg inst S
    rcases eq_or_lt_of_le h0 with hzero | hpos
    · have hfeas : IsQKPFeasible inst 0 S := by rw [isQKPFeasible_def, ← hzero]
      rw [relaxedQKPObj_def, ← hzero, mul_zero, sub_zero]
      exact qkpObj_le_qkpOptVal inst hfeas
    · have hdiv : qkpObj inst S / costSum inst S ≤ lam :=
        (firstBreakpointSlope_ge_div inst hpos).trans hlam
      have hnonpos : relaxedQKPObj inst lam S ≤ 0 := by
        rw [relaxedQKPObj_def]
        exact sub_nonpos.mpr ((div_le_iff₀ hpos).mp hdiv)
      exact hnonpos.trans (qkpOptVal_nonneg inst le_rfl)
  · obtain ⟨S₀, hS₀⟩ := exists_isQKPOptimal inst (B := 0) le_rfl
    have hc0 : costSum inst S₀ = 0 :=
      le_antisymm hS₀.1 (costSum_nonneg inst S₀)
    have hval := hS₀.qkpObj_eq_qkpOptVal
    have hrel : relaxedQKPObj inst lam S₀ = qkpObj inst S₀ := by
      rw [relaxedQKPObj_def, hc0, mul_zero, sub_zero]
    rw [← hval, ← hrel]
    exact relaxedQKPObj_le_relaxedQKPVal inst lam S₀

/-- Above `firstBreakpointSlope inst`,
`lagrangianRelaxation inst B lam = qkpOptVal inst 0 + lam * B`. -/
theorem lagrangianRelaxation_eq_of_ge [Finite V] (inst : QKPInstance V) (B : ℝ) {lam : ℝ}
    (hlam : firstBreakpointSlope inst ≤ lam) :
    lagrangianRelaxation inst B lam = qkpOptVal inst 0 + lam * B := by
  rw [lagrangianRelaxation_eq_relaxedQKPVal_add, relaxedQKPVal_eq_qkpOptVal_zero_of_ge inst hlam]

/-- Uniform Lipschitz bound on `lam ↦ lagrangianRelaxation inst B lam`. -/
theorem abs_lagrangianRelaxation_sub_le [Finite V] (inst : QKPInstance V) (B lam₁ lam₂ : ℝ) :
    |lagrangianRelaxation inst B lam₁ - lagrangianRelaxation inst B lam₂| ≤
      let _ : Fintype V := Fintype.ofFinite V
      (|B| + costSum inst Finset.univ) * |lam₁ - lam₂| := by
  let _ : Fintype V := Fintype.ofFinite V
  have hhalf : ∀ a b : ℝ,
      lagrangianRelaxation inst B a - lagrangianRelaxation inst B b ≤
        (|B| + costSum inst Finset.univ) * |a - b| := by
    intro a b
    obtain ⟨S, hS⟩ := exists_isRelaxedQKPOpt inst a
    have hSa : lagrangianRelaxation inst B a = lagrangianObj inst B a S := by
      rw [lagrangianRelaxation_eq_relaxedQKPVal_add, ← hS.relaxedQKPObj_eq_relaxedQKPVal,
        lagrangianObj_eq_relaxedQKPObj_add]
    have hSb := lagrangianObj_le_lagrangianRelaxation inst B b S
    have hsub : lagrangianRelaxation inst B a - lagrangianRelaxation inst B b ≤
        (a - b) * (B - costSum inst S) := by
      have : lagrangianObj inst B a S - lagrangianObj inst B b S =
          (a - b) * (B - costSum inst S) := by
        simp only [lagrangianObj_def]
        ring
      linarith
    have hcost_le : costSum inst S ≤ costSum inst Finset.univ :=
      costSum_mono inst (Finset.subset_univ S)
    have hBsub : |B - costSum inst S| ≤ |B| + costSum inst Finset.univ := by
      calc |B - costSum inst S| ≤ |B| + |costSum inst S| := abs_sub B (costSum inst S)
        _ = |B| + costSum inst S := by rw [abs_of_nonneg (costSum_nonneg inst S)]
        _ ≤ |B| + costSum inst Finset.univ := by linarith
    calc lagrangianRelaxation inst B a - lagrangianRelaxation inst B b
        ≤ (a - b) * (B - costSum inst S) := hsub
      _ ≤ |(a - b) * (B - costSum inst S)| := le_abs_self _
      _ = |a - b| * |B - costSum inst S| := abs_mul _ _
      _ = |B - costSum inst S| * |a - b| := mul_comm _ _
      _ ≤ (|B| + costSum inst Finset.univ) * |a - b| :=
          mul_le_mul_of_nonneg_right hBsub (abs_nonneg _)
  refine abs_sub_le_iff.mpr ⟨hhalf lam₁ lam₂, ?_⟩
  rw [abs_sub_comm]
  exact hhalf lam₂ lam₁

/-- Continuity of `lam ↦ lagrangianRelaxation inst B lam` for every fixed budget `B`. -/
theorem continuous_lagrangianRelaxation [Finite V] (inst : QKPInstance V) (B : ℝ) :
    Continuous (fun lam ↦ lagrangianRelaxation inst B lam) := by
  let _ : Fintype V := Fintype.ofFinite V
  let M : ℝ := |B| + costSum inst Finset.univ + 1
  have hMpos : 0 < M := by linarith [abs_nonneg B, costSum_nonneg inst Finset.univ]
  rw [Metric.continuous_iff]
  intro lam eps heps
  refine ⟨eps / M, div_pos heps hMpos, fun lam' hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hlip := abs_lagrangianRelaxation_sub_le inst B lam' lam
  calc |lagrangianRelaxation inst B lam' - lagrangianRelaxation inst B lam|
      ≤ (|B| + costSum inst Finset.univ) * |lam' - lam| := hlip
    _ ≤ M * |lam' - lam| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        linarith
    _ < M * (eps / M) := mul_lt_mul_of_pos_left hdist hMpos
    _ = eps := mul_div_cancel₀ eps hMpos.ne'

/-- Concave envelope value `\hat{f}(B) = \inf_{\lambda \ge 0} L_B(\lambda)` of QKP at budget
`B`. -/
noncomputable def concaveEnvelope (inst : QKPInstance V) (B : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ lam : ℝ, 0 ≤ lam ∧ y = lagrangianRelaxation inst B lam}

lemma concaveEnvelope_def (inst : QKPInstance V) (B : ℝ) :
    concaveEnvelope inst B =
      sInf {y : ℝ | ∃ lam : ℝ, 0 ≤ lam ∧ y = lagrangianRelaxation inst B lam} :=
  rfl

/-- Every nonnegative multiplier gives an upper bound on `concaveEnvelope inst B`. -/
theorem concaveEnvelope_le_lagrangianRelaxation [Finite V] (inst : QKPInstance V) {B lam : ℝ}
    (hB : 0 ≤ B) (hlam : 0 ≤ lam) :
    concaveEnvelope inst B ≤ lagrangianRelaxation inst B lam := by
  rw [concaveEnvelope_def]
  refine csInf_le ⟨0, ?_⟩ ⟨lam, hlam, rfl⟩
  rintro _ ⟨mu, hmu, rfl⟩
  exact (qkpOptVal_nonneg inst hB).trans (qkpOptVal_le_lagrangianRelaxation inst hB hmu)

/-- For every nonnegative budget `B`, `qkpOptVal inst B ≤ concaveEnvelope inst B`. -/
theorem qkpOptVal_le_concaveEnvelope [Finite V] (inst : QKPInstance V) {B : ℝ} (hB : 0 ≤ B) :
    qkpOptVal inst B ≤ concaveEnvelope inst B := by
  rw [concaveEnvelope_def]
  refine le_csInf ⟨lagrangianRelaxation inst B 0, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact qkpOptVal_le_lagrangianRelaxation inst hB hlam

/-- Lower bound on `concaveEnvelope` from any uniform lower bound on `L_B(λ)` over `0 ≤ λ`. -/
theorem le_concaveEnvelope_of_forall (inst : QKPInstance V) {B m : ℝ}
    (hm : ∀ lam : ℝ, 0 ≤ lam → m ≤ lagrangianRelaxation inst B lam) :
    m ≤ concaveEnvelope inst B := by
  rw [concaveEnvelope_def]
  refine le_csInf ⟨lagrangianRelaxation inst B 0, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact hm lam hlam

/-- For every `B ≥ 0`, the Lagrangian dual infimum defining `concaveEnvelope inst B` is attained at
some multiplier `lam ∈ [0, firstBreakpointSlope inst]`. -/
theorem exists_lagrangianDual_min [Finite V] (inst : QKPInstance V) {B : ℝ} (hB : 0 ≤ B) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ firstBreakpointSlope inst ∧
      lagrangianRelaxation inst B lam = concaveEnvelope inst B := by
  obtain ⟨lam, hmem, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (firstBreakpointSlope_nonneg inst))
    (continuous_lagrangianRelaxation inst B).continuousOn
  refine ⟨lam, hmem.1, hmem.2,
    le_antisymm ?_ (concaveEnvelope_le_lagrangianRelaxation inst hB hmem.1)⟩
  refine le_concaveEnvelope_of_forall inst fun mu hmu ↦ ?_
  by_cases hcut : mu ≤ firstBreakpointSlope inst
  · exact hmin ⟨hmu, hcut⟩
  · have hcut' : firstBreakpointSlope inst ≤ mu := le_of_not_ge hcut
    calc lagrangianRelaxation inst B lam
        ≤ lagrangianRelaxation inst B (firstBreakpointSlope inst) :=
          hmin ⟨firstBreakpointSlope_nonneg inst, le_rfl⟩
      _ = qkpOptVal inst 0 + firstBreakpointSlope inst * B :=
          lagrangianRelaxation_eq_of_ge inst B le_rfl
      _ ≤ qkpOptVal inst 0 + mu * B := by
          nlinarith
      _ = lagrangianRelaxation inst B mu :=
          (lagrangianRelaxation_eq_of_ge inst B hcut').symm

/-- Geometric upper-envelope characterization: for every `B ≥ 0`, `concaveEnvelope inst B` equals
the pointwise infimum of all affine functions `b ↦ α + lam * b` that majorize `qkpOptVal inst b`
for all `b ≥ 0`. -/
theorem concaveEnvelope_eq_sInf_affine_upper [Finite V] (inst : QKPInstance V) {B : ℝ}
    (hB : 0 ≤ B) :
    concaveEnvelope inst B =
      sInf {y : ℝ | ∃ α lam : ℝ,
        (∀ b : ℝ, 0 ≤ b → qkpOptVal inst b ≤ α + lam * b) ∧ y = α + lam * B} := by
  have hne : {y : ℝ | ∃ α lam : ℝ,
      (∀ b : ℝ, 0 ≤ b → qkpOptVal inst b ≤ α + lam * b) ∧ y = α + lam * B}.Nonempty :=
    ⟨lagrangianRelaxation inst B 0, relaxedQKPVal inst 0, 0,
      fun b hb ↦ by simpa [lagrangianRelaxation_eq_relaxedQKPVal_add] using
        qkpOptVal_le_lagrangianRelaxation inst hb le_rfl,
      by simp [lagrangianRelaxation_eq_relaxedQKPVal_add]⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hne ?_
    rintro _ ⟨α, lam, hmaj, rfl⟩
    have hlam : 0 ≤ lam := by
      by_contra hlt
      have hneg : lam < 0 := lt_of_not_ge hlt
      have hneg_pos : 0 < -lam := neg_pos.mpr hneg
      let b0 : ℝ := max 1 ((α + 1) / (-lam))
      have hb0 : 0 ≤ b0 := le_trans zero_le_one (le_max_left _ _)
      have hge : (α + 1) / (-lam) ≤ b0 := le_max_right _ _
      have hmul : α + 1 ≤ b0 * (-lam) := (div_le_iff₀ hneg_pos).mp hge
      have hbad := (qkpOptVal_nonneg inst hb0).trans (hmaj b0 hb0)
      linarith
    have hrel_le : relaxedQKPVal inst lam ≤ α := by
      refine csSup_le ⟨0, ∅, relaxedQKPObj_empty inst lam⟩ ?_
      rintro _ ⟨S, rfl⟩
      have hcost := costSum_nonneg inst S
      have hfeas : IsQKPFeasible inst (costSum inst S) S := by rw [isQKPFeasible_def]
      have hle := (qkpObj_le_qkpOptVal inst hfeas).trans (hmaj (costSum inst S) hcost)
      rw [relaxedQKPObj_def]
      linarith
    calc concaveEnvelope inst B
        ≤ lagrangianRelaxation inst B lam := concaveEnvelope_le_lagrangianRelaxation inst hB hlam
      _ = relaxedQKPVal inst lam + lam * B := lagrangianRelaxation_eq_relaxedQKPVal_add inst B lam
      _ ≤ α + lam * B := by linarith
  · obtain ⟨lam, hlam, _, hmin⟩ := exists_lagrangianDual_min inst hB
    rw [← hmin, lagrangianRelaxation_eq_relaxedQKPVal_add]
    refine csInf_le ⟨qkpOptVal inst B, fun _ ⟨α, mu, hmaj, heq⟩ ↦ heq ▸ hmaj B hB⟩ ?_
    refine ⟨relaxedQKPVal inst lam, lam, fun b hb ↦ ?_, rfl⟩
    simpa [lagrangianRelaxation_eq_relaxedQKPVal_add] using
      qkpOptVal_le_lagrangianRelaxation inst hb hlam

/-- Exactness of the concave envelope at zero budget:
`concaveEnvelope inst 0 = qkpOptVal inst 0`. -/
theorem concaveEnvelope_zero [Finite V] (inst : QKPInstance V) :
    concaveEnvelope inst 0 = qkpOptVal inst 0 := by
  refine le_antisymm ?_ (qkpOptVal_le_concaveEnvelope inst le_rfl)
  calc concaveEnvelope inst 0
      ≤ lagrangianRelaxation inst 0 (firstBreakpointSlope inst) :=
        concaveEnvelope_le_lagrangianRelaxation inst le_rfl (firstBreakpointSlope_nonneg inst)
    _ = qkpOptVal inst 0 := by
        rw [lagrangianRelaxation_eq_of_ge inst 0 le_rfl, mul_zero, add_zero]

/-- Nonnegativity of `concaveEnvelope inst B` for every `0 ≤ B`. -/
theorem concaveEnvelope_nonneg [Finite V] (inst : QKPInstance V) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ concaveEnvelope inst B :=
  (qkpOptVal_nonneg inst hB).trans (qkpOptVal_le_concaveEnvelope inst hB)

/-- Monotonicity of `concaveEnvelope inst` in nonnegative budgets `B₁ ≤ B₂`. -/
theorem concaveEnvelope_mono [Finite V] (inst : QKPInstance V) {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁)
    (hle : B₁ ≤ B₂) :
    concaveEnvelope inst B₁ ≤ concaveEnvelope inst B₂ := by
  obtain ⟨lam, hlam, _, hmin⟩ := exists_lagrangianDual_min inst (hB₁.trans hle)
  rw [← hmin]
  calc concaveEnvelope inst B₁
      ≤ lagrangianRelaxation inst B₁ lam := concaveEnvelope_le_lagrangianRelaxation inst hB₁ hlam
    _ = relaxedQKPVal inst lam + lam * B₁ := lagrangianRelaxation_eq_relaxedQKPVal_add inst B₁ lam
    _ ≤ relaxedQKPVal inst lam + lam * B₂ := by nlinarith
    _ = lagrangianRelaxation inst B₂ lam :=
        (lagrangianRelaxation_eq_relaxedQKPVal_add inst B₂ lam).symm

/-- Concavity of `concaveEnvelope inst` on `[0, ∞)`. -/
theorem concaveOn_concaveEnvelope [Finite V] (inst : QKPInstance V) :
    ConcaveOn ℝ (Set.Ici 0) (concaveEnvelope inst) := by
  refine ⟨convex_Ici 0, fun B₁ hB₁ B₂ hB₂ a b ha hb hab ↦ ?_⟩
  have hB : 0 ≤ a * B₁ + b * B₂ := add_nonneg (mul_nonneg ha hB₁) (mul_nonneg hb hB₂)
  obtain ⟨lam, hlam, _, hmin⟩ := exists_lagrangianDual_min inst hB
  rw [lagrangianRelaxation_eq_relaxedQKPVal_add] at hmin
  have h1 := concaveEnvelope_le_lagrangianRelaxation inst hB₁ hlam
  have h2 := concaveEnvelope_le_lagrangianRelaxation inst hB₂ hlam
  rw [lagrangianRelaxation_eq_relaxedQKPVal_add] at h1 h2
  calc a • concaveEnvelope inst B₁ + b • concaveEnvelope inst B₂
      = a * concaveEnvelope inst B₁ + b * concaveEnvelope inst B₂ := by simp [smul_eq_mul]
    _ ≤ a * (relaxedQKPVal inst lam + lam * B₁) +
          b * (relaxedQKPVal inst lam + lam * B₂) := by
        exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = (a + b) * relaxedQKPVal inst lam + lam * (a * B₁ + b * B₂) := by ring
    _ = relaxedQKPVal inst lam + lam * (a * B₁ + b * B₂) := by rw [hab, one_mul]
    _ = concaveEnvelope inst (a • B₁ + b • B₂) := by simpa [smul_eq_mul] using hmin

/-- Uniform Lipschitz continuity bound on `concaveEnvelope inst` over `[0, ∞)`. -/
theorem abs_concaveEnvelope_sub_le [Finite V] (inst : QKPInstance V) {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁)
    (hB₂ : 0 ≤ B₂) :
    |concaveEnvelope inst B₁ - concaveEnvelope inst B₂| ≤
      firstBreakpointSlope inst * |B₁ - B₂| := by
  have hhalf : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      concaveEnvelope inst x - concaveEnvelope inst y ≤
        firstBreakpointSlope inst * |x - y| := by
    intro x y hx hy
    obtain ⟨lam, hlam0, hlam_le, hmin⟩ := exists_lagrangianDual_min inst hy
    rw [lagrangianRelaxation_eq_relaxedQKPVal_add] at hmin
    have hux := concaveEnvelope_le_lagrangianRelaxation inst hx hlam0
    rw [lagrangianRelaxation_eq_relaxedQKPVal_add] at hux
    have hstep : concaveEnvelope inst x - concaveEnvelope inst y ≤ lam * (x - y) := by linarith
    have hmul : lam * (x - y) ≤ lam * |x - y| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hlam0
    exact hstep.trans (hmul.trans (mul_le_mul_of_nonneg_right hlam_le (abs_nonneg _)))
  refine abs_sub_le_iff.mpr ⟨hhalf B₁ B₂ hB₁ hB₂, ?_⟩
  rw [abs_sub_comm]
  exact hhalf B₂ B₁ hB₂ hB₁

/-- Continuity of `concaveEnvelope inst` on `[0, ∞)`. -/
theorem continuousOn_concaveEnvelope [Finite V] (inst : QKPInstance V) :
    ContinuousOn (concaveEnvelope inst) (Set.Ici 0) := by
  let M : ℝ := firstBreakpointSlope inst + 1
  have hMpos : 0 < M := by linarith [firstBreakpointSlope_nonneg inst]
  rw [Metric.continuousOn_iff]
  intro B hB eps heps
  refine ⟨eps / M, div_pos heps hMpos, fun B' hB' hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |concaveEnvelope inst B' - concaveEnvelope inst B|
      ≤ firstBreakpointSlope inst * |B' - B| := abs_concaveEnvelope_sub_le inst hB' hB
    _ ≤ M * |B' - B| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < M * (eps / M) := mul_lt_mul_of_pos_left hdist hMpos
    _ = eps := mul_div_cancel₀ eps hMpos.ne'

end ConcaveEnvelope

/-! ### Breakpoint optimality, affine segments, slope monotonicity, and densest subgraph -/

section BreakpointsAndDensestSubgraph

variable {V : Type*}

/-- Breakpoint QKP-optimality: for any nonnegative multiplier `0 ≤ lam`, every `λ`-QKP maximizer
`S` is an optimal QKP solution at budget `costSum inst S`. -/
theorem IsRelaxedQKPOpt.isQKPOptimal (inst : QKPInstance V) {lam : ℝ} (hlam : 0 ≤ lam)
    {S : Finset V} (hS : IsRelaxedQKPOpt inst lam S) :
    IsQKPOptimal inst (costSum inst S) S := by
  refine ⟨le_rfl, fun T hT ↦ ?_⟩
  have hrel := hS T
  rw [relaxedQKPObj_def, relaxedQKPObj_def] at hrel
  have hdiff : 0 ≤ lam * (costSum inst S - costSum inst T) := mul_nonneg hlam (sub_nonneg.mpr hT)
  linarith

/-- At every `λ`-QKP maximizer `S` (`0 ≤ lam`), QKP optimality and the concave envelope have zero
duality gap: `qkpOptVal inst (costSum inst S) = concaveEnvelope inst (costSum inst S)`. -/
theorem IsRelaxedQKPOpt.qkpOptVal_eq_concaveEnvelope [Finite V] (inst : QKPInstance V)
    {lam : ℝ} (hlam : 0 ≤ lam) {S : Finset V} (hS : IsRelaxedQKPOpt inst lam S) :
    qkpOptVal inst (costSum inst S) = concaveEnvelope inst (costSum inst S) := by
  have hc := costSum_nonneg inst S
  refine le_antisymm (qkpOptVal_le_concaveEnvelope inst hc) ?_
  calc concaveEnvelope inst (costSum inst S)
      ≤ lagrangianRelaxation inst (costSum inst S) lam :=
        concaveEnvelope_le_lagrangianRelaxation inst hc hlam
    _ = relaxedQKPVal inst lam + lam * costSum inst S :=
        lagrangianRelaxation_eq_relaxedQKPVal_add inst _ lam
    _ = relaxedQKPObj inst lam S + lam * costSum inst S := by
        rw [hS.relaxedQKPObj_eq_relaxedQKPVal]
    _ = qkpObj inst S := by rw [relaxedQKPObj_def]; ring
    _ = qkpOptVal inst (costSum inst S) := (hS.isQKPOptimal inst hlam).qkpObj_eq_qkpOptVal

/-- **Affine envelope segments:** if two `λ`-QKP maximizers `S₁, S₂` at `0 ≤ lam` bracket budget
`B` (`costSum inst S₁ ≤ B ≤ costSum inst S₂`), then `concaveEnvelope inst B` equals the affine line
`qkpObj inst S₁ + lam * (B - costSum inst S₁)` (= `lagrangianRelaxation inst B lam`). -/
theorem concaveEnvelope_eq_on_segment [Finite V] (inst : QKPInstance V) {lam B : ℝ}
    (hlam : 0 ≤ lam) {S₁ S₂ : Finset V} (h₁ : IsRelaxedQKPOpt inst lam S₁)
    (h₂ : IsRelaxedQKPOpt inst lam S₂) (hlo : costSum inst S₁ ≤ B)
    (hhi : B ≤ costSum inst S₂) :
    concaveEnvelope inst B = qkpObj inst S₁ + lam * (B - costSum inst S₁) ∧
      concaveEnvelope inst B = lagrangianRelaxation inst B lam := by
  have hB : 0 ≤ B := (costSum_nonneg inst S₁).trans hlo
  have hval : lagrangianRelaxation inst B lam = qkpObj inst S₁ + lam * (B - costSum inst S₁) := by
    rw [lagrangianRelaxation_eq_relaxedQKPVal_add, ← h₁.relaxedQKPObj_eq_relaxedQKPVal,
      relaxedQKPObj_def]
    ring
  suffices hdual : concaveEnvelope inst B = lagrangianRelaxation inst B lam from
    ⟨hdual.trans hval, hdual⟩
  refine le_antisymm (concaveEnvelope_le_lagrangianRelaxation inst hB hlam) ?_
  refine le_concaveEnvelope_of_forall inst fun mu _ ↦ ?_
  rw [lagrangianRelaxation_eq_relaxedQKPVal_add, lagrangianRelaxation_eq_relaxedQKPVal_add]
  rcases le_total lam mu with hle | hle
  · have hmu1 := relaxedQKPObj_le_relaxedQKPVal inst mu S₁
    have hg1 := h₁.relaxedQKPObj_eq_relaxedQKPVal
    rw [relaxedQKPObj_def] at hmu1
    rw [← hg1, relaxedQKPObj_def]
    have hmul := mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hle)
    nlinarith
  · have hmu2 := relaxedQKPObj_le_relaxedQKPVal inst mu S₂
    have hg2 := h₂.relaxedQKPObj_eq_relaxedQKPVal
    rw [relaxedQKPObj_def] at hmu2
    rw [← hg2, relaxedQKPObj_def]
    have hmul := mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr hle)
    nlinarith

/-- **Bracketing / endpoint structural theorem for the concave envelope:** for every `B ≥ 0`,
either `L_B` is minimized at `lam = 0` with `concaveEnvelope inst B = qkpOptVal inst B` (when all
unconstrained QKP maximizers fit within `B`), or there exist `lam ≥ 0` and two `λ`-QKP maximizers
`S₁, S₂` with `costSum inst S₁ ≤ B ≤ costSum inst S₂` (on whose segment `concaveEnvelope` is
affine with slope `lam`). -/
theorem exists_concaveEnvelope_bracket_or_full [Finite V] (inst : QKPInstance V) {B : ℝ}
    (hB : 0 ≤ B) :
    (concaveEnvelope inst B = qkpOptVal inst B ∧
        ∃ S : Finset V, IsRelaxedQKPOpt inst 0 S ∧ IsQKPOptimal inst B S) ∨
      (∃ lam : ℝ, 0 ≤ lam ∧ ∃ S₁ S₂ : Finset V,
        IsRelaxedQKPOpt inst lam S₁ ∧ IsRelaxedQKPOpt inst lam S₂ ∧
          costSum inst S₁ ≤ B ∧ B ≤ costSum inst S₂ ∧
          concaveEnvelope inst B = qkpObj inst S₁ + lam * (B - costSum inst S₁)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨lam, hlam, _, hmin⟩ := exists_lagrangianDual_min inst hB
  let optFin : Finset (Finset V) := univ.filter fun S ↦ IsRelaxedQKPOpt inst lam S
  have hopt_ne : optFin.Nonempty := by
    obtain ⟨S, hS⟩ := exists_isRelaxedQKPOpt inst lam
    exact ⟨S, mem_filter.mpr ⟨mem_univ _, hS⟩⟩
  obtain ⟨S₁, hS₁_mem, hS₁_min⟩ := exists_min_image optFin (costSum inst) hopt_ne
  obtain ⟨S₂, hS₂_mem, hS₂_max⟩ := exists_max_image optFin (costSum inst) hopt_ne
  have hS₁ : IsRelaxedQKPOpt inst lam S₁ := (mem_filter.mp hS₁_mem).2
  have hS₂ : IsRelaxedQKPOpt inst lam S₂ := (mem_filter.mp hS₂_mem).2
  have hgap : ∀ {T : Finset V}, ¬IsRelaxedQKPOpt inst lam T →
      relaxedQKPObj inst lam T < relaxedQKPVal inst lam := fun {T} hT ↦
    lt_of_le_of_ne (relaxedQKPObj_le_relaxedQKPVal inst lam T)
      (mt (isRelaxedQKPOpt_iff_relaxedQKPObj_eq_relaxedQKPVal inst lam T).mpr hT)
  have hS₁_le : costSum inst S₁ ≤ B := by
    by_contra hlt
    have hB_lt : B < costSum inst S₁ := lt_of_not_ge hlt
    let nonOpt := univ.filter fun T : Finset V ↦ ¬IsRelaxedQKPOpt inst lam T
    have hex_eps : ∃ eps : ℝ, 0 < eps ∧
        ∀ T ∈ nonOpt,
          relaxedQKPObj inst (lam + eps) T ≤ relaxedQKPObj inst (lam + eps) S₁ := by
      by_cases hne : nonOpt.Nonempty
      · let epsFin : Finset ℝ := nonOpt.image fun T ↦
          (relaxedQKPVal inst lam - relaxedQKPObj inst lam T) /
            (costSum inst T + costSum inst S₁ + 1)
        obtain ⟨eps, heps_mem, heps_min⟩ := exists_min_image epsFin id (hne.image _)
        obtain ⟨T₀, hT₀, rfl⟩ := mem_image.mp heps_mem
        have hpos_eps : 0 <
            (relaxedQKPVal inst lam - relaxedQKPObj inst lam T₀) /
              (costSum inst T₀ + costSum inst S₁ + 1) := by
          refine div_pos (sub_pos.mpr (hgap (mem_filter.mp hT₀).2)) ?_
          have := costSum_nonneg inst T₀
          have := costSum_nonneg inst S₁
          linarith
        refine ⟨_, hpos_eps, fun T hT ↦ ?_⟩
        have hle_T := heps_min _ (mem_image.mpr ⟨T, hT, rfl⟩)
        simp only [id_eq] at hle_T
        have hpos_den : 0 < costSum inst T + costSum inst S₁ + 1 := by
          have := costSum_nonneg inst T
          have := costSum_nonneg inst S₁
          linarith
        have hgap_T :
            (relaxedQKPVal inst lam - relaxedQKPObj inst lam T₀) /
              (costSum inst T₀ + costSum inst S₁ + 1) *
              (costSum inst T + costSum inst S₁ + 1) ≤
            relaxedQKPVal inst lam - relaxedQKPObj inst lam T :=
          (le_div_iff₀ hpos_den).mp hle_T
        have hg := hS₁.relaxedQKPObj_eq_relaxedQKPVal
        have hdiff_nonneg :
            costSum inst S₁ - costSum inst T ≤ costSum inst T + costSum inst S₁ + 1 := by
          have := costSum_nonneg inst T
          linarith
        have hprod :
            (relaxedQKPVal inst lam - relaxedQKPObj inst lam T₀) /
              (costSum inst T₀ + costSum inst S₁ + 1) *
              (costSum inst S₁ - costSum inst T) ≤
            relaxedQKPVal inst lam - relaxedQKPObj inst lam T :=
          (mul_le_mul_of_nonneg_left hdiff_nonneg hpos_eps.le).trans hgap_T
        simp only [relaxedQKPObj_def] at hg hprod ⊢
        linarith
      · refine ⟨1, zero_lt_one, fun T hT ↦ absurd ⟨T, hT⟩ hne⟩
    obtain ⟨eps, heps, hnon⟩ := hex_eps
    have hall : ∀ T : Finset V,
        relaxedQKPObj inst (lam + eps) T ≤ relaxedQKPObj inst (lam + eps) S₁ := by
      intro T
      by_cases hopt : IsRelaxedQKPOpt inst lam T
      · have hle_c := hS₁_min T (mem_filter.mpr ⟨mem_univ _, hopt⟩)
        have hgT := hopt.relaxedQKPObj_eq_relaxedQKPVal
        have hg1 := hS₁.relaxedQKPObj_eq_relaxedQKPVal
        simp only [relaxedQKPObj_def] at hgT hg1 ⊢
        nlinarith
      · exact hnon T (mem_filter.mpr ⟨mem_univ _, hopt⟩)
    have hopt_eps : IsRelaxedQKPOpt inst (lam + eps) S₁ := hall
    have hL_eps : lagrangianRelaxation inst B (lam + eps) =
        lagrangianObj inst B (lam + eps) S₁ := by
      rw [lagrangianRelaxation_eq_relaxedQKPVal_add, ← hopt_eps.relaxedQKPObj_eq_relaxedQKPVal,
        lagrangianObj_eq_relaxedQKPObj_add]
    have hL_lam : lagrangianRelaxation inst B lam = lagrangianObj inst B lam S₁ := by
      rw [lagrangianRelaxation_eq_relaxedQKPVal_add, ← hS₁.relaxedQKPObj_eq_relaxedQKPVal,
        lagrangianObj_eq_relaxedQKPObj_add]
    have hlt_dual :
        lagrangianRelaxation inst B (lam + eps) < lagrangianRelaxation inst B lam := by
      rw [hL_eps, hL_lam, lagrangianObj_def, lagrangianObj_def]
      nlinarith
    have hge_dual : concaveEnvelope inst B ≤ lagrangianRelaxation inst B (lam + eps) :=
      concaveEnvelope_le_lagrangianRelaxation inst hB (by linarith)
    linarith
  by_cases hfull : B ≤ costSum inst S₂
  · refine Or.inr ⟨lam, hlam, S₁, S₂, hS₁, hS₂, hS₁_le, hfull, ?_⟩
    exact (concaveEnvelope_eq_on_segment inst hlam hS₁ hS₂ hS₁_le hfull).1
  · have hS₂_lt : costSum inst S₂ < B := lt_of_not_ge hfull
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · refine Or.inl ⟨?_, S₂, hS₂, ⟨hS₂_lt.le, fun T _ ↦ ?_⟩⟩
      · refine le_antisymm ?_ (qkpOptVal_le_concaveEnvelope inst hB)
        rw [← hmin, lagrangianRelaxation_eq_relaxedQKPVal_add, zero_mul, add_zero,
          ← hS₂.relaxedQKPObj_eq_relaxedQKPVal, relaxedQKPObj_def, zero_mul, sub_zero]
        exact qkpObj_le_qkpOptVal inst hS₂_lt.le
      · have hT := hS₂ T
        rwa [relaxedQKPObj_def, zero_mul, sub_zero, relaxedQKPObj_def, zero_mul, sub_zero] at hT
    · exfalso
      let nonOpt := univ.filter fun T : Finset V ↦ ¬IsRelaxedQKPOpt inst lam T
      have hex_eps : ∃ eps : ℝ, 0 < eps ∧ eps ≤ lam ∧
          ∀ T ∈ nonOpt,
            relaxedQKPObj inst (lam - eps) T ≤ relaxedQKPObj inst (lam - eps) S₂ := by
        by_cases hne : nonOpt.Nonempty
        · let epsFin : Finset ℝ := nonOpt.image fun T ↦
            (relaxedQKPVal inst lam - relaxedQKPObj inst lam T) /
              (costSum inst T + costSum inst S₂ + 1)
          obtain ⟨eps₀, heps_mem, heps_min⟩ := exists_min_image epsFin id (hne.image _)
          obtain ⟨T₀, hT₀, rfl⟩ := mem_image.mp heps_mem
          let eps₁ :=
            (relaxedQKPVal inst lam - relaxedQKPObj inst lam T₀) /
              (costSum inst T₀ + costSum inst S₂ + 1)
          have hpos₁ : 0 < eps₁ := by
            refine div_pos (sub_pos.mpr (hgap (mem_filter.mp hT₀).2)) ?_
            have := costSum_nonneg inst T₀
            have := costSum_nonneg inst S₂
            linarith
          refine ⟨min lam eps₁, lt_min hlam_pos hpos₁, min_le_left _ _, fun T hT ↦ ?_⟩
          have hle_T : min lam eps₁ ≤
              (relaxedQKPVal inst lam - relaxedQKPObj inst lam T) /
                (costSum inst T + costSum inst S₂ + 1) :=
            (min_le_right _ _).trans (heps_min _ (mem_image.mpr ⟨T, hT, rfl⟩))
          have hpos_den : 0 < costSum inst T + costSum inst S₂ + 1 := by
            have := costSum_nonneg inst T
            have := costSum_nonneg inst S₂
            linarith
          have hgap_T := (le_div_iff₀ hpos_den).mp hle_T
          have hg := hS₂.relaxedQKPObj_eq_relaxedQKPVal
          have hdiff_nonneg :
              costSum inst T - costSum inst S₂ ≤ costSum inst T + costSum inst S₂ + 1 := by
            have := costSum_nonneg inst S₂
            linarith
          have hprod :
              min lam eps₁ * (costSum inst T - costSum inst S₂) ≤
                relaxedQKPVal inst lam - relaxedQKPObj inst lam T :=
            (mul_le_mul_of_nonneg_left hdiff_nonneg (lt_min hlam_pos hpos₁).le).trans hgap_T
          simp only [relaxedQKPObj_def] at hg hprod ⊢
          linarith
        · refine ⟨lam, hlam_pos, le_rfl, fun T hT ↦ absurd ⟨T, hT⟩ hne⟩
      obtain ⟨eps, heps_pos, heps_le, hnon⟩ := hex_eps
      have hall : ∀ T : Finset V,
          relaxedQKPObj inst (lam - eps) T ≤ relaxedQKPObj inst (lam - eps) S₂ := by
        intro T
        by_cases hopt : IsRelaxedQKPOpt inst lam T
        · have hle_c := hS₂_max T (mem_filter.mpr ⟨mem_univ _, hopt⟩)
          rw [relaxedQKPObj_def, relaxedQKPObj_def]
          have hgT := hopt.relaxedQKPObj_eq_relaxedQKPVal
          have hg2 := hS₂.relaxedQKPObj_eq_relaxedQKPVal
          rw [relaxedQKPObj_def] at hgT hg2
          nlinarith
        · exact hnon T (mem_filter.mpr ⟨mem_univ _, hopt⟩)
      have hopt_eps : IsRelaxedQKPOpt inst (lam - eps) S₂ := hall
      have hL_eps : lagrangianRelaxation inst B (lam - eps) =
          lagrangianObj inst B (lam - eps) S₂ := by
        rw [lagrangianRelaxation_eq_relaxedQKPVal_add, ← hopt_eps.relaxedQKPObj_eq_relaxedQKPVal,
          lagrangianObj_eq_relaxedQKPObj_add]
      have hL_lam : lagrangianRelaxation inst B lam = lagrangianObj inst B lam S₂ := by
        rw [lagrangianRelaxation_eq_relaxedQKPVal_add, ← hS₂.relaxedQKPObj_eq_relaxedQKPVal,
          lagrangianObj_eq_relaxedQKPObj_add]
      have hlt_dual :
          lagrangianRelaxation inst B (lam - eps) < lagrangianRelaxation inst B lam := by
        rw [hL_eps, hL_lam, lagrangianObj_def, lagrangianObj_def]
        nlinarith
      have hge_dual : concaveEnvelope inst B ≤ lagrangianRelaxation inst B (lam - eps) :=
        concaveEnvelope_le_lagrangianRelaxation inst hB (sub_nonneg.mpr heps_le)
      linarith

/-- Decreasing-multiplier monotonicity: if `S₁` maximizes `relaxedQKPObj inst lam₁`, `S₂`
maximizes `relaxedQKPObj inst lam₂`, and `lam₂ < lam₁`, then `costSum inst S₁ ≤ costSum inst S₂`. -/
theorem costSum_le_of_isRelaxedQKPOpt (inst : QKPInstance V) {lam₁ lam₂ : ℝ}
    (hlam : lam₂ < lam₁) {S₁ S₂ : Finset V} (h₁ : IsRelaxedQKPOpt inst lam₁ S₁)
    (h₂ : IsRelaxedQKPOpt inst lam₂ S₂) :
    costSum inst S₁ ≤ costSum inst S₂ := by
  have h12 := h₁ S₂
  have h21 := h₂ S₁
  rw [relaxedQKPObj_def, relaxedQKPObj_def] at h12 h21
  have hmul : 0 ≤ (lam₁ - lam₂) * (costSum inst S₂ - costSum inst S₁) := by linarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul (sub_pos.mpr hlam))

/-- Under `0 ≤ lam₂ < lam₁`, `qkpObj inst S₁ ≤ qkpObj inst S₂`. -/
theorem qkpObj_le_of_isRelaxedQKPOpt (inst : QKPInstance V) {lam₁ lam₂ : ℝ}
    (hlam₂ : 0 ≤ lam₂) (hlam : lam₂ < lam₁) {S₁ S₂ : Finset V}
    (h₁ : IsRelaxedQKPOpt inst lam₁ S₁) (h₂ : IsRelaxedQKPOpt inst lam₂ S₂) :
    qkpObj inst S₁ ≤ qkpObj inst S₂ := by
  have hc := costSum_le_of_isRelaxedQKPOpt inst hlam h₁ h₂
  have h21 := h₂ S₁
  rw [relaxedQKPObj_def, relaxedQKPObj_def] at h21
  nlinarith

/-- Breakpoint slope sandwich: for `S₁` optimal at `lam₁`, `S₂` optimal at `lam₂` with
`lam₂ ≤ lam₁` and `costSum inst S₁ < costSum inst S₂`, the marginal ratio lies in
`[lam₂, lam₁]`. -/
theorem slope_between_isRelaxedQKPOpt (inst : QKPInstance V) {lam₁ lam₂ : ℝ}
    {S₁ S₂ : Finset V} (h₁ : IsRelaxedQKPOpt inst lam₁ S₁) (h₂ : IsRelaxedQKPOpt inst lam₂ S₂)
    (hc : costSum inst S₁ < costSum inst S₂) :
    lam₂ ≤ (qkpObj inst S₂ - qkpObj inst S₁) / (costSum inst S₂ - costSum inst S₁) ∧
      (qkpObj inst S₂ - qkpObj inst S₁) / (costSum inst S₂ - costSum inst S₁) ≤ lam₁ := by
  have hpos : 0 < costSum inst S₂ - costSum inst S₁ := sub_pos.mpr hc
  have h12 := h₁ S₂
  have h21 := h₂ S₁
  rw [relaxedQKPObj_def, relaxedQKPObj_def] at h12 h21
  refine ⟨(le_div_iff₀ hpos).mpr ?_, (div_le_iff₀ hpos).mpr ?_⟩ <;> linarith

/-- Every zero-cost subset has nonpositive objective when all node costs are strictly positive. -/
theorem qkpObj_nonpos_of_costSum_eq_zero_of_cost_pos (inst : QKPInstance V)
    (hcost_pos : ∀ i, 0 < inst.cost i) {S : Finset V} (hzero : costSum inst S = 0) :
    qkpObj inst S ≤ 0 := by
  have hS : S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have hi_le : inst.cost i ≤ costSum inst S := by
      rw [costSum_def]
      exact single_le_sum (fun j _ ↦ inst.cost_nonneg j) hi
    linarith [hcost_pos i]
  rw [hS, qkpObj_empty]

/-- Characterization of when `∅` is `λ`-QKP optimal among nonnegative multipliers `0 ≤ lam`
when zero-cost subsets have nonpositive objective:
`IsRelaxedQKPOpt inst lam ∅ ↔ firstBreakpointSlope inst ≤ lam`. -/
theorem isRelaxedQKPOpt_empty_iff [Finite V] (inst : QKPInstance V)
    (hzero : ∀ S : Finset V, costSum inst S = 0 → qkpObj inst S ≤ 0) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    IsRelaxedQKPOpt inst lam ∅ ↔ firstBreakpointSlope inst ≤ lam := by
  let _ : Fintype V := Fintype.ofFinite V
  constructor
  · intro h
    refine max_le hlam (Finset.sup'_le _ _ fun S _ ↦ ?_)
    split_ifs with hpos
    · have hS := h S
      rw [relaxedQKPObj_empty, relaxedQKPObj_def] at hS
      exact (div_le_iff₀ hpos).mpr (by linarith)
    · exact hlam
  · intro hle S
    rw [relaxedQKPObj_empty, relaxedQKPObj_def]
    rcases eq_or_lt_of_le (costSum_nonneg inst S) with hc0 | hpos
    · rw [← hc0, mul_zero, sub_zero]
      exact hzero S hc0.symm
    · refine sub_nonpos.mpr ?_
      exact (div_le_iff₀ hpos).mp ((firstBreakpointSlope_ge_div inst hpos).trans hle)

/-- First positive breakpoint / weighted densest subgraph: whenever some subset has strictly
positive utility and cost (`0 < firstBreakpointSlope inst`) and zero-cost subsets have nonpositive
utility, `firstBreakpointSlope inst` is attained by a nonempty densest subset `Sstar`, which is
both `(firstBreakpointSlope inst)`-QKP optimal and QKP-optimal at budget `costSum inst Sstar`,
while `concaveEnvelope inst B = firstBreakpointSlope inst * B` on the entire initial segment
`[0, costSum inst Sstar]`. -/
theorem exists_densest_at_firstBreakpointSlope [Finite V] (inst : QKPInstance V)
    (hzero : ∀ S : Finset V, costSum inst S = 0 → qkpObj inst S ≤ 0)
    (hpos : 0 < firstBreakpointSlope inst) :
    ∃ Sstar : Finset V, 0 < costSum inst Sstar ∧
      qkpObj inst Sstar / costSum inst Sstar = firstBreakpointSlope inst ∧
      IsRelaxedQKPOpt inst (firstBreakpointSlope inst) Sstar ∧
      IsQKPOptimal inst (costSum inst Sstar) Sstar ∧
      (∀ T : Finset V, 0 < costSum inst T →
        qkpObj inst T / costSum inst T ≤ qkpObj inst Sstar / costSum inst Sstar) ∧
      (∀ B : ℝ, 0 ≤ B → B ≤ costSum inst Sstar →
        concaveEnvelope inst B = firstBreakpointSlope inst * B) := by
  let _ : Fintype V := Fintype.ofFinite V
  let fRatio : Finset V → ℝ := fun S ↦
    if 0 < costSum inst S then qkpObj inst S / costSum inst S else 0
  have hmax_pos : firstBreakpointSlope inst = Finset.univ.sup' ⟨∅, mem_univ _⟩ fRatio := by
    rw [firstBreakpointSlope]
    exact max_eq_right (le_of_not_ge fun hle ↦
      hpos.not_ge ((max_le_iff.mpr ⟨le_rfl, hle⟩)))
  obtain ⟨Sstar, -, hSstar_max⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty) fRatio
  have hSstar_ratio : fRatio Sstar = firstBreakpointSlope inst :=
    hSstar_max.symm.trans hmax_pos.symm
  have hc_pos : 0 < costSum inst Sstar := by
    by_contra hnot
    simp only [fRatio, hnot, ↓reduceIte] at hSstar_ratio
    linarith
  have hdiv_eq : qkpObj inst Sstar / costSum inst Sstar = firstBreakpointSlope inst := by
    simpa [fRatio, hc_pos] using hSstar_ratio
  have hopt_empty : IsRelaxedQKPOpt inst (firstBreakpointSlope inst) ∅ :=
    (isRelaxedQKPOpt_empty_iff inst hzero (firstBreakpointSlope_nonneg inst)).mpr le_rfl
  have hrel_Sstar : relaxedQKPObj inst (firstBreakpointSlope inst) Sstar = 0 := by
    rw [relaxedQKPObj_def, ← hdiv_eq]
    field_simp [hc_pos.ne']
    ring
  have hopt_Sstar : IsRelaxedQKPOpt inst (firstBreakpointSlope inst) Sstar := fun T ↦ by
    calc relaxedQKPObj inst (firstBreakpointSlope inst) T
        ≤ relaxedQKPObj inst (firstBreakpointSlope inst) ∅ := hopt_empty T
      _ = 0 := relaxedQKPObj_empty inst _
      _ = relaxedQKPObj inst (firstBreakpointSlope inst) Sstar := hrel_Sstar.symm
  refine ⟨Sstar, hc_pos, hdiv_eq, hopt_Sstar,
    hopt_Sstar.isQKPOptimal inst (firstBreakpointSlope_nonneg inst), fun T hT ↦ ?_,
    fun B hB hBle ↦ ?_⟩
  · rw [hdiv_eq]
    exact firstBreakpointSlope_ge_div inst hT
  · have hseg := (concaveEnvelope_eq_on_segment inst (firstBreakpointSlope_nonneg inst)
      hopt_empty hopt_Sstar (by simpa [costSum_empty] using hB) hBle).1
    simpa [qkpObj_empty, costSum_empty, sub_zero, zero_add] using hseg

end BreakpointsAndDensestSubgraph

end Papers.arxiv_2408_12183
