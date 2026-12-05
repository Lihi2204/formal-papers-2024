module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjie Wang, Guy Van den Broeck, "On the
   Relationship Between Monotone and Squared Probabilistic Circuits", arXiv:2408.00876,
   https://arxiv.org/abs/2408.00876. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2408_00876.AugmentedPC
public import Papers.arxiv_2408_00876.ComplexProduct
public import Papers.arxiv_2408_00876.Defs
public import Papers.arxiv_2408_00876.InceptionPC

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Degenerate Joint-Hypothesis Witnesses

This module constructs an explicit, non-degenerate 2-variable complex probabilistic circuit
`witnessComplexPC` over `Fin 2 → Bool` with genuine non-real complex weights and uniform sum
out-degree `4`, and verifies unconditionally that all hypotheses of Proposition 1
(`prop_conjugation`), Definition 5 (`augmentedCircuit_isStructuredDecomposable`), Theorem 3
(`thm_tract_model`), the monotone and squared special-case recoveries
(`inception_monotone_recovery`, `inception_squared_recovery`), and the Appendix B complex
log-sum-exp identity (`complexLogSumExp_spec`) are jointly satisfiable on intended-domain
non-trivial objects.

## Main definitions

- `witnessComplexPC`: a 9-node alternating, smooth, structured-decomposable complex PC on
  `Fin 2 → Bool` with `eval (fun _ => true) = 19 - 4i`.

## Main results

- `witness_prop_conjugation`: joint-hypothesis witness for `prop_conjugation` and
  `squaredComplexProb_spec`.
- `witness_augmented_and_thm_tract_model`: joint-hypothesis witness for
  `augmentedCircuit_isStructuredDecomposable` and `thm_tract_model` with `K_U = 2`, `K_W = 2`,
  and strictly positive unnormalized InceptionPC value.
- `witness_inception_monotone_recovery`, `witness_inception_squared_recovery`: joint-hypothesis
  witnesses for `inception_monotone_recovery` (`K_U = 4, K_W = 1`) and
  `inception_squared_recovery` (`K_U = 1, K_W = 4`).
- `witness_complexLogSumExp`: non-degenerate complex witness (`1 + 2i ≠ 0`) for
  `complexLogSumExp_spec` and `complexLogSumExpArg_mem_Ioc`.
-/

public section

namespace Papers.arxiv_2408_00876

section ConcreteCircuitWitness

private abbrev witnessNodes :
    (i : Fin 9) → NodeKind ℂ (fun _ : Fin 2 => Bool) i.1
  | ⟨0, _⟩ => .input {0} (fun a => if a ⟨0, Finset.mem_singleton_self 0⟩ then 1 + Complex.I else 2)
  | ⟨1, _⟩ => .input {0} (fun a => if a ⟨0, Finset.mem_singleton_self 0⟩ then 2 - Complex.I else 1)
  | ⟨2, _⟩ => .input {1} (fun a => if a ⟨1, Finset.mem_singleton_self 1⟩ then 3 else 1 + Complex.I)
  | ⟨3, _⟩ => .input {1} (fun a =>
      if a ⟨1, Finset.mem_singleton_self 1⟩ then 1 - 2 * Complex.I else 2)
  | ⟨4, _⟩ => .prod [⟨0, by dsimp; decide⟩, ⟨2, by dsimp; decide⟩]
  | ⟨5, _⟩ => .prod [⟨0, by dsimp; decide⟩, ⟨3, by dsimp; decide⟩]
  | ⟨6, _⟩ => .prod [⟨1, by dsimp; decide⟩, ⟨2, by dsimp; decide⟩]
  | ⟨7, _⟩ => .prod [⟨1, by dsimp; decide⟩, ⟨3, by dsimp; decide⟩]
  | ⟨8, _⟩ => .sum [(1 + Complex.I, ⟨4, by dsimp; decide⟩), (1 - Complex.I, ⟨5, by dsimp; decide⟩),
      (2, ⟨6, by dsimp; decide⟩), (Complex.I, ⟨7, by dsimp; decide⟩)]

private abbrev witnessComplexPCImpl : ProbabilisticCircuit ℂ (fun _ : Fin 2 => Bool) :=
  { numNodes := 9
    nodes := witnessNodes
    root := ⟨8, by decide⟩ }

/-- Explicit 9-node smooth, structured-decomposable, alternating complex PC over `Fin 2 → Bool`
with genuine complex weights and uniform sum out-degree `4`. -/
def witnessComplexPC : ProbabilisticCircuit ℂ (fun _ : Fin 2 => Bool) :=
  witnessComplexPCImpl

private theorem witness_scopeNode_val (i : Fin 9) :
    witnessComplexPCImpl.scopeNode i =
      if i.1 < 2 then ({0} : Finset (Fin 2))
      else if i.1 < 4 then ({1} : Finset (Fin 2))
      else ({0, 1} : Finset (Fin 2)) := by
  have h0 : witnessComplexPCImpl.scopeNode (0 : Fin 9) = {0} :=
    witnessComplexPCImpl.scopeNode_input (0 : Fin 9) {0} _ rfl
  have h1 : witnessComplexPCImpl.scopeNode (1 : Fin 9) = {0} :=
    witnessComplexPCImpl.scopeNode_input (1 : Fin 9) {0} _ rfl
  have h2 : witnessComplexPCImpl.scopeNode (2 : Fin 9) = {1} :=
    witnessComplexPCImpl.scopeNode_input (2 : Fin 9) {1} _ rfl
  have h3 : witnessComplexPCImpl.scopeNode (3 : Fin 9) = {1} :=
    witnessComplexPCImpl.scopeNode_input (3 : Fin 9) {1} _ rfl
  have h4 : witnessComplexPCImpl.scopeNode (4 : Fin 9) = {0, 1} := by
    rw [witnessComplexPCImpl.scopeNode_prod (4 : Fin 9) _ rfl]
    simp [h0, h2]
  have h5 : witnessComplexPCImpl.scopeNode (5 : Fin 9) = {0, 1} := by
    rw [witnessComplexPCImpl.scopeNode_prod (5 : Fin 9) _ rfl]
    simp [h0, h3]
  have h6 : witnessComplexPCImpl.scopeNode (6 : Fin 9) = {0, 1} := by
    rw [witnessComplexPCImpl.scopeNode_prod (6 : Fin 9) _ rfl]
    simp [h1, h2]
  have h7 : witnessComplexPCImpl.scopeNode (7 : Fin 9) = {0, 1} := by
    rw [witnessComplexPCImpl.scopeNode_prod (7 : Fin 9) _ rfl]
    simp [h1, h3]
  have h8 : witnessComplexPCImpl.scopeNode (8 : Fin 9) = {0, 1} := by
    rw [witnessComplexPCImpl.scopeNode_sum (8 : Fin 9) _ rfl]
    simp [h4, h5, h6, h7]
  fin_cases i <;> simpa using ‹_›

private theorem witness_isStructuredDecomposable : witnessComplexPC.IsStructuredDecomposable := by
  change witnessComplexPCImpl.IsStructuredDecomposable
  refine ⟨?_, ?_, ?_⟩
  · rw [ProbabilisticCircuit.isSmooth_iff]
    intro i cs hn c hc
    revert cs hn c hc
    fin_cases i
    all_goals intro cs hn c hc
    all_goals (dsimp [witnessComplexPCImpl, witnessNodes] at hn; cases hn)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> simp [witness_scopeNode_val]
  · rw [ProbabilisticCircuit.isDecomposable_iff]
    intro i cs hn
    revert cs hn
    fin_cases i
    all_goals intro cs hn
    all_goals (dsimp [witnessComplexPCImpl, witnessNodes] at hn; cases hn)
    all_goals simp [witness_scopeNode_val]
  · intro i j cs₁ cs₂ hn₁ hn₂ _
    have hprod_scopes : ∀ (u : Fin 9) (cs : List (Fin u.1)),
        witnessComplexPCImpl.nodes u = .prod cs →
        witnessComplexPCImpl.prodChildScopes cs = {{0}, {1}} := by
      intro u cs hn
      revert cs hn
      fin_cases u
      all_goals intro cs hn
      all_goals (dsimp [witnessComplexPCImpl, witnessNodes] at hn; cases hn)
      all_goals
        ext S
        rw [witnessComplexPCImpl.mem_prodChildScopes_iff]
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          Finset.mem_insert, Finset.mem_singleton, witness_scopeNode_val]
        norm_num
        exact or_congr eq_comm eq_comm
    rw [hprod_scopes i cs₁ hn₁, hprod_scopes j cs₂ hn₂]

private theorem witness_isAlternating : witnessComplexPC.IsAlternating := by
  change witnessComplexPCImpl.IsAlternating
  rw [ProbabilisticCircuit.isAlternating_iff]
  constructor
  · intro i cs hn c hc cs' hsum
    revert cs hn c hc cs' hsum
    fin_cases i
    all_goals intro cs hn c hc cs' hsum
    all_goals (dsimp [witnessComplexPCImpl, witnessNodes] at hn; cases hn)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      (dsimp [witnessComplexPCImpl, witnessNodes] at hsum; cases hsum)
  · intro i cs hn c hc cs' hprod
    revert cs hn c hc cs' hprod
    fin_cases i
    all_goals intro cs hn c hc cs' hprod
    all_goals (dsimp [witnessComplexPCImpl, witnessNodes] at hn; cases hn)
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        (dsimp [witnessComplexPCImpl, witnessNodes] at hprod; cases hprod)

private theorem witness_hasProperInternalNodes : witnessComplexPC.HasProperInternalNodes := by
  change witnessComplexPCImpl.HasProperInternalNodes
  rw [ProbabilisticCircuit.hasProperInternalNodes_iff]
  constructor
  · intro i cs hn
    revert cs hn
    fin_cases i
    all_goals intro cs hn
    all_goals (dsimp [witnessComplexPCImpl, witnessNodes] at hn; cases hn)
    simp
  · intro i cs hn
    revert cs hn
    fin_cases i
    all_goals intro cs hn
    all_goals (dsimp [witnessComplexPCImpl, witnessNodes] at hn; cases hn)
    all_goals simp

private theorem witness_hasUnivariateInputs : witnessComplexPC.HasUnivariateInputs := by
  change witnessComplexPCImpl.HasUnivariateInputs
  rw [ProbabilisticCircuit.hasUnivariateInputs_iff]
  intro i sc fn hn
  revert sc fn hn
  fin_cases i
  all_goals intro sc fn hn
  all_goals (dsimp [witnessComplexPCImpl, witnessNodes] at hn; cases hn)
  all_goals simp

private theorem witness_hasUniformSumDegree : witnessComplexPC.HasUniformSumDegree 4 := by
  change witnessComplexPCImpl.HasUniformSumDegree 4
  rw [ProbabilisticCircuit.hasUniformSumDegree_iff]
  intro i cs _ hn
  revert cs hn
  fin_cases i
  all_goals intro cs hn
  all_goals (dsimp [witnessComplexPCImpl, witnessNodes] at hn; cases hn)
  rfl

private theorem witness_hasSumConsistentProdChildren :
    witnessComplexPC.HasSumConsistentProdChildren := by
  change witnessComplexPCImpl.HasSumConsistentProdChildren
  rw [ProbabilisticCircuit.hasSumConsistentProdChildren_iff]
  intro p cs _ _ c _ sc fn hnc s cs' _ hns hsc
  have hs8 : s = (8 : Fin 9) := by
    revert cs' hns
    fin_cases s
    all_goals intro cs' hns
    all_goals (dsimp [witnessComplexPCImpl, witnessNodes] at hns; cases hns)
    rfl
  subst hs8
  have hcard1 : sc.card = 1 := witness_hasUnivariateInputs.apply hnc
  have hcard2 : (witnessComplexPCImpl.scopeNode (8 : Fin 9)).card = 2 := by
    rw [witness_scopeNode_val]; decide
  rw [hsc] at hcard2
  omega

/-- Concrete evaluation of `witnessComplexPC` at `(true, true)` is `19 - 4i`, confirming it is
non-zero and genuinely complex. -/
theorem witnessComplexPC_eval_true :
    witnessComplexPC.eval (fun _ => true) = 19 - 4 * Complex.I := by
  change witnessComplexPCImpl.eval (fun _ => true) = 19 - 4 * Complex.I
  rw [ProbabilisticCircuit.eval_eq_evalNode_root]
  have h0 : witnessComplexPCImpl.evalNode (fun _ => true) (0 : Fin 9) = 1 + Complex.I := by
    rw [witnessComplexPCImpl.evalNode_input _ (0 : Fin 9) _ _ rfl]; simp
  have h1 : witnessComplexPCImpl.evalNode (fun _ => true) (1 : Fin 9) = 2 - Complex.I := by
    rw [witnessComplexPCImpl.evalNode_input _ (1 : Fin 9) _ _ rfl]; simp
  have h2 : witnessComplexPCImpl.evalNode (fun _ => true) (2 : Fin 9) = 3 := by
    rw [witnessComplexPCImpl.evalNode_input _ (2 : Fin 9) _ _ rfl]; simp
  have h3 : witnessComplexPCImpl.evalNode (fun _ => true) (3 : Fin 9) = 1 - 2 * Complex.I := by
    rw [witnessComplexPCImpl.evalNode_input _ (3 : Fin 9) _ _ rfl]; simp
  have h4 : witnessComplexPCImpl.evalNode (fun _ => true) (4 : Fin 9) = 3 + 3 * Complex.I := by
    rw [witnessComplexPCImpl.evalNode_prod _ (4 : Fin 9) _ rfl]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    change witnessComplexPCImpl.evalNode (fun _ => true) (0 : Fin 9) *
      witnessComplexPCImpl.evalNode (fun _ => true) (2 : Fin 9) = _
    rw [h0, h2]; ring
  have h5 : witnessComplexPCImpl.evalNode (fun _ => true) (5 : Fin 9) = 3 - Complex.I := by
    rw [witnessComplexPCImpl.evalNode_prod _ (5 : Fin 9) _ rfl]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    change witnessComplexPCImpl.evalNode (fun _ => true) (0 : Fin 9) *
      witnessComplexPCImpl.evalNode (fun _ => true) (3 : Fin 9) = _
    rw [h0, h3]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -2 * hI2
  have h6 : witnessComplexPCImpl.evalNode (fun _ => true) (6 : Fin 9) = 6 - 3 * Complex.I := by
    rw [witnessComplexPCImpl.evalNode_prod _ (6 : Fin 9) _ rfl]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    change witnessComplexPCImpl.evalNode (fun _ => true) (1 : Fin 9) *
      witnessComplexPCImpl.evalNode (fun _ => true) (2 : Fin 9) = _
    rw [h1, h2]; ring
  have h7 : witnessComplexPCImpl.evalNode (fun _ => true) (7 : Fin 9) = -5 * Complex.I := by
    rw [witnessComplexPCImpl.evalNode_prod _ (7 : Fin 9) _ rfl]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    change witnessComplexPCImpl.evalNode (fun _ => true) (1 : Fin 9) *
      witnessComplexPCImpl.evalNode (fun _ => true) (3 : Fin 9) = _
    rw [h1, h3]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination 2 * hI2
  change witnessComplexPCImpl.evalNode (fun _ => true) (8 : Fin 9) = 19 - 4 * Complex.I
  rw [witnessComplexPCImpl.evalNode_sum _ (8 : Fin 9) _ rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change (1 + Complex.I) * witnessComplexPCImpl.evalNode (fun _ => true) (4 : Fin 9) +
    ((1 - Complex.I) * witnessComplexPCImpl.evalNode (fun _ => true) (5 : Fin 9) +
    (2 * witnessComplexPCImpl.evalNode (fun _ => true) (6 : Fin 9) +
    Complex.I * witnessComplexPCImpl.evalNode (fun _ => true) (7 : Fin 9))) = _
  rw [h4, h5, h6, h7]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (3 + 1 - 5) * hI2

private theorem witnessComplexPC_eval_true_ne_zero :
    witnessComplexPC.eval (fun _ => true) ≠ 0 := by
  rw [witnessComplexPC_eval_true]
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre

private theorem witness_sumScope_unique (T : SumScope witnessComplexPCImpl) :
    T.1 = ({0, 1} : Finset (Fin 2)) := by
  rcases mem_sumScopeFinset_iff.mp T.2 with ⟨u, _, ⟨cs, hnu⟩, hTu⟩
  have hu8 : u = (8 : Fin 9) := by
    revert cs hnu
    fin_cases u
    all_goals intro cs hnu
    all_goals (dsimp [witnessComplexPCImpl, witnessNodes] at hnu; cases hnu)
    rfl
  subst hu8
  rw [← hTu]
  exact witness_scopeNode_val (8 : Fin 9)

/-- Unconditional non-degenerate joint-hypothesis witness for Proposition 1 (`prop_conjugation`)
and `squaredComplexProb_spec`: `witnessComplexPC` has a non-real evaluation `19 - 4i`, strictly
positive squared-norm partition function, and yields both `Cbar` and `Csq`. -/
theorem witness_prop_conjugation :
    witnessComplexPC.eval (fun _ => true) ≠ 0 ∧
    (witnessComplexPC.eval (fun _ => true)).im ≠ 0 ∧
    (∃ Cbar : ProbabilisticCircuit ℂ (fun _ : Fin 2 => Bool),
      Cbar.IsSmooth ∧ Cbar.IsDecomposable ∧ Cbar.scope = witnessComplexPC.scope ∧
      Cbar.size = witnessComplexPC.size ∧
      ∀ x, Cbar.eval x = starRingEnd ℂ (witnessComplexPC.eval x)) ∧
    (∃ Csq : ProbabilisticCircuit ℂ (fun _ : Fin 2 => Bool),
      Csq.IsStructuredDecomposable ∧ Csq.scope = witnessComplexPC.scope ∧
      Csq.size ≤ 3 * witnessComplexPC.size ^ 2 + 2 * witnessComplexPC.size ∧
      ∀ x, Csq.eval x = starRingEnd ℂ (witnessComplexPC.eval x) * witnessComplexPC.eval x ∧
        Csq.eval x = ((‖witnessComplexPC.eval x‖ ^ 2 : ℝ) : ℂ)) ∧
    ((∀ x, 0 ≤ squaredComplexProb witnessComplexPC x) ∧
     (∑ x : Fin 2 → Bool, squaredComplexProb witnessComplexPC x) = 1) := by
  have hne_in : ∀ i sc fn, witnessComplexPC.IsReachable i →
      witnessComplexPC.nodes i = .input sc fn → sc.Nonempty := fun i sc fn _ hn =>
    Finset.card_pos.mp (by rw [witness_hasUnivariateInputs.apply hn]; exact Nat.one_pos)
  have hprop := prop_conjugation witnessComplexPC
  have hZpos : 0 < ∑ y : Fin 2 → Bool, ‖witnessComplexPC.eval y‖ ^ 2 := by
    have hterm : 0 < ‖witnessComplexPC.eval (fun _ : Fin 2 => true)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr witnessComplexPC_eval_true_ne_zero)
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun y : Fin 2 → Bool => ‖witnessComplexPC.eval y‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (fun _ : Fin 2 => true)))
  have hprob := squaredComplexProb_spec witnessComplexPC (fun _ => true)
    witness_isStructuredDecomposable witness_hasProperInternalNodes hne_in hZpos
  refine ⟨witnessComplexPC_eval_true_ne_zero, ?_,
    hprop.1 witness_isStructuredDecomposable.smooth witness_isStructuredDecomposable.decomposable,
    hprop.2 witness_isStructuredDecomposable witness_hasProperInternalNodes hne_in,
    hprob.1, hprob.2.1⟩
  rw [witnessComplexPC_eval_true]
  norm_num

/-- Unconditional non-degenerate joint-hypothesis witness for Definition 5
(`augmentedCircuit_isStructuredDecomposable`), Theorem 3 (`thm_tract_model`), and `inceptionProb`
with `K_U = 2`, `K_W = 2`, and positive unnormalized InceptionPC value at `(true, true)`. -/
theorem witness_augmented_and_thm_tract_model :
    (augmentedCircuit witnessComplexPC 2 2).IsStructuredDecomposable ∧
    0 < inceptionUnnorm witnessComplexPC 2 2 (fun _ => true) ∧
    (∃ Cinc : ProbabilisticCircuit ℂ (fun _ : Fin 2 => Bool),
      Cinc.IsStructuredDecomposable ∧ Cinc.scope = witnessComplexPC.scope ∧
      Cinc.size ≤ 4 * witnessComplexPC.size ^ 2 + 3 * witnessComplexPC.size ∧
      ∀ x, Cinc.eval x = ((inceptionUnnorm witnessComplexPC 2 2 x : ℝ) : ℂ)) ∧
    ((∀ x, 0 ≤ inceptionProb witnessComplexPC 2 2 x) ∧
     (∑ x : Fin 2 → Bool, inceptionProb witnessComplexPC 2 2 x) = 1) := by
  have hdeg : witnessComplexPC.HasUniformSumDegree (2 * 2) := witness_hasUniformSumDegree
  have haug := augmentedCircuit_isStructuredDecomposable witnessComplexPC 2 2
    (by omega) (by omega) witness_isStructuredDecomposable witness_isAlternating
    witness_hasProperInternalNodes witness_hasUnivariateInputs hdeg
    witness_hasSumConsistentProdChildren
  have hthm := thm_tract_model witnessComplexPC 2 2 (by omega) (by omega)
    witness_isStructuredDecomposable witness_isAlternating witness_hasProperInternalNodes
    witness_hasUnivariateInputs hdeg
  have hpos_tt : 0 < inceptionUnnorm witnessComplexPC 2 2 (fun _ => true) := by
    change 0 < inceptionUnnorm witnessComplexPCImpl 2 2 (fun _ => true)
    rw [inceptionUnnorm_eq]
    let u0 : SumScope witnessComplexPCImpl → Fin 2 := fun _ => 0
    have hS0 : ({0, 1} : Finset (Fin 2)) ∈ sumScopeFinset witnessComplexPCImpl :=
      mem_sumScopeFinset_iff.mpr ⟨(8 : Fin 9), witnessComplexPCImpl.isReachable_root,
        ⟨_, rfl⟩, witness_scopeNode_val (8 : Fin 9)⟩
    let S0 : SumScope witnessComplexPCImpl := ⟨{0, 1}, hS0⟩
    have huniq : ∀ T : SumScope witnessComplexPCImpl, T = S0 :=
      fun T => Subtype.ext (witness_sumScope_unique T)
    let eW : (SumScope witnessComplexPCImpl → Fin 2) ≃ Fin 2 :=
      { toFun := fun f => f S0
        invFun := fun b _ => b
        left_inv := fun f => by funext T; rw [huniq T]
        right_inv := fun _ => rfl }
    have heval_w : ∀ b : Fin 2,
        (augmentedCircuit witnessComplexPCImpl 2 2).eval
          (augAssign witnessComplexPCImpl (fun _ => true) u0 (fun _ => b)) =
        if b.1 = 0 then 6 * Complex.I else 2 - 4 * Complex.I := by
      intro b
      rw [ProbabilisticCircuit.eval_eq_evalNode_root, ← augOrigIdx_root]
      change (augmentedCircuit witnessComplexPCImpl 2 2).evalNode _
          (augOrigIdx witnessComplexPCImpl 2 2 (8 : Fin 9)) = _
      have hroot_sum := augmentedCircuit_evalNode_sum witnessComplexPCImpl 2 2 (by omega) (by omega)
        (fun _ => true) u0 (fun _ => b) (8 : Fin 9) witnessComplexPCImpl.isReachable_root
        [(1 + Complex.I, ⟨4, by dsimp; decide⟩), (1 - Complex.I, ⟨5, by dsimp; decide⟩),
          (2, ⟨6, by dsimp; decide⟩), (Complex.I, ⟨7, by dsimp; decide⟩)] rfl rfl
      rw [hroot_sum]
      have hr4 : witnessComplexPCImpl.IsReachable (4 : Fin 9) :=
        witnessComplexPCImpl.isReachable_tail witnessComplexPCImpl.isReachable_root
          ((witnessComplexPCImpl.isChild_sum_iff rfl).mpr ⟨_, List.mem_cons_self, rfl⟩)
      have hr5 : witnessComplexPCImpl.IsReachable (5 : Fin 9) :=
        witnessComplexPCImpl.isReachable_tail witnessComplexPCImpl.isReachable_root
          ((witnessComplexPCImpl.isChild_sum_iff rfl).mpr
            ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
      have hr0 : witnessComplexPCImpl.IsReachable (0 : Fin 9) :=
        witnessComplexPCImpl.isReachable_tail hr4
          ((witnessComplexPCImpl.isChild_prod_iff rfl).mpr ⟨_, List.mem_cons_self, rfl⟩)
      have hr2 : witnessComplexPCImpl.IsReachable (2 : Fin 9) :=
        witnessComplexPCImpl.isReachable_tail hr4
          ((witnessComplexPCImpl.isChild_prod_iff rfl).mpr
            ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
      have hr3 : witnessComplexPCImpl.IsReachable (3 : Fin 9) :=
        witnessComplexPCImpl.isReachable_tail hr5
          ((witnessComplexPCImpl.isChild_prod_iff rfl).mpr
            ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
      have h0 : (augmentedCircuit witnessComplexPCImpl 2 2).evalNode
          (augAssign witnessComplexPCImpl (fun _ => true) u0 (fun _ => b))
          (augOrigIdx witnessComplexPCImpl 2 2 (0 : Fin 9)) = 1 + Complex.I := by
        rw [augmentedCircuit_evalNode_input witnessComplexPCImpl 2 2 _ _ _ (0 : Fin 9) hr0 _ _ rfl]
        simp
      have h2 : (augmentedCircuit witnessComplexPCImpl 2 2).evalNode
          (augAssign witnessComplexPCImpl (fun _ => true) u0 (fun _ => b))
          (augOrigIdx witnessComplexPCImpl 2 2 (2 : Fin 9)) = 3 := by
        rw [augmentedCircuit_evalNode_input witnessComplexPCImpl 2 2 _ _ _ (2 : Fin 9) hr2 _ _ rfl]
        simp
      have h3 : (augmentedCircuit witnessComplexPCImpl 2 2).evalNode
          (augAssign witnessComplexPCImpl (fun _ => true) u0 (fun _ => b))
          (augOrigIdx witnessComplexPCImpl 2 2 (3 : Fin 9)) = 1 - 2 * Complex.I := by
        rw [augmentedCircuit_evalNode_input witnessComplexPCImpl 2 2 _ _ _ (3 : Fin 9) hr3 _ _ rfl]
        simp
      have h4 : (augmentedCircuit witnessComplexPCImpl 2 2).evalNode
          (augAssign witnessComplexPCImpl (fun _ => true) u0 (fun _ => b))
          (augOrigIdx witnessComplexPCImpl 2 2 (4 : Fin 9)) = 3 + 3 * Complex.I := by
        rw [augmentedCircuit_evalNode_prod witnessComplexPCImpl 2 2 _ _ _ (4 : Fin 9) hr4 _ rfl]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        change (augmentedCircuit witnessComplexPCImpl 2 2).evalNode _
            (augOrigIdx witnessComplexPCImpl 2 2 (0 : Fin 9)) *
          (augmentedCircuit witnessComplexPCImpl 2 2).evalNode _
            (augOrigIdx witnessComplexPCImpl 2 2 (2 : Fin 9)) = _
        rw [h0, h2]; ring
      have h5 : (augmentedCircuit witnessComplexPCImpl 2 2).evalNode
          (augAssign witnessComplexPCImpl (fun _ => true) u0 (fun _ => b))
          (augOrigIdx witnessComplexPCImpl 2 2 (5 : Fin 9)) = 3 - Complex.I := by
        rw [augmentedCircuit_evalNode_prod witnessComplexPCImpl 2 2 _ _ _ (5 : Fin 9) hr5 _ rfl]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        change (augmentedCircuit witnessComplexPCImpl 2 2).evalNode _
            (augOrigIdx witnessComplexPCImpl 2 2 (0 : Fin 9)) *
          (augmentedCircuit witnessComplexPCImpl 2 2).evalNode _
            (augOrigIdx witnessComplexPCImpl 2 2 (3 : Fin 9)) = _
        rw [h0, h3]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination -2 * hI2
      fin_cases b
      · simp only [Fin.zero_eta, Fin.val_zero, zero_mul, add_zero, ↓reduceIte, u0,
          List.getElem_cons_zero]
        exact (congrArg ((1 + Complex.I) * ·) h4).trans (by
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination 3 * hI2)
      · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, u0, List.getElem_cons_succ]
        exact (congrArg ((1 - Complex.I) * ·) h5).trans (by
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination hI2)
    have hsum_u0 :
        (∑ wA : SumScope witnessComplexPCImpl → Fin 2,
          (augmentedCircuit witnessComplexPCImpl 2 2).eval
            (augAssign witnessComplexPCImpl (fun _ => true) u0 wA)) = 2 + 2 * Complex.I := by
      rw [← Fintype.sum_equiv eW.symm _ _ (fun _ => rfl), Fin.sum_univ_two]
      change (augmentedCircuit witnessComplexPCImpl 2 2).eval
          (augAssign witnessComplexPCImpl (fun _ => true) u0 (fun _ => 0)) +
        (augmentedCircuit witnessComplexPCImpl 2 2).eval
          (augAssign witnessComplexPCImpl (fun _ => true) u0 (fun _ => 1)) = 2 + 2 * Complex.I
      rw [heval_w 0, heval_w 1]
      norm_num
      ring
    have hne : (2 + 2 * Complex.I : ℂ) ≠ 0 := by
      intro h; have hre := congrArg Complex.re h; norm_num at hre
    have hterm_pos : 0 < ‖∑ wA : SumScope witnessComplexPCImpl → Fin 2,
        (augmentedCircuit witnessComplexPCImpl 2 2).eval
          (augAssign witnessComplexPCImpl (fun _ => true) u0 wA)‖ ^ 2 := by
      rw [hsum_u0]; exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum
        (f := fun uA : SumScope witnessComplexPCImpl → Fin 2 =>
          ‖∑ wA : SumScope witnessComplexPCImpl → Fin 2,
            (augmentedCircuit witnessComplexPCImpl 2 2).eval
              (augAssign witnessComplexPCImpl (fun _ => true) uA wA)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ u0))
  have hZpos : 0 < ∑ y : Fin 2 → Bool, inceptionUnnorm witnessComplexPC 2 2 y :=
    lt_of_lt_of_le hpos_tt
      (Finset.single_le_sum (f := fun y : Fin 2 → Bool => inceptionUnnorm witnessComplexPC 2 2 y)
        (fun y _ => inceptionUnnorm_nonneg witnessComplexPC 2 2 y)
        (Finset.mem_univ (fun _ : Fin 2 => true)))
  exact ⟨haug, hpos_tt, hthm, inceptionProb_nonneg_and_sum witnessComplexPC 2 2 hZpos⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Special Case 1
(`inception_monotone_recovery`, `K_W = 1`, `K_U = 4`) and `monotoneProb_nonneg_and_sum`. -/
theorem witness_inception_monotone_recovery :
    (sqNormMonotoneCircuit witnessComplexPC).IsMonotone ∧
    (sqNormMonotoneCircuit witnessComplexPC).IsStructuredDecomposable ∧
    (sqNormMonotoneCircuit witnessComplexPC).size = witnessComplexPC.size ∧
    (∀ x, (sqNormMonotoneCircuit witnessComplexPC).eval x =
      inceptionUnnorm witnessComplexPC 4 1 x) ∧
    ((∀ x, 0 ≤ monotoneProb (sqNormMonotoneCircuit witnessComplexPC) x) ∧
     (∑ x : Fin 2 → Bool, monotoneProb (sqNormMonotoneCircuit witnessComplexPC) x) = 1) := by
  have hrec : ∀ x, (sqNormMonotoneCircuit witnessComplexPC).eval x =
      inceptionUnnorm witnessComplexPC 4 1 x :=
    inception_monotone_recovery witnessComplexPC 4 (by omega) witness_isStructuredDecomposable
      witness_isAlternating witness_hasProperInternalNodes witness_hasUnivariateInputs
      witness_hasUniformSumDegree witness_hasSumConsistentProdChildren
  have hmono := sqNormMonotoneCircuit_isMonotone witnessComplexPC
  have hZpos : 0 < (sqNormMonotoneCircuit witnessComplexPC).partitionFunc := by
    rw [ProbabilisticCircuit.partitionFunc_eq_sum]
    have hpos_tt : 0 < (sqNormMonotoneCircuit witnessComplexPC).eval (fun _ => true) := by
      rw [hrec (fun _ => true)]
      change 0 < inceptionUnnorm witnessComplexPCImpl 4 1 (fun _ => true)
      rw [inceptionUnnorm_eq]
      let u0 : SumScope witnessComplexPCImpl → Fin 4 := fun _ => 0
      have heval0 : (augmentedCircuit witnessComplexPCImpl 4 1).eval
          (augAssign witnessComplexPCImpl (fun _ => true) u0 (fun _ => 0)) = 6 * Complex.I := by
        rw [ProbabilisticCircuit.eval_eq_evalNode_root, ← augOrigIdx_root]
        change (augmentedCircuit witnessComplexPCImpl 4 1).evalNode _
            (augOrigIdx witnessComplexPCImpl 4 1 (8 : Fin 9)) = _
        rw [augmentedCircuit_evalNode_sum witnessComplexPCImpl 4 1 (by omega) (by omega)
          (fun _ => true) u0 (fun _ => 0) (8 : Fin 9) witnessComplexPCImpl.isReachable_root
          [(1 + Complex.I, ⟨4, by dsimp; decide⟩), (1 - Complex.I, ⟨5, by dsimp; decide⟩),
            (2, ⟨6, by dsimp; decide⟩), (Complex.I, ⟨7, by dsimp; decide⟩)] rfl rfl]
        have hr4 : witnessComplexPCImpl.IsReachable (4 : Fin 9) :=
          witnessComplexPCImpl.isReachable_tail witnessComplexPCImpl.isReachable_root
            ((witnessComplexPCImpl.isChild_sum_iff rfl).mpr ⟨_, List.mem_cons_self, rfl⟩)
        have hr0 : witnessComplexPCImpl.IsReachable (0 : Fin 9) :=
          witnessComplexPCImpl.isReachable_tail hr4
            ((witnessComplexPCImpl.isChild_prod_iff rfl).mpr ⟨_, List.mem_cons_self, rfl⟩)
        have hr2 : witnessComplexPCImpl.IsReachable (2 : Fin 9) :=
          witnessComplexPCImpl.isReachable_tail hr4
            ((witnessComplexPCImpl.isChild_prod_iff rfl).mpr
              ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
        simp only [Fin.val_zero, zero_mul, add_zero, u0, List.getElem_cons_zero]
        change (1 + Complex.I) * (augmentedCircuit witnessComplexPCImpl 4 1).evalNode _
            (augOrigIdx witnessComplexPCImpl 4 1 (4 : Fin 9)) = _
        rw [augmentedCircuit_evalNode_prod witnessComplexPCImpl 4 1 _ _ _ (4 : Fin 9) hr4 _ rfl]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        change (1 + Complex.I) * ((augmentedCircuit witnessComplexPCImpl 4 1).evalNode _
            (augOrigIdx witnessComplexPCImpl 4 1 (0 : Fin 9)) *
          (augmentedCircuit witnessComplexPCImpl 4 1).evalNode _
            (augOrigIdx witnessComplexPCImpl 4 1 (2 : Fin 9))) = _
        rw [augmentedCircuit_evalNode_input witnessComplexPCImpl 4 1 _ _ _ (0 : Fin 9) hr0 _ _ rfl,
          augmentedCircuit_evalNode_input witnessComplexPCImpl 4 1 _ _ _ (2 : Fin 9) hr2 _ _ rfl]
        simp only [↓reduceIte]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination 3 * hI2
      have hterm : 0 < ‖∑ wA : SumScope witnessComplexPCImpl → Fin 1,
          (augmentedCircuit witnessComplexPCImpl 4 1).eval
            (augAssign witnessComplexPCImpl (fun _ => true) u0 wA)‖ ^ 2 := by
        rw [Fintype.sum_unique]
        have hd : (default : SumScope witnessComplexPCImpl → Fin 1) = fun _ => 0 := by
          funext T; exact Fin.eq_zero _
        rw [hd, heval0]
        have hne : (6 * Complex.I : ℂ) ≠ 0 := by
          intro h; have him := congrArg Complex.im h; norm_num at him
        exact sq_pos_of_pos (norm_pos_iff.mpr hne)
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum
          (f := fun uA : SumScope witnessComplexPCImpl → Fin 4 =>
            ‖∑ wA : SumScope witnessComplexPCImpl → Fin 1,
              (augmentedCircuit witnessComplexPCImpl 4 1).eval
                (augAssign witnessComplexPCImpl (fun _ => true) uA wA)‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ u0))
    exact lt_of_lt_of_le hpos_tt
      (Finset.single_le_sum
        (f := fun y : Fin 2 → Bool => (sqNormMonotoneCircuit witnessComplexPC).eval y)
        (fun y _ =>
          (sqNormMonotoneCircuit witnessComplexPC).eval_nonneg_of_isMonotone hmono y)
        (Finset.mem_univ (fun _ : Fin 2 => true)))
  exact ⟨hmono, sqNormMonotoneCircuit_isStructuredDecomposable witnessComplexPC
    witness_isStructuredDecomposable, sqNormMonotoneCircuit_size witnessComplexPC, hrec,
    monotoneProb_nonneg_and_sum (sqNormMonotoneCircuit witnessComplexPC) hmono hZpos⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Special Case 2
(`inception_squared_recovery`, `K_U = 1`, `K_W = 4`), with `inceptionUnnorm = ‖eval‖^2 > 0`. -/
theorem witness_inception_squared_recovery :
    (∀ x, inceptionUnnorm witnessComplexPC 1 4 x = ‖witnessComplexPC.eval x‖ ^ 2) ∧
    0 < inceptionUnnorm witnessComplexPC 1 4 (fun _ => true) := by
  have hrec : ∀ x, inceptionUnnorm witnessComplexPC 1 4 x = ‖witnessComplexPC.eval x‖ ^ 2 :=
    inception_squared_recovery witnessComplexPC 4 (by omega) witness_isStructuredDecomposable
      witness_isAlternating witness_hasProperInternalNodes witness_hasUnivariateInputs
      witness_hasUniformSumDegree witness_hasSumConsistentProdChildren
  refine ⟨hrec, ?_⟩
  rw [hrec]
  exact sq_pos_of_pos (norm_pos_iff.mpr witnessComplexPC_eval_true_ne_zero)

/-- Unconditional non-degenerate witness for the Appendix B complex log-sum-exp identity
(`complexLogSumExp_spec` and `complexLogSumExpArg_mem_Ioc`) on `1 + 2i ≠ 0`. -/
theorem witness_complexLogSumExp :
    let u : Fin 2 → ℝ := ![0, Real.log 2]
    let v : Fin 2 → ℝ := ![0, Real.pi / 2]
    let hs : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    (∑ k : Fin 2, Complex.exp ((u k : ℝ) + (v k : ℝ) * Complex.I)) = 1 + 2 * Complex.I ∧
    Complex.exp ((complexLogSumExpMod Finset.univ hs u v : ℝ) +
      (complexLogSumExpArg Finset.univ hs u v : ℝ) * Complex.I) = 1 + 2 * Complex.I ∧
    complexLogSumExpArg Finset.univ hs u v ∈ Set.Ioc (-Real.pi) Real.pi := by
  intro u v hs
  have hsum : (∑ k : Fin 2, Complex.exp ((u k : ℝ) + (v k : ℝ) * Complex.I)) =
      1 + 2 * Complex.I := by
    rw [Fin.sum_univ_two]
    simp only [u, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_zero, zero_mul, add_zero, Complex.exp_zero]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]
  have hne : (∑ k : Fin 2, Complex.exp ((u k : ℝ) + (v k : ℝ) * Complex.I)) ≠ 0 := by
    rw [hsum]
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  exact ⟨hsum,
    (complexLogSumExp_spec Finset.univ hs u v hne).trans hsum,
    complexLogSumExpArg_mem_Ioc Finset.univ hs u v⟩

end ConcreteCircuitWitness

end Papers.arxiv_2408_00876

end
