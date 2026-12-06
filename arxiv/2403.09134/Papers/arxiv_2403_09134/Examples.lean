module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Gurumukhani, Ramamohan Paturi, Pavel
   Pudlák, Michael Saks, Navid Talebanfard, "Local Enumeration and Majority Lower Bounds",
   arXiv:2403.09134, https://arxiv.org/abs/2403.09134. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09134.BoundedNegations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Witnesses and Non-Vacuity Examples

This module provides compiling witnesses for the collegial notes recorded in
`Papers/arxiv_2403_09134/README.md` (`## Formalization Notes`), together with joint non-vacuity
witnesses on non-degenerate finite instances for Theorem 1, the `Σ^3_3` Majority Corollary, and
Theorem 2.
-/

public section

namespace Papers.arxiv_2403_09134

open Cslib Cslib.BitString Cslib.Circuits.Boolean Cslib.Logic.PL Finset

section FormalizationNoteWitnesses

/-- Witness for `sections/3positivesat.tex:8`: the printed sign `+` in
`-x log_2 x + (1 - x) log_2 (1 - x)` vanishes at `x = 1/2`, whereas `binEntropyBits (1/2) = 1`. -/
theorem witness_binEntropy_sign_typo :
    -((1 / 2 : ℝ) * (Real.log (1 / 2) / Real.log 2)) +
      (1 - 1 / 2) * (Real.log (1 - 1 / 2) / Real.log 2) = 0 ∧
    binEntropyBits (1 / 2) = 1 :=
  ⟨by rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]; ring, binEntropyBits_half⟩

/-- Witness for `sections/introduction.tex:178` (`thm:main-result` at `t = n / 2`): for every
`m ≥ 1` (`n = 2 * m`), the exact bound `3^(m/3) * M'(m, 2m/3) = ((8 + 5 * √3)^(1/6))^(2m)`
strictly exceeds `1.598^(2m)` while remaining strictly below `1.5982^(2m)`. -/
theorem witness_enum3_half_rounding {m : ℕ} (hm : 0 < m) :
    (1.598 : ℝ) ^ (2 * m) <
      (3 : ℝ) ^ ((m : ℝ) / 3) * mPrimeReal (m : ℝ) (2 * (m : ℝ) / 3) ∧
    (3 : ℝ) ^ ((m : ℝ) / 3) * mPrimeReal (m : ℝ) (2 * (m : ℝ) / 3) <
      (1.5982 : ℝ) ^ (2 * m) := by
  rw [monotone_bound_at_half_exact]
  have hm2 : 0 < 2 * m := by omega
  exact ⟨pow_lt_pow_left₀ enum3_half_base_bounds.1 (by norm_num) hm2.ne',
    pow_lt_pow_left₀ enum3_half_base_bounds.2 (by linarith [enum3_half_base_bounds.1]) hm2.ne'⟩

/-- Witness for `sections/non-monotone.tex:104` (`lemma:double-marking-weight`): using uniform
weight `W^+(P)` instead of path weight `W(P)` fails on a 2-child root node, where `σ(P) = 1`
while `λ^{W^+(P) + W_{\ge 2}(P)} = λ < 1`. -/
theorem witness_double_marking_uniform_weight_fails :
    let T : LTree (Fin 2) := .node [(0, .leaf false), (1, .leaf false)]
    have hV : ValidPath T [0] := ⟨by simp, trivial⟩
    lam ^ (shootUniformWeight T [0] + pathDoubleWeight T [0] hV) < survivalProb T [0] := by
  intro T hV
  have hsh : shootLevels T [0] = [[0, 1]] := by
    dsimp only [T]
    rw [shootLevels_node_cons]
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.zero_lt_succ,
      ↓reduceDIte, List.map_cons, List.map_nil, List.get_eq_getElem, List.getElem_cons_zero,
      shootLevels_nil]
  have hW : shootUniformWeight T [0] = 1 := by
    rw [shootUniformWeight_eq, shootWeight_eq, shootEdgeCount_eq, hsh]
    simp [shootWeightOfLevels_cons, shootWeightOfLevels_nil]
  have hD : pathDoubleWeight T [0] hV = 0 := by
    rw [pathDoubleWeight_eq_card]
    have hemp : (Finset.univ.filter fun k : Fin ([0] : List ℕ).length ↦
        2 ≤ edgeMarkCountAlongPath T [0] hV k) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_le]
      rw [edgeMarkCountAlongPath_eq_card]
      have h0 : (Finset.univ.filter fun j : Fin ([0] : List ℕ).length ↦
          j < k ∧ (pathLabels T [0]).get (k.cast (length_pathLabels hV).symm) ∈
            (shootLevels T [0]).get (j.cast (length_shootLevels hV).symm)) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        have hj := j.isLt
        have hk := k.isLt
        simp only [List.length_singleton] at hj hk
        have : j.val < k.val := h.1
        omega
      rw [h0, Finset.card_empty]
      omega
    rw [hemp, Finset.card_empty]
  have hprob : survivalProb T [0] = 1 := by
    have hKX : IsKXTree 3 1 T := by
      rw [isKXTree_iff, isKXTreeAux_node]
      refine ⟨by simp, by simp, by decide, by omega, ?_⟩
      rintro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [isKXTreeAux_leaf_false]
    rw [survivalProb_eq_prod hKX hV]
    have h1 : ∀ j : Fin ([0] : List ℕ).length, (markedAlongPath T [0] hV j).card = 0 := by
      intro j
      have h0 : markedAlongPath T [0] hV j = ∅ := by
        ext k
        simp only [mem_markedAlongPath, Finset.notMem_empty, iff_false]
        intro h
        have hj := j.isLt; have hk := k.isLt
        simp only [List.length_singleton] at hj hk
        have : j.val < k.val := h.1
        omega
      rw [h0, Finset.card_empty]
    simp [h1]
  rw [hW, hD, hprob, add_zero, pow_one]
  exact lam_lt_one

/-- Witness for `sections/non-monotone.tex:543, 549`: at `(w, d, y) = (0, 2, 1)`, `H_1 < H_2..H_5`
(so `H_1` must be included in `H`), and at `(w, d, y) = (3, 2, 1)` (where `d < w ≤ d + y`),
`H_2 < H_1` (so region `Q_1` is `w ≤ d`, not `w ≤ d + y`). -/
theorem witness_H_envelope_and_Q1 :
    H1 0 2 1 < H2 0 2 1 ∧ H2 3 2 1 < H1 3 2 1 := by
  constructor
  · have hle := (H1_le_H2_iff 0 2 1).mpr (by omega)
    have hne : H1 0 2 1 ≠ H2 0 2 1 := by
      intro heq
      have hdiv := H1_div_H2 0 2 1
      rw [heq, div_self (H2_pos 0 2 1).ne'] at hdiv
      have hgt : 1 < (2 + lam) / (1 + 2 * lam) :=
        (one_lt_div one_add_two_lam_pos).mpr two_add_lam_gt_one_add_two_lam
      have hlt : ((2 + lam) / (1 + 2 * lam)) ^ ((-2 : ℤ)) < 1 := by
        rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
        exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hgt (by norm_num))
      linarith
    exact lt_of_le_of_ne hle hne
  · have hnot : ¬ (H1 3 2 1 ≤ H2 3 2 1) := by
      rw [H1_le_H2_iff]; omega
    exact lt_of_not_ge hnot

end FormalizationNoteWitnesses

section NonVacuityExamples

/-- Non-degenerate `Σ^3_3` circuit of 6 CNFs computing `Cslib.majority 4`. -/
def maj4Sigma3Circuit : AltFormula 4 3 :=
  [ [[(0, true)], [(1, true)]],
    [[(0, true)], [(2, true)]],
    [[(0, true)], [(3, true)]],
    [[(1, true)], [(2, true)]],
    [[(1, true)], [(3, true)]],
    [[(2, true)], [(3, true)]] ]

/-- Joint non-vacuity witness for `sigma3_3_majority_lower_bound_even` and
`sigma3_3_majority_lower_bound_all`. -/
theorem joint_nonvacuity_majority_sigma3 :
    IsSigma3k 3 maj4Sigma3Circuit ∧
    ComputesSigma3 maj4Sigma3Circuit (majority 4) ∧
    maj4Sigma3Circuit.length = 6 := by
  refine ⟨?_, ?_, rfl⟩
  · intro F hF c hc
    simp only [maj4Sigma3Circuit, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl <;>
        decide)
  · intro x
    rw [Bool.eq_iff_iff, eval_or_altFormula3_eq_true_iff, majority_eq_true_iff]
    simp only [maj4Sigma3Circuit, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk, Bool.or_false, Bool.and_true, Bool.and_eq_true, beq_true]
    have hwt : weight x =
        (if x 0 then 1 else 0) + (if x 1 then 1 else 0) +
        (if x 2 then 1 else 0) + (if x 3 then 1 else 0) := by
      rw [weight_eq_sum_toNat, Fin.sum_univ_four]
      cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> decide
    rw [hwt]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> decide

/-- Non-degenerate uniform monotone 3-CNF on `Fin 6` with `τ(F) = 2` and `#Γ(F) = 9 > 1`. -/
def example3CNF6 : CNF (Fin 6) :=
  [ [(0, true), (1, true), (2, true)],
    [(3, true), (4, true), (5, true)] ]

/-- Joint non-vacuity witness for Theorem 1 (`enum3_main_theorem`), `pess_nonmonotone_ntran`, and
`monotone_theorem1`. -/
theorem joint_nonvacuity_theorem1 :
    IsUniformKCNF 3 example3CNF6 ∧
    IsMonotoneCNF example3CNF6 ∧
    example3CNF6.Satisfiable ∧
    transversalNumber example3CNF6 = 2 ∧
    2 * transversalNumber example3CNF6 ≤ 6 ∧
    2 ≤ numMinTransversals example3CNF6 := by
  have hUnif : IsUniformKCNF 3 example3CNF6 := by
    intro c hc
    simp only [example3CNF6, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact ⟨rfl, by rw [clauseDistinctVars_iff]; decide⟩
  have hMono : IsMonotoneCNF example3CNF6 := by
    intro c hc l hl
    simp only [example3CNF6, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl;
        rcases hl with rfl | rfl | rfl <;> rfl)
  have hTr03 : IsTransversal example3CNF6 ({0, 3} : Finset (Fin 6)) := by
    rw [isTransversal_iff_eval]; unfold example3CNF6; decide
  have hTr14 : IsTransversal example3CNF6 ({1, 4} : Finset (Fin 6)) := by
    rw [isTransversal_iff_eval]; unfold example3CNF6; decide
  have hSat : example3CNF6.Satisfiable := ⟨assignmentOfFinset {0, 3}, hTr03⟩
  have hτ : transversalNumber example3CNF6 = 2 := by
    refine transversalNumber_eq_of_bounds (fun S hS ↦ ?_) ⟨{0, 3}, hTr03, by decide⟩
    rw [isTransversal_monotone_iff hMono] at hS
    obtain ⟨v₁, hv₁m, hv₁S⟩ := hS [(0, true), (1, true), (2, true)] (by simp [example3CNF6])
    obtain ⟨v₂, hv₂m, hv₂S⟩ := hS [(3, true), (4, true), (5, true)] (by simp [example3CNF6])
    have hne : v₁ ≠ v₂ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, and_true] at hv₁m hv₂m
      rcases hv₁m with rfl | rfl | rfl <;> rcases hv₂m with rfl | rfl | rfl <;> decide
    have hsub : ({v₁, v₂} : Finset (Fin 6)) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hv₁S
      · rw [Finset.mem_singleton.mp hx']; exact hv₂S
    calc
      2 = ({v₁, v₂} : Finset (Fin 6)).card := (Finset.card_pair hne).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have hnum : 2 ≤ numMinTransversals example3CNF6 := by
    rw [numMinTransversals_eq_card]
    have hsub : ({({0, 3} : Finset (Fin 6)), {1, 4}} : Finset (Finset (Fin 6))) ⊆
        minTransversals example3CNF6 := by
      intro S hS
      rw [mem_minTransversals, hτ]
      rcases Finset.mem_insert.mp hS with rfl | hS'
      · exact ⟨hTr03, by decide⟩
      · rw [Finset.mem_singleton.mp hS']; exact ⟨hTr14, by decide⟩
    have hne : ({0, 3} : Finset (Fin 6)) ≠ {1, 4} := by decide
    calc
      2 = ({({0, 3} : Finset (Fin 6)), {1, 4}} : Finset (Finset (Fin 6))).card :=
        (Finset.card_pair hne).symm
      _ ≤ (minTransversals example3CNF6).card := Finset.card_le_card hsub
  exact ⟨hUnif, hMono, hSat, hτ, by omega, hnum⟩

/-- Arbitrary-width CNF on `Fin 5` containing a width-5 clause (`> 3`) with `≤ 3` positive literals
and a non-empty minimal satisfying assignment. -/
def exampleWidth5PosCNF : CNF (Fin 5) :=
  [ [(0, true), (1, true), (2, true), (3, false), (4, false)],
    [(3, true), (4, true)] ]

/-- Joint non-vacuity witness for Theorem 2 (`thm_enum3negate_pos`). -/
theorem joint_nonvacuity_bounded_pos :
    HasBoundedPosLiterals 3 exampleWidth5PosCNF ∧
    (∃ c ∈ exampleWidth5PosCNF, 3 < c.length) ∧
    IsMinimalSat exampleWidth5PosCNF (assignmentOfFinset ({3} : Finset (Fin 5))) := by
  refine ⟨?_, ⟨[(0, true), (1, true), (2, true), (3, false), (4, false)],
    by simp [exampleWidth5PosCNF], by decide⟩, ?_⟩
  · intro c hc
    simp only [exampleWidth5PosCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  · rw [isMinimalSat_iff, finsetOfAssignment_assignmentOfFinset, isMinimalTransversal_iff]
    refine ⟨by rw [isTransversal_iff_eval]; unfold exampleWidth5PosCNF; decide, fun T hT hTtr ↦ ?_⟩
    have hT0 : T = ∅ := by
      have hcard : T.card < ({3} : Finset (Fin 5)).card := Finset.card_lt_card hT
      simp only [Finset.card_singleton, Nat.lt_one_iff, Finset.card_eq_zero] at hcard
      exact hcard
    subst hT0
    have hfalse : exampleWidth5PosCNF.eval (assignmentOfFinset (∅ : Finset (Fin 5))) = false := by
      unfold exampleWidth5PosCNF; decide
    exact Bool.noConfusion (hfalse.symm.trans hTtr)

end NonVacuityExamples

end Papers.arxiv_2403_09134
