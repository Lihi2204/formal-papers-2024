module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhui Zhu, Samik Basu, A. Pavan,
   "Regularized Unconstrained Weakly Submodular Maximization", arXiv:2408.04620,
   https://arxiv.org/abs/2408.04620, DOI: https://doi.org/10.1145/3627673.3679651. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04620.AlgorithmUP
public import Papers.arxiv_2408_04620.AlgorithmUPQuery
public import Papers.arxiv_2408_04620.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Submodular (`γ = 1`) Counterexamples for Literal Intermediate Claims

This module constructs two small finite counterexamples showing that two intermediate statements in
`arXiv:2408.04620` fail as literally stated even when `f` is monotone submodular (`γ = 1`),
explaining why `Papers.arxiv_2408_04620.SubmodularUP` uses a repaired marginal-gain recurrence
and `Papers.arxiv_2408_04620.CaseAnalysis` makes the line-1086 case-split hypothesis explicit:

1. **4-element weighted-coverage submodular instance (`ce4`, `γ = 1`, `ε = 9/10`)**: refutes the
   literal statement of **Lemma 2 (`lem:marginal-gain`, `main.tex:886-892`)** because element `2`
   is evicted at line 18 after two failed evaluations (`not_lemma_marginal_gain_submodular`).
2. **3-element modular instance (`ce3`, `γ = 1`, `ε = 1/10`)**: refutes the literal statement of
   **Corollary 7 (`col:lower-opt`, `main.tex:1075-1082`)** without the proof's line-1086
   case-split hypothesis (`not_corollary_lower_opt_unrestricted`).

## Main results

* `not_lemma_marginal_gain_submodular`: refutation of literal Lemma 2 even for submodular `f`.
* `not_corollary_lower_opt_unrestricted`: refutation of unrestricted Corollary 7 even for modular
  `f`.
-/

public section

namespace Papers.arxiv_2408_04620

open Cslib.Algorithms.Lean.Submodular

/-! ## Counterexample 2: 4-Element Submodular Instance (`γ = 1`, `ε = 9/10`, Line-18 Eviction) -/

private def ce4Cov : Fin 4 → Finset (Fin 4)
  | ⟨0, _⟩ => {0}
  | ⟨1, _⟩ => {1}
  | ⟨2, _⟩ => {0, 1, 2}
  | ⟨3, _⟩ => {3}

private def ce4Wt : Fin 4 → ℝ := ![91000, 8190, 810, 20]

private def ce4F (S : Finset (Fin 4)) : ℝ := weightedCoverage ce4Cov ce4Wt S

private def ce4W : Fin 4 → ℝ := ![9, 9, 10, 10]

private def ce4Opt : Finset (Fin 4) := {2, 3}

private theorem ce4F_formula (S : Finset (Fin 4)) :
    ce4F S =
      (if (0 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S then (91000 : ℝ) else 0) +
      (if (1 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S then 8190 else 0) +
      (if (2 : Fin 4) ∈ S then 810 else 0) +
      (if (3 : Fin 4) ∈ S then 20 else 0) := by
  have hcov : S.biUnion ce4Cov =
      (Finset.univ : Finset (Fin 4)).filter fun x =>
        (x = 0 ∧ ((0 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S)) ∨
        (x = 1 ∧ ((1 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S)) ∨
        (x = 2 ∧ (2 : Fin 4) ∈ S) ∨
        (x = 3 ∧ (3 : Fin 4) ∈ S) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases x
    · constructor
      · rintro ⟨u, huS, hu⟩
        fin_cases u <;> simp [ce4Cov] at hu
        · exact Or.inl ⟨rfl, Or.inl huS⟩
        · exact Or.inl ⟨rfl, Or.inr huS⟩
      · rintro (⟨_, h0 | h2⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · exact ⟨0, h0, by decide⟩
        · exact ⟨2, h2, by decide⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
    · constructor
      · rintro ⟨u, huS, hu⟩
        fin_cases u <;> simp [ce4Cov] at hu
        · exact Or.inr (Or.inl ⟨rfl, Or.inl huS⟩)
        · exact Or.inr (Or.inl ⟨rfl, Or.inr huS⟩)
      · rintro (⟨h, _⟩ | ⟨_, h1 | h2⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · exact absurd h (by decide)
        · exact ⟨1, h1, by decide⟩
        · exact ⟨2, h2, by decide⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
    · constructor
      · rintro ⟨u, huS, hu⟩
        fin_cases u <;> simp [ce4Cov] at hu
        exact Or.inr (Or.inr (Or.inl ⟨rfl, huS⟩))
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h2⟩ | ⟨h, _⟩)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact ⟨2, h2, by decide⟩
        · exact absurd h (by decide)
    · constructor
      · rintro ⟨u, huS, hu⟩
        fin_cases u <;> simp [ce4Cov] at hu
        exact Or.inr (Or.inr (Or.inr ⟨rfl, huS⟩))
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h3⟩)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact ⟨3, h3, by decide⟩
  unfold ce4F weightedCoverage
  rw [hcov, Finset.sum_filter, Fin.sum_univ_four]
  have h01 : ((0 : Fin 4) = 1) = False := by decide
  have h02 : ((0 : Fin 4) = 2) = False := by decide
  have h03 : ((0 : Fin 4) = 3) = False := by decide
  have h10 : ((1 : Fin 4) = 0) = False := by decide
  have h12 : ((1 : Fin 4) = 2) = False := by decide
  have h13 : ((1 : Fin 4) = 3) = False := by decide
  have h20 : ((2 : Fin 4) = 0) = False := by decide
  have h21 : ((2 : Fin 4) = 1) = False := by decide
  have h23 : ((2 : Fin 4) = 3) = False := by decide
  have h30 : ((3 : Fin 4) = 0) = False := by decide
  have h31 : ((3 : Fin 4) = 1) = False := by decide
  have h32 : ((3 : Fin 4) = 2) = False := by decide
  simp only [h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32, false_and, or_false,
    false_or, true_and, ce4Wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private theorem ce4Opt_isOptimal : IsOptimalSet ce4F ce4W ce4Opt := by
  rw [isOptimalSet_iff]
  have hc : ∀ S : Finset (Fin 4), modularCost ce4W S =
      (if (0 : Fin 4) ∈ S then (9 : ℝ) else 0) +
      (if (1 : Fin 4) ∈ S then 9 else 0) +
      (if (2 : Fin 4) ∈ S then 10 else 0) +
      (if (3 : Fin 4) ∈ S then 10 else 0) := by
    intro S
    have hfilt : S = (Finset.univ : Finset (Fin 4)).filter (· ∈ S) := by ext x; simp
    rw [modularCost_eq_sum]
    conv_lhs => rw [hfilt]
    rw [Finset.sum_filter, Fin.sum_univ_four]
    simp [ce4W]
  have hopt_val : profit ce4F ce4W ce4Opt = 100000 := by
    rw [profit_eq_sub, ce4F_formula ce4Opt, hc ce4Opt]
    simp [ce4Opt]
    norm_num
  intro S
  rw [hopt_val, profit_eq_sub, ce4F_formula S, hc S]
  by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
    by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
    simp [h0, h1, h2, h3] <;> norm_num

private theorem ce4_upEvalLimit_bounds :
    (1 : ℝ) ≤ upEvalLimit 4 1 (9 / 10) ∧ upEvalLimit 4 1 (9 / 10) < 2 := by
  constructor
  · rw [le_upEvalLimit_iff (by norm_num : (0 : ℝ) < 9 / 10)]
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
      rw [Real.exp_neg] at h1
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at hmul
      linarith
    have hexp1 : Real.exp 1 ≤ 4 := by
      calc
        Real.exp (1 : ℝ) = Real.exp ((2 : ℕ) * (1 / 2 : ℝ)) := by norm_num
        _ = (Real.exp (1 / 2 : ℝ)) ^ 2 := Real.exp_nat_mul _ 2
        _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 2
        _ = 4 := by norm_num
    have hlt : Real.exp (9 / 10 : ℝ) < (4 : ℝ) / (1 * (9 / 10 : ℝ)) := by
      have h9 : Real.exp (9 / 10 : ℝ) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hlt
    rw [Real.log_exp] at hlog
    linarith
  · rw [upEvalLimit_lt_iff (by norm_num : (0 : ℝ) < 9 / 10)]
    have hbase : (34 / 25 : ℝ) ≤ Real.exp (9 / 25 : ℝ) := by
      have := Real.add_one_le_exp (9 / 25 : ℝ)
      linarith
    have hpow : (4 : ℝ) / (1 * (9 / 10 : ℝ)) < Real.exp (2 * (9 / 10 : ℝ)) := by
      calc
        (4 : ℝ) / (1 * (9 / 10 : ℝ)) < (34 / 25 : ℝ) ^ 5 := by norm_num
        _ ≤ (Real.exp (9 / 25 : ℝ)) ^ 5 := pow_le_pow_left₀ (by norm_num) hbase 5
        _ = Real.exp ((5 : ℕ) * (9 / 25 : ℝ)) := (Real.exp_nat_mul _ 5).symm
        _ = Real.exp (2 * (9 / 10 : ℝ)) := by norm_num
    have hlog := Real.log_lt_log (by norm_num) hpow
    rwa [Real.log_exp] at hlog

private noncomputable def ce4T0 : UPState (Fin 4) := upInitState ce4F ce4W Finset.univ

private noncomputable def ce4T1 : UPState (Fin 4) :=
  { curSet := insert 0 ce4T0.curSet
    active := (upFilteredActive 1 ce4T0).erase 0
    key := ce4T0.key
    evalCount := Function.update ce4T0.evalCount 0 (ce4T0.evalCount 0 + 1)
    accepted := ce4T0.accepted ++ [⟨0, ce4T0.key 0, ce4T0.curSet⟩]
    removedLow := ce4T0.removedLow ∪ upLowEntries 1 ce4T0
    evicted := ce4T0.evicted
    lastEvalSet := Function.update ce4T0.lastEvalSet 0 ce4T0.curSet }

private noncomputable def ce4T2 : UPState (Fin 4) :=
  { curSet := ce4T1.curSet
    active := upFilteredActive 1 ce4T1
    key := Function.update ce4T1.key 2 (density ce4F ce4W ce4T1.curSet 2)
    evalCount := Function.update ce4T1.evalCount 2 (ce4T1.evalCount 2 + 1)
    accepted := ce4T1.accepted
    removedLow := ce4T1.removedLow ∪ upLowEntries 1 ce4T1
    evicted := ce4T1.evicted
    lastEvalSet := Function.update ce4T1.lastEvalSet 2 ce4T1.curSet }

private noncomputable def ce4T3 : UPState (Fin 4) :=
  { curSet := insert 1 ce4T2.curSet
    active := (upFilteredActive 1 ce4T2).erase 1
    key := ce4T2.key
    evalCount := Function.update ce4T2.evalCount 1 (ce4T2.evalCount 1 + 1)
    accepted := ce4T2.accepted ++ [⟨1, ce4T2.key 1, ce4T2.curSet⟩]
    removedLow := ce4T2.removedLow ∪ upLowEntries 1 ce4T2
    evicted := ce4T2.evicted
    lastEvalSet := Function.update ce4T2.lastEvalSet 1 ce4T2.curSet }

private noncomputable def ce4T4 : UPState (Fin 4) :=
  { curSet := ce4T3.curSet
    active := (upFilteredActive 1 ce4T3).erase 2
    key := Function.update ce4T3.key 2 (density ce4F ce4W ce4T3.curSet 2)
    evalCount := Function.update ce4T3.evalCount 2 (ce4T3.evalCount 2 + 1)
    accepted := ce4T3.accepted
    removedLow := ce4T3.removedLow ∪ upLowEntries 1 ce4T3
    evicted := insert 2 ce4T3.evicted
    lastEvalSet := Function.update ce4T3.lastEvalSet 2 ce4T3.curSet }

private noncomputable def ce4T5 : UPState (Fin 4) :=
  { curSet := insert 3 ce4T4.curSet
    active := (upFilteredActive 1 ce4T4).erase 3
    key := ce4T4.key
    evalCount := Function.update ce4T4.evalCount 3 (ce4T4.evalCount 3 + 1)
    accepted := ce4T4.accepted ++ [⟨3, ce4T4.key 3, ce4T4.curSet⟩]
    removedLow := ce4T4.removedLow ∪ upLowEntries 1 ce4T4
    evicted := ce4T4.evicted
    lastEvalSet := Function.update ce4T4.lastEvalSet 3 ce4T4.curSet }

private theorem ce4_key0_vals :
    ce4T0.key 0 = 91000 / 9 ∧ ce4T0.key 1 = 910 ∧ ce4T0.key 2 = 10000 ∧ ce4T0.key 3 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [ce4T0, ce4F_formula, ce4W] <;> norm_num

private theorem ce4_init_key_gt (e : Fin 4) : 1 < ce4T0.key e := by
  obtain ⟨h0, h1, h2, h3⟩ := ce4_key0_vals
  fin_cases e
  · change 1 < ce4T0.key 0; linarith
  · change 1 < ce4T0.key 1; linarith
  · change 1 < ce4T0.key 2; linarith
  · change 1 < ce4T0.key 3; linarith

private theorem ce4_filt_T0 : upFilteredActive 1 ce4T0 = Finset.univ := by
  ext e; rw [mem_upFilteredActive]
  exact ⟨fun _ => Finset.mem_univ e, fun _ => ⟨Finset.mem_univ e, ce4_init_key_gt e⟩⟩

private theorem ce4_filt_T1 : upFilteredActive 1 ce4T1 = {1, 2, 3} := by
  ext e; rw [mem_upFilteredActive]
  have hact : ce4T1.active = {1, 2, 3} := by simp only [ce4T1, ce4_filt_T0]; decide
  rw [hact]
  exact ⟨fun h => h.1, fun h => ⟨h, ce4_init_key_gt e⟩⟩

private theorem ce4_dens_T1_2 : density ce4F ce4W ce4T1.curSet 2 = 900 := by
  have hcur : ce4T1.curSet = {0} := by simp [ce4T1, ce4T0]
  rw [hcur, density_eq_sub_div, ce4F_formula, ce4F_formula]
  simp [ce4W]
  norm_num

private theorem ce4_filt_T2 : upFilteredActive 1 ce4T2 = {1, 2, 3} := by
  ext e; rw [mem_upFilteredActive]
  have hact : ce4T2.active = {1, 2, 3} := ce4_filt_T1
  rw [hact]
  by_cases h2 : e = 2
  · subst h2; simp [ce4T2, ce4_dens_T1_2]
  · have hkey : ce4T2.key e = ce4T0.key e := by simp [ce4T2, Function.update_of_ne h2, ce4T1]
    rw [hkey]
    exact ⟨fun h => h.1, fun h => ⟨h, ce4_init_key_gt e⟩⟩

private theorem ce4_filt_T3 : upFilteredActive 1 ce4T3 = {2, 3} := by
  ext e; rw [mem_upFilteredActive]
  have hact : ce4T3.active = {2, 3} := by simp only [ce4T3, ce4_filt_T2]; decide
  rw [hact]
  by_cases h2 : e = 2
  · subst h2; simp [ce4T3, ce4T2, ce4_dens_T1_2]
  · have hkey : ce4T3.key e = ce4T0.key e := by
      simp [ce4T3, ce4T2, Function.update_of_ne h2, ce4T1]
    rw [hkey]
    exact ⟨fun h => h.1, fun h => ⟨h, ce4_init_key_gt e⟩⟩

private theorem ce4_dens_T3_2 : density ce4F ce4W ce4T3.curSet 2 = 81 := by
  have hcur : ce4T3.curSet = {1, 0} := by simp [ce4T3, ce4T2, ce4T1, ce4T0]
  rw [hcur, density_eq_sub_div, ce4F_formula, ce4F_formula]
  simp [ce4W]
  norm_num

private theorem ce4_filt_T4 : upFilteredActive 1 ce4T4 = {3} := by
  ext e; rw [mem_upFilteredActive]
  have hact : ce4T4.active = {3} := by simp only [ce4T4, ce4_filt_T3]; decide
  rw [hact]
  by_cases h3 : e = 3
  · subst h3
    have hkey : ce4T4.key 3 = ce4T0.key 3 := by simp [ce4T4, ce4T3, ce4T2, ce4T1]
    rw [hkey]
    exact ⟨fun h => h.1, fun h => ⟨h, ce4_init_key_gt 3⟩⟩
  · exact ⟨fun h => absurd (Finset.mem_singleton.mp h.1) h3,
      fun h => absurd (Finset.mem_singleton.mp h) h3⟩

private theorem ce4_filt_T5 : upFilteredActive 1 ce4T5 = ∅ := by
  ext e; rw [mem_upFilteredActive]
  simp [ce4T5, ce4_filt_T4]

private theorem ce4_reachable_cases {st : UPState (Fin 4)}
    (hreach : UPReachable ce4F ce4W Finset.univ 1 (9 / 10) st) :
    st = ce4T0 ∨ st = ce4T1 ∨ st = ce4T2 ∨ st = ce4T3 ∨ st = ce4T4 ∨ st = ce4T5 := by
  have hcard : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  obtain ⟨hk0, hk1, hk2, hk3⟩ := ce4_key0_vals
  obtain ⟨hlim_ge, hlim_lt⟩ := ce4_upEvalLimit_bounds
  induction hreach with
  | init => exact Or.inl rfl
  | step _ hstep ih =>
    rw [hcard] at hstep
    rcases ih with rfl | rfl | rfl | rfl | rfl | rfl
    · right; left
      refine upStep_unique_accept (0 : Fin 4) (by rw [ce4_filt_T0]; exact Finset.mem_univ 0)
        ?_ ?_ hstep
      · intro e _ hne
        fin_cases e
        · exact absurd rfl hne
        · change ce4T0.key 1 < ce4T0.key 0; linarith
        · change ce4T0.key 2 < ce4T0.key 0; linarith
        · change ce4T0.key 3 < ce4T0.key 0; linarith
      · have hd : density ce4F ce4W ce4T0.curSet 0 = 91000 / 9 := by
          simp only [ce4T0, upInitState_curSet, density_eq_sub_div]
          rw [ce4F_formula, ce4F_formula]; simp [ce4W]
        rw [hd, hk0, max_le_iff]; constructor <;> norm_num
    · right; right; left
      refine upStep_unique_repush (2 : Fin 4) (by rw [ce4_filt_T1]; decide) ?_ ?_ ?_ hstep
      · intro e he hne
        rw [ce4_filt_T1] at he
        simp only [ce4T1]
        fin_cases e <;> simp at he
        · change ce4T0.key 1 < ce4T0.key 2; linarith
        · exact absurd rfl hne
        · change ce4T0.key 3 < ce4T0.key 2; linarith
      · rw [ce4_dens_T1_2]; simp only [ce4T1, hk2]
        exact lt_of_lt_of_le (by norm_num : (900 : ℝ) < (1 - 9 / 10) * 10000) (le_max_right _ _)
      · have hev : ce4T1.evalCount 2 = 0 := by simp [ce4T1, ce4T0]
        rw [hev]; simpa using hlim_ge
    · right; right; right; left
      refine upStep_unique_accept (1 : Fin 4) (by rw [ce4_filt_T2]; decide) ?_ ?_ hstep
      · intro e he hne
        rw [ce4_filt_T2] at he
        have h1' : ce4T2.key 1 = 910 := by
          simp only [ce4T2, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), ce4T1, hk1]
        rw [h1']
        fin_cases e <;> simp at he
        · exact absurd rfl hne
        · change ce4T2.key 2 < 910; simp only [ce4T2, ce4_dens_T1_2, Function.update_self]; norm_num
        · change ce4T2.key 3 < 910
          simp only [ce4T2, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2), ce4T1, hk3]
          norm_num
      · have h1' : ce4T2.key 1 = 910 := by
          simp only [ce4T2, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), ce4T1, hk1]
        have hd : density ce4F ce4W ce4T2.curSet 1 = 910 := by
          have hcur : ce4T2.curSet = {0} := by simp [ce4T2, ce4T1, ce4T0]
          rw [hcur, density_eq_sub_div, ce4F_formula, ce4F_formula]; simp [ce4W]; norm_num
        rw [h1', hd, max_le_iff]; constructor <;> norm_num
    · right; right; right; right; left
      refine upStep_unique_evict (2 : Fin 4) (by rw [ce4_filt_T3]; decide) ?_ ?_ ?_ hstep
      · intro e he hne
        rw [ce4_filt_T3] at he
        have h2' : ce4T3.key 2 = 900 := by
          simp only [ce4T3, ce4T2, ce4_dens_T1_2, Function.update_self]
        rw [h2']
        fin_cases e <;> simp at he
        · exact absurd rfl hne
        · change ce4T3.key 3 < 900
          simp only [ce4T3, ce4T2, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2), ce4T1, hk3]
          norm_num
      · have h2' : ce4T3.key 2 = 900 := by
          simp only [ce4T3, ce4T2, ce4_dens_T1_2, Function.update_self]
        rw [ce4_dens_T3_2, h2']
        exact lt_of_lt_of_le (by norm_num : (81 : ℝ) < (1 - 9 / 10) * 900) (le_max_right _ _)
      · have hev : ce4T3.evalCount 2 = 1 := by
          simp only [ce4T3, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1), ce4T2,
            Function.update_self, ce4T1, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
            ce4T0, upInitState_evalCount]
        rw [hev]; simpa using hlim_lt
    · right; right; right; right; right
      refine upStep_unique_accept (3 : Fin 4) (by rw [ce4_filt_T4]; decide) ?_ ?_ hstep
      · intro e he hne
        rw [ce4_filt_T4, Finset.mem_singleton] at he
        exact absurd he hne
      · have h3' : ce4T4.key 3 = 2 := by
          simp only [ce4T4, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2), ce4T3, ce4T2,
            ce4T1, hk3]
        have hd : density ce4F ce4W ce4T4.curSet 3 = 2 := by
          have hcur : ce4T4.curSet = {1, 0} := by
            simp [ce4T4, ce4T3, ce4T2, ce4T1, ce4T0]
          rw [hcur, density_eq_sub_div, ce4F_formula, ce4F_formula]; simp [ce4W]; norm_num
        rw [h3', hd, max_le_iff]; constructor <;> norm_num
    · exact False.elim (upStep_none_of_empty ce4_filt_T5 hstep)

/-- **Refutation of literal Lemma 2 (`lem:marginal-gain`, `main.tex:886-892`, `arXiv:2408.04620`)
even for monotone submodular `f` (`γ = 1`)**: on the 4-element weighted coverage instance `ce4`
with `ε = 9/10`, element `2` is evicted at line 18 after 2 failed evaluations, causing the third
accepted step (`v_3 = 3`, `S_2 = {0, 1}`) to strictly violate Lemma 2 in every valid execution of
Algorithm 1 (`20 < 41.5`). -/
theorem not_lemma_marginal_gain_submodular :
    ∃ (f : Finset (Fin 4) → ℝ) (w : Fin 4 → ℝ) (OPT : Finset (Fin 4)) (ε : ℝ),
      0 < ε ∧ ε < 1 ∧
      f ∅ = 0 ∧ (∀ S, 0 ≤ f S) ∧ Monotone f ∧ IsSubmodular f ∧
      (∀ x, 0 < w x) ∧ IsOptimalSet f w OPT ∧
      (∃ st out, IsUPExecution f w Finset.univ 1 ε st out) ∧
      (∀ st out, IsUPExecution f w Finset.univ 1 ε st out →
        ∃ (i : ℕ) (hi : i < st.accepted.length),
          let v := (st.accepted[i]'hi).elem
          let Sprev := upPrefixSet st.accepted i
          marginalGain f Sprev v <
            1 * (1 - ε) * (w v / modularCost w OPT) * (f OPT - f Sprev)) := by
  have hwt : ∀ u : Fin 4, 0 ≤ ce4Wt u := fun u => by fin_cases u <;> norm_num [ce4Wt]
  refine ⟨ce4F, ce4W, ce4Opt, 9 / 10, by norm_num, by norm_num, weightedCoverage_empty _ _,
    fun S => Finset.sum_nonneg fun u _ => hwt u, monotone_weightedCoverage ce4Cov hwt,
    isSubmodular_weightedCoverage ce4Cov hwt,
    fun x => by fin_cases x <;> norm_num [ce4W], ce4Opt_isOptimal, ?_, ?_⟩
  · let xs : List (Fin 4) := [0, 1, 2, 3]
    have hxs : xs.toFinset = Finset.univ := by ext x; fin_cases x <;> simp [xs]
    obtain ⟨st, hexec⟩ := upAlg_isUPExecution ce4F ce4W 1 (9 / 10) xs
    rw [hxs] at hexec
    exact ⟨st, _, hexec⟩
  · intro st out hexec
    have hst : st = ce4T5 := by
      rcases ce4_reachable_cases hexec.reachable with rfl | rfl | rfl | rfl | rfl | rfl
      · have h := hexec.terminated; rw [ce4_filt_T0] at h; exact absurd h (by decide)
      · have h := hexec.terminated; rw [ce4_filt_T1] at h; exact absurd h (by decide)
      · have h := hexec.terminated; rw [ce4_filt_T2] at h; exact absurd h (by decide)
      · have h := hexec.terminated; rw [ce4_filt_T3] at h; exact absurd h (by decide)
      · have h := hexec.terminated; rw [ce4_filt_T4] at h; exact absurd h (by decide)
      · rfl
    subst hst
    have hlen : ce4T5.accepted.length = 3 := by
      simp [ce4T5, ce4T4, ce4T3, ce4T2, ce4T1, ce4T0]
    refine ⟨2, by omega, ?_⟩
    dsimp only
    have hv : (ce4T5.accepted[2]'(by omega)).elem = 3 := by
      simp [ce4T5, ce4T4, ce4T3, ce4T2, ce4T1, ce4T0]
    have hS2 : upPrefixSet ce4T5.accepted 2 = {0, 1} := by
      ext x
      simp [ce4T5, ce4T4, ce4T3, ce4T2, ce4T1, ce4T0]
    have hcOpt : modularCost ce4W ce4Opt = 20 := by
      unfold ce4Opt
      rw [modularCost_pair ce4W (by decide)]; norm_num [ce4W]
    rw [hv, hS2, hcOpt, marginalGain_eq_sub, ce4F_formula, ce4F_formula, ce4F_formula]
    simp [ce4Opt, ce4W]
    norm_num

/-! ## Counterexample 3: 3-Element Modular Instance (`γ = 1`, `ε = 1/10`, Corollary 7) -/

private def ce3V : Fin 3 → ℝ := ![3, 2, 21]
private def ce3W : Fin 3 → ℝ := ![1, 1, 20]
private def ce3F (S : Finset (Fin 3)) : ℝ := modularCost ce3V S

private noncomputable def ce3U0 : UPState (Fin 3) := upInitState ce3F ce3W Finset.univ

private noncomputable def ce3U1 : UPState (Fin 3) :=
  { curSet := insert 0 ce3U0.curSet
    active := (upFilteredActive 1 ce3U0).erase 0
    key := ce3U0.key
    evalCount := Function.update ce3U0.evalCount 0 (ce3U0.evalCount 0 + 1)
    accepted := ce3U0.accepted ++ [⟨0, ce3U0.key 0, ce3U0.curSet⟩]
    removedLow := ce3U0.removedLow ∪ upLowEntries 1 ce3U0
    evicted := ce3U0.evicted
    lastEvalSet := Function.update ce3U0.lastEvalSet 0 ce3U0.curSet }

private noncomputable def ce3U2 : UPState (Fin 3) :=
  { curSet := insert 1 ce3U1.curSet
    active := (upFilteredActive 1 ce3U1).erase 1
    key := ce3U1.key
    evalCount := Function.update ce3U1.evalCount 1 (ce3U1.evalCount 1 + 1)
    accepted := ce3U1.accepted ++ [⟨1, ce3U1.key 1, ce3U1.curSet⟩]
    removedLow := ce3U1.removedLow ∪ upLowEntries 1 ce3U1
    evicted := ce3U1.evicted
    lastEvalSet := Function.update ce3U1.lastEvalSet 1 ce3U1.curSet }

private noncomputable def ce3U3 : UPState (Fin 3) :=
  { curSet := insert 2 ce3U2.curSet
    active := (upFilteredActive 1 ce3U2).erase 2
    key := ce3U2.key
    evalCount := Function.update ce3U2.evalCount 2 (ce3U2.evalCount 2 + 1)
    accepted := ce3U2.accepted ++ [⟨2, ce3U2.key 2, ce3U2.curSet⟩]
    removedLow := ce3U2.removedLow ∪ upLowEntries 1 ce3U2
    evicted := ce3U2.evicted
    lastEvalSet := Function.update ce3U2.lastEvalSet 2 ce3U2.curSet }

private theorem ce3_keys :
    ce3U0.key 0 = 3 ∧ ce3U0.key 1 = 2 ∧ ce3U0.key 2 = 21 / 20 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [ce3U0, ce3F, ce3V, ce3W]

private theorem ce3_init_key_gt (e : Fin 3) : 1 < ce3U0.key e := by
  obtain ⟨h0, h1, h2⟩ := ce3_keys
  fin_cases e
  · change 1 < ce3U0.key 0; linarith
  · change 1 < ce3U0.key 1; linarith
  · change 1 < ce3U0.key 2; linarith

private theorem ce3_filt_U0 : upFilteredActive 1 ce3U0 = Finset.univ := by
  ext e; rw [mem_upFilteredActive]
  exact ⟨fun _ => Finset.mem_univ e, fun _ => ⟨Finset.mem_univ e, ce3_init_key_gt e⟩⟩

private theorem ce3_filt_U1 : upFilteredActive 1 ce3U1 = {1, 2} := by
  ext e; rw [mem_upFilteredActive]
  have hact : ce3U1.active = {1, 2} := by simp only [ce3U1, ce3_filt_U0]; decide
  rw [hact]
  exact ⟨fun h => h.1, fun h => ⟨h, ce3_init_key_gt e⟩⟩

private theorem ce3_filt_U2 : upFilteredActive 1 ce3U2 = {2} := by
  ext e; rw [mem_upFilteredActive]
  have hact : ce3U2.active = {2} := by simp only [ce3U2, ce3_filt_U1]; decide
  rw [hact]
  exact ⟨fun h => h.1, fun h => ⟨h, ce3_init_key_gt e⟩⟩

private theorem ce3_filt_U3 : upFilteredActive 1 ce3U3 = ∅ := by
  ext e; rw [mem_upFilteredActive]
  simp [ce3U3, ce3_filt_U2]

private theorem ce3_density_eq {S : Finset (Fin 3)} {e : Fin 3} (he : e ∉ S) :
    density ce3F ce3W S e = ce3V e / ce3W e := by
  rw [density_eq_sub_div]
  unfold ce3F
  rw [modularCost_insert ce3V he]
  ring

private theorem ce3_reachable_cases {st : UPState (Fin 3)}
    (hreach : UPReachable ce3F ce3W Finset.univ 1 (1 / 10) st) :
    st = ce3U0 ∨ st = ce3U1 ∨ st = ce3U2 ∨ st = ce3U3 := by
  have hcard : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  obtain ⟨h0, h1, h2⟩ := ce3_keys
  induction hreach with
  | init => exact Or.inl rfl
  | step _ hstep ih =>
    rw [hcard] at hstep
    rcases ih with rfl | rfl | rfl | rfl
    · right; left
      refine upStep_unique_accept (0 : Fin 3) (by rw [ce3_filt_U0]; exact Finset.mem_univ 0)
        ?_ ?_ hstep
      · intro e _ hne
        fin_cases e
        · exact absurd rfl hne
        · change ce3U0.key 1 < ce3U0.key 0; linarith
        · change ce3U0.key 2 < ce3U0.key 0; linarith
      · have hnot : (0 : Fin 3) ∉ ce3U0.curSet := by simp [ce3U0]
        rw [ce3_density_eq hnot, h0, max_le_iff]
        constructor <;> norm_num [ce3V, ce3W]
    · right; right; left
      refine upStep_unique_accept (1 : Fin 3) (by rw [ce3_filt_U1]; decide) ?_ ?_ hstep
      · intro e he hne
        rw [ce3_filt_U1] at he
        simp only [ce3U1]
        fin_cases e <;> simp at he
        · exact absurd rfl hne
        · change ce3U0.key 2 < ce3U0.key 1; linarith
      · have hnot : (1 : Fin 3) ∉ ce3U1.curSet := by simp [ce3U1, ce3U0]
        rw [ce3_density_eq hnot]; simp only [ce3U1, h1, max_le_iff]
        constructor <;> norm_num [ce3V, ce3W]
    · right; right; right
      refine upStep_unique_accept (2 : Fin 3) (by rw [ce3_filt_U2]; decide) ?_ ?_ hstep
      · intro e he hne
        rw [ce3_filt_U2, Finset.mem_singleton] at he
        exact absurd he hne
      · have hnot : (2 : Fin 3) ∉ ce3U2.curSet := by simp [ce3U2, ce3U1, ce3U0]
        rw [ce3_density_eq hnot]; simp only [ce3U2, ce3U1, h2, max_le_iff]
        constructor <;> norm_num [ce3V, ce3W]
    · exact False.elim (upStep_none_of_empty ce3_filt_U3 hstep)

/-- **Refutation of unrestricted Corollary 7 (`col:lower-opt`, `main.tex:1075-1082`,
`arXiv:2408.04620`)**: even for a monotone normalized modular function (`γ = 1`, `ε = 1/10`) on
`Fin 3`, Case 2.2 holds at `t = 3`, yet at `j = 2 ∈ [1, t - 1]`,
`f(OPT) - f(S_2) = 21 < 220 / 9 = c(OPT) / (γ * (1 - ε))`. The proof's line-1086 case-split
hypothesis (`profit f w S_j < f(OPT) - c(OPT) - A / (γ * (1 - ε))`) is essential. -/
theorem not_corollary_lower_opt_unrestricted :
    ∃ (f : Finset (Fin 3) → ℝ) (w : Fin 3 → ℝ) (OPT : Finset (Fin 3)) (ε : ℝ),
      0 < ε ∧ ε < 1 ∧
      f ∅ = 0 ∧ (∀ S, 0 ≤ f S) ∧ Monotone f ∧ IsSubmodular f ∧
      (∀ x, 0 < w x) ∧ IsOptimalSet f w OPT ∧
      (∃ st out, IsUPExecution f w Finset.univ 1 ε st out) ∧
      (∀ st out, IsUPExecution f w Finset.univ 1 ε st out →
        ∃ t ≤ st.accepted.length, 1 ≤ t ∧
          modularCost w (upPrefixSet st.accepted (t - 1)) <
            logRegTerm f w OPT / (1 * (1 - ε)) ∧
          logRegTerm f w OPT / (1 * (1 - ε)) ≤
            modularCost w (upPrefixSet st.accepted t) ∧
          (∀ j ≤ t - 1, f (upPrefixSet st.accepted j) < 1 * (1 - ε) * f OPT) ∧
          ∃ j, 1 ≤ j ∧ j ≤ t - 1 ∧
            f OPT - f (upPrefixSet st.accepted j) <
              modularCost w OPT / (1 * (1 - ε))) := by
  have hv_nn : ∀ x : Fin 3, 0 ≤ ce3V x := fun x => by fin_cases x <;> norm_num [ce3V]
  have hf_univ : ce3F Finset.univ = 26 := by
    unfold ce3F
    rw [modularCost_eq_sum, Fin.sum_univ_three]; norm_num [ce3V]
  have hc_univ : modularCost ce3W Finset.univ = 22 := by
    rw [modularCost_eq_sum, Fin.sum_univ_three]; norm_num [ce3W]
  refine ⟨ce3F, ce3W, Finset.univ, 1 / 10, by norm_num, by norm_num,
    modularSum_empty ce3V, fun S => modularCost_nonneg hv_nn S,
    monotone_modularSum hv_nn, isSubmodular_modularSum ce3V,
    fun x => by fin_cases x <;> norm_num [ce3W], ?_, ?_, ?_⟩
  · rw [isOptimalSet_iff]
    intro S
    have hdiff : profit ce3F ce3W S = ∑ x ∈ S, (ce3V x - ce3W x) := by
      rw [profit_eq_sub]
      unfold ce3F
      rw [modularCost_eq_sum, modularCost_eq_sum, Finset.sum_sub_distrib]
    have hdiffU : profit ce3F ce3W Finset.univ = ∑ x ∈ Finset.univ, (ce3V x - ce3W x) := by
      rw [profit_eq_sub]
      unfold ce3F
      rw [modularCost_eq_sum, modularCost_eq_sum, Finset.sum_sub_distrib]
    rw [hdiff, hdiffU]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun x _ _ => by
      fin_cases x <;> norm_num [ce3V, ce3W]
  · let xs : List (Fin 3) := [0, 1, 2]
    have hxs : xs.toFinset = Finset.univ := by ext x; fin_cases x <;> simp [xs]
    obtain ⟨st, hexec⟩ := upAlg_isUPExecution ce3F ce3W 1 (1 / 10) xs
    rw [hxs] at hexec
    exact ⟨st, _, hexec⟩
  · intro st out hexec
    have hst : st = ce3U3 := by
      rcases ce3_reachable_cases hexec.reachable with rfl | rfl | rfl | rfl
      · have h := hexec.terminated; rw [ce3_filt_U0] at h; exact absurd h (by decide)
      · have h := hexec.terminated; rw [ce3_filt_U1] at h; exact absurd h (by decide)
      · have h := hexec.terminated; rw [ce3_filt_U2] at h; exact absurd h (by decide)
      · rfl
    subst hst
    have hlen : ce3U3.accepted.length = 3 := by simp [ce3U3, ce3U2, ce3U1, ce3U0]
    have hS1 : upPrefixSet ce3U3.accepted 1 = {0} := by
      simp [ce3U3, ce3U2, ce3U1, ce3U0]
    have hS2 : upPrefixSet ce3U3.accepted 2 = {0, 1} := by
      ext x; simp [ce3U3, ce3U2, ce3U1, ce3U0]
    have hS3 : upPrefixSet ce3U3.accepted 3 = Finset.univ := by
      ext x; fin_cases x <;> simp [ce3U3, ce3U2, ce3U1, ce3U0]
    have hlog_gt : (9 / 110 : ℝ) < Real.log (26 / 22 : ℝ) := by
      have hexp : Real.exp (9 / 110 : ℝ) ≤ 110 / 101 := by
        have h1 := Real.add_one_le_exp (-(9 / 110 : ℝ))
        rw [Real.exp_neg] at h1
        have hpos : 0 < Real.exp (9 / 110 : ℝ) := Real.exp_pos _
        have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
        rw [inv_mul_cancel₀ hpos.ne'] at hmul
        linarith
      have hlt : Real.exp (9 / 110 : ℝ) < (26 / 22 : ℝ) := by linarith
      have hlog := Real.log_lt_log (Real.exp_pos _) hlt
      rwa [Real.log_exp] at hlog
    have hlog_le : Real.log (26 / 22 : ℝ) ≤ 2 / 11 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 26 / 22)
      linarith
    have hc2 : modularCost ce3W {0, 1} = 2 := by
      rw [modularCost_pair ce3W (by decide)]; norm_num [ce3W]
    have hf1 : ce3F {0} = 3 := by
      unfold ce3F; rw [modularCost_singleton]; norm_num [ce3V]
    have hf2 : ce3F {0, 1} = 5 := by
      unfold ce3F; rw [modularCost_pair ce3V (by decide)]; norm_num [ce3V]
    have hden : (1 : ℝ) * (1 - 1 / 10) = 9 / 10 := by norm_num
    refine ⟨3, by omega, by omega, ?_, ?_, ?_, 2, by omega, by omega, ?_⟩
    · simp only [Nat.reduceSub, hS2, hc2, logRegTerm_eq_mul_log, hf_univ, hc_univ, hden]
      linarith
    · rw [hS3, hc_univ, logRegTerm_eq_mul_log, hf_univ, hc_univ, hden]
      linarith
    · intro j hj
      have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj_cases with rfl | rfl | rfl
      · rw [upPrefixSet_zero, hf_univ]; unfold ce3F; rw [modularCost_empty]; norm_num
      · rw [hS1, hf1, hf_univ]; norm_num
      · rw [hS2, hf2, hf_univ]; norm_num
    · rw [hS2, hf2, hf_univ, hc_univ]
      norm_num

end Papers.arxiv_2408_04620
