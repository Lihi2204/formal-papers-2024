module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxi Li, Zhongzhi Wang, "On propositional
   logic semirings", arXiv:2401.09043, https://arxiv.org/abs/2401.09043v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09043.SemiringAlgebra
public import Papers.arxiv_2401_09043.FiniteFree
public import Papers.arxiv_2401_09043.CountableFree
public import Papers.arxiv_2401_09043.Deduction
public import Papers.arxiv_2401_09043.SetSemantics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise

/-!
# Propositional Logic Semirings: Worked Examples and Source Discrepancies

Formalization of Section 5 (`main.tex`, lines 379–460:
Examples 1–4) of Li and Wang, *On propositional logic semirings* (`arXiv:2401.09043v1`), proved
under standard Lean axioms via `deduces_finset_iff_infSet` and `stageSet_subset_iff_infSet_subset`:
1. **Example 1 (`l. 380–397`)**: parity deduction `example1_deduces`, plus disproofs of the
   misprinted `l. 392` and `l. 394` set inclusions and the `l. 382` prose premise.
2. **Example 2 (`l. 398–417`)**: raw-vs-simplified equivalence (`ex2Alpha1Raw_eq`–`4Raw_eq`),
   true intersection `ex2Q = {5, 6, 9, 10, 11, 13}` disproving `{5, 6, 9, 11, 13}` (`l. 416`),
   and all five suspect deduction/non-deduction conclusions.
3. **Example 3 (`l. 418–435`)**: disproof of the literal `l. 430` first premise at `3 : Fin 32`
   and repair `ex3Alpha1Repaired` matching `l. 428` and `l. 432`.
4. **Example 4 (`l. 436–460`)**: order-`n` group-axiom encoding (`groupAxiomG1`–`groupQuestionQ`)
   and structural `testBit` proof of `A_{G1} ∩ A_{G2} ∩ A_{G3} = {105, 255} ⊆ A_Q` at `n = 2`.

## Formalization Notes
* Example 1 (`l. 382, 392, 394`): `erratum_ex1_l392_set_inclusion_false`,
  `erratum_ex1_l394_middle_inclusion_false`, `erratum_ex1_prose_system_not_deduces`.
* Example 2 (`l. 416`): `erratum_ex2_Q_ne_claimed`.
* Example 3 (`l. 430`): `erratum_ex3_literal_not_deduces`.
-/

public section

namespace Papers.arxiv_2401_09043

/-! ### Stage-set and finite-deduction helpers -/

section Helpers

private theorem compl_varX {n : ℕ} [IsIdempComplement (FiniteLogicSemiring n)] (i : Fin n) :
    compl (varX n i) = varXc n i :=
  (eq_compl_of_mul_eq_zero_of_add_eq_one (varX_mul_varXc n i) (varX_add_varXc n i)).symm

private theorem compl_varXc {n : ℕ} [IsIdempComplement (FiniteLogicSemiring n)] (i : Fin n) :
    compl (varXc n i) = varX n i :=
  (eq_compl_of_mul_eq_zero_of_add_eq_one (varXc_mul_varX n i) (varXc_add_varX n i)).symm

private theorem val_evalBoolSet_add (n : ℕ) (α β : FiniteLogicSemiring n) :
    (evalBoolSet n (α + β)).val = (evalBoolSet n α).val ∪ (evalBoolSet n β).val := by
  rw [map_add, BoolSemiring.val_add]

private theorem val_evalBoolSet_mul (n : ℕ) (α β : FiniteLogicSemiring n) :
    (evalBoolSet n (α * β)).val = (evalBoolSet n α).val ∩ (evalBoolSet n β).val := by
  rw [map_mul, BoolSemiring.val_mul]

private theorem val_evalBoolSet_varX (n : ℕ) (i : Fin n) :
    (evalBoolSet n (varX n i)).val = atomSet n i := by rw [evalBoolSet_varX]

private theorem val_evalBoolSet_varXc (n : ℕ) (i : Fin n) :
    (evalBoolSet n (varXc n i)).val = atomComplSet n i := by rw [evalBoolSet_varXc]

private theorem val_evalBoolSet_compl (n : ℕ) [IsIdempComplement (FiniteLogicSemiring n)]
    (α : FiniteLogicSemiring n) :
    (evalBoolSet n (compl α)).val = (evalBoolSet n α).valᶜ := by
  have heq : evalBoolSet n (compl α) = compl (evalBoolSet n α) :=
    eq_compl_of_mul_eq_zero_of_add_eq_one (s := evalBoolSet n α) (t := evalBoolSet n (compl α))
      (by rw [← map_mul, mul_compl_self, map_zero])
      (by rw [← map_add, add_compl_self, map_one])
  rw [heq, BoolSemiring.val_compl]

private theorem mem_evalBoolSet_imply (n : ℕ) [IsIdempComplement (FiniteLogicSemiring n)]
    (α β : FiniteLogicSemiring n) (k : Fin (2 ^ n)) :
    k ∈ (evalBoolSet n (imply α β)).val ↔
      (k ∈ (evalBoolSet n α).val → k ∈ (evalBoolSet n β).val) := by
  rw [imply_def, val_evalBoolSet_add, val_evalBoolSet_compl, Finset.mem_union, Finset.mem_compl,
    imp_iff_not_or]

private theorem mem_evalBoolSet_prod (n : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → FiniteLogicSemiring n) (k : Fin (2 ^ n)) :
    k ∈ (evalBoolSet n (∏ i ∈ s, f i)).val ↔ ∀ i ∈ s, k ∈ (evalBoolSet n (f i)).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, map_one, BoolSemiring.val_one]; simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, val_evalBoolSet_mul, Finset.mem_inter, ih]; simp

private theorem mem_evalBoolSet_sum (n : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → FiniteLogicSemiring n) (k : Fin (2 ^ n)) :
    k ∈ (evalBoolSet n (∑ i ∈ s, f i)).val ↔ ∃ i ∈ s, k ∈ (evalBoolSet n (f i)).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, map_zero, BoolSemiring.val_zero]; simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, val_evalBoolSet_add, Finset.mem_union, ih]; simp

private theorem stageSet4_eq (α : FiniteLogicSemiring 4) :
    stageSet 4 α = (evalBoolSet 4 α).val := rfl

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | _, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rcases i with ⟨_ | _ | _ | _ | _, _⟩ <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
    exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl)); omega]

private theorem deduces_three_ofStage (N : ℕ+) (a b c d : FiniteLogicSemiring N) :
    Deduces {ofStage N a, ofStage N b, ofStage N c} (ofStage N d) ↔
      stageSet N a ∩ stageSet N b ∩ stageSet N c ⊆ stageSet N d := by
  classical
  have hcoe : (({ofStage N a, ofStage N b, ofStage N c} : Finset LogicSemiring) :
      Set LogicSemiring) = {ofStage N a, ofStage N b, ofStage N c} := by simp
  have hinter : (⋂ γ ∈ ({ofStage N a, ofStage N b, ofStage N c} : Finset LogicSemiring),
      infSet γ) = infSet (ofStage N (a * b * c)) := by
    rw [map_mul, map_mul, infSet_mul, infSet_mul]; ext x; simp [Set.inter_assoc]
  rw [← hcoe, deduces_finset_iff_infSet, hinter, ← stageSet_subset_iff_infSet_subset,
    stageSet_mul, stageSet_mul]

private theorem deduces_five_ofStage (N : ℕ+) (a b c d e f : FiniteLogicSemiring N) :
    Deduces {ofStage N a, ofStage N b, ofStage N c, ofStage N d, ofStage N e} (ofStage N f) ↔
      stageSet N a ∩ stageSet N b ∩ stageSet N c ∩ stageSet N d ∩ stageSet N e ⊆
        stageSet N f := by
  classical
  have hcoe : (({ofStage N a, ofStage N b, ofStage N c, ofStage N d, ofStage N e} :
      Finset LogicSemiring) : Set LogicSemiring) =
      {ofStage N a, ofStage N b, ofStage N c, ofStage N d, ofStage N e} := by simp
  have hinter : (⋂ γ ∈ ({ofStage N a, ofStage N b, ofStage N c, ofStage N d, ofStage N e} :
      Finset LogicSemiring), infSet γ) = infSet (ofStage N (a * b * c * d * e)) := by
    rw [map_mul, map_mul, map_mul, map_mul, infSet_mul, infSet_mul, infSet_mul, infSet_mul]
    ext x; simp [Set.inter_assoc]
  rw [← hcoe, deduces_finset_iff_infSet, hinter, ← stageSet_subset_iff_infSet_subset,
    stageSet_mul, stageSet_mul, stageSet_mul, stageSet_mul]

private theorem deduces_three_stage4 (a b c d : FiniteLogicSemiring 4) :
    Deduces {ofStage 4 a, ofStage 4 b, ofStage 4 c} (ofStage 4 d) ↔
      (evalBoolSet 4 a).val ∩ (evalBoolSet 4 b).val ∩ (evalBoolSet 4 c).val ⊆
        (evalBoolSet 4 d).val := deduces_three_ofStage 4 a b c d

private theorem deduces_five_stage4 (a b c d e f : FiniteLogicSemiring 4) :
    Deduces {ofStage 4 a, ofStage 4 b, ofStage 4 c, ofStage 4 d, ofStage 4 e} (ofStage 4 f) ↔
      (evalBoolSet 4 a).val ∩ (evalBoolSet 4 b).val ∩ (evalBoolSet 4 c).val ∩
        (evalBoolSet 4 d).val ∩ (evalBoolSet 4 e).val ⊆ (evalBoolSet 4 f).val :=
  deduces_five_ofStage 4 a b c d e f

private theorem deduces_three_stage5 (a b c d : FiniteLogicSemiring 5) :
    Deduces {ofStage 5 a, ofStage 5 b, ofStage 5 c} (ofStage 5 d) ↔
      (evalBoolSet 5 a).val ∩ (evalBoolSet 5 b).val ∩ (evalBoolSet 5 c).val ⊆
        (evalBoolSet 5 d).val := deduces_three_ofStage 5 a b c d

end Helpers

/-! ### Example 1 (`main.tex`, lines 380–397) -/

section Example1

/-- First symbolic premise `α₁ = x₁ ∘ x₂` of Example 1 (`main.tex`, line 390). -/
noncomputable def ex1Alpha1Sym : FiniteLogicSemiring 4 := varX 4 0 + varX 4 1
theorem ex1Alpha1Sym_def : ex1Alpha1Sym = varX 4 0 + varX 4 1 := by rfl

/-- First English-prose premise `α₁ = x₁^c ∘ x₂` of Example 1 (`main.tex`, line 382). -/
noncomputable def ex1Alpha1Prose : FiniteLogicSemiring 4 := varXc 4 0 + varX 4 1
theorem ex1Alpha1Prose_def : ex1Alpha1Prose = varXc 4 0 + varX 4 1 := by rfl

/-- Second premise `α₂ = x₁^c ∘ (x₃ · x₄)` of Example 1 (`main.tex`, lines 384, 390). -/
noncomputable def ex1Alpha2 : FiniteLogicSemiring 4 := varXc 4 0 + varX 4 2 * varX 4 3
theorem ex1Alpha2_def : ex1Alpha2 = varXc 4 0 + varX 4 2 * varX 4 3 := by rfl

/-- Third premise `α₃ = x₄^c ∘ x₂` of Example 1 (`main.tex`, lines 386, 390). -/
noncomputable def ex1Alpha3 : FiniteLogicSemiring 4 := varXc 4 3 + varX 4 1
theorem ex1Alpha3_def : ex1Alpha3 = varXc 4 3 + varX 4 1 := by rfl

/-- Conclusion `β = x₂ ∘ x₃` of Example 1 (`main.tex`, lines 388, 390). -/
noncomputable def ex1Beta : FiniteLogicSemiring 4 := varX 4 1 + varX 4 2
theorem ex1Beta_def : ex1Beta = varX 4 1 + varX 4 2 := by rfl

/-- Stage-set evaluation of the symbolic premises and conclusion in Example 1. -/
theorem example1_stageSets :
    stageSet 4 ex1Alpha1Sym = atomSet 4 0 ∪ atomSet 4 1 ∧
      stageSet 4 ex1Alpha2 = atomComplSet 4 0 ∪ (atomSet 4 2 ∩ atomSet 4 3) ∧
      stageSet 4 ex1Alpha3 = atomComplSet 4 3 ∪ atomSet 4 1 ∧
      stageSet 4 ex1Beta = atomSet 4 1 ∪ atomSet 4 2 := by
  simp only [stageSet4_eq, ex1Alpha1Sym, ex1Alpha2, ex1Alpha3, ex1Beta, val_evalBoolSet_add,
    val_evalBoolSet_mul, val_evalBoolSet_varX, val_evalBoolSet_varXc]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Example 1** (`main.tex`, lines 390–396): the symbolic premises deduce `x₂ ∘ x₃`. -/
theorem example1_deduces :
    Deduces {ofStage 4 ex1Alpha1Sym, ofStage 4 ex1Alpha2, ofStage 4 ex1Alpha3}
      (ofStage 4 ex1Beta) := by
  rw [deduces_three_stage4]; intro k hk
  simp only [ex1Alpha1Sym, ex1Alpha2, ex1Alpha3, ex1Beta, val_evalBoolSet_add,
    val_evalBoolSet_mul, val_evalBoolSet_varX, val_evalBoolSet_varXc, Finset.mem_inter,
    Finset.mem_union, mem_atomSet, mem_atomComplSet, Fin.val_zero, Fin.val_one, Fin.val_two]
    at hk ⊢
  rcases hk with ⟨⟨h1, h2⟩, _⟩
  cases hb1 : k.1.testBit 1
  · rcases h1 with h0 | h1
    · rcases h2 with h0c | ⟨h2, _⟩
      · rw [h0] at h0c; exact Bool.noConfusion h0c
      · exact Or.inr h2
    · rw [hb1] at h1; exact Bool.noConfusion h1
  · exact Or.inl rfl

/-- **Erratum (Example 1, line 392)**: replacing `A₁^c` by `A₂^c` in `A_{α₂}` breaks the
inclusion into `A₂ ∪ A₃`, as witnessed by `1 : Fin 16`. -/
theorem erratum_ex1_l392_set_inclusion_false :
    ¬ ((atomSet 4 0 ∪ atomSet 4 1) ∩ (atomComplSet 4 1 ∪ (atomSet 4 2 ∩ atomSet 4 3)) ∩
        (atomComplSet 4 3 ∪ atomSet 4 1) ⊆ atomSet 4 1 ∪ atomSet 4 2) := by
  intro hsub
  have hc := hsub (by decide : (1 : Fin (2 ^ 4)) ∈ (atomSet 4 0 ∪ atomSet 4 1) ∩
    (atomComplSet 4 1 ∪ (atomSet 4 2 ∩ atomSet 4 3)) ∩ (atomComplSet 4 3 ∪ atomSet 4 1))
  revert hc; decide

/-- **Erratum (Example 1, line 394)**: the middle union `A₂ ∪ (A₁ ∩ A₃) ∪ (A₁ ∩ A₂^c ∩ A₄^c)`
is not a subset of `A₂ ∪ A₃`, as witnessed by `1 : Fin 16`. -/
theorem erratum_ex1_l394_middle_inclusion_false :
    ¬ (atomSet 4 1 ∪ (atomSet 4 0 ∩ atomSet 4 2) ∪
        (atomSet 4 0 ∩ atomComplSet 4 1 ∩ atomComplSet 4 3) ⊆ atomSet 4 1 ∪ atomSet 4 2) := by
  intro hsub
  have hc := hsub (by decide : (1 : Fin (2 ^ 4)) ∈ atomSet 4 1 ∪ (atomSet 4 0 ∩ atomSet 4 2) ∪
    (atomSet 4 0 ∩ atomComplSet 4 1 ∩ atomComplSet 4 3))
  revert hc; decide

/-- **Erratum (Example 1, line 382)**: under the English-prose first premise `x₁^c ∘ x₂`,
`{α₁, α₂, α₃}` does not deduce `x₂ ∘ x₃`, witnessed by `0 : Fin 16`. -/
theorem erratum_ex1_prose_system_not_deduces :
    ¬ Deduces {ofStage 4 ex1Alpha1Prose, ofStage 4 ex1Alpha2, ofStage 4 ex1Alpha3}
      (ofStage 4 ex1Beta) := by
  rw [deduces_three_stage4]; intro hsub
  have h0 : (0 : Fin (2 ^ 4)) ∈ (evalBoolSet 4 ex1Alpha1Prose).val ∩
      (evalBoolSet 4 ex1Alpha2).val ∩ (evalBoolSet 4 ex1Alpha3).val := by
    simp only [ex1Alpha1Prose, ex1Alpha2, ex1Alpha3, val_evalBoolSet_add, val_evalBoolSet_mul,
      val_evalBoolSet_varX, val_evalBoolSet_varXc]; decide
  have hc := hsub h0
  simp only [ex1Beta, val_evalBoolSet_add, val_evalBoolSet_varX] at hc; revert hc; decide

end Example1

/-! ### Example 2 (`main.tex`, lines 398–417) -/

section Example2

/-- Simplified clue 1 (`main.tex`, line 414 right). -/
noncomputable def ex2Alpha1 : FiniteLogicSemiring 4 :=
  varX 4 0 + varX 4 1 + varXc 4 2 * varXc 4 3
theorem ex2Alpha1_def : ex2Alpha1 = varX 4 0 + varX 4 1 + varXc 4 2 * varXc 4 3 := by rfl

/-- Simplified clue 2 (`main.tex`, line 414 right). -/
noncomputable def ex2Alpha2 : FiniteLogicSemiring 4 :=
  varXc 4 0 * varXc 4 1 + varX 4 2 + varX 4 3
theorem ex2Alpha2_def : ex2Alpha2 = varXc 4 0 * varXc 4 1 + varX 4 2 + varX 4 3 := by rfl

/-- Simplified clue 3 (`main.tex`, line 414 right). -/
noncomputable def ex2Alpha3 : FiniteLogicSemiring 4 :=
  varXc 4 0 + varXc 4 1 + varX 4 2 * varXc 4 3 + varXc 4 2 * varX 4 3
theorem ex2Alpha3_def :
    ex2Alpha3 = varXc 4 0 + varXc 4 1 + varX 4 2 * varXc 4 3 + varXc 4 2 * varX 4 3 := by rfl

/-- Simplified clue 4 (`main.tex`, line 414 right). -/
noncomputable def ex2Alpha4 : FiniteLogicSemiring 4 :=
  varXc 4 1 + varXc 4 2 + varX 4 0 * varX 4 3 + varXc 4 0 * varXc 4 3
theorem ex2Alpha4_def :
    ex2Alpha4 = varXc 4 1 + varXc 4 2 + varX 4 0 * varX 4 3 + varXc 4 0 * varXc 4 3 := by rfl

/-- Clue 5 (`main.tex`, line 414). -/
noncomputable def ex2Alpha5 : FiniteLogicSemiring 4 :=
  varX 4 0 + varX 4 1 + varX 4 2 + varX 4 3
theorem ex2Alpha5_def : ex2Alpha5 = varX 4 0 + varX 4 1 + varX 4 2 + varX 4 3 := by rfl

/-- Raw implication form of clue 1 (`main.tex`, line 414 left). -/
noncomputable def ex2Alpha1Raw : FiniteLogicSemiring 4 :=
  have := FiniteLogicSemiring.isIdempComplement (Nat.succ_pos 3)
  imply (varXc 4 0 * varXc 4 1) (varXc 4 2 * varXc 4 3)

/-- Raw implication form of clue 2 (`main.tex`, line 414 left). -/
noncomputable def ex2Alpha2Raw : FiniteLogicSemiring 4 :=
  have := FiniteLogicSemiring.isIdempComplement (Nat.succ_pos 3)
  imply (varXc 4 2 * varXc 4 3) (varXc 4 0 * varXc 4 1)

/-- Raw implication form of clue 3 (`main.tex`, line 414 left). -/
noncomputable def ex2Alpha3Raw : FiniteLogicSemiring 4 :=
  have := FiniteLogicSemiring.isIdempComplement (Nat.succ_pos 3)
  imply (varX 4 0 * varX 4 1) ((varX 4 2 + varX 4 3) * compl (varX 4 2 * varX 4 3))

/-- Raw implication form of clue 4 (`main.tex`, line 414 left). -/
noncomputable def ex2Alpha4Raw : FiniteLogicSemiring 4 :=
  have := FiniteLogicSemiring.isIdempComplement (Nat.succ_pos 3)
  imply (varX 4 1 * varX 4 2) (varX 4 0 * varX 4 3 + varXc 4 0 * varXc 4 3)

theorem ex2Alpha1Raw_eq : ex2Alpha1Raw = ex2Alpha1 := by
  have := FiniteLogicSemiring.isIdempComplement (Nat.succ_pos 3)
  rw [ex2Alpha1Raw, imply_def, compl_mul, compl_varXc, compl_varXc, ex2Alpha1]

theorem ex2Alpha2Raw_eq : ex2Alpha2Raw = ex2Alpha2 := by
  have := FiniteLogicSemiring.isIdempComplement (Nat.succ_pos 3)
  rw [ex2Alpha2Raw, imply_def, compl_mul, compl_varXc, compl_varXc, ex2Alpha2]
  simp only [add_assoc, add_left_comm, add_comm]

theorem ex2Alpha3Raw_eq : ex2Alpha3Raw = ex2Alpha3 := by
  have := FiniteLogicSemiring.isIdempComplement (Nat.succ_pos 3)
  rw [ex2Alpha3Raw, imply_def, compl_mul, compl_varX, compl_varX, compl_mul, compl_varX,
    compl_varX, add_mul, mul_add, mul_add, varX_mul_varXc, varX_mul_varXc, zero_add, add_zero,
    ex2Alpha3]
  simp only [add_assoc, add_left_comm, add_comm, mul_comm]

theorem ex2Alpha4Raw_eq : ex2Alpha4Raw = ex2Alpha4 := by
  have := FiniteLogicSemiring.isIdempComplement (Nat.succ_pos 3)
  rw [ex2Alpha4Raw, imply_def, compl_mul, compl_varX, compl_varX, ex2Alpha4]
  simp only [add_assoc, add_left_comm, add_comm]

/-- Characteristic intersection `Q = ⋂_{i=1}^5 A_{α_i}^{(4)}` of Example 2. -/
noncomputable def ex2Q : Finset (Fin 16) :=
  stageSet 4 ex2Alpha1 ∩ stageSet 4 ex2Alpha2 ∩ stageSet 4 ex2Alpha3 ∩
    stageSet 4 ex2Alpha4 ∩ stageSet 4 ex2Alpha5
theorem ex2Q_def :
    ex2Q = stageSet 4 ex2Alpha1 ∩ stageSet 4 ex2Alpha2 ∩ stageSet 4 ex2Alpha3 ∩
      stageSet 4 ex2Alpha4 ∩ stageSet 4 ex2Alpha5 := by rfl

/-- The premise set `Γ` of Example 2 in `LogicSemiring`. -/
noncomputable def ex2Premises : Set LogicSemiring :=
  {ofStage 4 ex2Alpha1, ofStage 4 ex2Alpha2, ofStage 4 ex2Alpha3,
    ofStage 4 ex2Alpha4, ofStage 4 ex2Alpha5}
theorem ex2Premises_def :
    ex2Premises = {ofStage 4 ex2Alpha1, ofStage 4 ex2Alpha2, ofStage 4 ex2Alpha3,
      ofStage 4 ex2Alpha4, ofStage 4 ex2Alpha5} := by rfl

private theorem mem_ex2Q_iff (k : Fin 16) :
    k ∈ ex2Q ↔
      (⟨k.1, k.isLt⟩ : Fin (2 ^ 4)) ∈ (evalBoolSet 4 ex2Alpha1).val ∩
        (evalBoolSet 4 ex2Alpha2).val ∩ (evalBoolSet 4 ex2Alpha3).val ∩
        (evalBoolSet 4 ex2Alpha4).val ∩ (evalBoolSet 4 ex2Alpha5).val :=
  Iff.rfl

private theorem fin16_of_bits {k : Fin 16} (b0 b1 b2 b3 : Bool)
    (h0 : k.1.testBit 0 = b0) (h1 : k.1.testBit 1 = b1) (h2 : k.1.testBit 2 = b2)
    (h3 : k.1.testBit 3 = b3) {m : Fin 16}
    (hm : (m.1.testBit 0, m.1.testBit 1, m.1.testBit 2, m.1.testBit 3) = (b0, b1, b2, b3)) :
    k = m := by
  refine Fin.ext (Nat.eq_of_testBit_eq fun j ↦ ?_)
  simp only [Prod.mk.injEq] at hm
  rcases hm with ⟨hm0, hm1, hm2, hm3⟩
  rcases j with _ | _ | _ | _ | j
  · exact h0.trans hm0.symm
  · exact h1.trans hm1.symm
  · exact h2.trans hm2.symm
  · exact h3.trans hm3.symm
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (show k.1 < 2 ^ 4 from k.isLt)
        (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (show m.1 < 2 ^ 4 from m.isLt)
        (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- **Example 2** (`main.tex`, line 416): the true solution set is `{5, 6, 9, 10, 11, 13}`. -/
theorem example2_true_Q : ex2Q = {5, 6, 9, 10, 11, 13} := by
  ext k; have hv3 : (3 : Fin 4).1 = 3 := rfl
  rw [mem_ex2Q_iff]
  simp only [ex2Alpha1, ex2Alpha2, ex2Alpha3, ex2Alpha4, ex2Alpha5, val_evalBoolSet_add,
    val_evalBoolSet_mul, val_evalBoolSet_varX, val_evalBoolSet_varXc, Finset.mem_inter,
    Finset.mem_union, mem_atomSet, mem_atomComplSet, Fin.val_zero, Fin.val_one, Fin.val_two, hv3,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    cases hb0 : k.1.testBit 0 <;> cases hb1 : k.1.testBit 1 <;>
      cases hb2 : k.1.testBit 2 <;> cases hb3 : k.1.testBit 3 <;>
      simp only [hb0, hb1, hb2, hb3, Bool.false_eq_true, Bool.true_eq_false, and_false, and_true,
        false_or, or_false] at h1 h2 h3 h4 h5
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inl <|
        fin16_of_bits _ _ _ _ hb0 hb1 hb2 hb3 (by decide)
    · exact Or.inr <| Or.inl <| fin16_of_bits _ _ _ _ hb0 hb1 hb2 hb3 (by decide)
    · exact Or.inr <| Or.inr <| Or.inl <| fin16_of_bits _ _ _ _ hb0 hb1 hb2 hb3 (by decide)
    · exact Or.inl <| fin16_of_bits _ _ _ _ hb0 hb1 hb2 hb3 (by decide)
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        fin16_of_bits _ _ _ _ hb0 hb1 hb2 hb3 (by decide)
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <|
        fin16_of_bits _ _ _ _ hb0 hb1 hb2 hb3 (by decide)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

private theorem ex2_eval_inter_eq :
    (evalBoolSet 4 ex2Alpha1).val ∩ (evalBoolSet 4 ex2Alpha2).val ∩
      (evalBoolSet 4 ex2Alpha3).val ∩ (evalBoolSet 4 ex2Alpha4).val ∩
      (evalBoolSet 4 ex2Alpha5).val = ({5, 6, 9, 10, 11, 13} : Finset (Fin (2 ^ 4))) :=
  example2_true_Q

/-- **Erratum (Example 2, line 416)**: `10` satisfies all five clues, so `Q ≠ {5, 6, 9, 11, 13}`. -/
theorem erratum_ex2_Q_ne_claimed :
    (10 : Fin 16) ∈ ex2Q ∧ ex2Q ≠ ({5, 6, 9, 11, 13} : Finset (Fin 16)) := by
  have h10 : (10 : Fin 16) ∈ ex2Q := by rw [example2_true_Q]; simp
  refine ⟨h10, fun hEq ↦ ?_⟩; rw [hEq] at h10; simp at h10

/-- No individual `P_i` can be identified as a perpetrator (`main.tex`, line 416). -/
theorem example2_not_deduces_varX : ∀ i : Fin 4, ¬ Deduces ex2Premises (ofStage 4 (varX 4 i)) := by
  intro i hded
  rw [ex2Premises, deduces_five_stage4, ex2_eval_inter_eq, val_evalBoolSet_varX] at hded
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · have h : (6 : Fin (2 ^ 4)) ∈ atomSet 4 0 := hded (by simp); revert h; decide
  · have h : (5 : Fin (2 ^ 4)) ∈ atomSet 4 1 := hded (by simp); revert h; decide
  · have h : (9 : Fin (2 ^ 4)) ∈ atomSet 4 2 := hded (by simp); revert h; decide
  · have h : (5 : Fin (2 ^ 4)) ∈ atomSet 4 3 := hded (by simp); revert h; decide

/-- No individual `P_i` can be cleared of suspicion (`main.tex`, line 416). -/
theorem example2_not_deduces_varXc :
    ∀ i : Fin 4, ¬ Deduces ex2Premises (ofStage 4 (varXc 4 i)) := by
  intro i hded
  rw [ex2Premises, deduces_five_stage4, ex2_eval_inter_eq, val_evalBoolSet_varXc] at hded
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · have h : (5 : Fin (2 ^ 4)) ∈ atomComplSet 4 0 := hded (by simp); revert h; decide
  · have h : (6 : Fin (2 ^ 4)) ∈ atomComplSet 4 1 := hded (by simp); revert h; decide
  · have h : (5 : Fin (2 ^ 4)) ∈ atomComplSet 4 2 := hded (by simp); revert h; decide
  · have h : (9 : Fin (2 ^ 4)) ∈ atomComplSet 4 3 := hded (by simp); revert h; decide

/-- At least one of `P₁` and `P₂` is a perpetrator (`main.tex`, line 416). -/
theorem example2_deduces_p1_or_p2 : Deduces ex2Premises (ofStage 4 (varX 4 0 + varX 4 1)) := by
  rw [ex2Premises, deduces_five_stage4, ex2_eval_inter_eq, val_evalBoolSet_add,
    val_evalBoolSet_varX, val_evalBoolSet_varX]
  intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- At least one of `P₃` and `P₄` is a perpetrator (`main.tex`, line 416). -/
theorem example2_deduces_p3_or_p4 : Deduces ex2Premises (ofStage 4 (varX 4 2 + varX 4 3)) := by
  rw [ex2Premises, deduces_five_stage4, ex2_eval_inter_eq, val_evalBoolSet_add,
    val_evalBoolSet_varX, val_evalBoolSet_varX]
  intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- At least one of `P₁, P₂, P₃` is not a perpetrator (`main.tex`, line 416). -/
theorem example2_deduces_not_all_p1_p2_p3 :
    Deduces ex2Premises (ofStage 4 (varXc 4 0 + varXc 4 1 + varXc 4 2)) := by
  rw [ex2Premises, deduces_five_stage4, ex2_eval_inter_eq, val_evalBoolSet_add,
    val_evalBoolSet_add, val_evalBoolSet_varXc, val_evalBoolSet_varXc, val_evalBoolSet_varXc]
  intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end Example2

/-! ### Example 3 (`main.tex`, lines 418–435) -/

section Example3

/-- Literal `l. 430` first premise `x₁^c ∘ x₃^c ∘ x₄` in Example 3. -/
noncomputable def ex3Alpha1Literal : FiniteLogicSemiring 5 :=
  varXc 5 0 + varXc 5 2 + varX 5 3
theorem ex3Alpha1Literal_def : ex3Alpha1Literal = varXc 5 0 + varXc 5 2 + varX 5 3 := by rfl

/-- Repaired first premise `x₁^c ∘ x₃ ∘ x₄` matching `(α_n · β_n^c) → β_{n+1}` (`l. 428`). -/
noncomputable def ex3Alpha1Repaired : FiniteLogicSemiring 5 :=
  varXc 5 0 + varX 5 2 + varX 5 3
theorem ex3Alpha1Repaired_def : ex3Alpha1Repaired = varXc 5 0 + varX 5 2 + varX 5 3 := by rfl

/-- Second premise `x₃^c ∘ x₄` (`β_n → β_{n+1}`) of Example 3 (`main.tex`, line 430). -/
noncomputable def ex3Alpha2 : FiniteLogicSemiring 5 := varXc 5 2 + varX 5 3
theorem ex3Alpha2_def : ex3Alpha2 = varXc 5 2 + varX 5 3 := by rfl

/-- Third premise `(x₁ · x₄^c) ∘ x₄ ∘ x₂^c ∘ x₅` of Example 3 (`main.tex`, line 430). -/
noncomputable def ex3Alpha3 : FiniteLogicSemiring 5 :=
  varX 5 0 * varXc 5 3 + varX 5 3 + varXc 5 1 + varX 5 4
theorem ex3Alpha3_def :
    ex3Alpha3 = varX 5 0 * varXc 5 3 + varX 5 3 + varXc 5 1 + varX 5 4 := by rfl

/-- Conclusion `β = x₂^c ∘ x₄ ∘ x₅` of Example 3 (`main.tex`, line 430). -/
noncomputable def ex3Beta : FiniteLogicSemiring 5 := varXc 5 1 + varX 5 3 + varX 5 4
theorem ex3Beta_def : ex3Beta = varXc 5 1 + varX 5 3 + varX 5 4 := by rfl

/-- Equivalence of the `l. 428` inductive formulas with their simplified `l. 430`/`432` forms. -/
theorem example3_raw_implication_eqs :
    (have : IsIdempComplement (FiniteLogicSemiring 5) :=
        FiniteLogicSemiring.isIdempComplement (Nat.succ_pos 4);
      imply (varX 5 0 * varXc 5 2) (varX 5 3) = ex3Alpha1Repaired ∧
      imply (varX 5 2) (varX 5 3) = ex3Alpha2 ∧
      imply (varX 5 1 * imply (varX 5 0) (varX 5 3) * varXc 5 3) (varX 5 4) = ex3Alpha3 ∧
      imply (varX 5 1 * varXc 5 3) (varX 5 4) = ex3Beta) := by
  have : IsIdempComplement (FiniteLogicSemiring 5) :=
    FiniteLogicSemiring.isIdempComplement (Nat.succ_pos 4)
  simp only [imply_def, compl_mul, compl_add, compl_varX, compl_varXc, ex3Alpha1Repaired,
    ex3Alpha2, ex3Alpha3, ex3Beta, add_left_comm, add_comm, mul_comm, and_self]

/-- **Erratum (Example 3, line 430)**: the literal premise `x₁^c ∘ x₃^c ∘ x₄` fails to deduce
`β = x₂^c ∘ x₄ ∘ x₅`, as witnessed by `3 : Fin 32`. -/
theorem erratum_ex3_literal_not_deduces :
    ¬ Deduces {ofStage 5 ex3Alpha1Literal, ofStage 5 ex3Alpha2, ofStage 5 ex3Alpha3}
      (ofStage 5 ex3Beta) := by
  rw [deduces_three_stage5]; intro hsub
  have h3 : (3 : Fin (2 ^ 5)) ∈ (evalBoolSet 5 ex3Alpha1Literal).val ∩
      (evalBoolSet 5 ex3Alpha2).val ∩ (evalBoolSet 5 ex3Alpha3).val := by
    simp only [ex3Alpha1Literal, ex3Alpha2, ex3Alpha3, val_evalBoolSet_add, val_evalBoolSet_mul,
      val_evalBoolSet_varX, val_evalBoolSet_varXc]; decide
  have hc := hsub h3
  simp only [ex3Beta, val_evalBoolSet_add, val_evalBoolSet_varX, val_evalBoolSet_varXc] at hc
  revert hc; decide

/-- Intermediate disjointness identity of Example 3 (`main.tex`, line 432). -/
theorem example3_l432_disjoint :
    (atomComplSet 5 0 ∪ atomSet 5 2 ∪ atomSet 5 3) ∩ (atomComplSet 5 2 ∪ atomSet 5 3) ∩
      (atomSet 5 0 ∩ atomComplSet 5 3) = ∅ := by
  ext k
  simp only [Finset.mem_inter, Finset.mem_union, mem_atomSet, mem_atomComplSet,
    Finset.notMem_empty, iff_false]
  rintro ⟨⟨h1, h2⟩, ⟨hk0, hk3⟩⟩
  rcases h1 with (h0c | h2p) | h3p
  · rw [hk0] at h0c; exact Bool.noConfusion h0c
  · rcases h2 with h2c | h3p
    · rw [h2p] at h2c; exact Bool.noConfusion h2c
    · rw [hk3] at h3p; exact Bool.noConfusion h3p
  · rw [hk3] at h3p; exact Bool.noConfusion h3p

/-- **Example 3 (repaired, lines 428–432)**: replacing `x₃^c` by `x₃` in `α₁` yields the valid
deduction `{ex3Alpha1Repaired, ex3Alpha2, ex3Alpha3} ⊢ ex3Beta`. -/
theorem example3_repaired_deduces :
    Deduces {ofStage 5 ex3Alpha1Repaired, ofStage 5 ex3Alpha2, ofStage 5 ex3Alpha3}
      (ofStage 5 ex3Beta) := by
  rw [deduces_three_stage5]; intro k hk
  simp only [ex3Alpha1Repaired, ex3Alpha2, ex3Alpha3, val_evalBoolSet_add, val_evalBoolSet_mul,
    val_evalBoolSet_varX, val_evalBoolSet_varXc, Finset.mem_inter, Finset.mem_union] at hk
  simp only [ex3Beta, val_evalBoolSet_add, val_evalBoolSet_varX, val_evalBoolSet_varXc,
    Finset.mem_union]
  rcases hk with ⟨⟨h1, h2⟩, ((h3a | h3b) | h3c) | h3d⟩
  · exfalso
    have hmem : k ∈ (atomComplSet 5 0 ∪ atomSet 5 2 ∪ atomSet 5 3) ∩
        (atomComplSet 5 2 ∪ atomSet 5 3) ∩ (atomSet 5 0 ∩ atomComplSet 5 3) := by
      simp only [Finset.mem_inter, Finset.mem_union]; tauto
    rw [example3_l432_disjoint] at hmem; exact Finset.notMem_empty k hmem
  · exact Or.inl (Or.inr h3b)
  · exact Or.inl (Or.inl h3c)
  · exact Or.inr h3d

end Example3

/-! ### Example 4 (`main.tex`, lines 436–460) -/

section Example4

private theorem groupAtomIdx_lt {n : ℕ} (i j k : Fin n) :
    i.1 + j.1 * n + k.1 * n ^ 2 < n ^ 3 := by
  have hj : (j.1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n j.2
  have hk : (k.1 + 1) * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) k.2
  rw [add_mul, one_mul] at hj hk
  rw [← sq] at hj
  have h3 : n * n ^ 2 = n ^ 3 := by rw [← pow_succ', show 2 + 1 = 3 from rfl]
  have : i.1 < n := i.2
  omega

/-- Zero-based atom index `i + j * n + k * n^2 : Fin (n ^ 3)` corresponding to the paper's
1-based index `i + j * n + k * n^2 + 1` for `X_{ijk}` (`main.tex`, line 457). -/
def groupAtomIdx (n : ℕ) (i j k : Fin n) : Fin (n ^ 3) :=
  ⟨i.1 + j.1 * n + k.1 * n ^ 2, groupAtomIdx_lt i j k⟩
theorem groupAtomIdx_def (n : ℕ) (i j k : Fin n) :
    (groupAtomIdx n i j k).1 = i.1 + j.1 * n + k.1 * n ^ 2 := by rfl

/-- Semiring atom `X_{ijk}` in `FiniteLogicSemiring (n ^ 3)` (`main.tex`, lines 447, 457). -/
noncomputable def groupAtom (n : ℕ) (i j k : Fin n) : FiniteLogicSemiring (n ^ 3) :=
  varX (n ^ 3) (groupAtomIdx n i j k)
theorem groupAtom_def (n : ℕ) (i j k : Fin n) :
    groupAtom n i j k = varX (n ^ 3) (groupAtomIdx n i j k) := by rfl

/-- Associativity axiom `(G1)` in `FiniteLogicSemiring (n ^ 3)` (`main.tex`, line 449). -/
noncomputable def groupAxiomG1 (n : ℕ) [NeZero n] : FiniteLogicSemiring (n ^ 3) :=
  have : IsIdempComplement (FiniteLogicSemiring (n ^ 3)) :=
    FiniteLogicSemiring.isIdempComplement (Nat.pow_pos (NeZero.pos n))
  (∏ x : Fin n, ∏ y : Fin n, ∏ z : Fin n, ∏ a : Fin n, ∏ b : Fin n, ∏ c : Fin n,
    imply (groupAtom n x y z * groupAtom n y a b * groupAtom n x b c) (groupAtom n z a c)) *
  (∏ x : Fin n, ∏ y : Fin n, ∏ z : Fin n, ∏ a : Fin n, ∏ b : Fin n, ∏ c : Fin n,
    imply (groupAtom n x y z * groupAtom n y a b * groupAtom n z a c) (groupAtom n x b c))

/-- Right-identity axiom `(G2)` (`∏_x X_{x e x}`) in `FiniteLogicSemiring (n ^ 3)` (`l. 451`). -/
noncomputable def groupAxiomG2 (n : ℕ) [NeZero n] : FiniteLogicSemiring (n ^ 3) :=
  ∏ x : Fin n, groupAtom n x 0 x
theorem groupAxiomG2_def (n : ℕ) [NeZero n] :
    groupAxiomG2 n = ∏ x : Fin n, groupAtom n x 0 x := by rfl

/-- Right-inverse axiom `(G3)` (`∏_x ∑_y X_{x y e}`) in `FiniteLogicSemiring (n ^ 3)` (`l. 453`). -/
noncomputable def groupAxiomG3 (n : ℕ) [NeZero n] : FiniteLogicSemiring (n ^ 3) :=
  ∏ x : Fin n, ∑ y : Fin n, groupAtom n x y 0
theorem groupAxiomG3_def (n : ℕ) [NeZero n] :
    groupAxiomG3 n = ∏ x : Fin n, ∑ y : Fin n, groupAtom n x y 0 := by rfl

/-- Left-inverse question `(Q)` (`∏_y ∑_x X_{x y e}`) in `FiniteLogicSemiring (n^3)` (`l. 455`). -/
noncomputable def groupQuestionQ (n : ℕ) [NeZero n] : FiniteLogicSemiring (n ^ 3) :=
  ∏ y : Fin n, ∑ x : Fin n, groupAtom n x y 0
theorem groupQuestionQ_def (n : ℕ) [NeZero n] :
    groupQuestionQ n = ∏ y : Fin n, ∑ x : Fin n, groupAtom n x y 0 := by rfl

theorem mem_evalBoolSet_groupAxiomG1 (n : ℕ) [NeZero n] (m : Fin (2 ^ (n ^ 3))) :
    m ∈ (evalBoolSet (n ^ 3) (groupAxiomG1 n)).val ↔
      (∀ x y z a b c : Fin n, m.1.testBit (groupAtomIdx n x y z).1 = true →
        m.1.testBit (groupAtomIdx n y a b).1 = true →
        m.1.testBit (groupAtomIdx n x b c).1 = true →
        m.1.testBit (groupAtomIdx n z a c).1 = true) ∧
      (∀ x y z a b c : Fin n, m.1.testBit (groupAtomIdx n x y z).1 = true →
        m.1.testBit (groupAtomIdx n y a b).1 = true →
        m.1.testBit (groupAtomIdx n z a c).1 = true →
        m.1.testBit (groupAtomIdx n x b c).1 = true) := by
  have := FiniteLogicSemiring.isIdempComplement (Nat.pow_pos (n := 3) (NeZero.pos n))
  simp only [groupAxiomG1, groupAtom, val_evalBoolSet_mul, Finset.mem_inter, mem_evalBoolSet_prod,
    Finset.mem_univ, forall_true_left, mem_evalBoolSet_imply, val_evalBoolSet_varX, mem_atomSet,
    and_imp]

theorem mem_evalBoolSet_groupAxiomG2 (n : ℕ) [NeZero n] (m : Fin (2 ^ (n ^ 3))) :
    m ∈ (evalBoolSet (n ^ 3) (groupAxiomG2 n)).val ↔
      ∀ x : Fin n, m.1.testBit (groupAtomIdx n x 0 x).1 = true := by
  simp only [groupAxiomG2, groupAtom, mem_evalBoolSet_prod, Finset.mem_univ, forall_true_left,
    val_evalBoolSet_varX, mem_atomSet]

theorem mem_evalBoolSet_groupAxiomG3 (n : ℕ) [NeZero n] (m : Fin (2 ^ (n ^ 3))) :
    m ∈ (evalBoolSet (n ^ 3) (groupAxiomG3 n)).val ↔
      ∀ x : Fin n, ∃ y : Fin n, m.1.testBit (groupAtomIdx n x y 0).1 = true := by
  simp only [groupAxiomG3, groupAtom, mem_evalBoolSet_prod, mem_evalBoolSet_sum, Finset.mem_univ,
    true_and, forall_true_left, val_evalBoolSet_varX, mem_atomSet]

theorem mem_evalBoolSet_groupQuestionQ (n : ℕ) [NeZero n] (m : Fin (2 ^ (n ^ 3))) :
    m ∈ (evalBoolSet (n ^ 3) (groupQuestionQ n)).val ↔
      ∀ y : Fin n, ∃ x : Fin n, m.1.testBit (groupAtomIdx n x y 0).1 = true := by
  simp only [groupQuestionQ, groupAtom, mem_evalBoolSet_prod, mem_evalBoolSet_sum, Finset.mem_univ,
    true_and, forall_true_left, val_evalBoolSet_varX, mem_atomSet]

private theorem mem_stageSet8_iff {α : FiniteLogicSemiring (2 ^ 3)}
    {m : Fin (2 ^ ((8 : ℕ+) : ℕ))} :
    m ∈ stageSet 8 α ↔ (⟨m.1, m.2⟩ : Fin (2 ^ (2 ^ 3))) ∈ (evalBoolSet (2 ^ 3) α).val :=
  Iff.rfl

private theorem deduces_three_stage8 (a b c d : FiniteLogicSemiring (2 ^ 3)) :
    Deduces {ofStage 8 a, ofStage 8 b, ofStage 8 c} (ofStage 8 d) ↔
      stageSet 8 a ∩ stageSet 8 b ∩ stageSet 8 c ⊆ stageSet 8 d :=
  deduces_three_ofStage 8 a b c d

private theorem val_mask105 : ((105 : Fin (2 ^ ((8 : ℕ+) : ℕ))).1) = 105 := by
  change 105 % 2 ^ 8 = 105; decide

private theorem val_mask255 : ((255 : Fin (2 ^ ((8 : ℕ+) : ℕ))).1) = 255 := by
  change 255 % 2 ^ 8 = 255; decide

private theorem testBit_105_iff (i j k : Fin 2) :
    (105 : ℕ).testBit (groupAtomIdx 2 i j k).1 = true ↔ (i.1 + j.1) % 2 = k.1 := by
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    rcases fin2_cases k with rfl | rfl <;> decide

private theorem testBit_255_eq_true (i j k : Fin 2) :
    (255 : ℕ).testBit (groupAtomIdx 2 i j k).1 = true := by
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    rcases fin2_cases k with rfl | rfl <;> decide

private theorem fin256_eq_of_testBit {m a : Fin (2 ^ ((8 : ℕ+) : ℕ))}
    (h : ∀ q < 8, m.1.testBit q = a.1.testBit q) : m = a := by
  refine Fin.ext (Nat.eq_of_testBit_eq fun q ↦ ?_)
  by_cases hq : q < 8
  · exact h q hq
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (show m.1 < 2 ^ 8 from m.isLt)
        (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (show a.1 < 2 ^ 8 from a.isLt)
        (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- **Example 4 (`n = 2`, intersection)**: `A_{G1} ∩ A_{G2} ∩ A_{G3} = {105, 255}` in `Fin 256`,
proved structurally by bit analysis on `testBit 0..7` (`main.tex`, line 459). -/
theorem example4_n2_intersection :
    stageSet 8 (groupAxiomG1 2) ∩ stageSet 8 (groupAxiomG2 2) ∩ stageSet 8 (groupAxiomG3 2) =
      {105, 255} := by
  ext m
  rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
    mem_stageSet8_iff, mem_stageSet8_iff, mem_stageSet8_iff, mem_evalBoolSet_groupAxiomG1,
    mem_evalBoolSet_groupAxiomG2, mem_evalBoolSet_groupAxiomG3]
  dsimp only [Fin.val_mk]
  constructor
  · rintro ⟨⟨⟨hg1a, hg1b⟩, hg2⟩, hg3⟩
    have hb0 : m.1.testBit 0 = true := hg2 0
    have hb5 : m.1.testBit 5 = true := hg2 1
    have hb13 : m.1.testBit 1 = true ∨ m.1.testBit 3 = true := by
      rcases hg3 1 with ⟨y, hy⟩
      rcases fin2_cases y with rfl | rfl <;> [exact Or.inl hy; exact Or.inr hy]
    cases hb1 : m.1.testBit 1
    · left
      have hb3 : m.1.testBit 3 = true := by simpa [hb1] using hb13
      have hb6 : m.1.testBit 6 = true := hg1a 1 1 0 1 0 1 hb3 hb3 hb5
      have hb4 : m.1.testBit 4 = false := by
        by_contra h
        have h1 : m.1.testBit 1 = true :=
          hg1a 1 0 1 0 1 0 hb5 (Bool.eq_true_of_not_eq_false h) hb3
        simp [hb1] at h1
      have hb2 : m.1.testBit 2 = false := by
        by_contra h
        have h1 : m.1.testBit 1 = true :=
          hg1b 1 0 1 1 0 0 hb5 (Bool.eq_true_of_not_eq_false h) hb3
        simp [hb1] at h1
      have hb7 : m.1.testBit 7 = false := by
        by_contra h
        have h2 : m.1.testBit 2 = true :=
          hg1a 1 1 0 1 1 0 hb3 (Bool.eq_true_of_not_eq_false h) hb3
        simp [hb2] at h2
      refine fin256_eq_of_testBit fun q hq ↦ ?_
      rw [val_mask105]
      have hq8 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
      rcases hq8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        [rw [hb0]; rw [hb1]; rw [hb2]; rw [hb3]; rw [hb4]; rw [hb5]; rw [hb6]; rw [hb7]] <;>
        decide
    · right
      have hb4 : m.1.testBit 4 = true := hg1a 1 0 0 0 0 1 hb1 hb0 hb5
      have hb2 : m.1.testBit 2 = true := hg1b 0 0 0 0 1 0 hb0 hb4 hb0
      have hb6 : m.1.testBit 6 = true := hg1b 0 0 0 0 1 1 hb0 hb4 hb4
      have hb3 : m.1.testBit 3 = true := hg1b 1 0 0 0 1 0 hb1 hb4 hb0
      have hb7 : m.1.testBit 7 = true := hg1b 1 0 0 0 1 1 hb1 hb4 hb4
      refine fin256_eq_of_testBit fun q hq ↦ ?_
      rw [val_mask255]
      have hq8 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
      rcases hq8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        [rw [hb0]; rw [hb1]; rw [hb2]; rw [hb3]; rw [hb4]; rw [hb5]; rw [hb6]; rw [hb7]] <;>
        decide
  · rintro (rfl | rfl)
    · rw [val_mask105]
      refine ⟨⟨⟨fun x y z a b c hxyz hyab hxbc ↦ ?_, fun x y z a b c hxyz hyab hzac ↦ ?_⟩,
        fun x ↦ ?_⟩, fun x ↦ ⟨x, ?_⟩⟩ <;> simp only [testBit_105_iff] at * <;> omega
    · rw [val_mask255]
      exact ⟨⟨⟨fun _ _ _ _ _ _ _ _ _ ↦ testBit_255_eq_true _ _ _,
        fun _ _ _ _ _ _ _ _ _ ↦ testBit_255_eq_true _ _ _⟩,
        fun x ↦ testBit_255_eq_true x 0 x⟩, fun x ↦ ⟨0, testBit_255_eq_true x 0 0⟩⟩

/-- **Example 4 (`n = 2`, question set)**: `A_Q^{(8)} = (A_1 ∪ A_2) ∩ (A_3 ∪ A_4)` (`l. 459`). -/
theorem example4_n2_Q_set :
    stageSet 8 (groupQuestionQ 2) = (atomSet 8 0 ∪ atomSet 8 1) ∩ (atomSet 8 2 ∪ atomSet 8 3) := by
  have hQ : groupQuestionQ 2 =
      (varX (8 : ℕ+) 0 + varX (8 : ℕ+) 1) * (varX (8 : ℕ+) 2 + varX (8 : ℕ+) 3) := by
    rw [groupQuestionQ, Fin.prod_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; rfl
  rw [hQ, stageSet_mul, stageSet_add, stageSet_add, stageSet_varX, stageSet_varX, stageSet_varX,
    stageSet_varX]
  rfl

/-- **Example 4 (`n = 2`, deduction)**: `{G1, G2, G3} ⊢ Q` (`main.tex`, line 459). -/
theorem example4_n2_deduces :
    Deduces {ofStage 8 (groupAxiomG1 2), ofStage 8 (groupAxiomG2 2), ofStage 8 (groupAxiomG3 2)}
      (ofStage 8 (groupQuestionQ 2)) := by
  rw [deduces_three_stage8, example4_n2_intersection]
  intro m hm
  rw [mem_stageSet8_iff, mem_evalBoolSet_groupQuestionQ]
  dsimp only [Fin.val_mk]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · rw [val_mask105]; intro y; refine ⟨y, ?_⟩; rw [testBit_105_iff]; omega
  · rw [val_mask255]; intro y; exact ⟨0, testBit_255_eq_true 0 y 0⟩

end Example4

end Papers.arxiv_2401_09043
