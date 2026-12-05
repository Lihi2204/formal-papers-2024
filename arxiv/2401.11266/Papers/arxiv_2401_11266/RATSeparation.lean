module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Yolcu, "Lower bounds for set-blocked
   clauses proofs", arXiv:2401.11266, https://arxiv.org/abs/2401.11266. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11266.ERNormalization
public import Papers.arxiv_2401_11266.BitPigeonholeER
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Separation of `RAT⁻` from `SBC⁻` Using Guarded Extension Variables

This module formalizes the minimum-size clean `ER` choice (`main.tex:852-865`), shared
restricted-`SBC` derivation helpers, Section 4.1 (`main.tex:867-1095`), and Theorem 2
(`thm:RAT-from-SBC`, `main.tex:388-392`) of Emre Yolcu, "Lower bounds for set-blocked clauses
proofs" (`arXiv:2401.11266`).

## Main definitions

* `clauseDisjLit`: disjunction `p ∨ Γ` of a literal with every clause of a formula.
* `minERExtensionSteps`, `minERExtensionClauses`, `minERResProof`, `extVars`: fixed minimum-size
  clean `ER` proof choice (`main.tex:852-865`).
* `guardRAT`: the transformation `𝒢(Γ)` (`eq:unsatisfiable-projection-transformation`,
  `main.tex:873-879`).

## Main results

* `projection_easy_for_rat`: Lemma `thm:projection-easy-for-RAT` (`main.tex:887-890`,
  [YH23, Lemma 5.1]), proved directly under standard Lean axioms.
* `projection_hard_for_sbc`: Lemma `thm:projection-hard-for-SBC` (`main.tex:974-977`).
* `separation_rat_from_sbc` & `rat_separated_from_sbc`: Theorem `thm:separation-RAT-from-SBC`
  (`main.tex:1073-1076`) and Theorem 2 (`thm:RAT-from-SBC`, `main.tex:388-392`).
-/

public section

namespace Papers.arxiv_2401_11266

open Cslib.Logic.PL Finset

/-! ### Shared Helpers: Unit Propagation, Clause Disjunction, and Restricted `SBC` Derivations -/

section SharedHelpers

variable {V : Type*} [DecidableEq V]

/-- Disjunction of a literal `p` with every clause of a formula `Γ`: `p ∨ Γ` (`main.tex:440`). -/
def clauseDisjLit (p : Literal V) (Γ : ClauseSet V) : ClauseSet V :=
  Γ.image (insert p)

lemma mem_clauseDisjLit {p : Literal V} {Γ : ClauseSet V} {C : Finset (Literal V)} :
    C ∈ clauseDisjLit p Γ ↔ ∃ D ∈ Γ, insert p D = C := by
  simp [clauseDisjLit]

lemma card_clauseDisjLit_le (p : Literal V) (Γ : ClauseSet V) :
    (clauseDisjLit p Γ).card ≤ Γ.card :=
  Finset.card_image_le

/-- If `L` is tautological, then `Φ ⊢₁ L` in a single unit-propagation step. -/
private lemma unitPropDerives_of_isTautology (Φ : ClauseSet V) {L : Finset (Literal V)}
    (ht : IsTautology L) : UnitPropDerives Φ L := by
  obtain ⟨l, hl, hln⟩ := isTautology_iff.mp ht
  set Ψ := Φ ∪ L.image fun m => {m.negate}
  have h1 : ({l.negate} : Finset (Literal V)) ∈ Ψ :=
    mem_union_right _ (mem_image.mpr ⟨l, hl, rfl⟩)
  have h2 : ({l} : Finset (Literal V)) ∈ Ψ :=
    mem_union_right _ (mem_image.mpr ⟨l.negate, hln, by simp [negate_negate]⟩)
  have hstep : IsUnitResStep Ψ ∅ := by
    rcases l with ⟨v, b⟩
    cases b
    · exact isUnitResStep_iff.mpr (Or.inl ⟨{(v, true)}, h1, {(v, false)}, h2, v,
        Or.inl (card_singleton _), isResolvent_iff.mpr ⟨mem_singleton_self _,
          mem_singleton_self _, by simpa using (isNontaut_empty (V := V)), by simp⟩⟩)
    · exact isUnitResStep_iff.mpr (Or.inl ⟨{(v, true)}, h2, {(v, false)}, h1, v,
        Or.inl (card_singleton _), isResolvent_iff.mpr ⟨mem_singleton_self _,
          mem_singleton_self _, by simpa using (isNontaut_empty (V := V)), by simp⟩⟩)
  rw [unitPropDerives_iff]
  exact ⟨traceOfClauses Ψ [∅],
    isUnitPropProof_iff.mpr (isClauseProof_traceOfClauses
      (IsClauseDerivation.singleton hstep) (by simp))⟩

/-- Unit-propagation derivation of `∅` from a clause `C ⊆ L` when unit negations of `L` are
present. -/
private lemma unitProp_chain_of_subset {Ψ : ClauseSet V} {C L : Finset (Literal V)}
    (hunits : ∀ l ∈ L, ({l.negate} : Finset (Literal V)) ∈ Ψ)
    (hC : C ∈ Ψ) (hnt : IsNontaut C) (hsub : C ⊆ L) :
    ∃ cs : List (Finset (Literal V)),
      IsClauseDerivation IsUnitResStep Ψ cs ∧ (∅ : Finset (Literal V)) ∈ Ψ ∪ cs.toFinset := by
  induction C using Finset.induction generalizing Ψ with
  | empty => exact ⟨[], IsClauseDerivation.nil _ _, mem_union_left _ hC⟩
  | @insert l S hlnot ih =>
    have hlL : l ∈ L := hsub (mem_insert_self _ _)
    have hunit : ({l.negate} : Finset (Literal V)) ∈ Ψ := hunits l hlL
    have hntS : IsNontaut S := hnt.subset (subset_insert l S)
    have hstep : IsUnitResStep Ψ S := by
      rcases l with ⟨v, b⟩
      cases b
      · have hEq : S = ({(v, true)} : Finset (Literal V)).erase (v, true) ∪
            (insert (v, false) S).erase (v, false) := by
          simp [Finset.erase_insert hlnot]
        exact isUnitResStep_iff.mpr (Or.inl ⟨{(v, true)}, hunit, insert (v, false) S, hC, v,
          Or.inl (card_singleton _), isResolvent_iff.mpr ⟨mem_singleton_self _,
            mem_insert_self _ _, hEq ▸ hntS, hEq⟩⟩)
      · have hEq : S = (insert (v, true) S).erase (v, true) ∪
            ({(v, false)} : Finset (Literal V)).erase (v, false) := by
          simp [Finset.erase_insert hlnot]
        exact isUnitResStep_iff.mpr (Or.inl ⟨insert (v, true) S, hC, {(v, false)}, hunit, v,
          Or.inr (card_singleton _), isResolvent_iff.mpr ⟨mem_insert_self _ _,
            mem_singleton_self _, hEq ▸ hntS, hEq⟩⟩)
    obtain ⟨cs, hd, hbot⟩ := ih (Ψ := Ψ ∪ [S].toFinset)
      (fun m hm => mem_union_left _ (hunits m hm)) (by simp) hntS ((subset_insert l S).trans hsub)
    refine ⟨S :: cs, (IsClauseDerivation.singleton hstep).append hd, ?_⟩
    simpa [List.toFinset_cons, union_assoc] using hbot

private lemma unitPropDerives_of_mem_subset' {Φ : ClauseSet V} {C L : Finset (Literal V)}
    (hC : C ∈ Φ) (hnt : IsNontaut C) (hsub : C ⊆ L) : UnitPropDerives Φ L := by
  rw [unitPropDerives_iff]
  obtain ⟨cs, hd, hbot⟩ := unitProp_chain_of_subset
    (Ψ := Φ ∪ L.image fun m => {m.negate})
    (fun l hl => mem_union_right _ (mem_image.mpr ⟨l, hl, rfl⟩))
    (mem_union_left _ hC) hnt hsub
  exact ⟨traceOfClauses _ cs, isUnitPropProof_iff.mpr (isClauseProof_traceOfClauses hd hbot)⟩

/-- Shared helper for Lemmas `thm:projection-hard-for-SBC` and
`thm:guarding-blocked-pair-hard-for-SBC`: restricting an `SBC` clause derivation under a partial
assignment `α` supported on a set `B` disjoint from `varsFormula Γ` yields an `SBC` clause
derivation from `Γ`, provided every non-satisfied clause has an `SBC` witness set `L` disjoint
from `B`. -/
lemma restrict_sbc_derivation {Γ Ψ : ClauseSet V} {B : Finset V} {α : PartialAssign V}
    (hΓΨ : Γ ⊆ Ψ) (hdisjB : Disjoint (varsFormula Γ) B)
    (hsupp : ∀ v, (α v).isSome ↔ v ∈ B)
    {sbcCs : List (Finset (Literal V))}
    (hL_good : ∀ (i : ℕ) (hi : i < sbcCs.length), ¬ SatisfiesClause α sbcCs[i] →
      ∃ L, IsSBC sbcCs[i] L (Ψ ∪ (sbcCs.take i).toFinset) ∧ Disjoint (varsClause L) B) :
    IsClauseDerivation (fun Φ C => IsSBCClause C Φ) Γ
      ((sbcCs.filter fun C => decide (¬ SatisfiesClause α C)).map (restrictClause α)) := by
  have hfilter_toFinset : ∀ (xs : List (Finset (Literal V))),
      ((xs.filter fun C => decide (¬ SatisfiesClause α C)).map (restrictClause α)).toFinset =
        restrictFormula α xs.toFinset := by
    intro xs
    ext D
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
      mem_restrictFormula]
    constructor
    · rintro ⟨C, ⟨hC, hunsat⟩, rfl⟩
      exact ⟨C, hC, hunsat, rfl⟩
    · rintro ⟨C, hC, hunsat, rfl⟩
      exact ⟨C, ⟨hC, hunsat⟩, rfl⟩
  induction sbcCs using List.reverseRecOn with
  | nil => simp [IsClauseDerivation.nil]
  | append_singleton init C ih =>
    have hL_init : ∀ (i : ℕ) (hi : i < init.length), ¬ SatisfiesClause α init[i] →
        ∃ L, IsSBC init[i] L (Ψ ∪ (init.take i).toFinset) ∧ Disjoint (varsClause L) B := by
      intro i hi hunsat
      have hi' : i < (init ++ [C]).length := by simp; omega
      have hget : (init ++ [C])[i]'hi' = init[i] := List.getElem_append_left hi
      have htake : (init ++ [C]).take i = init.take i := by
        rw [List.take_append_of_le_length (Nat.le_of_lt hi)]
      have hres := hL_good i hi' (hget.symm ▸ hunsat)
      rwa [hget, htake] at hres
    have hd_init := ih hL_init
    rw [List.filter_append, List.map_append]
    by_cases hsatC : SatisfiesClause α C
    · simpa [hsatC] using hd_init
    · rw [show [C].filter (fun C => decide (¬ SatisfiesClause α C)) = [C] by simp [hsatC],
        List.map_cons, List.map_nil]
      refine hd_init.append (IsClauseDerivation.singleton ?_)
      rw [hfilter_toFinset]
      have hlen : init.length < (init ++ [C]).length := by simp
      have hgetC : (init ++ [C])[init.length]'hlen = C := by simp
      have htakeC : (init ++ [C]).take init.length = init := by simp
      obtain ⟨L, hSBC, hLB⟩ := hL_good init.length hlen (hgetC.symm ▸ hsatC)
      rw [hgetC, htakeC] at hSBC
      obtain ⟨hCnt, hLne, hLC, hblock⟩ := isSBC_iff.mp hSBC
      refine isSBCClause_iff.mpr ⟨L, isSBC_iff.mpr ⟨hCnt.subset (restrictClause_subset α C),
        hLne, ?_, ?_⟩⟩
      · intro l hl
        refine mem_restrictClause.mpr ⟨hLC hl, ?_⟩
        have hlnotB : l.1 ∉ B := Finset.disjoint_left.mp hLB (mem_varsClause.mpr ⟨l.2, hl⟩)
        have hnone : α l.1 = none :=
          Option.not_isSome_iff_eq_none.mp fun hs => hlnotB ((hsupp l.1).mp hs)
        simp [hnone]
      · intro D' hD' hDnL hDL
        rcases mem_union.mp hD' with hD'Γ | hD'init
        · have htaut := hblock D' (mem_union_left _ (hΓΨ hD'Γ)) hDnL hDL
          obtain ⟨q, hq, hqn⟩ := isTautology_iff.mp htaut
          have hqnotB : q.1 ∉ B := by
            intro hqB
            have hnotD' : ∀ l ∈ D', l.1 ∉ B := fun l hl hlB =>
              Finset.disjoint_left.mp hdisjB
                (mem_varsFormula.mpr ⟨D', hD'Γ, mem_varsClause.mpr ⟨l.2, hl⟩⟩) hlB
            have hqC : q ∈ C := by
              rcases mem_union.mp hq with h | h
              · exact (mem_sdiff.mp h).1
              · exact absurd hqB (hnotD' q (mem_sdiff.mp h).1)
            have hqnC : q.negate ∈ C := by
              rcases mem_union.mp hqn with h | h
              · exact (mem_sdiff.mp h).1
              · exact absurd (by simpa [Std.Sat.Literal.negate] using hqB)
                  (hnotD' q.negate (mem_sdiff.mp h).1)
            exact isNontaut_iff.mp hCnt q hqC hqnC
          have hαq : α q.1 = none :=
            Option.not_isSome_iff_eq_none.mp fun hs => hqnotB ((hsupp q.1).mp hs)
          refine isTautology_iff.mpr ⟨q, ?_, ?_⟩
          · rcases mem_union.mp hq with h | h
            · obtain ⟨hqC, hqnotL⟩ := mem_sdiff.mp h
              exact mem_union_left _ (mem_sdiff.mpr
                ⟨mem_restrictClause.mpr ⟨hqC, by simp [hαq]⟩, hqnotL⟩)
            · exact mem_union_right _ h
          · rcases mem_union.mp hqn with h | h
            · obtain ⟨hqnC, hqnnotL⟩ := mem_sdiff.mp h
              exact mem_union_left _ (mem_sdiff.mpr
                ⟨mem_restrictClause.mpr ⟨hqnC, by simp [Std.Sat.Literal.negate, hαq]⟩, hqnnotL⟩)
            · exact mem_union_right _ h
        · obtain ⟨D, hDinit, hunsatD, rfl⟩ := mem_restrictFormula.mp hD'init
          have hDnL_D : (D ∩ negLitSet L).Nonempty := by
            obtain ⟨l, hl⟩ := hDnL
            obtain ⟨hlD', hlL⟩ := mem_inter.mp hl
            exact ⟨l, mem_inter.mpr ⟨restrictClause_subset α D hlD', hlL⟩⟩
          have hDL_D : Disjoint D L := by
            rw [Finset.disjoint_left]
            intro l hlD hlL
            have hlnotB : l.1 ∉ B := Finset.disjoint_left.mp hLB (mem_varsClause.mpr ⟨l.2, hlL⟩)
            have hnone : α l.1 = none :=
              Option.not_isSome_iff_eq_none.mp fun hs => hlnotB ((hsupp l.1).mp hs)
            exact Finset.disjoint_left.mp hDL (mem_restrictClause.mpr ⟨hlD, by simp [hnone]⟩) hlL
          have htaut := hblock D (mem_union_right _ hDinit) hDnL_D hDL_D
          obtain ⟨q, hq, hqn⟩ := isTautology_iff.mp htaut
          have hqnotB : q.1 ∉ B := by
            intro hqB
            obtain ⟨b, hαq⟩ := Option.isSome_iff_exists.mp ((hsupp q.1).mpr hqB)
            by_cases hqb : q.2 = b
            · rcases mem_union.mp hq with h | h
              · exact hsatC (satisfiesClause_iff.mpr
                  ⟨q, (mem_sdiff.mp h).1, satisfiesLit_iff.mpr (hqb ▸ hαq)⟩)
              · exact hunsatD (satisfiesClause_iff.mpr
                  ⟨q, (mem_sdiff.mp h).1, satisfiesLit_iff.mpr (hqb ▸ hαq)⟩)
            · have hqnb : (!q.2) = b := by
                revert hqb; cases q.2 <;> cases b <;> decide
              rcases mem_union.mp hqn with h | h
              · exact hsatC (satisfiesClause_iff.mpr
                  ⟨q.negate, (mem_sdiff.mp h).1,
                    satisfiesLit_iff.mpr (by
                      rw [show q.negate.1 = q.1 from rfl, show q.negate.2 = !q.2 from rfl, hqnb]
                      exact hαq)⟩)
              · exact hunsatD (satisfiesClause_iff.mpr
                  ⟨q.negate, (mem_sdiff.mp h).1,
                    satisfiesLit_iff.mpr (by
                      rw [show q.negate.1 = q.1 from rfl, show q.negate.2 = !q.2 from rfl, hqnb]
                      exact hαq)⟩)
          have hαq : α q.1 = none :=
            Option.not_isSome_iff_eq_none.mp fun hs => hqnotB ((hsupp q.1).mp hs)
          refine isTautology_iff.mpr ⟨q, ?_, ?_⟩
          · rcases mem_union.mp hq with h | h
            · obtain ⟨hqC, hqnotL⟩ := mem_sdiff.mp h
              exact mem_union_left _ (mem_sdiff.mpr
                ⟨mem_restrictClause.mpr ⟨hqC, by simp [hαq]⟩, hqnotL⟩)
            · obtain ⟨hqD, hqnotL⟩ := mem_sdiff.mp h
              exact mem_union_right _ (mem_sdiff.mpr
                ⟨mem_restrictClause.mpr ⟨hqD, by simp [hαq]⟩, hqnotL⟩)
          · rcases mem_union.mp hqn with h | h
            · obtain ⟨hqnC, hqnnotL⟩ := mem_sdiff.mp h
              exact mem_union_left _ (mem_sdiff.mpr
                ⟨mem_restrictClause.mpr ⟨hqnC, by simp [Std.Sat.Literal.negate, hαq]⟩, hqnnotL⟩)
            · obtain ⟨hqnD, hqnnotL⟩ := mem_sdiff.mp h
              exact mem_union_right _ (mem_sdiff.mpr
                ⟨mem_restrictClause.mpr ⟨hqnD, by simp [Std.Sat.Literal.negate, hαq]⟩, hqnnotL⟩)

end SharedHelpers

/-! ### Minimum-Size Clean `ER` Choice (`main.tex:852-865`) -/

section MinCleanER

private lemma exists_min_clean_er (Γ : ClauseSet ℕ) (hunsat : ¬ FormulaSat Γ) :
    ∃ (steps : List (ℕ × Literal ℕ × Literal ℕ)) (Λ : ClauseSet ℕ) (pf : List (ClauseSet ℕ)),
      IsCleanExtensionSeq Γ steps Λ ∧
      IsResProof (Γ ∪ Λ) pf ∧
      ProofNoNewVars (Γ ∪ Λ) pf ∧
      ((Λ.card + pf.length : ℕ) : ℕ∞) = sizeER Γ := by
  obtain ⟨pf₀, hpf₀, -⟩ := exists_isResProof_le_two_pow (varsFormula Γ).card le_rfl hunsat
  have hex : ∃ Λ pf, IsERProof Γ Λ pf :=
    ⟨∅, pf₀, isERProof_iff.mpr ⟨isExtension_iff.mpr ⟨[], .nil Γ⟩, by simpa using hpf₀⟩⟩
  obtain ⟨Λ₀, pf₁, hER₀, hsize₀⟩ := exists_min_erProof hex
  obtain ⟨steps, Λ, pf, hclean, hres, hvars, hle⟩ := er_normalize hER₀
  have hER : IsERProof Γ Λ pf :=
    isERProof_iff.mpr ⟨isExtension_iff.mpr ⟨steps, hclean.to_isExtensionSeq⟩, hres⟩
  have h1 : sizeER Γ ≤ ((Λ.card + pf.length : ℕ) : ℕ∞) := sizeER_le_of_proof hER
  have h2 : ((Λ.card + pf.length : ℕ) : ℕ∞) ≤ sizeER Γ :=
    (ENat.natCast_le_natCast.mpr hle).trans (le_of_eq hsize₀)
  exact ⟨steps, Λ, pf, hclean, hres, hvars, le_antisymm h2 h1⟩

/-- Fixed minimum-size clean `ER` extension steps for an unsatisfiable formula `Γ` (empty if `Γ`
is satisfiable, `main.tex:852-865`). -/
noncomputable def minERExtensionSteps (Γ : ClauseSet ℕ) :
    List (ℕ × Literal ℕ × Literal ℕ) := by
  classical
  exact if h : ¬ FormulaSat Γ then (exists_min_clean_er Γ h).choose else []

/-- Fixed minimum-size clean `ER` extension clauses `Λ` for `Γ` (`main.tex:852-860`). -/
noncomputable def minERExtensionClauses (Γ : ClauseSet ℕ) : ClauseSet ℕ := by
  classical
  exact if h : ¬ FormulaSat Γ then (exists_min_clean_er Γ h).choose_spec.choose else ∅

/-- Fixed minimum-size clean `ER` resolution part `Π` for `Γ` (`main.tex:852-865`). -/
noncomputable def minERResProof (Γ : ClauseSet ℕ) : List (ClauseSet ℕ) := by
  classical
  exact if h : ¬ FormulaSat Γ then
    (exists_min_clean_er Γ h).choose_spec.choose_spec.choose
  else []

/-- The set of extension variables `{x_1, ..., x_{t(Γ)}}` used by the chosen minimum-size clean
`ER` proof of `Γ` (`main.tex:861-862`). -/
noncomputable def extVars (Γ : ClauseSet ℕ) : Finset ℕ :=
  ((minERExtensionSteps Γ).map Prod.fst).toFinset

lemma extVars_eq (Γ : ClauseSet ℕ) :
    extVars Γ = ((minERExtensionSteps Γ).map Prod.fst).toFinset := by rfl

lemma minCleanER_spec {Γ : ClauseSet ℕ} (hunsat : ¬ FormulaSat Γ) :
    IsCleanExtensionSeq Γ (minERExtensionSteps Γ) (minERExtensionClauses Γ) ∧
    IsResProof (Γ ∪ minERExtensionClauses Γ) (minERResProof Γ) ∧
    ProofNoNewVars (Γ ∪ minERExtensionClauses Γ) (minERResProof Γ) ∧
    (((minERExtensionClauses Γ).card + (minERResProof Γ).length : ℕ) : ℕ∞) = sizeER Γ := by
  simp only [minERExtensionSteps, minERExtensionClauses, minERResProof, hunsat]
  exact (exists_min_clean_er Γ hunsat).choose_spec.choose_spec.choose_spec

lemma extVars_eq_empty_of_sat {Γ : ClauseSet ℕ} (hsat : FormulaSat Γ) : extVars Γ = ∅ := by
  have hns : ¬ ¬ FormulaSat Γ := not_not.mpr hsat
  simp [extVars, minERExtensionSteps, hns]

lemma disjoint_varsFormula_extVars (Γ : ClauseSet ℕ) :
    Disjoint (varsFormula Γ) (extVars Γ) := by
  by_cases hsat : FormulaSat Γ
  · rw [extVars_eq_empty_of_sat hsat]; simp
  · exact (minCleanER_spec hsat).1.nodup_vars.2

lemma card_extVars_le_sizeER {Γ : ClauseSet ℕ} {M : ℕ}
    (hER : sizeER Γ ≤ (M : ℕ∞)) : (extVars Γ).card ≤ M := by
  by_cases hsat : FormulaSat Γ
  · rw [extVars_eq_empty_of_sat hsat]; simp
  · obtain ⟨hclean, -, -, hsize⟩ := minCleanER_spec hsat
    have h1 : (extVars Γ).card ≤ (minERExtensionSteps Γ).length := by
      simpa [extVars, List.length_map] using
        List.toFinset_card_le ((minERExtensionSteps Γ).map Prod.fst)
    have h2 : (minERExtensionClauses Γ).card = 3 * (minERExtensionSteps Γ).length :=
      hclean.card_eq
    have h3 : (minERExtensionClauses Γ).card + (minERResProof Γ).length ≤ M :=
      ENat.natCast_le_natCast.mp (hsize.trans_le hER)
    omega

end MinCleanER

/-! ### Section 4.1: Separation of `RAT⁻` from `SBC⁻` (`main.tex:867-1095`) -/

section RATFromSBC

/-- The transformation `𝒢(Γ) := Γ ∪ ⋃_{x ∈ extVars Γ} [(x ∨ Γ) ∪ (¬x ∨ Γ)]`
(`eq:unsatisfiable-projection-transformation`, `main.tex:873-879`). -/
noncomputable def guardRAT (Γ : ClauseSet ℕ) : ClauseSet ℕ :=
  Γ ∪ (extVars Γ).biUnion fun x =>
    clauseDisjLit (x, true) Γ ∪ clauseDisjLit (x, false) Γ

lemma subset_guardRAT (Γ : ClauseSet ℕ) : Γ ⊆ guardRAT Γ := subset_union_left

lemma mem_guardRAT {Γ : ClauseSet ℕ} {C : Finset (Literal ℕ)} :
    C ∈ guardRAT Γ ↔
      C ∈ Γ ∨ ∃ x ∈ extVars Γ, ∃ b : Bool, ∃ D ∈ Γ, insert (x, b) D = C := by
  simp only [guardRAT, mem_union, mem_biUnion, mem_clauseDisjLit]
  constructor
  · rintro (h | ⟨x, hx, ⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, hx, true, D, hD, rfl⟩
    · exact Or.inr ⟨x, hx, false, D, hD, rfl⟩
  · rintro (h | ⟨x, hx, b, D, hD, rfl⟩)
    · exact Or.inl h
    · cases b
      · exact Or.inr ⟨x, hx, Or.inr ⟨D, hD, rfl⟩⟩
      · exact Or.inr ⟨x, hx, Or.inl ⟨D, hD, rfl⟩⟩

lemma isNontautFormula_guardRAT {Γ : ClauseSet ℕ} (hΓ : IsNontautFormula Γ) :
    IsNontautFormula (guardRAT Γ) := by
  rw [isNontautFormula_iff]
  intro C hC
  rcases mem_guardRAT.mp hC with hCΓ | ⟨y, hy, b', D, hDΓ, rfl⟩
  · exact isNontautFormula_iff.mp hΓ C hCΓ
  · exact isNontaut_insert_fresh (isNontautFormula_iff.mp hΓ D hDΓ) fun hyD =>
      Finset.disjoint_left.mp (disjoint_varsFormula_extVars Γ)
        (mem_varsFormula.mpr ⟨D, hDΓ, hyD⟩) hy

lemma formulaSat_guardRAT_iff (Γ : ClauseSet ℕ) :
    FormulaSat (guardRAT Γ) ↔ FormulaSat Γ := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := formulaSat_iff.mp h
    exact formulaSat_iff.mpr ⟨σ, fun C hC => hσ C (subset_guardRAT Γ hC)⟩
  · intro hsat
    obtain ⟨σ, hσ⟩ := formulaSat_iff.mp hsat
    refine formulaSat_iff.mpr ⟨σ, fun C hC => ?_⟩
    rcases mem_guardRAT.mp hC with hCΓ | ⟨x, -, b, D, hD, rfl⟩
    · exact hσ C hCΓ
    · obtain ⟨l, hl, hlsat⟩ := hσ D hD
      exact ⟨l, mem_insert_of_mem hl, hlsat⟩

lemma varsFormula_guardRAT {Γ : ClauseSet ℕ} (hunsat : ¬ FormulaSat Γ) :
    varsFormula (guardRAT Γ) = varsFormula Γ ∪ extVars Γ := by
  have hΓne : Γ.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    subst hem
    exact hunsat (formulaSat_iff.mpr ⟨fun _ => false, fun _ h => by simp at h⟩)
  obtain ⟨D₀, hD₀⟩ := hΓne
  ext v
  simp only [mem_varsFormula, mem_guardRAT, mem_varsClause, mem_union]
  constructor
  · rintro ⟨C, hCΓ | ⟨x, hx, b, D, hD, rfl⟩, b', hb'⟩
    · exact Or.inl ⟨C, hCΓ, b', hb'⟩
    · rcases mem_insert.mp hb' with h | h
      · have hvx : v = x := congrArg Prod.fst h
        exact Or.inr (hvx ▸ hx)
      · exact Or.inl ⟨D, hD, b', h⟩
  · rintro (⟨C, hC, b, hb⟩ | hv)
    · exact ⟨C, Or.inl hC, b, hb⟩
    · exact ⟨insert (v, true) D₀, Or.inr ⟨v, hv, true, D₀, hD₀, rfl⟩, true, mem_insert_self _ _⟩

lemma proj_guardRAT {Γ : ClauseSet ℕ} {x : ℕ} (hx : x ∈ extVars Γ) (b : Bool) :
    proj (x, b) (guardRAT Γ) = Γ := by
  have hxΓ : x ∉ varsFormula Γ := Finset.disjoint_right.mp (disjoint_varsFormula_extVars Γ) hx
  ext C
  rw [mem_proj]
  constructor
  · rintro ⟨D, hD, hxbD, rfl⟩
    rcases mem_guardRAT.mp hD with hDΓ | ⟨y, hy, b', E, hE, rfl⟩
    · exact absurd (mem_varsFormula.mpr ⟨D, hDΓ, mem_varsClause.mpr ⟨b, hxbD⟩⟩) hxΓ
    · rcases mem_insert.mp hxbD with heq | hxbE
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hnotE : (x, b) ∉ E := fun h =>
          hxΓ (mem_varsFormula.mpr ⟨E, hE, mem_varsClause.mpr ⟨b, h⟩⟩)
        rwa [Finset.erase_insert hnotE]
      · exact absurd (mem_varsFormula.mpr ⟨E, hE, mem_varsClause.mpr ⟨b, hxbE⟩⟩) hxΓ
  · intro hC
    have hnotC : (x, b) ∉ C := fun h =>
      hxΓ (mem_varsFormula.mpr ⟨C, hC, mem_varsClause.mpr ⟨b, h⟩⟩)
    exact ⟨insert (x, b) C, mem_guardRAT.mpr (Or.inr ⟨x, hx, b, C, hC, rfl⟩),
      mem_insert_self _ _, Finset.erase_insert hnotC⟩

/-- **Lemma `thm:projection-easy-for-RAT`** (`main.tex:887-890`, [YH23, Lemma 5.1]):
For every nontautological formula `Γ`, `size_{RAT⁻}(𝒢(Γ)) ≤ size_ER(Γ)`. -/
theorem projection_easy_for_rat {Γ : ClauseSet ℕ} (hΓ : IsNontautFormula Γ) :
    sizeRATNoNew (guardRAT Γ) ≤ sizeER Γ := by
  by_cases hsat : FormulaSat Γ
  · rw [sizeER_eq_top_of_sat hsat]
    exact le_top
  · obtain ⟨hclean, hres, hres_vars, hsize⟩ := minCleanER_spec hsat
    rw [← hsize]
    have hbuild_ext : ∀ {steps : List (ℕ × Literal ℕ × Literal ℕ)} {Λ : ClauseSet ℕ},
        IsCleanExtensionSeq Γ steps Λ →
        (steps.map Prod.fst).toFinset ⊆ extVars Γ →
        ∃ cs : List (Finset (Literal ℕ)),
          cs.length = Λ.card ∧
          cs.toFinset = Λ ∧
          IsClauseDerivation IsRATStep (guardRAT Γ) cs ∧
          ∀ C ∈ cs, varsClause C ⊆ varsFormula (guardRAT Γ) := by
      intro steps Λ hcl hsubX
      induction hcl with
      | nil =>
        exact ⟨[], by simp, by simp, IsClauseDerivation.nil _ _, fun _ h => by simp at h⟩
      | @cons Λ steps x p q hprev hfresh hp hq hpq ih =>
        have hsub_prev : (steps.map Prod.fst).toFinset ⊆ extVars Γ := by
          intro v hv
          exact hsubX (by simp [List.mem_toFinset.mp hv])
        obtain ⟨cs, hlen, hset, hder, hvars⟩ := ih hsub_prev
        have hxp : x ≠ p.1 := fun h => hfresh (h ▸ hp)
        have hxq : x ≠ q.1 := fun h => hfresh (h ▸ hq)
        have hpq' : p ≠ q := fun h => hpq (congrArg Prod.fst h)
        have hpqn : p ≠ q.negate := fun h => hpq (by
          simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h)
        have hnt_ext := isNontautFormula_extensionClauses hxp hxq hpqn
        let C1 : Finset (Literal ℕ) := {(x, false), p}
        let C2 : Finset (Literal ℕ) := {(x, false), q}
        let C3 : Finset (Literal ℕ) := {(x, true), p.negate, q.negate}
        have hx_not_Λ : x ∉ varsFormula Λ := fun h =>
          hfresh (by rw [varsFormula_union]; exact mem_union_right _ h)
        have hx_not_Γ : x ∉ varsFormula Γ := fun h =>
          hfresh (by rw [varsFormula_union]; exact mem_union_left _ h)
        have hrat_neg : ∀ (Φ : ClauseSet ℕ) (C : Finset (Literal ℕ)),
            guardRAT Γ ⊆ Φ →
            (∀ D ∈ Φ, (x, true) ∈ D → ∃ D₀ ∈ Γ, D₀ ⊆ D.erase (x, true)) →
            IsNontaut C → (x, false) ∈ C →
            IsRATStep Φ C := by
          intro Φ C hsubΦ hpos hntC hmemC
          refine isRATStep_iff.mpr (Or.inr (isRATClause_iff.mpr ⟨(x, false),
            isRAT_iff.mpr ⟨hntC, hmemC, fun D hD hxt => ?_⟩⟩))
          obtain ⟨D₀, hD₀Γ, hD₀sub⟩ := hpos D hD hxt
          exact unitPropDerives_of_mem_subset' (hsubΦ (subset_guardRAT Γ hD₀Γ))
            (isNontautFormula_iff.mp hΓ D₀ hD₀Γ) (hD₀sub.trans subset_union_right)
        have hpos_guard : ∀ D ∈ guardRAT Γ ∪ cs.toFinset, (x, true) ∈ D →
            ∃ D₀ ∈ Γ, D₀ ⊆ D.erase (x, true) := by
          intro D hD hxt
          rcases mem_union.mp hD with hDG | hDcs
          · rcases mem_guardRAT.mp hDG with hDΓ | ⟨y, hy, b, D₀, hD₀Γ, rfl⟩
            · exact absurd (mem_varsFormula.mpr ⟨D, hDΓ, mem_varsClause.mpr ⟨true, hxt⟩⟩) hx_not_Γ
            · rcases mem_insert.mp hxt with heq | hxtD₀
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                have hnotD₀ : (x, true) ∉ D₀ := fun h =>
                  hx_not_Γ (mem_varsFormula.mpr ⟨D₀, hD₀Γ, mem_varsClause.mpr ⟨true, h⟩⟩)
                exact ⟨D₀, hD₀Γ, by rw [Finset.erase_insert hnotD₀]⟩
              · exact absurd (mem_varsFormula.mpr ⟨D₀, hD₀Γ, mem_varsClause.mpr ⟨true, hxtD₀⟩⟩)
                  hx_not_Γ
          · rw [hset] at hDcs
            exact absurd (mem_varsFormula.mpr ⟨D, hDcs, mem_varsClause.mpr ⟨true, hxt⟩⟩) hx_not_Λ
        have hstep1 : IsRATStep (guardRAT Γ ∪ cs.toFinset) C1 :=
          hrat_neg _ C1 subset_union_left hpos_guard
            (isNontautFormula_iff.mp hnt_ext C1 (mem_extensionClauses.mpr (Or.inl rfl)))
            (by simp [C1])
        have hstep2 : IsRATStep ((guardRAT Γ ∪ cs.toFinset) ∪ [C1].toFinset) C2 := by
          refine hrat_neg _ C2 (subset_union_left.trans subset_union_left) ?_
            (isNontautFormula_iff.mp hnt_ext C2 (mem_extensionClauses.mpr (Or.inr (Or.inl rfl))))
            (by simp [C2])
          intro D hD hxt
          rcases mem_union.mp hD with h1 | h1
          · exact hpos_guard D h1 hxt
          · have hDeq : D = C1 := by simpa using h1
            subst hDeq
            simp only [C1, mem_insert, mem_singleton] at hxt
            rcases hxt with h | h
            · simp at h
            · exact absurd (congrArg Prod.fst h) hxp
        have hstep3 : IsRATStep
            (((guardRAT Γ ∪ cs.toFinset) ∪ [C1].toFinset) ∪ [C2].toFinset) C3 := by
          refine isRATStep_iff.mpr (Or.inr (isRATClause_iff.mpr ⟨(x, true),
            isRAT_iff.mpr ⟨isNontautFormula_iff.mp hnt_ext C3
              (mem_extensionClauses.mpr (Or.inr (Or.inr rfl))), by simp [C3],
              fun D hD hxf => ?_⟩⟩))
          have hC3er : C3.erase (x, true) = {p.negate, q.negate} := by
            refine Finset.erase_insert fun hmem => ?_
            simp only [mem_insert, mem_singleton] at hmem
            rcases hmem with h | h
            · exact hxp (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h)
            · exact hxq (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h)
          rw [hC3er]
          rcases mem_union.mp hD with hD1 | hD2
          · rcases mem_union.mp hD1 with hD0 | hDC1
            · rcases mem_union.mp hD0 with hDG | hDcs
              · rcases mem_guardRAT.mp hDG with hDΓ | ⟨y, hy, b, D₀, hD₀Γ, rfl⟩
                · exact absurd (mem_varsFormula.mpr ⟨D, hDΓ, mem_varsClause.mpr ⟨false, hxf⟩⟩)
                    hx_not_Γ
                · rcases mem_insert.mp hxf with heq | hxfD₀
                  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                    have hnotD₀ : (x, false) ∉ D₀ := fun h =>
                      hx_not_Γ (mem_varsFormula.mpr ⟨D₀, hD₀Γ, mem_varsClause.mpr ⟨false, h⟩⟩)
                    refine unitPropDerives_of_mem_subset'
                      (mem_union_left _ (mem_union_left _ (mem_union_left _
                        (subset_guardRAT Γ hD₀Γ))))
                      (isNontautFormula_iff.mp hΓ D₀ hD₀Γ) ?_
                    rw [show Std.Sat.Literal.negate (x, true) = (x, false) from rfl,
                      show ((x, true).1, !(x, true).2) = (x, false) from rfl,
                      Finset.erase_insert hnotD₀]
                    exact subset_union_right
                  · exact absurd (mem_varsFormula.mpr ⟨D₀, hD₀Γ, mem_varsClause.mpr ⟨false, hxfD₀⟩⟩)
                      hx_not_Γ
              · rw [hset] at hDcs
                exact absurd (mem_varsFormula.mpr ⟨D, hDcs, mem_varsClause.mpr ⟨false, hxf⟩⟩)
                  hx_not_Λ
            · have hDeq : D = C1 := by simpa using hDC1
              subst hDeq
              have hC1er : C1.erase (x, false) = {p} :=
                Finset.erase_insert (by intro h; exact hxp (congrArg Prod.fst (mem_singleton.mp h)))
              rw [show Std.Sat.Literal.negate (x, true) = (x, false) from rfl, hC1er]
              exact unitPropDerives_of_isTautology _ (isTautology_iff.mpr ⟨p,
                mem_union_right _ (mem_singleton_self p),
                mem_union_left _ (mem_insert_self _ _)⟩)
          · have hDeq : D = C2 := by simpa using hD2
            subst hDeq
            have hC2er : C2.erase (x, false) = {q} :=
              Finset.erase_insert (by intro h; exact hxq (congrArg Prod.fst (mem_singleton.mp h)))
            rw [show Std.Sat.Literal.negate (x, true) = (x, false) from rfl, hC2er]
            exact unitPropDerives_of_isTautology _ (isTautology_iff.mpr ⟨q,
              mem_union_right _ (mem_singleton_self q),
              mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))⟩)
        let cs' := ((cs ++ [C1]) ++ [C2]) ++ [C3]
        have hder' : IsClauseDerivation IsRATStep (guardRAT Γ) cs' :=
          ((hder.append (IsClauseDerivation.singleton hstep1)).append
            (IsClauseDerivation.singleton (by
              simpa [List.toFinset_append, union_assoc] using hstep2))).append
            (IsClauseDerivation.singleton (by
              simpa [List.toFinset_append, union_assoc] using hstep3))
        have hset' : cs'.toFinset = Λ ∪ extensionClauses x p q := by
          ext D
          simp only [cs', List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            insert_empty_eq, mem_union, mem_singleton, mem_extensionClauses, hset, C1, C2, C3]
          tauto
        have hlen' : cs'.length = (Λ ∪ extensionClauses x p q).card := by
          rw [card_union_of_disjoint (disjoint_extensionClauses_of_fresh hfresh),
            extensionClauses_card_eq_three hxp hxq hpq']
          simp only [cs', List.length_append, List.length_singleton]
          omega
        refine ⟨cs', hlen', hset', hder', fun C hC v hv => ?_⟩
        rw [varsFormula_guardRAT hsat]
        have hCmem : C ∈ Λ ∪ extensionClauses x p q := by
          rw [← hset']; exact List.mem_toFinset.mpr hC
        have hv_in : v ∈ varsFormula (Γ ∪ (Λ ∪ extensionClauses x p q)) :=
          mem_varsFormula.mpr ⟨C, mem_union_right _ hCmem, hv⟩
        rw [(IsCleanExtensionSeq.cons hprev hfresh hp hq hpq).vars_eq] at hv_in
        rcases mem_union.mp hv_in with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (hsubX h)
    obtain ⟨extCs, hextLen, hextSet, hextDer, hextVars⟩ := hbuild_ext hclean Subset.rfl
    obtain ⟨resCs, hresEq, hresLen, hresDer, hresBot⟩ := (isResProof_iff.mp hres).exists_trace
    have hresDer' : IsClauseDerivation IsRATStep (guardRAT Γ ∪ extCs.toFinset) resCs :=
      (hresDer.mono_axioms (fun hsub h => h.mono hsub) (by
        rw [hextSet]; exact union_subset_union_left (subset_guardRAT Γ))).mono_step
        fun _ _ h => isRATStep_iff.mpr (Or.inl h)
    have hbot' : (∅ : Finset (Literal ℕ)) ∈ guardRAT Γ ∪ (extCs ++ resCs).toFinset := by
      rw [List.toFinset_append, ← union_assoc, hextSet]
      exact union_subset_union_left (union_subset_union_left (subset_guardRAT Γ)) hresBot
    let pf' := traceOfClauses (guardRAT Γ) (extCs ++ resCs)
    have hRAT : IsRATProof (guardRAT Γ) pf' :=
      isRATProof_iff.mpr (isClauseProof_traceOfClauses (hextDer.append hresDer') hbot')
    have hNoNew : ProofNoNewVars (guardRAT Γ) pf' := by
      rw [proofNoNewVars_iff]
      intro Φ hΦ v hv
      obtain ⟨i, -, rfl⟩ := mem_traceOfClauses_iff.mp hΦ
      obtain ⟨C, hC, hvC⟩ := mem_varsFormula.mp hv
      rcases mem_union.mp hC with hCG | hCtake
      · exact mem_varsFormula.mpr ⟨C, hCG, hvC⟩
      · have hCin := List.mem_of_mem_take (List.mem_toFinset.mp hCtake)
        rcases List.mem_append.mp hCin with hCext | hCres
        · exact hextVars C hCext hvC
        · have hΦlast : (Γ ∪ minERExtensionClauses Γ) ∪ resCs.toFinset ∈ minERResProof Γ := by
            rw [hresEq]
            exact mem_traceOfClauses_iff.mpr ⟨resCs.length, le_rfl, by simp⟩
          have hv_in : v ∈ varsFormula (Γ ∪ minERExtensionClauses Γ) :=
            proofNoNewVars_iff.mp hres_vars _ hΦlast
              (mem_varsFormula.mpr ⟨C, mem_union_right _ (List.mem_toFinset.mpr hCres), hvC⟩)
          rw [hclean.vars_eq] at hv_in
          rw [varsFormula_guardRAT hsat]
          exact hv_in
    have hlen_eq : pf'.length = (minERExtensionClauses Γ).card + (minERResProof Γ).length := by
      rw [traceOfClauses_length, List.length_append, hextLen]
      omega
    rw [← hlen_eq]
    exact sizeRATNoNew_le_of_proof (isRATNoNewVarProof_iff.mpr ⟨hRAT, hNoNew⟩)

/-- **Lemma `thm:projection-hard-for-SBC`** (`main.tex:974-977`):
For every nontautological formula `Γ`, `size_{SBC⁻}(Γ) ≤ size_{SBC⁻}(𝒢(Γ))`. -/
theorem projection_hard_for_sbc {Γ : ClauseSet ℕ} (hΓ : IsNontautFormula Γ) :
    sizeSBCNoNew Γ ≤ sizeSBCNoNew (guardRAT Γ) := by
  by_cases hsat : FormulaSat Γ
  · rw [sizeSBCNoNew_eq_top_of_sat (isNontautFormula_guardRAT hΓ)
      ((formulaSat_guardRAT_iff Γ).mpr hsat)]
    exact le_top
  · refine le_sizeSBCNoNew_of_forall fun pf hpf => ?_
    obtain ⟨sbcCs, pfRes, hsbc, hsbc_vars, hres, -, hlen⟩ := wlog_sbc_preprocesses hpf
    let α : PartialAssign ℕ := fun v => if v ∈ extVars Γ then some true else none
    have hsupp : ∀ v, (α v).isSome ↔ v ∈ extVars Γ := fun v => by
      by_cases hv : v ∈ extVars Γ <;> simp [α, hv]
    have hrestrict_guard : restrictFormula α (guardRAT Γ) = Γ := by
      ext C
      rw [mem_restrictFormula]
      constructor
      · rintro ⟨D, hDG, hunsatD, rfl⟩
        rcases mem_guardRAT.mp hDG with hDΓ | ⟨x, hx, b, D₀, hD₀Γ, rfl⟩
        · have hDeq : restrictClause α D = D :=
            restrictClause_eq_self fun v hv => by
              have hnotX : v ∉ extVars Γ :=
                Finset.disjoint_left.mp (disjoint_varsFormula_extVars Γ)
                  (mem_varsFormula.mpr ⟨D, hDΓ, hv⟩)
              simp only [α, hnotX, ↓reduceIte]
          rwa [hDeq]
        · cases b
          · have hD₀eq : restrictClause α (insert (x, false) D₀) = D₀ := by
              ext l
              rw [mem_restrictClause]
              constructor
              · rintro ⟨hl, hne⟩
                rcases mem_insert.mp hl with rfl | hlD₀
                · simp [α, hx] at hne
                · exact hlD₀
              · intro hlD₀
                have hnotX : l.1 ∉ extVars Γ :=
                  Finset.disjoint_left.mp (disjoint_varsFormula_extVars Γ)
                    (mem_varsFormula.mpr ⟨D₀, hD₀Γ, mem_varsClause.mpr ⟨l.2, hlD₀⟩⟩)
                exact ⟨mem_insert_of_mem hlD₀, by simp [α, hnotX]⟩
            rwa [hD₀eq]
          · exact absurd (satisfiesClause_iff.mpr ⟨(x, true), mem_insert_self _ _,
              satisfiesLit_iff.mpr (by simp only [α, hx, ↓reduceIte])⟩) hunsatD
      · intro hCΓ
        have hunsatC : ¬ SatisfiesClause α C := fun hsatC => by
          obtain ⟨l, hlC, hlsat⟩ := satisfiesClause_iff.mp hsatC
          have hnotX : l.1 ∉ extVars Γ :=
            Finset.disjoint_left.mp (disjoint_varsFormula_extVars Γ)
              (mem_varsFormula.mpr ⟨C, hCΓ, mem_varsClause.mpr ⟨l.2, hlC⟩⟩)
          rw [satisfiesLit_iff] at hlsat
          simp only [α, hnotX, ↓reduceIte] at hlsat
          cases hlsat
        have hCeq : restrictClause α C = C :=
          restrictClause_eq_self fun v hv => by
            have hnotX : v ∉ extVars Γ :=
              Finset.disjoint_left.mp (disjoint_varsFormula_extVars Γ)
                (mem_varsFormula.mpr ⟨C, hCΓ, hv⟩)
            simp only [α, hnotX, ↓reduceIte]
        exact ⟨C, subset_guardRAT Γ hCΓ, hunsatC, hCeq⟩
    have hL_good : ∀ (i : ℕ) (hi : i < sbcCs.length), ¬ SatisfiesClause α sbcCs[i] →
        ∃ L, IsSBC sbcCs[i] L (guardRAT Γ ∪ (sbcCs.take i).toFinset) ∧
          Disjoint (varsClause L) (extVars Γ) := by
      intro i hi _
      obtain ⟨L, hSBC⟩ := isSBCClause_iff.mp (isClauseDerivation_iff.mp hsbc i hi)
      refine ⟨L, hSBC, ?_⟩
      rw [Finset.disjoint_left]
      intro x hxL hxX
      obtain ⟨b, hxbL⟩ := mem_varsClause.mp hxL
      have hbase : IsSBC sbcCs[i] L (guardRAT Γ) := hSBC.anti subset_union_left
      have hproj_unsat : ¬ FormulaSat (proj (Std.Sat.Literal.negate (x, b)) (guardRAT Γ)) := by
        rw [show Std.Sat.Literal.negate (x, b) = (x, !b) from rfl, proj_guardRAT hxX (!b)]
        exact hsat
      have hnotmem : (x, b) ∉ L := by
        simpa [negate_negate] using
          hbase.not_mem_of_unsat_proj (isNontautFormula_guardRAT hΓ) hproj_unsat
      exact hnotmem hxbL
    let sbcCs' := (sbcCs.filter fun C => decide (¬ SatisfiesClause α C)).map (restrictClause α)
    have hsbc' : IsClauseDerivation (fun Φ C => IsSBCClause C Φ) Γ sbcCs' :=
      restrict_sbc_derivation (subset_guardRAT Γ) (disjoint_varsFormula_extVars Γ) hsupp hL_good
    have hsbc'_set : sbcCs'.toFinset = restrictFormula α sbcCs.toFinset := by
      ext D
      simp only [sbcCs', List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
        mem_restrictFormula]
      constructor
      · rintro ⟨C, ⟨hC, hunsat⟩, rfl⟩; exact ⟨C, hC, hunsat, rfl⟩
      · rintro ⟨C, hC, hunsat, rfl⟩; exact ⟨C, ⟨hC, hunsat⟩, rfl⟩
    obtain ⟨pfRes', hpfRes', hlenRes', -⟩ := hres.restrict α
    rw [restrictFormula_union, hrestrict_guard, ← hsbc'_set] at hpfRes'
    obtain ⟨pfRes'', hpfRes'', hlenRes'', hvarsRes''⟩ := hpfRes'.restrict_to_vars
    obtain ⟨resCs, hresEq, hresLen, hresDer, hresBot⟩ := (isResProof_iff.mp hpfRes'').exists_trace
    have hsbc'_vars : ∀ C' ∈ sbcCs', varsClause C' ⊆ varsFormula Γ := by
      intro C' hC' v hv
      obtain ⟨C, hCfilt, rfl⟩ := List.mem_map.mp hC'
      obtain ⟨hCmem, hdec⟩ := List.mem_filter.mp hCfilt
      have hCunsat : ¬ SatisfiesClause α C := of_decide_eq_true hdec
      have hv_in : v ∈ varsFormula (guardRAT Γ) :=
        hsbc_vars C hCmem (varsClause_mono (restrictClause_subset α C) hv)
      rw [varsFormula_guardRAT hsat] at hv_in
      rcases mem_union.mp hv_in with h | hvX
      · exact h
      · exfalso
        obtain ⟨b, hvb⟩ := mem_varsClause.mp hv
        obtain ⟨hvbC, hne⟩ := mem_restrictClause.mp hvb
        cases b
        · simp [α, hvX] at hne
        · exact hCunsat (satisfiesClause_iff.mpr
            ⟨(v, true), hvbC, satisfiesLit_iff.mpr (by simp only [α, hvX, ↓reduceIte])⟩)
    let pf' := traceOfClauses Γ (sbcCs' ++ resCs)
    have hSBC_all : IsSBCProof Γ pf' := by
      have hd1 : IsClauseDerivation IsSBCStep Γ sbcCs' :=
        hsbc'.mono_step fun _ _ h => isSBCStep_iff.mpr (Or.inr h)
      have hd2 : IsClauseDerivation IsSBCStep (Γ ∪ sbcCs'.toFinset) resCs :=
        hresDer.mono_step fun _ _ h => isSBCStep_iff.mpr (Or.inl h)
      have hbot' : (∅ : Finset (Literal ℕ)) ∈ Γ ∪ (sbcCs' ++ resCs).toFinset := by
        simpa [List.toFinset_append, union_assoc] using hresBot
      exact isSBCProof_iff.mpr (isClauseProof_traceOfClauses (hd1.append hd2) hbot')
    have hNoNew : ProofNoNewVars Γ pf' := by
      rw [proofNoNewVars_iff]
      intro Φ hΦ v hv
      obtain ⟨i, -, rfl⟩ := mem_traceOfClauses_iff.mp hΦ
      obtain ⟨C, hC, hvC⟩ := mem_varsFormula.mp hv
      rcases mem_union.mp hC with hCΓ | hCtake
      · exact mem_varsFormula.mpr ⟨C, hCΓ, hvC⟩
      · rcases List.mem_append.mp (List.mem_of_mem_take (List.mem_toFinset.mp hCtake)) with
            hCsbc | hCres
        · exact hsbc'_vars C hCsbc hvC
        · have hΦlast : (Γ ∪ sbcCs'.toFinset) ∪ resCs.toFinset ∈ pfRes'' := by
            rw [hresEq]
            exact mem_traceOfClauses_iff.mpr ⟨resCs.length, le_rfl, by simp⟩
          have hv_in : v ∈ varsFormula (Γ ∪ sbcCs'.toFinset) :=
            proofNoNewVars_iff.mp hvarsRes'' _ hΦlast
              (mem_varsFormula.mpr ⟨C, mem_union_right _ (List.mem_toFinset.mpr hCres), hvC⟩)
          rw [varsFormula_union] at hv_in
          rcases mem_union.mp hv_in with h | h
          · exact h
          · obtain ⟨D, hD, hvD⟩ := mem_varsFormula.mp h
            exact hsbc'_vars D (List.mem_toFinset.mp hD) hvD
    have hlen' : pf'.length ≤ pf.length := by
      have hsbc'_len : sbcCs'.length ≤ sbcCs.length := by
        rw [List.length_map]
        exact List.length_filter_le _ _
      rw [traceOfClauses_length, List.length_append]
      omega
    exact (sizeSBCNoNew_le_of_proof (isSBCNoNewVarProof_iff.mpr ⟨hSBC_all, hNoNew⟩)).trans
      (ENat.natCast_le_natCast.mpr hlen')

/-- **Theorem `thm:separation-RAT-from-SBC`** (`main.tex:1073-1076`):
For every `n ≥ 2`, `𝒢(BPHP_n)` is an unsatisfiable formula of polynomial size (`≤ 42 * n^4`
variables and `≤ 324 * n^7` clauses) that admits `RAT⁻` proofs of size `≤ 40 * n^4` while
requiring `SBC⁻` proofs of size at least `2^(n / 128)`. -/
theorem separation_rat_from_sbc {n : ℕ} (hn : 2 ≤ n) :
    ¬ FormulaSat (guardRAT (bphp n)) ∧
    (varsFormula (guardRAT (bphp n))).card ≤ 42 * n ^ 4 ∧
    (guardRAT (bphp n)).card ≤ 324 * n ^ 7 ∧
    sizeRATNoNew (guardRAT (bphp n)) ≤ ((40 * n ^ 4 : ℕ) : ℕ∞) ∧
    ((2 ^ (n / 128) : ℕ) : ℕ∞) ≤ sizeSBCNoNew (guardRAT (bphp n)) := by
  obtain ⟨hunsat, hvars, hcards, hsbc_lb⟩ := sbc_lower_bound_bphp hn
  have hER := sizeER_bphp_le hn
  have hXcard : (extVars (bphp n)).card ≤ 40 * n ^ 4 := card_extVars_le_sizeER hER
  refine ⟨by rwa [formulaSat_guardRAT_iff], ?_, ?_, ?_, ?_⟩
  · rw [varsFormula_guardRAT hunsat]
    have h1 := Finset.card_union_le (varsFormula (bphp n)) (extVars (bphp n))
    have hn2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · unfold guardRAT
    have h1 := Finset.card_union_le (bphp n) ((extVars (bphp n)).biUnion fun x =>
      clauseDisjLit (x, true) (bphp n) ∪ clauseDisjLit (x, false) (bphp n))
    have h2 : ∀ S : Finset ℕ, (S.biUnion fun x =>
        clauseDisjLit (x, true) (bphp n) ∪ clauseDisjLit (x, false) (bphp n)).card ≤
        S.card * (2 * (bphp n).card) := by
      intro S
      induction S using Finset.induction with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hx]
        have hu1 := Finset.card_union_le
          (clauseDisjLit (x, true) (bphp n) ∪ clauseDisjLit (x, false) (bphp n))
          (s.biUnion fun y =>
            clauseDisjLit (y, true) (bphp n) ∪ clauseDisjLit (y, false) (bphp n))
        have hu2 := Finset.card_union_le (clauseDisjLit (x, true) (bphp n))
          (clauseDisjLit (x, false) (bphp n))
        have ha := card_clauseDisjLit_le (x, true) (bphp n)
        have hb := card_clauseDisjLit_le (x, false) (bphp n)
        rw [Nat.add_mul, one_mul]
        omega
    have h2' := h2 (extVars (bphp n))
    have hmul : (extVars (bphp n)).card * (2 * (bphp n).card) ≤
        (40 * n ^ 4) * (2 * (4 * n ^ 3)) :=
      Nat.mul_le_mul hXcard (Nat.mul_le_mul_left 2 hcards)
    have hmul_eq : (40 * n ^ 4) * (2 * (4 * n ^ 3)) = 320 * n ^ 7 := by ring
    have hn37 : n ^ 3 ≤ n ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · exact (projection_easy_for_rat (isNontautFormula_bphp n)).trans hER
  · exact hsbc_lb.trans (projection_hard_for_sbc (isNontautFormula_bphp n))

/-- **Theorem 2 (`thm:RAT-from-SBC`, `main.tex:388-392`)**:
There exists a sequence of unsatisfiable formulas `{Γ_n}_{n ≥ 1}` of polynomial size that admit
polynomial-size `RAT⁻` proofs (`≤ 40 * (max 2 n)^4`) while requiring exponential-size `SBC⁻`
proofs (`≥ 2^(n / 128)`). -/
theorem rat_separated_from_sbc :
    ∃ Γ : ℕ → ClauseSet ℕ, ∀ n ≥ 1,
      ¬ FormulaSat (Γ n) ∧
      (varsFormula (Γ n)).card ≤ 42 * (max 2 n) ^ 4 ∧
      (Γ n).card ≤ 324 * (max 2 n) ^ 7 ∧
      sizeRATNoNew (Γ n) ≤ ((40 * (max 2 n) ^ 4 : ℕ) : ℕ∞) ∧
      ((2 ^ (n / 128) : ℕ) : ℕ∞) ≤ sizeSBCNoNew (Γ n) := by
  refine ⟨fun n => guardRAT (bphp (max 2 n)), fun n _ => ?_⟩
  obtain ⟨hu, hv, hc, hr, hs⟩ := separation_rat_from_sbc (le_max_left 2 n)
  refine ⟨hu, hv, hc, hr, ?_⟩
  have hdiv : n / 128 ≤ max 2 n / 128 := Nat.div_le_div_right (le_max_right 2 n)
  exact (ENat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by norm_num) hdiv)).trans hs

end RATFromSBC

end Papers.arxiv_2401_11266
