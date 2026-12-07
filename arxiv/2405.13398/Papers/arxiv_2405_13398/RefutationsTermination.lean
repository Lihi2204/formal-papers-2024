module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Agent-Knowledge Logic for
   Alternative Epistemic Logic", arXiv:2405.13398, https://arxiv.org/abs/2405.13398, DOI:
   https://doi.org/10.4204/EPTCS.415.10. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13398.Tableau
import Mathlib.Tactic.IntervalCases

/-!
# Refutations of Section 5.2 Termination Claims

This module proves counterexamples (under standard Lean axioms) refuting the three termination
claims of Section 5.2 of Yuki Nishimura, *Agent-Knowledge Logic for Alternative Epistemic Logic*
(arXiv:2405.13398, EPTCS 415, 2024, pp. 77–92), for the literal tableau calculus
$\mathbf{T}_{\mathrm{AK}}$ (Definitions 5.1–5.4, Figure 3):

- **Lemma 5.6** (`leminf`, `main.tex:639-645`): `disproof_lem_5_6` constructs a valid tableau whose
  root is the NNF of a negated $\mathcal{L}_{\mathrm{AK}}$-formula and exhibits an infinite open
  branch $\Theta$ having no length-2 chain $p_0 \prec_\Theta p_1 \prec_\Theta p_2$ (hence no
  infinite $\prec_\Theta$-chain).
- **Theorem 5.9** (`main.tex:659-661`): `disproof_thm_5_9` refutes `HasTerminationProperty ℕ ℕ ℕ ℕ`.
- **Lemma 5.8** (`lemdec`, `main.tex:654-657`): `disproof_lem_5_8` constructs a finite, open,
  saturated branch $\Theta$ with $(1, 0) \prec_\Theta (3, 0)$ yet
  $m_\Theta((1, 0)) = 2 < 5 = m_\Theta((3, 0))$ and modal depth $1 < 4$.
-/

namespace Papers.arxiv_2405_13398

public section

/-! ### Part 1: Infinite Open Branch Without Length-2 Generation Chains (Lemma 5.6 & Theorem 5.9) -/

private abbrev PF := PrefixedFormula ℕ ℕ ℕ ℕ
private abbrev TE := TableauEntry ℕ ℕ ℕ ℕ
private abbrev RK := RuleKind ℕ ℕ ℕ ℕ

private def infPsi1 : AKTabFormula ℕ ℕ ℕ ℕ :=
  .diaA (.and (.nomA 1) (.atK 2 (.nomA 1)))

private def infPsi2 : AKTabFormula ℕ ℕ ℕ ℕ :=
  .diaA (.and (.nomA 1) (.atK 1 (.nomA 1)))

private def infPhi1 : AKTabFormula ℕ ℕ ℕ ℕ :=
  .atA 1 (.atK 1 infPsi1)

private def infPhi2 : AKTabFormula ℕ ℕ ℕ ℕ :=
  .atA 1 (.atK 2 infPsi2)

private def infRoot : PF :=
  ⟨0, 0, .and infPhi1 infPhi2⟩

private def infSourceFormula : AKFormula ℕ ℕ ℕ ℕ :=
  .neg (.and
    (.atA 1 (.atK 1 (.diaA (.and (.nomA 1) (.atK 2 (.nomA 1))))))
    (.atA 1 (.atK 2 (.diaA (.and (.nomA 1) (.atK 1 (.nomA 1)))))))

private def infRule (n : ℕ) : RK :=
  match n with
  | 0 => .and 0 0 infPhi1 infPhi2
  | 1 => .atA 0 1 0 (.atK 1 infPsi1)
  | 2 => .atK 1 0 1 infPsi1
  | 3 => .atA 0 1 0 (.atK 2 infPsi2)
  | 4 => .atK 1 0 2 infPsi2
  | n + 5 =>
      let m := n / 6
      let a := m + 1
      let b := m + 2
      let k := if m % 2 = 0 then 1 else 2
      let k' := if m % 2 = 0 then 2 else 1
      let ψ' := if m % 2 = 0 then infPsi2 else infPsi1
      match n % 6 with
      | 0 => .diaA a k (.and (.nomA 1) (.atK k' (.nomA 1))) b
      | 1 => .and b k (.nomA 1) (.atK k' (.nomA 1))
      | 2 => .atK b k k' (.nomA 1)
      | 3 => .refA b k'
      | 4 => .idA b 1 k' (.nomA b)
      | _ => .idA 1 b k' ψ'

private def infChild (n : ℕ) : List TE :=
  match (infRule n).childEntries false with
  | some c => c
  | none => []

private lemma infRule_child_false (n : ℕ) :
    (infRule n).childEntries false = some (infChild n) := by
  unfold infChild
  cases h : (infRule n).childEntries false with
  | some c => rfl
  | none =>
      exfalso
      cases hr : infRule n <;> simp [hr] at h

private lemma infRule_child_true (n : ℕ) :
    (infRule n).childEntries true = none := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | n + 5 =>
      unfold infRule
      dsimp only
      split <;> rfl

private def infState : ℕ → List TE × List RK
  | 0 => ([⟨infRoot, false⟩], [])
  | n + 1 =>
      let st := infState n
      (st.1 ++ infChild n, st.2 ++ [infRule n])

private def infRuleAt (p : List Bool) : Option RK :=
  if p.all (· == false) then some (infRule p.length) else none

private lemma pathState_infRuleAt_eq (p : List Bool) (st : List TE × List RK)
    (h : pathState infRoot infRuleAt p = some st) :
    p.all (· == false) = true ∧ st = infState p.length := by
  induction p generalizing st with
  | nil =>
      simp only [pathState_nil, Option.some.injEq] at h
      exact ⟨rfl, h.symm⟩
  | cons b rest ih =>
      rw [pathState_cons] at h
      cases hp : pathState infRoot infRuleAt rest with
      | none => simp [hp] at h
      | some st' =>
          rw [hp] at h
          rcases ih st' hp with ⟨hall, rfl⟩
          have hrule : infRuleAt rest = some (infRule rest.length) := by
            simp only [infRuleAt, hall, ↓reduceIte]
          rw [hrule] at h
          cases b with
          | true =>
              simp [infRule_child_true] at h
          | false =>
              dsimp only at h
              rw [infRule_child_false] at h
              simp only [Option.some.injEq] at h
              refine ⟨by simp only [List.all_cons, beq_self_eq_true, Bool.true_and, hall], ?_⟩
              simp [infState, h]

private lemma revPrefix_false_all (n : ℕ) :
    (Tableau.revPrefix (fun _ => false) n).all (· == false) = true := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [Tableau.revPrefix_succ, List.all_cons, beq_self_eq_true, Bool.true_and, ih]

private lemma revPrefix_false_length (n : ℕ) :
    (Tableau.revPrefix (fun _ => false) n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih]

private lemma pathState_infRuleAt_revPrefix (n : ℕ) :
    pathState infRoot infRuleAt (Tableau.revPrefix (fun _ => false) n) = some (infState n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Tableau.revPrefix_succ, pathState_cons, ih, infRuleAt, revPrefix_false_all,
        revPrefix_false_length, ↓reduceIte, infRule_child_false, infState]

private lemma no_setClosed_of_no_neg {S : Set PF}
    (h : ∀ pf ∈ S, ∀ ψ, pf.body ≠ .neg ψ) : ¬ SetClosed S := by
  rw [setClosed_iff]
  rintro (⟨a, k, l, p, _, h2⟩ | ⟨a, b, k, p, _, h2⟩ |
    ⟨a, b, k, l, _, h2⟩ | ⟨a, b, k, l, _, h2⟩)
  · exact h _ h2 (.varA p) rfl
  · exact h _ h2 (.varK p) rfl
  · exact h _ h2 (.nomA b) rfl
  · exact h _ h2 (.nomK l) rfl

private structure InfRoundInv (m : ℕ) : Prop where
  hasCur : ⟨⟨m + 1, if m % 2 = 0 then 1 else 2,
    if m % 2 = 0 then infPsi1 else infPsi2⟩, false⟩ ∈ (infState (5 + 6 * m)).1
  hasPsi1 : ⟨⟨1, 1, infPsi1⟩, false⟩ ∈ (infState (5 + 6 * m)).1
  hasPsi2 : ⟨⟨1, 2, infPsi2⟩, false⟩ ∈ (infState (5 + 6 * m)).1
  nomBound : ∀ e ∈ (infState (5 + 6 * m)).1, ∀ x, e.formula.nomAOccurs x → x ≤ m + 1
  pastDiaBound : ∀ r ∈ (infState (5 + 6 * m)).2, ∀ a₀ k₀ φ₀ b₀,
    r = .diaA a₀ k₀ φ₀ b₀ → a₀ < m + 1
  noNeg : ∀ e ∈ (infState (5 + 6 * m)).1, ∀ ψ, e.formula.body ≠ .neg ψ

private lemma infRoundInv_zero : InfRoundInv 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [infState, infChild, infRule]
  · simp [infState, infChild, infRule]
  · simp [infState, infChild, infRule]
  · intro e he x hx
    simp only [infState, infChild, infRule, RuleKind.childEntries_and_false,
      RuleKind.childEntries_atA_false, RuleKind.childEntries_atK_false,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [infRoot, infPhi1, infPhi2, infPsi1, infPsi2] at hx <;> omega
  · intro r hr a₀ k₀ φ₀ b₀ hEq
    simp only [infState, infRule, List.append_assoc, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> cases hEq
  · intro e he ψ hEq
    simp only [infState, infChild, infRule, RuleKind.childEntries_and_false,
      RuleKind.childEntries_atA_false, RuleKind.childEntries_atK_false,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [infRoot, infPhi1, infPhi2, infPsi1, infPsi2] at hEq

private lemma infRule_round (m r : ℕ) (hr : r < 6) :
    infRule (5 + 6 * m + r) =
      let a := m + 1
      let b := m + 2
      let k := if m % 2 = 0 then 1 else 2
      let k' := if m % 2 = 0 then 2 else 1
      let ψ' := if m % 2 = 0 then infPsi2 else infPsi1
      match r with
      | 0 => .diaA a k (.and (.nomA 1) (.atK k' (.nomA 1))) b
      | 1 => .and b k (.nomA 1) (.atK k' (.nomA 1))
      | 2 => .atK b k k' (.nomA 1)
      | 3 => .refA b k'
      | 4 => .idA b 1 k' (.nomA b)
      | _ => .idA 1 b k' ψ' := by
  have hEq : 5 + 6 * m + r = (6 * m + r) + 5 := by omega
  rw [hEq]
  unfold infRule
  have hdiv : (6 * m + r) / 6 = m := by omega
  have hmod : (6 * m + r) % 6 = r := by omega
  simp only [hdiv, hmod]
  interval_cases r <;> rfl

private lemma infRound_step_and_inv (m : ℕ) (inv : InfRoundInv m) :
    (∀ r < 6, (infRule (5 + 6 * m + r)).Applicable
      (infState (5 + 6 * m + r)).1 (infState (5 + 6 * m + r)).2) ∧
    InfRoundInv (m + 1) := by
  set a := m + 1
  set b := m + 2
  set k := if m % 2 = 0 then 1 else 2
  set k' := if m % 2 = 0 then 2 else 1
  set ψ := if m % 2 = 0 then infPsi1 else infPsi2
  set ψ' := if m % 2 = 0 then infPsi2 else infPsi1
  have hkk' : k ≠ k' := by
    dsimp only [k, k']; split <;> decide
  have hψeq : ψ = .diaA (.and (.nomA 1) (.atK k' (.nomA 1))) := by
    dsimp only [ψ, k']; split <;> rfl
  have hb1 : b ≠ 1 := by omega
  have hba : b ≠ a := by omega
  set hist0 := (infState (5 + 6 * m)).1
  set past0 := (infState (5 + 6 * m)).2
  have hr0' : infRule (5 + 6 * m) = .diaA a k (.and (.nomA 1) (.atK k' (.nomA 1))) b := by
    simpa using infRule_round m 0 (by omega)
  have hr0 : infRule (5 + 6 * m + 0) = .diaA a k (.and (.nomA 1) (.atK k' (.nomA 1))) b :=
    infRule_round m 0 (by omega)
  have hr1 : infRule (5 + 6 * m + 1) = .and b k (.nomA 1) (.atK k' (.nomA 1)) :=
    infRule_round m 1 (by omega)
  have hr2 : infRule (5 + 6 * m + 2) = .atK b k k' (.nomA 1) :=
    infRule_round m 2 (by omega)
  have hr3 : infRule (5 + 6 * m + 3) = .refA b k' :=
    infRule_round m 3 (by omega)
  have hr4 : infRule (5 + 6 * m + 4) = .idA b 1 k' (.nomA b) :=
    infRule_round m 4 (by omega)
  have hr5 : infRule (5 + 6 * m + 5) = .idA 1 b k' ψ' :=
    infRule_round m 5 (by omega)
  set e0a : TE := ⟨⟨a, k, .diaA (.nomA b)⟩, true⟩
  set e0b : TE := ⟨⟨b, k, .and (.nomA 1) (.atK k' (.nomA 1))⟩, false⟩
  set e1a : TE := ⟨⟨b, k, .nomA 1⟩, false⟩
  set e1b : TE := ⟨⟨b, k, .atK k' (.nomA 1)⟩, false⟩
  set e2 : TE := ⟨⟨b, k', .nomA 1⟩, false⟩
  set e3 : TE := ⟨⟨b, k', .nomA b⟩, false⟩
  set e4 : TE := ⟨⟨1, k', .nomA b⟩, false⟩
  set e5 : TE := ⟨⟨b, k', ψ'⟩, false⟩
  have hst1 : (infState (5 + 6 * m + 1)).1 = hist0 ++ [e0a, e0b] := by
    change (infState (5 + 6 * m)).1 ++ infChild (5 + 6 * m) = _
    simp [infChild, hr0', hist0, e0a, e0b]
  have hst2 : (infState (5 + 6 * m + 2)).1 = hist0 ++ [e0a, e0b, e1a, e1b] := by
    have : 5 + 6 * m + 2 = (5 + 6 * m + 1) + 1 := by omega
    rw [this, infState]
    simp [hst1, infChild, hr1, e1a, e1b]
  have hst3 : (infState (5 + 6 * m + 3)).1 = hist0 ++ [e0a, e0b, e1a, e1b, e2] := by
    have : 5 + 6 * m + 3 = (5 + 6 * m + 2) + 1 := by omega
    rw [this, infState]
    simp [hst2, infChild, hr2, e2]
  have hst4 : (infState (5 + 6 * m + 4)).1 = hist0 ++ [e0a, e0b, e1a, e1b, e2, e3] := by
    have : 5 + 6 * m + 4 = (5 + 6 * m + 3) + 1 := by omega
    rw [this, infState]
    simp [hst3, infChild, hr3, e3]
  have hst5 : (infState (5 + 6 * m + 5)).1 = hist0 ++ [e0a, e0b, e1a, e1b, e2, e3, e4] := by
    have : 5 + 6 * m + 5 = (5 + 6 * m + 4) + 1 := by omega
    rw [this, infState]
    simp [hst4, infChild, hr4, e4]
  have hst6 : (infState (5 + 6 * (m + 1))).1 = hist0 ++ [e0a, e0b, e1a, e1b, e2, e3, e4, e5] := by
    have : 5 + 6 * (m + 1) = (5 + 6 * m + 5) + 1 := by omega
    rw [this, infState]
    simp [hst5, infChild, hr5, e5]
  have hnoNegNew : ∀ e ∈ [e0a, e0b, e1a, e1b, e2, e3, e4, e5], ∀ φ₀, e.formula.body ≠ .neg φ₀ := by
    intro e he φ₀ hEq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      try cases hEq
    dsimp only [e5, ψ'] at hEq
    split at hEq <;> simp [infPsi1, infPsi2] at hEq
  have hnotIn0 : ∀ pf : PF, pf.nomAOccurs b → pf ∉ entriesFormulaSet hist0 := by
    intro pf hocc hmem
    rw [mem_entriesFormulaSet_iff] at hmem
    rcases hmem with ⟨e, he, rfl⟩
    have := inv.nomBound e he b hocc
    omega
  have hψ'ne : ∀ x, ψ' ≠ .nomA x := by
    intro x hEq
    dsimp only [ψ'] at hEq
    split at hEq <;> simp [infPsi1, infPsi2] at hEq
  have hopen : ∀ (L : List TE), (∀ e ∈ L, e ∈ [e0a, e0b, e1a, e1b, e2, e3, e4, e5]) →
      ¬ SetClosed (entriesFormulaSet (hist0 ++ L)) := by
    intro L hL
    apply no_setClosed_of_no_neg
    intro pf hpf φ₀
    rw [mem_entriesFormulaSet_iff] at hpf
    rcases hpf with ⟨e, he, rfl⟩
    rcases List.mem_append.1 he with h0 | h1
    · exact inv.noNeg e h0 φ₀
    · exact hnoNegNew e (hL e h1) φ₀
  refine ⟨?_, ?_⟩
  · intro r hr
    interval_cases r
    · rw [hr0, RuleKind.applicable_iff]
      refine ⟨?_, ?_, ?_⟩
      · simpa using hopen [] (by simp)
      · refine ⟨?_, ?_, ?_⟩
        · have hcur := inv.hasCur
          change ⟨⟨a, k, ψ⟩, false⟩ ∈ (infState (5 + 6 * m)).1 at hcur
          rw [hψeq] at hcur
          exact hcur
        · intro b' hmem
          have := inv.pastDiaBound _ hmem _ _ _ _ rfl
          omega
        · intro hocc
          rw [nomAOccursInEntries_iff] at hocc
          rcases hocc with ⟨e, he, hocc⟩
          have := inv.nomBound e he b hocc
          omega
      · rw [RuleKind.addsNew_iff]
        intro b' c hc
        cases b'
        · simp only [RuleKind.childEntries_diaA_false, Option.some.injEq] at hc
          subst hc
          exact ⟨e0a, by simp [e0a],
            hnotIn0 e0a.formula ((PrefixedFormula.nomAOccurs_iff _ _).2 (Or.inr (by simp [e0a])))⟩
        · simp at hc
    · rw [hr1, hst1, RuleKind.applicable_iff]
      refine ⟨hopen _ (by simp), ?_, ?_⟩
      · simp [e0b]
      · rw [RuleKind.addsNew_iff]
        intro b' c hc
        cases b'
        · simp only [RuleKind.childEntries_and_false, Option.some.injEq] at hc
          subst hc
          refine ⟨e1a, by simp [e1a], ?_⟩
          intro hmem
          rw [mem_entriesFormulaSet_iff] at hmem
          rcases hmem with ⟨e, he, hEq⟩
          rcases List.mem_append.1 he with h0 | h1
          · exact hnotIn0 e1a.formula ((PrefixedFormula.nomAOccurs_iff _ _).2 (Or.inl rfl))
              ((mem_entriesFormulaSet_iff).2 ⟨e, h0, hEq⟩)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl
            · exact hba (congrArg PrefixedFormula.nomA hEq).symm
            · exact absurd (congrArg PrefixedFormula.body hEq) (by simp [e0b, e1a])
        · simp at hc
    · rw [hr2, hst2, RuleKind.applicable_iff]
      refine ⟨hopen _ (by simp), ?_, ?_⟩
      · simp [e1b]
      · rw [RuleKind.addsNew_iff]
        intro b' c hc
        cases b'
        · simp only [RuleKind.childEntries_atK_false, Option.some.injEq] at hc
          subst hc
          refine ⟨e2, by simp [e2], ?_⟩
          intro hmem
          rw [mem_entriesFormulaSet_iff] at hmem
          rcases hmem with ⟨e, he, hEq⟩
          rcases List.mem_append.1 he with h0 | h1
          · exact hnotIn0 e2.formula ((PrefixedFormula.nomAOccurs_iff _ _).2 (Or.inl rfl))
              ((mem_entriesFormulaSet_iff).2 ⟨e, h0, hEq⟩)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl <;>
              exact hkk' (congrArg PrefixedFormula.nomK hEq)
        · simp at hc
    · rw [hr3, hst3, RuleKind.applicable_iff]
      refine ⟨hopen _ (by simp), ?_, ?_⟩
      · exact ⟨(nomAOccursInEntries_iff _ _).2
            ⟨e2, by simp, (PrefixedFormula.nomAOccurs_iff _ _).2 (Or.inl rfl)⟩,
          (nomKOccursInEntries_iff _ _).2
            ⟨e2, by simp, (PrefixedFormula.nomKOccurs_iff _ _).2 (Or.inl rfl)⟩⟩
      · rw [RuleKind.addsNew_iff]
        intro b' c hc
        cases b'
        · simp only [RuleKind.childEntries_refA_false, Option.some.injEq] at hc
          subst hc
          refine ⟨e3, by simp [e3], ?_⟩
          intro hmem
          rw [mem_entriesFormulaSet_iff] at hmem
          rcases hmem with ⟨e, he, hEq⟩
          rcases List.mem_append.1 he with h0 | h1
          · exact hnotIn0 e3.formula ((PrefixedFormula.nomAOccurs_iff _ _).2 (Or.inl rfl))
              ((mem_entriesFormulaSet_iff).2 ⟨e, h0, hEq⟩)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl
            · exact hkk' (congrArg PrefixedFormula.nomK hEq)
            · exact hkk' (congrArg PrefixedFormula.nomK hEq)
            · exact hkk' (congrArg PrefixedFormula.nomK hEq)
            · exact hkk' (congrArg PrefixedFormula.nomK hEq)
            · have hbEq := congrArg PrefixedFormula.body hEq
              simp [e2, e3] at hbEq
              omega
        · simp at hc
    · rw [hr4, hst4, RuleKind.applicable_iff]
      refine ⟨hopen _ (by simp), ?_, ?_⟩
      · exact ⟨by simp [e3], by simp [e2]⟩
      · rw [RuleKind.addsNew_iff]
        intro b' c hc
        cases b'
        · simp only [RuleKind.childEntries_idA_false, Option.some.injEq] at hc
          subst hc
          refine ⟨e4, by simp [e4], ?_⟩
          intro hmem
          rw [mem_entriesFormulaSet_iff] at hmem
          rcases hmem with ⟨e, he, hEq⟩
          rcases List.mem_append.1 he with h0 | h1
          · exact hnotIn0 e4.formula
              ((PrefixedFormula.nomAOccurs_iff _ _).2 (Or.inr (by simp [e4])))
              ((mem_entriesFormulaSet_iff).2 ⟨e, h0, hEq⟩)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd (congrArg PrefixedFormula.body hEq) (by simp [e0a, e4])
            · exact hb1 (congrArg PrefixedFormula.nomA hEq)
            · exact hb1 (congrArg PrefixedFormula.nomA hEq)
            · exact hb1 (congrArg PrefixedFormula.nomA hEq)
            · exact hb1 (congrArg PrefixedFormula.nomA hEq)
            · exact hb1 (congrArg PrefixedFormula.nomA hEq)
        · simp at hc
    · rw [hr5, hst5, RuleKind.applicable_iff]
      refine ⟨hopen _ (by simp), ?_, ?_⟩
      · refine ⟨?_, by simp [e4]⟩
        apply List.mem_append_left
        dsimp only [k', ψ']
        split
        · exact inv.hasPsi2
        · exact inv.hasPsi1
      · rw [RuleKind.addsNew_iff]
        intro b' c hc
        cases b'
        · simp only [RuleKind.childEntries_idA_false, Option.some.injEq] at hc
          subst hc
          refine ⟨e5, by simp [e5], ?_⟩
          intro hmem
          rw [mem_entriesFormulaSet_iff] at hmem
          rcases hmem with ⟨e, he, hEq⟩
          rcases List.mem_append.1 he with h0 | h1
          · exact hnotIn0 e5.formula ((PrefixedFormula.nomAOccurs_iff _ _).2 (Or.inl rfl))
              ((mem_entriesFormulaSet_iff).2 ⟨e, h0, hEq⟩)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hkk' (congrArg PrefixedFormula.nomK hEq)
            · exact hkk' (congrArg PrefixedFormula.nomK hEq)
            · exact hkk' (congrArg PrefixedFormula.nomK hEq)
            · exact hkk' (congrArg PrefixedFormula.nomK hEq)
            · exact hψ'ne 1 (congrArg PrefixedFormula.body hEq).symm
            · exact hψ'ne b (congrArg PrefixedFormula.body hEq).symm
            · exact hb1 (congrArg PrefixedFormula.nomA hEq).symm
        · simp at hc
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hst6]
      have h1 : (if (m + 1) % 2 = 0 then 1 else 2) = k' := by
        dsimp only [k']; split <;> split <;> omega
      have h2 : (if (m + 1) % 2 = 0 then infPsi1 else infPsi2) = ψ' := by
        dsimp only [ψ']; split <;> split <;> first | rfl | omega
      rw [h1, h2]
      have hbEq : m + 1 + 1 = b := rfl
      rw [hbEq]
      exact List.mem_append_right _ (by simp [e5])
    · rw [hst6]; exact List.mem_append_left _ inv.hasPsi1
    · rw [hst6]; exact List.mem_append_left _ inv.hasPsi2
    · intro e he x hx
      rw [hst6] at he
      rcases List.mem_append.1 he with h0 | h1
      · have := inv.nomBound e h0 x hx; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [e0a] at hx; omega
        · simp [e0b] at hx; omega
        · simp [e1a] at hx; omega
        · simp [e1b] at hx; omega
        · simp [e2] at hx; omega
        · simp [e3] at hx; omega
        · simp [e4] at hx; omega
        · dsimp only [e5, ψ'] at hx
          split at hx <;> simp [infPsi1, infPsi2] at hx <;> omega
    · intro r hr a₀ k₀ φ₀ b₀ hEq
      have hpast6 : (infState (5 + 6 * (m + 1))).2 = past0 ++
          [infRule (5 + 6 * m + 0), infRule (5 + 6 * m + 1), infRule (5 + 6 * m + 2),
           infRule (5 + 6 * m + 3), infRule (5 + 6 * m + 4), infRule (5 + 6 * m + 5)] := by
        have h1 : 5 + 6 * (m + 1) = (5 + 6 * m + 5) + 1 := by omega
        have h2 : 5 + 6 * m + 5 = (5 + 6 * m + 4) + 1 := by omega
        have h3 : 5 + 6 * m + 4 = (5 + 6 * m + 3) + 1 := by omega
        have h4 : 5 + 6 * m + 3 = (5 + 6 * m + 2) + 1 := by omega
        have h5 : 5 + 6 * m + 2 = (5 + 6 * m + 1) + 1 := by omega
        have h6 : 5 + 6 * m + 1 = (5 + 6 * m + 0) + 1 := by omega
        rw [h1, infState, h2, infState, h3, infState, h4, infState, h5, infState, h6, infState]
        simp [past0]
      rw [hpast6] at hr
      rcases List.mem_append.1 hr with h0 | h1
      · have := inv.pastDiaBound r h0 a₀ k₀ φ₀ b₀ hEq; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hr0] at hEq; cases hEq; omega
        · rw [hr1] at hEq; cases hEq
        · rw [hr2] at hEq; cases hEq
        · rw [hr3] at hEq; cases hEq
        · rw [hr4] at hEq; cases hEq
        · rw [hr5] at hEq; cases hEq
    · intro e he φ₀
      rw [hst6] at he
      rcases List.mem_append.1 he with h0 | h1
      · exact inv.noNeg e h0 φ₀
      · exact hnoNegNew e h1 φ₀

private lemma infRoundInv_all (m : ℕ) : InfRoundInv m := by
  induction m with
  | zero => exact infRoundInv_zero
  | succ m ih => exact (infRound_step_and_inv m ih).2

private lemma infStep_valid (n : ℕ) :
    (infRule n).Applicable (infState n).1 (infState n).2 := by
  by_cases hn : n < 5
  · interval_cases n
    · rw [RuleKind.applicable_iff]
      refine ⟨no_setClosed_of_no_neg ?_, ?_, ?_⟩
      · intro pf hpf ψ hEq
        rw [mem_entriesFormulaSet_iff] at hpf
        rcases hpf with ⟨e, he, rfl⟩
        simp only [infState, List.mem_singleton] at he
        subst he; cases hEq
      · simp [infRule, infState, infRoot]
      · rw [RuleKind.addsNew_iff]
        intro b' c hc
        cases b'
        · simp only [infRule, RuleKind.childEntries_and_false, Option.some.injEq] at hc
          subst hc
          refine ⟨⟨⟨0, 0, infPhi1⟩, false⟩, by simp, ?_⟩
          intro hmem
          rw [mem_entriesFormulaSet_iff] at hmem
          rcases hmem with ⟨e, he, hEq⟩
          simp only [infState, List.mem_singleton] at he
          subst he; cases hEq
        · simp [infRule] at hc
    · rw [RuleKind.applicable_iff]
      refine ⟨no_setClosed_of_no_neg ?_, ?_, ?_⟩
      · intro pf hpf ψ hEq
        rw [mem_entriesFormulaSet_iff] at hpf
        rcases hpf with ⟨e, he, rfl⟩
        simp only [infState, infChild, infRule, RuleKind.childEntries_and_false, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> simp [infRoot, infPhi1, infPhi2] at hEq
      · simp [infRule, infState, infChild, infPhi1]
      · rw [RuleKind.addsNew_iff]
        intro b' c hc
        cases b'
        · simp only [infRule, RuleKind.childEntries_atA_false, Option.some.injEq] at hc
          subst hc
          refine ⟨⟨⟨1, 0, .atK 1 infPsi1⟩, false⟩, by simp, ?_⟩
          intro hmem
          rw [mem_entriesFormulaSet_iff] at hmem
          rcases hmem with ⟨e, he, hEq⟩
          simp only [infState, infChild, infRule, RuleKind.childEntries_and_false,
            List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;>
            exact absurd (congrArg PrefixedFormula.nomA hEq) (by decide)
        · simp [infRule] at hc
    · rw [RuleKind.applicable_iff]
      refine ⟨no_setClosed_of_no_neg ?_, ?_, ?_⟩
      · intro pf hpf ψ hEq
        rw [mem_entriesFormulaSet_iff] at hpf
        rcases hpf with ⟨e, he, rfl⟩
        simp only [infState, infChild, infRule, RuleKind.childEntries_and_false,
          RuleKind.childEntries_atA_false, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [infRoot, infPhi1, infPhi2] at hEq
      · simp [infRule, infState, infChild]
      · rw [RuleKind.addsNew_iff]
        intro b' c hc
        cases b'
        · simp only [infRule, RuleKind.childEntries_atK_false, Option.some.injEq] at hc
          subst hc
          refine ⟨⟨⟨1, 1, infPsi1⟩, false⟩, by simp, ?_⟩
          intro hmem
          rw [mem_entriesFormulaSet_iff] at hmem
          rcases hmem with ⟨e, he, hEq⟩
          simp only [infState, infChild, infRule, RuleKind.childEntries_and_false,
            RuleKind.childEntries_atA_false, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl <;>
            exact absurd (congrArg PrefixedFormula.nomK hEq) (by decide)
        · simp [infRule] at hc
    · rw [RuleKind.applicable_iff]
      refine ⟨no_setClosed_of_no_neg ?_, ?_, ?_⟩
      · intro pf hpf ψ hEq
        rw [mem_entriesFormulaSet_iff] at hpf
        rcases hpf with ⟨e, he, rfl⟩
        simp only [infState, infChild, infRule, RuleKind.childEntries_and_false,
          RuleKind.childEntries_atA_false, RuleKind.childEntries_atK_false, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;>
          simp [infRoot, infPhi1, infPhi2, infPsi1] at hEq
      · simp [infRule, infState, infChild, infPhi2]
      · rw [RuleKind.addsNew_iff]
        intro b' c hc
        cases b'
        · simp only [infRule, RuleKind.childEntries_atA_false, Option.some.injEq] at hc
          subst hc
          refine ⟨⟨⟨1, 0, .atK 2 infPsi2⟩, false⟩, by simp, ?_⟩
          intro hmem
          rw [mem_entriesFormulaSet_iff] at hmem
          rcases hmem with ⟨e, he, hEq⟩
          simp only [infState, infChild, infRule, RuleKind.childEntries_and_false,
            RuleKind.childEntries_atA_false, RuleKind.childEntries_atK_false, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl <;>
            simp [infRoot, infPhi1, infPhi2, infPsi1, infPsi2] at hEq
        · simp [infRule] at hc
    · rw [RuleKind.applicable_iff]
      refine ⟨no_setClosed_of_no_neg ?_, ?_, ?_⟩
      · intro pf hpf ψ hEq
        rw [mem_entriesFormulaSet_iff] at hpf
        rcases hpf with ⟨e, he, rfl⟩
        simp only [infState, infChild, infRule, RuleKind.childEntries_and_false,
          RuleKind.childEntries_atA_false, RuleKind.childEntries_atK_false, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [infRoot, infPhi1, infPhi2, infPsi1, infPsi2] at hEq
      · simp [infRule, infState, infChild]
      · rw [RuleKind.addsNew_iff]
        intro b' c hc
        cases b'
        · simp only [infRule, RuleKind.childEntries_atK_false, Option.some.injEq] at hc
          subst hc
          refine ⟨⟨⟨1, 2, infPsi2⟩, false⟩, by simp, ?_⟩
          intro hmem
          rw [mem_entriesFormulaSet_iff] at hmem
          rcases hmem with ⟨e, he, hEq⟩
          simp only [infState, infChild, infRule, RuleKind.childEntries_and_false,
            RuleKind.childEntries_atA_false, RuleKind.childEntries_atK_false, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact absurd (congrArg PrefixedFormula.nomK hEq) (by decide)
        · simp [infRule] at hc
  · have hEq : n = 5 + 6 * ((n - 5) / 6) + (n - 5) % 6 := by omega
    rw [hEq]
    exact (infRound_step_and_inv ((n - 5) / 6) (infRoundInv_all _)).1 ((n - 5) % 6) (by omega)

private def infTableau : Tableau infRoot where
  ruleAt := infRuleAt
  root_freshA := by simp [infRoot, infPhi1, infPhi2, infPsi1, infPsi2]
  root_freshK := by simp [infRoot, infPhi1, infPhi2, infPsi1, infPsi2]
  step_valid := by
    intro p hist past r hp hr
    rcases pathState_infRuleAt_eq p (hist, past) hp with ⟨hall, hst⟩
    simp only [infRuleAt, hall, ↓reduceIte, Option.some.injEq] at hr
    subst hr
    have h1 : hist = (infState p.length).1 := congrArg Prod.fst hst
    have h2 : past = (infState p.length).2 := congrArg Prod.snd hst
    rw [h1, h2]
    exact infStep_valid p.length
  leaf_stopped := by
    intro p hist past hp hr
    rcases pathState_infRuleAt_eq p (hist, past) hp with ⟨hall, _⟩
    simp only [infRuleAt, hall, ↓reduceIte] at hr
    cases hr

private def infBranch : infTableau.Branch :=
  .infinite (fun _ => false) (fun n => by simp [infTableau, pathState_infRuleAt_revPrefix])

private lemma infState_past_mem (n : ℕ) (r : RK) (hr : r ∈ (infState n).2) :
    ∃ j < n, r = infRule j := by
  induction n with
  | zero => simp [infState] at hr
  | succ k ih =>
      simp only [infState, List.mem_append, List.mem_singleton] at hr
      rcases hr with h1 | rfl
      · rcases ih h1 with ⟨j, hj, rfl⟩
        exact ⟨j, by omega, rfl⟩
      · exact ⟨k, by omega, rfl⟩

private lemma infBranch_generatedBy_parity (p₁ p₂ : ℕ × ℕ) (h : GeneratedBy infBranch p₁ p₂) :
    (p₁.1 % 2 = 1 ∧ p₁.2 = 1 ∧ p₂.1 = p₁.1 + 1 ∧ p₂.2 = 1) ∨
    (p₁.1 % 2 = 0 ∧ p₁.2 = 2 ∧ p₂.1 = p₁.1 + 1 ∧ p₂.2 = 2) := by
  rw [generatedBy_iff] at h
  simp only [infBranch, Tableau.Branch.mem_steps_infinite] at h
  rcases h with ⟨hk, φ, n, hist, past, hp, hmem⟩ | ⟨_, φ, n, hist, past, hp, hmem⟩
  · have hst : (hist, past) = infState n := by
      have h' := pathState_infRuleAt_revPrefix n
      change pathState infRoot infRuleAt (Tableau.revPrefix (fun _ => false) n) = _ at hp
      rw [h'] at hp
      exact (Option.some.inj hp).symm
    have hpast : past = (infState n).2 := congrArg Prod.snd hst
    rw [hpast] at hmem
    rcases infState_past_mem n _ hmem with ⟨j, _, hj⟩
    match j with
    | 0 | 1 | 2 | 3 | 4 => simp [infRule] at hj
    | j + 5 =>
        unfold infRule at hj
        dsimp only at hj
        split at hj
        · simp only [RuleKind.diaA.injEq] at hj
          rcases hj with ⟨hp1, hk1, _, hp2⟩
          by_cases hm : (j / 6) % 2 = 0
          · left; simp [hm] at hk1; omega
          · right; simp [hm] at hk1; omega
        · cases hj
        · cases hj
        · cases hj
        · cases hj
        · cases hj
  · exfalso
    have hst : (hist, past) = infState n := by
      have h' := pathState_infRuleAt_revPrefix n
      change pathState infRoot infRuleAt (Tableau.revPrefix (fun _ => false) n) = _ at hp
      rw [h'] at hp
      exact (Option.some.inj hp).symm
    have hpast : past = (infState n).2 := congrArg Prod.snd hst
    rw [hpast] at hmem
    rcases infState_past_mem n _ hmem with ⟨j, _, hj⟩
    match j with
    | 0 | 1 | 2 | 3 | 4 => simp [infRule] at hj
    | j + 5 =>
        unfold infRule at hj
        dsimp only at hj
        split at hj <;> cases hj

/-- **Refutation of Lemma 5.6** (`leminf`, `main.tex:639-645`): there exists a valid
$\mathbf{T}_{\mathrm{AK}}$-tableau whose root is the NNF of a negated
$\mathcal{L}_{\mathrm{AK}}$-formula and an infinite open branch $\Theta$ of that tableau with no
length-2 generation chain $p_0 \prec_\Theta p_1 \prec_\Theta p_2$ (and in particular no infinite
$\prec_\Theta$-chain). -/
theorem disproof_lem_5_6 :
    ∃ (root : PrefixedFormula ℕ ℕ ℕ ℕ) (T : Tableau root) (Θ : T.Branch),
      (∃ φ : AKFormula ℕ ℕ ℕ ℕ,
        ¬ φ.nomAOccurs root.nomA ∧ ¬ φ.nomKOccurs root.nomK ∧ root.body = toNNFNeg φ) ∧
      root.body.IsNNF ∧
      Θ.IsInfinite ∧
      Θ.IsOpen ∧
      (∀ p₀ p₁ p₂ : ℕ × ℕ, ¬ (GeneratedBy Θ p₀ p₁ ∧ GeneratedBy Θ p₁ p₂)) ∧
      ¬ ∃ seq : ℕ → ℕ × ℕ, ∀ n : ℕ, GeneratedBy Θ (seq n) (seq (n + 1)) := by
  have hEqBody : infRoot.body = toNNFNeg infSourceFormula := by
    simp [infSourceFormula, AKFormula.diaA_def, infRoot, infPhi1, infPhi2, infPsi1, infPsi2]
  refine ⟨infRoot, infTableau, infBranch, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨infSourceFormula, ?_, ?_, hEqBody⟩
    · simp [infSourceFormula, AKFormula.diaA_def, infRoot]
    · simp [infSourceFormula, AKFormula.diaA_def, infRoot]
  · rw [hEqBody]
    exact (isNNF_toNNF_and_neg infSourceFormula).2
  · simp [infBranch]
  · rw [Tableau.Branch.isOpen_iff, Tableau.Branch.isClosed_iff]
    apply no_setClosed_of_no_neg
    intro pf hpf ψ
    simp only [infBranch, Tableau.Branch.mem_formulas_iff,
      Tableau.Branch.mem_entries_infinite] at hpf
    rcases hpf with ⟨e, ⟨n, hist, past, hp, he⟩, rfl⟩
    have hst : (hist, past) = infState n := by
      have h' := pathState_infRuleAt_revPrefix n
      change pathState infRoot infRuleAt (Tableau.revPrefix (fun _ => false) n) = _ at hp
      rw [h'] at hp
      exact (Option.some.inj hp).symm
    have h1 : hist = (infState n).1 := congrArg Prod.fst hst
    rw [h1] at he
    have hmono : ∀ a b, a ≤ b → ∀ x ∈ (infState a).1, x ∈ (infState b).1 := by
      intro a b hab
      induction hab with
      | refl => intro x hx; exact hx
      | step _ ih => intro x hx; exact List.mem_append_left _ (ih x hx)
    have hle : n ≤ 5 + 6 * n := by omega
    exact (infRoundInv_all n).noNeg e (hmono n (5 + 6 * n) hle e he) ψ
  · intro p₀ p₁ p₂ ⟨h1, h2⟩
    rcases infBranch_generatedBy_parity p₀ p₁ h1 with ⟨_, _, ha, hk⟩ | ⟨_, _, ha, hk⟩ <;>
      rcases infBranch_generatedBy_parity p₁ p₂ h2 with ⟨hb, hk', _, _⟩ | ⟨hb, hk', _, _⟩ <;>
      omega
  · rintro ⟨seq, hseq⟩
    have h1 := infBranch_generatedBy_parity (seq 0) (seq 1) (hseq 0)
    have h2 := infBranch_generatedBy_parity (seq 1) (seq 2) (hseq 1)
    rcases h1 with ⟨_, _, ha, hk⟩ | ⟨_, _, ha, hk⟩ <;>
      rcases h2 with ⟨hb, hk', _, _⟩ | ⟨hb, hk', _, _⟩ <;>
      omega

/-- Direct negation of **Lemma 5.6** (`leminf`, `main.tex:639-645`): it is false that every
tableau branch $\Theta$ (even restricting to NNF roots of negated $\mathcal{L}_{\mathrm{AK}}$
formulas) is infinite iff it admits an infinite $\prec_\Theta$-chain. -/
theorem not_lem_5_6 :
    ¬ ∀ (root : PrefixedFormula ℕ ℕ ℕ ℕ) (T : Tableau root) (Θ : T.Branch),
      (∃ φ : AKFormula ℕ ℕ ℕ ℕ,
        ¬ φ.nomAOccurs root.nomA ∧ ¬ φ.nomKOccurs root.nomK ∧ root.body = toNNFNeg φ) →
      root.body.IsNNF →
      (Θ.IsInfinite ↔ ∃ seq : ℕ → ℕ × ℕ, ∀ n : ℕ, GeneratedBy Θ (seq n) (seq (n + 1))) := by
  intro h
  rcases disproof_lem_5_6 with ⟨root, T, Θ, hRoot, hNNF, hInf, _, _, hNoSeq⟩
  exact hNoSeq ((h root T Θ hRoot hNNF).1 hInf)

/-- **Refutation of Theorem 5.9** (`main.tex:659-661`): the tableau calculus
$\mathbf{T}_{\mathrm{AK}}$ does not have the termination property. -/
theorem disproof_thm_5_9 : ¬ HasTerminationProperty ℕ ℕ ℕ ℕ := by
  rw [hasTerminationProperty_iff]
  intro hterm
  rcases disproof_lem_5_6 with ⟨root, T, Θ, _, _, hInf, _, _, _⟩
  have hFin := hterm root T Θ
  cases Θ with
  | finite _ _ =>
      simp only [Tableau.Branch.isInfinite_finite] at hInf
  | infinite _ _ =>
      simp only [Tableau.Branch.isFinite_infinite] at hFin

/-! ### Part 2: Finite Saturated Branch Violating `m_Θ` Monotonicity (Lemma 5.8) -/

private def bigBox : AKTabFormula ℕ ℕ ℕ ℕ :=
  .boxA (.boxA (.boxA (.boxA (.varA 0))))

private def decRoot : PF :=
  ⟨0, 0, .and (.atA 1 (.diaA (.nomA 2))) (.atA 2 bigBox)⟩

private def decSourceFormula : AKFormula ℕ ℕ ℕ ℕ :=
  .neg (.and (.atA 1 (.diaA (.nomA 2)))
    (.atA 2 (.boxA (.boxA (.boxA (.boxA (.varA 0)))))))

private def decRules : List RK :=
  [ .and 0 0 (.atA 1 (.diaA (.nomA 2))) (.atA 2 bigBox),
    .atA 0 1 0 (.diaA (.nomA 2)),
    .atA 0 2 0 bigBox,
    .diaA 1 0 (.nomA 2) 3,
    .refA 0 0, .refA 1 0, .refA 2 0, .refA 3 0,
    .refK 0 0, .refK 1 0, .refK 2 0, .refK 3 0,
    .idA 3 2 0 (.nomA 3),
    .idA 2 3 0 bigBox ]

private def decRuleAt (p : List Bool) : Option RK :=
  if p.all (· == false) then decRules[p.length]? else none

private def decState : ℕ → List TE × List RK
  | 0 => ([⟨decRoot, false⟩], [])
  | n + 1 =>
      let st := decState n
      match decRules[n]? with
      | none => st
      | some r =>
          match r.childEntries false with
          | none => st
          | some c => (st.1 ++ c, st.2 ++ [r])

private lemma decRules_no_true (n : ℕ) (r : RK) (hr : decRules[n]? = some r) :
    r.childEntries true = none := by
  have hn : n < decRules.length := by
    by_contra h
    simp [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hr
  have hlen : decRules.length = 14 := rfl
  rw [hlen] at hn
  interval_cases n <;>
    simp only [decRules, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hr <;>
    subst hr <;> rfl

private lemma decRules_has_false (n : ℕ) (r : RK) (hr : decRules[n]? = some r) :
    (r.childEntries false).isSome := by
  have hn : n < decRules.length := by
    by_contra h
    simp [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hr
  have hlen : decRules.length = 14 := rfl
  rw [hlen] at hn
  interval_cases n <;>
    simp only [decRules, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hr <;>
    subst hr <;> rfl

private lemma pathState_decRuleAt_eq (p : List Bool) (st : List TE × List RK)
    (h : pathState decRoot decRuleAt p = some st) :
    p.all (· == false) = true ∧ p.length ≤ decRules.length ∧ st = decState p.length := by
  induction p generalizing st with
  | nil =>
      simp only [pathState_nil, Option.some.injEq] at h
      exact ⟨rfl, Nat.zero_le _, h.symm⟩
  | cons b rest ih =>
      rw [pathState_cons] at h
      cases hp : pathState decRoot decRuleAt rest with
      | none => simp [hp] at h
      | some st' =>
          rw [hp] at h
          rcases ih st' hp with ⟨hall, _, rfl⟩
          have hrule : decRuleAt rest = decRules[rest.length]? := by
            simp only [decRuleAt, hall, ↓reduceIte]
          rw [hrule] at h
          cases hr : decRules[rest.length]? with
          | none => simp [hr] at h
          | some r =>
              rw [hr] at h
              have hlt : rest.length < decRules.length := by
                by_contra hge
                simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hr
              cases b with
              | true =>
                  simp [decRules_no_true _ _ hr] at h
              | false =>
                  cases hc : r.childEntries false with
                  | none => simp [hc] at h
                  | some c =>
                      dsimp only at h
                      rw [hc] at h
                      simp only [Option.some.injEq] at h
                      refine ⟨by simp only [List.all_cons, beq_self_eq_true, Bool.true_and, hall],
                        by simpa using Nat.succ_le_of_lt hlt, ?_⟩
                      simp [decState, hr, hc, h]

private lemma pathState_decRuleAt_leaf :
    pathState decRoot decRuleAt (List.replicate decRules.length false) =
      some (decState decRules.length) := by
  have hgo : ∀ k ≤ decRules.length,
      pathState decRoot decRuleAt (List.replicate k false) = some (decState k) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
        have hk' : k < decRules.length := by omega
        have hlen : (List.replicate k false).length = k := by simp
        obtain ⟨r, hr⟩ : ∃ r, decRules[k]? = some r :=
          Option.isSome_iff_exists.1 (by simp [hk'])
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (decRules_has_false k r hr)
        simp [List.replicate_succ, pathState_cons, ih (Nat.le_of_lt hk'), decRuleAt, hlen,
          hr, hc, decState]
  exact hgo decRules.length (le_refl _)

private lemma decStep_no_neg (n : ℕ) (hn : n ≤ 14) :
    ¬ SetClosed (entriesFormulaSet (decState n).1) := by
  apply no_setClosed_of_no_neg
  intro pf hpf ψ hEq
  rw [mem_entriesFormulaSet_iff] at hpf
  rcases hpf with ⟨e, he, rfl⟩
  interval_cases n <;>
    simp only [decState, decRules, RuleKind.childEntries_and_false,
      RuleKind.childEntries_atA_false, RuleKind.childEntries_diaA_false,
      RuleKind.childEntries_refA_false, RuleKind.childEntries_refK_false,
      RuleKind.childEntries_idA_false, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at he <;>
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [decRoot, bigBox] at hEq

private lemma decStep_valid (n : ℕ) (r : RK) (hr : decRules[n]? = some r) :
    r.Applicable (decState n).1 (decState n).2 := by
  have hn : n < 14 := by
    by_contra h
    have hge : decRules.length ≤ n := by change 14 ≤ n; omega
    simp [List.getElem?_eq_none hge] at hr
  rw [RuleKind.applicable_iff]
  refine ⟨decStep_no_neg n (Nat.le_of_lt hn), ?_, ?_⟩
  · interval_cases n <;>
      simp only [decRules, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hr <;>
      subst hr
    · simp [decState, decRoot]
    · simp [decState, decRules]
    · simp [decState, decRules]
    · refine ⟨by simp [decState, decRules], ?_, ?_⟩
      · intro b' hmem
        simp [decState, decRules] at hmem
      · intro hocc
        rw [nomAOccursInEntries_iff] at hocc
        rcases hocc with ⟨e, he, hocc⟩
        simp only [decState, decRules, RuleKind.childEntries_and_false,
          RuleKind.childEntries_atA_false, List.getElem?_cons_zero,
          List.getElem?_cons_succ, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;>
          simp [decRoot, bigBox] at hocc
    · exact ⟨(nomAOccursInEntries_iff _ _).2
        ⟨⟨decRoot, false⟩, by simp [decState, decRules], by simp [decRoot]⟩,
        (nomKOccursInEntries_iff _ _).2
        ⟨⟨decRoot, false⟩, by simp [decState, decRules], by simp [decRoot]⟩⟩
    · exact ⟨(nomAOccursInEntries_iff _ _).2
        ⟨⟨⟨1, 0, .diaA (.nomA 2)⟩, false⟩,
          by simp [decState, decRules], by simp⟩,
        (nomKOccursInEntries_iff _ _).2
        ⟨⟨decRoot, false⟩, by simp [decState, decRules], by simp [decRoot]⟩⟩
    · exact ⟨(nomAOccursInEntries_iff _ _).2
        ⟨⟨⟨2, 0, bigBox⟩, false⟩,
          by simp [decState, decRules], by simp⟩,
        (nomKOccursInEntries_iff _ _).2
        ⟨⟨decRoot, false⟩, by simp [decState, decRules], by simp [decRoot]⟩⟩
    · exact ⟨(nomAOccursInEntries_iff _ _).2
        ⟨⟨⟨3, 0, .nomA 2⟩, false⟩,
          by simp [decState, decRules], by simp⟩,
        (nomKOccursInEntries_iff _ _).2
        ⟨⟨decRoot, false⟩, by simp [decState, decRules], by simp [decRoot]⟩⟩
    · exact ⟨(nomAOccursInEntries_iff _ _).2
        ⟨⟨decRoot, false⟩, by simp [decState, decRules], by simp [decRoot]⟩,
        (nomKOccursInEntries_iff _ _).2
        ⟨⟨decRoot, false⟩, by simp [decState, decRules], by simp [decRoot]⟩⟩
    · exact ⟨(nomAOccursInEntries_iff _ _).2
        ⟨⟨⟨1, 0, .diaA (.nomA 2)⟩, false⟩,
          by simp [decState, decRules], by simp⟩,
        (nomKOccursInEntries_iff _ _).2
        ⟨⟨decRoot, false⟩, by simp [decState, decRules], by simp [decRoot]⟩⟩
    · exact ⟨(nomAOccursInEntries_iff _ _).2
        ⟨⟨⟨2, 0, bigBox⟩, false⟩,
          by simp [decState, decRules], by simp⟩,
        (nomKOccursInEntries_iff _ _).2
        ⟨⟨decRoot, false⟩, by simp [decState, decRules], by simp [decRoot]⟩⟩
    · exact ⟨(nomAOccursInEntries_iff _ _).2
        ⟨⟨⟨3, 0, .nomA 2⟩, false⟩,
          by simp [decState, decRules], by simp⟩,
        (nomKOccursInEntries_iff _ _).2
        ⟨⟨decRoot, false⟩, by simp [decState, decRules], by simp [decRoot]⟩⟩
    · simp [decState, decRules]
    · simp [decState, decRules]
  · interval_cases n <;>
      simp only [decRules, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hr <;>
      subst hr <;>
      rw [RuleKind.addsNew_iff] <;>
      intro b' c hc <;>
      (cases b'; swap; · simp at hc) <;>
      simp only [RuleKind.childEntries_and_false, RuleKind.childEntries_atA_false,
        RuleKind.childEntries_diaA_false, RuleKind.childEntries_refA_false,
        RuleKind.childEntries_refK_false, RuleKind.childEntries_idA_false,
        Option.some.injEq] at hc <;>
      subst hc <;>
      refine ⟨_, List.mem_cons_self, ?_⟩ <;>
      simp [decState, decRules, decRoot, bigBox]

private def decFinalList : List TE :=
  [⟨decRoot, false⟩,
   ⟨⟨0, 0, .atA 1 (.diaA (.nomA 2))⟩, false⟩,
   ⟨⟨0, 0, .atA 2 bigBox⟩, false⟩,
   ⟨⟨1, 0, .diaA (.nomA 2)⟩, false⟩,
   ⟨⟨2, 0, bigBox⟩, false⟩,
   ⟨⟨1, 0, .diaA (.nomA 3)⟩, true⟩,
   ⟨⟨3, 0, .nomA 2⟩, false⟩,
   ⟨⟨0, 0, .nomA 0⟩, false⟩,
   ⟨⟨1, 0, .nomA 1⟩, false⟩,
   ⟨⟨2, 0, .nomA 2⟩, false⟩,
   ⟨⟨3, 0, .nomA 3⟩, false⟩,
   ⟨⟨0, 0, .nomK 0⟩, false⟩,
   ⟨⟨1, 0, .nomK 0⟩, false⟩,
   ⟨⟨2, 0, .nomK 0⟩, false⟩,
   ⟨⟨3, 0, .nomK 0⟩, false⟩,
   ⟨⟨2, 0, .nomA 3⟩, false⟩,
   ⟨⟨3, 0, bigBox⟩, false⟩]

private lemma decState_final_eq : (decState decRules.length).1 = decFinalList := rfl

private lemma decState_final_past_eq : (decState decRules.length).2 = decRules := rfl

private lemma decLeaf_saturated :
    ∀ r : RK, ¬ r.Applicable (decState decRules.length).1 (decState decRules.length).2 := by
  intro r hr
  rw [RuleKind.applicable_iff, decState_final_eq, decState_final_past_eq] at hr
  rcases hr with ⟨_, hprem, hnew⟩
  have hnomA : ∀ a, nomAOccursInEntries a decFinalList →
      a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
    intro a ha
    rw [nomAOccursInEntries_iff] at ha
    rcases ha with ⟨e, he, hocc⟩
    simp only [decFinalList, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [decRoot, bigBox] at hocc <;> omega
  have hnomK : ∀ k, nomKOccursInEntries k decFinalList → k = 0 := by
    intro k hk
    rw [nomKOccursInEntries_iff] at hk
    rcases hk with ⟨e, he, hocc⟩
    simp only [decFinalList, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [decRoot, bigBox] at hocc <;> omega
  rw [RuleKind.addsNew_iff] at hnew
  cases r with
  | refA a k =>
      rcases hnew false _ rfl with ⟨eNew, heNew, hnotMem⟩
      rw [mem_entriesFormulaSet_iff] at hnotMem
      simp only [List.mem_singleton] at heNew; subst heNew
      rcases hnomA a hprem.1 with rfl | rfl | rfl | rfl <;>
        rcases hnomK k hprem.2 with rfl <;>
        exact hnotMem ⟨_, by simp [decFinalList], rfl⟩
  | refK a k =>
      rcases hnew false _ rfl with ⟨eNew, heNew, hnotMem⟩
      rw [mem_entriesFormulaSet_iff] at hnotMem
      simp only [List.mem_singleton] at heNew; subst heNew
      rcases hnomA a hprem.1 with rfl | rfl | rfl | rfl <;>
        rcases hnomK k hprem.2 with rfl <;>
        exact hnotMem ⟨_, by simp [decFinalList], rfl⟩
  | negNeg a k φ =>
      simp [decFinalList, decRoot, bigBox] at hprem
  | and a k φ ψ =>
      simp only [RuleKind.premisesValid_and, decFinalList, List.mem_cons, List.not_mem_nil,
        or_false] at hprem
      rcases hprem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        try (simp [decRoot, bigBox] at h; done)
      simp only [TableauEntry.mk.injEq, PrefixedFormula.mk.injEq, decRoot,
        AKTabFormula.and.injEq, and_true] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      rcases hnew false _ rfl with ⟨eNew, heNew, hnotMem⟩
      rw [mem_entriesFormulaSet_iff] at hnotMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heNew
      rcases heNew with rfl | rfl <;>
        exact hnotMem ⟨_, by simp [decFinalList], rfl⟩
  | or a k φ ψ =>
      simp [decFinalList, decRoot, bigBox] at hprem
  | diaA a k φ d =>
      have h1 := hprem.1
      simp only [decFinalList, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        try (simp [decRoot, bigBox] at h; done)
      simp only [TableauEntry.mk.injEq, PrefixedFormula.mk.injEq,
        AKTabFormula.diaA.injEq, and_true] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact hprem.2.1 3 (by simp [decRules])
  | diaK a k φ l =>
      have h1 := hprem.1
      simp [decFinalList, decRoot, bigBox] at h1
  | boxA a d k φ =>
      have h1 := hprem.1
      have h2 := hprem.2
      simp only [decFinalList, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        try (simp [decRoot, bigBox] at h; done)
      simp only [TableauEntry.mk.injEq, PrefixedFormula.mk.injEq,
        AKTabFormula.diaA.injEq, AKTabFormula.nomA.injEq, and_true] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp [decFinalList, decRoot, bigBox] at h1
  | boxK a k l φ =>
      have h2 := hprem.2
      simp [decFinalList, decRoot, bigBox] at h2
  | atA a d k φ =>
      simp only [RuleKind.premisesValid_atA, decFinalList, List.mem_cons, List.not_mem_nil,
        or_false] at hprem
      rcases hprem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        try (simp [decRoot, bigBox] at h; done)
      · simp only [TableauEntry.mk.injEq, PrefixedFormula.mk.injEq,
          AKTabFormula.atA.injEq, and_true] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        rcases hnew false _ rfl with ⟨eNew, heNew, hnotMem⟩
        rw [mem_entriesFormulaSet_iff] at hnotMem
        simp only [List.mem_singleton] at heNew; subst heNew
        exact hnotMem ⟨_, by simp [decFinalList], rfl⟩
      · simp only [TableauEntry.mk.injEq, PrefixedFormula.mk.injEq,
          AKTabFormula.atA.injEq, and_true] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        rcases hnew false _ rfl with ⟨eNew, heNew, hnotMem⟩
        rw [mem_entriesFormulaSet_iff] at hnotMem
        simp only [List.mem_singleton] at heNew; subst heNew
        exact hnotMem ⟨_, by simp [decFinalList], rfl⟩
  | atK a k l φ =>
      simp [decFinalList, decRoot, bigBox] at hprem
  | idA a d k φ =>
      have h1 := hprem.1
      have h2 := hprem.2
      rcases hnew false _ rfl with ⟨eNew, heNew, hnotMem⟩
      rw [mem_entriesFormulaSet_iff] at hnotMem
      simp only [List.mem_singleton] at heNew; subst heNew
      simp only [decFinalList, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        try (simp [decRoot, bigBox] at h; done)
      · simp only [TableauEntry.mk.injEq, PrefixedFormula.mk.injEq,
          AKTabFormula.nomA.injEq, and_true] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp only [decFinalList, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
          h' | h' | h' | h' <;>
          try (simp [decRoot, bigBox] at h'; done)
        all_goals
          simp only [TableauEntry.mk.injEq, PrefixedFormula.mk.injEq, and_true] at h'
          rcases h' with ⟨_, _, rfl⟩
          exact hnotMem ⟨_, by simp [decFinalList], rfl⟩
      · simp only [TableauEntry.mk.injEq, PrefixedFormula.mk.injEq,
          AKTabFormula.nomA.injEq, and_true] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact hnotMem ⟨_, hprem.1, rfl⟩
      · simp only [TableauEntry.mk.injEq, PrefixedFormula.mk.injEq,
          AKTabFormula.nomA.injEq, and_true] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact hnotMem ⟨_, hprem.1, rfl⟩
      · simp only [TableauEntry.mk.injEq, PrefixedFormula.mk.injEq,
          AKTabFormula.nomA.injEq, and_true] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact hnotMem ⟨_, hprem.1, rfl⟩
      · simp only [TableauEntry.mk.injEq, PrefixedFormula.mk.injEq,
          AKTabFormula.nomA.injEq, and_true] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact hnotMem ⟨_, hprem.1, rfl⟩
      · simp only [TableauEntry.mk.injEq, PrefixedFormula.mk.injEq,
          AKTabFormula.nomA.injEq, and_true] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp only [decFinalList, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
          h' | h' | h' | h' <;>
          try (simp [decRoot, bigBox] at h'; done)
        all_goals
          simp only [TableauEntry.mk.injEq, PrefixedFormula.mk.injEq, and_true] at h'
          rcases h' with ⟨_, _, rfl⟩
          exact hnotMem ⟨_, by simp [decFinalList], rfl⟩
  | idK a k l φ =>
      have h2 := hprem.2
      rcases hnew false _ rfl with ⟨eNew, heNew, hnotMem⟩
      rw [mem_entriesFormulaSet_iff] at hnotMem
      simp only [List.mem_singleton] at heNew; subst heNew
      simp only [decFinalList, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        try (simp [decRoot, bigBox] at h; done)
      all_goals
        simp only [TableauEntry.mk.injEq, PrefixedFormula.mk.injEq,
          AKTabFormula.nomK.injEq, and_true] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact hnotMem ⟨_, hprem.1, rfl⟩

private def decTableau : Tableau decRoot where
  ruleAt := decRuleAt
  root_freshA := by simp [decRoot, bigBox]
  root_freshK := by simp [decRoot, bigBox]
  step_valid := by
    intro p hist past r hp hr
    rcases pathState_decRuleAt_eq p (hist, past) hp with ⟨hall, _, hst⟩
    simp only [decRuleAt, hall, ↓reduceIte] at hr
    have h1 : hist = (decState p.length).1 := congrArg Prod.fst hst
    have h2 : past = (decState p.length).2 := congrArg Prod.snd hst
    rw [h1, h2]
    exact decStep_valid p.length r hr
  leaf_stopped := by
    intro p hist past hp hr
    rcases pathState_decRuleAt_eq p (hist, past) hp with ⟨hall, hle, hst⟩
    simp only [decRuleAt, hall, ↓reduceIte] at hr
    have hge : decRules.length ≤ p.length := List.getElem?_eq_none_iff.1 hr
    have heq : p.length = decRules.length := le_antisymm hle hge
    have h1 : hist = (decState decRules.length).1 := by rw [← heq]; exact congrArg Prod.fst hst
    have h2 : past = (decState decRules.length).2 := by rw [← heq]; exact congrArg Prod.snd hst
    rw [h1, h2]
    exact Or.inr decLeaf_saturated

private def decBranch : decTableau.Branch :=
  .finite (List.replicate decRules.length false)
    ((Tableau.isLeaf_iff decTableau _).2
      ⟨by simp [decTableau, pathState_decRuleAt_leaf], by simp [decTableau, decRuleAt]⟩)

/-- **Refutation of Lemma 5.8** (`lemdec`, `main.tex:654-657`): there exists a valid tableau whose
root is the NNF of a negated $\mathcal{L}_{\mathrm{AK}}$-formula and a finite, open, saturated
branch $\Theta$ with $(1, 0) \prec_\Theta (3, 0)$ yet
$m_\Theta((1, 0)) < m_\Theta((3, 0))$ (and also strictly smaller modal depth at $(1, 0)$ than at
$(3, 0)$). -/
theorem disproof_lem_5_8 :
    ∃ (root : PrefixedFormula ℕ ℕ ℕ ℕ) (T : Tableau root) (Θ : T.Branch),
      (∃ φ : AKFormula ℕ ℕ ℕ ℕ,
        ¬ φ.nomAOccurs root.nomA ∧ ¬ φ.nomKOccurs root.nomK ∧ root.body = toNNFNeg φ) ∧
      root.body.IsNNF ∧
      Θ.IsFinite ∧
      Θ.IsOpen ∧
      Θ.IsSaturated ∧
      GeneratedBy Θ (1, 0) (3, 0) ∧
      maxSizeAt Θ (1, 0) < maxSizeAt Θ (3, 0) ∧
      maxModalDepthAt Θ (1, 0) < maxModalDepthAt Θ (3, 0) := by
  have hEqBody : decRoot.body = toNNFNeg decSourceFormula := by
    simp [decSourceFormula, AKFormula.diaA_def, decRoot, bigBox]
  have hMemForm : ∀ pf, pf ∈ decBranch.formulas ↔
      pf ∈ entriesFormulaSet decFinalList := by
    intro pf
    simp only [decBranch, Tableau.Branch.mem_formulas_iff, Tableau.Branch.mem_entries_finite,
      mem_entriesFormulaSet_iff]
    constructor
    · rintro ⟨e, ⟨hist, past, hp, he⟩, rfl⟩
      change pathState decRoot decRuleAt (List.replicate decRules.length false) = _ at hp
      rw [pathState_decRuleAt_leaf] at hp
      rcases Option.some.inj hp with ⟨rfl, _⟩
      exact ⟨e, decState_final_eq ▸ he, rfl⟩
    · rintro ⟨e, he, rfl⟩
      refine ⟨e, ⟨(decState decRules.length).1, (decState decRules.length).2,
        pathState_decRuleAt_leaf, ?_⟩, rfl⟩
      rw [decState_final_eq]
      exact he
  have hOpen : decBranch.IsOpen := by
    rw [Tableau.Branch.isOpen_iff, Tableau.Branch.isClosed_iff]
    intro hcl
    have hsub : decBranch.formulas ⊆ entriesFormulaSet (decState decRules.length).1 := by
      intro pf hpf
      rw [decState_final_eq]
      exact (hMemForm pf).1 hpf
    exact decStep_no_neg 14 (le_refl _) (setClosed_mono hsub hcl)
  have hSat : decBranch.IsSaturated :=
    Tableau.Branch.isSaturated_of_finite_open _ _ hOpen
  have hGen : GeneratedBy decBranch (1, 0) (3, 0) := by
    rw [generatedBy_iff]
    left
    refine ⟨rfl, .nomA 2, ?_⟩
    simp only [decBranch, Tableau.Branch.mem_steps_finite]
    refine ⟨(decState decRules.length).1, (decState decRules.length).2,
      pathState_decRuleAt_leaf, ?_⟩
    rw [decState_final_past_eq]
    simp [decRules]
  have hSize1 : maxSizeAt decBranch (1, 0) ≤ 2 := by
    rw [maxSizeAt_def]
    apply csSup_le'
    rintro n ⟨φ, hφ, rfl⟩
    rw [hMemForm, mem_entriesFormulaSet_iff] at hφ
    rcases hφ with ⟨e, he, hEq⟩
    simp only [decFinalList, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases hEq <;>
      simp
  have hSize3 : 5 ≤ maxSizeAt decBranch (3, 0) := by
    rw [maxSizeAt_def]
    have hbdd : BddAbove {n : ℕ | ∃ φ, (⟨3, 0, φ⟩ : PF) ∈ decBranch.formulas ∧ φ.size = n} := by
      refine ⟨5, ?_⟩
      rintro n ⟨φ, hφ, rfl⟩
      rw [hMemForm, mem_entriesFormulaSet_iff] at hφ
      rcases hφ with ⟨e, he, hEq⟩
      simp only [decFinalList, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases hEq <;>
        simp [bigBox]
    apply le_csSup hbdd
    refine ⟨bigBox, (hMemForm _).2 ((mem_entriesFormulaSet_iff).2
      ⟨⟨⟨3, 0, bigBox⟩, false⟩, by simp [decFinalList], rfl⟩), by simp [bigBox]⟩
  have hDepth1 : maxModalDepthAt decBranch (1, 0) ≤ 1 := by
    rw [maxModalDepthAt_def]
    apply csSup_le'
    rintro n ⟨φ, hφ, rfl⟩
    rw [hMemForm, mem_entriesFormulaSet_iff] at hφ
    rcases hφ with ⟨e, he, hEq⟩
    simp only [decFinalList, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases hEq <;>
      simp
  have hDepth3 : 4 ≤ maxModalDepthAt decBranch (3, 0) := by
    rw [maxModalDepthAt_def]
    have hbdd : BddAbove {n : ℕ | ∃ φ, (⟨3, 0, φ⟩ : PF) ∈ decBranch.formulas ∧
        φ.modalDepth = n} := by
      refine ⟨4, ?_⟩
      rintro n ⟨φ, hφ, rfl⟩
      rw [hMemForm, mem_entriesFormulaSet_iff] at hφ
      rcases hφ with ⟨e, he, hEq⟩
      simp only [decFinalList, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases hEq <;>
        simp [bigBox]
    apply le_csSup hbdd
    refine ⟨bigBox, (hMemForm _).2 ((mem_entriesFormulaSet_iff).2
      ⟨⟨⟨3, 0, bigBox⟩, false⟩, by simp [decFinalList], rfl⟩), by simp [bigBox]⟩
  refine ⟨decRoot, decTableau, decBranch, ?_, ?_, ?_, hOpen, hSat, hGen,
    by omega, by omega⟩
  · refine ⟨decSourceFormula, ?_, ?_, hEqBody⟩
    · simp [decSourceFormula, AKFormula.diaA_def, decRoot]
    · simp [decSourceFormula, AKFormula.diaA_def, decRoot]
  · rw [hEqBody]
    exact (isNNF_toNNF_and_neg decSourceFormula).2
  · simp [decBranch]

/-- Direct negation of **Lemma 5.8** (`lemdec`, `main.tex:654-657`): it is false that
$(a, k) \prec_\Theta (b, l)$ implies $m_\Theta((a, k)) > m_\Theta((b, l))$ (even restricting to
finite, open, saturated branches from NNF roots of negated $\mathcal{L}_{\mathrm{AK}}$-formulas). -/
theorem not_lem_5_8 :
    ¬ ∀ (root : PrefixedFormula ℕ ℕ ℕ ℕ) (T : Tableau root) (Θ : T.Branch) (p q : ℕ × ℕ),
      (∃ φ : AKFormula ℕ ℕ ℕ ℕ,
        ¬ φ.nomAOccurs root.nomA ∧ ¬ φ.nomKOccurs root.nomK ∧ root.body = toNNFNeg φ) →
      root.body.IsNNF →
      Θ.IsFinite → Θ.IsOpen → Θ.IsSaturated →
      GeneratedBy Θ p q → maxSizeAt Θ q < maxSizeAt Θ p := by
  intro h
  rcases disproof_lem_5_8 with ⟨root, T, Θ, hRoot, hNNF, hFin, hOpen, hSat, hGen, hLt, _⟩
  exact Nat.lt_asymm hLt (h root T Θ (1, 0) (3, 0) hRoot hNNF hFin hOpen hSat hGen)

end

end Papers.arxiv_2405_13398
