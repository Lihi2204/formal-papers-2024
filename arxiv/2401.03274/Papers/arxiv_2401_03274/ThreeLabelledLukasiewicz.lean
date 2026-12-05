module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Greati, Giuseppe Greco, Sérgio
   Marcelino, Alessandra Palmigiano, Umberto Rivieccio, "Generating proof systems for
   three-valued propositional logics", arXiv:2401.03274, https://arxiv.org/abs/2401.03274v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03274.ThreeLabelled

/-!
# Łukasiewicz Three-Labelled Calculi `ℓ.Ł3` and `sℓ.Ł3`

This module formalizes the Łukasiewicz 3-labelled calculi, `(P1)`–`(P3)` streamlining derivation,
and explicit cut-free tautology derivation in Section 4
(`3LabelledCalculi.tex`, lines 494–531 and 601–875) of Greati,
Greco, Marcelino, Palmigiano, and Rivieccio (`arXiv:2401.03274v1`) under standard Lean axioms.
-/

public section

universe u v w

namespace Papers.arxiv_2401_03274

open FirstOrder FirstOrder.Language MatrixLogic

/-! ### Łukasiewicz Generated Rules, Streamlined Calculus `sℓ.Ł3`, and Streamlining Proof -/

section LukasiewiczCalculi

private theorem hasNeg_luk : hasUnarySym .lukasiewicz .neg = true := by decide
private theorem hasConj_luk : hasBinarySym .lukasiewicz .conj = true := by decide
private theorem hasDisj_luk : hasBinarySym .lukasiewicz .disj = true := by decide
private theorem hasImp_luk : hasBinarySym .lukasiewicz .imp = true := by decide

/-- Negation term constructor `¬φ` in `logicLanguage .lukasiewicz`. -/
abbrev lukNegT {α : Type*} (φ : (logicLanguage .lukasiewicz).Term α) :
    (logicLanguage .lukasiewicz).Term α := mkUnaryTerm (tag := .lukasiewicz) .neg (by decide) φ

/-- Conjunction term constructor `φ ∧ ψ` in `logicLanguage .lukasiewicz`. -/
abbrev lukConjT {α : Type*} (φ ψ : (logicLanguage .lukasiewicz).Term α) :
    (logicLanguage .lukasiewicz).Term α :=
  mkBinaryTerm (tag := .lukasiewicz) .conj (by decide) φ ψ

/-- Disjunction term constructor `φ ∨ ψ` in `logicLanguage .lukasiewicz`. -/
abbrev lukDisjT {α : Type*} (φ ψ : (logicLanguage .lukasiewicz).Term α) :
    (logicLanguage .lukasiewicz).Term α :=
  mkBinaryTerm (tag := .lukasiewicz) .disj (by decide) φ ψ

/-- Implication term constructor `φ → ψ` in `logicLanguage .lukasiewicz`. -/
abbrev lukImpT {α : Type*} (φ ψ : (logicLanguage .lukasiewicz).Term α) :
    (logicLanguage .lukasiewicz).Term α := mkBinaryTerm (tag := .lukasiewicz) .imp (by decide) φ ψ

/-- Definitional unfolding of `lukNegT`. -/
theorem lukNegT_def {α : Type*} (φ : (logicLanguage .lukasiewicz).Term α) :
    lukNegT φ = mkUnaryTerm (tag := .lukasiewicz) .neg (by decide) φ := by rfl

/-- Definitional unfolding of `lukConjT`. -/
theorem lukConjT_def {α : Type*} (φ ψ : (logicLanguage .lukasiewicz).Term α) :
    lukConjT φ ψ = mkBinaryTerm (tag := .lukasiewicz) .conj (by decide) φ ψ := by rfl

/-- Definitional unfolding of `lukDisjT`. -/
theorem lukDisjT_def {α : Type*} (φ ψ : (logicLanguage .lukasiewicz).Term α) :
    lukDisjT φ ψ = mkBinaryTerm (tag := .lukasiewicz) .disj (by decide) φ ψ := by rfl

/-- Definitional unfolding of `lukImpT`. -/
theorem lukImpT_def {α : Type*} (φ ψ : (logicLanguage .lukasiewicz).Term α) :
    lukImpT φ ψ = mkBinaryTerm (tag := .lukasiewicz) .imp (by decide) φ ψ := by rfl

section LukRuleDefinitions

variable {P : Type w}

/-- Negation rule `¬_t`: premise `{0 : p}`, conclusion `{2 : ¬p}`. -/
noncomputable def lukRuleNegT (p : P) : ThreeRuleSchema (logicLanguage .lukasiewicz) P :=
  mkThreeRule [ThreeSequent.singleton 0 (.var p)] (.singleton 2 (lukNegT (.var p)))
/-- Negation rule `¬_u`: premise `{1 : p}`, conclusion `{1 : ¬p}`. -/
noncomputable def lukRuleNegU (p : P) : ThreeRuleSchema (logicLanguage .lukasiewicz) P :=
  mkThreeRule [ThreeSequent.singleton 1 (.var p)] (.singleton 1 (lukNegT (.var p)))
/-- Negation rule `¬_f`: premise `{2 : p}`, conclusion `{0 : ¬p}`. -/
noncomputable def lukRuleNegF (p : P) : ThreeRuleSchema (logicLanguage .lukasiewicz) P :=
  mkThreeRule [ThreeSequent.singleton 2 (.var p)] (.singleton 0 (lukNegT (.var p)))

/-- Elementary binary rule schema with premises `[x : p, y : q]` and conclusion `z : c(p, q)`. -/
noncomputable def lukElemBinRule (s : BinarySym)
    (hs : hasBinarySym .lukasiewicz s = true := by decide) (p q : P) (x y z : Fin 3) :
    ThreeRuleSchema (logicLanguage .lukasiewicz) P :=
  mkThreeRule [ThreeSequent.singleton x (.var p), .singleton y (.var q)]
    (.singleton z (mkBinaryTerm (tag := .lukasiewicz) s hs (.var p) (.var q)))

/-- The 3 negation rules and 9 conjunction rules generated for `ℓ.Ł3`. -/
noncomputable def lukExampleNegConjRules (p q : P) :
    Set (ThreeRuleSchema (logicLanguage .lukasiewicz) P) :=
  { lukRuleNegT p, lukRuleNegU p, lukRuleNegF p,
    lukElemBinRule .conj hasConj_luk p q 0 0 0, lukElemBinRule .conj hasConj_luk p q 0 1 0,
    lukElemBinRule .conj hasConj_luk p q 0 2 0, lukElemBinRule .conj hasConj_luk p q 2 0 0,
    lukElemBinRule .conj hasConj_luk p q 2 1 1, lukElemBinRule .conj hasConj_luk p q 2 2 2,
    lukElemBinRule .conj hasConj_luk p q 1 0 0, lukElemBinRule .conj hasConj_luk p q 1 1 1,
    lukElemBinRule .conj hasConj_luk p q 1 2 1 }

private theorem baazLogicalRule_luk_neg_eq [Infinite P]
    (hs : hasUnarySym .lukasiewicz .neg = true) (νs : Fin 1 → Fin 3) :
    baazLogicalRule (L := logicLanguage .lukasiewicz) (k := 1) (Infinite.natEmbedding P)
      (⟨.neg, hs⟩ : (logicLanguage .lukasiewicz).Functions 1) νs (lukNeg (νs 0)) =
      mkThreeRule [ThreeSequent.singleton (νs 0) (.var (Infinite.natEmbedding P 0))]
        (.singleton (lukNeg (νs 0)) (lukNegT (.var (Infinite.natEmbedding P 0)))) :=
  ThreeRuleSchema.ext (Finset.ext fun _ ↦ mem_premises_baazLogicalRule_iff.trans
    (by rw [mem_premises_mkThreeRule_iff, List.mem_singleton]
        exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi, fun h ↦ ⟨0, h⟩⟩))
    (congrArg (ThreeSequent.singleton _)
      (congrArg (Term.func _) (funext fun i ↦ by fin_cases i; rfl)))

private theorem baazLogicalRule_luk_bin_eq [Infinite P] (s : BinarySym)
    (hs : hasBinarySym .lukasiewicz s = true) (νs : Fin 2 → Fin 3) (z : Fin 3) :
    baazLogicalRule (L := logicLanguage .lukasiewicz) (k := 2) (Infinite.natEmbedding P)
      (⟨s, hs⟩ : (logicLanguage .lukasiewicz).Functions 2) νs z =
      lukElemBinRule s hs (Infinite.natEmbedding P 0) (Infinite.natEmbedding P 1)
        (νs 0) (νs 1) z :=
  ThreeRuleSchema.ext (Finset.ext fun _ ↦ mem_premises_baazLogicalRule_iff.trans
    (by rw [lukElemBinRule, mem_premises_mkThreeRule_iff, List.mem_cons, List.mem_singleton]
        exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact Or.inl hi; exact Or.inr hi],
          fun h ↦ h.elim (⟨0, ·⟩) (⟨1, ·⟩)⟩))
    (congrArg (ThreeSequent.singleton _)
      (congrArg (Term.func _) (funext fun i ↦ by fin_cases i <;> rfl)))

/-- All 3 negation rules and 9 conjunction rules belong to the generated Łukasiewicz calculus
`baazCalculus (logicLanguage .lukasiewicz) P`. -/
theorem lukExampleNegConjRules_subset_baazCalculus [Infinite P] :
    let p := Infinite.natEmbedding P 0; let q := Infinite.natEmbedding P 1
    lukExampleNegConjRules p q ⊆ baazCalculus (logicLanguage .lukasiewicz) P := by
  intro p q r hr
  have hneg (x : Fin 3) : mkThreeRule [ThreeSequent.singleton x (.var p)]
      (.singleton (lukNeg x) (lukNegT (.var p))) ∈ baazCalculus (logicLanguage .lukasiewicz) P :=
    ⟨⟨1, ⟨.neg, hasNeg_luk⟩⟩, ![x], (baazLogicalRule_luk_neg_eq hasNeg_luk ![x]).symm⟩
  have hconj (x y : Fin 3) : lukElemBinRule .conj hasConj_luk p q x y (lukConj x y) ∈
      baazCalculus (logicLanguage .lukasiewicz) P :=
    ⟨⟨2, ⟨.conj, hasConj_luk⟩⟩, ![x, y],
      (baazLogicalRule_luk_bin_eq .conj hasConj_luk ![x, y] _).symm⟩
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hneg 0, hneg 1, hneg 2, hconj 0 0, hconj 0 1, hconj 0 2, hconj 2 0, hconj 2 1,
    hconj 2 2, hconj 1 0, hconj 1 1, hconj 1 2]

/-- Streamlined rule `∧_f`: premise `{0:p, 0:q}`, conclusion `{0 : p ∧ q}`. -/
noncomputable def lukRuleConjF (p q : P) : ThreeRuleSchema (logicLanguage .lukasiewicz) P :=
  mkThreeRule [ThreeSequent.singleton 0 (.var p) ⊔ .singleton 0 (.var q)]
    (.singleton 0 (lukConjT (.var p) (.var q)))
/-- Streamlined rule `∧_u`: premises `{1:p, 2:p}`, `{1:p, 1:q}`, `{1:q, 2:q}`. -/
noncomputable def lukRuleConjU (p q : P) : ThreeRuleSchema (logicLanguage .lukasiewicz) P :=
  mkThreeRule [ThreeSequent.singleton 1 (.var p) ⊔ .singleton 2 (.var p),
    .singleton 1 (.var p) ⊔ .singleton 1 (.var q), .singleton 1 (.var q) ⊔ .singleton 2 (.var q)]
    (.singleton 1 (lukConjT (.var p) (.var q)))
/-- Streamlined rule `∧_t`: premises `{2:p}`, `{2:q}`, conclusion `{2 : p ∧ q}`. -/
noncomputable def lukRuleConjT (p q : P) : ThreeRuleSchema (logicLanguage .lukasiewicz) P :=
  lukElemBinRule .conj hasConj_luk p q 2 2 2
/-- Streamlined rule `∨_f`: premises `{0:p}`, `{0:q}`, conclusion `{0 : p ∨ q}`. -/
noncomputable def lukRuleDisjF (p q : P) : ThreeRuleSchema (logicLanguage .lukasiewicz) P :=
  lukElemBinRule .disj hasDisj_luk p q 0 0 0
/-- Streamlined rule `∨_u`: premises `{0:p, 1:p}`, `{1:p, 1:q}`, `{0:q, 1:q}`. -/
noncomputable def lukRuleDisjU (p q : P) : ThreeRuleSchema (logicLanguage .lukasiewicz) P :=
  mkThreeRule [ThreeSequent.singleton 0 (.var p) ⊔ .singleton 1 (.var p),
    .singleton 1 (.var p) ⊔ .singleton 1 (.var q), .singleton 0 (.var q) ⊔ .singleton 1 (.var q)]
    (.singleton 1 (lukDisjT (.var p) (.var q)))
/-- Streamlined rule `∨_t`: premise `{2:p, 2:q}`, conclusion `{2 : p ∨ q}`. -/
noncomputable def lukRuleDisjT (p q : P) : ThreeRuleSchema (logicLanguage .lukasiewicz) P :=
  mkThreeRule [ThreeSequent.singleton 2 (.var p) ⊔ .singleton 2 (.var q)]
    (.singleton 2 (lukDisjT (.var p) (.var q)))
/-- Streamlined rule `→_f`: premises `{2:p}`, `{0:q}`, conclusion `{0 : p → q}`. -/
noncomputable def lukRuleImpF (p q : P) : ThreeRuleSchema (logicLanguage .lukasiewicz) P :=
  lukElemBinRule .imp hasImp_luk p q 2 0 0
/-- Streamlined rule `→_u`: premises `{0:q, 2:p}`, `{1:p, 1:q}`, conclusion `{1 : p → q}`. -/
noncomputable def lukRuleImpU (p q : P) : ThreeRuleSchema (logicLanguage .lukasiewicz) P :=
  mkThreeRule [ThreeSequent.singleton 0 (.var q) ⊔ .singleton 2 (.var p),
    .singleton 1 (.var p) ⊔ .singleton 1 (.var q)] (.singleton 1 (lukImpT (.var p) (.var q)))
/-- Streamlined rule `→_t`: premises `{0:p, 1:p, 2:q}`, `{0:p, 1:q, 2:q}`. -/
noncomputable def lukRuleImpT (p q : P) : ThreeRuleSchema (logicLanguage .lukasiewicz) P :=
  mkThreeRule [ThreeSequent.singleton 0 (.var p) ⊔ .singleton 1 (.var p) ⊔ .singleton 2 (.var q),
    .singleton 0 (.var p) ⊔ .singleton 1 (.var q) ⊔ .singleton 2 (.var q)]
    (.singleton 2 (lukImpT (.var p) (.var q)))

/-- The 12-rule streamlined 3-labelled calculus `sℓ.Ł3` for three-valued Łukasiewicz logic. -/
noncomputable def lukStreamlinedThreeCalculus (p q : P) :
    Set (ThreeRuleSchema (logicLanguage .lukasiewicz) P) :=
  { lukRuleNegT p, lukRuleNegU p, lukRuleNegF p, lukRuleConjF p q, lukRuleConjU p q,
    lukRuleConjT p q, lukRuleDisjF p q, lukRuleDisjU p q, lukRuleDisjT p q,
    lukRuleImpF p q, lukRuleImpU p q, lukRuleImpT p q }


/-- Definitional unfolding of `lukRuleNegT`. -/
theorem lukRuleNegT_def (p : P) : lukRuleNegT p =
    mkThreeRule [ThreeSequent.singleton 0 (.var p)] (.singleton 2 (lukNegT (.var p))) := by rfl

/-- Definitional unfolding of `lukRuleNegU`. -/
theorem lukRuleNegU_def (p : P) : lukRuleNegU p =
    mkThreeRule [ThreeSequent.singleton 1 (.var p)] (.singleton 1 (lukNegT (.var p))) := by rfl

/-- Definitional unfolding of `lukRuleNegF`. -/
theorem lukRuleNegF_def (p : P) : lukRuleNegF p =
    mkThreeRule [ThreeSequent.singleton 2 (.var p)] (.singleton 0 (lukNegT (.var p))) := by rfl

/-- Definitional unfolding of `lukElemBinRule`. -/
theorem lukElemBinRule_def (s : BinarySym) (hs : hasBinarySym .lukasiewicz s = true) (p q : P)
    (x y z : Fin 3) : lukElemBinRule s hs p q x y z =
    mkThreeRule [ThreeSequent.singleton x (.var p), .singleton y (.var q)]
      (.singleton z (mkBinaryTerm (tag := .lukasiewicz) s hs (.var p) (.var q))) := by rfl

/-- Definitional unfolding of `lukStreamlinedThreeCalculus`. -/
theorem lukStreamlinedThreeCalculus_def (p q : P) :
    lukStreamlinedThreeCalculus p q =
      { lukRuleNegT p, lukRuleNegU p, lukRuleNegF p, lukRuleConjF p q, lukRuleConjU p q,
        lukRuleConjT p q, lukRuleDisjF p q, lukRuleDisjU p q, lukRuleDisjT p q,
        lukRuleImpF p q, lukRuleImpU p q, lukRuleImpT p q } := by rfl

/-- Definitional unfolding of `lukRuleConjF`. -/
theorem lukRuleConjF_def (p q : P) : lukRuleConjF p q =
    mkThreeRule [ThreeSequent.singleton 0 (.var p) ⊔ .singleton 0 (.var q)]
      (.singleton 0 (lukConjT (.var p) (.var q))) := by rfl

/-- Definitional unfolding of `lukRuleConjU`. -/
theorem lukRuleConjU_def (p q : P) : lukRuleConjU p q =
    mkThreeRule [ThreeSequent.singleton 1 (.var p) ⊔ .singleton 2 (.var p),
      .singleton 1 (.var p) ⊔ .singleton 1 (.var q), .singleton 1 (.var q) ⊔ .singleton 2 (.var q)]
      (.singleton 1 (lukConjT (.var p) (.var q))) := by rfl

/-- Definitional unfolding of `lukRuleConjT`. -/
theorem lukRuleConjT_def (p q : P) :
    lukRuleConjT p q = lukElemBinRule .conj (by decide) p q 2 2 2 := by rfl

/-- Definitional unfolding of `lukRuleDisjF`. -/
theorem lukRuleDisjF_def (p q : P) :
    lukRuleDisjF p q = lukElemBinRule .disj (by decide) p q 0 0 0 := by rfl

/-- Definitional unfolding of `lukRuleDisjU`. -/
theorem lukRuleDisjU_def (p q : P) : lukRuleDisjU p q =
    mkThreeRule [ThreeSequent.singleton 0 (.var p) ⊔ .singleton 1 (.var p),
      .singleton 1 (.var p) ⊔ .singleton 1 (.var q), .singleton 0 (.var q) ⊔ .singleton 1 (.var q)]
      (.singleton 1 (lukDisjT (.var p) (.var q))) := by rfl

/-- Definitional unfolding of `lukRuleDisjT`. -/
theorem lukRuleDisjT_def (p q : P) : lukRuleDisjT p q =
    mkThreeRule [ThreeSequent.singleton 2 (.var p) ⊔ .singleton 2 (.var q)]
      (.singleton 2 (lukDisjT (.var p) (.var q))) := by rfl

/-- Definitional unfolding of `lukRuleImpF`. -/
theorem lukRuleImpF_def (p q : P) :
    lukRuleImpF p q = lukElemBinRule .imp (by decide) p q 2 0 0 := by rfl

/-- Definitional unfolding of `lukRuleImpU`. -/
theorem lukRuleImpU_def (p q : P) : lukRuleImpU p q =
    mkThreeRule [ThreeSequent.singleton 0 (.var q) ⊔ .singleton 2 (.var p),
      .singleton 1 (.var p) ⊔ .singleton 1 (.var q)]
      (.singleton 1 (lukImpT (.var p) (.var q))) := by rfl

/-- Definitional unfolding of `lukRuleImpT`. -/
theorem lukRuleImpT_def (p q : P) : lukRuleImpT p q =
    mkThreeRule [ThreeSequent.singleton 0 (.var p) ⊔ .singleton 1 (.var p) ⊔ .singleton 2 (.var q),
      .singleton 0 (.var p) ⊔ .singleton 1 (.var q) ⊔ .singleton 2 (.var q)]
      (.singleton 2 (lukImpT (.var p) (.var q))) := by rfl
end LukRuleDefinitions

section LukStreamliningProof

section LukBlockHelpers

variable {P : Type w} (s : BinarySym) (hs : hasBinarySym .lukasiewicz s = true) {p q : P}

private theorem mem_foldr_insert_iff {α : Type*} {x : α} {l : List α} :
    x ∈ l.foldr insert (∅ : Set α) ↔ x ∈ l := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

private def lukBinBlk (p q : P) (z : Fin 3) :
    Set (ThreeRuleSchema (logicLanguage .lukasiewicz) P) :=
  {r | ∃ x y : Fin 3, evalBinarySym .lukasiewicz s x y = z ∧ r = lukElemBinRule s hs p q x y z}

private theorem lukBinBlk_eq (p q : P) (z : Fin 3) (pairs : List (Fin 3 × Fin 3))
    (hpairs : ∀ x y : Fin 3, evalBinarySym .lukasiewicz s x y = z ↔ (x, y) ∈ pairs) :
    lukBinBlk s hs p q z =
      (pairs.map fun xy ↦ lukElemBinRule s hs p q xy.1 xy.2 z).foldr insert ∅ := by
  ext r; simp only [lukBinBlk, Set.mem_ofPred_eq, mem_foldr_insert_iff, List.mem_map, Prod.exists]
  exact ⟨fun ⟨x, y, he, hr⟩ ↦ ⟨x, y, (hpairs x y).mp he, hr.symm⟩,
    fun ⟨x, y, hm, hr⟩ ↦ ⟨x, y, (hpairs x y).mpr hm, hr.symm⟩⟩

private theorem lukElemBinRule_inj (hpq : p ≠ q) {z x₁ y₁ x₂ y₂ : Fin 3}
    (h : lukElemBinRule s hs p q x₁ y₁ z = lukElemBinRule s hs p q x₂ y₂ z) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hm (ν : Fin 3) (v : P) : ThreeSequent.singleton ν (.var v) ∈
      (lukElemBinRule s hs p q x₂ y₂ z).premises ↔ (ν = x₂ ∧ v = p) ∨ (ν = y₂ ∧ v = q) := by
    simp [lukElemBinRule, singleton_eq_singleton_iff]
  exact ⟨(((hm x₁ p).mp (by rw [← h]; simp [lukElemBinRule])).resolve_right fun c ↦ hpq c.2).1,
    (((hm y₁ q).mp (by rw [← h]; simp [lukElemBinRule])).resolve_left fun c ↦ hpq c.2.symm).1⟩

private theorem notMem_elem_foldr (hpq : p ≠ q) {x y z : Fin 3} {del : List (Fin 3 × Fin 3)}
    (hxy : (x, y) ∉ del) : lukElemBinRule s hs p q x y z ∉
      (del.map fun xy ↦ lukElemBinRule s hs p q xy.1 xy.2 z).foldr insert
        (∅ : Set (ThreeRuleSchema (logicLanguage .lukasiewicz) P)) := by
  simp only [mem_foldr_insert_iff, List.mem_map, Prod.exists]
  rintro ⟨a, b, hab, heq⟩; obtain ⟨rfl, rfl⟩ := lukElemBinRule_inj s hs hpq heq; exact hxy hab

private theorem rule_ne_elem_of_both_vars (hpq : p ≠ q) {x y z : Fin 3}
    {r : ThreeRuleSchema (logicLanguage .lukasiewicz) P}
    {W : ThreeSequent (logicLanguage .lukasiewicz) P} (hW : W ∈ r.premises)
    (hp : (Term.var p : (logicLanguage .lukasiewicz).Term P) ∈ W.allFormulas)
    (hq : (Term.var q : (logicLanguage .lukasiewicz).Term P) ∈ W.allFormulas) :
    r ≠ lukElemBinRule s hs p q x y z := fun heq ↦ by
  have hm := heq ▸ hW
  simp only [lukElemBinRule, mem_premises_mkThreeRule_iff, List.mem_cons, List.not_mem_nil,
    or_false] at hm
  rcases hm with rfl | rfl
  · simp [ThreeSequent.allFormulas_singleton, hpq.symm] at hq
  · simp [ThreeSequent.allFormulas_singleton, hpq] at hp

private theorem mem_merge2 {X Y : ThreeSequent (logicLanguage .lukasiewicz) P}
    {x₁ y₁ x₂ y₂ z : Fin 3}
    (hX : X = .singleton x₁ (.var p) ∨ X = .singleton y₁ (.var q))
    (hY : Y = .singleton x₂ (.var p) ∨ Y = .singleton y₂ (.var q)) :
    X ⊔ Y ∈ ((lukElemBinRule s hs p q x₁ y₁ z).mergePremises
      (lukElemBinRule s hs p q x₂ y₂ z)).premises :=
  ThreeRuleSchema.mem_premises_mergePremises_iff.mpr
    ⟨X, by rcases hX with rfl | rfl <;> simp [lukElemBinRule],
     Y, by rcases hY with rfl | rfl <;> simp [lukElemBinRule], rfl⟩

private theorem mem_merge3 {X Y Z W : ThreeSequent (logicLanguage .lukasiewicz) P}
    {x₁ y₁ x₂ y₂ x₃ y₃ z : Fin 3}
    (hX : X = .singleton x₁ (.var p) ∨ X = .singleton y₁ (.var q))
    (hY : Y = .singleton x₂ (.var p) ∨ Y = .singleton y₂ (.var q))
    (hZ : Z = .singleton x₃ (.var p) ∨ Z = .singleton y₃ (.var q)) (hW : W = X ⊔ Y ⊔ Z) :
    W ∈ (((lukElemBinRule s hs p q x₁ y₁ z).mergePremises
      (lukElemBinRule s hs p q x₂ y₂ z)).mergePremises
      (lukElemBinRule s hs p q x₃ y₃ z)).premises :=
  hW ▸ ThreeRuleSchema.mem_premises_mergePremises_iff.mpr
    ⟨X ⊔ Y, mem_merge2 s hs hX hY, Z, by rcases hZ with rfl | rfl <;> simp [lukElemBinRule], rfl⟩

private theorem streamline_merged_tail (hpq : p ≠ q) (z : Fin 3) (del : List (Fin 3 × Fin 3))
    (rM rTgt : ThreeRuleSchema (logicLanguage .lukasiewicz) P)
    {w₀ w : ThreeSequent (logicLanguage .lukasiewicz) P} (hw₀ : w₀ ∈ rM.premises)
    (hp₀ : (Term.var p : (logicLanguage .lukasiewicz).Term P) ∈ w₀.allFormulas)
    (hq₀ : (Term.var q : (logicLanguage .lukasiewicz).Term P) ∈ w₀.allFormulas)
    (hconc : rTgt.conclusion = rM.conclusion)
    (hc_eq : rTgt.conclusion = .singleton z (mkBinaryTerm s hs (.var p) (.var q)))
    (hsub : rTgt.premises ⊆ rM.premises) (hwt : w ∈ rM.premises) (hws : w ∉ rTgt.premises)
    (hval : rTgt.Valid) (hdel : ∀ xy ∈ del, ∀ W ∈ rTgt.premises,
      ∃ Y ∈ (lukElemBinRule s hs p q xy.1 xy.2 z).premises, Y ≤ W) :
    ThreeStreamlines (insert rM ((del.map fun xy ↦ lukElemBinRule s hs p q xy.1 xy.2 z).foldr
      insert (∅ : Set (ThreeRuleSchema (logicLanguage .lukasiewicz) P)))) {rTgt} := by
  refine stepP2_cons
    (by simp only [mem_foldr_insert_iff, List.mem_map, Prod.exists]
        rintro ⟨_, _, _, heq⟩; exact rule_ne_elem_of_both_vars s hs hpq hw₀ hp₀ hq₀ heq.symm)
    hconc (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hws (h ▸ hwt)⟩) hval
    (stepP1_foldr rTgt _ ?_)
  simp only [List.mem_map, Prod.exists]
  rintro _ ⟨a, b, hab, rfl⟩; exact ⟨hc_eq.symm, hdel (a, b) hab⟩

private theorem streamline_bin2 (hpq : p ≠ q) (x₁ y₁ x₂ y₂ z : Fin 3) (del : List (Fin 3 × Fin 3))
    (hpairs : ∀ a b : Fin 3, evalBinarySym .lukasiewicz s a b = z ↔
      (a, b) ∈ (x₁, y₁) :: (x₂, y₂) :: del)
    (hr₁d : (x₁, y₁) ∉ del) (hr₂d : (x₂, y₂) ∉ del)
    (rTgt : ThreeRuleSchema (logicLanguage .lukasiewicz) P)
    (hconc : rTgt.conclusion = (lukElemBinRule s hs p q x₁ y₁ z).conclusion)
    (hsub : rTgt.premises ⊆ ((lukElemBinRule s hs p q x₁ y₁ z).mergePremises
      (lukElemBinRule s hs p q x₂ y₂ z)).premises)
    {w : ThreeSequent (logicLanguage .lukasiewicz) P}
    (hwt : w ∈ ((lukElemBinRule s hs p q x₁ y₁ z).mergePremises
      (lukElemBinRule s hs p q x₂ y₂ z)).premises)
    (hws : w ∉ rTgt.premises) (hval : rTgt.Valid)
    (hdel : ∀ xy ∈ del, ∀ W ∈ rTgt.premises,
      ∃ Y ∈ (lukElemBinRule s hs p q xy.1 xy.2 z).premises, Y ≤ W) :
    ThreeStreamlines (lukBinBlk s hs p q z) {rTgt} :=
  (lukBinBlk_eq s hs p q z _ hpairs).symm ▸
    stepP3_cons (notMem_elem_foldr s hs hpq hr₁d) (notMem_elem_foldr s hs hpq hr₂d) rfl
      (streamline_merged_tail s hs hpq z del _ rTgt (mem_merge2 s hs (.inl rfl) (.inr rfl))
        (by simp) (by simp) hconc hconc hsub hwt hws hval hdel)

private theorem streamline_bin3 (hpq : p ≠ q) (x₁ y₁ x₂ y₂ x₃ y₃ z : Fin 3)
    (del : List (Fin 3 × Fin 3))
    (hpairs : ∀ a b : Fin 3, evalBinarySym .lukasiewicz s a b = z ↔
      (a, b) ∈ (x₁, y₁) :: (x₂, y₂) :: (x₃, y₃) :: del)
    (h13 : (x₁, y₁) ≠ (x₃, y₃)) (h23 : (x₂, y₂) ≠ (x₃, y₃))
    (hr₁d : (x₁, y₁) ∉ del) (hr₂d : (x₂, y₂) ∉ del) (hr₃d : (x₃, y₃) ∉ del)
    (rTgt : ThreeRuleSchema (logicLanguage .lukasiewicz) P)
    (hconc : rTgt.conclusion = (lukElemBinRule s hs p q x₁ y₁ z).conclusion)
    (hsub : rTgt.premises ⊆ (((lukElemBinRule s hs p q x₁ y₁ z).mergePremises
      (lukElemBinRule s hs p q x₂ y₂ z)).mergePremises
      (lukElemBinRule s hs p q x₃ y₃ z)).premises)
    {w : ThreeSequent (logicLanguage .lukasiewicz) P}
    (hwt : w ∈ (((lukElemBinRule s hs p q x₁ y₁ z).mergePremises
      (lukElemBinRule s hs p q x₂ y₂ z)).mergePremises
      (lukElemBinRule s hs p q x₃ y₃ z)).premises)
    (hws : w ∉ rTgt.premises) (hval : rTgt.Valid)
    (hdel : ∀ xy ∈ del, ∀ W ∈ rTgt.premises,
      ∃ Y ∈ (lukElemBinRule s hs p q xy.1 xy.2 z).premises, Y ≤ W) :
    ThreeStreamlines (lukBinBlk s hs p q z) {rTgt} := by
  rw [lukBinBlk_eq s hs p q z _ hpairs]
  refine stepP3_cons
    (by rintro (h | h); · obtain ⟨rfl, rfl⟩ := lukElemBinRule_inj s hs hpq h; exact h13 rfl
        exact notMem_elem_foldr s hs hpq hr₁d h)
    (by rintro (h | h); · obtain ⟨rfl, rfl⟩ := lukElemBinRule_inj s hs hpq h; exact h23 rfl
        exact notMem_elem_foldr s hs hpq hr₂d h) rfl ?_
  exact stepP3_cons
    (by simp only [mem_foldr_insert_iff, List.mem_map, Prod.exists]
        rintro ⟨_, _, _, heq⟩
        exact rule_ne_elem_of_both_vars s hs hpq (mem_merge2 s hs (.inl rfl) (.inr rfl))
          (by simp) (by simp) heq.symm)
    (notMem_elem_foldr s hs hpq hr₃d) rfl
    (streamline_merged_tail s hs hpq z del _ rTgt (mem_merge3 s hs (.inl rfl) (.inr rfl)
      (.inl rfl) rfl) (ThreeSequent.mem_allFormulas_iff.mpr ⟨x₃, by simp⟩)
      (ThreeSequent.mem_allFormulas_iff.mpr ⟨y₂, by simp⟩) hconc hconc hsub hwt hws hval hdel)

private theorem streamline_luk_sng (x y z : Fin 3)
    (hpairs : ∀ a b : Fin 3, evalBinarySym .lukasiewicz s a b = z ↔ (a, b) ∈ [(x, y)]) :
    ThreeStreamlines (lukBinBlk s hs p q z) {lukElemBinRule s hs p q x y z} := by
  rw [lukBinBlk_eq s hs p q z [(x, y)] hpairs, List.map_singleton, List.foldr_cons,
    List.foldr_nil]
  have h1 : insert (lukElemBinRule s hs p q x y z) (∅ : Set _) =
      {lukElemBinRule s hs p q x y z} := by ext; simp
  exact h1 ▸ .refl _

private theorem streamline_luk_abs (hpq : p ≠ q) (a c : Fin 3) (ha1 : a ≠ 1)
    (hpairs : ∀ x y : Fin 3, evalBinarySym .lukasiewicz s x y = a ↔
      (x, y) ∈ [(a, 1), (1, a), (a, a), (a, c), (c, a)])
    (hd1 : (a, 1) ∉ [(a, a), (a, c), (c, a)]) (hd2 : (1, a) ∉ [(a, a), (a, c), (c, a)])
    (hev : ∀ x y : Fin 3, x = a ∨ y = a → evalBinarySym .lukasiewicz s x y = a) :
    ThreeStreamlines (lukBinBlk s hs p q a)
      {mkThreeRule [ThreeSequent.singleton a (.var p) ⊔ .singleton a (.var q)]
        (.singleton a (mkBinaryTerm s hs (.var p) (.var q)))} :=
  streamline_bin2 s hs hpq a 1 1 a a [(a, a), (a, c), (c, a)] hpairs hd1 hd2 _ rfl
    (fun W hW ↦ by
      simp only [mem_premises_mkThreeRule_iff, List.mem_singleton] at hW
      exact hW ▸ mem_merge2 s hs (.inl rfl) (.inr rfl))
    (mem_merge2 s hs (.inl rfl) (.inl rfl))
    (fun hm ↦ false_of_seq_eq (by simpa using hm) 1 (.var p) (by simp) (by simp [ha1.symm]))
    (mkThreeRule_valid fun v hp ↦ by
      simp only [List.mem_singleton, forall_eq, ThreeSequent.satisfies_sup_iff,
        ThreeSequent.satisfies_singleton_iff, realize_mkBinaryTerm, Term.realize_var] at hp ⊢
      exact hev (v p) (v q) hp)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, mem_premises_mkThreeRule_iff,
          forall_eq]
        rintro _ (rfl | rfl | rfl)
        exacts [⟨_, by simp [lukElemBinRule], le_sup_left⟩,
          ⟨_, by simp [lukElemBinRule], le_sup_left⟩,
          ⟨_, by simp [lukElemBinRule], le_sup_right⟩])

private theorem streamline_luk_mid (hpq : p ≠ q) (e : Fin 3) (he : e ≠ 1)
    (hpairs : ∀ x y : Fin 3, evalBinarySym .lukasiewicz s x y = 1 ↔
      (x, y) ∈ [(1, 1), (1, e), (e, 1)])
    (hev : ∀ x y : Fin 3, (x = 1 ∨ x = e) ∧ (x = 1 ∨ y = 1) ∧ (y = 1 ∨ y = e) →
      evalBinarySym .lukasiewicz s x y = 1) :
    ThreeStreamlines (lukBinBlk s hs p q 1)
      {mkThreeRule [ThreeSequent.singleton 1 (.var p) ⊔ .singleton e (.var p),
        .singleton 1 (.var p) ⊔ .singleton 1 (.var q),
        .singleton 1 (.var q) ⊔ .singleton e (.var q)]
        (.singleton 1 (mkBinaryTerm s hs (.var p) (.var q)))} :=
  streamline_bin3 s hs hpq 1 1 1 e e 1 1 [] hpairs
    (fun h ↦ he (Prod.mk.inj h).1.symm) (fun h ↦ he (Prod.mk.inj h).1.symm)
    (by simp) (by simp) (by simp) _ rfl
    (fun W hW ↦ by
      simp only [mem_premises_mkThreeRule_iff, List.mem_cons, List.not_mem_nil, or_false] at hW
      rcases hW with rfl | rfl | rfl
      · exact mem_merge3 s hs (.inl rfl) (.inl rfl) (.inl rfl) (by simp)
      · exact mem_merge3 s hs (.inl rfl) (.inl rfl) (.inr rfl) (by simp)
      · exact mem_merge3 s hs (.inr rfl) (.inr rfl) (.inr rfl)
          (ThreeSequent.ext_mem_iff.mpr fun ν φ ↦ by
            simp only [ThreeSequent.mem_comp_sup_iff]; tauto))
    (mem_merge3 s hs (.inr rfl) (.inr rfl) (.inl rfl) rfl)
    (fun hm ↦ by
      simp only [mem_premises_mkThreeRule_iff, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm | hm
      · exact false_of_seq_eq hm e (.var q) (by simp) (by simp [hpq.symm, he])
      · exact false_of_seq_eq hm e (.var p) (by simp) (by simp [he])
      · exact false_of_seq_eq hm e (.var p) (by simp) (by simp [hpq, he]))
    (mkThreeRule_valid fun v hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        ThreeSequent.satisfies_sup_iff, ThreeSequent.satisfies_singleton_iff,
        realize_mkBinaryTerm, Term.realize_var] at hp ⊢
      exact hev (v p) (v q) hp) (by simp)

end LukBlockHelpers

/-- The 12-rule calculus `lukStreamlinedThreeCalculus p q` (`sℓ.Ł3`) is obtained from the
generated calculus `baazCalculus (logicLanguage .lukasiewicz) P` (`ℓ.Ł3`) via the 3-labelled
streamlining steps `(P1)`–`(P3)`. -/
theorem lukStreamlinedThreeCalculus_streamlines {P : Type w} [Infinite P] :
    let p := Infinite.natEmbedding P 0; let q := Infinite.natEmbedding P 1
    ThreeStreamlines (baazCalculus (logicLanguage .lukasiewicz) P)
      (lukStreamlinedThreeCalculus p q) := by
  intro p q
  have hpq : p ≠ q := fun h ↦ by simpa using (Infinite.natEmbedding P).injective h
  let blkFmla : Fin 4 → (logicLanguage .lukasiewicz).Term P
    | 0 => lukNegT (.var p) | 1 => lukConjT (.var p) (.var q)
    | 2 => lukDisjT (.var p) (.var q) | 3 => lukImpT (.var p) (.var q)
  let src : Fin 4 × Fin 3 → Set (ThreeRuleSchema (logicLanguage .lukasiewicz) P)
    | (0, 0) => {lukRuleNegF p} | (0, 1) => {lukRuleNegU p} | (0, 2) => {lukRuleNegT p}
    | (1, z) => lukBinBlk .conj hasConj_luk p q z | (2, z) => lukBinBlk .disj hasDisj_luk p q z
    | (3, z) => lukBinBlk .imp hasImp_luk p q z
  let dst : Fin 4 × Fin 3 → ThreeRuleSchema (logicLanguage .lukasiewicz) P
    | (0, 0) => lukRuleNegF p | (0, 1) => lukRuleNegU p | (0, 2) => lukRuleNegT p
    | (1, 0) => lukRuleConjF p q | (1, 1) => lukRuleConjU p q | (1, 2) => lukRuleConjT p q
    | (2, 0) => lukRuleDisjF p q | (2, 1) => lukRuleDisjU p q | (2, 2) => lukRuleDisjT p q
    | (3, 0) => lukRuleImpF p q | (3, 1) => lukRuleImpU p q | (3, 2) => lukRuleImpT p q
  let conc (idx : Fin 4 × Fin 3) := ThreeSequent.singleton idx.2 (blkFmla idx.1)
  have hsrc_eq : (⋃ idx ∈ (Finset.univ : Finset (Fin 4 × Fin 3)), src idx) =
      baazCalculus (logicLanguage .lukasiewicz) P := by
    have hbin (s) (hs : hasBinarySym .lukasiewicz s = true) (z) {r}
        (hr : r ∈ lukBinBlk s hs p q z) :
        ∃ (kc : Σ k, (logicLanguage .lukasiewicz).Functions k) (νs : Fin kc.1 → Fin 3),
          r = baazLogicalRule (Infinite.natEmbedding P) kc.2 νs (Structure.funMap kc.2 νs) := by
      rcases hr with ⟨x, y, he, rfl⟩
      exact ⟨⟨2, ⟨s, hs⟩⟩, ![x, y], (congrArg (lukElemBinRule s hs p q x y) he.symm).trans
        (baazLogicalRule_luk_bin_eq s hs ![x, y] _).symm⟩
    ext r; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Prod.exists,
      mem_baazCalculus_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, z, h⟩; fin_cases c
      · fin_cases z <;> (rw [Set.mem_singleton_iff.mp h]; first
          | exact ⟨⟨1, ⟨.neg, hasNeg_luk⟩⟩, ![2],
              (baazLogicalRule_luk_neg_eq hasNeg_luk ![2]).symm⟩
          | exact ⟨⟨1, ⟨.neg, hasNeg_luk⟩⟩, ![1],
              (baazLogicalRule_luk_neg_eq hasNeg_luk ![1]).symm⟩
          | exact ⟨⟨1, ⟨.neg, hasNeg_luk⟩⟩, ![0],
              (baazLogicalRule_luk_neg_eq hasNeg_luk ![0]).symm⟩)
      · exact hbin .conj hasConj_luk z h
      · exact hbin .disj hasDisj_luk z h
      · exact hbin .imp hasImp_luk z h
    · rintro ⟨kc, νs, rfl⟩
      rcases kc with ⟨k, f⟩
      dsimp only at νs ⊢
      match k, f, νs with
      | 0, f, _ => exact nomatch f
      | 1, f, νs =>
        rw [funMap_unary]
        rcases f with ⟨_ | _, hs⟩
        · rw [show evalUnarySym .lukasiewicz .neg (νs 0) = lukNeg (νs 0) from rfl,
            baazLogicalRule_luk_neg_eq hs νs]
          generalize νs 0 = x; fin_cases x; exacts [⟨0, 2, rfl⟩, ⟨0, 1, rfl⟩, ⟨0, 0, rfl⟩]
        · cases hs
      | 2, f, νs =>
        rw [funMap_binary]
        rcases f with ⟨s, hs⟩
        rw [baazLogicalRule_luk_bin_eq s hs νs]
        cases s with
        | bullet => cases hs
        | conj => exact ⟨1, _, νs 0, νs 1, rfl, rfl⟩
        | disj => exact ⟨2, _, νs 0, νs 1, rfl, rfl⟩
        | imp => exact ⟨3, _, νs 0, νs 1, rfl, rfl⟩
      | _ + 3, f, _ => exact nomatch f
  have hdst_eq : (⋃ idx ∈ (Finset.univ : Finset (Fin 4 × Fin 3)), ({dst idx} : Set _)) =
      lukStreamlinedThreeCalculus p q := by
    ext r; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_singleton_iff,
      Prod.exists, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, dst,
      lukStreamlinedThreeCalculus, Set.mem_insert_iff]; tauto
  have hdisjU_eq : mkThreeRule [ThreeSequent.singleton 1 (.var p) ⊔ .singleton 0 (.var p),
      .singleton 1 (.var p) ⊔ .singleton 1 (.var q),
      .singleton 1 (.var q) ⊔ .singleton 0 (.var q)]
      (.singleton 1 (lukDisjT (.var p) (.var q))) = lukRuleDisjU p q :=
    ThreeRuleSchema.ext (Finset.ext fun W ↦ by
      simp only [lukRuleDisjU, mem_premises_mkThreeRule_iff, List.mem_cons, List.not_mem_nil,
        or_false]
      rw [sup_comm (ThreeSequent.singleton 1 _) (.singleton 0 _),
        sup_comm (ThreeSequent.singleton 1 _) (.singleton 0 _)]) rfl
  rw [← hsrc_eq, ← hdst_eq]
  refine streamlines_biUnion Finset.univ src (fun i ↦ {dst i}) conc (fun ⟨c₁, z₁⟩ ⟨c₂, z₂⟩ h ↦ ?_)
    fun ⟨c, z⟩ _ ↦ ?_
  · obtain ⟨rfl, hf⟩ := singleton_eq_singleton_iff.mp h; refine Prod.ext ?_ rfl
    fin_cases c₁ <;> fin_cases c₂ <;> dsimp only [blkFmla] at hf ⊢ <;> cases hf
  · fin_cases c <;> fin_cases z <;> dsimp only [src, dst, conc, blkFmla]
    · exact ⟨.refl _, fun _ h ↦ by rw [Set.mem_singleton_iff.mp h]; rfl⟩
    · exact ⟨.refl _, fun _ h ↦ by rw [Set.mem_singleton_iff.mp h]; rfl⟩
    · exact ⟨.refl _, fun _ h ↦ by rw [Set.mem_singleton_iff.mp h]; rfl⟩
    · exact ⟨streamline_luk_abs .conj hasConj_luk hpq 0 2 (by decide) (by decide) (by decide)
        (by decide) (by decide), by rintro _ ⟨_, _, _, rfl⟩; rfl⟩
    · exact ⟨streamline_luk_mid .conj hasConj_luk hpq 2 (by decide) (by decide) (by decide),
        by rintro _ ⟨_, _, _, rfl⟩; rfl⟩
    · exact ⟨streamline_luk_sng .conj hasConj_luk 2 2 _ (by decide),
        by rintro _ ⟨_, _, _, rfl⟩; rfl⟩
    · exact ⟨streamline_luk_sng .disj hasDisj_luk 0 0 _ (by decide),
        by rintro _ ⟨_, _, _, rfl⟩; rfl⟩
    · exact ⟨hdisjU_eq ▸ streamline_luk_mid .disj hasDisj_luk hpq 0 (by decide) (by decide)
        (by decide), by rintro _ ⟨_, _, _, rfl⟩; rfl⟩
    · exact ⟨streamline_luk_abs .disj hasDisj_luk hpq 2 0 (by decide) (by decide) (by decide)
        (by decide) (by decide), by rintro _ ⟨_, _, _, rfl⟩; rfl⟩
    · exact ⟨streamline_luk_sng .imp hasImp_luk 2 0 _ (by decide),
        by rintro _ ⟨_, _, _, rfl⟩; rfl⟩
    · exact ⟨streamline_bin2 .imp hasImp_luk hpq 1 0 2 1 1 [] (by decide) (by decide) (by decide)
        (lukRuleImpU p q) rfl
        (fun W hW ↦ by
          simp only [lukRuleImpU, mem_premises_mkThreeRule_iff, List.mem_cons, List.not_mem_nil,
            or_false] at hW
          rcases hW with rfl | rfl
          exacts [mem_merge2 .imp hasImp_luk (.inr rfl) (.inl rfl),
            mem_merge2 .imp hasImp_luk (.inl rfl) (.inr rfl)])
        (mem_merge2 .imp hasImp_luk (.inl rfl) (.inl rfl))
        (fun hm ↦ by
          simp only [lukRuleImpU, mem_premises_mkThreeRule_iff, List.mem_cons, List.not_mem_nil,
            or_false] at hm
          exact hm.elim (fun e ↦ false_of_seq_eq e.symm 0 (.var q) (by simp) (by simp))
            fun e ↦ false_of_seq_eq e 2 (.var p) (by simp) (by simp))
        (mkThreeRule_valid fun v hp ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
            ThreeSequent.satisfies_sup_iff, ThreeSequent.satisfies_singleton_iff,
            realize_mkBinaryTerm, Term.realize_var] at hp ⊢
          exact (by decide : ∀ a b : Fin 3, (b = 0 ∨ a = 2) ∧ (a = 1 ∨ b = 1) →
            evalBinarySym .lukasiewicz .imp a b = 1) (v p) (v q) hp) (by simp),
        by rintro _ ⟨_, _, _, rfl⟩; rfl⟩
    · exact ⟨streamline_bin3 .imp hasImp_luk hpq 0 0 1 1 2 2 2 [(0, 1), (0, 2), (1, 2)]
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (lukRuleImpT p q) rfl
        (fun W hW ↦ by
          simp only [lukRuleImpT, mem_premises_mkThreeRule_iff, List.mem_cons, List.not_mem_nil,
            or_false] at hW
          rcases hW with rfl | rfl
          exacts [mem_merge3 .imp hasImp_luk (.inl rfl) (.inl rfl) (.inr rfl) rfl,
            mem_merge3 .imp hasImp_luk (.inl rfl) (.inr rfl) (.inr rfl) rfl])
        (mem_merge3 .imp hasImp_luk (.inr rfl) (.inl rfl) (.inl rfl) rfl)
        (fun hm ↦ by
          simp only [lukRuleImpT, mem_premises_mkThreeRule_iff, List.mem_cons, List.not_mem_nil,
            or_false] at hm
          exact hm.elim (fun e ↦ false_of_seq_eq e 0 (.var q) (by simp) (by simp [hpq.symm]))
            fun e ↦ false_of_seq_eq e 0 (.var q) (by simp) (by simp [hpq.symm]))
        (mkThreeRule_valid fun v hp ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
            ThreeSequent.satisfies_sup_iff, ThreeSequent.satisfies_singleton_iff,
            realize_mkBinaryTerm, Term.realize_var] at hp ⊢
          exact (by decide : ∀ a b : Fin 3, ((a = 0 ∨ a = 1) ∨ b = 2) ∧
            ((a = 0 ∨ b = 1) ∨ b = 2) → evalBinarySym .lukasiewicz .imp a b = 2) (v p) (v q) hp)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl | rfl) W hW <;> (
              simp only [lukRuleImpT, mem_premises_mkThreeRule_iff, List.mem_cons,
                List.not_mem_nil, or_false] at hW
              rcases hW with rfl | rfl)
            exacts [⟨_, by simp [lukElemBinRule], le_sup_left.trans le_sup_left⟩,
              ⟨_, by simp [lukElemBinRule], le_sup_left.trans le_sup_left⟩,
              ⟨_, by simp [lukElemBinRule], le_sup_left.trans le_sup_left⟩,
              ⟨_, by simp [lukElemBinRule], le_sup_left.trans le_sup_left⟩,
              ⟨_, by simp [lukElemBinRule], le_sup_right⟩,
              ⟨_, by simp [lukElemBinRule], le_sup_right⟩]),
        by rintro _ ⟨_, _, _, rfl⟩; rfl⟩

/-- The streamlined 12-rule calculus `lukStreamlinedThreeCalculus p q` (`sℓ.Ł3`) is valid,
axiomatizes `logicMatrix .lukasiewicz`, and admits cut-elimination. -/
theorem lukStreamlinedThreeCalculus_axiomatizes_and_cutFree {P : Type w} [Infinite P] :
    let p := Infinite.natEmbedding P 0; let q := Infinite.natEmbedding P 1
    (∀ r ∈ lukStreamlinedThreeCalculus p q, r.Valid) ∧
      threeLabelledConseq (lukStreamlinedThreeCalculus p q) desOne =
        (logicMatrix .lukasiewicz).setSetRel P ∧
      ∀ X : ThreeSequent (logicLanguage .lukasiewicz) P,
        ThreeProvableUnbounded (lukStreamlinedThreeCalculus p q) true X ↔
          ThreeProvableUnbounded (lukStreamlinedThreeCalculus p q) false X := by
  intro p q; have hs := lukStreamlinedThreeCalculus_streamlines (P := P)
  have hcomp : ∀ X : ThreeSequent (logicLanguage .lukasiewicz) P,
      X.Valid → ThreeProvableUnbounded (baazCalculus (logicLanguage .lukasiewicz) P) true X :=
    fun X hX ↦ (baazCalculus_provable_iff_valid true X).mpr hX
  obtain ⟨_, hax, hcf⟩ := threeLabelledStreamlining_proposition hs baazCalculus_valid
  refine ⟨hs.valid baazCalculus_valid, ?_,
    (hcf hcomp).2 fun X hX ↦ ((baazCalculus_cut_admissible X).mp hX).monoBound (Set.subset_univ _)⟩
  simpa only [logicMatrix_designated, logicDesignated_lukasiewicz] using
    hax (logicMatrix .lukasiewicz) (baazCalculus_axiomatizes (logicMatrix .lukasiewicz))

end LukStreamliningProof

end LukasiewiczCalculi

/-! ### Explicit Cut-Free Subformula-Analytic Derivation in `sℓ.Ł3` -/

section ExampleDerivation

private noncomputable def applyRule2 {P : Type w}
    {G : Set (ThreeRuleSchema (logicLanguage .lukasiewicz) P)}
    {S : Set ((logicLanguage .lukasiewicz).Term P)}
    {P₁ P₂ : ThreeSequent (logicLanguage .lukasiewicz) P} {ν : Fin 3}
    {C₀ : (logicLanguage .lukasiewicz).Term P}
    (hr : mkThreeRule [P₁, P₂] (ThreeSequent.singleton ν C₀) ∈ G)
    (ctx Y₁ Y₂ Y : ThreeSequent (logicLanguage .lukasiewicz) P)
    (σ : P → (logicLanguage .lukasiewicz).Term P) (hcS : C₀.subst σ ∈ S)
    (hS₁ : (↑Y₁.allFormulas : Set _) ⊆ S) (hS₂ : (↑Y₂.allFormulas : Set _) ⊆ S)
    (he₁ : Y₁ = ctx ⊔ P₁.mapSubst σ) (he₂ : Y₂ = ctx ⊔ P₂.mapSubst σ)
    (heY : ctx ⊔ ThreeSequent.singleton ν (C₀.subst σ) = Y)
    (d₁ : ThreeDeriv G false S Y₁) (d₂ : ThreeDeriv G false S Y₂) :
    ThreeDeriv G false S Y := by
  have hce : (mkThreeRule [P₁, P₂] (ThreeSequent.singleton ν C₀)).conclusion.mapSubst σ =
      ThreeSequent.singleton ν (C₀.subst σ) := by
    rw [conclusion_mkThreeRule, ThreeSequent.mapSubst_singleton]
  have hpS₁ : (↑(P₁.mapSubst σ).allFormulas : Set _) ⊆ S :=
    (Finset.coe_subset.mpr (ThreeSequent.allFormulas_mono (he₁ ▸ le_sup_right))).trans hS₁
  have hpS₂ : (↑(P₂.mapSubst σ).allFormulas : Set _) ⊆ S :=
    (Finset.coe_subset.mpr (ThreeSequent.allFormulas_mono (he₂ ▸ le_sup_right))).trans hS₂
  refine heY ▸ hce ▸ ThreeDeriv.rule (ctx := ctx) _ σ hr
    (by rw [hce, ThreeSequent.allFormulas_singleton, Finset.coe_singleton]
        exact Set.singleton_subset_iff.mpr hcS)
    (fun W hW ↦ by
      simp only [mem_premises_mkThreeRule_iff, List.mem_cons, List.not_mem_nil, or_false] at hW
      exact hW.elim (· ▸ hpS₁) (· ▸ hpS₂))
    fun W hW ↦ Classical.choice (by
      simp only [mem_premises_mkThreeRule_iff, List.mem_cons, List.not_mem_nil, or_false] at hW
      exact hW.elim (fun e ↦ ⟨e ▸ he₁ ▸ d₁⟩) fun e ↦ ⟨e ▸ he₂ ▸ d₂⟩)

private theorem impT_eqs {P : Type w} [DecidableEq ((logicLanguage .lukasiewicz).Term P)]
    {p₀ q₀ : P} {σ : P → (logicLanguage .lukasiewicz).Term P}
    {A B C : (logicLanguage .lukasiewicz).Term P}
    (hp : (Term.var p₀).subst σ = A) (hq : (Term.var q₀).subst σ = B)
    (hc : (lukImpT (.var p₀) (.var q₀)).subst σ = C)
    (X₀ X₁ X₂ : Finset ((logicLanguage .lukasiewicz).Term P)) :
    ThreeSequent.triple (X₀ ∪ {A}) (X₁ ∪ {A}) (X₂ ∪ {B}) = .triple X₀ X₁ X₂ ⊔
      (ThreeSequent.singleton 0 (.var p₀) ⊔ .singleton 1 (.var p₀) ⊔
        .singleton 2 (.var q₀)).mapSubst σ ∧
    ThreeSequent.triple (X₀ ∪ {A}) (X₁ ∪ {B}) (X₂ ∪ {B}) = .triple X₀ X₁ X₂ ⊔
      (ThreeSequent.singleton 0 (.var p₀) ⊔ .singleton 1 (.var q₀) ⊔
        .singleton 2 (.var q₀)).mapSubst σ ∧
    ThreeSequent.triple X₀ X₁ X₂ ⊔ .singleton 2 ((lukImpT (.var p₀) (.var q₀)).subst σ) =
      .triple X₀ X₁ (X₂ ∪ {C}) := by
  have hp' : σ p₀ = A := hp
  have hq' : σ q₀ = B := hq
  refine ⟨?_, ?_, ?_⟩
  · ext ν ξ; fin_cases ν <;> simp [hp', hq', or_comm]
  · ext ν ξ; fin_cases ν <;> simp [hp', hq', or_comm]
  · ext ν ξ; fin_cases ν <;> simp [hc, or_comm]

private theorem impU_eqs {P : Type w} [DecidableEq ((logicLanguage .lukasiewicz).Term P)]
    {p₀ q₀ : P} {σ : P → (logicLanguage .lukasiewicz).Term P}
    {A B C : (logicLanguage .lukasiewicz).Term P}
    (hp : (Term.var p₀).subst σ = A) (hq : (Term.var q₀).subst σ = B)
    (hc : (lukImpT (.var p₀) (.var q₀)).subst σ = C)
    (X₀ X₁ X₂ : Finset ((logicLanguage .lukasiewicz).Term P)) :
    ThreeSequent.triple (X₀ ∪ {B}) X₁ (X₂ ∪ {A}) = .triple X₀ X₁ X₂ ⊔
      (ThreeSequent.singleton 0 (.var q₀) ⊔ .singleton 2 (.var p₀)).mapSubst σ ∧
    ThreeSequent.triple X₀ (X₁ ∪ ({A} ∪ {B})) X₂ = .triple X₀ X₁ X₂ ⊔
      (ThreeSequent.singleton 1 (.var p₀) ⊔ .singleton 1 (.var q₀)).mapSubst σ ∧
    ThreeSequent.triple X₀ X₁ X₂ ⊔ .singleton 1 ((lukImpT (.var p₀) (.var q₀)).subst σ) =
      .triple X₀ (X₁ ∪ {C}) X₂ := by
  have hp' : σ p₀ = A := hp
  have hq' : σ q₀ = B := hq
  refine ⟨?_, ?_, ?_⟩
  · ext ν ξ; fin_cases ν <;> simp [hp', hq', or_comm]
  · ext ν ξ; fin_cases ν <;> simp [hp', hq', or_comm, or_assoc]
  · ext ν ξ; fin_cases ν <;> simp [hc, or_comm]

/-- Explicit cut-free subformula-analytic derivation of `∅ | ∅ | φ → (ψ → φ)` in the streamlined
12-rule Łukasiewicz calculus `lukStreamlinedThreeCalculus p₀ q₀` (`sℓ.Ł3`, `p₀ ≠ q₀`). -/
theorem lukStreamlined_example_tautology {P : Type w} {p₀ q₀ : P} (hpq : p₀ ≠ q₀)
    (φ ψ : (logicLanguage .lukasiewicz).Term P) :
    ThreeProvable (lukStreamlinedThreeCalculus p₀ q₀) false
      (Term.setSubtermClosure {lukImpT φ (lukImpT ψ φ)})
      (ThreeSequent.triple ∅ ∅ {lukImpT φ (lukImpT ψ φ)}) := by
  classical
  let θ := lukImpT ψ φ; let χ := lukImpT φ θ
  let S := Term.setSubtermClosure ({χ} : Set ((logicLanguage .lukasiewicz).Term P))
  have hχS : χ ∈ S := Term.subset_setSubtermClosure _ (Set.mem_singleton χ)
  have hφS : φ ∈ S := Term.isSubterm_mem_setSubtermClosure
    ((Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨0, Term.isSubterm_refl φ⟩)) hχS
  have hθS : θ ∈ S := Term.isSubterm_mem_setSubtermClosure
    ((Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨1, Term.isSubterm_refl θ⟩)) hχS
  have hψS : ψ ∈ S := Term.isSubterm_mem_setSubtermClosure
    ((Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨0, Term.isSubterm_refl ψ⟩)) hθS
  have eSub : (↑(∅ : Finset ((logicLanguage .lukasiewicz).Term P)) : Set _) ⊆ S := by simp
  have sφ : (↑({φ} : Finset _) : Set _) ⊆ S := by simp [hφS]
  have sψ : (↑({ψ} : Finset _) : Set _) ⊆ S := by simp [hψS]
  have sθ : (↑({θ} : Finset _) : Set _) ⊆ S := by simp [hθS]
  have uSub {X Y : Finset ((logicLanguage .lukasiewicz).Term P)} (hX : ↑X ⊆ S) (hY : ↑Y ⊆ S) :
      (↑(X ∪ Y) : Set _) ⊆ S := by rw [Finset.coe_union]; exact Set.union_subset hX hY
  have triSub {X₀ X₁ X₂ : Finset ((logicLanguage .lukasiewicz).Term P)}
      (h₀ : ↑X₀ ⊆ S) (h₁ : ↑X₁ ⊆ S) (h₂ : ↑X₂ ⊆ S) :
      (↑(ThreeSequent.triple X₀ X₁ X₂).allFormulas : Set _) ⊆ S := fun ξ hξ ↦ by
    rcases ThreeSequent.mem_allFormulas_iff.mp (Finset.mem_coe.mp hξ) with ⟨ν, hν⟩
    fin_cases ν; exacts [h₀ hν, h₁ hν, h₂ hν]
  have wkId {η} (hη : η ∈ S) {X₀ X₁ X₂ : Finset ((logicLanguage .lukasiewicz).Term P)}
      (hm : η ∈ X₀ ∧ η ∈ X₁ ∧ η ∈ X₂) (h₀ : ↑X₀ ⊆ S) (h₁ : ↑X₁ ⊆ S) (h₂ : ↑X₂ ⊆ S) :
      ThreeDeriv (lukStreamlinedThreeCalculus p₀ q₀) false S (.triple X₀ X₁ X₂) :=
    ThreeDeriv.weakenSequent
      (fun ν _ h ↦ (Finset.mem_singleton.mp (ThreeSequent.comp_idSeq _ ν ▸ h)) ▸ by
        fin_cases ν; exacts [hm.1, hm.2.1, hm.2.2])
      (triSub h₀ h₁ h₂) (.id hη)
  let σu (r : P) : (logicLanguage .lukasiewicz).Term P :=
    if r = p₀ then ψ else if r = q₀ then φ else .var r
  have hpu : (Term.var p₀).subst σu = ψ := by simp only [Term.subst, σu, ↓reduceIte]
  have hqu : (Term.var q₀).subst σu = φ := by simp only [Term.subst, σu, hpq.symm, ↓reduceIte]
  have hcu : (lukImpT (.var p₀) (.var q₀)).subst σu = θ := by
    simp only [θ, lukImpT, subst_mkBinaryTerm, hpu, hqu]
  let σr (r : P) : (logicLanguage .lukasiewicz).Term P :=
    if r = p₀ then φ else if r = q₀ then θ else .var r
  have hpr : (Term.var p₀).subst σr = φ := by simp only [Term.subst, σr, ↓reduceIte]
  have hqr : (Term.var q₀).subst σr = θ := by simp only [Term.subst, σr, hpq.symm, ↓reduceIte]
  have hcr : (lukImpT (.var p₀) (.var q₀)).subst σr = χ := by
    simp only [χ, lukImpT, subst_mkBinaryTerm, hpr, hqr]
  have hImpT : lukRuleImpT p₀ q₀ ∈ lukStreamlinedThreeCalculus p₀ q₀ := by
    simp [lukStreamlinedThreeCalculus]
  have hImpU : lukRuleImpU p₀ q₀ ∈ lukStreamlinedThreeCalculus p₀ q₀ := by
    simp [lukStreamlinedThreeCalculus]
  obtain ⟨eL₁, eL₂, eL₃⟩ := impT_eqs hpu hqu hcu {φ} {φ} ∅
  have dLeft := applyRule2 hImpT (.triple {φ} {φ} ∅) _ _ (.triple {φ} {φ} {θ}) σu (hcu.symm ▸ hθS)
    (triSub (uSub sφ sψ) (uSub sφ sψ) (uSub eSub sφ))
    (triSub (uSub sφ sψ) (uSub sφ sφ) (uSub eSub sφ))
    eL₁ eL₂ (by simpa only [Finset.empty_union] using eL₃)
    (wkId hφS (by simp) (uSub sφ sψ) (uSub sφ sψ) (uSub eSub sφ))
    (wkId hφS (by simp) (uSub sφ sψ) (uSub sφ sφ) (uSub eSub sφ))
  obtain ⟨eS₁, eS₂, eS₃⟩ := impT_eqs hpu hqu hcu {φ} ∅ {ψ}
  have dSub₁ := applyRule2 hImpT (.triple {φ} ∅ {ψ}) _ _ (.triple {φ} ∅ ({ψ} ∪ {θ})) σu
    (hcu.symm ▸ hθS)
    (triSub (uSub sφ sψ) (uSub eSub sψ) (uSub sψ sφ))
    (triSub (uSub sφ sψ) (uSub eSub sφ) (uSub sψ sφ)) eS₁ eS₂ eS₃
    (wkId hψS (by simp) (uSub sφ sψ) (uSub eSub sψ) (uSub sψ sφ))
    (wkId hφS (by simp) (uSub sφ sψ) (uSub eSub sφ) (uSub sψ sφ))
  obtain ⟨eT₁, eT₂, eT₃⟩ := impT_eqs hpu hqu hcu {φ} ({ψ} ∪ {φ}) ∅
  have dSub₂ := applyRule2 hImpT (.triple {φ} ({ψ} ∪ {φ}) ∅) _ _ (.triple {φ} ({ψ} ∪ {φ}) {θ}) σu
    (hcu.symm ▸ hθS)
    (triSub (uSub sφ sψ) (uSub (uSub sψ sφ) sψ) (uSub eSub sφ))
    (triSub (uSub sφ sψ) (uSub (uSub sψ sφ) sφ) (uSub eSub sφ))
    eT₁ eT₂ (by simpa only [Finset.empty_union] using eT₃)
    (wkId hφS (by simp) (uSub sφ sψ) (uSub (uSub sψ sφ) sψ) (uSub eSub sφ))
    (wkId hφS (by simp) (uSub sφ sψ) (uSub (uSub sψ sφ) sφ) (uSub eSub sφ))
  obtain ⟨eR₁, eR₂, eR₃⟩ := impU_eqs hpu hqu hcu {φ} ∅ {θ}
  have dRight := applyRule2 hImpU (.triple {φ} ∅ {θ}) _ _ (.triple {φ} {θ} {θ}) σu (hcu.symm ▸ hθS)
    (triSub (uSub sφ sφ) eSub (uSub sθ sψ)) (triSub sφ (uSub eSub (uSub sψ sφ)) sθ)
    eR₁ eR₂ (by simpa only [Finset.empty_union] using eR₃)
    (by simpa only [Finset.union_idempotent, Finset.union_comm {θ} {ψ}] using dSub₁)
    (by simpa only [Finset.empty_union] using dSub₂)
  obtain ⟨eM₁, eM₂, eM₃⟩ := impT_eqs hpr hqr hcr ∅ ∅ ∅
  exact ⟨applyRule2 hImpT (.triple ∅ ∅ ∅) _ _ (.triple ∅ ∅ {χ}) σr (hcr.symm ▸ hχS)
    (triSub (uSub eSub sφ) (uSub eSub sφ) (uSub eSub sθ))
    (triSub (uSub eSub sφ) (uSub eSub sθ) (uSub eSub sθ))
    eM₁ eM₂ (by simpa only [Finset.empty_union] using eM₃)
    (by simpa only [Finset.empty_union] using dLeft)
    (by simpa only [Finset.empty_union] using dRight)⟩

end ExampleDerivation

end Papers.arxiv_2401_03274
