module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tajana Ban Kirigin, Jesse Comer, Max
   Kanovich, Andre Scedrov, Carolyn Talcott, "Technical Report: Time-Bounded Resilience",
   arXiv:2401.05585, https://arxiv.org/abs/2401.05585. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05585.Encoding

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Polynomial-Time Term Substitution, Type Inference, and Scenario Validation

Polynomial-time certificates for finite-association-list substitution (`Term.substAssoc`,
`TimestampedFormula.substAssoc`, `TimeConstraint.evalAssoc`), bottom-up type inference
(`Term.inferType`, `GroundTerm.inferType`), syntactic validation of planning alphabets, rules,
specifications, and progressing planning scenarios (`isPPSBool`, `isEtaSimpleBool`,
`isInitBoundedBool`), and canonical fresh-constant indexing (`nextFreshIdx`) for
*Technical Report: Time-Bounded Resilience* (`arXiv:2401.05585`).

## Main definitions

* `Papers.arxiv_2401_05585.lookupFo`, `Papers.arxiv_2401_05585.lookupTime`: finite
  association-list lookup for first-order and time substitutions.
* `Papers.arxiv_2401_05585.Term.substAssoc`,
  `Papers.arxiv_2401_05585.AtomicFormula.substAssoc`,
  `Papers.arxiv_2401_05585.TimestampedFormula.substAssoc`,
  `Papers.arxiv_2401_05585.TimeConstraint.evalAssoc`: computable association-list semantics.

## Main results

* `Papers.arxiv_2401_05585.computableInPolyTime_isPPSBool`,
  `Papers.arxiv_2401_05585.computableInPolyTime_isEtaSimpleBool`,
  `Papers.arxiv_2401_05585.computableInPolyTime_isInitBoundedBool`,
  `Papers.arxiv_2401_05585.computableInPolyTime_nextFreshIdx`.
-/

public section

namespace Papers.arxiv_2401_05585

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Local `fun_prop` Automation Bridges -/

/-- Conjunction of two computed Booleans is computable in polynomial time. -/
@[scoped fun_prop]
theorem bool_and' {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x && g x) encIn encBool :=
  bool_and.comp (hf.prod hg)

/-- Negation of a computed Boolean is computable in polynomial time. -/
@[scoped fun_prop]
theorem bool_not' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → Bool}
    (hf : ComputableInPolyTime f encIn encBool) :
    ComputableInPolyTime (fun x => !f x) encIn encBool :=
  bool_not.comp hf

/-- Disjunction of two computed Booleans is computable in polynomial time. -/
@[scoped fun_prop]
theorem bool_or_poly {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x || g x) encIn encBool :=
  bool_or' hf hg

/-- List emptiness on a computed framed list is computable in polynomial time. -/
@[scoped fun_prop]
theorem listIsEmpty_poly {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l : γ → List α} (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => (l x).isEmpty) encIn encBool :=
  (listIsEmpty' encA).comp hl

/-- List append on computed framed lists is computable in polynomial time. -/
@[scoped fun_prop]
theorem listAppend_poly {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l₁ l₂ : γ → List α}
    (h₁ : ComputableInPolyTime l₁ encIn (encList encA))
    (h₂ : ComputableInPolyTime l₂ encIn (encList encA)) :
    ComputableInPolyTime (fun x => l₁ x ++ l₂ x) encIn (encList encA) :=
  (listAppend encA).comp (h₁.prod h₂)

/-- `List.zip` on computed framed lists is computable in polynomial time. -/
@[scoped fun_prop]
theorem listZip_poly {γ α β : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {l₁ : γ → List α} {l₂ : γ → List β}
    (h₁ : ComputableInPolyTime l₁ encIn (encList encA))
    (h₂ : ComputableInPolyTime l₂ encIn (encList encB)) :
    ComputableInPolyTime (fun x => (l₁ x).zip (l₂ x)) encIn (encList (encPair encA encB)) :=
  (zip encA encB).comp (h₁.prod h₂)

/-- `List.contains` on computed framed lists is computable in polynomial time. -/
@[scoped fun_prop]
theorem listContains_poly {γ α : Type} [BEq α] [LawfulBEq α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l : γ → List α} {a : γ → α}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (ha : ComputableInPolyTime a encIn encA) :
    ComputableInPolyTime (fun x => (l x).contains (a x)) encIn encBool :=
  computableInPolyTime_contains hl ha

/-- `decide l.Nodup` on a computed framed list is computable in polynomial time. -/
@[scoped fun_prop]
theorem listNodup_poly {γ α : Type} [DecidableEq α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l : γ → List α} (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => decide (l x).Nodup) encIn encBool :=
  computableInPolyTime_nodupBool hl

/-- `List.dedup` on a computed framed list is computable in polynomial time. -/
@[scoped fun_prop]
theorem listDedup_poly {γ α : Type} [DecidableEq α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l : γ → List α} (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => (l x).dedup) encIn (encList encA) :=
  computableInPolyTime_dedup hl

/-- `List.length` on a computed framed list is computable in polynomial time (unary). -/
@[scoped fun_prop]
theorem listLength_poly {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l : γ → List α} (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => (l x).length) encIn encUnary :=
  (length_list encA).comp hl

/-- `subbagRemove` on computed framed lists is computable in polynomial time. -/
@[scoped fun_prop]
theorem subbagRemove_poly {γ α : Type} [DecidableEq α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {S pre : γ → List α}
    (hS : ComputableInPolyTime S encIn (encList encA))
    (hpre : ComputableInPolyTime pre encIn (encList encA)) :
    ComputableInPolyTime (fun x => subbagRemove (S x) (pre x)) encIn (encOption (encList encA)) :=
  (computableInPolyTime_subbagRemove encA).comp (hS.prod hpre)

/-- Binary strict comparison on computed naturals is computable in polynomial time. -/
@[scoped fun_prop]
theorem binary_lt_poly {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => decide (f x < g x)) encIn encBool :=
  binary_lt.comp (hf.prod hg)

/-- `some` applied to a computed value is computable in polynomial time. -/
@[scoped fun_prop]
theorem optionSome_poly {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {f : γ → α} (hf : ComputableInPolyTime f encIn encA) :
    ComputableInPolyTime (fun x => some (f x)) encIn (encOption encA) :=
  (optionSome encA).comp hf

/-! ### Finite Association-List Substitution and Guard Evaluation -/

/-- Default ground term used when looking up an unbound first-order variable. -/
@[expose] def defaultGroundTerm : GroundTerm := .gconst ⟨0, 0⟩

/-- Look up a first-order variable in an association list, falling back to `defaultGroundTerm`. -/
@[expose] def lookupFo (assoc : List (FoVar × GroundTerm)) (v : FoVar) : GroundTerm :=
  ((assoc.find? fun p => p.1 == v).map Prod.snd).getD defaultGroundTerm

/-- Look up a time variable in an association list, falling back to `0`. -/
@[expose] def lookupTime (assoc : List (ℕ × ℕ)) (tv : ℕ) : ℕ :=
  ((assoc.find? fun p => p.1 == tv).map Prod.snd).getD 0

/-- Ground substitution induced by a pair of association lists. -/
@[expose] def substOfAssocs (fo : List (FoVar × GroundTerm)) (tm : List (ℕ × ℕ)) : GroundSubst :=
  ⟨lookupFo fo, lookupTime tm⟩

/-- Apply an association-list first-order substitution to a `Term`. -/
@[expose] def Term.substAssoc (fo : List (FoVar × GroundTerm)) (t : Term) : GroundTerm :=
  t.subst (lookupFo fo)

/-- Apply an association-list first-order substitution to an `AtomicFormula`. -/
@[expose] def AtomicFormula.substAssoc (fo : List (FoVar × GroundTerm))
    (F : AtomicFormula) : AtomicFact :=
  F.subst (lookupFo fo)

/-- Apply association-list substitutions to a `TimestampedFormula`. -/
@[expose] def TimestampedFormula.substAssoc (fo : List (FoVar × GroundTerm))
    (tm : List (ℕ × ℕ)) (F : TimestampedFormula) : TimestampedFact :=
  F.subst (substOfAssocs fo tm)

/-- Evaluate a `TimeConstraint` under an association-list time substitution. -/
@[expose] def TimeConstraint.evalAssoc (tm : List (ℕ × ℕ)) (c : TimeConstraint) : Bool :=
  c.eval (lookupTime tm)

/-- In a zipped association list `(ks.zip vs)` with `ks.length = vs.length` and `ks.Nodup`,
looking up `ks[i]` returns `vs[i]`. -/
theorem lookup_zip_eq {α β : Type*} [DecidableEq α] {ks : List α} {vs : List β} {d : β}
    (hnodup : ks.Nodup) (hlen : ks.length = vs.length) {i : ℕ} (hi : i < ks.length) :
    (((ks.zip vs).find? fun p => p.1 == ks[i]).map Prod.snd).getD d = vs[i]'(by omega) := by
  induction ks generalizing vs i with
  | nil => cases hi
  | cons k ks ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.nodup_cons] at hnodup
      cases i with
      | zero => simp
      | succ j =>
        have hj : j < ks.length := by simpa using hi
        have hne : k ≠ ks[j] := fun heq => hnodup.1 (heq ▸ List.getElem_mem hj)
        simp only [List.zip_cons_cons, List.getElem_cons_succ, List.find?_cons,
          beq_false_of_ne hne]
        exact ih hnodup.2 hlen hj

/-- For any `σ : FoVar → GroundTerm` and deduplicated `vs : List FoVar`, `lookupFo` on
`vs.zip (vs.map σ)` agrees with `σ` on all `v ∈ vs`. -/
theorem lookupFo_zip_map {vs : List FoVar} (hnodup : vs.Nodup) (σ : FoVar → GroundTerm)
    {v : FoVar} (hv : v ∈ vs) :
    lookupFo (vs.zip (vs.map σ)) v = σ v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hlen : vs.length = (vs.map σ).length := (List.length_map ..).symm
  have h := lookup_zip_eq (d := defaultGroundTerm) hnodup hlen hi
  rw [lookupFo, h, List.getElem_map]

/-- For any `σ : ℕ → ℕ` and deduplicated `ts : List ℕ`, `lookupTime` on `ts.zip (ts.map σ)`
agrees with `σ` on all `t ∈ ts`. -/
theorem lookupTime_zip_map {ts : List ℕ} (hnodup : ts.Nodup) (σ : ℕ → ℕ)
    {t : ℕ} (ht : t ∈ ts) :
    lookupTime (ts.zip (ts.map σ)) t = σ t := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  have hlen : ts.length = (ts.map σ).length := (List.length_map ..).symm
  have h := lookup_zip_eq (d := 0) hnodup hlen hi
  rw [lookupTime, h, List.getElem_map]

/-- `lookupFo` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_lookupFo {γ : Type} {encIn : γ ↪ List Bool}
    {assoc : γ → List (FoVar × GroundTerm)} {v : γ → FoVar}
    (ha : ComputableInPolyTime assoc encIn (encList (encPair encFoVar encGroundTerm)))
    (hv : ComputableInPolyTime v encIn encFoVar) :
    ComputableInPolyTime (fun x => lookupFo (assoc x) (v x)) encIn encGroundTerm := by
  unfold lookupFo
  fun_prop

/-- `lookupTime` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_lookupTime {γ : Type} {encIn : γ ↪ List Bool}
    {assoc : γ → List (ℕ × ℕ)} {tv : γ → ℕ}
    (ha : ComputableInPolyTime assoc encIn (encList (encPair encNat encNat)))
    (htv : ComputableInPolyTime tv encIn encNat) :
    ComputableInPolyTime (fun x => lookupTime (assoc x) (tv x)) encIn encNat := by
  unfold lookupTime
  fun_prop

/-- `Term.substAssoc` is computable in polynomial time via token-level `flatMap`. -/
theorem computableInPolyTime_term_substAssoc_pair :
    ComputableInPolyTime (fun p : List (FoVar × GroundTerm) × Term => p.2.substAssoc p.1)
      (encPair (encList (encPair encFoVar encGroundTerm)) encTerm) encGroundTerm := by
  let encIn := encPair (encList (encPair encFoVar encGroundTerm)) encTerm
  have htoks : ComputableInPolyTime
      (fun p : List (FoVar × GroundTerm) × Term => p.2.tokens.flatMap fun
        | .var v => (lookupFo p.1 v).tokens
        | .const c => [.const c]
        | .app f k => [.app f k])
      encIn (encList encGroundTermToken) := by
    refine flatMapWithInput (computableInPolyTime_term_tokens.comp' (snd _ _)) ?_
    refine computableInPolyTime_termTokenElim (snd encIn encTermToken) ?_ ?_ ?_
    · have hfo : ComputableInPolyTime
          (fun q : ((List (FoVar × GroundTerm) × Term) × TermToken) × FoVar => q.1.1.1)
          (encPair (encPair encIn encTermToken) encFoVar)
          (encList (encPair encFoVar encGroundTerm)) :=
        (fst _ _).fst'.fst'
      have hv : ComputableInPolyTime
          (fun q : ((List (FoVar × GroundTerm) × Term) × TermToken) × FoVar => q.2)
          (encPair (encPair encIn encTermToken) encFoVar) encFoVar := snd _ _
      exact computableInPolyTime_groundTerm_tokens.comp'
        (computableInPolyTime_lookupFo hfo hv)
    · exact cons' (computableInPolyTime_gtt_const.comp' (snd _ _)) (const [])
    · exact cons' (computableInPolyTime_gtt_app.comp' (snd _ _)) (const [])
  exact computableInPolyTime_of_word_eq htoks fun p => by
    change encList encGroundTermToken (p.2.subst (lookupFo p.1)).tokens = _
    rw [GroundTerm.tokens_subst]
    rfl

/-- Compositional `fun_prop` rule for `Term.substAssoc`. -/
@[scoped fun_prop]
theorem computableInPolyTime_term_substAssoc {γ : Type} {encIn : γ ↪ List Bool}
    {fo : γ → List (FoVar × GroundTerm)} {t : γ → Term}
    (hfo : ComputableInPolyTime fo encIn (encList (encPair encFoVar encGroundTerm)))
    (ht : ComputableInPolyTime t encIn encTerm) :
    ComputableInPolyTime (fun x => (t x).substAssoc (fo x)) encIn encGroundTerm :=
  computableInPolyTime_term_substAssoc_pair.comp (hfo.prod ht)

/-- `AtomicFormula.substAssoc` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_atomicFormula_substAssoc {γ : Type} {encIn : γ ↪ List Bool}
    {fo : γ → List (FoVar × GroundTerm)} {F : γ → AtomicFormula}
    (hfo : ComputableInPolyTime fo encIn (encList (encPair encFoVar encGroundTerm)))
    (hF : ComputableInPolyTime F encIn encAtomicFormula) :
    ComputableInPolyTime (fun x => (F x).substAssoc (fo x)) encIn encAtomicFact := by
  have heq : (fun x => (F x).substAssoc (fo x)) =
      fun x => ⟨(F x).pred, (F x).args.map (Term.substAssoc (fo x))⟩ := rfl
  rw [heq]
  fun_prop

/-- `TimestampedFormula.substAssoc` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_timestampedFormula_substAssoc {γ : Type} {encIn : γ ↪ List Bool}
    {fo : γ → List (FoVar × GroundTerm)} {tm : γ → List (ℕ × ℕ)} {F : γ → TimestampedFormula}
    (hfo : ComputableInPolyTime fo encIn (encList (encPair encFoVar encGroundTerm)))
    (htm : ComputableInPolyTime tm encIn (encList (encPair encNat encNat)))
    (hF : ComputableInPolyTime F encIn encTimestampedFormula) :
    ComputableInPolyTime (fun x => (F x).substAssoc (fo x) (tm x)) encIn encTimestampedFact := by
  have heq : (fun x => (F x).substAssoc (fo x) (tm x)) =
      fun x => ⟨(F x).atom.substAssoc (fo x), lookupTime (tm x) (F x).timeVar + (F x).offset⟩ :=
    rfl
  rw [heq]
  exact encTimestampedFact_mk_polyTime (by fun_prop)
    (computableInPolyTime_binary_add' (by fun_prop) (by fun_prop))

/-- `TimeConstraint.evalAssoc` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_timeConstraint_evalAssoc {γ : Type} {encIn : γ ↪ List Bool}
    {tm : γ → List (ℕ × ℕ)} {c : γ → TimeConstraint}
    (htm : ComputableInPolyTime tm encIn (encList (encPair encNat encNat)))
    (hc : ComputableInPolyTime c encIn encTimeConstraint) :
    ComputableInPolyTime (fun x => (c x).evalAssoc (tm x)) encIn encBool := by
  have hlhs : ComputableInPolyTime (fun x => lookupTime (tm x) (c x).lhs) encIn encNat := by
    fun_prop
  have hrhs : ComputableInPolyTime (fun x => lookupTime (tm x) (c x).rhs) encIn encNat := by
    fun_prop
  have hoff : ComputableInPolyTime (fun x => (c x).offset) encIn encNat := by fun_prop
  have hkind : ComputableInPolyTime (fun x => (c x).kind) encIn encConstraintKind := by fun_prop
  have hgtAdd := binary_lt_poly (computableInPolyTime_binary_add' hrhs hoff) hlhs
  have hgtSub := binary_lt_poly hrhs (computableInPolyTime_binary_add' hlhs hoff)
  have heqAdd := beq hlhs (computableInPolyTime_binary_add' hrhs hoff)
  have heqSub := beq (computableInPolyTime_binary_add' hlhs hoff) hrhs
  have h := (beq hkind (const ConstraintKind.gtAdd)).ite' hgtAdd
    ((beq hkind (const ConstraintKind.gtSub)).ite' hgtSub
      ((beq hkind (const ConstraintKind.eqAdd)).ite' heqAdd heqSub))
  convert h using 1
  funext x
  unfold TimeConstraint.evalAssoc; simp only [TimeConstraint.eval_eq_match]
  cases (c x).kind <;> rfl

/-! ### Polynomial-Time Alphabet Lookups and Bottom-Up Type Inference -/

/-- `PlanningAlphabet.findConst` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_findConst {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {c : γ → ℕ}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun x => (sig x).findConst (c x)) encIn (encOption encConstDecl) := by
  simp only [PlanningAlphabet.findConst_eq_find?]
  fun_prop

/-- `PlanningAlphabet.findFun` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_findFun {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {f : γ → ℕ}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun x => (sig x).findFun (f x)) encIn (encOption encFunDecl) := by
  simp only [PlanningAlphabet.findFun_eq_find?]
  fun_prop

/-- `PlanningAlphabet.findPred` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_findPred {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {p : γ → ℕ}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (hp : ComputableInPolyTime p encIn encNat) :
    ComputableInPolyTime (fun x => (sig x).findPred (p x)) encIn (encOption encPredDecl) := by
  simp only [PlanningAlphabet.findPred_eq_find?]
  fun_prop

/-- `PlanningAlphabet.predKind` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_predKind {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {p : γ → ℕ}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (hp : ComputableInPolyTime p encIn encNat) :
    ComputableInPolyTime (fun x => (sig x).predKind (p x)) encIn (encOption encPredKind) := by
  simp only [PlanningAlphabet.predKind_eq_map_findPred]
  fun_prop

/-- `PlanningAlphabet.isWellFormedBool` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_alphabet_isWellFormedBool {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet) :
    ComputableInPolyTime (fun x => (sig x).isWellFormedBool) encIn encBool := by
  simp only [PlanningAlphabet.isWellFormedBool_eq_and]
  fun_prop

private theorem length_encNat_le_of_mem_list {l : List ℕ} {b : ℕ} (hb : b ∈ l) :
    (encNat b).length ≤ (encList encNat l).length := by
  induction l with
  | nil => cases hb
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp hb with rfl | h'
    · omega
    · have := ih h'; omega

private theorem length_encList_elem_le {α : Type*} (encA : α ↪ List Bool) {l : List α} {a : α}
    (ha : a ∈ l) : (encA a).length ≤ (encList encA l).length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp ha with rfl | h'
    · omega
    · have := ih h'; omega

private theorem length_encList_drop_le {α : Type*} (encA : α ↪ List Bool) (u : List α) (n : ℕ) :
    (encList encA (u.drop n)).length ≤ (encList encA u).length := by
  induction u generalizing n with
  | nil => simp
  | cons a as ih =>
    cases n with
    | zero => simp
    | succ m =>
      simp only [List.drop_succ_cons, encList_cons, List.length_append, length_frame]
      have := ih m; omega

private theorem length_encOption_list_typeStep_le {sig : PlanningAlphabet} (st : Option (List ℕ))
    (tok : TermToken) :
    (encOption (encList encNat) (Term.typeStep sig st tok)).length ≤
      (encOption (encList encNat) st).length + 2 * (encPlanningAlphabet sig).length + 2 := by
  cases st with
  | none => simp [Term.typeStep_none, encOption]
  | some l =>
    cases tok with
    | var v =>
      change (encOption (encList encNat)
        (if sig.baseTypes.contains v.baseType then some (v.baseType :: l) else none)).length ≤ _
      split_ifs with hv
      · have hmem : v.baseType ∈ sig.baseTypes := List.contains_iff_mem.mp hv
        have hb := (length_encNat_le_of_mem_list hmem).trans
          (encPlanningAlphabet_baseTypes_length_le sig)
        simp only [encOption, Function.Embedding.coeFn_mk, Option.elim_some, encList_cons,
          List.length_cons, List.length_append, length_frame]
        omega
      · simp [encOption]
    | const c =>
      change (encOption (encList encNat)
        (match sig.findConst c with | some d => some (d.baseType :: l) | none => none)).length ≤ _
      cases hc : sig.findConst c with
      | none => simp [encOption]
      | some d =>
        have hb := (encConstDecl_baseType_length_le d).trans
          ((length_encList_elem_le encConstDecl (List.mem_of_find?_eq_some hc)).trans
            (encPlanningAlphabet_consts_length_le sig))
        simp only [encOption, Function.Embedding.coeFn_mk, Option.elim_some, encList_cons,
          List.length_cons, List.length_append, length_frame]
        omega
    | app f k =>
      change (encOption (encList encNat)
        (match sig.findFun f with
        | some d =>
          if d.argTypes.length == k && l.length >= k && l.take k == d.argTypes then
            some (d.retType :: l.drop k)
          else none
        | none => none)).length ≤ _
      cases hf : sig.findFun f with
      | none => simp [encOption]
      | some d =>
        dsimp only
        split_ifs
        · have hb := (encFunDecl_retType_length_le d).trans
            ((length_encList_elem_le encFunDecl (List.mem_of_find?_eq_some hf)).trans
              (encPlanningAlphabet_funs_length_le sig))
          have hdrop := length_encList_drop_le encNat l k
          simp only [encOption, Function.Embedding.coeFn_mk, Option.elim_some, encList_cons,
            List.length_cons, List.length_append, length_frame]
          omega
        · simp [encOption]

private theorem length_encOption_list_groundTypeStep_le {sig : PlanningAlphabet}
    (st : Option (List ℕ)) (tok : GroundTermToken) :
    (encOption (encList encNat) (GroundTerm.typeStep sig st tok)).length ≤
      (encOption (encList encNat) st).length + 2 * (encPlanningAlphabet sig).length + 2 := by
  cases st with
  | none => simp [GroundTerm.typeStep_none, encOption]
  | some l =>
    cases tok with
    | gconst g =>
      change (encOption (encList encNat)
        (if sig.baseTypes.contains g.baseType then some (g.baseType :: l) else none)).length ≤ _
      split_ifs with hg
      · have hmem : g.baseType ∈ sig.baseTypes := List.contains_iff_mem.mp hg
        have hb := (length_encNat_le_of_mem_list hmem).trans
          (encPlanningAlphabet_baseTypes_length_le sig)
        simp only [encOption, Function.Embedding.coeFn_mk, Option.elim_some, encList_cons,
          List.length_cons, List.length_append, length_frame]
        omega
      · simp [encOption]
    | const c =>
      change (encOption (encList encNat)
        (match sig.findConst c with | some d => some (d.baseType :: l) | none => none)).length ≤ _
      cases hc : sig.findConst c with
      | none => simp [encOption]
      | some d =>
        have hb := (encConstDecl_baseType_length_le d).trans
          ((length_encList_elem_le encConstDecl (List.mem_of_find?_eq_some hc)).trans
            (encPlanningAlphabet_consts_length_le sig))
        simp only [encOption, Function.Embedding.coeFn_mk, Option.elim_some, encList_cons,
          List.length_cons, List.length_append, length_frame]
        omega
    | app f k =>
      change (encOption (encList encNat)
        (match sig.findFun f with
        | some d =>
          if d.argTypes.length == k && l.length >= k && l.take k == d.argTypes then
            some (d.retType :: l.drop k)
          else none
        | none => none)).length ≤ _
      cases hf : sig.findFun f with
      | none => simp [encOption]
      | some d =>
        dsimp only
        split_ifs
        · have hb := (encFunDecl_retType_length_le d).trans
            ((length_encList_elem_le encFunDecl (List.mem_of_find?_eq_some hf)).trans
              (encPlanningAlphabet_funs_length_le sig))
          have hdrop := length_encList_drop_le encNat l k
          simp only [encOption, Function.Embedding.coeFn_mk, Option.elim_some, encList_cons,
            List.length_cons, List.length_append, length_frame]
          omega
        · simp [encOption]

/-- `Term.typeStep` is computable in polynomial time. -/
theorem computableInPolyTime_term_typeStep :
    ComputableInPolyTime
      (fun q : (PlanningAlphabet × Option (List ℕ)) × TermToken =>
        Term.typeStep q.1.1 q.1.2 q.2)
      (encPair (encPair encPlanningAlphabet (encOption (encList encNat))) encTermToken)
      (encOption (encList encNat)) := by
  let encQ := encPair (encPair encPlanningAlphabet (encOption (encList encNat))) encTermToken
  have hstep : ComputableInPolyTime
      (fun q : (PlanningAlphabet × Option (List ℕ)) × TermToken =>
        q.1.2.elim none fun st =>
          match q.2 with
          | .var v => if q.1.1.baseTypes.contains v.baseType then some (v.baseType :: st) else none
          | .const c => (q.1.1.findConst c).elim none fun d => some (d.baseType :: st)
          | .app f k =>
            (q.1.1.findFun f).elim none fun d =>
              if (d.argTypes.length == k) &&
                  decide (d.argTypes.length ≤ st.length) &&
                  (st.take d.argTypes.length == d.argTypes) then
                some (d.retType :: st.drop d.argTypes.length)
              else none)
      encQ (encOption (encList encNat)) := by
    refine optionElimWithInput (fst _ _).snd' (const none) ?_
    refine computableInPolyTime_termTokenElim ((snd _ _).comp' (fst _ _)) ?_ ?_ ?_
    · fun_prop
    · refine optionElimWithInput (by fun_prop) (const none) (by fun_prop)
    · refine optionElimWithInput (by fun_prop) (const none) ?_
      let encD :=
        encPair (encPair (encPair encQ (encList encNat)) (encPair encNat encNat)) encFunDecl
      have hargLen : ComputableInPolyTime
          (fun p : ((((PlanningAlphabet × Option (List ℕ)) × TermToken) × List ℕ) × (ℕ × ℕ)) ×
            FunDecl => p.2.argTypes.length) encD encUnary := by fun_prop
      have hk : ComputableInPolyTime
          (fun p : ((((PlanningAlphabet × Option (List ℕ)) × TermToken) × List ℕ) × (ℕ × ℕ)) ×
            FunDecl => p.1.2.2) encD encNat := by fun_prop
      have hst : ComputableInPolyTime
          (fun p : ((((PlanningAlphabet × Option (List ℕ)) × TermToken) × List ℕ) × (ℕ × ℕ)) ×
            FunDecl => p.1.1.2) encD (encList encNat) := by fun_prop
      have hargs : ComputableInPolyTime
          (fun p : ((((PlanningAlphabet × Option (List ℕ)) × TermToken) × List ℕ) × (ℕ × ℕ)) ×
            FunDecl => p.2.argTypes) encD (encList encNat) := by fun_prop
      have hret : ComputableInPolyTime
          (fun p : ((((PlanningAlphabet × Option (List ℕ)) × TermToken) × List ℕ) × (ℕ × ℕ)) ×
            FunDecl => p.2.retType) encD encNat := by fun_prop
      have hc1 := beq (unary_to_binary.comp' hargLen) hk
      have hc2 := unary_le.comp' (hargLen.prod (listLength_poly hst))
      have hc3 := beq (listTakeWithInput hst hargLen) hargs
      exact (bool_and' (bool_and' hc1 hc2) hc3).ite'
        (optionSome_poly (cons' hret (listDropWithInput hst hargLen)))
        (const none)
  convert hstep using 1
  funext ⟨⟨sig, st⟩, tok⟩
  cases st with
  | none => rfl
  | some l =>
    cases tok with
    | var v => rfl
    | const c =>
      cases hc : sig.findConst c <;> simp [Term.typeStep_some_const, hc]
    | app f k =>
      cases hf : sig.findFun f with
      | none => simp [Term.typeStep_some_app, hf]
      | some d =>
        simp only [Term.typeStep_some_app, hf, Option.elim_some]
        by_cases hk : d.argTypes.length = k
        · subst hk; simp
        · simp [beq_false_of_ne hk]

/-- `GroundTerm.typeStep` is computable in polynomial time. -/
theorem computableInPolyTime_groundTerm_typeStep :
    ComputableInPolyTime
      (fun q : (PlanningAlphabet × Option (List ℕ)) × GroundTermToken =>
        GroundTerm.typeStep q.1.1 q.1.2 q.2)
      (encPair (encPair encPlanningAlphabet (encOption (encList encNat))) encGroundTermToken)
      (encOption (encList encNat)) := by
  let encQ := encPair (encPair encPlanningAlphabet (encOption (encList encNat))) encGroundTermToken
  have hstep : ComputableInPolyTime
      (fun q : (PlanningAlphabet × Option (List ℕ)) × GroundTermToken =>
        q.1.2.elim none fun st =>
          match q.2 with
          | .gconst g => if q.1.1.baseTypes.contains g.baseType then some (g.baseType :: st)
              else none
          | .const c => (q.1.1.findConst c).elim none fun d => some (d.baseType :: st)
          | .app f k =>
            (q.1.1.findFun f).elim none fun d =>
              if (d.argTypes.length == k) &&
                  decide (d.argTypes.length ≤ st.length) &&
                  (st.take d.argTypes.length == d.argTypes) then
                some (d.retType :: st.drop d.argTypes.length)
              else none)
      encQ (encOption (encList encNat)) := by
    refine optionElimWithInput (fst _ _).snd' (const none) ?_
    refine computableInPolyTime_groundTermTokenElim ((snd _ _).comp' (fst _ _)) ?_ ?_ ?_
    · fun_prop
    · refine optionElimWithInput (by fun_prop) (const none) (by fun_prop)
    · refine optionElimWithInput (by fun_prop) (const none) ?_
      let encD :=
        encPair (encPair (encPair encQ (encList encNat)) (encPair encNat encNat)) encFunDecl
      have hargLen : ComputableInPolyTime
          (fun p : ((((PlanningAlphabet × Option (List ℕ)) × GroundTermToken) × List ℕ) ×
            (ℕ × ℕ)) × FunDecl => p.2.argTypes.length) encD encUnary := by fun_prop
      have hk : ComputableInPolyTime
          (fun p : ((((PlanningAlphabet × Option (List ℕ)) × GroundTermToken) × List ℕ) ×
            (ℕ × ℕ)) × FunDecl => p.1.2.2) encD encNat := by fun_prop
      have hst : ComputableInPolyTime
          (fun p : ((((PlanningAlphabet × Option (List ℕ)) × GroundTermToken) × List ℕ) ×
            (ℕ × ℕ)) × FunDecl => p.1.1.2) encD (encList encNat) := by fun_prop
      have hargs : ComputableInPolyTime
          (fun p : ((((PlanningAlphabet × Option (List ℕ)) × GroundTermToken) × List ℕ) ×
            (ℕ × ℕ)) × FunDecl => p.2.argTypes) encD (encList encNat) := by fun_prop
      have hret : ComputableInPolyTime
          (fun p : ((((PlanningAlphabet × Option (List ℕ)) × GroundTermToken) × List ℕ) ×
            (ℕ × ℕ)) × FunDecl => p.2.retType) encD encNat := by fun_prop
      have hc1 := beq (unary_to_binary.comp' hargLen) hk
      have hc2 := unary_le.comp' (hargLen.prod (listLength_poly hst))
      have hc3 := beq (listTakeWithInput hst hargLen) hargs
      exact (bool_and' (bool_and' hc1 hc2) hc3).ite'
        (optionSome_poly (cons' hret (listDropWithInput hst hargLen)))
        (const none)
  convert hstep using 1
  funext ⟨⟨sig, st⟩, tok⟩
  cases st with
  | none => rfl
  | some l =>
    cases tok with
    | gconst g => rfl
    | const c =>
      cases hc : sig.findConst c <;> simp [GroundTerm.typeStep_some_const, hc]
    | app f k =>
      cases hf : sig.findFun f with
      | none => simp [GroundTerm.typeStep_some_app, hf]
      | some d =>
        simp only [GroundTerm.typeStep_some_app, hf, Option.elim_some]
        by_cases hk : d.argTypes.length = k
        · subst hk; simp
        · simp [beq_false_of_ne hk]

private def singletonHead? (o : Option (List ℕ)) : Option ℕ :=
  o.elim none fun l => if l.length == 1 then l.head? else none

private theorem computableInPolyTime_singletonHead? :
    ComputableInPolyTime singletonHead? (encOption (encList encNat)) (encOption encNat) := by
  unfold singletonHead?
  fun_prop

/-- `Term.inferType` is computable in polynomial time. -/
theorem computableInPolyTime_term_inferType_pair :
    ComputableInPolyTime (fun p : PlanningAlphabet × Term => p.2.inferType p.1)
      (encPair encPlanningAlphabet encTerm) (encOption encNat) := by
  have hfold : ComputableInPolyTime
      (fun p : PlanningAlphabet × Term => p.2.tokens.reverse.foldl (Term.typeStep p.1) (some []))
      (encPair encPlanningAlphabet encTerm) (encOption (encList encNat)) :=
    foldlWith_of_bounded_growth (step := Term.typeStep)
      (fst encPlanningAlphabet encTerm)
      (by fun_prop)
      (const (some []))
      computableInPolyTime_term_typeStep
      (growth := fun p => 2 * (encPlanningAlphabet p.1).length + 2)
      (((PolyBounded.const 2).mul (fst encPlanningAlphabet encTerm).polyBounded_length).add
        (.const 2))
      (fun p st tok _ => length_encOption_list_typeStep_le st tok)
  have h := computableInPolyTime_singletonHead?.comp' hfold
  convert h using 1
  funext ⟨sig, t⟩
  unfold singletonHead?; simp only [Term.inferType_eq_foldl]
  cases t.tokens.reverse.foldl (Term.typeStep sig) (some []) with
  | none => rfl
  | some l => cases l with
    | nil => rfl
    | cons b bs => cases bs <;> rfl

/-- Compositional `fun_prop` rule for `Term.inferType`. -/
@[scoped fun_prop]
theorem computableInPolyTime_term_inferType {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {t : γ → Term}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (ht : ComputableInPolyTime t encIn encTerm) :
    ComputableInPolyTime (fun x => (t x).inferType (sig x)) encIn (encOption encNat) :=
  computableInPolyTime_term_inferType_pair.comp (hsig.prod ht)

/-- `GroundTerm.inferType` is computable in polynomial time. -/
theorem computableInPolyTime_groundTerm_inferType_pair :
    ComputableInPolyTime (fun p : PlanningAlphabet × GroundTerm => p.2.inferType p.1)
      (encPair encPlanningAlphabet encGroundTerm) (encOption encNat) := by
  have hfold : ComputableInPolyTime
      (fun p : PlanningAlphabet × GroundTerm =>
        p.2.tokens.reverse.foldl (GroundTerm.typeStep p.1) (some []))
      (encPair encPlanningAlphabet encGroundTerm) (encOption (encList encNat)) :=
    foldlWith_of_bounded_growth (step := GroundTerm.typeStep)
      (fst encPlanningAlphabet encGroundTerm)
      (by fun_prop)
      (const (some []))
      computableInPolyTime_groundTerm_typeStep
      (growth := fun p => 2 * (encPlanningAlphabet p.1).length + 2)
      (((PolyBounded.const 2).mul (fst encPlanningAlphabet encGroundTerm).polyBounded_length).add
        (.const 2))
      (fun p st tok _ => length_encOption_list_groundTypeStep_le st tok)
  have h := computableInPolyTime_singletonHead?.comp' hfold
  convert h using 1
  funext ⟨sig, a⟩
  unfold singletonHead?; simp only [GroundTerm.inferType_eq_foldl]
  cases a.tokens.reverse.foldl (GroundTerm.typeStep sig) (some []) with
  | none => rfl
  | some l => cases l with
    | nil => rfl
    | cons b bs => cases bs <;> rfl

/-- Compositional `fun_prop` rule for `GroundTerm.inferType`. -/
@[scoped fun_prop]
theorem computableInPolyTime_groundTerm_inferType {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {a : γ → GroundTerm}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (ha : ComputableInPolyTime a encIn encGroundTerm) :
    ComputableInPolyTime (fun x => (a x).inferType (sig x)) encIn (encOption encNat) :=
  computableInPolyTime_groundTerm_inferType_pair.comp (hsig.prod ha)

/-! ### Polynomial-Time Scenario Validation, Fact Sizes, and `nextFreshIdx` -/

/-- `AtomicFormula.foVars` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_atomicFormula_foVars {γ : Type} {encIn : γ ↪ List Bool}
    {F : γ → AtomicFormula} (hF : ComputableInPolyTime F encIn encAtomicFormula) :
    ComputableInPolyTime (fun x => (F x).foVars) encIn (encList encFoVar) := by
  simp only [AtomicFormula.foVars_eq_flatMap]
  fun_prop

/-- `AtomicFormula.isWellTypedBool` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_atomicFormula_isWellTypedBool {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {F : γ → AtomicFormula}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (hF : ComputableInPolyTime F encIn encAtomicFormula) :
    ComputableInPolyTime (fun x => (F x).isWellTypedBool (sig x)) encIn encBool := by
  have h : ComputableInPolyTime
      (fun x => ((sig x).findPred (F x).pred).elim false fun d =>
        (d.argTypes.length == (F x).args.length) &&
        (((F x).args.zip d.argTypes).all fun q => q.1.inferType (sig x) == some q.2))
      encIn encBool := by fun_prop
  convert h using 1
  funext x
  simp only [AtomicFormula.isWellTypedBool_eq_match]
  cases (sig x).findPred (F x).pred <;> rfl

/-- `AtomicFact.isWellTypedBool` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_atomicFact_isWellTypedBool {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {F : γ → AtomicFact}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (hF : ComputableInPolyTime F encIn encAtomicFact) :
    ComputableInPolyTime (fun x => (F x).isWellTypedBool (sig x)) encIn encBool := by
  have h : ComputableInPolyTime
      (fun x => ((sig x).findPred (F x).pred).elim false fun d =>
        (d.argTypes.length == (F x).args.length) &&
        (((F x).args.zip d.argTypes).all fun q => q.1.inferType (sig x) == some q.2))
      encIn encBool := by fun_prop
  convert h using 1
  funext x
  simp only [AtomicFact.isWellTypedBool_eq_match]
  cases (sig x).findPred (F x).pred <;> rfl

/-- `AtomicFact.size` is computable in polynomial time (in unary). -/
@[scoped fun_prop]
theorem computableInPolyTime_atomicFact_size_unary {γ : Type} {encIn : γ ↪ List Bool}
    {F : γ → AtomicFact} (hF : ComputableInPolyTime F encIn encAtomicFact) :
    ComputableInPolyTime (fun x => (F x).size) encIn encUnary := by
  have heq : (fun x => (F x).size) = fun x =>
      1 + ((F x).args.flatMap GroundTerm.tokens).length := by
    funext x
    simp only [AtomicFact.size_eq_succ_sum, List.length_flatMap]
    rfl
  rw [heq]
  fun_prop

/-- `TimestampedFact.size` is computable in polynomial time (in unary). -/
@[scoped fun_prop]
theorem computableInPolyTime_timestampedFact_size_unary {γ : Type} {encIn : γ ↪ List Bool}
    {F : γ → TimestampedFact} (hF : ComputableInPolyTime F encIn encTimestampedFact) :
    ComputableInPolyTime (fun x => (F x).size) encIn encUnary := by
  simp only [TimestampedFact.size_eq_atom_size]
  fun_prop

/-- `AtomicFact.subterms` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_atomicFact_subterms {γ : Type} {encIn : γ ↪ List Bool}
    {F : γ → AtomicFact} (hF : ComputableInPolyTime F encIn encAtomicFact) :
    ComputableInPolyTime (fun x => (F x).subterms) encIn (encList encGroundTerm) := by
  simp only [AtomicFact.subterms_eq_flatMap]
  fun_prop

/-- `TimestampedFact.subterms` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_timestampedFact_subterms {γ : Type} {encIn : γ ↪ List Bool}
    {F : γ → TimestampedFact} (hF : ComputableInPolyTime F encIn encTimestampedFact) :
    ComputableInPolyTime (fun x => (F x).subterms) encIn (encList encGroundTerm) := by
  simp only [TimestampedFact.subterms_eq_atom_subterms]
  fun_prop

/-- `AtomicFact.gconsts` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_atomicFact_gconsts {γ : Type} {encIn : γ ↪ List Bool}
    {F : γ → AtomicFact} (hF : ComputableInPolyTime F encIn encAtomicFact) :
    ComputableInPolyTime (fun x => (F x).gconsts) encIn (encList encGConst) := by
  simp only [AtomicFact.gconsts_eq_flatMap]
  fun_prop

/-- `TimestampedFact.gconsts` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_timestampedFact_gconsts {γ : Type} {encIn : γ ↪ List Bool}
    {F : γ → TimestampedFact} (hF : ComputableInPolyTime F encIn encTimestampedFact) :
    ComputableInPolyTime (fun x => (F x).gconsts) encIn (encList encGConst) := by
  simp only [TimestampedFact.gconsts_eq_atom_gconsts]
  fun_prop

/-- `InstantaneousRule.preFoVars` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_preFoVars {γ : Type} {encIn : γ ↪ List Bool}
    {r : γ → InstantaneousRule} (hr : ComputableInPolyTime r encIn encInstantaneousRule) :
    ComputableInPolyTime (fun x => (r x).preFoVars) encIn (encList encFoVar) := by
  simp only [InstantaneousRule.preFoVars_eq_dedup]
  fun_prop

/-- `InstantaneousRule.postFoVars` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_postFoVars {γ : Type} {encIn : γ ↪ List Bool}
    {r : γ → InstantaneousRule} (hr : ComputableInPolyTime r encIn encInstantaneousRule) :
    ComputableInPolyTime (fun x => (r x).postFoVars) encIn (encList encFoVar) := by
  simp only [InstantaneousRule.postFoVars_eq_dedup]
  fun_prop

/-- `InstantaneousRule.freshFoVars` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_freshFoVars {γ : Type} {encIn : γ ↪ List Bool}
    {r : γ → InstantaneousRule} (hr : ComputableInPolyTime r encIn encInstantaneousRule) :
    ComputableInPolyTime (fun x => (r x).freshFoVars) encIn (encList encFoVar) := by
  simp only [InstantaneousRule.freshFoVars_eq_filter]
  fun_prop

/-- `InstantaneousRule.preTimeVars` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_preTimeVars {γ : Type} {encIn : γ ↪ List Bool}
    {r : γ → InstantaneousRule} (hr : ComputableInPolyTime r encIn encInstantaneousRule) :
    ComputableInPolyTime (fun x => (r x).preTimeVars) encIn (encList encNat) := by
  simp only [InstantaneousRule.preTimeVars_eq_dedup]
  fun_prop

/-- `InstantaneousRule.timeFormula` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_timeFormula {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {r : γ → InstantaneousRule}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (hr : ComputableInPolyTime r encIn encInstantaneousRule) :
    ComputableInPolyTime (fun x => (r x).timeFormula (sig x)) encIn encTimestampedFormula := by
  simp only [InstantaneousRule.timeFormula_eq_mk]
  fun_prop

/-- `InstantaneousRule.precondition` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_precondition {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {r : γ → InstantaneousRule}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (hr : ComputableInPolyTime r encIn encInstantaneousRule) :
    ComputableInPolyTime (fun x => (r x).precondition (sig x)) encIn
      (encList encTimestampedFormula) := by
  simp only [InstantaneousRule.precondition_eq_cons_append]
  fun_prop

/-- `InstantaneousRule.postcondition` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_postcondition {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {r : γ → InstantaneousRule}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (hr : ComputableInPolyTime r encIn encInstantaneousRule) :
    ComputableInPolyTime (fun x => (r x).postcondition (sig x)) encIn
      (encList encTimestampedFormula) := by
  simp only [InstantaneousRule.postcondition_eq_cons_append]
  fun_prop

/-- `InstantaneousRule.isWellFormedBool` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_instRule_isWellFormedBool {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {r : γ → InstantaneousRule}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (hr : ComputableInPolyTime r encIn encInstantaneousRule) :
    ComputableInPolyTime (fun x => (r x).isWellFormedBool (sig x)) encIn encBool := by
  simp only [InstantaneousRule.isWellFormedBool_eq_and]
  fun_prop

/-- `InstantaneousRule.isProgressingBool` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_instRule_isProgressingBool {γ : Type} {encIn : γ ↪ List Bool}
    {r : γ → InstantaneousRule} (hr : ComputableInPolyTime r encIn encInstantaneousRule) :
    ComputableInPolyTime (fun x => (r x).isProgressingBool) encIn encBool := by
  simp only [InstantaneousRule.isProgressingBool_eq_and, TimeConstraint.geConstraint_eq_mk]
  fun_prop

/-- `InstantaneousRule.isSystemInstRuleBool` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_isSystemInstRuleBool {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {r : γ → InstantaneousRule}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (hr : ComputableInPolyTime r encIn encInstantaneousRule) :
    ComputableInPolyTime (fun x => (r x).isSystemInstRuleBool (sig x)) encIn encBool := by
  simp only [InstantaneousRule.isSystemInstRuleBool_eq_and]
  fun_prop

/-- `InstantaneousRule.isUpdateRuleBool` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_isUpdateRuleBool {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {r : γ → InstantaneousRule}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (hr : ComputableInPolyTime r encIn encInstantaneousRule) :
    ComputableInPolyTime (fun x => (r x).isUpdateRuleBool (sig x)) encIn encBool := by
  simp only [InstantaneousRule.isUpdateRuleBool_eq_and]
  fun_prop

/-- `ruleToOption` is computable in polynomial time (identity on encoded words). -/
@[scoped fun_prop]
theorem computableInPolyTime_ruleToOption {γ : Type} {encIn : γ ↪ List Bool}
    {r : γ → Rule} (hr : ComputableInPolyTime r encIn encRule) :
    ComputableInPolyTime (fun x => ruleToOption (r x)) encIn (encOption encInstantaneousRule) :=
  (of_eq (f := ruleToOption) (encIn := encRule) (encOut := encOption encInstantaneousRule)
    fun _ => rfl).comp hr

/-- `Rule.isWellFormedBool` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_rule_isWellFormedBool {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {r : γ → Rule}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (hr : ComputableInPolyTime r encIn encRule) :
    ComputableInPolyTime (fun x => (r x).isWellFormedBool (sig x)) encIn encBool := by
  have h : ComputableInPolyTime
      (fun x => (ruleToOption (r x)).elim true fun ir => ir.isWellFormedBool (sig x))
      encIn encBool := by fun_prop
  convert h using 1
  funext x
  cases r x <;> rfl

/-- `Rule.isProgressingBool` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_rule_isProgressingBool {γ : Type} {encIn : γ ↪ List Bool}
    {r : γ → Rule} (hr : ComputableInPolyTime r encIn encRule) :
    ComputableInPolyTime (fun x => (r x).isProgressingBool) encIn encBool := by
  have h : ComputableInPolyTime
      (fun x => (ruleToOption (r x)).elim true fun ir => ir.isProgressingBool)
      encIn encBool := by fun_prop
  convert h using 1
  funext x
  cases r x <;> rfl

/-- `Rule.isSystemRuleBool` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_rule_isSystemRuleBool {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {r : γ → Rule}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (hr : ComputableInPolyTime r encIn encRule) :
    ComputableInPolyTime (fun x => (r x).isSystemRuleBool (sig x)) encIn encBool := by
  have h : ComputableInPolyTime
      (fun x => (ruleToOption (r x)).elim true fun ir => ir.isSystemInstRuleBool (sig x))
      encIn encBool := by fun_prop
  convert h using 1
  funext x
  cases r x <;> rfl

/-- `ConfigSpec.foVars` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_configSpec_foVars {γ : Type} {encIn : γ ↪ List Bool}
    {p : γ → ConfigSpec} (hp : ComputableInPolyTime p encIn encConfigSpec) :
    ComputableInPolyTime (fun x => (p x).foVars) encIn (encList encFoVar) := by
  simp only [ConfigSpec.foVars_eq_dedup]
  fun_prop

/-- `ConfigSpec.timeVars` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_configSpec_timeVars {γ : Type} {encIn : γ ↪ List Bool}
    {p : γ → ConfigSpec} (hp : ComputableInPolyTime p encIn encConfigSpec) :
    ComputableInPolyTime (fun x => (p x).timeVars) encIn (encList encNat) := by
  simp only [ConfigSpec.timeVars_eq_dedup]
  fun_prop

/-- `ConfigSpec.varCount` is computable in polynomial time (in unary). -/
@[scoped fun_prop]
theorem computableInPolyTime_configSpec_varCount {γ : Type} {encIn : γ ↪ List Bool}
    {p : γ → ConfigSpec} (hp : ComputableInPolyTime p encIn encConfigSpec) :
    ComputableInPolyTime (fun x => (p x).varCount) encIn encUnary := by
  simp only [ConfigSpec.varCount_eq_add]
  fun_prop

/-- `ConfigSpec.isWellFormedBool` for a fixed `PredKind` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_configSpec_isWellFormedBool {γ : Type} {encIn : γ ↪ List Bool}
    (kind : PredKind) {sig : γ → PlanningAlphabet} {p : γ → ConfigSpec}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (hp : ComputableInPolyTime p encIn encConfigSpec) :
    ComputableInPolyTime (fun x => (p x).isWellFormedBool (sig x) kind) encIn encBool := by
  simp only [ConfigSpec.isWellFormedBool_eq_and]
  fun_prop

/-- `PlanningScenario.isValidInitConfigBool` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_isValidInitConfigBool {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {S : γ → List TimestampedFact}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (hS : ComputableInPolyTime S encIn (encList encTimestampedFact)) :
    ComputableInPolyTime (fun x => PlanningScenario.isValidInitConfigBool (sig x) (S x))
      encIn encBool := by
  simp only [PlanningScenario.isValidInitConfigBool_eq_and]
  fun_prop

/-- `PlanningScenario.isValidScenarioBool` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_isValidScenarioBool :
    ComputableInPolyTime PlanningScenario.isValidScenarioBool encPlanningScenario encBool := by
  change ComputableInPolyTime (fun A : PlanningScenario => A.isValidScenarioBool)
    encPlanningScenario encBool
  simp only [PlanningScenario.isValidScenarioBool_eq_and]
  fun_prop

/-- `PlanningScenario.isPPSBool` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_isPPSBool :
    ComputableInPolyTime PlanningScenario.isPPSBool encPlanningScenario encBool := by
  change ComputableInPolyTime (fun A : PlanningScenario => A.isPPSBool)
    encPlanningScenario encBool
  simp only [PlanningScenario.isPPSBool_eq_and]
  have _ := computableInPolyTime_isValidScenarioBool
  fun_prop

/-- `PlanningScenario.isEtaSimpleBool η` is computable in polynomial time for any fixed `η`. -/
@[scoped fun_prop]
theorem computableInPolyTime_isEtaSimpleBool (η : ℕ) :
    ComputableInPolyTime (PlanningScenario.isEtaSimpleBool η) encPlanningScenario encBool := by
  change ComputableInPolyTime (fun A : PlanningScenario => A.isEtaSimpleBool η)
    encPlanningScenario encBool
  simp only [PlanningScenario.isEtaSimpleBool_eq_all]
  fun_prop

/-- `PlanningScenario.isInitBoundedBool K` is computable in polynomial time for any fixed `K`. -/
@[scoped fun_prop]
theorem computableInPolyTime_isInitBoundedBool (K : ℕ) :
    ComputableInPolyTime (PlanningScenario.isInitBoundedBool K) encPlanningScenario encBool := by
  change ComputableInPolyTime (fun A : PlanningScenario => A.isInitBoundedBool K)
    encPlanningScenario encBool
  simp only [PlanningScenario.isInitBoundedBool_eq_all]
  fun_prop

/-- Incrementing a binary natural number increases its encoded bit-length by at most `1`. -/
theorem length_encNat_succ_le (n : ℕ) : (encNat (n + 1)).length ≤ (encNat n).length + 1 := by
  induction n using Nat.binaryRec' with
  | zero => simp [encNat_apply]
  | bit b m hm ih =>
    cases b with
    | false =>
      have hm_ne : m ≠ 0 := by intro h; exact absurd (hm h) (by decide)
      have h1 : (Nat.bit false m).bits = false :: m.bits := Nat.bits_append_bit m false hm
      have h2 : (Nat.bit false m + 1).bits = true :: m.bits := by
        rw [show Nat.bit false m + 1 = Nat.bit true m by simp [Nat.bit_val]]
        exact Nat.bits_append_bit m true (fun _ => rfl)
      simp only [encNat_apply, h1, h2, List.length_cons]
      omega
    | true =>
      have h1 : (Nat.bit true m).bits = true :: m.bits :=
        Nat.bits_append_bit m true (fun _ => rfl)
      have h2 : (Nat.bit true m + 1).bits = false :: (m + 1).bits := by
        rw [show Nat.bit true m + 1 = Nat.bit false (m + 1) by simp [Nat.bit_val]; omega]
        exact Nat.bits_append_bit (m + 1) false (by omega)
      simp only [encNat_apply, h1, h2, List.length_cons] at ih ⊢
      omega

private theorem length_encNat_foldl_max_gconst_le (l : List GConst) (m : ℕ) :
    (encNat (l.foldl (fun acc g => max acc (g.idx + 1)) m)).length ≤
      max (encNat m).length ((encList encGConst l).length + 1) := by
  induction l generalizing m with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, encList_cons, List.length_append, length_frame]
    have h1 := ih (max m (g.idx + 1))
    have hg : (encNat (g.idx + 1)).length ≤ (encGConst g).length + 1 :=
      (length_encNat_succ_le g.idx).trans (Nat.add_le_add_right (encGConst_idx_length_le g) 1)
    have hmax : (encNat (max m (g.idx + 1))).length ≤
        max (encNat m).length ((encGConst g).length + 1) := by
      rcases le_total m (g.idx + 1) with hle | hle
      · rw [max_eq_right hle]; exact hg.trans (le_max_right _ _)
      · rw [max_eq_left hle]; exact le_max_left _ _
    exact h1.trans (by omega)

/-- `nextFreshIdx` is computable in polynomial time. -/
theorem computableInPolyTime_nextFreshIdx_base :
    ComputableInPolyTime nextFreshIdx (encList encTimestampedFact) encNat := by
  change ComputableInPolyTime (fun S : List TimestampedFact => nextFreshIdx S)
    (encList encTimestampedFact) encNat
  simp only [nextFreshIdx_eq_foldl]
  have hgcs : ComputableInPolyTime
      (fun S : List TimestampedFact => S.flatMap TimestampedFact.gconsts)
      (encList encTimestampedFact) (encList encGConst) := by fun_prop
  have hstep : ComputableInPolyTime (fun p : ℕ × GConst => max p.1 (p.2.idx + 1))
      (encPair encNat encGConst) encNat :=
    computableInPolyTime_binary_max.comp'
      ((fst encNat encGConst).prod
        (computableInPolyTime_binary_add' (encGConst_idx_polyTime (snd _ _)) (const 1)))
  refine foldl' hgcs (const 0) hstep
    (B := fun S => (encList encGConst (S.flatMap TimestampedFact.gconsts)).length + 1)
    (hgcs.polyBounded_length.add (.const 1)) fun S i _ => ?_
  have h1 := length_encNat_foldl_max_gconst_le ((S.flatMap TimestampedFact.gconsts).take i) 0
  have h2 := length_encList_take_le encGConst (S.flatMap TimestampedFact.gconsts) i
  have h0 : (encNat 0).length = 0 := rfl
  rw [h0, Nat.zero_max] at h1
  omega

/-- Compositional `fun_prop` rule for `nextFreshIdx`. -/
@[scoped fun_prop]
theorem computableInPolyTime_nextFreshIdx {γ : Type} {encIn : γ ↪ List Bool}
    {S : γ → List TimestampedFact}
    (hS : ComputableInPolyTime S encIn (encList encTimestampedFact)) :
    ComputableInPolyTime (fun x => nextFreshIdx (S x)) encIn encNat :=
  computableInPolyTime_nextFreshIdx_base.comp hS

/-! ### Semantic API Equations for Association-List Substitutions -/

/-- Expansion equation for `lookupFo`. -/
theorem lookupFo_eq_getD (assoc : List (FoVar × GroundTerm)) (v : FoVar) :
    lookupFo assoc v = ((assoc.find? fun p => p.1 == v).map Prod.snd).getD defaultGroundTerm := rfl

/-- First-order substitution projection of `substOfAssocs`. -/
theorem substOfAssocs_fo (fo : List (FoVar × GroundTerm)) (tm : List (ℕ × ℕ)) :
    (substOfAssocs fo tm).fo = lookupFo fo := rfl

/-- Time substitution projection of `substOfAssocs`. -/
theorem substOfAssocs_time (fo : List (FoVar × GroundTerm)) (tm : List (ℕ × ℕ)) :
    (substOfAssocs fo tm).time = lookupTime tm := rfl

/-- Association-list guard evaluation equals `TimeConstraint.eval` under `lookupTime`. -/
theorem TimeConstraint.evalAssoc_eq_eval (tm : List (ℕ × ℕ)) (c : TimeConstraint) :
    c.evalAssoc tm = c.eval (lookupTime tm) := rfl

end Papers.arxiv_2401_05585
