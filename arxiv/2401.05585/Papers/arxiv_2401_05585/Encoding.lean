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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
public import Papers.arxiv_2401_05585.Equivariance

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Binary Turing-Machine Encodings and Polynomial-Time Syntax Operations

Canonical binary encodings (`Turing.MultiTapeTM`) for planning alphabets, first-order terms and
ground terms (via injective preorder Polish token streams), atomic formulas and facts,
timestamped formulas and facts, linear time constraints, timed MSR rules, critical/goal
specifications, and planning scenarios, together with `ComputableInPolyTime` certificates for
syntactic validation, subbag removal, Polish subterm extraction, substitution, type inference,
and canonical fresh-constant indexing for *Technical Report: Time-Bounded Resilience*
(`arXiv:2401.05585`).

## Main definitions

* `Papers.arxiv_2401_05585.encPlanningScenario`: canonical binary encoding of a planning
  scenario $A = (\mathcal{R}, \mathcal{GS}, \mathcal{CS}, \mathcal{E}, \mathcal{S}_0)$.
* `Papers.arxiv_2401_05585.removeOne`, `Papers.arxiv_2401_05585.subbagRemove`: computable
  list-level multiset subtraction with exact `Multiset` specification.
* `Papers.arxiv_2401_05585.Term.substAssoc`,
  `Papers.arxiv_2401_05585.TimestampedFormula.substAssoc`,
  `Papers.arxiv_2401_05585.TimeConstraint.evalAssoc`: finite-association-list substitution and
  guard evaluation.

## Main results

* `Papers.arxiv_2401_05585.computableInPolyTime_isPPSBool`,
  `Papers.arxiv_2401_05585.computableInPolyTime_isEtaSimpleBool`,
  `Papers.arxiv_2401_05585.computableInPolyTime_isInitBoundedBool`: polynomial-time syntactic
  validation of progressing $\eta$-simple bounded planning scenarios.
* `Papers.arxiv_2401_05585.computableInPolyTime_groundTerm_subterms`,
  `Papers.arxiv_2401_05585.computableInPolyTime_term_substAssoc`,
  `Papers.arxiv_2401_05585.computableInPolyTime_nextFreshIdx`: polynomial-time core term and
  canonical fresh-allocation primitives.
-/

public section

namespace Papers.arxiv_2401_05585

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Binary Encodings of Planning Syntax -/

/-- Binary encoding of a first-order variable `FoVar`. -/
enc_structure encFoVar : FoVar where
  baseType : encNat,
  idx : encNat

/-- Binary encoding of a freshable ground constant `GConst`. -/
enc_structure encGConst : GConst where
  baseType : encNat,
  idx : encNat

/-- Inject `PredKind` into `Bool × Bool`. -/
@[expose] def predKindToBits : PredKind → Bool × Bool
  | .time => (false, false)
  | .goal => (false, true)
  | .critical => (true, false)
  | .system => (true, true)

/-- Binary encoding of `PredKind`. -/
@[expose] def encPredKind : PredKind ↪ List Bool :=
  (⟨predKindToBits, fun a b h => by cases a <;> cases b <;> cases h <;> rfl⟩ :
    PredKind ↪ Bool × Bool).trans (encPair encBool encBool)

/-- `PredKind` is finite. -/
instance instFinitePredKind : Finite PredKind :=
  Finite.of_surjective (fun i : Fin 4 =>
    [PredKind.time, .goal, .critical, .system][i]) fun k => by
      cases k
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩

/-- Binary encoding of a constant symbol declaration `ConstDecl`. -/
enc_structure encConstDecl : ConstDecl where
  id : encNat,
  baseType : encNat

/-- Binary encoding of a function symbol declaration `FunDecl`. -/
enc_structure encFunDecl : FunDecl where
  id : encNat,
  argTypes : (encList encNat),
  retType : encNat

/-- Binary encoding of a predicate symbol declaration `PredDecl`. -/
enc_structure encPredDecl : PredDecl where
  id : encNat,
  kind : encPredKind,
  argTypes : (encList encNat)

/-- Binary encoding of a sorted `PlanningAlphabet`. -/
enc_structure encPlanningAlphabet : PlanningAlphabet where
  baseTypes : (encList encNat),
  consts : (encList encConstDecl),
  funs : (encList encFunDecl),
  preds : (encList encPredDecl),
  timePred : encNat

/-- Tuple encoding payload for `TermToken`. -/
abbrev TermTokenTuple := (Bool × Bool) × (FoVar × (ℕ × (ℕ × ℕ)))

/-- Encoding of `TermTokenTuple`. -/
abbrev encTermTokenTuple : TermTokenTuple ↪ List Bool :=
  encPair (encPair encBool encBool)
    (encPair encFoVar (encPair encNat (encPair encNat encNat)))

/-- Convert a `TermToken` into its tagged tuple representation. -/
@[expose] def termTokenToTuple : TermToken → TermTokenTuple
  | .var v => ((false, false), (v, (0, (0, 0))))
  | .const c => ((false, true), (⟨0, 0⟩, (c, (0, 0))))
  | .app f k => ((true, false), (⟨0, 0⟩, (0, (f, k))))

/-- Binary encoding of a preorder Polish `TermToken`. -/
@[expose] def encTermToken : TermToken ↪ List Bool :=
  (⟨termTokenToTuple, fun a b h => by
      cases a <;> cases b <;> simp [termTokenToTuple] at h <;> simp_all⟩ :
    TermToken ↪ TermTokenTuple).trans encTermTokenTuple

/-- Tuple encoding payload for `GroundTermToken`. -/
abbrev GroundTermTokenTuple := (Bool × Bool) × (GConst × (ℕ × (ℕ × ℕ)))

/-- Encoding of `GroundTermTokenTuple`. -/
abbrev encGroundTermTokenTuple : GroundTermTokenTuple ↪ List Bool :=
  encPair (encPair encBool encBool)
    (encPair encGConst (encPair encNat (encPair encNat encNat)))

/-- Convert a `GroundTermToken` into its tagged tuple representation. -/
@[expose] def groundTermTokenToTuple : GroundTermToken → GroundTermTokenTuple
  | .gconst g => ((false, false), (g, (0, (0, 0))))
  | .const c => ((false, true), (⟨0, 0⟩, (c, (0, 0))))
  | .app f k => ((true, false), (⟨0, 0⟩, (0, (f, k))))

/-- Binary encoding of a preorder Polish `GroundTermToken`. -/
@[expose] def encGroundTermToken : GroundTermToken ↪ List Bool :=
  (⟨groundTermTokenToTuple, fun a b h => by
      cases a <;> cases b <;> simp [groundTermTokenToTuple] at h <;> simp_all⟩ :
    GroundTermToken ↪ GroundTermTokenTuple).trans encGroundTermTokenTuple

/-- Binary encoding of a first-order `Term` via its injective preorder Polish token stream. -/
@[expose] def encTerm : Term ↪ List Bool :=
  (⟨Term.tokens, Term.tokens_injective⟩ : Term ↪ List TermToken).trans (encList encTermToken)

/-- Binary encoding of a `GroundTerm` via its injective preorder Polish token stream. -/
@[expose] def encGroundTerm : GroundTerm ↪ List Bool :=
  (⟨GroundTerm.tokens, GroundTerm.tokens_injective⟩ :
    GroundTerm ↪ List GroundTermToken).trans (encList encGroundTermToken)

/-- Binary encoding of an `AtomicFormula`. -/
enc_structure encAtomicFormula : AtomicFormula where
  pred : encNat,
  args : (encList encTerm)

/-- Binary encoding of an `AtomicFact`. -/
enc_structure encAtomicFact : AtomicFact where
  pred : encNat,
  args : (encList encGroundTerm)

/-- Binary encoding of a `TimestampedFormula`. -/
enc_structure encTimestampedFormula : TimestampedFormula where
  atom : encAtomicFormula,
  timeVar : encNat,
  offset : encNat

/-- Binary encoding of a `TimestampedFact`. -/
enc_structure encTimestampedFact : TimestampedFact where
  atom : encAtomicFact,
  timestamp : encNat

/-- Inject `ConstraintKind` into `Bool × Bool`. -/
@[expose] def constraintKindToBits : ConstraintKind → Bool × Bool
  | .gtAdd => (false, false)
  | .gtSub => (false, true)
  | .eqAdd => (true, false)
  | .eqSub => (true, true)

/-- Binary encoding of `ConstraintKind`. -/
@[expose] def encConstraintKind : ConstraintKind ↪ List Bool :=
  (⟨constraintKindToBits, fun a b h => by cases a <;> cases b <;> cases h <;> rfl⟩ :
    ConstraintKind ↪ Bool × Bool).trans (encPair encBool encBool)

/-- `ConstraintKind` is finite. -/
instance instFiniteConstraintKind : Finite ConstraintKind :=
  Finite.of_surjective (fun i : Fin 4 =>
    [ConstraintKind.gtAdd, .gtSub, .eqAdd, .eqSub][i]) fun k => by
      cases k
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩

/-- Binary encoding of a `TimeConstraint`. -/
enc_structure encTimeConstraint : TimeConstraint where
  lhs : encNat,
  rhs : encNat,
  offset : encNat,
  kind : encConstraintKind

/-- Binary encoding of an `InstantaneousRule`. -/
enc_structure encInstantaneousRule : InstantaneousRule where
  globalTimeVar : encNat,
  sideCond : (encList encTimestampedFormula),
  consumed : (encList encTimestampedFormula),
  created : (encList encTimestampedFormula),
  guards : (encList encTimeConstraint)

/-- Convert `Rule` into `Option InstantaneousRule` (`tick ↦ none`, `inst r ↦ some r`). -/
@[expose] def ruleToOption : Rule → Option InstantaneousRule
  | .tick => none
  | .inst r => some r

/-- Convert `Option InstantaneousRule` back into `Rule`. -/
@[expose] def optionToRule : Option InstantaneousRule → Rule
  | none => .tick
  | some r => .inst r

/-- Binary encoding of a timed MSR `Rule`. -/
@[expose] def encRule : Rule ↪ List Bool :=
  (⟨ruleToOption, fun a b h => by
      cases a <;> cases b <;> simp [ruleToOption] at h <;> simp_all⟩ :
    Rule ↪ Option InstantaneousRule).trans (encOption encInstantaneousRule)

/-- Binary encoding of a critical or goal `ConfigSpec` pair. -/
enc_structure encConfigSpec : ConfigSpec where
  facts : (encList encTimestampedFormula),
  guards : (encList encTimeConstraint)

/-- Binary encoding of a `PlanningScenario`. -/
enc_structure encPlanningScenario : PlanningScenario where
  alphabet : encPlanningAlphabet,
  systemRules : (encList encRule),
  goalSpec : (encList encConfigSpec),
  critSpec : (encList encConfigSpec),
  updateRules : (encList encInstantaneousRule),
  initConfig : (encList encTimestampedFact)

/-! ### Encoding Structural Lemmas and General Polynomial-Time Helpers -/

/-- Transfer a `ComputableInPolyTime` certificate across two output functions that produce
identical encoded bit strings on every input. -/
theorem computableInPolyTime_of_word_eq {α β γ : Type*}
    {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : α → β} {g : α → γ}
    (hf : ComputableInPolyTime f encIn encB) (h : ∀ a, encC (g a) = encB (f a)) :
    ComputableInPolyTime g encIn encC := by
  rcases hf with ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩
  exact ⟨t, s, ht, hs, k, S, hfin, tm, fun a => by rw [h a]; exact htm a⟩

/-- `encList` commutes with mapping through an encoding composition. -/
theorem encList_map_trans {α β : Type*} (f : α ↪ β) (encB : β ↪ List Bool) (l : List α) :
    encList (f.trans encB) l = encList encB (l.map f) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [encList_cons, ih]

/-- `encList encGroundTerm L` is bit-for-bit equal to `encList (encList encGroundTermToken)` of
`L.map GroundTerm.tokens`. -/
theorem encList_encGroundTerm_eq (l : List GroundTerm) :
    encList encGroundTerm l = encList (encList encGroundTermToken) (l.map GroundTerm.tokens) :=
  encList_map_trans ⟨GroundTerm.tokens, GroundTerm.tokens_injective⟩ (encList encGroundTermToken) l

/-- `encList encTerm L` is bit-for-bit equal to `encList (encList encTermToken)` of
`L.map Term.tokens`. -/
theorem encList_encTerm_eq (l : List Term) :
    encList encTerm l = encList (encList encTermToken) (l.map Term.tokens) :=
  encList_map_trans ⟨Term.tokens, Term.tokens_injective⟩ (encList encTermToken) l

/-- Binary `max` is computable in polynomial time. -/
theorem computableInPolyTime_binary_max :
    ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2) (encPair encNat encNat) encNat := by
  have h : ComputableInPolyTime (fun p : ℕ × ℕ => if decide (p.1 ≤ p.2) then p.2 else p.1)
      (encPair encNat encNat) encNat :=
    binary_le.ite' (snd encNat encNat) (fst encNat encNat)
  convert h using 1
  funext p
  by_cases hp : p.1 ≤ p.2
  · simp [hp]
  · simp [hp]; omega

/-- Binary addition on computed arguments is computable in polynomial time. -/
theorem computableInPolyTime_binary_add' {γ : Type} {encIn : γ ↪ List Bool}
    {f g : γ → ℕ} (hf : ComputableInPolyTime f encIn encNat)
    (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => f x + g x) encIn encNat :=
  binary_add.comp (hf.prod hg)

/-- `List.contains` on framed lists is computable in polynomial time. -/
theorem computableInPolyTime_contains {γ α : Type} [BEq α] [LawfulBEq α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l : γ → List α} {a : γ → α}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (ha : ComputableInPolyTime a encIn encA) :
    ComputableInPolyTime (fun x => (l x).contains (a x)) encIn encBool := by
  have heq : (fun x => (l x).contains (a x)) = fun x => (l x).any (fun y => y == a x) := by
    funext x
    rw [Bool.eq_iff_iff]
    simp [beq_iff_eq]
  rw [heq]
  exact anyWithInput hl (beq (snd encIn encA) (ha.comp (fst encIn encA)))

/-- `decide l.Nodup` is computable in polynomial time on framed lists. -/
theorem computableInPolyTime_nodupBool {γ α : Type} [DecidableEq α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l : γ → List α} (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => decide (l x).Nodup) encIn encBool := by
  have heq : (fun x => decide (l x).Nodup) = fun x => (l x).all (fun a => (l x).count a == 1) := by
    funext x
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, List.all_eq_true, beq_iff_eq, List.nodup_iff_count_eq_one]
  rw [heq]
  refine allWithInput hl ?_
  have hc : ComputableInPolyTime (fun p : γ × α => (l p.1).count p.2)
      (encPair encIn encA) encUnary :=
    countWithInput (hl.comp (fst encIn encA)) (snd encIn encA)
  exact unary_beq hc (const 1)

private theorem dedup_append_singleton {α : Type*} [DecidableEq α] (u : List α) (a : α) :
    (u ++ [a]).dedup = u.dedup.filter (· != a) ++ [a] := by
  induction u with
  | nil => simp
  | cons y ys ihy =>
    simp only [List.cons_append]
    by_cases hya : y = a
    · subst hya
      have hmem : y ∈ (ys ++ [y]).dedup :=
        List.mem_dedup.mpr (List.mem_append_right _ List.mem_cons_self)
      rw [List.dedup_cons_of_mem' hmem, ihy]
      by_cases hyys : y ∈ ys
      · rw [List.dedup_cons_of_mem' (List.mem_dedup.mpr hyys)]
      · rw [List.dedup_cons_of_notMem hyys, List.filter_cons, bne_self_eq_false]
        rfl
    · have hmem_iff : y ∈ ys ++ [a] ↔ y ∈ ys := by
        simp [List.mem_append, hya]
      by_cases hyys : y ∈ ys
      · rw [List.dedup_cons_of_mem' (List.mem_dedup.mpr (hmem_iff.mpr hyys)),
          List.dedup_cons_of_mem' (List.mem_dedup.mpr hyys), ihy]
      · have hnot : y ∉ ys ++ [a] := mt hmem_iff.mp hyys
        rw [List.dedup_cons_of_notMem hnot, List.dedup_cons_of_notMem hyys, ihy,
          List.filter_cons, bne_iff_ne.mpr hya]
        simp only [↓reduceIte, List.cons_append]

private theorem foldl_dedup_eq {α : Type*} [DecidableEq α] (l acc : List α) :
    l.foldl (fun acc x => if acc.contains x then acc else x :: acc) acc =
      l.reverse.dedup.filter (fun x => !acc.contains x) ++ acc := by
  induction l generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.reverse_cons, dedup_append_singleton,
      List.filter_append, List.filter_cons, List.filter_nil, List.filter_filter]
    rw [ih]
    by_cases hmem : a ∈ acc
    · have hct : acc.contains a = true := List.contains_iff_mem.mpr hmem
      simp only [hct, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.append_nil]
      congr 1
      refine List.filter_congr fun x _ => ?_
      by_cases hxa : x = a
      · subst hxa; simp [hmem]
      · simp [bne_iff_ne.mpr hxa]
    · have hct : acc.contains a = false := by
        rw [Bool.eq_false_iff]; intro h; exact hmem (List.contains_iff_mem.mp h)
      simp only [hct, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      rw [List.append_assoc, List.singleton_append]
      congr 1
      refine List.filter_congr fun x _ => ?_
      by_cases hxa : x = a <;> simp [hxa]

private theorem dedup_eq_foldl_reverse {α : Type*} [DecidableEq α] (l : List α) :
    l.dedup = l.reverse.foldl (fun acc x => if acc.contains x then acc else x :: acc) [] := by
  have h := foldl_dedup_eq l.reverse []
  simp only [List.reverse_reverse, List.contains_nil, Bool.not_false, List.filter_true,
    List.append_nil] at h
  exact h.symm

private theorem length_encList_foldl_dedup_le {α : Type*} [DecidableEq α]
    (encA : α ↪ List Bool) (l acc : List α) :
    (encList encA (l.foldl (fun acc x => if acc.contains x then acc else x :: acc) acc)).length ≤
      (encList encA acc).length + (encList encA l).length := by
  induction l generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, encList_cons, List.length_append, length_frame]
    split_ifs
    · exact (ih acc).trans (by omega)
    · have h := ih (a :: acc)
      simp only [encList_cons, List.length_append, length_frame] at h
      omega

/-- `List.dedup` is computable in polynomial time on framed lists. -/
theorem computableInPolyTime_dedup {γ α : Type} [DecidableEq α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l : γ → List α} (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => (l x).dedup) encIn (encList encA) := by
  have heq : (fun x => (l x).dedup) =
      fun x => (l x).reverse.foldl (fun acc a => if acc.contains a then acc else a :: acc) [] :=
    funext fun x => dedup_eq_foldl_reverse (l x)
  rw [heq]
  have hstep : ComputableInPolyTime
      (fun p : List α × α => if p.1.contains p.2 then p.1 else p.2 :: p.1)
      (encPair (encList encA) encA) (encList encA) :=
    (computableInPolyTime_contains (fst (encList encA) encA) (snd (encList encA) encA)).ite'
      (fst (encList encA) encA)
      ((cons encA).comp ((snd (encList encA) encA).prod (fst (encList encA) encA)))
  refine foldl' ((listReverse encA).comp hl) (const []) hstep
    (B := fun x => (encList encA (l x)).length) hl.polyBounded_length fun x i _ => ?_
  have h := length_encList_foldl_dedup_le encA ((l x).reverse.take i) []
  simp only [encList_nil, List.length_nil, Nat.zero_add] at h
  exact h.trans ((length_encList_take_le encA (l x).reverse i).trans (by simp))

/-- Convert a binary natural `k` to a unary `Option ℕ` capped at a unary bound `cap`:
returns `some k` when `k ≤ cap` and `none` otherwise. -/
@[expose] def capBinaryToUnary (cap k : ℕ) : Option ℕ :=
  (List.range (cap + 1)).find? fun j => j == k

/-- Specification of `capBinaryToUnary`. -/
theorem capBinaryToUnary_eq (cap k : ℕ) :
    capBinaryToUnary cap k = if k ≤ cap then some k else none := by
  unfold capBinaryToUnary
  split_ifs with h
  · cases hf : (List.range (cap + 1)).find? (fun j => j == k) with
    | none =>
      have := List.find?_eq_none.mp hf k (List.mem_range.mpr (by omega))
      simp at this
    | some j =>
      have hj : j = k := beq_iff_eq.mp (List.find?_some (p := fun j => j == k) hf)
      rw [hj]
  · rw [List.find?_eq_none]
    intro j hj
    have hlt : j < cap + 1 := List.mem_range.mp hj
    simp [show j ≠ k by omega]

/-- `capBinaryToUnary` is computable in polynomial time (`encUnary × encNat → Option encUnary`). -/
theorem computableInPolyTime_capBinaryToUnary :
    ComputableInPolyTime (fun p : ℕ × ℕ => capBinaryToUnary p.1 p.2)
      (encPair encUnary encNat) (encOption encUnary) := by
  unfold capBinaryToUnary
  have hrange : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (p.1 + 1))
      (encPair encUnary encNat) (encList encUnary) :=
    range.comp (unary_succ.comp (fst encUnary encNat))
  refine findWithInput hrange ?_
  exact beq (unary_to_binary.comp (snd (encPair encUnary encNat) encUnary))
    ((snd encUnary encNat).comp (fst (encPair encUnary encNat) encUnary))

/-- Binary-indexed optional lookup `l[k]?` on framed lists is computable in polynomial time. -/
theorem computableInPolyTime_getElem?_binary {γ α : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l : γ → List α} {k : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => (l x)[k x]?) encIn (encOption encA) := by
  have heq : (fun x => (l x)[k x]?) = fun x => ((l x).map some).getD (k x) none := by
    funext x
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (l x)[k x]? <;> rfl
  rw [heq]
  exact listGetD_binary none (mapWithInput hl ((optionSome encA).comp (snd encIn encA))) hk

/-- Single fold step of `removeOne`: skips the first element equal to `x`. -/
@[expose] def removeOneStep {α : Type*} [DecidableEq α] (x : α) (acc : Bool × List α) (y : α) :
    Bool × List α :=
  if !acc.1 && y == x then (true, acc.2) else (acc.1, y :: acc.2)

/-- Remove the first occurrence of `x` from `l`, returning `none` if `x ∉ l`. -/
@[expose] def removeOne {α : Type*} [DecidableEq α] (x : α) (l : List α) : Option (List α) :=
  let st := l.foldl (removeOneStep x) (false, [])
  if st.1 then some st.2.reverse else none

private theorem foldl_removeOne_spec {α : Type*} [DecidableEq α] (x : α) (l : List α)
    (found : Bool) (rev : List α) :
    let st := l.foldl (removeOneStep x) (found, rev)
    (found = true → st = (true, l.reverse ++ rev)) ∧
    (found = false →
      (x ∈ l → st.1 = true ∧ (st.2.reverse : Multiset α) = (rev.reverse : Multiset α) +
        ((l : Multiset α) - {x})) ∧
      (x ∉ l → st = (false, l.reverse ++ rev))) := by
  induction l generalizing found rev with
  | nil =>
    cases found <;> simp
  | cons a as ih =>
    simp only [List.foldl_cons]
    constructor
    · intro hf
      subst hf
      simp only [removeOneStep, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have := (ih true (a :: rev)).1 rfl
      simpa [List.reverse_cons, List.append_assoc] using this
    · intro hf
      subst hf
      by_cases hax : a = x
      · subst hax
        simp only [removeOneStep, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        have h1 := (ih true rev).1 rfl
        refine ⟨fun _ => ?_, fun hnot => absurd List.mem_cons_self hnot⟩
        rw [h1]
        refine ⟨rfl, ?_⟩
        ext y
        simp only [List.reverse_append, List.reverse_reverse, Multiset.coe_count,
          Multiset.count_add, Multiset.count_sub, Multiset.count_singleton, List.count_append,
          List.count_cons]
        by_cases hy : y = a
        · subst hy; simp
        · have hya : a ≠ y := Ne.symm hy
          simp [hy, hya]
      · have hbeq : (a == x) = false := beq_false_of_ne hax
        simp only [removeOneStep, Bool.not_false, hbeq, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte]
        have ⟨hmem_ih, hnot_ih⟩ := (ih false (a :: rev)).2 rfl
        constructor
        · intro hmem
          have hmem_as : x ∈ as := by
            rcases List.mem_cons.mp hmem with rfl | h'
            · exact absurd rfl hax
            · exact h'
          obtain ⟨h1, h2⟩ := hmem_ih hmem_as
          refine ⟨h1, ?_⟩
          rw [h2]
          ext y
          simp only [List.reverse_cons, Multiset.coe_count, Multiset.count_add, Multiset.count_sub,
            Multiset.count_singleton, List.count_append, List.count_cons, List.count_nil]
          have hxpos : 1 ≤ as.count x := List.count_pos_iff.mpr hmem_as
          by_cases hyx : y = x
          · subst hyx; simp [hax]
          · simp [hyx]; omega
        · intro hnot
          have hnot_as : x ∉ as := fun h => hnot (List.mem_cons_of_mem _ h)
          have h1 := hnot_ih hnot_as
          simpa [List.reverse_cons, List.append_assoc] using h1

private theorem length_encList_foldl_removeOne_le {α : Type*} [DecidableEq α]
    (encA : α ↪ List Bool) (x : α) (l : List α) (found : Bool) (rev : List α) :
    (encList encA (l.foldl (removeOneStep x) (found, rev)).2).length ≤
      (encList encA rev).length + (encList encA l).length := by
  induction l generalizing found rev with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, removeOneStep, encList_cons, List.length_append, length_frame]
    split_ifs
    · exact (ih true rev).trans (by omega)
    · have h := ih found (a :: rev)
      simp only [encList_cons, List.length_append, length_frame] at h
      omega

/-- Soundness of `removeOne`: if `removeOne x l = some rem`, then `x ∈ l` and `↑rem = ↑l - {x}`. -/
theorem removeOne_eq_some_spec {α : Type*} [DecidableEq α] {x : α} {l rem : List α}
    (h : removeOne x l = some rem) :
    x ∈ l ∧ (rem : Multiset α) = (l : Multiset α) - {x} := by
  unfold removeOne at h
  have ⟨hmem, hnot⟩ := (foldl_removeOne_spec x l false []).2 rfl
  by_cases hx : x ∈ l
  · obtain ⟨ht, hms⟩ := hmem hx
    simp only [ht, ↓reduceIte, Option.some.injEq] at h
    subst h
    simp only [List.reverse_nil, Multiset.coe_nil, zero_add] at hms
    exact ⟨hx, hms⟩
  · have hf := hnot hx
    rw [hf] at h
    cases h

/-- `removeOne x l` succeeds iff `x ∈ l`. -/
theorem removeOne_isSome_iff {α : Type*} [DecidableEq α] (x : α) (l : List α) :
    (removeOne x l).isSome ↔ x ∈ l := by
  constructor
  · intro h
    obtain ⟨rem, hrem⟩ := Option.isSome_iff_exists.mp h
    exact (removeOne_eq_some_spec hrem).1
  · intro hx
    unfold removeOne
    have ⟨ht, _⟩ := ((foldl_removeOne_spec x l false []).2 rfl).1 hx
    simp only [ht, ↓reduceIte, Option.isSome_some]

/-- `removeOne` does not increase the encoded list length. -/
theorem length_encList_removeOne_le {α : Type*} [DecidableEq α] (encA : α ↪ List Bool)
    {x : α} {l rem : List α} (h : removeOne x l = some rem) :
    (encList encA rem).length ≤ (encList encA l).length := by
  unfold removeOne at h
  dsimp only at h
  split_ifs at h with h1
  · injection h with hrem
    subst hrem
    rw [length_encList_reverse]
    have hb := length_encList_foldl_removeOne_le encA x l false []
    simpa using hb

/-- `removeOne` is computable in polynomial time. -/
theorem computableInPolyTime_removeOne {α : Type} [DecidableEq α] (encA : α ↪ List Bool) :
    ComputableInPolyTime (fun p : α × List α => removeOne p.1 p.2)
      (encPair encA (encList encA)) (encOption (encList encA)) := by
  unfold removeOne
  have hstep : ComputableInPolyTime
      (fun q : (α × (Bool × List α)) × α => removeOneStep q.1.1 q.1.2 q.2)
      (encPair (encPair encA (encPair encBool (encList encA))) encA)
      (encPair encBool (encList encA)) := by
    unfold removeOneStep
    have hq1 := fst (encPair encA (encPair encBool (encList encA))) encA
    have hq2 := snd (encPair encA (encPair encBool (encList encA))) encA
    have hx := hq1.fst'
    have hacc := hq1.snd'
    have hcond : ComputableInPolyTime
        (fun q : (α × (Bool × List α)) × α => !q.1.2.1 && q.2 == q.1.1)
        (encPair (encPair encA (encPair encBool (encList encA))) encA) encBool :=
      bool_and.comp ((bool_not.comp hacc.fst').prod (beq hq2 hx))
    exact hcond.ite' ((const true).prod hacc.snd')
      (hacc.fst'.prod ((cons encA).comp (hq2.prod hacc.snd')))
  have hfold : ComputableInPolyTime
      (fun p : α × List α => p.2.foldl (removeOneStep p.1) (false, []))
      (encPair encA (encList encA)) (encPair encBool (encList encA)) :=
    foldlWith (step := removeOneStep) (fst encA (encList encA)) (snd encA (encList encA))
      (const (false, [])) hstep
      (B := fun p => 3 + (encList encA p.2).length)
      ((PolyBounded.const 3).add (snd encA (encList encA)).polyBounded_length)
      (fun p i _ => by
        rw [length_encPair]
        have hb := length_encList_foldl_removeOne_le encA p.1 (p.2.take i) false []
        have ht := length_encList_take_le encA p.2 i
        simp only [encBool_apply, List.length_singleton, encList_nil, List.length_nil,
          Nat.zero_add] at hb ⊢
        omega)
  exact hfold.fst'.ite' ((optionSome (encList encA)).comp ((listReverse encA).comp hfold.snd'))
    (const none)

/-- Remove a subbag `pre` from a list `S`, returning `some rem` iff `(pre : Multiset α) ≤ ↑S`. -/
@[expose] def subbagRemove {α : Type*} [DecidableEq α] (S pre : List α) : Option (List α) :=
  pre.foldl (fun o x => o.elim none fun cur => removeOne x cur) (some S)

private theorem subbagRemove_foldl_none {α : Type*} [DecidableEq α] (pre : List α) :
    pre.foldl (fun o x => o.elim none fun cur => removeOne x cur) none = none := by
  induction pre with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Exact `Multiset` specification of `subbagRemove`. -/
theorem subbagRemove_eq_some_spec {α : Type*} [DecidableEq α] {S pre rem : List α}
    (h : subbagRemove S pre = some rem) :
    (pre : Multiset α) ≤ (S : Multiset α) ∧
    (rem : Multiset α) = (S : Multiset α) - (pre : Multiset α) := by
  unfold subbagRemove at h
  induction pre generalizing S with
  | nil =>
    simp only [List.foldl_nil, Option.some.injEq] at h
    subst h
    simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Option.elim_some] at h
    cases hr : removeOne x S with
    | none =>
      rw [hr, subbagRemove_foldl_none] at h
      cases h
    | some S1 =>
      rw [hr] at h
      obtain ⟨hx, hms1⟩ := removeOne_eq_some_spec hr
      obtain ⟨hle, hms2⟩ := ih h
      rw [hms1] at hle hms2
      refine ⟨Multiset.le_iff_count.mpr fun y => ?_, ?_⟩
      · have hy := Multiset.le_iff_count.mp hle y
        simp only [Multiset.coe_count, Multiset.count_sub, Multiset.count_singleton] at hy ⊢
        have hxpos : 1 ≤ S.count x := List.count_pos_iff.mpr hx
        rw [List.count_cons]
        by_cases hxy : y = x
        · subst hxy
          simp only [↓reduceIte, beq_self_eq_true] at hy ⊢
          omega
        · have hyx : x ≠ y := Ne.symm hxy
          simp_all
      · ext y
        have hy := congrArg (Multiset.count y) hms2
        simp only [Multiset.coe_count, Multiset.count_sub, Multiset.count_singleton] at hy ⊢
        rw [List.count_cons]
        by_cases hxy : y = x
        · subst hxy
          simp only [↓reduceIte, beq_self_eq_true] at hy ⊢
          omega
        · have hyx : x ≠ y := Ne.symm hxy
          simp_all

/-- `subbagRemove S pre` succeeds iff `(pre : Multiset α) ≤ (S : Multiset α)`. -/
theorem subbagRemove_isSome_iff {α : Type*} [DecidableEq α] (S pre : List α) :
    (subbagRemove S pre).isSome ↔ (pre : Multiset α) ≤ (S : Multiset α) := by
  constructor
  · intro h
    obtain ⟨rem, hrem⟩ := Option.isSome_iff_exists.mp h
    exact (subbagRemove_eq_some_spec hrem).1
  · intro hle
    unfold subbagRemove
    induction pre generalizing S with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, Option.elim_some]
      have hx : x ∈ S := by
        have hmem : x ∈ ((x :: xs : List α) : Multiset α) :=
          Multiset.mem_coe.mpr List.mem_cons_self
        exact Multiset.mem_coe.mp (Multiset.mem_of_le hle hmem)
      obtain ⟨S1, hS1⟩ := Option.isSome_iff_exists.mp ((removeOne_isSome_iff x S).mpr hx)
      rw [hS1]
      obtain ⟨_, hms1⟩ := removeOne_eq_some_spec hS1
      apply ih
      rw [hms1]
      refine Multiset.le_iff_count.mpr fun y => ?_
      have hy := Multiset.le_iff_count.mp hle y
      simp only [Multiset.coe_count, Multiset.count_sub, Multiset.count_singleton] at hy ⊢
      rw [List.count_cons] at hy
      by_cases hxy : y = x <;> simp_all <;> omega

/-- `subbagRemove` does not increase the encoded list length. -/
theorem length_encList_subbagRemove_le {α : Type*} [DecidableEq α] (encA : α ↪ List Bool)
    (S pre : List α) :
    (encOption (encList encA) (subbagRemove S pre)).length ≤
      (encList encA S).length + 1 := by
  unfold subbagRemove
  induction pre generalizing S with
  | nil => simp [encOption]
  | cons x xs ih =>
    simp only [List.foldl_cons, Option.elim_some]
    cases hr : removeOne x S with
    | none => rw [subbagRemove_foldl_none]; simp [encOption]
    | some S1 =>
      have h1 := length_encList_removeOne_le encA hr
      exact (ih S1).trans (by omega)

/-- `subbagRemove` is computable in polynomial time. -/
theorem computableInPolyTime_subbagRemove {α : Type} [DecidableEq α] (encA : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × List α => subbagRemove p.1 p.2)
      (encPair (encList encA) (encList encA)) (encOption (encList encA)) := by
  unfold subbagRemove
  have hstep : ComputableInPolyTime
      (fun p : Option (List α) × α => p.1.elim none fun cur => removeOne p.2 cur)
      (encPair (encOption (encList encA)) encA) (encOption (encList encA)) :=
    optionElimWithInput (fst (encOption (encList encA)) encA) (const none)
      ((computableInPolyTime_removeOne encA).comp
        (((snd (encOption (encList encA)) encA).comp
            (fst (encPair (encOption (encList encA)) encA) (encList encA))).prod
          (snd (encPair (encOption (encList encA)) encA) (encList encA))))
  refine foldl' (snd (encList encA) (encList encA))
    ((optionSome (encList encA)).comp (fst (encList encA) (encList encA))) hstep
    (B := fun p => (encList encA p.1).length + 1)
    ((fst (encList encA) (encList encA)).polyBounded_length.add (.const 1)) fun p i _ => ?_
  exact length_encList_subbagRemove_le encA p.1 (p.2.take i)

/-! ### Polynomial-Time Primitives for Encoded Inductive Types and Terms -/

/-- `termTokenToTuple` is computable in polynomial time (identity on encoded words). -/
theorem computableInPolyTime_termTokenToTuple :
    ComputableInPolyTime termTokenToTuple encTermToken encTermTokenTuple :=
  of_eq fun _ => rfl

/-- `groundTermTokenToTuple` is computable in polynomial time (identity on encoded words). -/
theorem computableInPolyTime_groundTermTokenToTuple :
    ComputableInPolyTime groundTermTokenToTuple encGroundTermToken encGroundTermTokenTuple :=
  of_eq fun _ => rfl

/-- Constructor `GroundTermToken.gconst` is computable in polynomial time. -/
theorem computableInPolyTime_gtt_gconst :
    ComputableInPolyTime GroundTermToken.gconst encGConst encGroundTermToken :=
  (((const (false, false)).prod
    (id'.prod ((const 0).prod (const (0, 0))))) :
      ComputableInPolyTime _ encGConst encGroundTermTokenTuple).of_enc_eq fun _ => rfl

/-- Constructor `GroundTermToken.const` is computable in polynomial time. -/
theorem computableInPolyTime_gtt_const :
    ComputableInPolyTime GroundTermToken.const encNat encGroundTermToken :=
  (((const (false, true)).prod
    ((const (⟨0, 0⟩ : GConst)).prod (id'.prod (const (0, 0))))) :
      ComputableInPolyTime _ encNat encGroundTermTokenTuple).of_enc_eq fun _ => rfl

/-- Constructor `GroundTermToken.app` is computable in polynomial time. -/
theorem computableInPolyTime_gtt_app :
    ComputableInPolyTime (fun p : ℕ × ℕ => GroundTermToken.app p.1 p.2)
      (encPair encNat encNat) encGroundTermToken :=
  (((const (true, false)).prod
    ((const (⟨0, 0⟩ : GConst)).prod ((const 0).prod id'))) :
      ComputableInPolyTime _ (encPair encNat encNat) encGroundTermTokenTuple).of_enc_eq
    fun _ => rfl

/-- Case elimination on `TermToken` with a captured input is computable in polynomial time. -/
theorem computableInPolyTime_termTokenElim {γ β : Type}
    {encIn : γ ↪ List Bool} {encB : β ↪ List Bool}
    {tok : γ → TermToken}
    {fVar : γ → FoVar → β} {fConst : γ → ℕ → β} {fApp : γ → ℕ → ℕ → β}
    (htok : ComputableInPolyTime tok encIn encTermToken)
    (hVar : ComputableInPolyTime (fun p : γ × FoVar => fVar p.1 p.2)
      (encPair encIn encFoVar) encB)
    (hConst : ComputableInPolyTime (fun p : γ × ℕ => fConst p.1 p.2)
      (encPair encIn encNat) encB)
    (hApp : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => fApp p.1 p.2.1 p.2.2)
      (encPair encIn (encPair encNat encNat)) encB) :
    ComputableInPolyTime (fun x => match tok x with
      | .var v => fVar x v
      | .const c => fConst x c
      | .app f k => fApp x f k) encIn encB := by
  have htup : ComputableInPolyTime (fun x => termTokenToTuple (tok x)) encIn encTermTokenTuple :=
    computableInPolyTime_termTokenToTuple.comp htok
  have h1 : ComputableInPolyTime
      (fun x =>
        if (termTokenToTuple (tok x)).1 == (false, false) then
          fVar x (termTokenToTuple (tok x)).2.1
        else if (termTokenToTuple (tok x)).1 == (false, true) then
          fConst x (termTokenToTuple (tok x)).2.2.1
        else
          fApp x (termTokenToTuple (tok x)).2.2.2.1 (termTokenToTuple (tok x)).2.2.2.2)
      encIn encB :=
    (beq htup.fst' (const (false, false))).ite'
      (hVar.comp (id'.prod htup.snd'.fst'))
      ((beq htup.fst' (const (false, true))).ite'
        (hConst.comp (id'.prod htup.snd'.snd'.fst'))
        (hApp.comp (id'.prod htup.snd'.snd'.snd')))
  convert h1 using 1
  funext x
  cases tok x <;> rfl

/-- Case elimination on `GroundTermToken` with a captured input is computable in polynomial time. -/
theorem computableInPolyTime_groundTermTokenElim {γ β : Type}
    {encIn : γ ↪ List Bool} {encB : β ↪ List Bool}
    {tok : γ → GroundTermToken}
    {fGConst : γ → GConst → β} {fConst : γ → ℕ → β} {fApp : γ → ℕ → ℕ → β}
    (htok : ComputableInPolyTime tok encIn encGroundTermToken)
    (hGConst : ComputableInPolyTime (fun p : γ × GConst => fGConst p.1 p.2)
      (encPair encIn encGConst) encB)
    (hConst : ComputableInPolyTime (fun p : γ × ℕ => fConst p.1 p.2)
      (encPair encIn encNat) encB)
    (hApp : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => fApp p.1 p.2.1 p.2.2)
      (encPair encIn (encPair encNat encNat)) encB) :
    ComputableInPolyTime (fun x => match tok x with
      | .gconst g => fGConst x g
      | .const c => fConst x c
      | .app f k => fApp x f k) encIn encB := by
  have htup : ComputableInPolyTime (fun x => groundTermTokenToTuple (tok x))
      encIn encGroundTermTokenTuple :=
    computableInPolyTime_groundTermTokenToTuple.comp htok
  have h1 : ComputableInPolyTime
      (fun x =>
        if (groundTermTokenToTuple (tok x)).1 == (false, false) then
          fGConst x (groundTermTokenToTuple (tok x)).2.1
        else if (groundTermTokenToTuple (tok x)).1 == (false, true) then
          fConst x (groundTermTokenToTuple (tok x)).2.2.1
        else
          fApp x (groundTermTokenToTuple (tok x)).2.2.2.1
            (groundTermTokenToTuple (tok x)).2.2.2.2)
      encIn encB :=
    (beq htup.fst' (const (false, false))).ite'
      (hGConst.comp (id'.prod htup.snd'.fst'))
      ((beq htup.fst' (const (false, true))).ite'
        (hConst.comp (id'.prod htup.snd'.snd'.fst'))
        (hApp.comp (id'.prod htup.snd'.snd'.snd')))
  convert h1 using 1
  funext x
  cases tok x <;> rfl

/-- `Term.tokens` is computable in polynomial time (identity on encoded words). -/
@[fun_prop]
theorem computableInPolyTime_term_tokens :
    ComputableInPolyTime Term.tokens encTerm (encList encTermToken) :=
  of_eq fun _ => rfl

/-- `GroundTerm.tokens` is computable in polynomial time (identity on encoded words). -/
@[fun_prop]
theorem computableInPolyTime_groundTerm_tokens :
    ComputableInPolyTime GroundTerm.tokens encGroundTerm (encList encGroundTermToken) :=
  of_eq fun _ => rfl

/-- `GroundTerm.gconst` constructor is computable in polynomial time. -/
theorem computableInPolyTime_groundTerm_gconst :
    ComputableInPolyTime GroundTerm.gconst encGConst encGroundTerm := by
  have h : ComputableInPolyTime (fun g : GConst => [GroundTermToken.gconst g])
      encGConst (encList encGroundTermToken) :=
    cons' computableInPolyTime_gtt_gconst (const [])
  exact h.of_enc_eq fun _ => rfl

/-- `GroundTerm.size` is computable in polynomial time (in unary). -/
@[fun_prop]
theorem computableInPolyTime_groundTerm_size_unary :
    ComputableInPolyTime GroundTerm.size encGroundTerm encUnary :=
  (length_list encGroundTermToken).comp computableInPolyTime_groundTerm_tokens

/-- `Term.foVars` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_term_foVars :
    ComputableInPolyTime Term.foVars encTerm (encList encFoVar) := by
  have heq : Term.foVars = fun t : Term => t.tokens.flatMap fun
      | .var v => [v]
      | .const _ => []
      | .app _ _ => [] := by
    funext t
    rw [Term.foVars_eq_filterMap]
    induction t.tokens with
    | nil => rfl
    | cons tok rest ih => cases tok <;> simp [ih]
  rw [heq]
  refine flatMapWithInput computableInPolyTime_term_tokens ?_
  exact computableInPolyTime_termTokenElim (snd encTerm encTermToken)
    (cons' (snd (encPair encTerm encTermToken) encFoVar) (const []))
    (const []) (const [])

/-- `GroundTerm.gconsts` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_groundTerm_gconsts :
    ComputableInPolyTime GroundTerm.gconsts encGroundTerm (encList encGConst) := by
  have heq : GroundTerm.gconsts = fun a : GroundTerm => a.tokens.flatMap fun
      | .gconst g => [g]
      | .const _ => []
      | .app _ _ => [] := by
    funext a
    rw [GroundTerm.gconsts_eq_filterMap]
    induction a.tokens with
    | nil => rfl
    | cons tok rest ih => cases tok <;> simp [ih]
  rw [heq]
  refine flatMapWithInput computableInPolyTime_groundTerm_tokens ?_
  exact computableInPolyTime_groundTermTokenElim (snd encGroundTerm encGroundTermToken)
    (cons' (snd (encPair encGroundTerm encGroundTermToken) encGConst) (const []))
    (const []) (const [])

/-! ### Polynomial-Time Polish Subterm Extraction for `GroundTerm.subterms` -/

/-- Single fold step of `polishTakeBounded`: tracks remaining open term slots up to `maxRem`. -/
@[expose] def polishStep (maxRem : ℕ) (st : ℕ × List GroundTermToken) (tok : GroundTermToken) :
    ℕ × List GroundTermToken :=
  if st.1 == 0 then st
  else match tok with
    | .gconst g => (st.1 - 1, GroundTermToken.gconst g :: st.2)
    | .const c => (st.1 - 1, GroundTermToken.const c :: st.2)
    | .app f k =>
      match capBinaryToUnary maxRem k with
      | none => (0, st.2)
      | some ku =>
        if st.1 - 1 + ku ≤ maxRem then
          (st.1 - 1 + ku, GroundTermToken.app f k :: st.2)
        else (0, st.2)

/-- Bounded Polish prefix extractor: scans `l`, starting with `rem = 1` open term slots and
accumulating tokens until `rem = 0`, capping `rem` at `maxRem`. -/
@[expose] def polishTakeBounded (maxRem : ℕ) (l : List GroundTermToken) :
    List GroundTermToken :=
  (l.foldl (polishStep maxRem) (1, [])).2.reverse

private theorem foldl_polish_zero (maxRem : ℕ) (l acc : List GroundTermToken) :
    l.foldl (polishStep maxRem) (0, acc) = (0, acc) := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.foldl_cons, polishStep, beq_self_eq_true, ↓reduceIte]
    exact ih

private theorem foldl_polish_term (maxRem : ℕ) (a : GroundTerm) :
    ∀ (rem : ℕ) (acc : List GroundTermToken),
      rem + a.tokens.length ≤ maxRem →
      a.tokens.foldl (polishStep maxRem) (rem + 1, acc) = (rem, a.tokens.reverse ++ acc) := by
  match a with
  | .gconst g =>
    intro rem acc _
    simp [polishStep]
  | .const c =>
    intro rem acc _
    simp [polishStep]
  | .app f args =>
    intro rem acc hbound
    simp only [GroundTerm.tokens_app, List.foldl_cons]
    have hstep0 : polishStep maxRem (rem + 1, acc) (.app f args.length) =
        (rem + args.length, .app f args.length :: acc) := by
      have hargs_le_sum : args.length ≤ (args.map fun x => x.tokens.length).sum := by
        clear hbound
        induction args with
        | nil => simp
        | cons d ds ih =>
          have hpos : 1 ≤ d.tokens.length := by
            cases d <;> simp [GroundTerm.tokens_app]
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          omega
      have hlen_app : (GroundTerm.app f args).tokens.length =
          1 + (args.map fun x => x.tokens.length).sum := by
        simp [GroundTerm.tokens_app, List.length_flatMap]; omega
      have hk_le : args.length ≤ maxRem := by omega
      have hrem_le : rem + args.length ≤ maxRem := by omega
      unfold polishStep
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte,
        Nat.add_sub_cancel, capBinaryToUnary_eq, hk_le, hrem_le]
    rw [hstep0]
    have hlist : ∀ (ds : List GroundTerm) (r : ℕ) (ac : List GroundTermToken),
        (∀ d ∈ ds, d.size < (GroundTerm.app f args).size) →
        r + (ds.map fun x => x.tokens.length).sum ≤ maxRem →
        (ds.flatMap GroundTerm.tokens).foldl (polishStep maxRem) (r + ds.length, ac) =
          (r, (ds.flatMap GroundTerm.tokens).reverse ++ ac) := by
      intro ds
      induction ds with
      | nil => intro r ac _ _; simp
      | cons d ds ihds =>
        intro r ac hsz hbd
        simp only [List.flatMap_cons, List.foldl_append, List.length_cons, List.map_cons,
          List.sum_cons] at hbd ⊢
        have _hd_lt : d.size < (GroundTerm.app f args).size := hsz d List.mem_cons_self
        have hds_le : ds.length ≤ (ds.map fun x => x.tokens.length).sum := by
          clear ihds hsz hbd _hd_lt
          induction ds with
          | nil => simp
          | cons e es ihe =>
            have hp : 1 ≤ e.tokens.length := by cases e <;> simp [GroundTerm.tokens_app]
            simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
        have hr_d : (r + ds.length) + d.tokens.length ≤ maxRem := by omega
        rw [show r + (ds.length + 1) = (r + ds.length) + 1 by omega,
          foldl_polish_term maxRem d (r + ds.length) ac hr_d]
        rw [ihds r (d.tokens.reverse ++ ac) (fun e he => hsz e (List.mem_cons_of_mem _ he))
          (by omega)]
        simp [List.reverse_append, List.append_assoc]
    have hsz : ∀ d ∈ args, d.size < (GroundTerm.app f args).size := by
      intro d hd
      simp only [GroundTerm.size_eq_length_tokens, GroundTerm.tokens_app, List.length_cons,
        List.length_flatMap]
      have hle : d.tokens.length ≤ (args.map fun x => x.tokens.length).sum := by
        clear hbound hstep0 hlist
        induction args with
        | nil => cases hd
        | cons e es ihe =>
          rcases List.mem_cons.mp hd with rfl | h'
          · simp
          · have := ihe h'; simp; omega
      omega
    have hlen_app : (GroundTerm.app f args).tokens.length =
        1 + (args.map fun x => x.tokens.length).sum := by
      simp [GroundTerm.tokens_app, List.length_flatMap]; omega
    rw [hlist args rem (.app f args.length :: acc) hsz (by omega)]
    simp [List.reverse_cons, List.append_assoc]
termination_by a.size

private theorem polishTakeBounded_append (maxRem : ℕ) (a : GroundTerm) (suf : List GroundTermToken)
    (h : a.tokens.length ≤ maxRem) :
    polishTakeBounded maxRem (a.tokens ++ suf) = a.tokens := by
  unfold polishTakeBounded
  rw [List.foldl_append, foldl_polish_term maxRem a 0 [] (by omega), foldl_polish_zero]
  simp

private theorem polishSubtermTokens_eq (maxRem : ℕ) (a : GroundTerm) (suf : List GroundTermToken)
    (h : a.tokens.length ≤ maxRem) :
    ((List.range a.tokens.length).map fun i =>
      polishTakeBounded maxRem ((a.tokens ++ suf).drop i)) =
      a.subterms.map GroundTerm.tokens := by
  match a with
  | .gconst g =>
    simp only [GroundTerm.tokens_gconst, List.length_singleton, List.range_one, List.map_cons,
      List.map_nil, List.drop_zero, GroundTerm.subterms_gconst, List.cons.injEq, and_true]
    exact polishTakeBounded_append maxRem (.gconst g) suf (by simpa using h)
  | .const c =>
    simp only [GroundTerm.tokens_const, List.length_singleton, List.range_one, List.map_cons,
      List.map_nil, List.drop_zero, GroundTerm.subterms_const, List.cons.injEq, and_true]
    exact polishTakeBounded_append maxRem (.const c) suf (by simpa using h)
  | .app f args =>
    have hlen : (GroundTerm.app f args).tokens.length =
        1 + (args.flatMap GroundTerm.tokens).length := by
      simp [GroundTerm.tokens_app]; omega
    rw [GroundTerm.subterms_app, List.map_cons, List.map_flatMap,
      hlen, show 1 + (args.flatMap GroundTerm.tokens).length =
        (args.flatMap GroundTerm.tokens).length + 1 by omega,
      List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simpa using polishTakeBounded_append maxRem (.app f args) suf h
    · simp only [GroundTerm.tokens_app, List.cons_append, Function.comp_def, List.drop_succ_cons]
      have hflat : ∀ (ds : List GroundTerm) (tail : List GroundTermToken),
          (∀ d ∈ ds, d.size < (GroundTerm.app f args).size) →
          (ds.flatMap GroundTerm.tokens).length ≤ maxRem →
          ((List.range (ds.flatMap GroundTerm.tokens).length).map fun i =>
            polishTakeBounded maxRem ((ds.flatMap GroundTerm.tokens ++ tail).drop i)) =
          ds.flatMap (fun d => d.subterms.map GroundTerm.tokens) := by
        intro ds
        induction ds with
        | nil => intro _ _ _; simp
        | cons d ds ihds =>
          intro tail hsz hbd
          simp only [List.flatMap_cons, List.length_append, List.range_add, List.map_append,
            List.map_map, List.append_assoc] at hbd ⊢
          have _hd_lt : d.size < (GroundTerm.app f args).size := hsz d List.mem_cons_self
          congr 1
          · exact polishSubtermTokens_eq maxRem d (ds.flatMap GroundTerm.tokens ++ tail) (by omega)
          · have hdrop : ∀ i,
                (d.tokens ++ (ds.flatMap GroundTerm.tokens ++ tail)).drop (d.tokens.length + i) =
                (ds.flatMap GroundTerm.tokens ++ tail).drop i := fun i => by
              rw [List.drop_append]
              simp
            simp only [Function.comp_def, hdrop]
            exact ihds tail (fun e he => hsz e (List.mem_cons_of_mem _ he)) (by omega)
      have hsz : ∀ d ∈ args, d.size < (GroundTerm.app f args).size := by
        intro d hd
        simp only [GroundTerm.size_eq_length_tokens, GroundTerm.tokens_app, List.length_cons,
          List.length_flatMap]
        have hle : d.tokens.length ≤ (args.map fun x => x.tokens.length).sum := by
          clear h hlen hflat
          induction args with
          | nil => cases hd
          | cons e es ihe =>
            rcases List.mem_cons.mp hd with rfl | h'
            · simp
            · have := ihe h'; simp; omega
        omega
      exact hflat args suf hsz (by omega)
termination_by a.size

private theorem length_polishTakeBounded_state (maxRem : ℕ) (l : List GroundTermToken)
    (r0 : ℕ) (acc0 : List GroundTermToken) (hr0 : r0 ≤ max maxRem 1) :
    let st := l.foldl (polishStep maxRem) (r0, acc0)
    st.1 ≤ max maxRem 1 ∧
    (encList encGroundTermToken st.2).length ≤
      (encList encGroundTermToken acc0).length + (encList encGroundTermToken l).length := by
  induction l generalizing r0 acc0 with
  | nil => simp [hr0]
  | cons tok rest ih =>
    simp only [List.foldl_cons, encList_cons, List.length_append, length_frame]
    by_cases h0 : r0 = 0
    · subst h0
      have hst : polishStep maxRem (0, acc0) tok = (0, acc0) := by simp [polishStep]
      rw [hst]
      have ⟨h1, h2⟩ := ih 0 acc0 (Nat.zero_le _)
      exact ⟨h1, h2.trans (by omega)⟩
    · have hbeq : (r0 == 0) = false := beq_false_of_ne h0
      cases tok with
      | gconst g =>
        have hst : polishStep maxRem (r0, acc0) (.gconst g) = (r0 - 1, .gconst g :: acc0) := by
          simp [polishStep, hbeq]
        rw [hst]
        have ⟨h1, h2⟩ := ih (r0 - 1) (.gconst g :: acc0) (by omega)
        simp only [encList_cons, List.length_append, length_frame] at h2
        exact ⟨h1, by omega⟩
      | const c =>
        have hst : polishStep maxRem (r0, acc0) (.const c) = (r0 - 1, .const c :: acc0) := by
          simp [polishStep, hbeq]
        rw [hst]
        have ⟨h1, h2⟩ := ih (r0 - 1) (.const c :: acc0) (by omega)
        simp only [encList_cons, List.length_append, length_frame] at h2
        exact ⟨h1, by omega⟩
      | app f k =>
        cases hcap : capBinaryToUnary maxRem k with
        | none =>
          have hst : polishStep maxRem (r0, acc0) (.app f k) = (0, acc0) := by
            simp [polishStep, hbeq, hcap]
          rw [hst]
          have ⟨h1, h2⟩ := ih 0 acc0 (Nat.zero_le _)
          exact ⟨h1, h2.trans (by omega)⟩
        | some ku =>
          by_cases hle : r0 - 1 + ku ≤ maxRem
          · have hst : polishStep maxRem (r0, acc0) (.app f k) =
                (r0 - 1 + ku, .app f k :: acc0) := by
              simp [polishStep, hbeq, hcap, hle]
            rw [hst]
            have ⟨h1, h2⟩ := ih (r0 - 1 + ku) (.app f k :: acc0) (by omega)
            simp only [encList_cons, List.length_append, length_frame] at h2
            exact ⟨h1, by omega⟩
          · have hst : polishStep maxRem (r0, acc0) (.app f k) = (0, acc0) := by
              simp [polishStep, hbeq, hcap, hle]
            rw [hst]
            have ⟨h1, h2⟩ := ih 0 acc0 (Nat.zero_le _)
            exact ⟨h1, h2.trans (by omega)⟩

/-- `polishTakeBounded` is computable in polynomial time. -/
theorem computableInPolyTime_polishTakeBounded :
    ComputableInPolyTime (fun p : ℕ × List GroundTermToken => polishTakeBounded p.1 p.2)
      (encPair encUnary (encList encGroundTermToken)) (encList encGroundTermToken) := by
  unfold polishTakeBounded
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × (ℕ × List GroundTermToken)) × GroundTermToken =>
        polishStep q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary (encPair encUnary (encList encGroundTermToken)))
        encGroundTermToken)
      (encPair encUnary (encList encGroundTermToken)) := by
    unfold polishStep
    let encQ := encPair (encPair encUnary (encPair encUnary (encList encGroundTermToken)))
      encGroundTermToken
    have hq1 : ComputableInPolyTime
        (fun q : (ℕ × (ℕ × List GroundTermToken)) × GroundTermToken => q.1)
        encQ (encPair encUnary (encPair encUnary (encList encGroundTermToken))) :=
      fst _ _
    have hq2 : ComputableInPolyTime
        (fun q : (ℕ × (ℕ × List GroundTermToken)) × GroundTermToken => q.2)
        encQ encGroundTermToken :=
      snd _ _
    have hmax := hq1.fst'
    have hst := hq1.snd'
    have hrem := hst.fst'
    have hacc := hst.snd'
    refine (unary_beq hrem (const 0)).ite' hst ?_
    refine computableInPolyTime_groundTermTokenElim hq2 ?_ ?_ ?_
    · have hfst := fst encQ encGConst
      have hsnd := snd encQ encGConst
      exact (unary_sub' (hrem.comp hfst) (const 1)).prod
        (cons' (computableInPolyTime_gtt_gconst.comp hsnd) (hacc.comp hfst))
    · have hfst := fst encQ encNat
      have hsnd := snd encQ encNat
      exact (unary_sub' (hrem.comp hfst) (const 1)).prod
        (cons' (computableInPolyTime_gtt_const.comp hsnd) (hacc.comp hfst))
    · have hfst := fst encQ (encPair encNat encNat)
      have hsnd := snd encQ (encPair encNat encNat)
      have hcap : ComputableInPolyTime
          (fun p : ((ℕ × (ℕ × List GroundTermToken)) × GroundTermToken) × (ℕ × ℕ) =>
            capBinaryToUnary p.1.1.1 p.2.2)
          (encPair encQ (encPair encNat encNat)) (encOption encUnary) :=
        computableInPolyTime_capBinaryToUnary.comp ((hmax.comp hfst).prod hsnd.snd')
      have helim := optionElimWithInput
        (body := fun (p : ((ℕ × (ℕ × List GroundTermToken)) × GroundTermToken) × (ℕ × ℕ))
          (ku : ℕ) =>
          if decide (p.1.1.2.1 - 1 + ku ≤ p.1.1.1) then
            (p.1.1.2.1 - 1 + ku, GroundTermToken.app p.2.1 p.2.2 :: p.1.1.2.2)
          else (0, p.1.1.2.2))
        hcap
        ((const 0).prod (hacc.comp hfst))
        (by
          let encP := encPair (encPair encQ (encPair encNat encNat)) encUnary
          have hp1 : ComputableInPolyTime
              (fun p : (((ℕ × (ℕ × List GroundTermToken)) × GroundTermToken) × (ℕ × ℕ)) × ℕ =>
                p.1) encP (encPair encQ (encPair encNat encNat)) := fst _ _
          have hp2 : ComputableInPolyTime
              (fun p : (((ℕ × (ℕ × List GroundTermToken)) × GroundTermToken) × (ℕ × ℕ)) × ℕ =>
                p.2) encP encUnary := snd _ _
          have hrem' := hrem.comp (hfst.comp hp1)
          have hmax' := hmax.comp (hfst.comp hp1)
          have hacc' := hacc.comp (hfst.comp hp1)
          have hsum : ComputableInPolyTime
              (fun p : (((ℕ × (ℕ × List GroundTermToken)) × GroundTermToken) × (ℕ × ℕ)) × ℕ =>
                p.1.1.1.2.1 - 1 + p.2) encP encUnary :=
            unary_add' (unary_sub' hrem' (const 1)) hp2
          exact (unary_le.comp (hsum.prod hmax')).ite'
            (hsum.prod (cons' (computableInPolyTime_gtt_app.comp (hsnd.comp hp1)) hacc'))
            ((const 0).prod hacc'))
      convert helim using 1
      funext p
      cases capBinaryToUnary p.1.1.1 p.2.2 <;> simp
  have hfold : ComputableInPolyTime
      (fun p : ℕ × List GroundTermToken => p.2.foldl (polishStep p.1) (1, []))
      (encPair encUnary (encList encGroundTermToken))
      (encPair encUnary (encList encGroundTermToken)) := by
    refine foldlWith (step := polishStep) (fst encUnary (encList encGroundTermToken))
      (snd encUnary (encList encGroundTermToken)) (const (1, [])) hstep
      (B := fun p => 2 * (p.1 + 1) + 1 + (encList encGroundTermToken p.2).length)
      ((((PolyBounded.const 2).mul
          ((fst encUnary (encList encGroundTermToken)).polyBounded.add (.const 1))).add
        (.const 1)).add (snd encUnary (encList encGroundTermToken)).polyBounded_length)
      fun p i _ => ?_
    rw [length_encPair]
    have ⟨h1, h2⟩ := length_polishTakeBounded_state p.1 (p.2.take i) 1 [] (by omega)
    have ht := length_encList_take_le encGroundTermToken p.2 i
    simp only [encUnary_apply, List.length_replicate, encList_nil, List.length_nil,
      Nat.zero_add] at h2 ⊢
    omega
  exact (listReverse encGroundTermToken).comp hfold.snd'

/-- `GroundTerm.subterms` is computable in polynomial time under `encGroundTerm`. -/
@[fun_prop]
theorem computableInPolyTime_groundTerm_subterms :
    ComputableInPolyTime GroundTerm.subterms encGroundTerm (encList encGroundTerm) := by
  have htokList : ComputableInPolyTime
      (fun L : List GroundTermToken =>
        (List.range L.length).map fun i => polishTakeBounded L.length (L.drop i))
      (encList encGroundTermToken) (encList (encList encGroundTermToken)) := by
    have hlen : ComputableInPolyTime (fun L : List GroundTermToken => L.length)
        (encList encGroundTermToken) encUnary :=
      length_list encGroundTermToken
    have h1 : ComputableInPolyTime (fun p : List GroundTermToken × ℕ => p.1.length)
        (encPair (encList encGroundTermToken) encUnary) encUnary :=
      hlen.comp' (fst (encList encGroundTermToken) encUnary)
    have h2 : ComputableInPolyTime (fun p : List GroundTermToken × ℕ => p.1.drop p.2)
        (encPair (encList encGroundTermToken) encUnary) (encList encGroundTermToken) :=
      listDropWithInput (fst (encList encGroundTermToken) encUnary)
        (snd (encList encGroundTermToken) encUnary)
    have hbody : ComputableInPolyTime
        (fun p : List GroundTermToken × ℕ => polishTakeBounded p.1.length (p.1.drop p.2))
        (encPair (encList encGroundTermToken) encUnary) (encList encGroundTermToken) :=
      computableInPolyTime_polishTakeBounded.comp' (h1.prod h2)
    exact mapWithInput (range.comp' hlen) hbody
  have htok : ComputableInPolyTime
      (fun a : GroundTerm =>
        (List.range a.tokens.length).map fun i =>
          polishTakeBounded a.tokens.length (a.tokens.drop i))
      encGroundTerm (encList (encList encGroundTermToken)) :=
    htokList.comp' computableInPolyTime_groundTerm_tokens
  exact computableInPolyTime_of_word_eq htok fun a => by
    rw [encList_encGroundTerm_eq, ← polishSubtermTokens_eq a.tokens.length a [] le_rfl]
    simp only [List.append_nil]

/-! ### Semantic API Equations for Cross-Module Encoding Lemmas -/

/-- Expansion equation for `encTermTokenTuple`. -/
theorem encTermTokenTuple_eq (t : TermTokenTuple) :
    encTermTokenTuple t =
      encPair (encPair encBool encBool)
        (encPair encFoVar (encPair encNat (encPair encNat encNat))) t := rfl

/-- Tuple encoding of a variable `TermToken`. -/
theorem termTokenToTuple_var (v : FoVar) :
    termTokenToTuple (.var v) = ((false, false), (v, (0, (0, 0)))) := rfl

/-- Tuple encoding of a constant `TermToken`. -/
theorem termTokenToTuple_const (c : ℕ) :
    termTokenToTuple (.const c) = ((false, true), (⟨0, 0⟩, (c, (0, 0)))) := rfl

/-- Tuple encoding of a function-application `TermToken`. -/
theorem termTokenToTuple_app (f k : ℕ) :
    termTokenToTuple (.app f k) = ((true, false), (⟨0, 0⟩, (0, (f, k)))) := rfl

/-- Expansion equation for `encGroundTermTokenTuple`. -/
theorem encGroundTermTokenTuple_eq (t : GroundTermTokenTuple) :
    encGroundTermTokenTuple t =
      encPair (encPair encBool encBool)
        (encPair encGConst (encPair encNat (encPair encNat encNat))) t := rfl

/-- Tuple encoding of a fresh ground-constant `GroundTermToken`. -/
theorem groundTermTokenToTuple_gconst (g : GConst) :
    groundTermTokenToTuple (.gconst g) = ((false, false), (g, (0, (0, 0)))) := rfl

/-- Tuple encoding of a signature-constant `GroundTermToken`. -/
theorem groundTermTokenToTuple_const (c : ℕ) :
    groundTermTokenToTuple (.const c) = ((false, true), (⟨0, 0⟩, (c, (0, 0)))) := rfl

/-- Tuple encoding of a function-application `GroundTermToken`. -/
theorem groundTermTokenToTuple_app (f k : ℕ) :
    groundTermTokenToTuple (.app f k) = ((true, false), (⟨0, 0⟩, (0, (f, k)))) := rfl

/-- `ruleToOption` maps `Rule.tick` to `none`. -/
theorem ruleToOption_tick : ruleToOption .tick = none := rfl

/-- `ruleToOption` maps `Rule.inst r` to `some r`. -/
theorem ruleToOption_inst (r : InstantaneousRule) : ruleToOption (.inst r) = some r := rfl

end Papers.arxiv_2401_05585

