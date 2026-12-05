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

public import Mathlib.Data.List.Nodup

import Mathlib.Tactic.Linarith

/-!
# Timed MSR Alphabets, Terms, and Ground Terms

First-order sorted planning alphabets, terms, ground terms, preorder Polish token streams,
subterms, ground-constant renaming, and bottom-up type inference for Section 2 of
*Technical Report: Time-Bounded Resilience* (`arXiv:2401.05585`).

## Main definitions

* `Papers.arxiv_2401_05585.PlanningAlphabet`: finite sorted planning alphabet
  $\Sigma_P = \Sigma_G \uplus \Sigma_C \uplus \Sigma_S \uplus \{\mathsf{Time}\}$
  (`def:planning-config`).
* `Papers.arxiv_2401_05585.Term`, `Papers.arxiv_2401_05585.GroundTerm`: first-order terms
  and ground terms with preorder Polish token streams (`tokens`), `size`, `foVars`, `subterms`,
  substitution, and well-typedness (`inferType`, `WellTyped`).
-/

public section

namespace Papers.arxiv_2401_05585

/-! ### Variables, Ground Constants, and Planning Alphabets -/

/-- A first-order variable in $\mathcal{V}_{\mathrm{FO}}$, carrying its base type and index. -/
@[ext]
structure FoVar where
  /-- Base type identifier in $\mathcal{B}$. -/
  baseType : ℕ
  /-- Variable index within its base type. -/
  idx : ℕ
  deriving DecidableEq, Repr

/-- A freshable ground constant in $\mathcal{G}$, carrying its base type and index. -/
@[ext]
structure GConst where
  /-- Base type identifier in $\mathcal{B}$. -/
  baseType : ℕ
  /-- Constant index within its base type. -/
  idx : ℕ
  deriving DecidableEq, Repr

/-- Classification of predicate symbols in a planning alphabet
$\Sigma_P = \Sigma_G \uplus \Sigma_C \uplus \Sigma_S \uplus \{\mathsf{Time}\}$
(Definition `def:planning-config`). -/
inductive PredKind where
  /-- The unique global clock predicate $\mathsf{Time}$. -/
  | time
  /-- A goal predicate symbol in $\Sigma_G$. -/
  | goal
  /-- A critical predicate symbol in $\Sigma_C$. -/
  | critical
  /-- A system predicate symbol in $\Sigma_S$. -/
  | system
  deriving DecidableEq, Repr

/-- Declaration of a constant symbol in $\Sigma_{\mathrm{Cons}}$ with its unique base type. -/
@[ext]
structure ConstDecl where
  /-- Identifier of the constant symbol. -/
  id : ℕ
  /-- Base type of the constant symbol. -/
  baseType : ℕ
  deriving DecidableEq, Repr

/-- Declaration of a function symbol in $\Sigma$ with its arrow type
$b_1 \times \dots \times b_k \to b$. -/
@[ext]
structure FunDecl where
  /-- Identifier of the function symbol. -/
  id : ℕ
  /-- Tuple of argument base types. -/
  argTypes : List ℕ
  /-- Result base type. -/
  retType : ℕ
  deriving DecidableEq, Repr

/-- Declaration of a predicate symbol in $\Sigma_P$ with its partition kind and tuple type
$b_1 \times \dots \times b_k$. -/
@[ext]
structure PredDecl where
  /-- Identifier of the predicate symbol. -/
  id : ℕ
  /-- Partition membership ($\mathsf{Time}$, $\Sigma_G$, $\Sigma_C$, or $\Sigma_S$). -/
  kind : PredKind
  /-- Tuple of argument base types. -/
  argTypes : List ℕ
  deriving DecidableEq, Repr

/-- A finite sorted first-order planning alphabet
$\Sigma_P = \Sigma_G \uplus \Sigma_C \uplus \Sigma_S \uplus \{\mathsf{Time}\}$
together with a finite set of base types $\mathcal{B}$ (Section 2.1 and
Definition `def:planning-config`). -/
@[ext]
structure PlanningAlphabet where
  /-- Finite list of base type identifiers $\mathcal{B}$. -/
  baseTypes : List ℕ
  /-- Constant symbol declarations $\Sigma_{\mathrm{Cons}}$. -/
  consts : List ConstDecl
  /-- Function symbol declarations. -/
  funs : List FunDecl
  /-- Predicate symbol declarations partitioned into $\Sigma_G, \Sigma_C, \Sigma_S, \{\Time\}$. -/
  preds : List PredDecl
  /-- Identifier of the distinguished arity-0 $\mathsf{Time}$ predicate. -/
  timePred : ℕ
  deriving DecidableEq, Repr

namespace PlanningAlphabet

/-- Look up the declaration of constant symbol `c` in `Σ`. -/
@[expose] def findConst (sig : PlanningAlphabet) (c : ℕ) : Option ConstDecl :=
  sig.consts.find? fun d => d.id == c

/-- Look up the declaration of function symbol `f` in `Σ`. -/
@[expose] def findFun (sig : PlanningAlphabet) (f : ℕ) : Option FunDecl :=
  sig.funs.find? fun d => d.id == f

/-- Look up the declaration of predicate symbol `p` in `Σ`. -/
@[expose] def findPred (sig : PlanningAlphabet) (p : ℕ) : Option PredDecl :=
  sig.preds.find? fun d => d.id == p

/-- Look up the `PredKind` of predicate symbol `p` in `Σ`. -/
@[expose] def predKind (sig : PlanningAlphabet) (p : ℕ) : Option PredKind :=
  (sig.findPred p).map PredDecl.kind

/-- Boolean well-formedness check for a planning alphabet: distinct symbol identifiers, all
declared types in `baseTypes`, and a unique arity-0 `time` predicate equal to `timePred`. -/
@[expose] def isWellFormedBool (sig : PlanningAlphabet) : Bool :=
  decide sig.baseTypes.Nodup &&
  decide (sig.consts.map ConstDecl.id).Nodup &&
  decide (sig.funs.map FunDecl.id).Nodup &&
  decide (sig.preds.map PredDecl.id).Nodup &&
  (sig.consts.all fun c => sig.baseTypes.contains c.baseType) &&
  (sig.funs.all fun f =>
    sig.baseTypes.contains f.retType && f.argTypes.all fun b => sig.baseTypes.contains b) &&
  (sig.preds.all fun p =>
    (p.argTypes.all fun b => sig.baseTypes.contains b) &&
    (if p.kind == .time then p.id == sig.timePred && p.argTypes.isEmpty
      else p.id != sig.timePred)) &&
  (sig.preds.any fun p => p.id == sig.timePred && p.kind == .time && p.argTypes.isEmpty)

/-- Propositional well-formedness of a planning alphabet. -/
@[expose] def WellFormed (sig : PlanningAlphabet) : Prop :=
  sig.isWellFormedBool = true

instance : DecidablePred WellFormed := fun sig =>
  inferInstanceAs (Decidable (sig.isWellFormedBool = true))

/-- In a well-formed planning alphabet, `findPred sig sig.timePred` returns the unique arity-0
`.time` predicate declaration. -/
theorem findPred_timePred {sig : PlanningAlphabet} (hsig : sig.WellFormed) :
    sig.findPred sig.timePred = some ⟨sig.timePred, .time, []⟩ := by
  have hwf := hsig
  simp only [WellFormed, isWellFormedBool, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, beq_iff_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hnodup⟩, _⟩, _⟩, _⟩, ⟨p, hp, ⟨hpid, hpkind⟩, hpar⟩⟩
  have hmem : ⟨sig.timePred, .time, []⟩ ∈ sig.preds := by
    have hargs : p.argTypes = [] := List.isEmpty_iff.mp hpar
    rcases p with ⟨id, kind, args⟩
    simp only at hpid hpkind hargs
    subst hpid; subst hpkind; subst hargs
    exact hp
  have hfind : sig.findPred sig.timePred = some ⟨sig.timePred, .time, []⟩ := by
    unfold findPred
    cases h : sig.preds.find? (fun d => d.id == sig.timePred) with
    | none =>
      have := List.find?_eq_none.mp h _ hmem
      simp at this
    | some d =>
      have hd_mem := List.mem_of_find?_eq_some h
      have hd_eq : d.id = sig.timePred :=
        beq_iff_eq.mp (List.find?_some (p := fun x : PredDecl => x.id == sig.timePred) h)
      have heq : d = ⟨sig.timePred, .time, []⟩ := by
        have hinj : ∀ a ∈ sig.preds, ∀ b ∈ sig.preds, a.id = b.id → a = b := by
          clear h hd_mem hd_eq hmem
          generalize sig.preds = l at hnodup
          induction l with
          | nil => intro _ ha; cases ha
          | cons x xs ih =>
            simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
            intro a ha b hb hab
            rcases List.mem_cons.mp ha with rfl | ha' <;>
              rcases List.mem_cons.mp hb with rfl | hb'
            · rfl
            · exact absurd ⟨b, hb', hab.symm⟩ hnodup.1
            · exact absurd ⟨a, ha', hab⟩ hnodup.1
            · exact ih hnodup.2 a ha' b hb' hab
        exact hinj d hd_mem ⟨sig.timePred, .time, []⟩ hmem hd_eq
      rw [heq]
  exact hfind

/-- In a well-formed planning alphabet, a predicate declaration has kind `.time` iff its id is
`sig.timePred`. -/
theorem predKind_eq_time_iff {sig : PlanningAlphabet} (hsig : sig.WellFormed) (p : ℕ) :
    sig.predKind p = some .time ↔ p = sig.timePred := by
  constructor
  · intro h
    unfold predKind findPred at h
    cases hf : sig.preds.find? (fun d => d.id == p) with
    | none => simp [hf] at h
    | some d =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      have hd_mem := List.mem_of_find?_eq_some hf
      have hd_id : d.id = p :=
        beq_iff_eq.mp (List.find?_some (p := fun x : PredDecl => x.id == p) hf)
      have hwf := hsig
      simp only [WellFormed, isWellFormedBool, Bool.and_eq_true, List.all_eq_true] at hwf
      have hcond := (hwf.1.2 d hd_mem).2
      simp only [h, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcond
      exact hd_id.symm.trans hcond.1
  · rintro rfl
    simp [predKind, findPred_timePred hsig]

/-- Equation lemma expressing `findConst` via `List.find?`. -/
theorem findConst_eq_find? (sig : PlanningAlphabet) (c : ℕ) :
    sig.findConst c = sig.consts.find? (fun d => d.id == c) := rfl

/-- Equation lemma expressing `findFun` via `List.find?`. -/
theorem findFun_eq_find? (sig : PlanningAlphabet) (f : ℕ) :
    sig.findFun f = sig.funs.find? (fun d => d.id == f) := rfl

/-- Equation lemma expressing `findPred` via `List.find?`. -/
theorem findPred_eq_find? (sig : PlanningAlphabet) (p : ℕ) :
    sig.findPred p = sig.preds.find? (fun d => d.id == p) := rfl

/-- Equation lemma expressing `predKind` via `findPred`. -/
theorem predKind_eq_map_findPred (sig : PlanningAlphabet) (p : ℕ) :
    sig.predKind p = (sig.findPred p).map PredDecl.kind := rfl

/-- Boolean expansion of `PlanningAlphabet.isWellFormedBool`. -/
theorem isWellFormedBool_eq_and (sig : PlanningAlphabet) :
    sig.isWellFormedBool =
      (decide sig.baseTypes.Nodup &&
      decide (sig.consts.map ConstDecl.id).Nodup &&
      decide (sig.funs.map FunDecl.id).Nodup &&
      decide (sig.preds.map PredDecl.id).Nodup &&
      (sig.consts.all fun c => sig.baseTypes.contains c.baseType) &&
      (sig.funs.all fun f =>
        sig.baseTypes.contains f.retType && f.argTypes.all fun b => sig.baseTypes.contains b) &&
      (sig.preds.all fun p =>
        (p.argTypes.all fun b => sig.baseTypes.contains b) &&
        (if p.kind == .time then p.id == sig.timePred && p.argTypes.isEmpty
          else p.id != sig.timePred)) &&
      (sig.preds.any fun p => p.id == sig.timePred && p.kind == .time && p.argTypes.isEmpty)) :=
  rfl

/-- Characterization of `PlanningAlphabet.WellFormed` via `isWellFormedBool`. -/
theorem wellFormed_iff_isWellFormedBool (sig : PlanningAlphabet) :
    sig.WellFormed ↔ sig.isWellFormedBool = true := Iff.rfl

end PlanningAlphabet

private theorem le_sum_of_mem_nat {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · simp
    · have := ih h'; simp; omega

private theorem foldl_congr_step {α β : Type*} {f g : β → α → β} {l : List α} {b : β}
    (h : ∀ acc a, a ∈ l → f acc a = g acc a) : l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl_cons, h b a List.mem_cons_self]
    exact ih fun acc x hx => h acc x (List.mem_cons_of_mem _ hx)

/-! ### First-Order Terms, Ground Terms, and Preorder Polish Token Streams -/

/-- A first-order term over $\Sigma$ and $\mathcal{V}_{\mathrm{FO}}$:
$t ::= x \mid c \mid f(t_1, \dots, t_k)$ (Section 2.1). -/
inductive Term where
  /-- A first-order variable $x \in \mathcal{V}_{\mathrm{FO}}$. -/
  | var (v : FoVar)
  /-- A signature constant $c \in \Sigma_{\mathrm{Cons}}$. -/
  | const (c : ℕ)
  /-- A function application $f(t_1, \dots, t_k)$. -/
  | app (f : ℕ) (args : List Term)
  deriving Repr

/-- A ground term over $\Sigma$ and $\mathcal{G}$:
$a ::= d \mid c \mid f(a_1, \dots, a_k)$ (Section 2.1). -/
inductive GroundTerm where
  /-- A ground constant $d \in \mathcal{G}$. -/
  | gconst (g : GConst)
  /-- A signature constant $c \in \Sigma_{\mathrm{Cons}}$. -/
  | const (c : ℕ)
  /-- A ground function application $f(a_1, \dots, a_k)$. -/
  | app (f : ℕ) (args : List GroundTerm)
  deriving Repr

/-- One node token in the preorder Polish serialization of a `Term`. -/
inductive TermToken where
  /-- Variable token `(baseType, idx)`. -/
  | var (v : FoVar)
  /-- Constant token `c`. -/
  | const (c : ℕ)
  /-- Function application token `(f, arity)`. -/
  | app (f arity : ℕ)
  deriving DecidableEq, Repr

/-- One node token in the preorder Polish serialization of a `GroundTerm`. -/
inductive GroundTermToken where
  /-- Ground constant token `(baseType, idx)`. -/
  | gconst (g : GConst)
  /-- Signature constant token `c`. -/
  | const (c : ℕ)
  /-- Function application token `(f, arity)`. -/
  | app (f arity : ℕ)
  deriving DecidableEq, Repr

namespace Term

/-- Preorder Polish token stream of a `Term`. -/
@[expose] def tokens : Term → List TermToken
  | .var v => [.var v]
  | .const c => [.const c]
  | .app f args => .app f args.length :: tokensList args
where
  /-- Concatenated token stream of a list of terms. -/
  tokensList : List Term → List TermToken
    | [] => []
    | t :: ts => t.tokens ++ tokensList ts

/-- `tokensList` coincides with `List.flatMap Term.tokens`. -/
theorem tokensList_eq_flatMap (ts : List Term) :
    tokens.tokensList ts = ts.flatMap tokens := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [tokens.tokensList, ih]

/-- Equation lemma for `Term.tokens` on `.app`. -/
@[simp] theorem tokens_app (f : ℕ) (args : List Term) :
    (Term.app f args).tokens = .app f args.length :: args.flatMap tokens := by
  simp [tokens, tokensList_eq_flatMap]

/-- Equation lemma for `Term.tokens` on `.var`. -/
@[simp] theorem tokens_var (v : FoVar) : (Term.var v).tokens = [.var v] := rfl

/-- Equation lemma for `Term.tokens` on `.const`. -/
@[simp] theorem tokens_const (c : ℕ) : (Term.const c).tokens = [.const c] := rfl

/-- Size of a term: total number of symbols/variables occurring in it, counting repetitions. -/
@[expose] def size (t : Term) : ℕ := t.tokens.length

/-- First-order variables occurring in a term (in preorder). -/
@[expose] def foVars (t : Term) : List FoVar :=
  t.tokens.filterMap fun
    | .var v => some v
    | _ => none

/-- Substitute ground terms for variables in a term. -/
@[expose] def subst (σ : FoVar → GroundTerm) : Term → GroundTerm
  | .var v => σ v
  | .const c => .const c
  | .app f args => .app f (substList σ args)
where
  /-- Map `subst σ` over a list of argument terms. -/
  substList (σ : FoVar → GroundTerm) : List Term → List GroundTerm
    | [] => []
    | t :: ts => t.subst σ :: substList σ ts

/-- `substList` coincides with `List.map (Term.subst σ)`. -/
theorem substList_eq_map (σ : FoVar → GroundTerm) (ts : List Term) :
    subst.substList σ ts = ts.map (subst σ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [subst.substList, ih]

/-- Equation lemma for `Term.subst` on `.var`. -/
@[simp] theorem subst_var (σ : FoVar → GroundTerm) (v : FoVar) :
    (Term.var v).subst σ = σ v := rfl

/-- Equation lemma for `Term.subst` on `.const`. -/
@[simp] theorem subst_const (σ : FoVar → GroundTerm) (c : ℕ) :
    (Term.const c).subst σ = .const c := rfl

/-- Equation lemma for `Term.subst` on `.app`. -/
@[simp] theorem subst_app (σ : FoVar → GroundTerm) (f : ℕ) (args : List Term) :
    (Term.app f args).subst σ = .app f (args.map (subst σ)) := by
  simp [subst, substList_eq_map]

/-- Substitution depends only on the values assigned to variables in `t.foVars`. -/
theorem subst_congr {σ₁ σ₂ : FoVar → GroundTerm} :
    ∀ t : Term, (∀ v ∈ t.foVars, σ₁ v = σ₂ v) → t.subst σ₁ = t.subst σ₂
  | .var v, h => h v (by simp [foVars])
  | .const _, _ => rfl
  | .app f args, h => by
    simp only [subst_app, GroundTerm.app.injEq, true_and]
    exact substList_congr args (by
      intro a ha v hv
      apply h v
      simp only [foVars, tokens_app, List.filterMap_cons, List.filterMap_flatMap,
        List.mem_flatMap]
      exact ⟨a, ha, hv⟩)
where
  substList_congr {σ₁ σ₂ : FoVar → GroundTerm} :
      ∀ ts : List Term, (∀ t ∈ ts, ∀ v ∈ t.foVars, σ₁ v = σ₂ v) →
        ts.map (subst σ₁) = ts.map (subst σ₂)
    | [], _ => rfl
    | t :: ts, h => by
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨subst_congr t (h t List.mem_cons_self),
        substList_congr ts (fun u hu => h u (List.mem_cons_of_mem _ hu))⟩

/-- Prefix-uniqueness of `Term.tokens` (and `tokensList`) yields injectivity of serialization. -/
theorem tokens_append_injective :
    ∀ (t₁ t₂ : Term) (r₁ r₂ : List TermToken),
      t₁.tokens ++ r₁ = t₂.tokens ++ r₂ → t₁ = t₂ ∧ r₁ = r₂
  | .var v₁, .var v₂, r₁, r₂, h => by simpa using h
  | .const c₁, .const c₂, r₁, r₂, h => by simpa using h
  | .app f₁ a₁, .app f₂ a₂, r₁, r₂, h => by
    simp only [tokens_app, List.cons_append, List.cons.injEq, TermToken.app.injEq] at h
    rcases h with ⟨⟨rfl, hlen⟩, hrest⟩
    have ⟨ha, hr⟩ := tokensList_append_injective a₁ a₂ hlen r₁ r₂ hrest
    exact ⟨by rw [ha], hr⟩
  | .var _, .const _, _, _, h => by simp at h
  | .var _, .app _ _, _, _, h => by simp at h
  | .const _, .var _, _, _, h => by simp at h
  | .const _, .app _ _, _, _, h => by simp at h
  | .app _ _, .var _, _, _, h => by simp at h
  | .app _ _, .const _, _, _, h => by simp at h
where
  tokensList_append_injective :
      ∀ (l₁ l₂ : List Term), l₁.length = l₂.length →
        ∀ (r₁ r₂ : List TermToken),
          l₁.flatMap tokens ++ r₁ = l₂.flatMap tokens ++ r₂ → l₁ = l₂ ∧ r₁ = r₂
    | [], [], _, r₁, r₂, h => ⟨rfl, by simpa using h⟩
    | t₁ :: l₁, t₂ :: l₂, hlen, r₁, r₂, h => by
      simp only [List.flatMap_cons, List.append_assoc] at h
      have ⟨ht, hrest⟩ := tokens_append_injective t₁ t₂ _ _ h
      have ⟨hl, hr⟩ := tokensList_append_injective l₁ l₂ (by simpa using hlen) r₁ r₂ hrest
      exact ⟨by rw [ht, hl], hr⟩

/-- `Term.tokens` is injective on all terms. -/
theorem tokens_injective : Function.Injective Term.tokens := fun t₁ t₂ h =>
  (tokens_append_injective t₁ t₂ [] [] (by simpa using h)).1

/-- Computable decidable equality on `Term` via injective Polish token streams. -/
instance instDecidableEqTerm : DecidableEq Term := fun t₁ t₂ =>
  decidable_of_iff (t₁.tokens = t₂.tokens) tokens_injective.eq_iff

/-- Reverse-stack type-inference step for one `TermToken` under alphabet `Σ`. -/
@[expose] def typeStep (sig : PlanningAlphabet) (stack : Option (List ℕ)) (tok : TermToken) :
    Option (List ℕ) :=
  match stack with
  | none => none
  | some st =>
    match tok with
    | .var v => if sig.baseTypes.contains v.baseType then some (v.baseType :: st) else none
    | .const c =>
      match sig.findConst c with
      | some d => some (d.baseType :: st)
      | none => none
    | .app f k =>
      match sig.findFun f with
      | some d =>
        if d.argTypes.length == k && st.length >= k && st.take k == d.argTypes then
          some (d.retType :: st.drop k)
        else none
      | none => none

/-- Bottom-up type inference for a term via a fold over `t.tokens.reverse`. -/
@[expose] def inferType (sig : PlanningAlphabet) (t : Term) : Option ℕ :=
  match t.tokens.reverse.foldl (typeStep sig) (some []) with
  | some [b] => some b
  | _ => none

/-- A term `t` is well-typed of base type `b` under alphabet `Σ`. -/
@[expose] def WellTyped (sig : PlanningAlphabet) (t : Term) (b : ℕ) : Prop :=
  t.inferType sig = some b

instance (sig : PlanningAlphabet) (t : Term) (b : ℕ) : Decidable (t.WellTyped sig b) :=
  inferInstanceAs (Decidable (t.inferType sig = some b))

/-- `Term.foVars` expressed via `List.filterMap` over `tokens`. -/
theorem foVars_eq_filterMap (t : Term) :
    t.foVars = t.tokens.filterMap fun | .var v => some v | _ => none := rfl

/-- Variables of a variable term. -/
theorem foVars_var (v : FoVar) : (Term.var v).foVars = [v] := rfl

/-- Variables of a constant term. -/
theorem foVars_const (c : ℕ) : (Term.const c).foVars = [] := rfl

/-- Variables of a function-application term. -/
theorem foVars_app (f : ℕ) (args : List Term) :
    (Term.app f args).foVars = args.flatMap Term.foVars := by
  simp only [foVars, tokens_app, List.filterMap_cons, List.filterMap_flatMap]
  rfl

/-- `Term.typeStep` on an error stack `none`. -/
theorem typeStep_none (sig : PlanningAlphabet) (tok : TermToken) :
    Term.typeStep sig none tok = none := rfl

/-- `Term.typeStep` on a variable token. -/
theorem typeStep_some_var (sig : PlanningAlphabet) (st : List ℕ) (v : FoVar) :
    Term.typeStep sig (some st) (.var v) =
      if sig.baseTypes.contains v.baseType then some (v.baseType :: st) else none := rfl

/-- `Term.typeStep` on a constant token. -/
theorem typeStep_some_const (sig : PlanningAlphabet) (st : List ℕ) (c : ℕ) :
    Term.typeStep sig (some st) (.const c) =
      match sig.findConst c with
      | some d => some (d.baseType :: st)
      | none => none := rfl

/-- `Term.typeStep` on a function-application token. -/
theorem typeStep_some_app (sig : PlanningAlphabet) (st : List ℕ) (f k : ℕ) :
    Term.typeStep sig (some st) (.app f k) =
      match sig.findFun f with
      | some d =>
        if d.argTypes.length == k && st.length >= k && st.take k == d.argTypes then
          some (d.retType :: st.drop k)
        else none
      | none => none := rfl

/-- Fold representation of `Term.inferType`. -/
theorem inferType_eq_foldl (sig : PlanningAlphabet) (t : Term) :
    t.inferType sig =
      match t.tokens.reverse.foldl (Term.typeStep sig) (some []) with
      | some [b] => some b
      | _ => none := rfl

end Term

namespace GroundTerm

/-- Preorder Polish token stream of a `GroundTerm`. -/
@[expose] def tokens : GroundTerm → List GroundTermToken
  | .gconst g => [.gconst g]
  | .const c => [.const c]
  | .app f args => .app f args.length :: tokensList args
where
  /-- Concatenated token stream of a list of ground terms. -/
  tokensList : List GroundTerm → List GroundTermToken
    | [] => []
    | a :: as => a.tokens ++ tokensList as

/-- `tokensList` coincides with `List.flatMap GroundTerm.tokens`. -/
theorem tokensList_eq_flatMap (as : List GroundTerm) :
    tokens.tokensList as = as.flatMap tokens := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [tokens.tokensList, ih]

/-- Equation lemma for `GroundTerm.tokens` on `.app`. -/
@[simp] theorem tokens_app (f : ℕ) (args : List GroundTerm) :
    (GroundTerm.app f args).tokens = .app f args.length :: args.flatMap tokens := by
  simp [tokens, tokensList_eq_flatMap]

/-- Equation lemma for `GroundTerm.tokens` on `.gconst`. -/
@[simp] theorem tokens_gconst (g : GConst) : (GroundTerm.gconst g).tokens = [.gconst g] := rfl

/-- Equation lemma for `GroundTerm.tokens` on `.const`. -/
@[simp] theorem tokens_const (c : ℕ) : (GroundTerm.const c).tokens = [.const c] := rfl

/-- Size of a ground term: total number of constant/function symbols occurring in it, counting
repetitions. -/
@[expose] def size (a : GroundTerm) : ℕ := a.tokens.length

/-- Ground-term token length is positive. -/
theorem size_pos (a : GroundTerm) : 0 < a.size := by
  cases a <;> simp [size]

/-- Prefix-uniqueness of `GroundTerm.tokens`. -/
theorem tokens_append_injective :
    ∀ (a₁ a₂ : GroundTerm) (r₁ r₂ : List GroundTermToken),
      a₁.tokens ++ r₁ = a₂.tokens ++ r₂ → a₁ = a₂ ∧ r₁ = r₂
  | .gconst g₁, .gconst g₂, r₁, r₂, h => by simpa using h
  | .const c₁, .const c₂, r₁, r₂, h => by simpa using h
  | .app f₁ a₁, .app f₂ a₂, r₁, r₂, h => by
    simp only [tokens_app, List.cons_append, List.cons.injEq, GroundTermToken.app.injEq] at h
    rcases h with ⟨⟨rfl, hlen⟩, hrest⟩
    have ⟨ha, hr⟩ := tokensList_append_injective a₁ a₂ hlen r₁ r₂ hrest
    exact ⟨by rw [ha], hr⟩
  | .gconst _, .const _, _, _, h => by simp at h
  | .gconst _, .app _ _, _, _, h => by simp at h
  | .const _, .gconst _, _, _, h => by simp at h
  | .const _, .app _ _, _, _, h => by simp at h
  | .app _ _, .gconst _, _, _, h => by simp at h
  | .app _ _, .const _, _, _, h => by simp at h
where
  tokensList_append_injective :
      ∀ (l₁ l₂ : List GroundTerm), l₁.length = l₂.length →
        ∀ (r₁ r₂ : List GroundTermToken),
          l₁.flatMap tokens ++ r₁ = l₂.flatMap tokens ++ r₂ → l₁ = l₂ ∧ r₁ = r₂
    | [], [], _, r₁, r₂, h => ⟨rfl, by simpa using h⟩
    | a₁ :: l₁, a₂ :: l₂, hlen, r₁, r₂, h => by
      simp only [List.flatMap_cons, List.append_assoc] at h
      have ⟨ha, hrest⟩ := tokens_append_injective a₁ a₂ _ _ h
      have ⟨hl, hr⟩ := tokensList_append_injective l₁ l₂ (by simpa using hlen) r₁ r₂ hrest
      exact ⟨by rw [ha, hl], hr⟩

/-- `GroundTerm.tokens` is injective on all ground terms. -/
theorem tokens_injective : Function.Injective GroundTerm.tokens := fun a₁ a₂ h =>
  (tokens_append_injective a₁ a₂ [] [] (by simpa using h)).1

/-- Computable decidable equality on `GroundTerm` via injective Polish token streams. -/
instance instDecidableEqGroundTerm : DecidableEq GroundTerm := fun a₁ a₂ =>
  decidable_of_iff (a₁.tokens = a₂.tokens) tokens_injective.eq_iff

/-- All subterms occurring in a ground term (including itself). -/
@[expose] def subterms : GroundTerm → List GroundTerm
  | .gconst g => [.gconst g]
  | .const c => [.const c]
  | .app f args => .app f args :: subtermsList args
where
  /-- Concatenated subterms of a list of ground terms. -/
  subtermsList : List GroundTerm → List GroundTerm
    | [] => []
    | a :: as => a.subterms ++ subtermsList as

/-- `subtermsList` coincides with `List.flatMap GroundTerm.subterms`. -/
theorem subtermsList_eq_flatMap (as : List GroundTerm) :
    subterms.subtermsList as = as.flatMap subterms := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [subterms.subtermsList, ih]

/-- Every ground term is a subterm of itself. -/
theorem self_mem_subterms (a : GroundTerm) : a ∈ a.subterms := by
  cases a <;> simp [subterms]

/-- Subterm membership is transitive. -/
theorem subterms_trans {a b c : GroundTerm} (hab : a ∈ b.subterms) (hbc : b ∈ c.subterms) :
    a ∈ c.subterms := by
  match c with
  | .gconst g =>
    simp only [subterms, List.mem_singleton] at hbc
    subst hbc; exact hab
  | .const k =>
    simp only [subterms, List.mem_singleton] at hbc
    subst hbc; exact hab
  | .app f args =>
    simp only [subterms, subtermsList_eq_flatMap, List.mem_cons, List.mem_flatMap] at hbc ⊢
    rcases hbc with rfl | ⟨d, hd, hbd⟩
    · simpa only [subterms, subtermsList_eq_flatMap, List.mem_cons, List.mem_flatMap] using hab
    · exact Or.inr ⟨d, hd, subterms_trans hab hbd⟩
termination_by c.size
decreasing_by
  simp only [size, tokens_app, List.length_cons, List.length_flatMap]
  have hle : d.tokens.length ≤ (args.map fun x => x.tokens.length).sum :=
    le_sum_of_mem_nat (List.mem_map_of_mem hd)
  omega

/-- Every subterm has size at most the parent term's size. -/
theorem size_le_of_mem_subterms {a b : GroundTerm} (h : a ∈ b.subterms) : a.size ≤ b.size := by
  match b with
  | .gconst g =>
    simp only [subterms, List.mem_singleton] at h
    subst h; exact le_rfl
  | .const c =>
    simp only [subterms, List.mem_singleton] at h
    subst h; exact le_rfl
  | .app f args =>
    simp only [subterms, subtermsList_eq_flatMap, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨d, hd, had⟩
    · exact le_rfl
    · have hlt : d.size < (GroundTerm.app f args).size := by
        simp only [size, tokens_app, List.length_cons, List.length_flatMap]
        have hle : d.tokens.length ≤ (args.map fun x => x.tokens.length).sum :=
          le_sum_of_mem_nat (List.mem_map_of_mem hd)
        omega
      exact (size_le_of_mem_subterms had).trans hlt.le
termination_by b.size

/-- The number of entries in `a.subterms` equals `a.size`. -/
theorem length_subterms (a : GroundTerm) : a.subterms.length = a.size := by
  cases a with
  | gconst g => rfl
  | const c => rfl
  | app f args =>
    simp only [subterms, subtermsList_eq_flatMap, size, tokens_app, List.length_cons,
      List.length_flatMap]
    congr 1
    exact length_subterms_list args
where
  length_subterms_list : ∀ args : List GroundTerm,
      (args.map fun x => x.subterms.length).sum = (args.map fun x => x.tokens.length).sum
    | [] => rfl
    | d :: ds => by
      simp only [List.map_cons, List.sum_cons]
      rw [length_subterms d, size, length_subterms_list ds]

/-- All ground constants `GConst` occurring anywhere in a ground term. -/
@[expose] def gconsts (a : GroundTerm) : List GConst :=
  a.tokens.filterMap fun
    | .gconst g => some g
    | _ => none

/-- A ground constant occurs in `a.gconsts` iff `GroundTerm.gconst g` is a subterm of `a`. -/
theorem mem_gconsts_iff (a : GroundTerm) (g : GConst) :
    g ∈ a.gconsts ↔ GroundTerm.gconst g ∈ a.subterms := by
  match a with
  | .gconst g' =>
    simp [gconsts, subterms]
  | .const c =>
    simp [gconsts, subterms]
  | .app f args =>
    simp only [gconsts, tokens_app, List.filterMap_cons, List.filterMap_flatMap, List.mem_flatMap,
      subterms, subtermsList_eq_flatMap, List.mem_cons, reduceCtorEq, false_or]
    exact exists_congr fun d => and_congr_right fun hd => by
      have _hlt : d.size < (GroundTerm.app f args).size := by
        simp only [size, tokens_app, List.length_cons, List.length_flatMap]
        have hle : d.tokens.length ≤ (args.map fun x => x.tokens.length).sum :=
          le_sum_of_mem_nat (List.mem_map_of_mem hd)
        omega
      exact mem_gconsts_iff d g
termination_by a.size

/-- Rename every ground constant in a ground term via a map `π : GConst → GConst`. -/
@[expose] def mapGConst (π : GConst → GConst) : GroundTerm → GroundTerm
  | .gconst g => .gconst (π g)
  | .const c => .const c
  | .app f args => .app f (mapGConstList π args)
where
  /-- Map `mapGConst π` over a list of ground terms. -/
  mapGConstList (π : GConst → GConst) : List GroundTerm → List GroundTerm
    | [] => []
    | a :: as => a.mapGConst π :: mapGConstList π as

/-- `mapGConstList` coincides with `List.map (mapGConst π)`. -/
theorem mapGConstList_eq_map (π : GConst → GConst) (as : List GroundTerm) :
    mapGConst.mapGConstList π as = as.map (mapGConst π) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [mapGConst.mapGConstList, ih]

/-- Equation lemma for `mapGConst` on `.app`. -/
@[simp] theorem mapGConst_app (π : GConst → GConst) (f : ℕ) (args : List GroundTerm) :
    (GroundTerm.app f args).mapGConst π = .app f (args.map (mapGConst π)) := by
  simp [mapGConst, mapGConstList_eq_map]

/-- Renaming ground constants preserves identity. -/
@[simp] theorem mapGConst_id (a : GroundTerm) : a.mapGConst id = a := by
  cases a with
  | gconst g => rfl
  | const c => rfl
  | app f args =>
    simp only [mapGConst_app, app.injEq, true_and]
    exact mapGConst_id_list args
where
  mapGConst_id_list : ∀ args : List GroundTerm, args.map (mapGConst id) = args
    | [] => rfl
    | d :: ds => by simp [mapGConst_id d, mapGConst_id_list ds]

/-- Renaming ground constants composes functorially. -/
theorem mapGConst_comp (π₁ π₂ : GConst → GConst) (a : GroundTerm) :
    (a.mapGConst π₂).mapGConst π₁ = a.mapGConst (π₁ ∘ π₂) := by
  cases a with
  | gconst g => rfl
  | const c => rfl
  | app f args =>
    simp only [mapGConst_app, List.map_map, app.injEq, true_and]
    exact mapGConst_comp_list π₁ π₂ args
where
  mapGConst_comp_list (π₁ π₂ : GConst → GConst) :
      ∀ args : List GroundTerm,
        args.map (mapGConst π₁ ∘ mapGConst π₂) = args.map (mapGConst (π₁ ∘ π₂))
    | [] => rfl
    | d :: ds => by
      simp only [List.map_cons, Function.comp_apply, List.cons.injEq]
      exact ⟨mapGConst_comp π₁ π₂ d, mapGConst_comp_list π₁ π₂ ds⟩

/-- Renaming ground constants commutes with `Term.subst`. -/
theorem mapGConst_subst (π : GConst → GConst) (σ : FoVar → GroundTerm) (t : Term) :
    (t.subst σ).mapGConst π = t.subst (fun v => (σ v).mapGConst π) := by
  cases t with
  | var v => rfl
  | const c => rfl
  | app f args =>
    simp only [Term.subst_app, mapGConst_app, List.map_map, app.injEq, true_and]
    exact mapGConst_subst_list π σ args
where
  mapGConst_subst_list (π : GConst → GConst) (σ : FoVar → GroundTerm) :
      ∀ args : List Term,
        args.map (mapGConst π ∘ Term.subst σ) =
          args.map (Term.subst fun v => (σ v).mapGConst π)
    | [] => rfl
    | u :: us => by
      simp only [List.map_cons, Function.comp_apply, List.cons.injEq]
      exact ⟨mapGConst_subst π σ u, mapGConst_subst_list π σ us⟩

/-- Renaming ground constants maps token streams elementwise. -/
theorem tokens_mapGConst (π : GConst → GConst) (a : GroundTerm) :
    (a.mapGConst π).tokens = a.tokens.map fun
      | .gconst g => .gconst (π g)
      | .const c => .const c
      | .app f k => .app f k := by
  cases a with
  | gconst g => rfl
  | const c => rfl
  | app f args =>
    simp only [mapGConst_app, tokens_app, List.length_map, List.map_cons, List.map_flatMap,
      List.flatMap_map, List.cons.injEq, true_and]
    exact tokens_mapGConst_list π args
where
  tokens_mapGConst_list (π : GConst → GConst) :
      ∀ args : List GroundTerm,
        args.flatMap (fun x => (x.mapGConst π).tokens) =
          args.flatMap (fun x => x.tokens.map fun
            | .gconst g => .gconst (π g)
            | .const c => .const c
            | .app f k => .app f k)
    | [] => rfl
    | d :: ds => by
      simp only [List.flatMap_cons]
      rw [tokens_mapGConst π d, tokens_mapGConst_list π ds]
      rfl

/-- Renaming ground constants preserves term size. -/
@[simp] theorem size_mapGConst (π : GConst → GConst) (a : GroundTerm) :
    (a.mapGConst π).size = a.size := by
  simp [size, tokens_mapGConst]

/-- Renaming ground constants commutes with `subterms`. -/
theorem subterms_mapGConst (π : GConst → GConst) (a : GroundTerm) :
    (a.mapGConst π).subterms = a.subterms.map (mapGConst π) := by
  cases a with
  | gconst g => rfl
  | const c => rfl
  | app f args =>
    simp only [mapGConst_app, subterms, subtermsList_eq_flatMap, List.map_cons,
      List.flatMap_map, List.map_flatMap, List.cons.injEq, true_and]
    exact subterms_mapGConst_list π args
where
  subterms_mapGConst_list (π : GConst → GConst) :
      ∀ args : List GroundTerm,
        args.flatMap (fun x => (x.mapGConst π).subterms) =
          args.flatMap (fun x => x.subterms.map (mapGConst π))
    | [] => rfl
    | d :: ds => by
      simp only [List.flatMap_cons]
      rw [subterms_mapGConst π d, subterms_mapGConst_list π ds]

/-- Renaming ground constants fixes a term when it fixes every ground constant in it. -/
theorem mapGConst_eq_self {π : GConst → GConst} {a : GroundTerm}
    (h : ∀ g ∈ a.gconsts, π g = g) : a.mapGConst π = a := by
  apply tokens_injective
  rw [tokens_mapGConst]
  conv_rhs => rw [← List.map_id a.tokens]
  refine List.map_congr_left fun tok htok => ?_
  cases tok with
  | gconst g =>
    simp only [id_eq, GroundTermToken.gconst.injEq]
    exact h g (List.mem_filterMap.mpr ⟨.gconst g, htok, rfl⟩)
  | const c => rfl
  | app f k => rfl

/-- Reverse-stack type-inference step for one `GroundTermToken` under alphabet `sig`. -/
@[expose] def typeStep (sig : PlanningAlphabet) (stack : Option (List ℕ)) (tok : GroundTermToken) :
    Option (List ℕ) :=
  match stack with
  | none => none
  | some st =>
    match tok with
    | .gconst g => if sig.baseTypes.contains g.baseType then some (g.baseType :: st) else none
    | .const c =>
      match sig.findConst c with
      | some d => some (d.baseType :: st)
      | none => none
    | .app f k =>
      match sig.findFun f with
      | some d =>
        if d.argTypes.length == k && st.length >= k && st.take k == d.argTypes then
          some (d.retType :: st.drop k)
        else none
      | none => none

/-- Bottom-up type inference for a ground term via a fold over `a.tokens.reverse`. -/
@[expose] def inferType (sig : PlanningAlphabet) (a : GroundTerm) : Option ℕ :=
  match a.tokens.reverse.foldl (typeStep sig) (some []) with
  | some [b] => some b
  | _ => none

/-- A ground term `a` is well-typed of base type `b` under alphabet `sig`. -/
@[expose] def WellTyped (sig : PlanningAlphabet) (a : GroundTerm) (b : ℕ) : Prop :=
  a.inferType sig = some b

instance (sig : PlanningAlphabet) (a : GroundTerm) (b : ℕ) : Decidable (a.WellTyped sig b) :=
  inferInstanceAs (Decidable (a.inferType sig = some b))

/-- Type-preserving renaming of ground constants preserves `inferType`. -/
theorem inferType_mapGConst (sig : PlanningAlphabet) {π : GConst → GConst}
    (hπ : ∀ g, (π g).baseType = g.baseType) (a : GroundTerm) :
    (a.mapGConst π).inferType sig = a.inferType sig := by
  unfold inferType
  rw [tokens_mapGConst, ← List.map_reverse, List.foldl_map]
  congr 1
  refine foldl_congr_step fun st tok _ => ?_
  cases st with
  | none => rfl
  | some l =>
    cases tok with
    | gconst g => simp [typeStep, hπ g]
    | const c => rfl
    | app f k => rfl

/-- Token-level substitution: `Term.subst` maps directly onto `List.flatMap` of `Term.tokens`. -/
theorem tokens_subst (σ : FoVar → GroundTerm) (t : Term) :
    (t.subst σ).tokens = t.tokens.flatMap fun
      | .var v => (σ v).tokens
      | .const c => [.const c]
      | .app f k => [.app f k] := by
  cases t with
  | var v => simp
  | const c => simp
  | app f args =>
    simp only [Term.subst_app, tokens_app, Term.tokens_app, List.length_map,
      List.flatMap_cons, List.flatMap_map, List.flatMap_assoc, List.singleton_append,
      List.cons.injEq, true_and]
    exact tokens_subst_list σ args
where
  tokens_subst_list (σ : FoVar → GroundTerm) :
      ∀ args : List Term,
        args.flatMap (fun x => (x.subst σ).tokens) =
          args.flatMap (fun x => x.tokens.flatMap fun
            | .var v => (σ v).tokens
            | .const c => [.const c]
            | .app f k => [.app f k])
    | [] => rfl
    | u :: us => by
      simp only [List.flatMap_cons]
      rw [tokens_subst σ u, tokens_subst_list σ us]
      rfl

/-- Every variable occurring in `t` maps to a subterm of `t.subst σ`. -/
theorem subst_mem_subterms (σ : FoVar → GroundTerm) :
    ∀ (t : Term) (v : FoVar), v ∈ t.foVars → σ v ∈ (t.subst σ).subterms
  | .var w, v, hv => by
    simp only [Term.foVars, Term.tokens_var, List.filterMap_cons, List.filterMap_nil,
      List.mem_singleton] at hv
    subst hv
    exact self_mem_subterms _
  | .const _, _, hv => by simp [Term.foVars] at hv
  | .app f args, v, hv => by
    simp only [Term.foVars, Term.tokens_app, List.filterMap_cons, List.filterMap_flatMap,
      List.mem_flatMap] at hv
    rcases hv with ⟨u, hu, hvu⟩
    simp only [Term.subst_app, subterms, subtermsList_eq_flatMap, List.mem_cons,
      List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨u.subst σ, ⟨u, hu, rfl⟩, subst_mem_subterms σ u v hvu⟩
termination_by t => t.size
decreasing_by
  simp only [Term.size, Term.tokens_app, List.length_cons, List.length_flatMap]
  have hle : u.tokens.length ≤ (args.map fun x => x.tokens.length).sum :=
    le_sum_of_mem_nat (List.mem_map_of_mem hu)
  omega

/-- `GroundTerm.size` equals the length of the Polish token stream. -/
theorem size_eq_length_tokens (a : GroundTerm) : a.size = a.tokens.length := rfl

/-- Size of a fresh ground constant. -/
theorem size_gconst (g : GConst) : (GroundTerm.gconst g).size = 1 := rfl

/-- Size of a signature constant. -/
theorem size_const (c : ℕ) : (GroundTerm.const c).size = 1 := rfl

/-- Size of a compound ground term. -/
theorem size_app (f : ℕ) (args : List GroundTerm) :
    (GroundTerm.app f args).size = 1 + (args.map GroundTerm.size).sum := by
  simp only [size, tokens_app, List.length_cons, List.length_flatMap]
  exact Nat.add_comm _ 1

/-- Subterms of a fresh ground constant. -/
theorem subterms_gconst (g : GConst) : (GroundTerm.gconst g).subterms = [.gconst g] := rfl

/-- Subterms of a signature constant. -/
theorem subterms_const (c : ℕ) : (GroundTerm.const c).subterms = [.const c] := rfl

/-- Subterms of a compound ground term. -/
theorem subterms_app (f : ℕ) (args : List GroundTerm) :
    (GroundTerm.app f args).subterms = .app f args :: args.flatMap GroundTerm.subterms := by
  simp [subterms, subtermsList_eq_flatMap]

/-- `GroundTerm.gconsts` expressed via `List.filterMap` over `tokens`. -/
theorem gconsts_eq_filterMap (a : GroundTerm) :
    a.gconsts = a.tokens.filterMap fun | .gconst g => some g | _ => none := rfl

/-- `GroundTerm.typeStep` on an error stack `none`. -/
theorem typeStep_none (sig : PlanningAlphabet) (tok : GroundTermToken) :
    GroundTerm.typeStep sig none tok = none := rfl

/-- `GroundTerm.typeStep` on a fresh ground-constant token. -/
theorem typeStep_some_gconst (sig : PlanningAlphabet) (st : List ℕ) (g : GConst) :
    GroundTerm.typeStep sig (some st) (.gconst g) =
      if sig.baseTypes.contains g.baseType then some (g.baseType :: st) else none := rfl

/-- `GroundTerm.typeStep` on a signature-constant token. -/
theorem typeStep_some_const (sig : PlanningAlphabet) (st : List ℕ) (c : ℕ) :
    GroundTerm.typeStep sig (some st) (.const c) =
      match sig.findConst c with
      | some d => some (d.baseType :: st)
      | none => none := rfl

/-- `GroundTerm.typeStep` on a function-application token. -/
theorem typeStep_some_app (sig : PlanningAlphabet) (st : List ℕ) (f k : ℕ) :
    GroundTerm.typeStep sig (some st) (.app f k) =
      match sig.findFun f with
      | some d =>
        if d.argTypes.length == k && st.length >= k && st.take k == d.argTypes then
          some (d.retType :: st.drop k)
        else none
      | none => none := rfl

/-- Fold representation of `GroundTerm.inferType`. -/
theorem inferType_eq_foldl (sig : PlanningAlphabet) (a : GroundTerm) :
    a.inferType sig =
      match a.tokens.reverse.foldl (GroundTerm.typeStep sig) (some []) with
      | some [b] => some b
      | _ => none := rfl

/-- Characterization of `GroundTerm.WellTyped` via `inferType`. -/
theorem wellTyped_iff_inferType (sig : PlanningAlphabet) (a : GroundTerm) (b : ℕ) :
    a.WellTyped sig b ↔ a.inferType sig = some b := Iff.rfl

/-- Renaming fresh constants on a ground constant applies the map directly. -/
theorem mapGConst_gconst (f : GConst → GConst) (g : GConst) :
    (GroundTerm.gconst g).mapGConst f = .gconst (f g) := rfl

/-- Renaming fresh constants fixes signature constants. -/
theorem mapGConst_const (f : GConst → GConst) (c : ℕ) :
    (GroundTerm.const c).mapGConst f = .const c := rfl

end GroundTerm


end Papers.arxiv_2401_05585
