module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Lynch, Kris Brown, James Fairbanks,
   Evan Patterson, "GATlab: Modeling and Programming with Generalized Algebraic Theories",
   arXiv:2404.04837, https://arxiv.org/abs/2404.04837, DOI:
   https://doi.org/10.46298/entics.14666. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Syntax.HasSubstitution
public import Mathlib.Data.List.Nodup

/-!
# Lexical Scope Tags and Hygienic Substitution

This module formalizes Section 5.1 ("Scopes") of Lynch, Brown, Fairbanks, and Patterson,
*GATlab: Modeling and Programming with Generalized Algebraic Theories* (`arXiv:2404.04837`,
`main.tex:1093-1105`).

In GATlab, every syntax construct that introduces variable bindings is assigned a unique scope
tag (UUID). Each identifier carries `(tag, index, displayName)`, where `(tag, index)` uniquely
identifies the binding and `displayName` is purely for display (`main.tex:1100`). A context is
an ordered list of scopes (`main.tex:1102`): parse-time resolution chooses the latest scope
containing a binding of the given display name, whereas later lookup searches for the scope
with the matching scope tag.

We formalize this scope system, instantiate `Cslib.HasSubstitution` for scope-tagged
expressions, and prove:

* parse-time resolution soundness (`lookupIdent_resolveName`);
* display-name irrelevance (`lookupIdent_renameDisplay`);
* capture-avoidance under arbitrary fresh shadowing extensions (`lookupIdent_append_fresh`,
  `lookupIdent_prepend_fresh`);
* hygienic substitution preservation (`hygienicSubst_preserves_lookup`);
* a concrete contrast showing dynamic name-based lookup suffers variable capture under
  shadowing whereas scope-tagged lookup does not (`dynamicLookup_captured_vs_scopeTag_hygienic`).
-/

public section

namespace Papers.arxiv_2404_04837

universe u v w

/-- A single variable binding inside a scope, associating a display name with metadata/payload
(such as a dependent type or value, `main.tex:1098-1102`). -/
@[ext]
structure ScopeBinding (Name : Type u) (Info : Type v) : Type (max u v) where
  /-- Display name of the bound variable. -/
  name : Name
  /-- Associated type/value metadata. -/
  info : Info
  deriving DecidableEq, Repr

/-- A lexical scope consisting of a unique scope tag (UUID) and an ordered list of bindings
(`main.tex:1098-1100`). -/
@[ext]
structure Scope (Tag : Type w) (Name : Type u) (Info : Type v) : Type (max w u v) where
  /-- Unique scope tag assigned at parse time. -/
  tag : Tag
  /-- Ordered list of variable bindings introduced by this scope. -/
  bindings : List (ScopeBinding Name Info)
  deriving DecidableEq, Repr

/-- A scope-tagged identifier `(tag, index, displayName)` (`main.tex:1100`).
`tag` and `index` uniquely identify the binding; `displayName` is for display only. -/
@[ext]
structure ScopedIdent (Tag : Type w) (Name : Type u) : Type (max w u) where
  /-- Scope tag identifying the binding scope. -/
  tag : Tag
  /-- Position of the binding within that scope. -/
  index : ℕ
  /-- Human-readable display name (ignored during lookup). -/
  displayName : Name
  deriving DecidableEq, Repr

/-- A lexical context is an ordered list of scopes from outermost to innermost
(`main.tex:1102`). -/
abbrev ScopeContext (Tag : Type w) (Name : Type u) (Info : Type v) : Type (max w u v) :=
  List (Scope Tag Name Info)

/-- A scope context has unique scope tags if no two scopes share the same tag
(`main.tex:1100`). -/
def ScopeContext.HasUniqueTags {Tag : Type w} {Name : Type u} {Info : Type v}
    (Γ : ScopeContext Tag Name Info) : Prop :=
  (Γ.map Scope.tag).Nodup

/-- Characterization of `ScopeContext.HasUniqueTags`. -/
theorem ScopeContext.hasUniqueTags_iff {Tag : Type w} {Name : Type u} {Info : Type v}
    (Γ : ScopeContext Tag Name Info) :
    Γ.HasUniqueTags ↔ (Γ.map Scope.tag).Nodup :=
  Iff.rfl

/-- Search a single scope's binding list for the first binding with display name `name`,
returning its index if found. -/
def findBindingIndex {Name : Type u} {Info : Type v} [DecidableEq Name]
    (bs : List (ScopeBinding Name Info)) (name : Name) : Option ℕ :=
  match bs with
  | [] => none
  | b :: rest =>
    if b.name = name then some 0
    else (findBindingIndex rest name).map Nat.succ

/-- Parse-time symbol resolution within a single scope. -/
def resolveInScope {Tag : Type w} {Name : Type u} {Info : Type v} [DecidableEq Name]
    (s : Scope Tag Name Info) (name : Name) : Option (ScopedIdent Tag Name) :=
  (findBindingIndex s.bindings name).map (fun i ↦ ⟨s.tag, i, name⟩)

/-- Parse-time symbol resolution in a context `Γ`: returns a `ScopedIdent` pointing to the
*latest* (innermost) scope in `Γ` containing a binding with display name `name`
(`main.tex:1102`). -/
def resolveName {Tag : Type w} {Name : Type u} {Info : Type v} [DecidableEq Name]
    (Γ : ScopeContext Tag Name Info) (name : Name) : Option (ScopedIdent Tag Name) :=
  Γ.reverse.findSome? (fun s ↦ resolveInScope s name)

/-- Scope-tag lookup of a `ScopedIdent` in a context `Γ`: locates the scope with matching
`tag` and retrieves its `index`-th binding, ignoring `displayName` (`main.tex:1102`). -/
def lookupIdent {Tag : Type w} {Name : Type u} {Info : Type v} [DecidableEq Tag]
    (Γ : ScopeContext Tag Name Info) (id : ScopedIdent Tag Name) :
    Option (ScopeBinding Name Info) :=
  match Γ.find? (fun s ↦ s.tag == id.tag) with
  | none => none
  | some s => s.bindings[id.index]?

/-- Naive dynamic-scoping lookup by display name alone (takes the latest binding matching
`name`, `main.tex:1095`, `main.tex:1102`). -/
def dynamicLookup {Tag : Type w} {Name : Type u} {Info : Type v} [DecidableEq Name]
    (Γ : ScopeContext Tag Name Info) (name : Name) : Option (ScopeBinding Name Info) :=
  Γ.reverse.findSome? (fun s ↦ s.bindings.find? (fun b ↦ b.name == name))

/-- Display-name irrelevance (`main.tex:1100`): modifying `id.displayName` does not change
`lookupIdent Γ id`. -/
theorem lookupIdent_renameDisplay {Tag : Type w} {Name : Type u} {Info : Type v}
    [DecidableEq Tag] (Γ : ScopeContext Tag Name Info)
    (id : ScopedIdent Tag Name) (newName : Name) :
    lookupIdent Γ { id with displayName := newName } = lookupIdent Γ id := by
  simp [lookupIdent]

private theorem findBindingIndex_spec {Name : Type u} {Info : Type v} [DecidableEq Name]
    {bs : List (ScopeBinding Name Info)} {name : Name} {i : ℕ}
    (h : findBindingIndex bs name = some i) :
    ∃ b : ScopeBinding Name Info, bs[i]? = some b ∧ b.name = name := by
  induction bs generalizing i with
  | nil => simp [findBindingIndex] at h
  | cons b rest ih =>
    simp only [findBindingIndex] at h
    split_ifs at h with hbn
    · cases h
      exact ⟨b, rfl, hbn⟩
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨j, hj, rfl⟩
      rcases ih hj with ⟨b', hb', hname⟩
      exact ⟨b', by simpa using hb', hname⟩

private theorem find?_eq_some_of_unique_tag {Tag : Type w} {Name : Type u} {Info : Type v}
    [DecidableEq Tag] {Γ : ScopeContext Tag Name Info} (huniq : Γ.HasUniqueTags)
    {s : Scope Tag Name Info} (hmem : s ∈ Γ) :
    Γ.find? (fun s' ↦ s'.tag == s.tag) = some s := by
  have hnodup : (Γ.map Scope.tag).Nodup := huniq
  clear huniq
  induction Γ with
  | nil => simp at hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp
    · have hne : (hd.tag == s.tag) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        apply hnodup.1
        rw [heq]
        exact List.mem_map.mpr ⟨s, htail, rfl⟩
      simp only [hne]
      exact ih htail hnodup.2

/-- Parse-time resolution soundness (`main.tex:1100-1102`): in a context with unique scope tags,
looking up any identifier produced by `resolveName Γ name` recovers a binding named `name`. -/
theorem lookupIdent_resolveName {Tag : Type w} {Name : Type u} {Info : Type v}
    [DecidableEq Tag] [DecidableEq Name]
    {Γ : ScopeContext Tag Name Info} (huniq : Γ.HasUniqueTags)
    {name : Name} {id : ScopedIdent Tag Name}
    (hres : resolveName Γ name = some id) :
    ∃ b : ScopeBinding Name Info, lookupIdent Γ id = some b ∧ b.name = name := by
  simp only [resolveName, List.findSome?_eq_some_iff] at hres
  rcases hres with ⟨l₁, s, l₂, hrev, hs_res, _⟩
  have hs_mem_rev : s ∈ Γ.reverse := by rw [hrev]; simp
  have hs_mem : s ∈ Γ := List.mem_reverse.mp hs_mem_rev
  simp only [resolveInScope, Option.map_eq_some_iff] at hs_res
  rcases hs_res with ⟨idx, hidx, rfl⟩
  rcases findBindingIndex_spec hidx with ⟨b, hb, hname⟩
  refine ⟨b, ?_, hname⟩
  simp only [lookupIdent, find?_eq_some_of_unique_tag huniq hs_mem]
  exact hb

/-- Capture-avoidance under appending fresh inner scopes (`main.tex:1102-1103`):
extending `Γ₁` with any list `Γ₂` of scopes (even scopes that shadow every display name) does
not change `lookupIdent` for any identifier already resolving in `Γ₁`. -/
theorem lookupIdent_append_fresh {Tag : Type w} {Name : Type u} {Info : Type v}
    [DecidableEq Tag] {Γ₁ Γ₂ : ScopeContext Tag Name Info}
    {id : ScopedIdent Tag Name} {b : ScopeBinding Name Info}
    (hlook : lookupIdent Γ₁ id = some b) :
    lookupIdent (Γ₁ ++ Γ₂) id = some b := by
  simp only [lookupIdent] at hlook ⊢
  cases hfind : Γ₁.find? (fun s ↦ s.tag == id.tag) with
  | none => simp [hfind] at hlook
  | some s =>
    simp only [hfind] at hlook
    rw [List.find?_append, hfind]
    simpa using hlook

/-- Capture-avoidance under prepending fresh outer scopes whose tags do not collide with
`id.tag` (`main.tex:1102-1103`). -/
theorem lookupIdent_prepend_fresh {Tag : Type w} {Name : Type u} {Info : Type v}
    [DecidableEq Tag] {Γ₁ Γ₂ : ScopeContext Tag Name Info}
    {id : ScopedIdent Tag Name}
    (hdisj : ∀ s ∈ Γ₂, s.tag ≠ id.tag) :
    lookupIdent (Γ₂ ++ Γ₁) id = lookupIdent Γ₁ id := by
  simp only [lookupIdent, List.find?_append]
  have hnone : Γ₂.find? (fun s ↦ s.tag == id.tag) = none := by
    rw [List.find?_eq_none]
    intro s hs
    simp [hdisj s hs]
  simp [hnone]

/-! ### Hygienic Substitution on Scope-Tagged Expressions -/

/-- Scope-tagged syntax expressions supporting variable references (`ident`), constructor
applications (`app`), and local binding scopes (`bind`, `main.tex:1098-1103`). -/
inductive ScopedExpr (Tag : Type w) (Name : Type u) : Type (max w u)
  | ident (id : ScopedIdent Tag Name) : ScopedExpr Tag Name
  | app (head : Name) (args : List (ScopedExpr Tag Name)) : ScopedExpr Tag Name
  | bind (scopeTag : Tag) (params : List Name) (body : ScopedExpr Tag Name) :
      ScopedExpr Tag Name
  deriving Repr

/-- Structural induction principle for `ScopedExpr`. -/
theorem ScopedExpr.ind {Tag : Type w} {Name : Type u}
    {P : ScopedExpr Tag Name → Prop}
    (hident : ∀ id, P (.ident id))
    (happ : ∀ head args, (∀ a ∈ args, P a) → P (.app head args))
    (hbind : ∀ tag params body, P body → P (.bind tag params body)) :
    ∀ e, P e := by
  intro e
  have hstrong : ∀ n e, sizeOf e ≤ n → P e := by
    intro n
    induction n with
    | zero =>
      intro e he
      cases e <;> simp at he
    | succ n ih =>
      intro e he
      cases e with
      | ident id => exact hident id
      | app head args =>
        refine happ head args (fun a ha ↦ ih a ?_)
        have hlt : sizeOf a < sizeOf args := List.sizeOf_lt_of_mem ha
        simp only [ScopedExpr.app.sizeOf_spec] at he
        omega
      | bind tag params body =>
        refine hbind tag params body (ih body ?_)
        simp only [ScopedExpr.bind.sizeOf_spec] at he
        omega
  exact hstrong (sizeOf e) e (Nat.le_refl _)

/-- All identifiers occurring in a `ScopedExpr`. -/
def ScopedExpr.idents {Tag : Type w} {Name : Type u} :
    ScopedExpr Tag Name → List (ScopedIdent Tag Name)
  | .ident id => [id]
  | .app _ args => args.flatMap ScopedExpr.idents
  | .bind _ _ body => body.idents

/-- Hygienic substitution of `rep` for every identifier matching `target`'s `(tag, index)`
(ignoring `displayName`), without capturing identifiers under intervening `bind` scopes
(`main.tex:1102-1103`). -/
def ScopedExpr.substIdent {Tag : Type w} {Name : Type u} [DecidableEq Tag]
    (e : ScopedExpr Tag Name) (target : ScopedIdent Tag Name) (rep : ScopedExpr Tag Name) :
    ScopedExpr Tag Name :=
  match e with
  | .ident id => if id.tag = target.tag ∧ id.index = target.index then rep else .ident id
  | .app head args => .app head (args.map (fun a ↦ a.substIdent target rep))
  | .bind tag params body =>
    if tag = target.tag then .bind tag params body
    else .bind tag params (body.substIdent target rep)

/-- Instantiate `Cslib.HasSubstitution` from `Cslib` with GATlab's hygienic scope-tag
substitution (`main.tex:1102-1103`). -/
instance instHasSubstitutionScopedExpr {Tag : Type w} {Name : Type u} [DecidableEq Tag] :
    Cslib.HasSubstitution (ScopedExpr Tag Name) (ScopedIdent Tag Name) (ScopedExpr Tag Name) where
  subst := ScopedExpr.substIdent

@[simp]
theorem ScopedExpr.idents_ident {Tag : Type w} {Name : Type u} (id : ScopedIdent Tag Name) :
    (ScopedExpr.ident id).idents = [id] := by
  simp [ScopedExpr.idents]

@[simp]
theorem ScopedExpr.idents_app {Tag : Type w} {Name : Type u} (head : Name)
    (args : List (ScopedExpr Tag Name)) :
    (ScopedExpr.app head args).idents = args.flatMap ScopedExpr.idents := by
  simp [ScopedExpr.idents]

@[simp]
theorem ScopedExpr.idents_bind {Tag : Type w} {Name : Type u} (tag : Tag)
    (params : List Name) (body : ScopedExpr Tag Name) :
    (ScopedExpr.bind tag params body).idents = body.idents := by
  simp [ScopedExpr.idents]

@[simp]
theorem ScopedExpr.substIdent_ident {Tag : Type w} {Name : Type u} [DecidableEq Tag]
    (id target : ScopedIdent Tag Name) (rep : ScopedExpr Tag Name) :
    (ScopedExpr.ident id).substIdent target rep =
      if id.tag = target.tag ∧ id.index = target.index then rep else .ident id := by
  simp [ScopedExpr.substIdent]

@[simp]
theorem ScopedExpr.substIdent_app {Tag : Type w} {Name : Type u} [DecidableEq Tag]
    (head : Name) (args : List (ScopedExpr Tag Name))
    (target : ScopedIdent Tag Name) (rep : ScopedExpr Tag Name) :
    (ScopedExpr.app head args).substIdent target rep =
      .app head (args.map (fun a ↦ a.substIdent target rep)) := by
  simp [ScopedExpr.substIdent]

@[simp]
theorem ScopedExpr.substIdent_bind {Tag : Type w} {Name : Type u} [DecidableEq Tag]
    (tag : Tag) (params : List Name) (body : ScopedExpr Tag Name)
    (target : ScopedIdent Tag Name) (rep : ScopedExpr Tag Name) :
    (ScopedExpr.bind tag params body).substIdent target rep =
      if tag = target.tag then .bind tag params body
      else .bind tag params (body.substIdent target rep) := by
  simp [ScopedExpr.substIdent]

/-- Every identifier appearing in `e.substIdent target rep` comes either from `e` or from `rep`. -/
theorem ScopedExpr.mem_idents_substIdent {Tag : Type w} {Name : Type u} [DecidableEq Tag]
    (e : ScopedExpr Tag Name) (target : ScopedIdent Tag Name) (rep : ScopedExpr Tag Name)
    {id : ScopedIdent Tag Name} (hid : id ∈ (e.substIdent target rep).idents) :
    id ∈ e.idents ∨ id ∈ rep.idents := by
  refine ScopedExpr.ind
    (P := fun e ↦ id ∈ (e.substIdent target rep).idents → id ∈ e.idents ∨ id ∈ rep.idents)
    ?_ ?_ ?_ e hid
  · intro id' h
    simp only [ScopedExpr.substIdent_ident] at h
    split_ifs at h with hmatch
    · exact Or.inr h
    · exact Or.inl h
  · intro head args ih h
    simp only [ScopedExpr.substIdent_app, ScopedExpr.idents_app, List.mem_flatMap,
      List.mem_map] at h
    rcases h with ⟨_, ⟨a, ha, rfl⟩, hmem⟩
    rcases ih a ha hmem with h1 | h2
    · exact Or.inl (by simp only [ScopedExpr.idents_app, List.mem_flatMap]; exact ⟨a, ha, h1⟩)
    · exact Or.inr h2
  · intro tag params body ih h
    simp only [ScopedExpr.substIdent_bind] at h
    split_ifs at h with htag
    · exact Or.inl h
    · simp only [ScopedExpr.idents_bind] at h ⊢
      exact ih h

/-- Hygienic substitution theorem (`main.tex:1102-1103`):
when `rep` (whose identifiers resolve in `Γ₁`) is substituted into `e` (whose identifiers
resolve in `Γ₁ ++ Γ₂`), every identifier in the substituted expression resolves in `Γ₁ ++ Γ₂`,
and every identifier originating from `rep` retains its exact original binding in `Γ₁` despite
arbitrary name shadowing in `Γ₂`. -/
theorem hygienicSubst_preserves_lookup {Tag : Type w} {Name : Type u} {Info : Type v}
    [DecidableEq Tag]
    {Γ₁ Γ₂ : ScopeContext Tag Name Info}
    {e rep : ScopedExpr Tag Name} {target : ScopedIdent Tag Name}
    (he : ∀ id ∈ e.idents, (lookupIdent (Γ₁ ++ Γ₂) id).isSome)
    (hrep : ∀ id ∈ rep.idents, ∃ b, lookupIdent Γ₁ id = some b) :
    (∀ id ∈ (e.substIdent target rep).idents, (lookupIdent (Γ₁ ++ Γ₂) id).isSome) ∧
    (∀ id ∈ rep.idents, lookupIdent (Γ₁ ++ Γ₂) id = lookupIdent Γ₁ id) := by
  have hpres : ∀ id ∈ rep.idents, lookupIdent (Γ₁ ++ Γ₂) id = lookupIdent Γ₁ id := by
    intro id hid
    rcases hrep id hid with ⟨b, hb⟩
    rw [hb, lookupIdent_append_fresh hb]
  refine ⟨fun id hid ↦ ?_, hpres⟩
  rcases ScopedExpr.mem_idents_substIdent e target rep hid with h1 | h2
  · exact he id h1
  · rcases hrep id h2 with ⟨b, hb⟩
    rw [lookupIdent_append_fresh hb]
    rfl

/-- Concrete contrast between dynamic scoping and GATlab's lexical scope tags
(`main.tex:1095`, `main.tex:1102-1103`):
in a context with outer scope `(tag 1: [x : "Ob"])` and inner shadowing scope
`(tag 2: [x : "Hom"])`, naive dynamic lookup of `"x"` is captured by `"Hom"`, whereas
scope-tag lookup of the outer identifier `⟨1, 0, "x"⟩` still resolves to `"Ob"`. -/
theorem dynamicLookup_captured_vs_scopeTag_hygienic :
    let outer : Scope ℕ String String := ⟨1, [⟨"x", "Ob"⟩]⟩
    let inner : Scope ℕ String String := ⟨2, [⟨"x", "Hom"⟩]⟩
    let outerId : ScopedIdent ℕ String := ⟨1, 0, "x"⟩
    resolveName [outer] "x" = some outerId ∧
    lookupIdent [outer, inner] outerId = some ⟨"x", "Ob"⟩ ∧
    dynamicLookup [outer, inner] "x" = some ⟨"x", "Hom"⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end Papers.arxiv_2404_04837
