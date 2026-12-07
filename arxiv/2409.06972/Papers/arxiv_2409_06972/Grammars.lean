module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Havel, Zbyněk Křivka, Alexander
   Meduna, "How to Demonstrate Metalinearness and Regularity by Tree-Restricted General
   Grammars", arXiv:2409.06972v1, https://arxiv.org/abs/2409.06972, DOI:
   https://doi.org/10.4204/EPTCS.407.7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.Language
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Option

/-!
# General Grammars, Core Grammar Classes, and Language Families (`arXiv:2409.06972v1`)

This module formalizes Definitions 2 and 3 of
M. Havel, Z. Křivka, and A. Meduna, *How to Demonstrate Metalinearness and Regularity by
Tree-Restricted General Grammars* (`arXiv:2409.06972v1`).

## Main definitions

* `GeneralRule` and `GeneralGrammar`: type-0 (phrase-structure) grammars over terminals `T`
  and nonterminals `N`, with direct derivation `Produces`, `n`-step derivation `DerivesN`,
  reflexive-transitive derivation `Derives`, and generated `language`.
* Rule and grammar classes: `IsPropagating`, `IsNoncontracting`, `IsContextSensitive`,
  `IsContextFree`, `IsLinearCore`, `IsLeftLinearCore`, `IsKurodaNormalForm`, `IsLinear`,
  `IsRightLinear`, and `IsKLinear`.
* Language classes: `IsRecursivelyEnumerable`, `IsContextSensitiveLanguage`,
  `IsLinearLanguage`, `IsKLinearLanguage`, and `IsMetalinear`.

## Main results

* `GeneralGrammar.exists_fin_equiv`: shrinking any grammar's nonterminals to `Fin n`.
* `GeneralGrammar.IsLinearCore.isNoncontracting_iff_isPropagating` and
  `GeneralGrammar.IsNoncontracting.not_nil_mem_language`.
* `isKLinearLanguage_one_iff_isLinearLanguage`, `isKLinearLanguage_of_variable_start_length`,
  and `isKLinearLanguage_mono`.
-/

public section

namespace Papers.arxiv_2409_06972

universe u v w

/-! ### Symbol relabeling -/

/-- Relabel nonterminals in a `Symbol T N` along `f : N → N'` while keeping terminals fixed. -/
def mapSymbolNT {T : Type u} {N : Type v} {N' : Type w} (f : N → N') :
    Symbol T N → Symbol T N'
  | .terminal a => .terminal a
  | .nonterminal A => .nonterminal (f A)

@[simp]
theorem mapSymbolNT_terminal {T : Type u} {N : Type v} {N' : Type w} (f : N → N') (a : T) :
    mapSymbolNT (T := T) f (.terminal a) = .terminal a := by rfl

@[simp]
theorem mapSymbolNT_nonterminal {T : Type u} {N : Type v} {N' : Type w} (f : N → N') (A : N) :
    mapSymbolNT (T := T) f (.nonterminal A) = .nonterminal (f A) := by rfl

/-- `mapSymbolNT f` is injective whenever `f` is injective. -/
theorem mapSymbolNT_injective {T : Type u} {N : Type v} {N' : Type w} {f : N → N'}
    (hf : Function.Injective f) : Function.Injective (mapSymbolNT (T := T) f) := by
  intro s₁ s₂ h
  cases s₁ with
  | terminal a =>
    cases s₂ with
    | terminal b =>
      simp only [mapSymbolNT_terminal, Symbol.terminal.injEq] at h
      exact congrArg Symbol.terminal h
    | nonterminal B =>
      simp only [mapSymbolNT_terminal, mapSymbolNT_nonterminal, reduceCtorEq] at h
  | nonterminal A =>
    cases s₂ with
    | terminal b =>
      simp only [mapSymbolNT_nonterminal, mapSymbolNT_terminal, reduceCtorEq] at h
    | nonterminal B =>
      simp only [mapSymbolNT_nonterminal, Symbol.nonterminal.injEq] at h
      exact congrArg Symbol.nonterminal (hf h)

/-! ### General grammars and derivations -/

/-- A rewriting rule `lhs → rhs` of a general (type-0) grammar whose left-hand side contains at
least one nonterminal symbol. -/
@[ext]
public structure GeneralRule (T : Type u) (N : Type v) where
  /-- Left-hand side sentential string. -/
  lhs : List (Symbol T N)
  /-- Right-hand side sentential string. -/
  rhs : List (Symbol T N)
  /-- The left-hand side contains at least one nonterminal. -/
  lhs_has_nonterminal : ∃ A : N, Symbol.nonterminal A ∈ lhs

/-- A general (type-0 / phrase-structure) grammar `G = (V, T, P, S)` represented by its start
nonterminal `initial` and finite set of rewriting rules `rules`. -/
@[ext]
public structure GeneralGrammar (T : Type u) (N : Type v) where
  /-- Start nonterminal symbol `S`. -/
  initial : N
  /-- Finite set of rewriting rules `P`. -/
  rules : Finset (GeneralRule T N)

namespace GeneralRule

variable {T : Type u} {N : Type v} {N' : Type w}

/-- Direct rewriting `u ⇒ v [r]` by a single rule `r`: `u = p ++ r.lhs ++ q` and
`v = p ++ r.rhs ++ q`. -/
def Rewrites (r : GeneralRule T N) (u v : List (Symbol T N)) : Prop :=
  ∃ p q : List (Symbol T N), u = p ++ r.lhs ++ q ∧ v = p ++ r.rhs ++ q

/-- Map the nonterminal alphabet of a rule along `f : N → N'`. -/
def mapNT (f : N → N') (r : GeneralRule T N) : GeneralRule T N' where
  lhs := r.lhs.map (mapSymbolNT f)
  rhs := r.rhs.map (mapSymbolNT f)
  lhs_has_nonterminal := by
    rcases r.lhs_has_nonterminal with ⟨A, hA⟩
    exact ⟨f A, List.mem_map.mpr ⟨.nonterminal A, hA, rfl⟩⟩

@[simp]
theorem mapNT_lhs (f : N → N') (r : GeneralRule T N) :
    (r.mapNT f).lhs = r.lhs.map (mapSymbolNT f) := by rfl

@[simp]
theorem mapNT_rhs (f : N → N') (r : GeneralRule T N) :
    (r.mapNT f).rhs = r.rhs.map (mapSymbolNT f) := by rfl

/-- Characterization of `Rewrites`. -/
theorem rewrites_iff {r : GeneralRule T N} {u v : List (Symbol T N)} :
    r.Rewrites u v ↔ ∃ p q : List (Symbol T N), u = p ++ r.lhs ++ q ∧ v = p ++ r.rhs ++ q := by
  rfl

/-- Applying `r` to its own left-hand side yields its right-hand side. -/
theorem rewrites_lhs_rhs (r : GeneralRule T N) : r.Rewrites r.lhs r.rhs := by
  exact ⟨[], [], by simp, by simp⟩

/-- Rewriting is preserved by prepending a prefix. -/
theorem Rewrites.append_left {r : GeneralRule T N} {u v : List (Symbol T N)}
    (h : r.Rewrites u v) (p : List (Symbol T N)) : r.Rewrites (p ++ u) (p ++ v) := by
  rcases h with ⟨p', q', rfl, rfl⟩
  exact ⟨p ++ p', q', by simp [List.append_assoc], by simp [List.append_assoc]⟩

/-- Rewriting is preserved by appending a suffix. -/
theorem Rewrites.append_right {r : GeneralRule T N} {u v : List (Symbol T N)}
    (h : r.Rewrites u v) (q : List (Symbol T N)) : r.Rewrites (u ++ q) (v ++ q) := by
  rcases h with ⟨p', q', rfl, rfl⟩
  exact ⟨p', q' ++ q, by simp [List.append_assoc], by simp [List.append_assoc]⟩

/-- Rewriting is preserved by mapping nonterminals. -/
theorem Rewrites.mapNT {r : GeneralRule T N} {u v : List (Symbol T N)} (f : N → N')
    (h : r.Rewrites u v) :
    (r.mapNT f).Rewrites (u.map (mapSymbolNT f)) (v.map (mapSymbolNT f)) := by
  rcases h with ⟨p, q, rfl, rfl⟩
  refine ⟨p.map (mapSymbolNT f), q.map (mapSymbolNT f), ?_, ?_⟩ <;>
    simp [List.map_append]

/-- A rule is *propagating* if its right-hand side is nonempty. -/
def IsPropagating (r : GeneralRule T N) : Prop :=
  r.rhs ≠ []

/-- A rule is *noncontracting* (length-nondecreasing) if `|lhs| ≤ |rhs|`. -/
def IsNoncontracting (r : GeneralRule T N) : Prop :=
  r.lhs.length ≤ r.rhs.length

/-- A rule is *context-sensitive* in Chomsky's sense if it has the form `u A v → u w v` with
`A ∈ N` and `w ≠ ε`. -/
def IsContextSensitive (r : GeneralRule T N) : Prop :=
  ∃ (u v : List (Symbol T N)) (A : N) (w : List (Symbol T N)),
    w ≠ [] ∧ r.lhs = u ++ [.nonterminal A] ++ v ∧ r.rhs = u ++ w ++ v

/-- Every Chomsky context-sensitive rule is noncontracting. -/
theorem IsContextSensitive.isNoncontracting {r : GeneralRule T N}
    (h : r.IsContextSensitive) : r.IsNoncontracting := by
  rcases h with ⟨u, v, A, w, hw, hl, hr⟩
  rw [IsNoncontracting, hl, hr]
  have hw1 : 1 ≤ w.length := List.length_pos_of_ne_nil hw
  simp only [List.length_append, List.length_singleton]
  omega

/-- Every Chomsky context-sensitive rule is propagating. -/
theorem IsContextSensitive.isPropagating {r : GeneralRule T N}
    (h : r.IsContextSensitive) : r.IsPropagating := by
  rcases h with ⟨u, v, A, w, hw, _, hr⟩
  intro hnil
  rw [hr] at hnil
  simp only [List.append_eq_nil_iff] at hnil
  exact hw hnil.1.2

/-- A rule is *context-free* if its left-hand side is a single nonterminal. -/
def IsContextFree (r : GeneralRule T N) : Prop :=
  ∃ A : N, r.lhs = [.nonterminal A]

/-- A non-context-free binary rule of the form `AB → CD` with `A, B, C, D ∈ N`. -/
def IsBinaryNonCF (r : GeneralRule T N) : Prop :=
  ∃ A B C D : N,
    r.lhs = [.nonterminal A, .nonterminal B] ∧ r.rhs = [.nonterminal C, .nonterminal D]

/-- A branching rule of the form `A → BC` with `A, B, C ∈ N`. -/
def IsBranching (r : GeneralRule T N) : Prop :=
  ∃ A B C : N, r.lhs = [.nonterminal A] ∧ r.rhs = [.nonterminal B, .nonterminal C]

/-- A linear rule of the form `A → x E y` with `A ∈ N`, `E ∈ N ∪ {ε}`, `x, y ∈ T*`. -/
def IsLinearRule (r : GeneralRule T N) : Prop :=
  ∃ (A : N) (x y : List T) (E : Option N),
    r.lhs = [.nonterminal A] ∧
      r.rhs = x.map Symbol.terminal ++ (E.map Symbol.nonterminal).toList ++ y.map Symbol.terminal

/-- A right-linear (third form of *left linear core* in Definition 2) rule of the form
`A → x E` with `A ∈ N`, `E ∈ N ∪ {ε}`, `x ∈ T*`. -/
def IsRightLinearRule (r : GeneralRule T N) : Prop :=
  ∃ (A : N) (x : List T) (E : Option N),
    r.lhs = [.nonterminal A] ∧
      r.rhs = x.map Symbol.terminal ++ (E.map Symbol.nonterminal).toList

/-- Every right-linear rule is a linear rule (with empty right terminal string). -/
theorem IsRightLinearRule.isLinearRule {r : GeneralRule T N} (h : r.IsRightLinearRule) :
    r.IsLinearRule := by
  rcases h with ⟨A, x, E, hl, hr⟩
  exact ⟨A, x, [], E, hl, by simpa using hr⟩

/-- A *linear core* rule has one of the forms `AB → CD`, `A → BC`, or `A → x E y`. -/
def IsLinearCore (r : GeneralRule T N) : Prop :=
  r.IsBinaryNonCF ∨ r.IsBranching ∨ r.IsLinearRule

/-- A *left linear core* rule has one of the forms `AB → CD`, `A → BC`, or `A → x E`. -/
def IsLeftLinearCore (r : GeneralRule T N) : Prop :=
  r.IsBinaryNonCF ∨ r.IsBranching ∨ r.IsRightLinearRule

/-- Every left linear core rule is a linear core rule. -/
theorem IsLeftLinearCore.isLinearCore {r : GeneralRule T N} (h : r.IsLeftLinearCore) :
    r.IsLinearCore := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h.isLinearRule)

/-- A rule in *Kuroda normal form* (KNF) has one of the forms `AB → CD`, `A → BC`, `A → B`,
`A → a`, or `A → ε`. -/
def IsKurodaNormalForm (r : GeneralRule T N) : Prop :=
  r.IsBinaryNonCF ∨ r.IsBranching ∨
    (∃ A B : N, r.lhs = [.nonterminal A] ∧ r.rhs = [.nonterminal B]) ∨
    (∃ (A : N) (a : T), r.lhs = [.nonterminal A] ∧ r.rhs = [.terminal a]) ∨
    (∃ A : N, r.lhs = [.nonterminal A] ∧ r.rhs = [])

/-- Every Kuroda normal form rule is a left linear core rule. -/
theorem IsKurodaNormalForm.isLeftLinearCore {r : GeneralRule T N} (h : r.IsKurodaNormalForm) :
    r.IsLeftLinearCore := by
  rcases h with h | h | ⟨A, B, hl, hr⟩ | ⟨A, a, hl, hr⟩ | ⟨A, hl, hr⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨A, [], some B, hl, by simpa using hr⟩)
  · exact Or.inr (Or.inr ⟨A, [a], none, hl, by simpa using hr⟩)
  · exact Or.inr (Or.inr ⟨A, [], none, hl, by simpa using hr⟩)

/-- Every Kuroda normal form rule is a linear core rule. -/
theorem IsKurodaNormalForm.isLinearCore {r : GeneralRule T N} (h : r.IsKurodaNormalForm) :
    r.IsLinearCore :=
  h.isLeftLinearCore.isLinearCore

/-- For a linear core rule, being noncontracting is equivalent to being propagating. -/
theorem IsLinearCore.isNoncontracting_iff_isPropagating {r : GeneralRule T N}
    (h : r.IsLinearCore) : r.IsNoncontracting ↔ r.IsPropagating := by
  constructor
  · intro hnc hnil
    have hlen : 1 ≤ r.lhs.length := by
      rcases r.lhs_has_nonterminal with ⟨A, hA⟩
      exact List.length_pos_of_mem hA
    rw [IsNoncontracting, hnil, List.length_nil] at hnc
    omega
  · intro hprop
    rcases h with ⟨A, B, C, D, hl, hr⟩ | ⟨A, B, C, hl, hr⟩ | ⟨A, x, y, E, hl, hr⟩
    · simp [IsNoncontracting, hl, hr]
    · simp [IsNoncontracting, hl, hr]
    · rw [IsNoncontracting, hl]
      have hpos : 1 ≤ r.rhs.length := List.length_pos_of_ne_nil hprop
      simpa using hpos

/-- Characterization of `IsPropagating`. -/
theorem isPropagating_iff {r : GeneralRule T N} : r.IsPropagating ↔ r.rhs ≠ [] := by rfl

/-- Characterization of `IsNoncontracting`. -/
theorem isNoncontracting_iff {r : GeneralRule T N} :
    r.IsNoncontracting ↔ r.lhs.length ≤ r.rhs.length := by rfl

/-- Characterization of `IsContextSensitive`. -/
theorem isContextSensitive_iff {r : GeneralRule T N} :
    r.IsContextSensitive ↔
      ∃ (u v : List (Symbol T N)) (A : N) (w : List (Symbol T N)),
        w ≠ [] ∧ r.lhs = u ++ [.nonterminal A] ++ v ∧ r.rhs = u ++ w ++ v := by rfl

/-- Characterization of `IsContextFree`. -/
theorem isContextFree_iff {r : GeneralRule T N} :
    r.IsContextFree ↔ ∃ A : N, r.lhs = [.nonterminal A] := by rfl

/-- Characterization of `IsBinaryNonCF`. -/
theorem isBinaryNonCF_iff {r : GeneralRule T N} :
    r.IsBinaryNonCF ↔ ∃ A B C D : N,
      r.lhs = [.nonterminal A, .nonterminal B] ∧ r.rhs = [.nonterminal C, .nonterminal D] := by rfl

/-- Characterization of `IsBranching`. -/
theorem isBranching_iff {r : GeneralRule T N} :
    r.IsBranching ↔ ∃ A B C : N,
      r.lhs = [.nonterminal A] ∧ r.rhs = [.nonterminal B, .nonterminal C] := by rfl

/-- Characterization of `IsLinearRule`. -/
theorem isLinearRule_iff {r : GeneralRule T N} :
    r.IsLinearRule ↔ ∃ (A : N) (x y : List T) (E : Option N),
      r.lhs = [.nonterminal A] ∧
        r.rhs = x.map Symbol.terminal ++ (E.map Symbol.nonterminal).toList ++
          y.map Symbol.terminal := by rfl

/-- Characterization of `IsRightLinearRule`. -/
theorem isRightLinearRule_iff {r : GeneralRule T N} :
    r.IsRightLinearRule ↔ ∃ (A : N) (x : List T) (E : Option N),
      r.lhs = [.nonterminal A] ∧
        r.rhs = x.map Symbol.terminal ++ (E.map Symbol.nonterminal).toList := by rfl

/-- Characterization of `IsLinearCore`. -/
theorem isLinearCore_iff {r : GeneralRule T N} :
    r.IsLinearCore ↔ r.IsBinaryNonCF ∨ r.IsBranching ∨ r.IsLinearRule := by rfl

/-- Characterization of `IsLeftLinearCore`. -/
theorem isLeftLinearCore_iff {r : GeneralRule T N} :
    r.IsLeftLinearCore ↔ r.IsBinaryNonCF ∨ r.IsBranching ∨ r.IsRightLinearRule := by rfl

/-- Characterization of `IsKurodaNormalForm`. -/
theorem isKurodaNormalForm_iff {r : GeneralRule T N} :
    r.IsKurodaNormalForm ↔
      r.IsBinaryNonCF ∨ r.IsBranching ∨
        (∃ A B : N, r.lhs = [.nonterminal A] ∧ r.rhs = [.nonterminal B]) ∨
        (∃ (A : N) (a : T), r.lhs = [.nonterminal A] ∧ r.rhs = [.terminal a]) ∨
        (∃ A : N, r.lhs = [.nonterminal A] ∧ r.rhs = []) := by rfl

/-- Mapping nonterminals preserves `IsPropagating`. -/
theorem IsPropagating.mapNT {r : GeneralRule T N} (f : N → N') (h : r.IsPropagating) :
    (r.mapNT f).IsPropagating := by
  intro hnil
  exact h (List.map_eq_nil_iff.mp hnil)

/-- Mapping nonterminals preserves `IsNoncontracting`. -/
theorem IsNoncontracting.mapNT {r : GeneralRule T N} (f : N → N') (h : r.IsNoncontracting) :
    (r.mapNT f).IsNoncontracting := by
  simpa [IsNoncontracting] using h

/-- Mapping nonterminals preserves `IsContextSensitive`. -/
theorem IsContextSensitive.mapNT {r : GeneralRule T N} (f : N → N') (h : r.IsContextSensitive) :
    (r.mapNT f).IsContextSensitive := by
  rcases h with ⟨u, v, A, w, hw, hl, hr⟩
  refine ⟨u.map (mapSymbolNT f), v.map (mapSymbolNT f), f A, w.map (mapSymbolNT f), ?_, ?_, ?_⟩
  · intro hnil
    exact hw (List.map_eq_nil_iff.mp hnil)
  · simp [hl, List.map_append]
  · simp [hr, List.map_append]

/-- Mapping nonterminals preserves `IsContextFree`. -/
theorem IsContextFree.mapNT {r : GeneralRule T N} (f : N → N') (h : r.IsContextFree) :
    (r.mapNT f).IsContextFree := by
  rcases h with ⟨A, hl⟩
  exact ⟨f A, by simp [hl]⟩

/-- Mapping nonterminals preserves `IsBinaryNonCF`. -/
theorem IsBinaryNonCF.mapNT {r : GeneralRule T N} (f : N → N') (h : r.IsBinaryNonCF) :
    (r.mapNT f).IsBinaryNonCF := by
  rcases h with ⟨A, B, C, D, hl, hr⟩
  exact ⟨f A, f B, f C, f D, by simp [hl], by simp [hr]⟩

/-- Mapping nonterminals preserves `IsBranching`. -/
theorem IsBranching.mapNT {r : GeneralRule T N} (f : N → N') (h : r.IsBranching) :
    (r.mapNT f).IsBranching := by
  rcases h with ⟨A, B, C, hl, hr⟩
  exact ⟨f A, f B, f C, by simp [hl], by simp [hr]⟩

/-- Mapping nonterminals preserves `IsLinearRule`. -/
theorem IsLinearRule.mapNT {r : GeneralRule T N} (f : N → N') (h : r.IsLinearRule) :
    (r.mapNT f).IsLinearRule := by
  rcases h with ⟨A, x, y, E, hl, hr⟩
  refine ⟨f A, x, y, E.map f, by simp [hl], ?_⟩
  cases E <;> simp [hr, List.map_append, List.map_map, Function.comp_def]

/-- Mapping nonterminals preserves `IsRightLinearRule`. -/
theorem IsRightLinearRule.mapNT {r : GeneralRule T N} (f : N → N') (h : r.IsRightLinearRule) :
    (r.mapNT f).IsRightLinearRule := by
  rcases h with ⟨A, x, E, hl, hr⟩
  refine ⟨f A, x, E.map f, by simp [hl], ?_⟩
  cases E <;> simp [hr, List.map_append, List.map_map, Function.comp_def]

/-- Mapping nonterminals preserves `IsLinearCore`. -/
theorem IsLinearCore.mapNT {r : GeneralRule T N} (f : N → N') (h : r.IsLinearCore) :
    (r.mapNT f).IsLinearCore := by
  rcases h with h | h | h
  · exact Or.inl (h.mapNT f)
  · exact Or.inr (Or.inl (h.mapNT f))
  · exact Or.inr (Or.inr (h.mapNT f))

/-- Mapping nonterminals preserves `IsLeftLinearCore`. -/
theorem IsLeftLinearCore.mapNT {r : GeneralRule T N} (f : N → N') (h : r.IsLeftLinearCore) :
    (r.mapNT f).IsLeftLinearCore := by
  rcases h with h | h | h
  · exact Or.inl (h.mapNT f)
  · exact Or.inr (Or.inl (h.mapNT f))
  · exact Or.inr (Or.inr (h.mapNT f))

/-- Mapping nonterminals preserves `IsKurodaNormalForm`. -/
theorem IsKurodaNormalForm.mapNT {r : GeneralRule T N} (f : N → N') (h : r.IsKurodaNormalForm) :
    (r.mapNT f).IsKurodaNormalForm := by
  rcases h with h | h | ⟨A, B, hl, hr⟩ | ⟨A, a, hl, hr⟩ | ⟨A, hl, hr⟩
  · exact Or.inl (h.mapNT f)
  · exact Or.inr (Or.inl (h.mapNT f))
  · exact Or.inr (Or.inr (Or.inl ⟨f A, f B, by simp [hl], by simp [hr]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨f A, a, by simp [hl], by simp [hr]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨f A, by simp [hl], by simp [hr]⟩)))

end GeneralRule

namespace GeneralGrammar

variable {T : Type u} {N : Type v} {N' : Type w}

/-- Direct derivation `u ⇒ v` in a general grammar `G`. -/
def Produces (G : GeneralGrammar T N) (u v : List (Symbol T N)) : Prop :=
  ∃ r ∈ G.rules, r.Rewrites u v

/-- Exact `n`-step derivation `u ⇒^n v` in a general grammar `G`. -/
inductive DerivesN (G : GeneralGrammar T N) :
    ℕ → List (Symbol T N) → List (Symbol T N) → Prop
  | zero (u : List (Symbol T N)) : DerivesN G 0 u u
  | succ {n : ℕ} {u v w : List (Symbol T N)} :
      DerivesN G n u v → G.Produces v w → DerivesN G (n + 1) u w

/-- Reflexive-transitive derivation `u ⇒* v` in a general grammar `G`. -/
def Derives (G : GeneralGrammar T N) : List (Symbol T N) → List (Symbol T N) → Prop :=
  Relation.ReflTransGen G.Produces

/-- Transitive derivation `u ⇒+ v` in a general grammar `G`. -/
def DerivesPlus (G : GeneralGrammar T N) : List (Symbol T N) → List (Symbol T N) → Prop :=
  Relation.TransGen G.Produces

/-- The language `L(G) = {w ∈ T* | S ⇒* w}` generated by a general grammar `G`. -/
def language (G : GeneralGrammar T N) : Language T :=
  {w : List T | G.Derives [.nonterminal G.initial] (w.map Symbol.terminal)}

/-- Characterization of `Produces`. -/
theorem produces_iff {G : GeneralGrammar T N} {u v : List (Symbol T N)} :
    G.Produces u v ↔ ∃ r ∈ G.rules, r.Rewrites u v := by rfl

/-- Characterization of `Derives` as `Relation.ReflTransGen G.Produces`. -/
theorem derives_iff {G : GeneralGrammar T N} {u v : List (Symbol T N)} :
    G.Derives u v ↔ Relation.ReflTransGen G.Produces u v := by rfl

/-- Characterization of `DerivesPlus` as `Relation.TransGen G.Produces`. -/
theorem derivesPlus_iff {G : GeneralGrammar T N} {u v : List (Symbol T N)} :
    G.DerivesPlus u v ↔ Relation.TransGen G.Produces u v := by rfl

/-- Splitting the first step of an `(n + 1)`-step derivation. -/
theorem derivesN_succ_head_iff {G : GeneralGrammar T N} {n : ℕ} {u w : List (Symbol T N)} :
    G.DerivesN (n + 1) u w ↔ ∃ v, G.Produces u v ∧ G.DerivesN n v w := by
  constructor
  · intro h
    induction n generalizing w with
    | zero =>
      cases h with
      | succ h0 hstep =>
        cases h0 with
        | zero => exact ⟨_, hstep, .zero _⟩
    | succ m ih =>
      cases h with
      | succ hprev hstep =>
        rcases ih hprev with ⟨v₀, hv₀, hm₀⟩
        exact ⟨v₀, hv₀, .succ hm₀ hstep⟩
  · rintro ⟨v, hstep, hrem⟩
    induction hrem with
    | zero => exact .succ (.zero _) hstep
    | succ _ hst ih => exact .succ (ih hstep) hst

/-- Membership in `G.language`. -/
theorem mem_language_iff (G : GeneralGrammar T N) (w : List T) :
    w ∈ G.language ↔ G.Derives [.nonterminal G.initial] (w.map Symbol.terminal) :=
  by rfl

/-- Reflexivity of `Derives`. -/
theorem Derives.refl (G : GeneralGrammar T N) (u : List (Symbol T N)) : G.Derives u u :=
  @Relation.ReflTransGen.refl _ G.Produces u

/-- Single step lifts to `Derives`. -/
theorem Produces.derives {G : GeneralGrammar T N} {u v : List (Symbol T N)}
    (h : G.Produces u v) : G.Derives u v :=
  Relation.ReflTransGen.single h

/-- Transitivity of `Derives`. -/
theorem Derives.trans {G : GeneralGrammar T N} {u v w : List (Symbol T N)}
    (h₁ : G.Derives u v) (h₂ : G.Derives v w) : G.Derives u w :=
  Relation.ReflTransGen.trans h₁ h₂

/-- `Derives` followed by `Produces`. -/
theorem Derives.tail {G : GeneralGrammar T N} {u v w : List (Symbol T N)}
    (h₁ : G.Derives u v) (h₂ : G.Produces v w) : G.Derives u w :=
  Relation.ReflTransGen.tail h₁ h₂

/-- `Produces` followed by `Derives`. -/
theorem Produces.head {G : GeneralGrammar T N} {u v w : List (Symbol T N)}
    (h₁ : G.Produces u v) (h₂ : G.Derives v w) : G.Derives u w :=
  Relation.ReflTransGen.head h₁ h₂

/-- Equivalence between `Derives` and `∃ n, DerivesN G n`. -/
theorem derives_iff_exists_derivesN (G : GeneralGrammar T N) (u v : List (Symbol T N)) :
    G.Derives u v ↔ ∃ n : ℕ, G.DerivesN n u v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, .zero _⟩
    | tail _ hstep ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, .succ hn hstep⟩
  · rintro ⟨n, h⟩
    induction h with
    | zero _ => exact .refl _ _
    | succ _ hstep ih => exact ih.tail hstep

/-- `Produces` is preserved by prepending a prefix. -/
theorem Produces.append_left {G : GeneralGrammar T N} {u v : List (Symbol T N)}
    (h : G.Produces u v) (p : List (Symbol T N)) : G.Produces (p ++ u) (p ++ v) := by
  rcases h with ⟨r, hr, hrw⟩
  exact ⟨r, hr, hrw.append_left p⟩

/-- `Produces` is preserved by appending a suffix. -/
theorem Produces.append_right {G : GeneralGrammar T N} {u v : List (Symbol T N)}
    (h : G.Produces u v) (q : List (Symbol T N)) : G.Produces (u ++ q) (v ++ q) := by
  rcases h with ⟨r, hr, hrw⟩
  exact ⟨r, hr, hrw.append_right q⟩

/-- `Derives` is preserved by prepending a prefix. -/
theorem Derives.append_left {G : GeneralGrammar T N} {u v : List (Symbol T N)}
    (h : G.Derives u v) (p : List (Symbol T N)) : G.Derives (p ++ u) (p ++ v) := by
  induction h with
  | refl => exact .refl _ _
  | tail _ hstep ih => exact ih.tail (hstep.append_left p)

/-- `Derives` is preserved by appending a suffix. -/
theorem Derives.append_right {G : GeneralGrammar T N} {u v : List (Symbol T N)}
    (h : G.Derives u v) (q : List (Symbol T N)) : G.Derives (u ++ q) (v ++ q) := by
  induction h with
  | refl => exact .refl _ _
  | tail _ hstep ih => exact ih.tail (hstep.append_right q)

/-- Concatenation of two derivations. -/
theorem Derives.append {G : GeneralGrammar T N} {u₁ v₁ u₂ v₂ : List (Symbol T N)}
    (h₁ : G.Derives u₁ v₁) (h₂ : G.Derives u₂ v₂) : G.Derives (u₁ ++ u₂) (v₁ ++ v₂) :=
  (h₁.append_right u₂).trans (h₂.append_left v₁)

/-- A terminal string cannot be rewritten by any rule of a general grammar. -/
theorem not_produces_map_terminal (G : GeneralGrammar T N) (w : List T)
    (v : List (Symbol T N)) : ¬ G.Produces (w.map Symbol.terminal) v := by
  rintro ⟨r, _, p, q, heq, _⟩
  rcases r.lhs_has_nonterminal with ⟨A, hA⟩
  have hmem : Symbol.nonterminal A ∈ w.map Symbol.terminal := by
    rw [heq]
    exact List.mem_append_left q (List.mem_append_right p hA)
  rcases List.mem_map.mp hmem with ⟨a, _, ha⟩
  cases ha

/-- A terminal string only derives itself. -/
theorem derives_map_terminal_iff (G : GeneralGrammar T N) (w : List T)
    (v : List (Symbol T N)) :
    G.Derives (w.map Symbol.terminal) v ↔ v = w.map Symbol.terminal := by
  constructor
  · intro h
    cases Relation.ReflTransGen.cases_head h with
    | inl heq => exact heq.symm
    | inr hstep =>
      rcases hstep with ⟨u, hu, _⟩
      exact (G.not_produces_map_terminal w u hu).elim
  · rintro rfl
    exact .refl _ _

/-- Map the nonterminal alphabet of a general grammar along `f : N → N'`. -/
noncomputable def mapNT (f : N → N') (G : GeneralGrammar T N) : GeneralGrammar T N' := by
  classical
  exact ⟨f G.initial, G.rules.image (GeneralRule.mapNT f)⟩

@[simp]
theorem mapNT_initial (f : N → N') (G : GeneralGrammar T N) :
    (G.mapNT f).initial = f G.initial := by rfl

theorem mem_mapNT_rules {f : N → N'} {G : GeneralGrammar T N} {r' : GeneralRule T N'} :
    r' ∈ (G.mapNT f).rules ↔ ∃ r ∈ G.rules, r.mapNT f = r' := by
  classical
  simp [mapNT]

/-- Forward simulation under `mapNT`. -/
theorem Produces.mapNT {G : GeneralGrammar T N} {u v : List (Symbol T N)} (f : N → N')
    (h : G.Produces u v) :
    (G.mapNT f).Produces (u.map (mapSymbolNT f)) (v.map (mapSymbolNT f)) := by
  rcases h with ⟨r, hr, hrw⟩
  exact ⟨r.mapNT f, mem_mapNT_rules.mpr ⟨r, hr, rfl⟩, hrw.mapNT f⟩

/-- Forward derivation simulation under `mapNT`. -/
theorem Derives.mapNT {G : GeneralGrammar T N} {u v : List (Symbol T N)} (f : N → N')
    (h : G.Derives u v) :
    (G.mapNT f).Derives (u.map (mapSymbolNT f)) (v.map (mapSymbolNT f)) := by
  induction h with
  | refl => exact .refl _ _
  | tail _ hstep ih => exact ih.tail (hstep.mapNT f)

/-- Backward step simulation under injective `mapNT`. -/
theorem produces_of_mapNT {G : GeneralGrammar T N} {f : N → N'} (hf : Function.Injective f)
    {u : List (Symbol T N)} {v' : List (Symbol T N')}
    (h : (G.mapNT f).Produces (u.map (mapSymbolNT f)) v') :
    ∃ v : List (Symbol T N), G.Produces u v ∧ v.map (mapSymbolNT f) = v' := by
  rcases h with ⟨r', hr', p', q', heq, rfl⟩
  rcases mem_mapNT_rules.mp hr' with ⟨r, hr, rfl⟩
  have hlen : p'.length + r.lhs.length + q'.length = u.length := by
    have := congrArg List.length heq
    simp [GeneralRule.mapNT] at this
    omega
  set p := u.take p'.length
  set mid := (u.drop p'.length).take r.lhs.length
  set q := u.drop (p'.length + r.lhs.length)
  have hu : u = p ++ mid ++ q := by
    simp only [p, mid, q]
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hmap_eq :
      p.map (mapSymbolNT f) ++ mid.map (mapSymbolNT f) ++ q.map (mapSymbolNT f) =
        p' ++ r.lhs.map (mapSymbolNT f) ++ q' := by
    rw [← List.map_append, ← List.map_append, ← hu]
    simpa [GeneralRule.mapNT] using heq
  have hp_len : (p.map (mapSymbolNT f)).length = p'.length := by
    simp [p]; omega
  have hmid_len : (mid.map (mapSymbolNT f)).length = (r.lhs.map (mapSymbolNT f)).length := by
    simp [mid]; omega
  have h1 : p.map (mapSymbolNT f) = p' := by
    have := congrArg (List.take p'.length) hmap_eq
    rw [List.append_assoc, List.append_assoc] at this
    simpa [List.take_left', hp_len] using this
  have hrest : mid.map (mapSymbolNT f) ++ q.map (mapSymbolNT f) =
      r.lhs.map (mapSymbolNT f) ++ q' := by
    rw [List.append_assoc, List.append_assoc, h1] at hmap_eq
    exact List.append_cancel_left hmap_eq
  have h2 : mid.map (mapSymbolNT f) = r.lhs.map (mapSymbolNT f) := by
    have := congrArg (List.take (r.lhs.map (mapSymbolNT f)).length) hrest
    simpa [List.take_left', hmid_len] using this
  have h3 : q.map (mapSymbolNT f) = q' := by
    rw [h2] at hrest
    exact List.append_cancel_left hrest
  have hmid : mid = r.lhs := List.map_injective_iff.mpr (mapSymbolNT_injective hf) h2
  refine ⟨p ++ r.rhs ++ q, ⟨r, hr, p, q, by rw [← hmid]; exact hu, rfl⟩, ?_⟩
  simp [GeneralRule.mapNT, List.map_append, h1, h3]

/-- Injective relabeling of nonterminals preserves the generated language. -/
theorem language_mapNT {G : GeneralGrammar T N} {f : N → N'} (hf : Function.Injective f) :
    (G.mapNT f).language = G.language := by
  ext w
  simp only [mem_language_iff, mapNT_initial]
  constructor
  · intro h
    have hmap : ∀ u v', (G.mapNT f).Derives (u.map (mapSymbolNT f)) v' →
        ∃ v, G.Derives u v ∧ v.map (mapSymbolNT f) = v' := by
      intro u v' hder
      induction hder with
      | refl => exact ⟨u, .refl _ _, rfl⟩
      | tail _ hstep ih =>
        rcases ih with ⟨v, hv, rfl⟩
        rcases produces_of_mapNT hf hstep with ⟨v₂, hv₂, rfl⟩
        exact ⟨v₂, hv.tail hv₂, rfl⟩
    have h' : (G.mapNT f).Derives ([.nonterminal G.initial].map (mapSymbolNT f))
        (w.map Symbol.terminal) := by
      simpa using h
    rcases hmap _ _ h' with ⟨v, hv, hveq⟩
    have hveq' : v.map (mapSymbolNT f) = (w.map Symbol.terminal).map (mapSymbolNT f) := by
      rw [hveq]
      simp [List.map_map, Function.comp_def]
    have hv_eq : v = w.map Symbol.terminal :=
      List.map_injective_iff.mpr (mapSymbolNT_injective hf) hveq'
    rwa [← hv_eq]
  · intro h
    have h' := h.mapNT f
    simpa [List.map_map, Function.comp_def] using h'

/-- Extract all nonterminals occurring in a list of grammar symbols. -/
def nonterminalsOfList (s : List (Symbol T N)) : List N :=
  s.filterMap fun sym =>
    match sym with
    | .terminal _ => none
    | .nonterminal A => some A

/-- Membership in `nonterminalsOfList`. -/
theorem mem_nonterminalsOfList {s : List (Symbol T N)} {A : N} :
    A ∈ nonterminalsOfList s ↔ Symbol.nonterminal A ∈ s := by
  simp only [nonterminalsOfList, List.mem_filterMap]
  constructor
  · rintro ⟨sym, hsym, heq⟩
    cases sym with
    | terminal _ => cases heq
    | nonterminal B =>
      simp only [Option.some.injEq] at heq
      rwa [← heq]
  · intro hA
    exact ⟨.nonterminal A, hA, rfl⟩

/-- Finite set of all active nonterminals occurring in `G` (its start symbol and all rules). -/
noncomputable def activeNT (G : GeneralGrammar T N) : Finset N := by
  classical
  exact insert G.initial
    (G.rules.biUnion fun r =>
      (nonterminalsOfList r.lhs).toFinset ∪ (nonterminalsOfList r.rhs).toFinset)

theorem initial_mem_activeNT (G : GeneralGrammar T N) : G.initial ∈ G.activeNT := by
  classical
  exact Finset.mem_insert_self G.initial _

theorem mem_activeNT_of_lhs {G : GeneralGrammar T N} {r : GeneralRule T N} (hr : r ∈ G.rules)
    {A : N} (hA : Symbol.nonterminal A ∈ r.lhs) : A ∈ G.activeNT := by
  classical
  simp only [activeNT, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_union,
    List.mem_toFinset, mem_nonterminalsOfList]
  exact Or.inr ⟨r, hr, Or.inl hA⟩

theorem mem_activeNT_of_rhs {G : GeneralGrammar T N} {r : GeneralRule T N} (hr : r ∈ G.rules)
    {A : N} (hA : Symbol.nonterminal A ∈ r.rhs) : A ∈ G.activeNT := by
  classical
  simp only [activeNT, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_union,
    List.mem_toFinset, mem_nonterminalsOfList]
  exact Or.inr ⟨r, hr, Or.inr hA⟩

/-- Restrict any general grammar over `N : Type v` to a finite `Type 0` nonterminal alphabet
`Fin (G.activeNT.card)` preserving the language and every rule-level property. -/
theorem exists_fin_equiv (G : GeneralGrammar T N) :
    ∃ (n : ℕ) (G' : GeneralGrammar T (Fin n)) (e : {A // A ∈ G.activeNT} ≃ Fin n),
      G'.language = G.language ∧
      G'.initial = e ⟨G.initial, G.initial_mem_activeNT⟩ ∧
      (∀ r' ∈ G'.rules, ∃ r ∈ G.rules, ∃ (f : N → Fin n),
        (∀ A (hA : A ∈ G.activeNT), f A = e ⟨A, hA⟩) ∧ r.mapNT f = r') := by
  classical
  let e : {A // A ∈ G.activeNT} ≃ Fin G.activeNT.card := G.activeNT.equivFin
  let d0 : Fin G.activeNT.card := e ⟨G.initial, G.initial_mem_activeNT⟩
  let f : N → Fin G.activeNT.card := fun A =>
    if h : A ∈ G.activeNT then e ⟨A, h⟩ else d0
  let g : Fin G.activeNT.card → N := fun i => (e.symm i).val
  have hgf : ∀ A ∈ G.activeNT, g (f A) = A := by
    intro A hA
    simp [f, g, hA]
  have hfg : ∀ i, f (g i) = i := by
    intro i
    simp [f, g, (e.symm i).property]
  have hg_inj : Function.Injective g := by
    intro i j hij
    have := congrArg f hij
    simpa [hfg] using this
  let G' : GeneralGrammar T (Fin G.activeNT.card) := G.mapNT f
  have hr_id : ∀ r ∈ G.rules, (r.mapNT f).mapNT g = r := by
    intro r hr
    ext1
    · simp only [GeneralRule.mapNT_lhs, List.map_map]
      rw [List.map_congr_left (g := id), List.map_id]
      intro sym hsym
      cases sym with
      | terminal a => rfl
      | nonterminal A =>
        simp [hgf A (G.mem_activeNT_of_lhs hr hsym)]
    · simp only [GeneralRule.mapNT_rhs, List.map_map]
      rw [List.map_congr_left (g := id), List.map_id]
      intro sym hsym
      cases sym with
      | terminal a => rfl
      | nonterminal A =>
        simp [hgf A (G.mem_activeNT_of_rhs hr hsym)]
  have hmap_back : G'.mapNT g = G := by
    ext1
    · simp [G', mapNT_initial, hgf _ G.initial_mem_activeNT]
    · ext r
      simp only [mem_mapNT_rules, G']
      constructor
      · rintro ⟨_, ⟨r₀, hr₀, rfl⟩, rfl⟩
        rwa [hr_id r₀ hr₀]
      · intro hr
        exact ⟨r.mapNT f, ⟨r, hr, rfl⟩, hr_id r hr⟩
  refine ⟨G.activeNT.card, G', e, ?_, ?_, ?_⟩
  · have := language_mapNT (G := G') hg_inj
    rw [hmap_back] at this
    exact this.symm
  · simp [G', mapNT_initial, f, G.initial_mem_activeNT]
  · intro r' hr'
    rcases mem_mapNT_rules.mp hr' with ⟨r, hr, rfl⟩
    exact ⟨r, hr, f, fun A hA => by simp [f, hA], rfl⟩

/-! ### Grammar classes (Definitions 2 and 3) -/

/-- `G` is *propagating* if every rule has nonempty right-hand side. -/
def IsPropagating (G : GeneralGrammar T N) : Prop :=
  ∀ r ∈ G.rules, r.IsPropagating

/-- `G` is *noncontracting* if every rule satisfies `|lhs| ≤ |rhs|`. -/
def IsNoncontracting (G : GeneralGrammar T N) : Prop :=
  ∀ r ∈ G.rules, r.IsNoncontracting

/-- `G` is *context-sensitive* if every rule has the Chomsky context-sensitive form
`u A v → u w v` (`w ≠ ε`). -/
def IsContextSensitive (G : GeneralGrammar T N) : Prop :=
  ∀ r ∈ G.rules, r.IsContextSensitive

/-- `G` is *context-free* if every rule has a single nonterminal on its left-hand side. -/
def IsContextFree (G : GeneralGrammar T N) : Prop :=
  ∀ r ∈ G.rules, r.IsContextFree

/-- `G` is a *linear core* general grammar if every rule has one of the forms
`AB → CD`, `A → BC`, or `A → x E y`. -/
def IsLinearCore (G : GeneralGrammar T N) : Prop :=
  ∀ r ∈ G.rules, r.IsLinearCore

/-- `G` is a *left linear core* general grammar if every rule has one of the forms
`AB → CD`, `A → BC`, or `A → x E`. -/
def IsLeftLinearCore (G : GeneralGrammar T N) : Prop :=
  ∀ r ∈ G.rules, r.IsLeftLinearCore

/-- `G` is in *Kuroda normal form* (KNF). -/
def IsKurodaNormalForm (G : GeneralGrammar T N) : Prop :=
  ∀ r ∈ G.rules, r.IsKurodaNormalForm

/-- `G` is a *linear grammar* if every rule has the form `A → x E y`. -/
def IsLinear (G : GeneralGrammar T N) : Prop :=
  ∀ r ∈ G.rules, r.IsLinearRule

/-- `G` is a *right-linear grammar* if every rule has the form `A → x E`. -/
def IsRightLinear (G : GeneralGrammar T N) : Prop :=
  ∀ r ∈ G.rules, r.IsRightLinearRule

/-- `G` is a *`k`-linear grammar* (following Rozenberg–Salomaa §6.2 where
the start symbol does not recur on right-hand sides): every rule has one of the forms
`A → x`, `A → x B y` (with `A, B ∈ N \ {S}`), or `S → W` with `W ∈ (N \ {S})^k`. -/
def IsKLinear (k : ℕ) (G : GeneralGrammar T N) : Prop :=
  ∀ r ∈ G.rules,
    (∃ (A : N) (x : List T), A ≠ G.initial ∧
      r.lhs = [.nonterminal A] ∧ r.rhs = x.map Symbol.terminal) ∨
    (∃ (A B : N) (x y : List T), A ≠ G.initial ∧ B ≠ G.initial ∧
      r.lhs = [.nonterminal A] ∧
      r.rhs = x.map Symbol.terminal ++ [.nonterminal B] ++ y.map Symbol.terminal) ∨
    (∃ ws : List N, ws.length = k ∧ (∀ B ∈ ws, B ≠ G.initial) ∧
      r.lhs = [.nonterminal G.initial] ∧ r.rhs = ws.map Symbol.nonterminal)

/-- Characterization of `IsPropagating`. -/
theorem isPropagating_iff {G : GeneralGrammar T N} :
    G.IsPropagating ↔ ∀ r ∈ G.rules, r.IsPropagating := by rfl

/-- Characterization of `IsNoncontracting`. -/
theorem isNoncontracting_iff {G : GeneralGrammar T N} :
    G.IsNoncontracting ↔ ∀ r ∈ G.rules, r.IsNoncontracting := by rfl

/-- Characterization of `IsContextSensitive`. -/
theorem isContextSensitive_iff {G : GeneralGrammar T N} :
    G.IsContextSensitive ↔ ∀ r ∈ G.rules, r.IsContextSensitive := by rfl

/-- Characterization of `IsContextFree`. -/
theorem isContextFree_iff {G : GeneralGrammar T N} :
    G.IsContextFree ↔ ∀ r ∈ G.rules, r.IsContextFree := by rfl

/-- Characterization of `IsLinearCore`. -/
theorem isLinearCore_iff {G : GeneralGrammar T N} :
    G.IsLinearCore ↔ ∀ r ∈ G.rules, r.IsLinearCore := by rfl

/-- Characterization of `IsLeftLinearCore`. -/
theorem isLeftLinearCore_iff {G : GeneralGrammar T N} :
    G.IsLeftLinearCore ↔ ∀ r ∈ G.rules, r.IsLeftLinearCore := by rfl

/-- Characterization of `IsKurodaNormalForm`. -/
theorem isKurodaNormalForm_iff {G : GeneralGrammar T N} :
    G.IsKurodaNormalForm ↔ ∀ r ∈ G.rules, r.IsKurodaNormalForm := by rfl

/-- Characterization of `IsLinear`. -/
theorem isLinear_iff {G : GeneralGrammar T N} :
    G.IsLinear ↔ ∀ r ∈ G.rules, r.IsLinearRule := by rfl

/-- Characterization of `IsRightLinear`. -/
theorem isRightLinear_iff {G : GeneralGrammar T N} :
    G.IsRightLinear ↔ ∀ r ∈ G.rules, r.IsRightLinearRule := by rfl

/-- Characterization of `IsKLinear`. -/
theorem isKLinear_iff {k : ℕ} {G : GeneralGrammar T N} :
    G.IsKLinear k ↔ ∀ r ∈ G.rules,
      (∃ (A : N) (x : List T), A ≠ G.initial ∧
        r.lhs = [.nonterminal A] ∧ r.rhs = x.map Symbol.terminal) ∨
      (∃ (A B : N) (x y : List T), A ≠ G.initial ∧ B ≠ G.initial ∧
        r.lhs = [.nonterminal A] ∧
        r.rhs = x.map Symbol.terminal ++ [.nonterminal B] ++ y.map Symbol.terminal) ∨
      (∃ ws : List N, ws.length = k ∧ (∀ B ∈ ws, B ≠ G.initial) ∧
        r.lhs = [.nonterminal G.initial] ∧ r.rhs = ws.map Symbol.nonterminal) := by rfl

/-- Every context-sensitive grammar is noncontracting. -/
theorem IsContextSensitive.isNoncontracting {G : GeneralGrammar T N}
    (h : G.IsContextSensitive) : G.IsNoncontracting :=
  fun r hr => (h r hr).isNoncontracting

/-- Every context-sensitive grammar is propagating. -/
theorem IsContextSensitive.isPropagating {G : GeneralGrammar T N}
    (h : G.IsContextSensitive) : G.IsPropagating :=
  fun r hr => (h r hr).isPropagating

/-- Every left linear core grammar is a linear core grammar. -/
theorem IsLeftLinearCore.isLinearCore {G : GeneralGrammar T N}
    (h : G.IsLeftLinearCore) : G.IsLinearCore :=
  fun r hr => (h r hr).isLinearCore

/-- Every KNF grammar is a left linear core grammar. -/
theorem IsKurodaNormalForm.isLeftLinearCore {G : GeneralGrammar T N}
    (h : G.IsKurodaNormalForm) : G.IsLeftLinearCore :=
  fun r hr => (h r hr).isLeftLinearCore

/-- Every KNF grammar is a linear core grammar. -/
theorem IsKurodaNormalForm.isLinearCore {G : GeneralGrammar T N}
    (h : G.IsKurodaNormalForm) : G.IsLinearCore :=
  h.isLeftLinearCore.isLinearCore

/-- Every right-linear grammar is linear. -/
theorem IsRightLinear.isLinear {G : GeneralGrammar T N} (h : G.IsRightLinear) : G.IsLinear :=
  fun r hr => (h r hr).isLinearRule

/-- Every right-linear grammar is a left linear core grammar. -/
theorem IsRightLinear.isLeftLinearCore {G : GeneralGrammar T N} (h : G.IsRightLinear) :
    G.IsLeftLinearCore :=
  fun r hr => Or.inr (Or.inr (h r hr))

/-- Every linear grammar is a linear core grammar. -/
theorem IsLinear.isLinearCore {G : GeneralGrammar T N} (h : G.IsLinear) : G.IsLinearCore :=
  fun r hr => Or.inr (Or.inr (h r hr))

/-- For a linear core grammar, being noncontracting is equivalent to being propagating. -/
theorem IsLinearCore.isNoncontracting_iff_isPropagating {G : GeneralGrammar T N}
    (h : G.IsLinearCore) : G.IsNoncontracting ↔ G.IsPropagating :=
  ⟨fun hnc r hr => ((h r hr).isNoncontracting_iff_isPropagating).mp (hnc r hr),
   fun hp r hr => ((h r hr).isNoncontracting_iff_isPropagating).mpr (hp r hr)⟩

/-- In a noncontracting grammar, derivations never decrease string length. -/
theorem IsNoncontracting.length_le_of_derives {G : GeneralGrammar T N}
    (h : G.IsNoncontracting) {u v : List (Symbol T N)} (hder : G.Derives u v) :
    u.length ≤ v.length := by
  induction hder with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨r, hr, p, q, rfl, rfl⟩
    have hnc : r.lhs.length ≤ r.rhs.length := h r hr
    simp only [List.length_append] at ih ⊢
    omega

/-- No noncontracting grammar can generate the empty word `ε`. -/
theorem IsNoncontracting.not_nil_mem_language {G : GeneralGrammar T N}
    (h : G.IsNoncontracting) : [] ∉ G.language := by
  intro hmem
  have hle := h.length_le_of_derives hmem
  simp at hle

/-- No propagating linear core grammar can generate the empty word `ε`. -/
theorem IsLinearCore.not_nil_mem_language_of_isPropagating {G : GeneralGrammar T N}
    (hlc : G.IsLinearCore) (hp : G.IsPropagating) : [] ∉ G.language :=
  ((hlc.isNoncontracting_iff_isPropagating).mpr hp).not_nil_mem_language

end GeneralGrammar

/-! ### Language families -/

/-- A language is *recursively enumerable* (Chomsky type-0) if it is generated by some general
grammar. -/
def IsRecursivelyEnumerable {T : Type u} (L : Language T) : Prop :=
  ∃ (N : Type) (G : GeneralGrammar T N), G.language = L

/-- A language is *context-sensitive* if it is generated by some Chomsky context-sensitive
grammar. -/
def IsContextSensitiveLanguage {T : Type u} (L : Language T) : Prop :=
  ∃ (N : Type) (G : GeneralGrammar T N), G.IsContextSensitive ∧ G.language = L

/-- A language is *linear* if it is generated by some linear grammar. -/
def IsLinearLanguage {T : Type u} (L : Language T) : Prop :=
  ∃ (N : Type) (G : GeneralGrammar T N), G.IsLinear ∧ G.language = L

/-- A language is *`k`-linear* if it is generated by some `k`-linear grammar. -/
def IsKLinearLanguage {T : Type u} (k : ℕ) (L : Language T) : Prop :=
  ∃ (N : Type) (G : GeneralGrammar T N), G.IsKLinear k ∧ G.language = L

/-- A language is *metalinear* if it is `k`-linear for some positive integer `k`. -/
def IsMetalinear {T : Type u} (L : Language T) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ IsKLinearLanguage k L

/-- Characterization of `IsRecursivelyEnumerable`. -/
theorem isRecursivelyEnumerable_iff {T : Type u} {L : Language T} :
    IsRecursivelyEnumerable L ↔ ∃ (N : Type) (G : GeneralGrammar T N), G.language = L := by rfl

/-- Characterization of `IsContextSensitiveLanguage`. -/
theorem isContextSensitiveLanguage_iff {T : Type u} {L : Language T} :
    IsContextSensitiveLanguage L ↔
      ∃ (N : Type) (G : GeneralGrammar T N), G.IsContextSensitive ∧ G.language = L := by rfl

/-- Characterization of `IsLinearLanguage`. -/
theorem isLinearLanguage_iff {T : Type u} {L : Language T} :
    IsLinearLanguage L ↔
      ∃ (N : Type) (G : GeneralGrammar T N), G.IsLinear ∧ G.language = L := by rfl

/-- Characterization of `IsKLinearLanguage`. -/
theorem isKLinearLanguage_iff {T : Type u} {k : ℕ} {L : Language T} :
    IsKLinearLanguage k L ↔
      ∃ (N : Type) (G : GeneralGrammar T N), G.IsKLinear k ∧ G.language = L := by rfl

/-- Characterization of `IsMetalinear`. -/
theorem isMetalinear_iff {T : Type u} {L : Language T} :
    IsMetalinear L ↔ ∃ k : ℕ, 1 ≤ k ∧ IsKLinearLanguage k L := by rfl

/-- A language is linear iff it is `1`-linear. -/
theorem isKLinearLanguage_one_iff_isLinearLanguage {T : Type u} (L : Language T) :
    IsKLinearLanguage 1 L ↔ IsLinearLanguage L := by
  classical
  constructor
  · rintro ⟨N, G, hk, rfl⟩
    refine ⟨N, G, ?_, rfl⟩
    intro r hr
    rcases hk r hr with ⟨A, x, _, hl, hrhs⟩ | ⟨A, B, x, y, _, _, hl, hrhs⟩ |
        ⟨ws, hlen, _, hl, hrhs⟩
    · exact ⟨A, x, [], none, hl, by simpa using hrhs⟩
    · exact ⟨A, x, y, some B, hl, by simpa using hrhs⟩
    · cases ws with
      | nil => simp at hlen
      | cons B ws' =>
        cases ws' with
        | nil => exact ⟨G.initial, [], [], some B, hl, by simpa using hrhs⟩
        | cons _ _ => simp at hlen
  · rintro ⟨N, G, hlin, rfl⟩
    let G' : GeneralGrammar T (Option N) :=
      { initial := none
        rules := insert
          { lhs := [.nonterminal none]
            rhs := [.nonterminal (some G.initial)]
            lhs_has_nonterminal := ⟨none, by simp⟩ }
          (G.rules.image (GeneralRule.mapNT some)) }
    have hk : G'.IsKLinear 1 := by
      intro r hr
      simp only [G', Finset.mem_insert, Finset.mem_image] at hr
      rcases hr with rfl | ⟨r₀, hr₀, rfl⟩
      · exact Or.inr (Or.inr ⟨[some G.initial], rfl, by simp, rfl, rfl⟩)
      · rcases hlin r₀ hr₀ with ⟨A, x, y, E, hl, hrhs⟩
        cases E with
        | none =>
          refine Or.inl ⟨some A, x ++ y, Option.some_ne_none _, by simp [hl], ?_⟩
          simp [hrhs, List.map_append, List.map_map, Function.comp_def]
        | some B =>
          refine Or.inr (Or.inl ⟨some A, some B, x, y, Option.some_ne_none _,
            Option.some_ne_none _, by simp [hl], ?_⟩)
          simp [hrhs, List.map_append, List.map_map, Function.comp_def]
    have hlang : G'.language = G.language := by
      ext w
      rw [GeneralGrammar.mem_language_iff, GeneralGrammar.mem_language_iff]
      constructor
      · intro hder
        cases Relation.ReflTransGen.cases_head hder with
        | inl heq =>
          have hmem : Symbol.nonterminal (none : Option N) ∈ w.map Symbol.terminal := by
            rw [← heq]; simp [G']
          rcases List.mem_map.mp hmem with ⟨_, _, hc⟩; cases hc
        | inr hstep =>
          rcases hstep with ⟨u, ⟨r, hr, p, q, heq, rfl⟩, hrest⟩
          simp only [G', Finset.mem_insert, Finset.mem_image] at hr
          rcases hr with rfl | ⟨r₀, hr₀, rfl⟩
          · have hpq : p = [] ∧ q = [] := by
              have hlen := congrArg List.length heq
              simp only [List.length_append, List.length_singleton] at hlen
              exact ⟨List.eq_nil_of_length_eq_zero (by omega),
                List.eq_nil_of_length_eq_zero (by omega)⟩
            rcases hpq with ⟨rfl, rfl⟩
            simp only [List.nil_append, List.append_nil] at hrest
            have hder_some : (G.mapNT some).Derives [.nonterminal (some G.initial)]
                (w.map Symbol.terminal) := by
              have hsub : ∀ v, G'.Derives [.nonterminal (some G.initial)] v →
                  (∀ s ∈ v, s ≠ .nonterminal none) ∧
                  (G.mapNT some).Derives [.nonterminal (some G.initial)] v := by
                intro v hv
                induction hv with
                | refl => exact ⟨by simp, .refl _ _⟩
                | tail _ hst ih =>
                  rcases ih with ⟨hno, hmap⟩
                  rcases hst with ⟨r₁, hr₁, p₁, q₁, heq₁, rfl⟩
                  simp only [G', Finset.mem_insert, Finset.mem_image] at hr₁
                  rcases hr₁ with rfl | ⟨r₂, hr₂, rfl⟩
                  · exfalso
                    have hmem :
                        Symbol.nonterminal (none : Option N) ∈ p₁ ++ [.nonterminal none] ++ q₁ :=
                      by simp
                    exact hno _ (heq₁ ▸ hmem) rfl
                  · refine ⟨?_, hmap.tail ⟨r₂.mapNT some,
                      GeneralGrammar.mem_mapNT_rules.mpr ⟨r₂, hr₂, rfl⟩, p₁, q₁, heq₁, rfl⟩⟩
                    intro s hs
                    simp only [List.mem_append] at hs
                    rcases hs with (hs | hs) | hs
                    · exact hno s (by rw [heq₁]; simp [hs])
                    · rcases List.mem_map.mp hs with ⟨sym, _, rfl⟩
                      cases sym <;> simp [mapSymbolNT]
                    · exact hno s (by rw [heq₁]; simp [hs])
              exact (hsub _ hrest).2
            have heq_lang := GeneralGrammar.language_mapNT (G := G) (Option.some_injective _)
            exact (Set.ext_iff.mp heq_lang w).mp hder_some
          · exfalso
            rcases r₀.lhs_has_nonterminal with ⟨A, hA⟩
            have hmem :
                Symbol.nonterminal (some A) ∈ ([.nonterminal none] : List (Symbol T (Option N))) :=
              by
                rw [heq]
                exact List.mem_append_left q (List.mem_append_right p
                  (List.mem_map.mpr ⟨.nonterminal A, hA, rfl⟩))
            simp at hmem
      · intro hder
        have hstep0 : G'.Produces [.nonterminal none] [.nonterminal (some G.initial)] :=
          ⟨_, Finset.mem_insert_self _ _, [], [], by simp, by simp⟩
        have hlift : ∀ u v, (G.mapNT some).Derives u v → G'.Derives u v := by
          intro u v h
          induction h with
          | refl => exact .refl _ _
          | tail _ hst ih =>
            rcases hst with ⟨r, hr, hrw⟩
            rcases GeneralGrammar.mem_mapNT_rules.mp hr with ⟨r₀, hr₀, rfl⟩
            exact ih.tail ⟨r₀.mapNT some,
              Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr₀), hrw⟩
        have hmap : (G.mapNT some).Derives [.nonterminal (some G.initial)]
            (w.map Symbol.terminal) := by
          have := hder.mapNT some
          simpa [List.map_map, Function.comp_def] using this
        exact hstep0.head (hlift _ _ hmap)
    exact ⟨Option N, G', hk, hlang⟩

/-- A grammar whose rules allow `S → W` with `|W| ≤ k` (and linear rules on `N \ {S}`) generates
a `k`-linear language. -/
theorem isKLinearLanguage_of_variable_start_length {T : Type u} {N : Type v} {k : ℕ}
    (G : GeneralGrammar T N)
    (hG : ∀ r ∈ G.rules,
      (∃ (A : N) (x : List T), A ≠ G.initial ∧
        r.lhs = [.nonterminal A] ∧ r.rhs = x.map Symbol.terminal) ∨
      (∃ (A B : N) (x y : List T), A ≠ G.initial ∧ B ≠ G.initial ∧
        r.lhs = [.nonterminal A] ∧
        r.rhs = x.map Symbol.terminal ++ [.nonterminal B] ++ y.map Symbol.terminal) ∨
      (∃ ws : List N, ws.length ≤ k ∧ (∀ B ∈ ws, B ≠ G.initial) ∧
        r.lhs = [.nonterminal G.initial] ∧ r.rhs = ws.map Symbol.nonterminal)) :
    IsKLinearLanguage k G.language := by
  classical
  rcases G.exists_fin_equiv with ⟨n, Gf, e, hlang, hinit, hrules⟩
  have hGf : ∀ r' ∈ Gf.rules,
      (∃ (A : Fin n) (x : List T), A ≠ Gf.initial ∧
        r'.lhs = [.nonterminal A] ∧ r'.rhs = x.map Symbol.terminal) ∨
      (∃ (A B : Fin n) (x y : List T), A ≠ Gf.initial ∧ B ≠ Gf.initial ∧
        r'.lhs = [.nonterminal A] ∧
        r'.rhs = x.map Symbol.terminal ++ [.nonterminal B] ++ y.map Symbol.terminal) ∨
      (∃ ws : List (Fin n), ws.length ≤ k ∧ (∀ B ∈ ws, B ≠ Gf.initial) ∧
        r'.lhs = [.nonterminal Gf.initial] ∧ r'.rhs = ws.map Symbol.nonterminal) := by
    intro r' hr'
    rcases hrules r' hr' with ⟨r, hr, f, hf, rfl⟩
    have hf_ne : ∀ A ∈ G.activeNT, A ≠ G.initial → f A ≠ Gf.initial := by
      intro A hA hne heq
      rw [hf A hA, hinit] at heq
      exact hne (Subtype.ext_iff.mp (e.injective heq))
    rcases hG r hr with ⟨A, x, hne, hl, hrhs⟩ | ⟨A, B, x, y, hneA, hneB, hl, hrhs⟩ |
        ⟨ws, hlen, hne, hl, hrhs⟩
    · refine Or.inl ⟨f A, x, hf_ne A (G.mem_activeNT_of_lhs hr (by simp [hl])) hne,
        by simp [hl], by simp [hrhs, List.map_map, Function.comp_def]⟩
    · refine Or.inr (Or.inl ⟨f A, f B, x, y,
        hf_ne A (G.mem_activeNT_of_lhs hr (by simp [hl])) hneA,
        hf_ne B (G.mem_activeNT_of_rhs hr (by simp [hrhs])) hneB,
        by simp [hl], ?_⟩)
      simp [hrhs, List.map_append, List.map_map, Function.comp_def]
    · refine Or.inr (Or.inr ⟨ws.map f, by simp [hlen], ?_, ?_, ?_⟩)
      · intro B' hB'
        rcases List.mem_map.mp hB' with ⟨B, hB, rfl⟩
        exact hf_ne B (G.mem_activeNT_of_rhs hr (by rw [hrhs]; exact List.mem_map_of_mem hB))
          (hne B hB)
      · simp [hl, hinit, hf G.initial G.initial_mem_activeNT]
      · simp [hrhs, List.map_map, Function.comp_def]
  let eraseRule : GeneralRule T (Option (Fin n)) :=
    { lhs := [.nonterminal none]
      rhs := []
      lhs_has_nonterminal := ⟨none, by simp⟩ }
  let padRule : GeneralRule T (Fin n) → GeneralRule T (Option (Fin n)) := fun r =>
    if r.lhs = [.nonterminal Gf.initial] then
      { lhs := [.nonterminal (some Gf.initial)]
        rhs := r.rhs.map (mapSymbolNT some) ++
          List.replicate (k - r.rhs.length) (.nonterminal none)
        lhs_has_nonterminal := ⟨some Gf.initial, by simp⟩ }
    else
      r.mapNT some
  let G' : GeneralGrammar T (Option (Fin n)) :=
    { initial := some Gf.initial
      rules := insert eraseRule (Gf.rules.image padRule) }
  have hkG' : G'.IsKLinear k := by
    intro r' hr'
    simp only [G', Finset.mem_insert, Finset.mem_image] at hr'
    rcases hr' with rfl | ⟨r, hr, rfl⟩
    · exact Or.inl ⟨none, [], (Option.some_ne_none _).symm, rfl, rfl⟩
    · rcases hGf r hr with ⟨A, x, hne, hl, hrhs⟩ | ⟨A, B, x, y, hneA, hneB, hl, hrhs⟩ |
          ⟨ws, hlen, hne, hl, hrhs⟩
      · have hnot : r.lhs ≠ [.nonterminal Gf.initial] := by simp [hl, hne]
        simp only [padRule, hnot, ↓reduceIte]
        exact Or.inl ⟨some A, x, fun h => hne (Option.some.inj h), by simp [hl],
          by simp [hrhs, List.map_map, Function.comp_def]⟩
      · have hnot : r.lhs ≠ [.nonterminal Gf.initial] := by simp [hl, hneA]
        simp only [padRule, hnot, ↓reduceIte]
        refine Or.inr (Or.inl ⟨some A, some B, x, y, fun h => hneA (Option.some.inj h),
          fun h => hneB (Option.some.inj h), by simp [hl], ?_⟩)
        simp [hrhs, List.map_append, List.map_map, Function.comp_def]
      · simp only [padRule, hl, ↓reduceIte]
        refine Or.inr (Or.inr ⟨ws.map some ++ List.replicate (k - r.rhs.length) none, ?_, ?_,
          rfl, ?_⟩)
        · simp [hrhs]; omega
        · intro B hB
          simp only [List.mem_append, List.mem_map, List.mem_replicate] at hB
          rcases hB with ⟨B₀, hB₀, rfl⟩ | ⟨_, rfl⟩
          · exact fun h => hne B₀ hB₀ (Option.some.inj h)
          · exact (Option.some_ne_none _).symm
        · simp [hrhs, List.map_append, List.map_map, Function.comp_def]
  let strip : List (Symbol T (Option (Fin n))) → List (Symbol T (Option (Fin n))) :=
    List.filter fun s => decide (s ≠ .nonterminal none)
  have hlang' : G'.language = Gf.language := by
    ext w
    rw [GeneralGrammar.mem_language_iff, GeneralGrammar.mem_language_iff]
    constructor
    · intro hder
      have hproj : ∀ u v, G'.Derives u v → (Gf.mapNT some).Derives (strip u) (strip v) := by
        intro u v h
        induction h with
        | refl => exact .refl _ _
        | tail _ hstep ih =>
          rcases hstep with ⟨r', hr', p, q, rfl, rfl⟩
          simp only [G', Finset.mem_insert, Finset.mem_image] at hr'
          rcases hr' with rfl | ⟨r, hr, rfl⟩
          · have hst : strip (p ++ eraseRule.lhs ++ q) = strip (p ++ eraseRule.rhs ++ q) := by
              simp [strip, eraseRule]
            rwa [← hst]
          · have hr_strip : strip (padRule r).lhs = (r.mapNT some).lhs ∧
                strip (padRule r).rhs = (r.mapNT some).rhs := by
              by_cases hl : r.lhs = [.nonterminal Gf.initial]
              · simp only [padRule, hl, ↓reduceIte]
                constructor
                · simp [strip, hl]
                · have h1 : strip (r.rhs.map (mapSymbolNT some)) =
                      r.rhs.map (mapSymbolNT some) := by
                    simp only [strip, List.filter_eq_self, List.mem_map, decide_eq_true_eq]
                    rintro s ⟨sym, _, rfl⟩; cases sym <;> simp
                  have h2 : strip (List.replicate (k - r.rhs.length) (.nonterminal none)) = [] := by
                    simp [strip]
                  have happ : strip (r.rhs.map (mapSymbolNT some) ++
                      List.replicate (k - r.rhs.length) (.nonterminal none)) =
                      strip (r.rhs.map (mapSymbolNT some)) ++
                        strip (List.replicate (k - r.rhs.length) (.nonterminal none)) :=
                    List.filter_append ..
                  rw [happ, h1, h2, List.append_nil]; rfl
              · simp only [padRule, hl, ↓reduceIte]
                constructor
                · simp only [strip, GeneralRule.mapNT_lhs, List.filter_eq_self, List.mem_map,
                    decide_eq_true_eq]
                  rintro s ⟨sym, _, rfl⟩; cases sym <;> simp
                · simp only [strip, GeneralRule.mapNT_rhs, List.filter_eq_self, List.mem_map,
                    decide_eq_true_eq]
                  rintro s ⟨sym, _, rfl⟩; cases sym <;> simp
            refine ih.tail ⟨r.mapNT some, GeneralGrammar.mem_mapNT_rules.mpr ⟨r, hr, rfl⟩,
              strip p, strip q, ?_, ?_⟩
            · simp only [strip, List.filter_append] at hr_strip ⊢
              rw [hr_strip.1]
            · simp only [strip, List.filter_append] at hr_strip ⊢
              rw [hr_strip.2]
      have hmap := hproj _ _ hder
      have hs1 : strip [.nonterminal (some Gf.initial)] = [.nonterminal (some Gf.initial)] := by
        simp [strip]
      have hs2 : strip (w.map Symbol.terminal) = w.map Symbol.terminal := by
        simp only [strip, List.filter_eq_self, List.mem_map, decide_eq_true_eq]
        rintro s ⟨a, _, rfl⟩; simp
      rw [hs1, hs2] at hmap
      have heq_lang := GeneralGrammar.language_mapNT (G := Gf) (Option.some_injective _)
      exact (Set.ext_iff.mp heq_lang w).mp hmap
    · intro hder
      have herase_rep : ∀ m, G'.Derives (List.replicate m (.nonterminal none)) [] := by
        intro m
        induction m with
        | zero => exact .refl _ _
        | succ m' ihm =>
          have h1 : G'.Produces (.nonterminal none :: List.replicate m' (.nonterminal none))
              (List.replicate m' (.nonterminal none)) :=
            ⟨eraseRule, Finset.mem_insert_self _ _, [], List.replicate m' (.nonterminal none),
              by simp [eraseRule], by simp [eraseRule]⟩
          simpa [List.replicate_succ] using h1.head ihm
      have hsim : ∀ u v, (Gf.mapNT some).Derives u v → G'.Derives u v := by
        intro u v h
        induction h with
        | refl => exact .refl _ _
        | tail _ hstep ih =>
          rcases hstep with ⟨r', hr', p, q, rfl, rfl⟩
          rcases GeneralGrammar.mem_mapNT_rules.mp hr' with ⟨r, hr, rfl⟩
          by_cases hl : r.lhs = [.nonterminal Gf.initial]
          · have h1 : G'.Produces (p ++ (r.mapNT some).lhs ++ q)
                (p ++ ((r.mapNT some).rhs ++
                  List.replicate (k - r.rhs.length) (.nonterminal none)) ++ q) := by
              refine ⟨padRule r, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr), p, q,
                ?_, ?_⟩
              · simp [padRule, hl]
              · simp [padRule, hl]
            have h2 : G'.Derives
                (p ++ ((r.mapNT some).rhs ++
                  List.replicate (k - r.rhs.length) (.nonterminal none)) ++ q)
                (p ++ (r.mapNT some).rhs ++ q) := by
              have hmid := (herase_rep (k - r.rhs.length)).append_left (p ++ (r.mapNT some).rhs)
              have hmid' := hmid.append_right q
              simpa [List.append_assoc] using hmid'
            exact ih.trans (h1.head h2)
          · exact ih.tail ⟨padRule r, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr),
              p, q, by simp [padRule, hl], by simp [padRule, hl]⟩
      have hmap : (Gf.mapNT some).Derives [.nonterminal (some Gf.initial)]
          (w.map Symbol.terminal) := by
        have := hder.mapNT some
        simpa [List.map_map, Function.comp_def] using this
      exact hsim _ _ hmap
  exact ⟨Option (Fin n), G', hkG', hlang'.trans hlang⟩

/-- Padding a `k`-linear language to a `k'`-linear language (`k ≤ k'`). -/
theorem isKLinearLanguage_mono {T : Type u} {k k' : ℕ} (hle : k ≤ k')
    {L : Language T} (hL : IsKLinearLanguage k L) : IsKLinearLanguage k' L := by
  rcases hL with ⟨N, G, hk, rfl⟩
  refine isKLinearLanguage_of_variable_start_length G ?_
  intro r hr
  rcases hk r hr with h | h | ⟨ws, hlen, hne, hl, hrhs⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨ws, by omega, hne, hl, hrhs⟩)

/-- Every `k`-linear language (`k ≥ 1`) is metalinear. -/
theorem IsKLinearLanguage.isMetalinear {T : Type u} {k : ℕ} (hk : 1 ≤ k) {L : Language T}
    (hL : IsKLinearLanguage k L) : IsMetalinear L :=
  ⟨k, hk, hL⟩

end Papers.arxiv_2409_06972
