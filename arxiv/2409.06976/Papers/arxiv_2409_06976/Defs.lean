module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, "5' -> 3' Watson-Crick
   Automata accepting Necklaces", arXiv:2409.06976, https://arxiv.org/abs/2409.06976, DOI:
   https://doi.org/10.4204/EPTCS.407.12. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.Language
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Rotate

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Definitions for $5' \to 3'$ Watson-Crick Automata Accepting Necklaces

This module defines the core objects from Section 2 (`Preliminaries`, `main.tex:145-234`) and
Section 4 (`main.tex:453-475`) of Benedek Nagy, *"5' -> 3' Watson-Crick Automata accepting
Necklaces"* (`arXiv:2409.06976`).

## Main definitions

* `Papers.arxiv_2409_06976.necklace`, `IsNecklaceLanguage`, `cyclicClosure`,
  `cyclicClosureClass`, `cyclicInterior`: conjugates (`List.IsRotated`), necklace languages,
  cyclic closure, and maximal necklace sublanguage.
* `Papers.arxiv_2409_06976.IsLinearRule`, `IsLinearGrammar`, `IsLinearLanguage`,
  `linearLanguages`, `contextFreeLanguages`: linear context-free grammars and languages built on
  Mathlib's `ContextFreeGrammar` and `Language.IsContextFree`.
* `Papers.arxiv_2409_06976.SensingWKAutomaton`: sensing $5' \to 3'$ Watson-Crick finite automata
  with `Step`, `Steps`, `Consumes`, `Accepts`, `language`, `weakLanguage`, and `strongLanguage`.
* `Papers.arxiv_2409_06976.SensingWKAutomaton.WKRestriction`, `wkLanguages`, `weakWKLanguages`,
  `strongWKLanguages`: the restricted families (`*`, `S`, `1`, `F`, `N`, `FS`, `F1`, `NS`, `N1`)
  and their ordinary, weak, and strong language classes.
* `Papers.arxiv_2409_06976.IsPattern`, `PatternFitsAt`, `SensingWKAutomaton.initPatterns`:
  necklace patterns and fitting at cut points for Section 4.
-/

public section

namespace Papers.arxiv_2409_06976

open scoped Computability

universe u v

/-! ### Necklaces, Cyclic Closure, and Cyclic Interior -/

section Necklaces

variable {T : Type u}

/-- Two words are conjugates (`List.IsRotated`) iff one is obtained by swapping a prefix and
suffix of the other. -/
theorem isRotated_iff_exists_append {w w' : List T} :
    w ~r w' ↔ ∃ u v : List T, w = u ++ v ∧ w' = v ++ u := by
  constructor
  · intro h
    obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.mp h
    refine ⟨w.take n, w.drop n, (List.take_append_drop n w).symm, ?_⟩
    exact List.rotate_eq_drop_append_take hn
  · rintro ⟨u, v, rfl, rfl⟩
    exact List.isRotated_append

/-- The necklace (conjugate class) $w_\circ$ of a word `w`. -/
def necklace (w : List T) : Language T :=
  {w' | w ~r w'}

/-- Membership in the necklace $w_\circ$. -/
theorem mem_necklace_iff {w w' : List T} : w' ∈ necklace w ↔ w ~r w' := by
  rfl

/-- A language is a necklace language if it is closed under cyclic shifts (conjugacy). -/
def IsNecklaceLanguage (L : Language T) : Prop :=
  ∀ ⦃w w' : List T⦄, w ∈ L → w ~r w' → w' ∈ L

/-- Characterization of `IsNecklaceLanguage`. -/
theorem isNecklaceLanguage_iff {L : Language T} :
    IsNecklaceLanguage L ↔ ∀ ⦃w w' : List T⦄, w ∈ L → w ~r w' → w' ∈ L := by
  rfl

/-- The cyclic closure `cycl(L)` of a language `L`. -/
def cyclicClosure (L : Language T) : Language T :=
  {w | ∃ w' ∈ L, w' ~r w}

/-- Membership in the cyclic closure `cycl(L)`. -/
theorem mem_cyclicClosure_iff {L : Language T} {w : List T} :
    w ∈ cyclicClosure L ↔ ∃ w' ∈ L, w' ~r w := by
  rfl

/-- Characterization of `cycl(L)` as `{u ++ v | v ++ u ∈ L}` matching `main.tex:151`. -/
theorem mem_cyclicClosure_iff_exists_append {L : Language T} {w : List T} :
    w ∈ cyclicClosure L ↔ ∃ u v : List T, w = u ++ v ∧ v ++ u ∈ L := by
  constructor
  · rintro ⟨w', hw', hrot⟩
    obtain ⟨v, u, rfl, rfl⟩ := isRotated_iff_exists_append.mp hrot
    exact ⟨u, v, rfl, hw'⟩
  · rintro ⟨u, v, rfl, hvu⟩
    exact ⟨v ++ u, hvu, List.isRotated_append⟩

/-- The cyclic closure `cycl(𝒞)` of a class `𝒞` of languages. -/
def cyclicClosureClass (𝒞 : Set (Language T)) : Set (Language T) :=
  cyclicClosure '' 𝒞

/-- Membership in the cyclic closure of a class of languages. -/
theorem mem_cyclicClosureClass_iff {𝒞 : Set (Language T)} {L : Language T} :
    L ∈ cyclicClosureClass 𝒞 ↔ ∃ L' ∈ 𝒞, cyclicClosure L' = L := by
  rfl

/-- The cyclic closure of any language is a necklace language. -/
theorem isNecklaceLanguage_cyclicClosure (L : Language T) :
    IsNecklaceLanguage (cyclicClosure L) := by
  rintro w w' ⟨w₀, hw₀, hrot⟩ hrot'
  exact ⟨w₀, hw₀, hrot.trans hrot'⟩

/-- Every language is contained in its cyclic closure. -/
theorem le_cyclicClosure (L : Language T) : L ≤ cyclicClosure L :=
  fun w hw ↦ ⟨w, hw, .refl w⟩

/-- Monotonicity of `cyclicClosure`. -/
@[gcongr]
theorem cyclicClosure_mono {L₁ L₂ : Language T} (h : L₁ ≤ L₂) :
    cyclicClosure L₁ ≤ cyclicClosure L₂ := by
  rintro w ⟨w', hw', hrot⟩
  exact ⟨w', h hw', hrot⟩

/-- A language is a necklace language iff it equals its own cyclic closure. -/
theorem isNecklaceLanguage_iff_cyclicClosure_eq {L : Language T} :
    IsNecklaceLanguage L ↔ cyclicClosure L = L := by
  constructor
  · intro h
    ext w
    exact ⟨fun ⟨w', hw', hrot⟩ ↦ h hw' hrot, fun hw ↦ ⟨w, hw, .refl w⟩⟩
  · intro h
    rw [← h]
    exact isNecklaceLanguage_cyclicClosure L

/-- The cyclic closure of a union (`+`) is the union of the cyclic closures. -/
theorem cyclicClosure_add (L₁ L₂ : Language T) :
    cyclicClosure (L₁ + L₂) = cyclicClosure L₁ + cyclicClosure L₂ := by
  ext w
  simp only [mem_cyclicClosure_iff, Language.mem_add]
  constructor
  · rintro ⟨w', hw₁ | hw₂, hrot⟩
    · exact Or.inl ⟨w', hw₁, hrot⟩
    · exact Or.inr ⟨w', hw₂, hrot⟩
  · rintro (⟨w', hw₁, hrot⟩ | ⟨w', hw₂, hrot⟩)
    · exact ⟨w', Or.inl hw₁, hrot⟩
    · exact ⟨w', Or.inr hw₂, hrot⟩

/-- The maximal necklace sublanguage contained in `L`: all words whose entire conjugate class lies
in `L`. -/
def cyclicInterior (L : Language T) : Language T :=
  {w | ∀ w' : List T, w ~r w' → w' ∈ L}

/-- Membership in `cyclicInterior L`. -/
theorem mem_cyclicInterior_iff {L : Language T} {w : List T} :
    w ∈ cyclicInterior L ↔ ∀ w' : List T, w ~r w' → w' ∈ L := by
  rfl

/-- `cyclicInterior L` is a necklace language. -/
theorem isNecklaceLanguage_cyclicInterior (L : Language T) :
    IsNecklaceLanguage (cyclicInterior L) := by
  intro w w' hw hrot w'' hrot'
  exact hw w'' (hrot.trans hrot')

/-- `cyclicInterior L` is contained in `L`. -/
theorem cyclicInterior_le (L : Language T) : cyclicInterior L ≤ L :=
  fun w hw ↦ hw w (.refl w)

/-- Monotonicity of `cyclicInterior`. -/
@[gcongr]
theorem cyclicInterior_mono {L₁ L₂ : Language T} (h : L₁ ≤ L₂) :
    cyclicInterior L₁ ≤ cyclicInterior L₂ :=
  fun _ hw w' hrot ↦ h (hw w' hrot)

/-- Maximality of `cyclicInterior L`: every necklace language contained in `L` is contained in
`cyclicInterior L`. -/
theorem le_cyclicInterior_of_isNecklaceLanguage {K L : Language T}
    (hK : IsNecklaceLanguage K) (hKL : K ≤ L) :
    K ≤ cyclicInterior L :=
  fun _ hw _ hrot ↦ hKL (hK hw hrot)

/-- A language is a necklace language iff it equals its cyclic interior. -/
theorem isNecklaceLanguage_iff_cyclicInterior_eq {L : Language T} :
    IsNecklaceLanguage L ↔ cyclicInterior L = L := by
  constructor
  · intro h
    ext w
    exact ⟨fun hw ↦ hw w (.refl w), fun hw w' hrot ↦ h hw hrot⟩
  · intro h
    rw [← h]
    exact isNecklaceLanguage_cyclicInterior L

/-- The union (`+`) of two necklace languages is a necklace language. -/
theorem IsNecklaceLanguage.add {L₁ L₂ : Language T}
    (h₁ : IsNecklaceLanguage L₁) (h₂ : IsNecklaceLanguage L₂) :
    IsNecklaceLanguage (L₁ + L₂) := by
  rintro w w' (hw | hw) hrot
  · exact Or.inl (h₁ hw hrot)
  · exact Or.inr (h₂ hw hrot)

/-- The language $A^*$ of all words over a finite subalphabet `A : Finset T`. -/
def starOfFinset (A : Finset T) : Language T :=
  {w | ∀ a ∈ w, a ∈ A}

/-- Membership in `starOfFinset A`. -/
theorem mem_starOfFinset_iff {A : Finset T} {w : List T} :
    w ∈ starOfFinset A ↔ ∀ a ∈ w, a ∈ A := by
  rfl

/-- The singleton-letter language of a finite subalphabet `A : Finset T`. -/
def alphabetLanguage (A : Finset T) : Language T :=
  {w | ∃ a ∈ A, w = [a]}

/-- `starOfFinset A` coincides with the Kleene star of the singleton-letter language of `A`. -/
theorem starOfFinset_eq_kstar (A : Finset T) :
    starOfFinset A = (alphabetLanguage A)∗ := by
  ext w
  rw [mem_starOfFinset_iff, Language.mem_kstar]
  constructor
  · intro hw
    refine ⟨w.map (fun a ↦ [a]), ?_, ?_⟩
    · clear hw
      induction w with
      | nil => rfl
      | cons a l ih => simp [← ih]
    · intro y hy
      rcases List.mem_map.mp hy with ⟨a, ha, rfl⟩
      exact ⟨a, hw a ha, rfl⟩
  · rintro ⟨L, rfl, hL⟩ a ha
    rcases List.mem_flatten.mp ha with ⟨y, hyL, hay⟩
    rcases hL y hyL with ⟨b, hbA, rfl⟩
    simp only [List.mem_singleton] at hay
    exact hay ▸ hbA

/-- Every `starOfFinset A` is a necklace language. -/
theorem isNecklaceLanguage_starOfFinset (A : Finset T) :
    IsNecklaceLanguage (starOfFinset A) := by
  intro w w' hw hrot a ha
  exact hw a (hrot.mem_iff.mpr ha)

/-- The empty word belongs to `starOfFinset A`. -/
@[simp]
theorem nil_mem_starOfFinset (A : Finset T) : ([] : List T) ∈ starOfFinset A := by
  intro a ha
  simp at ha

end Necklaces

/-! ### Linear Context-Free Grammars and Languages -/

section LinearGrammar

variable {T : Type u} {N : Type v}

/-- Predicate testing whether a grammar symbol is a nonterminal. -/
def isNonterminalSymbol : Symbol T N → Bool
  | .terminal _ => false
  | .nonterminal _ => true

/-- A context-free production rule is *linear* if its right-hand side is either a terminal word
`u` or of the form `u B v` with `u, v ∈ T^*` and a single nonterminal `B` (`main.tex:155`). -/
def IsLinearRule (r : ContextFreeRule T N) : Prop :=
  (∃ u : List T, r.output = u.map Symbol.terminal) ∨
    ∃ (u : List T) (B : N) (v : List T),
      r.output = u.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v.map Symbol.terminal

private lemma eq_map_terminal_of_filter_isNonterminal_eq_nil
    {s : List (Symbol T N)} (h : s.filter isNonterminalSymbol = []) :
    ∃ u : List T, s = u.map Symbol.terminal := by
  induction s with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    cases x with
    | terminal a =>
      simp only [List.filter_cons, isNonterminalSymbol, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨u, rfl⟩ := ih h
      exact ⟨a :: u, rfl⟩
    | nonterminal B =>
      simp [List.filter_cons, isNonterminalSymbol] at h

private lemma filter_isNonterminal_map_terminal (u : List T) :
    (u.map (Symbol.terminal (N := N))).filter isNonterminalSymbol = [] := by
  induction u with
  | nil => rfl
  | cons a l ih => simp [isNonterminalSymbol, ih]

private lemma linear_shape_of_filter_length_le_one {s : List (Symbol T N)}
    (h : (s.filter isNonterminalSymbol).length ≤ 1) :
    (∃ u : List T, s = u.map Symbol.terminal) ∨
      ∃ (u : List T) (B : N) (v : List T),
        s = u.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v.map Symbol.terminal := by
  induction s with
  | nil => exact Or.inl ⟨[], rfl⟩
  | cons x xs ih =>
    cases x with
    | terminal a =>
      simp only [List.filter_cons, isNonterminalSymbol, Bool.false_eq_true, ↓reduceIte] at h
      rcases ih h with ⟨u, rfl⟩ | ⟨u, B, v, rfl⟩
      · exact Or.inl ⟨a :: u, rfl⟩
      · exact Or.inr ⟨a :: u, B, v, by simp⟩
    | nonterminal B =>
      simp only [List.filter_cons, isNonterminalSymbol, ↓reduceIte, List.length_cons] at h
      have hnil : xs.filter isNonterminalSymbol = [] :=
        List.eq_nil_of_length_eq_zero (by omega)
      obtain ⟨v, rfl⟩ := eq_map_terminal_of_filter_isNonterminal_eq_nil hnil
      exact Or.inr ⟨[], B, v, by simp⟩

/-- A context-free rule is linear iff its output contains at most one nonterminal symbol. -/
theorem isLinearRule_iff_count_nonterminals (r : ContextFreeRule T N) :
    IsLinearRule r ↔ (r.output.filter isNonterminalSymbol).length ≤ 1 := by
  constructor
  · rintro (⟨u, hu⟩ | ⟨u, B, v, huv⟩)
    · rw [hu, filter_isNonterminal_map_terminal]
      simp
    · rw [huv, List.filter_append, List.filter_append, filter_isNonterminal_map_terminal,
        filter_isNonterminal_map_terminal]
      simp [List.filter_cons, isNonterminalSymbol]
  · exact linear_shape_of_filter_length_le_one

/-- Characterization of `IsLinearRule`. -/
theorem isLinearRule_iff {r : ContextFreeRule T N} :
    IsLinearRule r ↔
      (∃ u : List T, r.output = u.map Symbol.terminal) ∨
        ∃ (u : List T) (B : N) (v : List T),
          r.output = u.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v.map Symbol.terminal := by
  rfl

/-- A context-free grammar is *linear* if every rule in `g.rules` is linear. -/
def IsLinearGrammar (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules, IsLinearRule r

/-- Characterization of `IsLinearGrammar`. -/
theorem isLinearGrammar_iff {g : ContextFreeGrammar T} :
    IsLinearGrammar g ↔ ∀ r ∈ g.rules, IsLinearRule r := by
  rfl

/-- A language is *linear context-free* if it is generated by some linear context-free grammar. -/
def IsLinearLanguage (L : Language T) : Prop :=
  ∃ g : ContextFreeGrammar T, IsLinearGrammar g ∧ g.language = L

/-- Characterization of `IsLinearLanguage`. -/
theorem isLinearLanguage_iff {L : Language T} :
    IsLinearLanguage L ↔ ∃ g : ContextFreeGrammar T, IsLinearGrammar g ∧ g.language = L := by
  rfl

/-- Every linear context-free language is context-free. -/
theorem IsLinearLanguage.isContextFree {L : Language T} (h : IsLinearLanguage L) :
    L.IsContextFree := by
  rcases h with ⟨g, -, rfl⟩
  exact ⟨g, rfl⟩

/-- The class $\mathcal{L}_{LIN}$ of linear context-free languages over alphabet `T`. -/
def linearLanguages (T : Type u) : Set (Language T) :=
  {L | IsLinearLanguage L}

/-- The class $\mathcal{L}_{context\text{-}free}$ of context-free languages over alphabet `T`. -/
def contextFreeLanguages (T : Type u) : Set (Language T) :=
  {L | L.IsContextFree}

/-- Membership in `linearLanguages T`. -/
theorem mem_linearLanguages_iff {L : Language T} :
    L ∈ linearLanguages T ↔ IsLinearLanguage L := by
  rfl

/-- Membership in `contextFreeLanguages T`. -/
theorem mem_contextFreeLanguages_iff {L : Language T} :
    L ∈ contextFreeLanguages T ↔ L.IsContextFree := by
  rfl

/-- Every linear language is context-free: $\mathcal{L}_{LIN} \subseteq \mathcal{L}_{CF}$. -/
theorem linearLanguages_subset_contextFreeLanguages (T : Type u) :
    linearLanguages T ⊆ contextFreeLanguages T :=
  fun _ h ↦ h.isContextFree

end LinearGrammar

/-! ### Sensing $5' \to 3'$ Watson-Crick Finite Automata -/

/-- A sensing $5' \to 3'$ Watson-Crick finite automaton `M = (T, Q, q₀, F, δ)` over alphabet `T`
with state space `Q` (`main.tex:173-186`). The transition mapping `delta q u v` gives the set of
next states when the upper (left) head reads `u` and the lower (right) head reads `v`, and is
nonempty for only finitely many triples `(q, u, v)`. -/
@[ext]
structure SensingWKAutomaton (T : Type u) (Q : Type v) where
  /-- Initial state $q_0 \in Q$. -/
  init : Q
  /-- Set of final (accepting) states $F \subseteq Q$. -/
  accept : Set Q
  /-- Transition function $\delta : Q \times T^* \times T^* \to 2^Q$. -/
  delta : Q → List T → List T → Set Q
  /-- Finiteness of the support $\{(q, u, v) \mid \delta(q, u, v) \neq \emptyset\}$. -/
  finite_support : {t : Q × List T × List T | (delta t.1 t.2.1 t.2.2).Nonempty}.Finite

namespace SensingWKAutomaton

variable {T : Type u} {Q : Type v}

/-- One computation step $(q, x w' y) \Rightarrow (q', w')$ iff $q' \in \delta(q, x, y)$
(`main.tex:204`). -/
def Step (M : SensingWKAutomaton T Q) (c₁ c₂ : Q × List T) : Prop :=
  ∃ x y : List T, c₁.2 = x ++ c₂.2 ++ y ∧ c₂.1 ∈ M.delta c₁.1 x y

/-- Reflexive-transitive closure $\Rightarrow^*$ of `Step` (`main.tex:204`). -/
def Steps (M : SensingWKAutomaton T Q) : Q × List T → Q × List T → Prop :=
  Relation.ReflTransGen M.Step

/-- A word `w` is accepted in the ordinary sense if $(q_0, w) \Rightarrow^* (q_f, \lambda)$ for
some $q_f \in F$ (`main.tex:204`). -/
def Accepts (M : SensingWKAutomaton T Q) (w : List T) : Prop :=
  ∃ qf ∈ M.accept, M.Steps (M.init, w) (qf, [])

/-- The ordinary language $L(M)$ accepted by `M`. -/
def language (M : SensingWKAutomaton T Q) : Language T :=
  {w | M.Accepts w}

/-- The necklace language $L_w(M)$ weakly accepted by `M` (`main.tex:218`). -/
def weakLanguage (M : SensingWKAutomaton T Q) : Language T :=
  {w | ∃ u v : List T, w = u ++ v ∧ M.Accepts (v ++ u)}

/-- The necklace language $L_s(M)$ strongly accepted by `M` (`main.tex:219`). -/
def strongLanguage (M : SensingWKAutomaton T Q) : Language T :=
  {w | ∀ u : List T, w ~r u → M.Accepts u}

/-- Membership in `M.language`. -/
theorem mem_language_iff (M : SensingWKAutomaton T Q) {w : List T} :
    w ∈ M.language ↔ M.Accepts w := by
  rfl

/-- Characterization of `Step`. -/
theorem step_iff (M : SensingWKAutomaton T Q) {c₁ c₂ : Q × List T} :
    M.Step c₁ c₂ ↔ ∃ x y : List T, c₁.2 = x ++ c₂.2 ++ y ∧ c₂.1 ∈ M.delta c₁.1 x y := by
  rfl

/-- Characterization of `Accepts`. -/
theorem accepts_iff (M : SensingWKAutomaton T Q) {w : List T} :
    M.Accepts w ↔ ∃ qf ∈ M.accept, M.Steps (M.init, w) (qf, []) := by
  rfl

/-- Membership in `M.weakLanguage`. -/
theorem mem_weakLanguage_iff (M : SensingWKAutomaton T Q) {w : List T} :
    w ∈ M.weakLanguage ↔ ∃ u v : List T, w = u ++ v ∧ M.Accepts (v ++ u) := by
  rfl

/-- Membership in `M.strongLanguage`. -/
theorem mem_strongLanguage_iff (M : SensingWKAutomaton T Q) {w : List T} :
    w ∈ M.strongLanguage ↔ ∀ u : List T, w ~r u → M.Accepts u := by
  rfl

/-- `M.weakLanguage` is the cyclic closure of `M.language`. -/
theorem weakLanguage_eq_cyclicClosure (M : SensingWKAutomaton T Q) :
    M.weakLanguage = cyclicClosure M.language := by
  ext w
  rw [mem_cyclicClosure_iff_exists_append]
  rfl

/-- `M.strongLanguage` is the cyclic interior of `M.language`. -/
theorem strongLanguage_eq_cyclicInterior (M : SensingWKAutomaton T Q) :
    M.strongLanguage = cyclicInterior M.language := by
  ext w
  rfl

/-- `M.weakLanguage` is always a necklace language. -/
theorem isNecklaceLanguage_weakLanguage (M : SensingWKAutomaton T Q) :
    IsNecklaceLanguage M.weakLanguage := by
  rw [weakLanguage_eq_cyclicClosure]
  exact isNecklaceLanguage_cyclicClosure M.language

/-- `M.strongLanguage` is always a necklace language. -/
theorem isNecklaceLanguage_strongLanguage (M : SensingWKAutomaton T Q) :
    IsNecklaceLanguage M.strongLanguage := by
  rw [strongLanguage_eq_cyclicInterior]
  exact isNecklaceLanguage_cyclicInterior M.language

/-- `M.strongLanguage` is contained in `M.language`. -/
theorem strongLanguage_le_language (M : SensingWKAutomaton T Q) :
    M.strongLanguage ≤ M.language := by
  rw [strongLanguage_eq_cyclicInterior]
  exact cyclicInterior_le M.language

/-- Membership transfer from `M.strongLanguage` to `M.language`. -/
theorem mem_language_of_mem_strongLanguage (M : SensingWKAutomaton T Q) {w : List T}
    (h : w ∈ M.strongLanguage) : w ∈ M.language :=
  M.strongLanguage_le_language h

/-- `M.language` is contained in `M.weakLanguage`. -/
theorem language_le_weakLanguage (M : SensingWKAutomaton T Q) :
    M.language ≤ M.weakLanguage := by
  rw [weakLanguage_eq_cyclicClosure]
  exact le_cyclicClosure M.language

/-- Membership transfer from `M.language` to `M.weakLanguage`. -/
theorem mem_weakLanguage_of_mem_language (M : SensingWKAutomaton T Q) {w : List T}
    (h : w ∈ M.language) : w ∈ M.weakLanguage :=
  M.language_le_weakLanguage h

/-- Reflexivity of `Steps`. -/
theorem Steps.refl (M : SensingWKAutomaton T Q) (c : Q × List T) : M.Steps c c :=
  Relation.ReflTransGen.refl

/-- Single step into `Steps`. -/
theorem Steps.single {M : SensingWKAutomaton T Q} {c₁ c₂ : Q × List T} (h : M.Step c₁ c₂) :
    M.Steps c₁ c₂ :=
  Relation.ReflTransGen.single h

/-- Transitivity of `Steps`. -/
theorem Steps.trans {M : SensingWKAutomaton T Q} {c₁ c₂ c₃ : Q × List T}
    (h₁ : M.Steps c₁ c₂) (h₂ : M.Steps c₂ c₃) : M.Steps c₁ c₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Exact consumption relation: `M.Consumes q p s q'` means there is a sequence of transitions
from `q` to `q'` whose left-head strings concatenate to `p` and whose right-head strings (in
reverse step order, matching the tape suffix) concatenate to `s`. -/
inductive Consumes (M : SensingWKAutomaton T Q) : Q → List T → List T → Q → Prop
  | refl (q : Q) : Consumes M q [] [] q
  | step {q q₁ q₂ : Q} {x y p s : List T} :
      q₁ ∈ M.delta q x y → Consumes M q₁ p s q₂ → Consumes M q (x ++ p) (s ++ y) q₂

/-- Single transition into `Consumes`. -/
theorem Consumes.single {M : SensingWKAutomaton T Q} {q q' : Q} {x y : List T}
    (h : q' ∈ M.delta q x y) : M.Consumes q x y q' := by
  simpa using Consumes.step h (.refl q')

/-- Transitivity of `Consumes`. -/
theorem Consumes.trans {M : SensingWKAutomaton T Q} {q₁ q₂ q₃ : Q} {p₁ s₁ p₂ s₂ : List T}
    (h₁ : M.Consumes q₁ p₁ s₁ q₂) (h₂ : M.Consumes q₂ p₂ s₂ q₃) :
    M.Consumes q₁ (p₁ ++ p₂) (s₂ ++ s₁) q₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | @step qa qb qc x y p s hstep _ ih =>
    simpa [List.append_assoc] using Consumes.step hstep (ih h₂)

/-- Soundness of `Consumes`: consuming `(p, s)` from `q` to `q'` induces a computation on any
word of the form `p ++ w ++ s`. -/
theorem Consumes.toSteps {M : SensingWKAutomaton T Q} {q q' : Q} {p s : List T}
    (h : M.Consumes q p s q') (w : List T) :
    M.Steps (q, p ++ w ++ s) (q', w) := by
  induction h with
  | refl q₀ => simpa using Steps.refl M (q₀, w)
  | @step qa qb qc x y p' s' hstep _ ih =>
    have h₁ : M.Step (qa, (x ++ p') ++ w ++ (s' ++ y)) (qb, p' ++ w ++ s') :=
      ⟨x, y, by simp [List.append_assoc], hstep⟩
    exact (Steps.single h₁).trans ih

/-- Completeness of `Consumes`: any computation `(q, w) ⇒^* (q', w')` decomposes `w = p ++ w' ++ s`
with `M.Consumes q p s q'`. -/
theorem Steps.exists_consumes {M : SensingWKAutomaton T Q} {q q' : Q} {w w' : List T}
    (h : M.Steps (q, w) (q', w')) :
    ∃ p s : List T, w = p ++ w' ++ s ∧ M.Consumes q p s q' := by
  suffices ∀ c₁ c₂ : Q × List T, M.Steps c₁ c₂ →
      ∃ p s : List T, c₁.2 = p ++ c₂.2 ++ s ∧ M.Consumes c₁.1 p s c₂.1 from
    this (q, w) (q', w') h
  intro c₁ c₂ hsteps
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], [], by simp, .refl _⟩
  | @head a b hstep _ ih =>
    obtain ⟨x, y, hxy, hδ⟩ := hstep
    obtain ⟨p, s, hps, hcons⟩ := ih
    refine ⟨x ++ p, s ++ y, ?_, .step hδ hcons⟩
    rw [hxy, hps]
    simp [List.append_assoc]

/-- Characterization of `Steps` via `Consumes`. -/
theorem steps_iff_exists_consumes {M : SensingWKAutomaton T Q} {q q' : Q} {w w' : List T} :
    M.Steps (q, w) (q', w') ↔ ∃ p s : List T, w = p ++ w' ++ s ∧ M.Consumes q p s q' :=
  ⟨Steps.exists_consumes, fun ⟨_, _, hw, h⟩ ↦ hw ▸ h.toSteps w'⟩

/-- Characterization of `Accepts` via `Consumes`. -/
theorem accepts_iff_exists_consumes {M : SensingWKAutomaton T Q} {w : List T} :
    M.Accepts w ↔ ∃ qf ∈ M.accept, ∃ p s : List T, w = p ++ s ∧ M.Consumes M.init p s qf := by
  constructor
  · rintro ⟨qf, hqf, hsteps⟩
    obtain ⟨p, s, hw, hcons⟩ := hsteps.exists_consumes
    exact ⟨qf, hqf, p, s, by simpa using hw, hcons⟩
  · rintro ⟨qf, hqf, p, s, rfl, hcons⟩
    exact ⟨qf, hqf, by simpa using hcons.toSteps []⟩

/-- Transport a sensing WK automaton along an equivalence of state types. -/
def ofEquiv {Q' : Type*} (M : SensingWKAutomaton T Q) (e : Q ≃ Q') :
    SensingWKAutomaton T Q' where
  init := e M.init
  accept := e '' M.accept
  delta q' u v := e '' M.delta (e.symm q') u v
  finite_support := by
    let f : Q × List T × List T → Q' × List T × List T := fun t ↦ (e t.1, t.2)
    refine (M.finite_support.image f).subset ?_
    rintro ⟨q', u, v⟩ ⟨r', ⟨r, hr, rfl⟩⟩
    exact ⟨(e.symm q', u, v), ⟨r, hr⟩, by simp [f]⟩

private lemma ofEquiv_consumes_iff {Q' : Type*} (M : SensingWKAutomaton T Q) (e : Q ≃ Q')
    {q₁ q₂ : Q} {p s : List T} :
    (M.ofEquiv e).Consumes (e q₁) p s (e q₂) ↔ M.Consumes q₁ p s q₂ := by
  constructor
  · intro h
    generalize h₁ : e q₁ = a at h
    generalize h₂ : e q₂ = b at h
    induction h generalizing q₁ q₂ with
    | refl q =>
      subst h₁
      have hq : q₁ = q₂ := e.injective h₂.symm
      subst hq
      exact .refl q₁
    | @step qa qb qc x y p' s' hstep _ ih =>
      subst h₁
      subst h₂
      rcases hstep with ⟨r, hr, rfl⟩
      rw [e.symm_apply_apply] at hr
      exact .step hr (ih rfl rfl)
  · intro h
    induction h with
    | refl q => exact .refl (e q)
    | @step qa qb qc x y p' s' hstep _ ih =>
      refine .step ?_ ih
      exact ⟨qb, by simpa using hstep, rfl⟩

/-- Transporting along a state equivalence preserves the ordinary accepted language. -/
theorem ofEquiv_language {Q' : Type*} (M : SensingWKAutomaton T Q) (e : Q ≃ Q') :
    (M.ofEquiv e).language = M.language := by
  ext w
  simp only [mem_language_iff, accepts_iff_exists_consumes]
  constructor
  · rintro ⟨qf', ⟨qf, hqf, rfl⟩, p, s, rfl, hcons⟩
    exact ⟨qf, hqf, p, s, rfl, (ofEquiv_consumes_iff M e).mp hcons⟩
  · rintro ⟨qf, hqf, p, s, rfl, hcons⟩
    exact ⟨e qf, ⟨qf, hqf, rfl⟩, p, s, rfl, (ofEquiv_consumes_iff M e).mpr hcons⟩

/-- Transporting along a state equivalence preserves the weakly accepted language. -/
theorem ofEquiv_weakLanguage {Q' : Type*} (M : SensingWKAutomaton T Q) (e : Q ≃ Q') :
    (M.ofEquiv e).weakLanguage = M.weakLanguage := by
  rw [weakLanguage_eq_cyclicClosure, weakLanguage_eq_cyclicClosure, ofEquiv_language]

/-- Transporting along a state equivalence preserves the strongly accepted language. -/
theorem ofEquiv_strongLanguage {Q' : Type*} (M : SensingWKAutomaton T Q) (e : Q ≃ Q') :
    (M.ofEquiv e).strongLanguage = M.strongLanguage := by
  rw [strongLanguage_eq_cyclicInterior, strongLanguage_eq_cyclicInterior, ofEquiv_language]

/-- Nonemptiness of transitions under `ofEquiv`. -/
theorem ofEquiv_delta_nonempty_iff {Q' : Type*} (M : SensingWKAutomaton T Q) (e : Q ≃ Q')
    {q' : Q'} {u v : List T} :
    ((M.ofEquiv e).delta q' u v).Nonempty ↔ (M.delta (e.symm q') u v).Nonempty := by
  constructor
  · rintro ⟨r', ⟨r, hr, rfl⟩⟩
    exact ⟨r, hr⟩
  · rintro ⟨r, hr⟩
    exact ⟨e r, ⟨r, hr, rfl⟩⟩

/-- Every sensing WK automaton has a finite upper bound on the total length `|u| + |v|` read in
any single transition (`main.tex:397, 427`). -/
theorem exists_max_step_length (M : SensingWKAutomaton T Q) :
    ∃ r : ℕ, ∀ q u v, (M.delta q u v).Nonempty → u.length + v.length ≤ r := by
  classical
  refine ⟨M.finite_support.toFinset.sup (fun t ↦ t.2.1.length + t.2.2.length), ?_⟩
  intro q u v h
  have hmem : (q, u, v) ∈ M.finite_support.toFinset :=
    M.finite_support.mem_toFinset.mpr h
  exact Finset.le_sup (f := fun t : Q × List T × List T ↦ t.2.1.length + t.2.2.length) hmem

/-! #### Restricted Variants (`main.tex:225-233`) -/

/-- **N** (stateless): only one state, which is final ($Q = F = \{q_0\}$). -/
def IsStateless (M : SensingWKAutomaton T Q) : Prop :=
  (∀ q : Q, q = M.init) ∧ M.accept = Set.univ

/-- Characterization of `IsStateless`. -/
theorem isStateless_iff {M : SensingWKAutomaton T Q} :
    M.IsStateless ↔ (∀ q : Q, q = M.init) ∧ M.accept = Set.univ := by
  rfl

/-- **F** (all-final): every state is final ($Q = F$). -/
def IsAllFinal (M : SensingWKAutomaton T Q) : Prop :=
  M.accept = Set.univ

/-- Characterization of `IsAllFinal`. -/
theorem isAllFinal_iff {M : SensingWKAutomaton T Q} :
    M.IsAllFinal ↔ M.accept = Set.univ := by
  rfl

/-- **S** (simple): at most one head reads a nonempty string in each step. -/
def IsSimple (M : SensingWKAutomaton T Q) : Prop :=
  ∀ q u v, (M.delta q u v).Nonempty → u = [] ∨ v = []

/-- Characterization of `IsSimple`. -/
theorem isSimple_iff {M : SensingWKAutomaton T Q} :
    M.IsSimple ↔ ∀ q u v, (M.delta q u v).Nonempty → u = [] ∨ v = [] := by
  rfl

/-- **1** (1-limited): exactly one letter is read in each step. -/
def IsOneLimited (M : SensingWKAutomaton T Q) : Prop :=
  ∀ q u v, (M.delta q u v).Nonempty → (u.length = 1 ∧ v = []) ∨ (u = [] ∧ v.length = 1)

/-- Characterization of `IsOneLimited`. -/
theorem isOneLimited_iff {M : SensingWKAutomaton T Q} :
    M.IsOneLimited ↔
      ∀ q u v, (M.delta q u v).Nonempty → (u.length = 1 ∧ v = []) ∨ (u = [] ∧ v.length = 1) := by
  rfl

/-- Every stateless (**N**) automaton is all-final (**F**). -/
theorem IsStateless.isAllFinal {M : SensingWKAutomaton T Q} (h : M.IsStateless) : M.IsAllFinal :=
  h.2

/-- Every 1-limited (**1**) automaton is simple (**S**). -/
theorem IsOneLimited.isSimple {M : SensingWKAutomaton T Q} (h : M.IsOneLimited) : M.IsSimple := by
  intro q u v hne
  rcases h q u v hne with ⟨-, hv⟩ | ⟨hu, -⟩
  · exact Or.inr hv
  · exact Or.inl hu

/-- Equivalent length characterization of 1-limited transitions. -/
theorem isOneLimited_iff_length_add_eq_one {M : SensingWKAutomaton T Q} :
    M.IsOneLimited ↔ ∀ q u v, (M.delta q u v).Nonempty → u.length + v.length = 1 := by
  constructor
  · intro h q u v hne
    rcases h q u v hne with ⟨hu, rfl⟩ | ⟨rfl, hv⟩
    · simp [hu]
    · simp [hv]
  · intro h q u v hne
    have hlen := h q u v hne
    cases u with
    | nil => exact Or.inr ⟨rfl, by simpa using hlen⟩
    | cons a l =>
      have hl : l = [] :=
        List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
      have hv : v = [] := List.eq_nil_of_length_eq_zero
        (by simp only [hl, List.length_cons, List.length_nil] at hlen; omega)
      exact Or.inl ⟨by simp [hl], hv⟩

/-- In an all-final automaton, the empty word is always accepted. -/
theorem IsAllFinal.nil_mem_language {M : SensingWKAutomaton T Q} (hF : M.IsAllFinal) :
    [] ∈ M.language :=
  ⟨M.init, hF.symm ▸ Set.mem_univ _, Steps.refl M _⟩

/-- In an all-final automaton, every partial consumption from `init` produces an accepted word. -/
theorem IsAllFinal.consumes_mem_language {M : SensingWKAutomaton T Q} (hF : M.IsAllFinal)
    {p s : List T} {q : Q} (h : M.Consumes M.init p s q) :
    p ++ s ∈ M.language :=
  accepts_iff_exists_consumes.mpr ⟨q, hF.symm ▸ Set.mem_univ _, p, s, rfl, h⟩

/-- In a stateless automaton, any transition `(x, y)` can be iterated `k` times. -/
theorem IsStateless.consumes_replicate {M : SensingWKAutomaton T Q} (hN : M.IsStateless)
    {q : Q} {x y : List T} (h : q ∈ M.delta M.init x y) (k : ℕ) :
    M.Consumes M.init (List.replicate k x).flatten (List.replicate k y).flatten M.init := by
  have hq : q = M.init := hN.1 q
  subst hq
  induction k with
  | zero => exact .refl M.init
  | succ k ih =>
    have hstep := Consumes.step h ih
    rw [List.replicate_succ, List.flatten_cons, List.replicate_succ', List.flatten_concat]
    exact hstep

/-- In a stateless automaton, repeating a single transition `(x, [])` `k` times yields an accepted
word. -/
theorem IsStateless.replicate_left_mem_language {M : SensingWKAutomaton T Q} (hN : M.IsStateless)
    {q : Q} {x : List T} (h : q ∈ M.delta M.init x []) (k : ℕ) :
    (List.replicate k x).flatten ∈ M.language := by
  have hcons := hN.consumes_replicate h k
  have hnil : (List.replicate k ([] : List T)).flatten = [] := by
    induction k with
    | zero => rfl
    | succ k _ => simp [List.replicate_succ]
  rw [hnil] at hcons
  simpa using hN.isAllFinal.consumes_mem_language hcons

/-- In a stateless automaton, repeating a single transition `([], y)` `k` times yields an accepted
word. -/
theorem IsStateless.replicate_right_mem_language {M : SensingWKAutomaton T Q} (hN : M.IsStateless)
    {q : Q} {y : List T} (h : q ∈ M.delta M.init [] y) (k : ℕ) :
    (List.replicate k y).flatten ∈ M.language := by
  have hcons := hN.consumes_replicate h k
  have hnil : (List.replicate k ([] : List T)).flatten = [] := by
    induction k with
    | zero => rfl
    | succ k _ => simp [List.replicate_succ]
  rw [hnil] at hcons
  simpa using hN.isAllFinal.consumes_mem_language hcons

/-- The 9 restriction modes for sensing $5' \to 3'$ WK automata (`main.tex:225-233`). -/
inductive WKRestriction where
  /-- Unrestricted (`*`). -/
  | star
  /-- Simple (`S`). -/
  | simple
  /-- 1-limited (`1`). -/
  | oneLimited
  /-- All-final (`F`). -/
  | allFinal
  /-- Stateless (`N`). -/
  | stateless
  /-- All-final and simple (`FS`). -/
  | allFinalSimple
  /-- All-final and 1-limited (`F1`). -/
  | allFinalOneLimited
  /-- Stateless and simple (`NS`). -/
  | statelessSimple
  /-- Stateless and 1-limited (`N1`). -/
  | statelessOneLimited
  deriving DecidableEq, Repr

/-- Whether a sensing WK automaton satisfies a given restriction mode. -/
def Satisfies (M : SensingWKAutomaton T Q) : WKRestriction → Prop
  | .star => True
  | .simple => M.IsSimple
  | .oneLimited => M.IsOneLimited
  | .allFinal => M.IsAllFinal
  | .stateless => M.IsStateless
  | .allFinalSimple => M.IsAllFinal ∧ M.IsSimple
  | .allFinalOneLimited => M.IsAllFinal ∧ M.IsOneLimited
  | .statelessSimple => M.IsStateless ∧ M.IsSimple
  | .statelessOneLimited => M.IsStateless ∧ M.IsOneLimited

/-- Satisfaction of `.star` is trivial. -/
@[simp]
theorem satisfies_star_iff (M : SensingWKAutomaton T Q) : M.Satisfies .star ↔ True := by rfl

/-- Satisfaction of `.simple` is `IsSimple`. -/
theorem satisfies_simple_iff (M : SensingWKAutomaton T Q) :
    M.Satisfies .simple ↔ M.IsSimple := by rfl

/-- Satisfaction of `.oneLimited` is `IsOneLimited`. -/
theorem satisfies_oneLimited_iff (M : SensingWKAutomaton T Q) :
    M.Satisfies .oneLimited ↔ M.IsOneLimited := by rfl

/-- Satisfaction of `.allFinal` is `IsAllFinal`. -/
theorem satisfies_allFinal_iff (M : SensingWKAutomaton T Q) :
    M.Satisfies .allFinal ↔ M.IsAllFinal := by rfl

/-- Satisfaction of `.stateless` is `IsStateless`. -/
theorem satisfies_stateless_iff (M : SensingWKAutomaton T Q) :
    M.Satisfies .stateless ↔ M.IsStateless := by rfl

/-- Satisfaction of `.allFinalSimple` is `IsAllFinal ∧ IsSimple`. -/
theorem satisfies_allFinalSimple_iff (M : SensingWKAutomaton T Q) :
    M.Satisfies .allFinalSimple ↔ M.IsAllFinal ∧ M.IsSimple := by rfl

/-- Satisfaction of `.allFinalOneLimited` is `IsAllFinal ∧ IsOneLimited`. -/
theorem satisfies_allFinalOneLimited_iff (M : SensingWKAutomaton T Q) :
    M.Satisfies .allFinalOneLimited ↔ M.IsAllFinal ∧ M.IsOneLimited := by rfl

/-- Satisfaction of `.statelessSimple` is `IsStateless ∧ IsSimple`. -/
theorem satisfies_statelessSimple_iff (M : SensingWKAutomaton T Q) :
    M.Satisfies .statelessSimple ↔ M.IsStateless ∧ M.IsSimple := by rfl

/-- Satisfaction of `.statelessOneLimited` is `IsStateless ∧ IsOneLimited`. -/
theorem satisfies_statelessOneLimited_iff (M : SensingWKAutomaton T Q) :
    M.Satisfies .statelessOneLimited ↔ M.IsStateless ∧ M.IsOneLimited := by rfl

/-- State equivalence preserves `IsAllFinal`. -/
theorem ofEquiv_isAllFinal {Q' : Type*} (M : SensingWKAutomaton T Q) (e : Q ≃ Q')
    (h : M.IsAllFinal) : (M.ofEquiv e).IsAllFinal := by
  rw [IsAllFinal] at h ⊢
  ext q'
  simp only [ofEquiv, h, Set.mem_image, Set.mem_univ, true_and, iff_true]
  exact ⟨e.symm q', e.apply_symm_apply q'⟩

/-- State equivalence preserves `IsStateless`. -/
theorem ofEquiv_isStateless {Q' : Type*} (M : SensingWKAutomaton T Q) (e : Q ≃ Q')
    (h : M.IsStateless) : (M.ofEquiv e).IsStateless := by
  refine ⟨fun q' ↦ ?_, ofEquiv_isAllFinal M e h.isAllFinal⟩
  have hsymm : e.symm q' = M.init := h.1 (e.symm q')
  simpa [ofEquiv] using congrArg e hsymm

/-- State equivalence preserves `IsSimple`. -/
theorem ofEquiv_isSimple {Q' : Type*} (M : SensingWKAutomaton T Q) (e : Q ≃ Q')
    (h : M.IsSimple) : (M.ofEquiv e).IsSimple := by
  rintro q' u v ⟨r', ⟨r, hr, rfl⟩⟩
  exact h (e.symm q') u v ⟨r, hr⟩

/-- State equivalence preserves `IsOneLimited`. -/
theorem ofEquiv_isOneLimited {Q' : Type*} (M : SensingWKAutomaton T Q) (e : Q ≃ Q')
    (h : M.IsOneLimited) : (M.ofEquiv e).IsOneLimited := by
  rintro q' u v ⟨r', ⟨r, hr, rfl⟩⟩
  exact h (e.symm q') u v ⟨r, hr⟩

/-- State equivalence preserves every `WKRestriction`. -/
theorem ofEquiv_satisfies {Q' : Type*} (M : SensingWKAutomaton T Q) (e : Q ≃ Q')
    {r : WKRestriction} (h : M.Satisfies r) : (M.ofEquiv e).Satisfies r := by
  cases r with
  | star => trivial
  | simple => exact ofEquiv_isSimple M e h
  | oneLimited => exact ofEquiv_isOneLimited M e h
  | allFinal => exact ofEquiv_isAllFinal M e h
  | stateless => exact ofEquiv_isStateless M e h
  | allFinalSimple => exact ⟨ofEquiv_isAllFinal M e h.1, ofEquiv_isSimple M e h.2⟩
  | allFinalOneLimited => exact ⟨ofEquiv_isAllFinal M e h.1, ofEquiv_isOneLimited M e h.2⟩
  | statelessSimple => exact ⟨ofEquiv_isStateless M e h.1, ofEquiv_isSimple M e h.2⟩
  | statelessOneLimited => exact ⟨ofEquiv_isStateless M e h.1, ofEquiv_isOneLimited M e h.2⟩

/-- Patterns corresponding to transitions out of the initial state (`main.tex:471-474`):
`(u', v') ∈ M.initPatterns` iff `δ(q₀, v', u') ≠ ∅` (so `u'` is read as suffix and `v'` as
prefix). -/
def initPatterns (M : SensingWKAutomaton T Q) : Set (List T × List T) :=
  {p | (M.delta M.init p.2 p.1).Nonempty}

/-- Membership in `M.initPatterns`. -/
theorem mem_initPatterns_iff (M : SensingWKAutomaton T Q) {p : List T × List T} :
    p ∈ M.initPatterns ↔ (M.delta M.init p.2 p.1).Nonempty := by
  rfl

/-- `M.initPatterns` is always finite. -/
theorem initPatterns_finite (M : SensingWKAutomaton T Q) : M.initPatterns.Finite := by
  let proj : Q × List T × List T → List T × List T := fun t ↦ (t.2.2, t.2.1)
  refine (M.finite_support.image proj).subset ?_
  rintro ⟨u', v'⟩ h
  exact ⟨(M.init, v', u'), h, rfl⟩

end SensingWKAutomaton

/-! ### Ordinary, Weak, and Strong WK Language Classes -/

section LanguageClasses

variable {T : Type u}

/-- The class $\mathcal{L}_x$ of ordinary languages accepted by sensing $5' \to 3'$ WK automata
satisfying restriction `r`. -/
def wkLanguages (T : Type u) (r : SensingWKAutomaton.WKRestriction) : Set (Language T) :=
  {L | ∃ (Q : Type) (_ : Finite Q) (M : SensingWKAutomaton T Q),
    M.Satisfies r ∧ M.language = L}

/-- Membership in `wkLanguages T r`. -/
theorem mem_wkLanguages_iff {r : SensingWKAutomaton.WKRestriction} {L : Language T} :
    L ∈ wkLanguages T r ↔
      ∃ (Q : Type) (_ : Finite Q) (M : SensingWKAutomaton T Q),
        M.Satisfies r ∧ M.language = L := by
  rfl

/-- The class $\mathcal{W}_x$ of necklace languages weakly accepted by sensing $5' \to 3'$ WK
automata satisfying restriction `r`. -/
def weakWKLanguages (T : Type u) (r : SensingWKAutomaton.WKRestriction) : Set (Language T) :=
  {L | ∃ (Q : Type) (_ : Finite Q) (M : SensingWKAutomaton T Q),
    M.Satisfies r ∧ M.weakLanguage = L}

/-- Membership in `weakWKLanguages T r`. -/
theorem mem_weakWKLanguages_iff {r : SensingWKAutomaton.WKRestriction} {L : Language T} :
    L ∈ weakWKLanguages T r ↔
      ∃ (Q : Type) (_ : Finite Q) (M : SensingWKAutomaton T Q),
        M.Satisfies r ∧ M.weakLanguage = L := by
  rfl

/-- The class $\mathcal{S}_x$ of necklace languages strongly accepted by sensing $5' \to 3'$ WK
automata satisfying restriction `r`. -/
def strongWKLanguages (T : Type u) (r : SensingWKAutomaton.WKRestriction) : Set (Language T) :=
  {L | ∃ (Q : Type) (_ : Finite Q) (M : SensingWKAutomaton T Q),
    M.Satisfies r ∧ M.strongLanguage = L}

/-- Membership in `strongWKLanguages T r`. -/
theorem mem_strongWKLanguages_iff {r : SensingWKAutomaton.WKRestriction} {L : Language T} :
    L ∈ strongWKLanguages T r ↔
      ∃ (Q : Type) (_ : Finite Q) (M : SensingWKAutomaton T Q),
        M.Satisfies r ∧ M.strongLanguage = L := by
  rfl

/-- Every language in `weakWKLanguages T r` is a necklace language. -/
theorem isNecklaceLanguage_of_mem_weakWKLanguages {r : SensingWKAutomaton.WKRestriction}
    {L : Language T} (h : L ∈ weakWKLanguages T r) : IsNecklaceLanguage L := by
  rcases h with ⟨_, _, M, -, rfl⟩
  exact M.isNecklaceLanguage_weakLanguage

/-- Every language in `strongWKLanguages T r` is a necklace language. -/
theorem isNecklaceLanguage_of_mem_strongWKLanguages {r : SensingWKAutomaton.WKRestriction}
    {L : Language T} (h : L ∈ strongWKLanguages T r) : IsNecklaceLanguage L := by
  rcases h with ⟨_, _, M, -, rfl⟩
  exact M.isNecklaceLanguage_strongLanguage

/-- Membership witness helper from any finite state type in an arbitrary universe. -/
theorem mem_wkLanguages_of_finite {Q : Type v} [Finite Q] {r : SensingWKAutomaton.WKRestriction}
    (M : SensingWKAutomaton T Q) (hr : M.Satisfies r) :
    M.language ∈ wkLanguages T r := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  exact ⟨Fin n, inferInstance, M.ofEquiv e, M.ofEquiv_satisfies e hr, M.ofEquiv_language e⟩

/-- Membership witness helper for weak classes from any finite state type in an arbitrary
universe. -/
theorem mem_weakWKLanguages_of_finite {Q : Type v} [Finite Q]
    {r : SensingWKAutomaton.WKRestriction} (M : SensingWKAutomaton T Q) (hr : M.Satisfies r) :
    M.weakLanguage ∈ weakWKLanguages T r := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  exact ⟨Fin n, inferInstance, M.ofEquiv e, M.ofEquiv_satisfies e hr, M.ofEquiv_weakLanguage e⟩

/-- Membership witness helper for strong classes from any finite state type in an arbitrary
universe. -/
theorem mem_strongWKLanguages_of_finite {Q : Type v} [Finite Q]
    {r : SensingWKAutomaton.WKRestriction} (M : SensingWKAutomaton T Q) (hr : M.Satisfies r) :
    M.strongLanguage ∈ strongWKLanguages T r := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  exact ⟨Fin n, inferInstance, M.ofEquiv e, M.ofEquiv_satisfies e hr, M.ofEquiv_strongLanguage e⟩

end LanguageClasses

/-! ### Patterns and Fitting on Necklaces (`main.tex:453-475`) -/

section Patterns

variable {T : Type u}

/-- A word `x` is a *pattern* in the necklace $w_\circ$ if `x` occurs as a contiguous subword
(infix) of some conjugate of `w` (`main.tex:453`). -/
def IsPattern (x w : List T) : Prop :=
  ∃ w' : List T, w ~r w' ∧ x <:+: w'

/-- Characterization of `IsPattern`. -/
theorem isPattern_iff {x w : List T} :
    IsPattern x w ↔ ∃ w' : List T, w ~r w' ∧ x <:+: w' := by
  rfl

/-- A split pattern `(u', v')` *fits* a conjugate `w'` when `v'` is a prefix and `u'` is a
disjoint suffix of `w'` (`w' = v' ++ mid ++ u'`), matching a transition `(q₀, v', u')`
(`main.tex:453, 471`). -/
def PatternFitsConjugate (u' v' w' : List T) : Prop :=
  ∃ mid : List T, w' = v' ++ mid ++ u'

/-- Characterization of `PatternFitsConjugate`. -/
theorem patternFitsConjugate_iff {u' v' w' : List T} :
    PatternFitsConjugate u' v' w' ↔ ∃ mid : List T, w' = v' ++ mid ++ u' := by
  rfl

/-- A split pattern `(u', v')` *fits* the necklace $w_\circ$ at cut position `i : Fin w.length`
if it fits the conjugate `w.rotate i`. -/
def PatternFitsAt (u' v' w : List T) (i : Fin w.length) : Prop :=
  PatternFitsConjugate u' v' (w.rotate i)

/-- Characterization of `PatternFitsAt`. -/
theorem patternFitsAt_iff {u' v' w : List T} {i : Fin w.length} :
    PatternFitsAt u' v' w i ↔ PatternFitsConjugate u' v' (w.rotate i) := by
  rfl

/-- If `(u', v')` fits `w'`, then `u'` is a suffix of `w'` and `v'` is a prefix of `w'`. -/
theorem PatternFitsConjugate.suffix_and_prefix {u' v' w' : List T}
    (h : PatternFitsConjugate u' v' w') :
    u' <:+ w' ∧ v' <+: w' := by
  rcases h with ⟨mid, rfl⟩
  exact ⟨⟨v' ++ mid, rfl⟩, ⟨mid ++ u', by simp [List.append_assoc]⟩⟩

/-- If `(u', v')` fits a conjugate of `w`, then `u' ++ v'` is a pattern of `w`. -/
theorem PatternFitsConjugate.isPattern {u' v' w w' : List T}
    (hrot : w ~r w') (hfit : PatternFitsConjugate u' v' w') :
    IsPattern (u' ++ v') w := by
  rcases hfit with ⟨mid, rfl⟩
  refine ⟨u' ++ v' ++ mid, ?_, ⟨[], mid, by simp [List.append_assoc]⟩⟩
  have hrot' : v' ++ mid ++ u' ~r u' ++ (v' ++ mid) := List.isRotated_append
  exact hrot.trans (by simpa [List.append_assoc] using hrot')

/-- If `(u', v')` fits `w` at position `i`, then `u' ++ v'` is a pattern of `w`. -/
theorem PatternFitsAt.isPattern {u' v' w : List T} {i : Fin w.length}
    (hfit : PatternFitsAt u' v' w i) :
    IsPattern (u' ++ v') w :=
  PatternFitsConjugate.isPattern (List.IsRotated.forall w i).symm hfit

end Patterns

end Papers.arxiv_2409_06976
