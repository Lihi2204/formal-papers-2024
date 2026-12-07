module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eden Frenkel, Tej Chajed, Oded Padon,
   Sharon Shoham, "Efficient Implementation of an Abstract Domain of Quantified First-Order
   Formulas", arXiv:2405.10308, https://arxiv.org/abs/2405.10308. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.FixedPoints
public import Mathlib.Order.GaloisConnection.Defs
public import Papers.arxiv_2405_10308.Weaken

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Tactic.FinCases

/-!
# The `LSet` Data Structure, Abstract Domain, and Concrete Examples

This module formalizes:
- Section 5 (`sec:datastructure`, `main.tex:938-975`): the structurally recursive `LSet[L]` data
  structure supporting filtered queries `unsatFilter` (`R|_{⊭ s}`) and `subsumingFilter`
  (`R|_{⊑ φ}`), including the auxiliary `LSet[L₁]` / `Map[L₁, LSet[L₂]]` indexing for binary
  connectives and the trie `OrKTrie` for `∨_k[L]`, together with exact correctness theorems.
- Section 6.1 (`sec:eval`, `main.tex:999-1023`): the Galois connection `(α, γ)` between concrete
  state sets `(𝒫(𝕊), ⊆)` and the conjunctive abstract domain `(𝒫(L), ⊇)`, first-order transition
  systems, the concrete transformer `T`, the best abstract transformer `T^♯ = α ∘ T ∘ γ`, the
  least fixpoint characterization of the strongest inductive invariant in `L`, and soundness of the
  symbolic abstraction CTI loop.
- Examples 1 and 2 (`ex:bounded-lang`, `main.tex:451-454, 599-607, 812-826`) and a joint
  non-vacuity witness exercising all constructors on finite nonempty first-order structures.

## Main definitions

- `BinLSet`, `OrKTrie`, `OrKLSet`, `AndOmegaLSet`, `QuantLSet`, `ExistsForallLSet`,
  `BoundedLang.LSet`: structurally recursive `LSet[L]` representation.
- `BoundedLang.lsetToSet`, `BoundedLang.lsetValid`, `BoundedLang.lsetUnsatFilter`,
  `BoundedLang.lsetSubsumingFilter`, `BoundedLang.lsetOfSet`: semantics, invariant, filtered
  queries, and constructive builder.
- `BoundedLang.gamma`, `TransitionSystem`, `TransitionSystem.concreteTrans`,
  `BoundedLang.bestAbstractTrans`, `TransitionSystem.IsInductiveInvariant`,
  `BoundedLang.IsCTI`: abstract interpretation and symbolic abstraction definitions.
- `exLang`, `exBaseOrder`, `exState`: exact formalization of Examples 1 and 2.

## Main results

- `BoundedLang.lsetUnsatFilter_eq`, `BoundedLang.lsetSubsumingFilter_eq`: exact correctness of
  the `LSet` data structure filters.
- `BoundedLang.galoisConnection_alpha_gamma`: `(α, γ)` forms a Galois connection.
- `BoundedLang.lfp_bestAbstractTrans_strongest_inductive_invariant`: `lfp T^♯` is the strongest
  inductive invariant expressible in `L`.
- `BoundedLang.symbolicAbstraction_step_le_lfp`, `BoundedLang.symbolicAbstraction_eq_lfp_of_no_cti`:
  soundness of symbolic abstraction CTI updates and termination at `lfp T^♯`.
- `ex_canon_forall_py`, `ex_weaken_bot`: exact canonicalization and weakening computations for
  Examples 1 and 2.
-/

public section

namespace Papers.arxiv_2405_10308

open FirstOrder

universe u v w s

/-! ### Section 5: The Recursive `LSet` Data Structure (`main.tex:938-975`) -/

/-- Auxiliary representation of `LSet[L₁ ∨ L₂]` and `LSet[L₁ ∧ L₂]` (`main.tex:950-959`): stores
the set of pair formulas together with `leftSet : LSet[L₁]` and `rightMap : L₁.Form → LSet[L₂]`. -/
@[ext] structure BinLSet (Form₁ Form₂ LSet₁ LSet₂ : Type _) where
  /-- Stored set of binary formulas. -/
  formulas : Set (BinForm Form₁ Form₂)
  /-- Auxiliary `LSet` indexing all active left-component formulas. -/
  leftSet : LSet₁
  /-- Auxiliary map from each left-component formula to the `LSet` of paired right formulas. -/
  rightMap : Form₁ → LSet₂

/-- Finite-depth trie node for `LSet[∨_k[L]]` (`main.tex:961-964`): edges are labeled by
`L`-formulas and indexed by an `LSet[L]`, and each node at depth `≤ k` marks whether the path
from the root is present in the stored set. -/
inductive OrKTrie (FormL LSetL : Type _) : ℕ → Type _
  | leaf (isEnd : Bool) : OrKTrie FormL LSetL 0
  | node {d : ℕ} (isEnd : Bool) (edges : LSetL) (child : FormL → OrKTrie FormL LSetL d) :
      OrKTrie FormL LSetL (d + 1)

/-- Auxiliary representation of `LSet[∨_k[L]]` pairing the formula set with its `OrKTrie`. -/
@[ext] structure OrKLSet (k : ℕ) (FormL LSetL : Type _) where
  /-- Stored set of bounded homogeneous disjunctions. -/
  formulas : Set (OrKForm k FormL)
  /-- Prefix trie indexing disjunct sequences up to length `k`. -/
  trie : OrKTrie FormL LSetL k

/-- Auxiliary representation of `LSet[∧_ω[L]]` indexing conjuncts in a child `LSet[L]`. -/
@[ext] structure AndOmegaLSet (FormL LSetL : Type _) where
  /-- Stored set of homogeneous conjunctions. -/
  formulas : Set (AndOmegaForm FormL)
  /-- Auxiliary `LSet` indexing all conjuncts occurring in `formulas`. -/
  conjSet : LSetL

/-- Auxiliary representation of `LSet[∃_X[L]]` and `LSet[∀_X[L]]` indexing bodies in `LSet[L]`. -/
@[ext] structure QuantLSet (QForm LSetL : Type _) where
  /-- Stored set of quantified formulas. -/
  formulas : Set QForm
  /-- Auxiliary `LSet` indexing the matrix bodies of `formulas`. -/
  bodySet : LSetL

/-- Auxiliary representation of `LSet[∃∀_X[L]]` indexing existential and universal bodies in
separate child `LSet[L]` structures. -/
@[ext] structure ExistsForallLSet (FormL LSetL : Type _) where
  /-- Stored set of mixed-quantifier formulas. -/
  formulas : Set (ExistsForallForm FormL)
  /-- Auxiliary `LSet` indexing the matrix bodies of existentially quantified formulas. -/
  exBodySet : LSetL
  /-- Auxiliary `LSet` indexing the matrix bodies of universally quantified formulas. -/
  allBodySet : LSetL

namespace OrKTrie

/-- The set of paths stored in an `OrKTrie`. -/
def Paths {FormL LSetL : Type _} (toSet : LSetL → Set FormL) :
    ∀ {d : ℕ}, OrKTrie FormL LSetL d → Set (List FormL)
  | _, .leaf isEnd => {l | l = [] ∧ isEnd = true}
  | _, .node isEnd edges child =>
      {l | (l = [] ∧ isEnd = true) ∨
        ∃ a as, l = a :: as ∧ a ∈ toSet edges ∧ as ∈ Paths toSet (child a)}

/-- Structural invariant on an `OrKTrie`: every node's `edges` `LSet` is valid, every child trie
is valid, and `edges` contains precisely the labels whose child subtrie is nonempty. -/
def Valid {FormL LSetL : Type _} (valid : LSetL → Prop) (toSet : LSetL → Set FormL) :
    ∀ {d : ℕ}, OrKTrie FormL LSetL d → Prop
  | _, .leaf _ => True
  | _, .node _ edges child =>
      valid edges ∧ (∀ a, Valid valid toSet (child a)) ∧
        toSet edges = {a | (Paths toSet (child a)).Nonempty}

/-- Recursive traversal for `unsatFilter` on an `OrKTrie` (`main.tex:964`): only follows edges
returned by `unsat edges`. -/
def unsatPaths {FormL LSetL : Type _} (unsat : LSetL → Set FormL) :
    ∀ {d : ℕ}, OrKTrie FormL LSetL d → Set (List FormL)
  | _, .leaf isEnd => {l | l = [] ∧ isEnd = true}
  | _, .node isEnd edges child =>
      {l | (l = [] ∧ isEnd = true) ∨
        ∃ a as, l = a :: as ∧ a ∈ unsat edges ∧ as ∈ unsatPaths unsat (child a)}

/-- Recursive traversal for `subsumingFilter` on an `OrKTrie` (`main.tex:964`): matches each edge
against an unused target disjunct `j ∈ avail` via `subsuming edges target[j]` and recurses with
`avail.erase j`. -/
def subsumingPaths {FormL LSetL : Type _} (subsuming : LSetL → FormL → Set FormL)
    (target : List FormL) :
    ∀ {d : ℕ}, OrKTrie FormL LSetL d → Finset (Fin target.length) → Set (List FormL)
  | _, .leaf isEnd, _ => {l | l = [] ∧ isEnd = true}
  | _, .node isEnd edges child, avail =>
      {l | (l = [] ∧ isEnd = true) ∨
        ∃ j ∈ avail, ∃ a as, l = a :: as ∧ a ∈ subsuming edges target[j] ∧
          as ∈ subsumingPaths subsuming target (child a) (avail.erase j)}

lemma length_le_of_mem_Paths {FormL LSetL : Type _} {toSet : LSetL → Set FormL}
    {d : ℕ} {t : OrKTrie FormL LSetL d} {l : List FormL} (hl : l ∈ Paths toSet t) :
    l.length ≤ d := by
  induction t generalizing l with
  | leaf isEnd =>
    rcases hl with ⟨rfl, _⟩
    exact Nat.le_refl 0
  | node isEnd edges child ih =>
    rcases hl with ⟨rfl, _⟩ | ⟨a, as, rfl, _, has⟩
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih a has)

/-- Correctness of trie-based `unsatPaths` traversal. -/
theorem unsatPaths_eq {FormL LSetL : Type _} {valid : LSetL → Prop}
    {toSet unsat : LSetL → Set FormL} {P : FormL → Prop}
    (hunsat : ∀ e, valid e → unsat e = {a ∈ toSet e | P a})
    {d : ℕ} {t : OrKTrie FormL LSetL d} (ht : Valid valid toSet t) :
    unsatPaths unsat t = {l ∈ Paths toSet t | ∀ a ∈ l, P a} := by
  induction t with
  | leaf isEnd =>
    ext l
    simp only [unsatPaths, Paths, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨⟨rfl, h⟩, fun _ hm => nomatch hm⟩
    · rintro ⟨⟨rfl, h⟩, _⟩
      exact ⟨rfl, h⟩
  | node isEnd edges child ih =>
    rcases ht with ⟨hedges, hchild, _⟩
    ext l
    simp only [unsatPaths, Paths, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨a, as, rfl, ha, has⟩)
      · exact ⟨Or.inl ⟨rfl, h⟩, fun _ hm => nomatch hm⟩
      · rw [hunsat edges hedges] at ha
        rw [ih a (hchild a)] at has
        refine ⟨Or.inr ⟨a, as, rfl, ha.1, has.1⟩, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact ha.2
        · exact has.2 x hxs
    · rintro ⟨(⟨rfl, h⟩ | ⟨a, as, rfl, ha, has⟩), hP⟩
      · exact Or.inl ⟨rfl, h⟩
      · right
        refine ⟨a, as, rfl, ?_, ?_⟩
        · rw [hunsat edges hedges]
          exact ⟨ha, hP a List.mem_cons_self⟩
        · rw [ih a (hchild a)]
          exact ⟨has, fun x hx => hP x (List.mem_cons_of_mem a hx)⟩

/-- Correctness of trie-based `subsumingPaths` traversal for injective disjunct matching. -/
theorem subsumingPaths_eq {FormL LSetL : Type _} {valid : LSetL → Prop}
    {toSet : LSetL → Set FormL} {subsuming : LSetL → FormL → Set FormL}
    {R : FormL → FormL → Prop}
    (hsub : ∀ e, valid e → ∀ x, subsuming e x = {a ∈ toSet e | R a x})
    (target : List FormL) {d : ℕ} {t : OrKTrie FormL LSetL d} (ht : Valid valid toSet t)
    (avail : Finset (Fin target.length)) :
    subsumingPaths subsuming target t avail =
      {l ∈ Paths toSet t | ∃ m : Fin l.length → Fin target.length,
        Function.Injective m ∧ (∀ i, m i ∈ avail) ∧ (∀ i, R l[i] target[m i])} := by
  induction t generalizing avail with
  | leaf isEnd =>
    ext l
    simp only [subsumingPaths, Paths, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨⟨rfl, h⟩, Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
    · rintro ⟨⟨rfl, h⟩, _⟩
      exact ⟨rfl, h⟩
  | node isEnd edges child ih =>
    rcases ht with ⟨hedges, hchild, _⟩
    ext l
    simp only [subsumingPaths, Paths, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨j, hj, a, as, rfl, ha, has⟩)
      · exact ⟨Or.inl ⟨rfl, h⟩, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          fun i => Fin.elim0 i⟩
      · rw [hsub edges hedges (target[j])] at ha
        rw [ih a (hchild a) (avail.erase j)] at has
        rcases has with ⟨hasP, m', hm'_inj, hm'_av, hm'_R⟩
        refine ⟨Or.inr ⟨a, as, rfl, ha.1, hasP⟩, Fin.cases j m', ?_, ?_, ?_⟩
        · intro x y
          refine Fin.cases ?_ (fun i => ?_) x
          · refine Fin.cases (fun _ => rfl) (fun k hxy => ?_) y
            exact absurd hxy.symm (Finset.mem_erase.mp (hm'_av k)).1
          · refine Fin.cases (fun hxy => ?_) (fun k hxy => congrArg Fin.succ (hm'_inj hxy)) y
            exact absurd hxy (Finset.mem_erase.mp (hm'_av i)).1
        · intro i
          refine Fin.cases hj (fun k => (Finset.mem_erase.mp (hm'_av k)).2) i
        · intro i
          refine Fin.cases ha.2 (fun k => hm'_R k) i
    · rintro ⟨(⟨rfl, h⟩ | ⟨a, as, rfl, ha, has⟩), m, hm_inj, hm_av, hm_R⟩
      · exact Or.inl ⟨rfl, h⟩
      · right
        let j : Fin target.length := m ⟨0, Nat.zero_lt_succ _⟩
        refine ⟨j, hm_av ⟨0, Nat.zero_lt_succ _⟩, a, as, rfl, ?_, ?_⟩
        · rw [hsub edges hedges (target[j])]
          exact ⟨ha, hm_R ⟨0, Nat.zero_lt_succ _⟩⟩
        · rw [ih a (hchild a) (avail.erase j)]
          refine ⟨has, fun i => m i.succ, hm_inj.comp (Fin.succ_injective _), fun i => ?_,
            fun i => hm_R i.succ⟩
          refine Finset.mem_erase.mpr ⟨fun heq => ?_, hm_av i.succ⟩
          have h0 : i.succ = (0 : Fin (a :: as).length) := hm_inj heq
          exact Fin.succ_ne_zero i h0

/-- Constructs a valid `OrKTrie` from any set of lists of length `≤ d`. -/
noncomputable def ofSet {FormL LSetL : Type _} (mkLSet : Set FormL → LSetL) :
    ∀ (d : ℕ), Set (List FormL) → OrKTrie FormL LSetL d
  | 0, S =>
      let _ := Classical.propDecidable ([] ∈ S)
      .leaf (decide ([] ∈ S))
  | d + 1, S =>
      let _ := Classical.propDecidable ([] ∈ S)
      .node (decide ([] ∈ S))
        (mkLSet {a | ∃ as, a :: as ∈ S ∧ as.length ≤ d})
        (fun a => ofSet mkLSet d {as | a :: as ∈ S})

lemma paths_ofSet {FormL LSetL : Type _} {toSet : LSetL → Set FormL} {mkLSet : Set FormL → LSetL}
    (hmk : ∀ T, toSet (mkLSet T) = T) :
    ∀ (d : ℕ) (S : Set (List FormL)),
      Paths toSet (ofSet mkLSet d S) = {l ∈ S | l.length ≤ d}
  | 0, S => by
    ext l
    simp only [ofSet, Paths, Set.mem_ofPred_eq, decide_eq_true_eq, Nat.le_zero,
      List.length_eq_zero_iff]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩
  | d + 1, S => by
    ext l
    simp only [ofSet, Paths, Set.mem_ofPred_eq, decide_eq_true_eq, hmk]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨a, as, rfl, _, has⟩)
      · exact ⟨h, Nat.zero_le _⟩
      · rw [paths_ofSet hmk d] at has
        exact ⟨has.1, Nat.succ_le_succ has.2⟩
    · rintro ⟨hlS, hlen⟩
      cases l with
      | nil => exact Or.inl ⟨rfl, hlS⟩
      | cons a as =>
        have hlen' : as.length ≤ d := Nat.le_of_succ_le_succ hlen
        right
        refine ⟨a, as, rfl, ⟨as, hlS, hlen'⟩, ?_⟩
        rw [paths_ofSet hmk d]
        exact ⟨hlS, hlen'⟩

lemma valid_ofSet {FormL LSetL : Type _} {valid : LSetL → Prop} {toSet : LSetL → Set FormL}
    {mkLSet : Set FormL → LSetL}
    (hmk_valid : ∀ T, valid (mkLSet T)) (hmk_toSet : ∀ T, toSet (mkLSet T) = T) :
    ∀ (d : ℕ) (S : Set (List FormL)), Valid valid toSet (ofSet mkLSet d S)
  | 0, _ => trivial
  | d + 1, S => by
    refine ⟨hmk_valid _, fun a => valid_ofSet hmk_valid hmk_toSet d _, ?_⟩
    rw [hmk_toSet]
    ext a
    simp only [Set.mem_ofPred_eq, paths_ofSet hmk_toSet d]
    rfl

end OrKTrie

namespace BoundedLang

variable {Sig : FirstOrder.Language.{u, v}} {V : Type w} [DecidableEq V]

/-- Section 5 (`sec:datastructure`, `main.tex:938-975`): the structurally recursive `LSet[L]` data
structure storing a set of `L`-formulas with language-specific auxiliary indexing. -/
@[reducible, expose] def LSet : ∀ {bv : Finset V}, BoundedLang Sig V bv → Type (max u v w)
  | _, .base A _ _ => Set (BaseForm Sig V A)
  | _, .orBin L₁ L₂ => BinLSet L₁.Form L₂.Form L₁.LSet L₂.LSet
  | _, .andBin L₁ L₂ => BinLSet L₁.Form L₂.Form L₁.LSet L₂.LSet
  | _, .orK k L => OrKLSet k L.Form L.LSet
  | _, .andOmega L => AndOmegaLSet L.Form L.LSet
  | _, .existsQ _ L _ => QuantLSet (ExistsForm L.Form) L.LSet
  | _, .forallQ _ L _ => QuantLSet (ForallForm L.Form) L.LSet
  | _, .existsForallQ _ L _ => ExistsForallLSet L.Form L.LSet

/-- Underlying set of `L`-formulas represented by an `LSet[L]`. -/
def lsetToSet : ∀ {bv : Finset V} (L : BoundedLang Sig V bv), L.LSet → Set L.Form
  | _, .base _ _ _, S => S
  | _, .orBin _ _, S => S.formulas
  | _, .andBin _ _, S => S.formulas
  | _, .orK _ _, S => S.formulas
  | _, .andOmega _, S => S.formulas
  | _, .existsQ _ _ _, S => S.formulas
  | _, .forallQ _ _ _, S => S.formulas
  | _, .existsForallQ _ _ _, S => S.formulas

/-- Representation invariant for `LSet[L]` (`main.tex:955-968`). -/
def lsetValid : ∀ {bv : Finset V} (L : BoundedLang Sig V bv), L.LSet → Prop
  | _, .base _ _ _, _ => True
  | _, .orBin L₁ L₂, S =>
      L₁.lsetValid S.leftSet ∧
      (∀ φ₁, L₂.lsetValid (S.rightMap φ₁)) ∧
      (∀ φ₁ φ₂, ⟨φ₁, φ₂⟩ ∈ S.formulas ↔ φ₂ ∈ L₂.lsetToSet (S.rightMap φ₁)) ∧
      L₁.lsetToSet S.leftSet = {φ₁ | (L₂.lsetToSet (S.rightMap φ₁)).Nonempty}
  | _, .andBin L₁ L₂, S =>
      L₁.lsetValid S.leftSet ∧
      (∀ φ₁, L₂.lsetValid (S.rightMap φ₁)) ∧
      (∀ φ₁ φ₂, ⟨φ₁, φ₂⟩ ∈ S.formulas ↔ φ₂ ∈ L₂.lsetToSet (S.rightMap φ₁)) ∧
      L₁.lsetToSet S.leftSet = {φ₁ | (L₂.lsetToSet (S.rightMap φ₁)).Nonempty}
  | _, .orK _ L, S =>
      OrKTrie.Valid L.lsetValid L.lsetToSet S.trie ∧
      (∀ φ : OrKForm _ L.Form, φ ∈ S.formulas ↔ φ.disjuncts ∈ OrKTrie.Paths L.lsetToSet S.trie)
  | _, .andOmega L, S =>
      L.lsetValid S.conjSet ∧
      L.lsetToSet S.conjSet = {c | ∃ φ ∈ S.formulas, c ∈ φ.conjuncts}
  | _, .existsQ _ L _, S =>
      L.lsetValid S.bodySet ∧
      L.lsetToSet S.bodySet = {φ₀ | ⟨φ₀⟩ ∈ S.formulas}
  | _, .forallQ _ L _, S =>
      L.lsetValid S.bodySet ∧
      L.lsetToSet S.bodySet = {φ₀ | ⟨φ₀⟩ ∈ S.formulas}
  | _, .existsForallQ _ L _, S =>
      L.lsetValid S.exBodySet ∧
      L.lsetValid S.allBodySet ∧
      L.lsetToSet S.exBodySet = {φ₀ | ⟨.ex, φ₀⟩ ∈ S.formulas} ∧
      L.lsetToSet S.allBodySet = {φ₀ | ⟨.all, φ₀⟩ ∈ S.formulas}

/-- Recursive `unsatFilter` query on `LSet[L]` (`main.tex:946-968`). -/
def lsetUnsatFilter :
    ∀ {bv : Finset V} (L : BoundedLang Sig V bv),
      L.LSet → FOState.{u, v, w, s} Sig V → Set L.Form
  | _, .base A hfin hclosed, S, st =>
      (BoundedLang.base A hfin hclosed).unsatFilter S st
  | _, .orBin L₁ L₂, S, st =>
      {φ | φ.left ∈ L₁.lsetUnsatFilter S.leftSet st ∧
           φ.right ∈ L₂.lsetUnsatFilter (S.rightMap φ.left) st}
  | _, .andBin L₁ L₂, S, st =>
      {φ | (φ.left ∈ L₁.lsetUnsatFilter S.leftSet st ∧
            φ.right ∈ L₂.lsetToSet (S.rightMap φ.left)) ∨
           (φ.left ∈ L₁.lsetToSet S.leftSet ∧
            φ.right ∈ L₂.lsetUnsatFilter (S.rightMap φ.left) st)}
  | _, .orK _ L, S, st =>
      {φ | φ.disjuncts ∈ OrKTrie.unsatPaths (fun e => L.lsetUnsatFilter e st) S.trie}
  | _, .andOmega L, S, st =>
      {φ ∈ S.formulas | ∃ c ∈ φ.conjuncts, c ∈ L.lsetUnsatFilter S.conjSet st}
  | _, .existsQ X L _, S, st =>
      {φ | ∀ ν : X → st.Univ, φ.body ∈ L.lsetUnsatFilter S.bodySet (st.update X ν)}
  | _, .forallQ X L _, S, st =>
      {φ | ∃ ν : X → st.Univ, φ.body ∈ L.lsetUnsatFilter S.bodySet (st.update X ν)}
  | _, .existsForallQ X L _, S, st =>
      {φ | (φ.quant = .ex ∧
            ∀ ν : X → st.Univ, φ.body ∈ L.lsetUnsatFilter S.exBodySet (st.update X ν)) ∨
           (φ.quant = .all ∧
            ∃ ν : X → st.Univ, φ.body ∈ L.lsetUnsatFilter S.allBodySet (st.update X ν))}

/-- Recursive `subsumingFilter` query on `LSet[L]` (`main.tex:946-968`). -/
def lsetSubsumingFilter :
    ∀ {bv : Finset V} (L : BoundedLang Sig V bv), L.LSet → L.Form → Set L.Form
  | _, .base A hfin hclosed, S, ψ =>
      (BoundedLang.base A hfin hclosed).subsumingFilter S ψ
  | _, .orBin L₁ L₂, S, ψ =>
      {φ | φ.left ∈ L₁.lsetSubsumingFilter S.leftSet ψ.left ∧
           φ.right ∈ L₂.lsetSubsumingFilter (S.rightMap φ.left) ψ.right}
  | _, .andBin L₁ L₂, S, ψ =>
      {φ | φ.left ∈ L₁.lsetSubsumingFilter S.leftSet ψ.left ∧
           φ.right ∈ L₂.lsetSubsumingFilter (S.rightMap φ.left) ψ.right}
  | _, .orK _ L, S, ψ =>
      {φ | φ.disjuncts ∈
        OrKTrie.subsumingPaths L.lsetSubsumingFilter ψ.disjuncts S.trie Finset.univ}
  | _, .andOmega L, S, ψ =>
      {φ ∈ S.formulas | ∀ j : Fin ψ.conjuncts.length,
        ∃ c ∈ φ.conjuncts, c ∈ L.lsetSubsumingFilter S.conjSet ψ.conjuncts[j]}
  | _, .existsQ X L hX, S, ψ =>
      {φ | ∃ π : Equiv.Perm X,
        φ.body ∈ L.lsetSubsumingFilter S.bodySet
          (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) ψ.body)}
  | _, .forallQ X L hX, S, ψ =>
      {φ | ∃ π : Equiv.Perm X,
        φ.body ∈ L.lsetSubsumingFilter S.bodySet
          (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) ψ.body)}
  | _, .existsForallQ X L hX, S, ψ =>
      {φ | (φ.quant = .ex ∧ ψ.quant = .ex ∧
            ∃ π : Equiv.Perm X,
              φ.body ∈ L.lsetSubsumingFilter S.exBodySet
                (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) ψ.body)) ∨
           (φ.quant = .all ∧
            ∃ π : Equiv.Perm X,
              φ.body ∈ L.lsetSubsumingFilter S.allBodySet
                (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) ψ.body))}

/-- Exact correctness of `LSet.unsatFilter` (Section 5, `main.tex:946-968`). -/
theorem lsetUnsatFilter_eq {bv : Finset V} (L : BoundedLang Sig V bv)
    {S : L.LSet} (hS : L.lsetValid S) (st : FOState.{u, v, w, s} Sig V) :
    L.lsetUnsatFilter S st = L.unsatFilter (L.lsetToSet S) st := by
  induction L generalizing st with
  | base A hfin hclosed => rfl
  | orBin L₁ L₂ ih₁ ih₂ =>
    rcases hS with ⟨h1, h2, hmem, hkeys⟩
    apply Set.ext; intro φ
    rw [mem_unsatFilter]
    change (φ.left ∈ L₁.lsetUnsatFilter S.leftSet st ∧
        φ.right ∈ L₂.lsetUnsatFilter (S.rightMap φ.left) st) ↔
      φ ∈ S.formulas ∧ ¬ (L₁.Realize st φ.left ∨ L₂.Realize st φ.right)
    rw [ih₁ h1, ih₂ (h2 φ.left), mem_unsatFilter, mem_unsatFilter, not_or]
    constructor
    · rintro ⟨⟨_, hns1⟩, ⟨hφ2, hns2⟩⟩
      exact ⟨(hmem φ.left φ.right).mpr hφ2, ⟨hns1, hns2⟩⟩
    · rintro ⟨hφ, hns1, hns2⟩
      have hφ2 : φ.right ∈ L₂.lsetToSet (S.rightMap φ.left) := (hmem φ.left φ.right).mp hφ
      have hφ1 : φ.left ∈ L₁.lsetToSet S.leftSet := by
        rw [hkeys]; exact ⟨φ.right, hφ2⟩
      exact ⟨⟨hφ1, hns1⟩, ⟨hφ2, hns2⟩⟩
  | andBin L₁ L₂ ih₁ ih₂ =>
    rcases hS with ⟨h1, h2, hmem, hkeys⟩
    apply Set.ext; intro φ
    rw [mem_unsatFilter]
    change ((φ.left ∈ L₁.lsetUnsatFilter S.leftSet st ∧
        φ.right ∈ L₂.lsetToSet (S.rightMap φ.left)) ∨
        (φ.left ∈ L₁.lsetToSet S.leftSet ∧
        φ.right ∈ L₂.lsetUnsatFilter (S.rightMap φ.left) st)) ↔
      φ ∈ S.formulas ∧ ¬ (L₁.Realize st φ.left ∧ L₂.Realize st φ.right)
    rw [ih₁ h1, ih₂ (h2 φ.left), mem_unsatFilter, mem_unsatFilter, not_and_or]
    constructor
    · rintro (⟨⟨_, hns1⟩, hφ2⟩ | ⟨_, ⟨hφ2, hns2⟩⟩)
      · exact ⟨(hmem φ.left φ.right).mpr hφ2, Or.inl hns1⟩
      · exact ⟨(hmem φ.left φ.right).mpr hφ2, Or.inr hns2⟩
    · rintro ⟨hφ, hns1 | hns2⟩
      · have hφ2 := (hmem φ.left φ.right).mp hφ
        have hφ1 : φ.left ∈ L₁.lsetToSet S.leftSet := by rw [hkeys]; exact ⟨φ.right, hφ2⟩
        exact Or.inl ⟨⟨hφ1, hns1⟩, hφ2⟩
      · have hφ2 := (hmem φ.left φ.right).mp hφ
        have hφ1 : φ.left ∈ L₁.lsetToSet S.leftSet := by rw [hkeys]; exact ⟨φ.right, hφ2⟩
        exact Or.inr ⟨hφ1, ⟨hφ2, hns2⟩⟩
  | orK k L ih =>
    rcases hS with ⟨htrie, hmem⟩
    apply Set.ext; intro φ
    rw [mem_unsatFilter]
    have hpath := OrKTrie.unsatPaths_eq (P := fun a => ¬ L.Realize st a)
      (fun e he => (ih he st).trans (Set.ext fun _ => L.mem_unsatFilter)) htrie
    change φ.disjuncts ∈ OrKTrie.unsatPaths (fun e => L.lsetUnsatFilter e st) S.trie ↔
      φ ∈ S.formulas ∧ ¬ (∃ d ∈ φ.disjuncts, L.Realize st d)
    rw [hpath, hmem φ]
    simp only [Set.mem_ofPred_eq, not_exists, not_and]
  | andOmega L ih =>
    rcases hS with ⟨hconj, hcmem⟩
    apply Set.ext; intro φ
    rw [mem_unsatFilter]
    change (φ ∈ S.formulas ∧ ∃ c ∈ φ.conjuncts, c ∈ L.lsetUnsatFilter S.conjSet st) ↔
      φ ∈ S.formulas ∧ ¬ (∀ c ∈ φ.conjuncts, L.Realize st c)
    rw [ih hconj]
    simp only [mem_unsatFilter, not_forall]
    constructor
    · rintro ⟨hφ, c, hc, _, hns⟩
      exact ⟨hφ, c, hc, hns⟩
    · rintro ⟨hφ, c, hc, hns⟩
      refine ⟨hφ, c, hc, ?_, hns⟩
      rw [hcmem]
      exact ⟨φ, hφ, hc⟩
  | existsQ X L hX ih =>
    rcases hS with ⟨hbody, hbmem⟩
    apply Set.ext; intro φ
    rw [mem_unsatFilter]
    change (∀ ν : X → st.Univ, φ.body ∈ L.lsetUnsatFilter S.bodySet (st.update X ν)) ↔
      φ ∈ S.formulas ∧ ¬ (∃ ν : X → st.Univ, L.Realize (st.update X ν) φ.body)
    simp only [ih hbody, mem_unsatFilter, hbmem, Set.mem_ofPred_eq, not_exists]
    constructor
    · intro h
      have ⟨u₀⟩ := st.nonemptyUniv
      exact ⟨(h (fun _ => u₀)).1, fun ν => (h ν).2⟩
    · rintro ⟨hφ, hns⟩ ν
      exact ⟨hφ, hns ν⟩
  | forallQ X L hX ih =>
    rcases hS with ⟨hbody, hbmem⟩
    apply Set.ext; intro φ
    rw [mem_unsatFilter]
    change (∃ ν : X → st.Univ, φ.body ∈ L.lsetUnsatFilter S.bodySet (st.update X ν)) ↔
      φ ∈ S.formulas ∧ ¬ (∀ ν : X → st.Univ, L.Realize (st.update X ν) φ.body)
    simp only [ih hbody, mem_unsatFilter, hbmem, Set.mem_ofPred_eq, not_forall]
    constructor
    · rintro ⟨ν, hφ, hns⟩
      exact ⟨hφ, ν, hns⟩
    · rintro ⟨hφ, ν, hns⟩
      exact ⟨ν, hφ, hns⟩
  | existsForallQ X L hX ih =>
    rcases hS with ⟨hex, hall, hexmem, hallmem⟩
    apply Set.ext; intro φ
    rw [mem_unsatFilter]
    rcases φ with ⟨q, body⟩
    cases q with
    | all =>
      change ((Quant.all = .ex ∧
          ∀ ν : X → st.Univ, body ∈ L.lsetUnsatFilter S.exBodySet (st.update X ν)) ∨
          (Quant.all = .all ∧
          ∃ ν : X → st.Univ, body ∈ L.lsetUnsatFilter S.allBodySet (st.update X ν))) ↔
        ⟨.all, body⟩ ∈ S.formulas ∧ ¬ (∀ ν : X → st.Univ, L.Realize (st.update X ν) body)
      simp only [reduceCtorEq, false_and, false_or, true_and, ih hall, mem_unsatFilter, hallmem,
        Set.mem_ofPred_eq, not_forall]
      constructor
      · rintro ⟨ν, hφ, hns⟩; exact ⟨hφ, ν, hns⟩
      · rintro ⟨hφ, ν, hns⟩; exact ⟨ν, hφ, hns⟩
    | ex =>
      change ((Quant.ex = .ex ∧
          ∀ ν : X → st.Univ, body ∈ L.lsetUnsatFilter S.exBodySet (st.update X ν)) ∨
          (Quant.ex = .all ∧
          ∃ ν : X → st.Univ, body ∈ L.lsetUnsatFilter S.allBodySet (st.update X ν))) ↔
        ⟨.ex, body⟩ ∈ S.formulas ∧ ¬ (∃ ν : X → st.Univ, L.Realize (st.update X ν) body)
      simp only [reduceCtorEq, false_and, or_false, true_and, ih hex, mem_unsatFilter, hexmem,
        Set.mem_ofPred_eq, not_exists]
      constructor
      · intro h
        have ⟨u₀⟩ := st.nonemptyUniv
        exact ⟨(h (fun _ => u₀)).1, fun ν => (h ν).2⟩
      · rintro ⟨hφ, hns⟩ ν
        exact ⟨hφ, hns ν⟩

/-- Exact correctness of `LSet.subsumingFilter` (Section 5, `main.tex:946-968`). -/
theorem lsetSubsumingFilter_eq {bv : Finset V} (L : BoundedLang Sig V bv)
    {S : L.LSet} (hS : L.lsetValid S) (ψ : L.Form) :
    L.lsetSubsumingFilter S ψ = L.subsumingFilter (L.lsetToSet S) ψ := by
  induction L with
  | base A hfin hclosed => rfl
  | orBin L₁ L₂ ih₁ ih₂ =>
    rcases hS with ⟨h1, h2, hmem, hkeys⟩
    apply Set.ext; intro φ
    rw [mem_subsumingFilter]
    change (φ.left ∈ L₁.lsetSubsumingFilter S.leftSet ψ.left ∧
        φ.right ∈ L₂.lsetSubsumingFilter (S.rightMap φ.left) ψ.right) ↔
      φ ∈ S.formulas ∧ L₁.Subsumes φ.left ψ.left ∧ L₂.Subsumes φ.right ψ.right
    rw [ih₁ h1, ih₂ (h2 φ.left), mem_subsumingFilter, mem_subsumingFilter]
    constructor
    · rintro ⟨⟨_, hsub1⟩, ⟨hφ2, hsub2⟩⟩
      exact ⟨(hmem φ.left φ.right).mpr hφ2, ⟨hsub1, hsub2⟩⟩
    · rintro ⟨hφ, hsub1, hsub2⟩
      have hφ2 := (hmem φ.left φ.right).mp hφ
      have hφ1 : φ.left ∈ L₁.lsetToSet S.leftSet := by rw [hkeys]; exact ⟨φ.right, hφ2⟩
      exact ⟨⟨hφ1, hsub1⟩, ⟨hφ2, hsub2⟩⟩
  | andBin L₁ L₂ ih₁ ih₂ =>
    rcases hS with ⟨h1, h2, hmem, hkeys⟩
    apply Set.ext; intro φ
    rw [mem_subsumingFilter]
    change (φ.left ∈ L₁.lsetSubsumingFilter S.leftSet ψ.left ∧
        φ.right ∈ L₂.lsetSubsumingFilter (S.rightMap φ.left) ψ.right) ↔
      φ ∈ S.formulas ∧ L₁.Subsumes φ.left ψ.left ∧ L₂.Subsumes φ.right ψ.right
    rw [ih₁ h1, ih₂ (h2 φ.left), mem_subsumingFilter, mem_subsumingFilter]
    constructor
    · rintro ⟨⟨_, hsub1⟩, ⟨hφ2, hsub2⟩⟩
      exact ⟨(hmem φ.left φ.right).mpr hφ2, ⟨hsub1, hsub2⟩⟩
    · rintro ⟨hφ, hsub1, hsub2⟩
      have hφ2 := (hmem φ.left φ.right).mp hφ
      have hφ1 : φ.left ∈ L₁.lsetToSet S.leftSet := by rw [hkeys]; exact ⟨φ.right, hφ2⟩
      exact ⟨⟨hφ1, hsub1⟩, ⟨hφ2, hsub2⟩⟩
  | orK k L ih =>
    rcases hS with ⟨htrie, hmem⟩
    apply Set.ext; intro φ
    rw [mem_subsumingFilter]
    have hpath := OrKTrie.subsumingPaths_eq (R := L.Subsumes)
      (fun e he x => (ih he x).trans (Set.ext fun _ => L.mem_subsumingFilter))
      ψ.disjuncts htrie Finset.univ
    change φ.disjuncts ∈
        OrKTrie.subsumingPaths L.lsetSubsumingFilter ψ.disjuncts S.trie Finset.univ ↔
      φ ∈ S.formulas ∧
        ∃ m : Fin φ.disjuncts.length → Fin ψ.disjuncts.length,
          Function.Injective m ∧ ∀ i, L.Subsumes φ.disjuncts[i] ψ.disjuncts[m i]
    rw [hpath, hmem φ]
    simp only [Set.mem_ofPred_eq, Finset.mem_univ, implies_true, true_and]
  | andOmega L ih =>
    rcases hS with ⟨hconj, hcmem⟩
    apply Set.ext; intro φ
    rw [mem_subsumingFilter]
    change (φ ∈ S.formulas ∧ ∀ j : Fin ψ.conjuncts.length,
        ∃ c ∈ φ.conjuncts, c ∈ L.lsetSubsumingFilter S.conjSet ψ.conjuncts[j]) ↔
      φ ∈ S.formulas ∧
        ∃ m : Fin ψ.conjuncts.length → Fin φ.conjuncts.length,
          ∀ j, L.Subsumes φ.conjuncts[m j] ψ.conjuncts[j]
    simp only [ih hconj, mem_subsumingFilter]
    constructor
    · rintro ⟨hφ, hall⟩
      refine ⟨hφ, ?_⟩
      have hex : ∀ j : Fin ψ.conjuncts.length,
          ∃ i : Fin φ.conjuncts.length, L.Subsumes φ.conjuncts[i] ψ.conjuncts[j] := by
        intro j
        obtain ⟨c, hc, _, hsub⟩ := hall j
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        exact ⟨⟨i, hi⟩, hsub⟩
      exact ⟨fun j => (hex j).choose, fun j => (hex j).choose_spec⟩
    · rintro ⟨hφ, m, hm⟩
      refine ⟨hφ, fun j => ⟨φ.conjuncts[m j], List.getElem_mem _, ?_, hm j⟩⟩
      rw [hcmem]
      exact ⟨φ, hφ, List.getElem_mem _⟩
  | existsQ X L hX ih =>
    rcases hS with ⟨hbody, hbmem⟩
    apply Set.ext; intro φ
    rw [mem_subsumingFilter]
    change (∃ π : Equiv.Perm X, φ.body ∈ L.lsetSubsumingFilter S.bodySet
        (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) ψ.body)) ↔
      φ ∈ S.formulas ∧ ∃ π : Equiv.Perm X, L.Subsumes φ.body
        (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) ψ.body)
    simp only [ih hbody, mem_subsumingFilter, hbmem, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨π, hφ, hsub⟩
      exact ⟨hφ, π, hsub⟩
    · rintro ⟨hφ, π, hsub⟩
      exact ⟨π, hφ, hsub⟩
  | forallQ X L hX ih =>
    rcases hS with ⟨hbody, hbmem⟩
    apply Set.ext; intro φ
    rw [mem_subsumingFilter]
    change (∃ π : Equiv.Perm X, φ.body ∈ L.lsetSubsumingFilter S.bodySet
        (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) ψ.body)) ↔
      φ ∈ S.formulas ∧ ∃ π : Equiv.Perm X, L.Subsumes φ.body
        (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) ψ.body)
    simp only [ih hbody, mem_subsumingFilter, hbmem, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨π, hφ, hsub⟩
      exact ⟨hφ, π, hsub⟩
    · rintro ⟨hφ, π, hsub⟩
      exact ⟨π, hφ, hsub⟩
  | existsForallQ X L hX ih =>
    rcases hS with ⟨hex, hall, hexmem, hallmem⟩
    apply Set.ext; intro φ
    rw [mem_subsumingFilter]
    rcases φ with ⟨q, body⟩
    cases q with
    | all =>
      change ((Quant.all = .ex ∧ ψ.quant = .ex ∧ ∃ π : Equiv.Perm X,
          body ∈ L.lsetSubsumingFilter S.exBodySet
            (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) ψ.body)) ∨
          (Quant.all = .all ∧ ∃ π : Equiv.Perm X,
          body ∈ L.lsetSubsumingFilter S.allBodySet
            (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) ψ.body))) ↔
        ⟨.all, body⟩ ∈ S.formulas ∧
          (∃ π : Equiv.Perm X, L.Subsumes body
            (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) ψ.body)) ∧
          (Quant.all = .all ∨ ψ.quant = .ex)
      simp only [reduceCtorEq, false_and, false_or, true_and, ih hall, mem_subsumingFilter,
        hallmem, Set.mem_ofPred_eq, true_or, and_true]
      constructor
      · rintro ⟨π, hφ, hsub⟩
        exact ⟨hφ, π, hsub⟩
      · rintro ⟨hφ, π, hsub⟩
        exact ⟨π, hφ, hsub⟩
    | ex =>
      change ((Quant.ex = .ex ∧ ψ.quant = .ex ∧ ∃ π : Equiv.Perm X,
          body ∈ L.lsetSubsumingFilter S.exBodySet
            (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) ψ.body)) ∨
          (Quant.ex = .all ∧ ∃ π : Equiv.Perm X,
          body ∈ L.lsetSubsumingFilter S.allBodySet
            (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) ψ.body))) ↔
        ⟨.ex, body⟩ ∈ S.formulas ∧
          (∃ π : Equiv.Perm X, L.Subsumes body
            (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) ψ.body)) ∧
          (Quant.ex = .all ∨ ψ.quant = .ex)
      simp only [reduceCtorEq, false_and, or_false, true_and, ih hex, mem_subsumingFilter,
        hexmem, Set.mem_ofPred_eq, false_or]
      constructor
      · rintro ⟨hψq, π, hφ, hsub⟩
        exact ⟨hφ, ⟨π, hsub⟩, hψq⟩
      · rintro ⟨hφ, ⟨π, hsub⟩, hψq⟩
        exact ⟨hψq, π, hφ, hsub⟩

/-- Constructs a valid `LSet[L]` representing any formula set `R ⊆ L`. -/
noncomputable def lsetOfSet : ∀ {bv : Finset V} (L : BoundedLang Sig V bv), Set L.Form → L.LSet
  | _, .base _ _ _, R => R
  | _, .orBin L₁ L₂, R =>
      { formulas := R
        leftSet := L₁.lsetOfSet {φ₁ | ∃ φ₂, ⟨φ₁, φ₂⟩ ∈ R}
        rightMap := fun φ₁ => L₂.lsetOfSet {φ₂ | ⟨φ₁, φ₂⟩ ∈ R} }
  | _, .andBin L₁ L₂, R =>
      { formulas := R
        leftSet := L₁.lsetOfSet {φ₁ | ∃ φ₂, ⟨φ₁, φ₂⟩ ∈ R}
        rightMap := fun φ₁ => L₂.lsetOfSet {φ₂ | ⟨φ₁, φ₂⟩ ∈ R} }
  | _, .orK k L, R =>
      { formulas := R
        trie := OrKTrie.ofSet L.lsetOfSet k {l | ∃ hlen : l.length ≤ k, ⟨l, hlen⟩ ∈ R} }
  | _, .andOmega L, R =>
      { formulas := R
        conjSet := L.lsetOfSet {c | ∃ φ ∈ R, c ∈ φ.conjuncts} }
  | _, .existsQ _ L _, R =>
      { formulas := R
        bodySet := L.lsetOfSet {φ₀ | ⟨φ₀⟩ ∈ R} }
  | _, .forallQ _ L _, R =>
      { formulas := R
        bodySet := L.lsetOfSet {φ₀ | ⟨φ₀⟩ ∈ R} }
  | _, .existsForallQ _ L _, R =>
      { formulas := R
        exBodySet := L.lsetOfSet {φ₀ | ⟨.ex, φ₀⟩ ∈ R}
        allBodySet := L.lsetOfSet {φ₀ | ⟨.all, φ₀⟩ ∈ R} }

lemma lsetToSet_lsetOfSet {bv : Finset V} (L : BoundedLang Sig V bv) (R : Set L.Form) :
    L.lsetToSet (L.lsetOfSet R) = R := by
  cases L <;> rfl

lemma lsetValid_lsetOfSet {bv : Finset V} (L : BoundedLang Sig V bv) (R : Set L.Form) :
    L.lsetValid (L.lsetOfSet R) := by
  induction L with
  | base => trivial
  | orBin L₁ L₂ ih₁ ih₂ =>
    refine ⟨ih₁ _, fun _ => ih₂ _, fun φ₁ φ₂ => ?_, ?_⟩
    · simp only [lsetOfSet, lsetToSet_lsetOfSet, Set.mem_ofPred_eq]
    · simp only [lsetOfSet, lsetToSet_lsetOfSet]
      ext φ₁
      rfl
  | andBin L₁ L₂ ih₁ ih₂ =>
    refine ⟨ih₁ _, fun _ => ih₂ _, fun φ₁ φ₂ => ?_, ?_⟩
    · simp only [lsetOfSet, lsetToSet_lsetOfSet, Set.mem_ofPred_eq]
    · simp only [lsetOfSet, lsetToSet_lsetOfSet]
      ext φ₁
      rfl
  | orK k L ih =>
    refine ⟨OrKTrie.valid_ofSet ih L.lsetToSet_lsetOfSet k _, fun φ => ?_⟩
    simp only [lsetOfSet, OrKTrie.paths_ofSet L.lsetToSet_lsetOfSet, Set.mem_ofPred_eq]
    constructor
    · intro hφ
      exact ⟨⟨φ.length_le, hφ⟩, φ.length_le⟩
    · rintro ⟨⟨hlen, hφ⟩, _⟩
      exact hφ
  | andOmega L ih =>
    exact ⟨ih _, L.lsetToSet_lsetOfSet _⟩
  | existsQ X L hX ih =>
    exact ⟨ih _, L.lsetToSet_lsetOfSet _⟩
  | forallQ X L hX ih =>
    exact ⟨ih _, L.lsetToSet_lsetOfSet _⟩
  | existsForallQ X L hX ih =>
    exact ⟨ih _, ih _, L.lsetToSet_lsetOfSet _, L.lsetToSet_lsetOfSet _⟩

/-! ### Section 6.1: Abstract Domain, Galois Connection & Symbolic Abstraction -/

/-- Concretization map `γ : 𝒫(L) → 𝒫(𝕊)` interpreting a set of formulas conjunctively:
`γ(F) = {s ∈ 𝕊 | ∀ φ ∈ F, s ⊨ φ}` (`main.tex:341, 1007`). -/
def gamma {bv : Finset V} (L : BoundedLang Sig V bv) (F : Set L.Form) :
    Set (FOState.{u, v, w, s} Sig V) :=
  {st | ∀ φ ∈ F, L.Realize st φ}

lemma mem_gamma {bv : Finset V} (L : BoundedLang Sig V bv) {F : Set L.Form}
    {st : FOState.{u, v, w, s} Sig V} :
    st ∈ L.gamma F ↔ ∀ φ ∈ F, L.Realize st φ := by
  rfl

/-- Representation preserves concretization: `γ(R_F) = γ(F)` (Theorem 3 consequence). -/
theorem gamma_setRepr {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (F : Set L.Form) : L.gamma (L.setRepr bo F) = L.gamma F := by
  ext st
  exact L.setRepr_semEquiv bo F st

/-- The Galois connection `(α, γ)` between `(𝒫(𝕊), ⊆)` and `(𝒫(L), ⊇)` (`main.tex:341, 1007`). -/
theorem galoisConnection_alpha_gamma {bv : Finset V} (L : BoundedLang Sig V bv) :
    GaloisConnection
      (fun S : Set (FOState.{u, v, w, s} Sig V) => OrderDual.toDual (L.alpha S))
      (fun F : (Set L.Form)ᵒᵈ => L.gamma (OrderDual.ofDual F)) := by
  intro S F
  change OrderDual.ofDual F ⊆ L.alpha S ↔ S ⊆ L.gamma (OrderDual.ofDual F)
  constructor
  · intro h st hst φ hφ
    exact (L.mem_alpha.mp (h hφ)) st hst
  · intro h φ hφ
    exact L.mem_alpha.mpr fun st hst => h hst φ hφ

end BoundedLang

/-- A first-order transition system `(ι, τ)` over signature `Sig` (`main.tex:1000-1004`), specified
by its set of initial states `init` and transition relation `step`. -/
@[ext] structure TransitionSystem (Sig : FirstOrder.Language.{u, v}) (V : Type w) where
  /-- Set of initial states satisfying `ι`. -/
  init : Set (FOState.{u, v, w, s} Sig V)
  /-- Binary transition relation `{(s, s') | ⟨s, s'⟩ ⊨ τ}`. -/
  step : Set (FOState.{u, v, w, s} Sig V × FOState.{u, v, w, s} Sig V)

namespace TransitionSystem

variable {Sig : FirstOrder.Language.{u, v}} {V : Type w}

/-- Concrete monotone transformer `T : 𝒫(𝕊) →o 𝒫(𝕊)` (`main.tex:1001-1002`):
`T(S) = {s' | s' ⊨ ι ∨ ∃ s ∈ S, ⟨s, s'⟩ ⊨ τ}`. -/
def concreteTrans (T : TransitionSystem.{u, v, w, s} Sig V) :
    Set (FOState.{u, v, w, s} Sig V) →o Set (FOState.{u, v, w, s} Sig V) where
  toFun S := {st' | st' ∈ T.init ∨ ∃ st ∈ S, (st, st') ∈ T.step}
  monotone' _ _ hsub _ h := h.elim Or.inl fun ⟨st, hst, htr⟩ => Or.inr ⟨st, hsub hst, htr⟩

/-- A set of states `S` is an inductive invariant of `T` iff `T(S) ⊆ S`. -/
def IsInductiveInvariant (T : TransitionSystem.{u, v, w, s} Sig V)
    (S : Set (FOState.{u, v, w, s} Sig V)) : Prop :=
  T.concreteTrans S ⊆ S

lemma isInductiveInvariant_iff (T : TransitionSystem.{u, v, w, s} Sig V)
    {S : Set (FOState.{u, v, w, s} Sig V)} :
    T.IsInductiveInvariant S ↔
      (∀ st ∈ T.init, st ∈ S) ∧ (∀ st st', st ∈ S → (st, st') ∈ T.step → st' ∈ S) := by
  constructor
  · intro h
    exact ⟨fun st hi => h (Or.inl hi), fun st st' hs ht => h (Or.inr ⟨st, hs, ht⟩)⟩
  · rintro ⟨hi, ht⟩ st' (hinit | ⟨st, hst, hstep⟩)
    · exact hi st' hinit
    · exact ht st st' hst hstep

end TransitionSystem

namespace BoundedLang

variable {Sig : FirstOrder.Language.{u, v}} {V : Type w} [DecidableEq V]

/-- Best abstract transformer `T^♯ = α ∘ T ∘ γ : (𝒫(L), ⊇) →o (𝒫(L), ⊇)` (`main.tex:1008`). -/
def bestAbstractTrans {bv : Finset V} (L : BoundedLang Sig V bv)
    (T : TransitionSystem.{u, v, w, s} Sig V) :
    (Set L.Form)ᵒᵈ →o (Set L.Form)ᵒᵈ where
  toFun F := OrderDual.toDual (L.alpha (T.concreteTrans (L.gamma (OrderDual.ofDual F))))
  monotone' _ _ h :=
    L.galoisConnection_alpha_gamma.monotone_l
      (T.concreteTrans.monotone (L.galoisConnection_alpha_gamma.monotone_u h))

/-- `γ(F)` is an inductive invariant iff `T^♯(F) ⊑_A F` (`main.tex:1009`). -/
theorem isInductiveInvariant_gamma_iff {bv : Finset V} (L : BoundedLang Sig V bv)
    (T : TransitionSystem.{u, v, w, s} Sig V) (F : Set L.Form) :
    T.IsInductiveInvariant (L.gamma F) ↔
      L.bestAbstractTrans T (OrderDual.toDual F) ≤ OrderDual.toDual F :=
  (L.galoisConnection_alpha_gamma (T.concreteTrans (L.gamma F)) (OrderDual.toDual F)).symm

/-- Every fixpoint of `T^♯` is an inductive invariant of `T` (`main.tex:1009`). -/
theorem gamma_isInductiveInvariant_of_fixedPt {bv : Finset V} (L : BoundedLang Sig V bv)
    (T : TransitionSystem.{u, v, w, s} Sig V) {F : Set L.Form}
    (hfix : L.bestAbstractTrans T (OrderDual.toDual F) = OrderDual.toDual F) :
    T.IsInductiveInvariant (L.gamma F) :=
  (L.isInductiveInvariant_gamma_iff T F).mpr hfix.le

/-- `lfp T^♯` is an inductive invariant of `T` (`main.tex:1009`). -/
theorem gamma_lfp_isInductiveInvariant {bv : Finset V} (L : BoundedLang Sig V bv)
    (T : TransitionSystem.{u, v, w, s} Sig V) :
    T.IsInductiveInvariant (L.gamma (OrderDual.ofDual (L.bestAbstractTrans T).lfp)) :=
  L.gamma_isInductiveInvariant_of_fixedPt T (L.bestAbstractTrans T).isFixedPt_lfp

/-- `lfp T^♯` is the strongest inductive invariant expressible in `L` (`main.tex:1009-1011`). -/
theorem lfp_bestAbstractTrans_strongest_inductive_invariant {bv : Finset V}
    (L : BoundedLang Sig V bv) (T : TransitionSystem.{u, v, w, s} Sig V)
    {F : Set L.Form} (hinv : T.IsInductiveInvariant (L.gamma F)) :
    F ⊆ OrderDual.ofDual (L.bestAbstractTrans T).lfp ∧
    L.gamma (OrderDual.ofDual (L.bestAbstractTrans T).lfp) ⊆ L.gamma F := by
  have hle : (L.bestAbstractTrans T).lfp ≤ OrderDual.toDual F :=
    OrderHom.lfp_le _ ((L.isInductiveInvariant_gamma_iff T F).mp hinv)
  exact ⟨hle, L.galoisConnection_alpha_gamma.monotone_u hle⟩

/-- Incompleteness criterion (`main.tex:1010-1011`): if `γ(lfp T^♯)` does not imply safety `P`,
then no inductive invariant expressible in `L` proves `P`. -/
theorem cannot_prove_safety_of_lfp {bv : Finset V} (L : BoundedLang Sig V bv)
    (T : TransitionSystem.{u, v, w, s} Sig V) {P : Set (FOState.{u, v, w, s} Sig V)}
    (hfail : ¬ L.gamma (OrderDual.ofDual (L.bestAbstractTrans T).lfp) ⊆ P) :
    ∀ F : Set L.Form, T.IsInductiveInvariant (L.gamma F) → ¬ L.gamma F ⊆ P := by
  intro F hinv hsafe
  exact hfail ((L.lfp_bestAbstractTrans_strongest_inductive_invariant T hinv).2.trans hsafe)

/-- A counterexample to induction (CTI) of `F` (`main.tex:1015-1016`): a state `s' ∈ T(γ(F))` such
that `s' ⊭ ⋀ F`. -/
def IsCTI {bv : Finset V} (L : BoundedLang Sig V bv)
    (T : TransitionSystem.{u, v, w, s} Sig V) (F : Set L.Form)
    (st' : FOState.{u, v, w, s} Sig V) : Prop :=
  st' ∈ T.concreteTrans (L.gamma F) ∧ st' ∉ L.gamma F

lemma exists_cti_iff_not_postfixpoint {bv : Finset V} (L : BoundedLang Sig V bv)
    (T : TransitionSystem.{u, v, w, s} Sig V) (F : Set L.Form) :
    (∃ st', L.IsCTI T F st') ↔
      ¬ (L.bestAbstractTrans T (OrderDual.toDual F) ≤ OrderDual.toDual F) := by
  rw [← L.isInductiveInvariant_gamma_iff T F]
  change (∃ st', st' ∈ T.concreteTrans (L.gamma F) ∧ st' ∉ L.gamma F) ↔
    ¬ T.concreteTrans (L.gamma F) ⊆ L.gamma F
  simp only [Set.not_subset]

/-- Symbolic abstraction starts at `F = L` (`Set.univ`), the least element of `(𝒫(L), ⊇)`
(`main.tex:1015`). -/
theorem symbolicAbstraction_init_le_lfp {bv : Finset V} (L : BoundedLang Sig V bv)
    (T : TransitionSystem.{u, v, w, s} Sig V) :
    OrderDual.toDual (Set.univ : Set L.Form) ≤ (L.bestAbstractTrans T).lfp :=
  Set.subset_univ (OrderDual.ofDual (L.bestAbstractTrans T).lfp)

/-- Soundness and strict progress of one symbolic abstraction CTI update (`main.tex:1015-1017`):
updating `F` to `F ⊔ α({s'}) = F ∩ α({s'})` preserves `F ⊑_A lfp T^♯` and strictly weakens `F`. -/
theorem symbolicAbstraction_step_le_lfp {bv : Finset V} (L : BoundedLang Sig V bv)
    (T : TransitionSystem.{u, v, w, s} Sig V) {F : Set L.Form}
    (hle : OrderDual.toDual F ≤ (L.bestAbstractTrans T).lfp)
    {st' : FOState.{u, v, w, s} Sig V} (hcti : L.IsCTI T F st') :
    OrderDual.toDual (F ∩ L.alpha {st'}) ≤ (L.bestAbstractTrans T).lfp ∧
    OrderDual.toDual F < OrderDual.toDual (F ∩ L.alpha {st'}) := by
  have hst'_lfp : st' ∈ L.gamma (OrderDual.ofDual (L.bestAbstractTrans T).lfp) :=
    (L.gamma_lfp_isInductiveInvariant T)
      (T.concreteTrans.monotone (L.galoisConnection_alpha_gamma.monotone_u hle) hcti.1)
  have hα_le : OrderDual.toDual (L.alpha {st'}) ≤ (L.bestAbstractTrans T).lfp :=
    (L.galoisConnection_alpha_gamma {st'} (L.bestAbstractTrans T).lfp).mpr
      (Set.singleton_subset_iff.mpr hst'_lfp)
  have hstep_le : OrderDual.toDual (F ∩ L.alpha {st'}) ≤ (L.bestAbstractTrans T).lfp :=
    Set.subset_inter hle hα_le
  have hlt : OrderDual.toDual F < OrderDual.toDual (F ∩ L.alpha {st'}) := by
    refine lt_of_le_of_ne Set.inter_subset_left fun heq => hcti.2 ?_
    intro φ hφ
    have hF : F = F ∩ L.alpha {st'} := congrArg OrderDual.ofDual heq
    have hφ' : φ ∈ F ∩ L.alpha {st'} := hF ▸ hφ
    exact (L.mem_alpha.mp hφ'.2) st' rfl
  exact ⟨hstep_le, hlt⟩

/-- Termination soundness (`main.tex:1015-1017`): if `F ⊑_A lfp T^♯` and `F` has no CTI, then
`F = lfp T^♯`. -/
theorem symbolicAbstraction_eq_lfp_of_no_cti {bv : Finset V} (L : BoundedLang Sig V bv)
    (T : TransitionSystem.{u, v, w, s} Sig V) {F : Set L.Form}
    (hle : OrderDual.toDual F ≤ (L.bestAbstractTrans T).lfp)
    (hno : ∀ st', ¬ L.IsCTI T F st') :
    OrderDual.toDual F = (L.bestAbstractTrans T).lfp := by
  have hpost : L.bestAbstractTrans T (OrderDual.toDual F) ≤ OrderDual.toDual F := by
    by_contra hnot
    obtain ⟨st', hcti⟩ := (L.exists_cti_iff_not_postfixpoint T F).mpr hnot
    exact hno st' hcti
  exact le_antisymm hle (OrderHom.lfp_le _ hpost)

end BoundedLang

/-! ### Examples 1 and 2 (`ex:bounded-lang`, `main.tex:451-454, 599-607, 812-826`) -/

private lemma permFormula_unaryPredAtom {V : Type*} (π : Equiv.Perm V) (v : V) :
    permFormula π (unaryPredAtom v) = unaryPredAtom (π v) :=
  permFormula_formula₁ π unaryPredRel v

private lemma permFormula_not {Sig : FirstOrder.Language.{u, v}} {V : Type w}
    (π : Equiv.Perm V) (φ : Sig.Formula V) :
    permFormula π φ.not = (permFormula π φ).not := by
  rfl

/-- Atomic formula `p(x)` over `V = Fin 2` (`0` represents `x`, `1` represents `y`). -/
@[reducible, expose] def exPX : unaryPredSig.Formula (Fin 2) := unaryPredAtom (0 : Fin 2)

/-- Atomic formula `p(y)` over `V = Fin 2`. -/
@[reducible, expose] def exPY : unaryPredSig.Formula (Fin 2) := unaryPredAtom (1 : Fin 2)

/-- Base literal set `A = {p(x), ¬p(x), p(y), ¬p(y)}` of Example 1 (`ex:bounded-lang`). -/
@[expose] def exBaseSet : Set (unaryPredSig.Formula (Fin 2)) :=
  {exPX, exPX.not, exPY, exPY.not}

lemma exBaseSet_finite : exBaseSet.Finite :=
  (((Set.finite_singleton exPY.not).insert exPY).insert exPX.not).insert exPX

lemma exBaseSet_perm_closed :
    ∀ φ ∈ exBaseSet, ∀ π : Equiv.Perm (Fin 2), permFormula π φ ∈ exBaseSet := by
  intro φ hφ π
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  have hcase : ∀ v : Fin 2, unaryPredAtom (π v) = exPX ∨ unaryPredAtom (π v) = exPY := by
    intro v
    rcases hfin2 (π v) with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hφ with rfl | rfl | rfl | rfl
  · rw [permFormula_unaryPredAtom]
    rcases hcase 0 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · rw [permFormula_not, permFormula_unaryPredAtom]
    rcases hcase 0 with h | h
    · exact Or.inr (Or.inl (congrArg FirstOrder.Language.BoundedFormula.not h))
    · exact Or.inr (Or.inr (Or.inr (congrArg FirstOrder.Language.BoundedFormula.not h)))
  · rw [permFormula_unaryPredAtom]
    rcases hcase 1 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · rw [permFormula_not, permFormula_unaryPredAtom]
    rcases hcase 1 with h | h
    · exact Or.inr (Or.inl (congrArg FirstOrder.Language.BoundedFormula.not h))
    · exact Or.inr (Or.inr (Or.inr (congrArg FirstOrder.Language.BoundedFormula.not h)))

/-- Base language `L_A` of Example 1. -/
@[reducible, expose] def exBaseLang : BoundedLang unaryPredSig (Fin 2) ∅ :=
  BoundedLang.base exBaseSet exBaseSet_finite exBaseSet_perm_closed

/-- Homogeneous disjunction language `∨_2[L_A]` of Example 1. -/
@[reducible, expose] def exOrLang : BoundedLang unaryPredSig (Fin 2) ∅ :=
  exBaseLang.orK 2

/-- Bounded language `L = ∀{x,y}[∨_2[L_A]]` of Examples 1 and 2 (`main.tex:452`). -/
@[reducible, expose] def exLang : BoundedLang unaryPredSig (Fin 2) (Finset.univ ∪ ∅) :=
  exOrLang.forallQ Finset.univ (Finset.disjoint_empty_right _)

/-- Helper `unaryPredSig`-structure on `Fin 2` interpreting the unary predicate `p` as `P`. -/
@[instance_reducible, expose] def mkUnaryStruct (P : Fin 2 → Prop) :
    unaryPredSig.Structure (Fin 2) where
  funMap := fun f => Empty.elim f
  RelMap := fun {n} R v =>
    match n, R with
    | 1, _ => P (v 0)
    | 0, r => Empty.elim r
    | _ + 2, r => Empty.elim r

private lemma ex_distinct_formulas :
    exPX ≠ ⊥ ∧ exPX.not ≠ ⊥ ∧ exPY ≠ ⊥ ∧ exPY.not ≠ ⊥ ∧
    exPX ≠ exPX.not ∧ exPX ≠ exPY ∧ exPX ≠ exPY.not ∧
    exPX.not ≠ exPY ∧ exPX.not ≠ exPY.not ∧ exPY ≠ exPY.not := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    let _ := mkUnaryStruct (fun _ => True)
    have h1 : exPX.Realize id := (realize_unaryPredAtom id 0).mpr trivial
    rw [h] at h1; exact h1
  · intro h
    let _ := mkUnaryStruct (fun _ => False)
    have h1 : exPX.not.Realize id := by
      rw [FirstOrder.Language.Formula.realize_not, realize_unaryPredAtom]; exact id
    rw [h] at h1; exact h1
  · intro h
    let _ := mkUnaryStruct (fun _ => True)
    have h1 : exPY.Realize id := (realize_unaryPredAtom id 1).mpr trivial
    rw [h] at h1; exact h1
  · intro h
    let _ := mkUnaryStruct (fun _ => False)
    have h1 : exPY.not.Realize id := by
      rw [FirstOrder.Language.Formula.realize_not, realize_unaryPredAtom]; exact id
    rw [h] at h1; exact h1
  · intro h
    let _ := mkUnaryStruct (fun _ => True)
    have h1 : exPX.Realize id := (realize_unaryPredAtom id 0).mpr trivial
    have h2 : exPX.not.Realize id := h ▸ h1
    exact h2 h1
  · intro h
    let _ := mkUnaryStruct (fun u => u = 0)
    have h1 : exPX.Realize id := (realize_unaryPredAtom id 0).mpr rfl
    have h2 : exPY.Realize id := h ▸ h1
    have h10 : (1 : Fin 2) = 0 := (realize_unaryPredAtom id 1).mp h2
    exact Fin.zero_ne_one h10.symm
  · intro h
    let _ := mkUnaryStruct (fun _ => True)
    have h1 : exPX.Realize id := (realize_unaryPredAtom id 0).mpr trivial
    have h2 : exPY.not.Realize id := h ▸ h1
    exact h2 ((realize_unaryPredAtom id 1).mpr trivial)
  · intro h
    let _ := mkUnaryStruct (fun _ => False)
    have h1 : exPX.not.Realize id := by
      rw [FirstOrder.Language.Formula.realize_not, realize_unaryPredAtom]; exact id
    have h2 : exPY.Realize id := h ▸ h1
    exact (realize_unaryPredAtom id 1).mp h2
  · intro h
    let _ := mkUnaryStruct (fun u => u = 1)
    have h1 : exPX.not.Realize id := by
      rw [FirstOrder.Language.Formula.realize_not, realize_unaryPredAtom]
      exact Fin.zero_ne_one
    have h2 : exPY.not.Realize id := h ▸ h1
    exact h2 ((realize_unaryPredAtom id 1).mpr rfl)
  · intro h
    let _ := mkUnaryStruct (fun _ => True)
    have h1 : exPY.Realize id := (realize_unaryPredAtom id 1).mpr trivial
    have h2 : exPY.not.Realize id := h ▸ h1
    exact h2 h1

private noncomputable def exRank (f : BaseForm unaryPredSig (Fin 2) exBaseSet) : Fin 5 :=
  let _ := Classical.propDecidable (f.val = ⊥)
  let _ := Classical.propDecidable (f.val = exPX)
  let _ := Classical.propDecidable (f.val = exPX.not)
  let _ := Classical.propDecidable (f.val = exPY)
  if f.val = ⊥ then 0
  else if f.val = exPX then 1
  else if f.val = exPX.not then 2
  else if f.val = exPY then 3
  else 4

private lemma exRank_injective : Function.Injective exRank := by
  intro a b hab
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := ex_distinct_formulas
  have hcases : ∀ x : BaseForm unaryPredSig (Fin 2) exBaseSet,
      x.val = ⊥ ∨ x.val = exPX ∨ x.val = exPX.not ∨ x.val = exPY ∨ x.val = exPY.not := by
    intro x
    rcases x.mem with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  apply BaseForm.ext
  rcases hcases a with ha | ha | ha | ha | ha <;>
    rcases hcases b with hb | hb | hb | hb | hb <;>
    simp [exRank, ha, hb, h1, h2, h3, h4,
      h5.symm, h6.symm, h7.symm, h8.symm, h9.symm, h10.symm] at hab ⊢

/-- Total base order `⊥ < p(x) < ¬p(x) < p(y) < ¬p(y)` (`main.tex:600`). -/
noncomputable def exBaseOrder : exLang.BaseOrder :=
  { lin := liftLinearOrder inferInstance exRank exRank_injective
    bot_le := fun f =>
      liftLinearOrder_le_of_le inferInstance exRank exRank_injective (by simp [exRank]) }

/-- Base formula `p(x) ∈ L_A`. -/
@[expose] def exBpx : exBaseLang.Form := ⟨exPX, Or.inr (Or.inl rfl)⟩

/-- Base formula `p(y) ∈ L_A`. -/
@[expose] def exBpy : exBaseLang.Form := ⟨exPY, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

/-- Quantified formula `∀{x,y}. ∨⟨p(x)⟩ ∈ L` (`main.tex:453, 602`). -/
@[expose] def exForallPx : exLang.Form := ⟨⟨[exBpx], by decide⟩⟩

/-- Quantified formula `∀{x,y}. ∨⟨p(y)⟩ ∈ L` (`main.tex:603`). -/
@[expose] def exForallPy : exLang.Form := ⟨⟨[exBpy], by decide⟩⟩

/-- Concrete state `s = ((U, I), μ)` of Example 2 (`main.tex:813`): `U = {a, b}` (`Fin 2`),
`p^I = {a, b}` (identically true). -/
@[expose] def exState : FOState.{0, 0, 0, 0} unaryPredSig (Fin 2) where
  Univ := Fin 2
  fintypeUniv := inferInstance
  nonemptyUniv := ⟨0⟩
  instStruct := mkUnaryStruct (fun _ => True)
  asgn := fun _ => 0

/-- Example 1 (`main.tex:599-606`): `p(x) ⋢ p(y)` in the base language `L_A`. -/
theorem ex_not_subsumes_px_py : ¬ exBaseLang.Subsumes exBpx exBpy := by
  obtain ⟨h1, _, _, _, _, h6, _, _, _, _⟩ := ex_distinct_formulas
  rintro (hbot | heq)
  · exact h1 hbot
  · exact h6 (congrArg BaseForm.val heq)

/-- Example 1 (`main.tex:601-603`): `∀{x,y}. ∨⟨p(x)⟩` and `∀{x,y}. ∨⟨p(y)⟩` are subsumption-
equivalent via swapping `x` and `y`. -/
theorem ex_subsumesEquiv_forall_px_py : exLang.SubsumesEquiv exForallPx exForallPy := by
  let sw : Equiv.Perm (Finset.univ : Finset (Fin 2)) :=
    Equiv.swap ⟨0, Finset.mem_univ _⟩ ⟨1, Finset.mem_univ _⟩
  have hsw0 : extendPerm Finset.univ sw 0 = 1 := by
    rw [extendPerm_apply_mem sw (Finset.mem_univ 0)]
    simp [sw]
  have hsw1 : extendPerm Finset.univ sw 1 = 0 := by
    rw [extendPerm_apply_mem sw (Finset.mem_univ 1)]
    simp [sw]
  constructor
  · refine ⟨sw, id, Function.injective_id, fun i => ?_⟩
    fin_cases i
    right
    apply BaseForm.ext
    change exPX = permFormula (extendPerm Finset.univ sw) exPY
    rw [permFormula_unaryPredAtom, hsw1]
  · refine ⟨sw, id, Function.injective_id, fun i => ?_⟩
    fin_cases i
    right
    apply BaseForm.ext
    change exPY = permFormula (extendPerm Finset.univ sw) exPX
    rw [permFormula_unaryPredAtom, hsw0]

private lemma ex_isCanon_forallPx : exLang.IsCanon exBaseOrder exForallPx := by
  have hcan_px : exOrLang.IsCanon exBaseOrder exForallPx.body := by
    rw [exBaseLang.isCanon_orK_iff exBaseOrder exForallPx.body]
    exact ⟨fun _ _ => BoundedLang.canon_base exBaseOrder _, List.pairwise_singleton _ _⟩
  have hcan_py : exOrLang.IsCanon exBaseOrder exForallPy.body := by
    rw [exBaseLang.isCanon_orK_iff exBaseOrder exForallPy.body]
    exact ⟨fun _ _ => BoundedLang.canon_base exBaseOrder _, List.pairwise_singleton _ _⟩
  have hlt : exBaseLang.TotalLT exBaseOrder exBpx exBpy := by
    obtain ⟨h1, _, h3, _, _, h6, _, h8, _, _⟩ := ex_distinct_formulas
    rw [BoundedLang.totalLT_base_iff]
    let _ := exBaseOrder.lin
    refine lt_of_le_of_ne
      (liftLinearOrder_le_of_le inferInstance exRank exRank_injective ?_) (fun h =>
        h6 (congrArg BaseForm.val h))
    simp [exRank, exBpx, exBpy, h1, h3, h6.symm, h8.symm]
  rw [exOrLang.isCanon_forallQ_iff exBaseOrder (Finset.disjoint_empty_right _) exForallPx]
  refine ⟨hcan_px, fun π => ?_⟩
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  rcases hfin2 (extendPerm Finset.univ π 0) with h0 | h1
  · have heq :
        exOrLang.permAct (extendPerm Finset.univ π)
          (extendPerm_fixes_of_disjoint (Finset.disjoint_empty_right _) π) exForallPx.body =
          exForallPx.body := by
      apply OrKForm.ext
      change [⟨permFormula (extendPerm Finset.univ π) exPX, _⟩] = [exBpx]
      congr 1; apply BaseForm.ext
      change permFormula (extendPerm Finset.univ π) exPX = exPX
      rw [permFormula_unaryPredAtom, h0]
    rw [heq, hcan_px]
    exact (exOrLang.totalLinearOrder exBaseOrder).le_refl _
  · have heq :
        exOrLang.permAct (extendPerm Finset.univ π)
          (extendPerm_fixes_of_disjoint (Finset.disjoint_empty_right _) π) exForallPx.body =
          exForallPy.body := by
      apply OrKForm.ext
      change [⟨permFormula (extendPerm Finset.univ π) exPX, _⟩] = [exBpy]
      congr 1; apply BaseForm.ext
      change permFormula (extendPerm Finset.univ π) exPX = exPY
      rw [permFormula_unaryPredAtom, h1]
    rw [heq, hcan_py]
    rw [exBaseLang.totalLE_orK_iff exBaseOrder]
    exact (rlexLinearOrder_le_iff _ _ _).mpr (Or.inr (List.Lex.rel hlt))

/-- Example 1 (`main.tex:601-605`): under `⊥ < p(x) < ¬p(x) < p(y) < ¬p(y)`, canonicalization
maps `∀{x,y}. ∨⟨p(y)⟩` to `∀{x,y}. ∨⟨p(x)⟩`. -/
theorem ex_canon_forall_py :
    exLang.canon exBaseOrder exForallPy = exForallPx := by
  have heq := (exLang.canon_eq_iff_subsumesEquiv exBaseOrder exForallPy exForallPx).mp
    ex_subsumesEquiv_forall_px_py.symm
  rw [heq, ex_isCanon_forallPx]

/-- Example 2 (`main.tex:812-817`): weakening `⊥_L = ∀{x,y}. ∨ε` with state `s` where `U = Fin 2`
and `p^I = U` yields the canonical singleton `{∀{x,y}. ∨⟨p(x)⟩}`. -/
theorem ex_weaken_bot :
    exLang.weaken exBaseOrder exLang.bot exState = {exForallPx} := by
  rw [exLang.weaken_eq_minSubsumes_canon exBaseOrder exLang.bot exState]
  have hpx_sat : exLang.Realize exState exForallPx := by
    intro ν
    refine ⟨exBpx, List.mem_cons_self, ?_⟩
    let _ := (exState.update Finset.univ ν).instStruct
    exact (realize_unaryPredAtom _ 0).mpr trivial
  have hpx_sub_all : ∀ θ : exLang.Form,
      exLang.Realize exState θ → exLang.Subsumes exForallPx θ := by
    intro θ hθ
    obtain ⟨d, hd, hdsat⟩ := hθ (fun _ => (0 : Fin 2))
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hd
    have hd_pos : θ.body.disjuncts[idx] = exBpx ∨ θ.body.disjuncts[idx] = exBpy := by
      let _ := (exState.update Finset.univ (fun _ => (0 : Fin 2))).instStruct
      change θ.body.disjuncts[idx].val.Realize
        (exState.update Finset.univ (fun _ => (0 : Fin 2))).asgn at hdsat
      rcases θ.body.disjuncts[idx].mem with hbot | hpx | hnpx | hpy | hnpy
      · rw [hbot] at hdsat
        exact False.elim hdsat
      · exact Or.inl (BaseForm.ext hpx)
      · rw [hnpx] at hdsat
        exact False.elim (hdsat ((realize_unaryPredAtom _ 0).mpr trivial))
      · exact Or.inr (BaseForm.ext hpy)
      · rw [hnpy] at hdsat
        exact False.elim (hdsat ((realize_unaryPredAtom _ 1).mpr trivial))
    rcases hd_pos with hpx | hpy
    · refine ⟨1, ?_⟩
      rw [exOrLang.permAct_extendPerm_one (Finset.disjoint_empty_right _)]
      refine ⟨fun _ => ⟨idx, hidx⟩, fun a b _ => Fin.ext (by
          have ha := a.2; have hb := b.2; simp [exForallPx] at ha hb; omega), fun i => ?_⟩
      have hi : i.1 = 0 := by have h := i.2; simp [exForallPx] at h; omega
      change exBaseLang.Subsumes exForallPx.body.disjuncts[i.1] θ.body.disjuncts[idx]
      simp only [hi, exForallPx]
      change exBaseLang.Subsumes exBpx θ.body.disjuncts[idx]
      rw [hpx]
      exact exBaseLang.subsumes_refl _
    · have hpy_sub : exLang.Subsumes exForallPy θ := by
        refine ⟨1, ?_⟩
        rw [exOrLang.permAct_extendPerm_one (Finset.disjoint_empty_right _)]
        refine ⟨fun _ => ⟨idx, hidx⟩, fun a b _ => Fin.ext (by
            have ha := a.2; have hb := b.2; simp [exForallPy] at ha hb; omega), fun i => ?_⟩
        have hi : i.1 = 0 := by have h := i.2; simp [exForallPy] at h; omega
        change exBaseLang.Subsumes exForallPy.body.disjuncts[i.1] θ.body.disjuncts[idx]
        simp only [hi, exForallPy]
        change exBaseLang.Subsumes exBpy θ.body.disjuncts[idx]
        rw [hpy]
        exact exBaseLang.subsumes_refl _
      exact exLang.subsumes_trans ex_subsumesEquiv_forall_px_py.1 hpy_sub
  ext θ
  rw [exLang.mem_minSubsumes]
  constructor
  · rintro ⟨⟨hcan, _, hsat⟩, hmin⟩
    by_contra hne
    exact hmin exForallPx ⟨ex_isCanon_forallPx, exLang.bot_subsumes _, hpx_sat⟩
      (Ne.symm hne) (hpx_sub_all θ hsat)
  · intro h
    rw [Set.mem_singleton_iff.mp h]
    refine ⟨⟨ex_isCanon_forallPx, exLang.bot_subsumes _, hpx_sat⟩, fun ρ hρ hne hsub => ?_⟩
    exact hne (exLang.subsumes_antisymm_on_canon exBaseOrder hρ.1 ex_isCanon_forallPx
      hsub (hpx_sub_all ρ hρ.2.2))

/-- Joint non-vacuity witness exercising all composite constructors (`orBin`, `andBin`, `orK`,
`andOmega`, `existsQ`, `forallQ`, `existsForallQ`), valid `LSet` representations, and a nontrivial
transition system over `Fin 2`. -/
theorem joint_nonvacuity_all_constructors :
    ∃ (bv : Finset (Fin 2))
      (L : BoundedLang unaryPredSig (Fin 2) bv)
      (bo : L.BaseOrder)
      (S : L.LSet)
      (T : TransitionSystem.{0, 0, 0, 0} unaryPredSig (Fin 2)),
      L.IsCanon bo L.bot ∧
      L.lsetValid S ∧
      (L.lsetToSet S).Nonempty ∧
      exState ∈ T.init ∧
      T.IsInductiveInvariant (L.gamma (OrderDual.ofDual (L.bestAbstractTrans T).lfp)) := by
  let Lcore := (exBaseLang.orBin exBaseLang).andBin (exBaseLang.orK 2 |>.andOmega)
  let L := Lcore.existsForallQ Finset.univ (Finset.disjoint_empty_right _)
  let boBase : exBaseLang.BaseOrder := exBaseOrder
  let bo : L.BaseOrder := ((boBase, boBase), boBase)
  let S : L.LSet := L.lsetOfSet {L.bot}
  let T : TransitionSystem.{0, 0, 0, 0} unaryPredSig (Fin 2) :=
    { init := {exState}
      step := {(exState, exState)} }
  refine ⟨_, L, bo, S, T, L.canon_bot bo, L.lsetValid_lsetOfSet _, ?_, rfl,
    L.gamma_lfp_isInductiveInvariant T⟩
  rw [L.lsetToSet_lsetOfSet]
  exact Set.singleton_nonempty _

end Papers.arxiv_2405_10308
