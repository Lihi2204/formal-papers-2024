module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan M. Cleary, Joseph Winjum, Jordan Dood,
   Shunsuke Inenaga, "Revisiting the Folklore Algorithm for Random Access to Grammar-Compressed
   Strings", arXiv:2407.08190, https://arxiv.org/abs/2407.08190. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Languages.ChomskyNormalForm
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Computability.ContextFreeGrammar
import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Core Definitions for Straight-Line Programs and Grammar-Compressed Strings

This module formalizes the preliminaries from Section 2 (`main.tex:110-152`) of Cleary, Winjum,
Dood, and Inenaga (`arXiv:2407.08190`): 1-based string and substring notation, straight-line
programs (`SLP`), Chomsky normal form (`IsCNF`), RePair grammars (`IsRePair`), size,
derivation-tree height, bottom-up expansion-length computation, bridges to Mathlib's
`ContextFreeGrammar` and CslibFrontier's `Cslib.ChomskyNormalFormGrammar`, and linear-size
SLP-to-CNF conversion.

## Main definitions

* `Papers.arxiv_2407_08190.substring1`: 1-based substring extraction `T[p..q]`
  (`main.tex:120-121`).
* `Papers.arxiv_2407_08190.SLP`: acyclic non-empty straight-line program over an alphabet `α`.
* `Papers.arxiv_2407_08190.SLP.expand`, `SLP.text`, `SLP.expLen`, `SLP.size`, `SLP.height`:
  unique string expansion, lengths, grammar size, and derivation-tree height.
* `Papers.arxiv_2407_08190.SLP.IsCNF`, `SLP.IsRePair`, `SLP.IsNoUselessRules`,
  `SLP.IsNoUnaryNonterminal`, `SLP.IsLengthOrdered`: grammar classes and structural invariants.
* `Papers.arxiv_2407_08190.SLP.toCFG`, `SLP.toCNF`: canonical bridges to Mathlib and
  CslibFrontier.
* `Papers.arxiv_2407_08190.SLP.dpLengthsArray`: bottom-up `O(size(G))` length computation.

## Main results

* `Papers.arxiv_2407_08190.SLP.language_toCFG_eq_singleton`: every `SLP` is an admissible
  context-free grammar generating solely `{G.text}`.
* `Papers.arxiv_2407_08190.SLP.language_toCNF_eq_singleton`: CNF `SLP`s bridge faithfully to
  `Cslib.ChomskyNormalFormGrammar`.
* `Papers.arxiv_2407_08190.SLP.dpLengthsArray_getElem`: bottom-up length table matches `expLen`.
* `Papers.arxiv_2407_08190.SLP.exists_equiv_cnf`: every `SLP` has an equivalent CNF `SLP` of
  size at most `3 * G.size` (`main.tex:140`).
-/

public section

namespace Papers.arxiv_2407_08190

universe u

/-- 1-based substring `T[p..q]` for `1 ≤ p ≤ q ≤ |T|`, returning `[]` when `p > q` or `p = 0`
(`main.tex:120-121`). -/
@[expose] def substring1 {α : Type u} (T : List α) (p q : ℕ) : List α :=
  if p = 0 ∨ q < p then [] else (T.drop (p - 1)).take (q + 1 - p)

/-- When `p = 0`, `substring1 T 0 q` is empty (`main.tex:120`). -/
@[simp] theorem substring1_zero {α : Type u} (T : List α) (q : ℕ) :
    substring1 T 0 q = [] := by
  simp [substring1]

/-- When `p > q`, `substring1 T p q` is empty (`main.tex:121`). -/
@[simp] theorem substring1_of_gt {α : Type u} (T : List α) {p q : ℕ} (h : q < p) :
    substring1 T p q = [] := by
  simp [substring1, h]

/-- For `1 ≤ p ≤ q`, `substring1 T p q` equals `(T.drop (p - 1)).take (q + 1 - p)`. -/
theorem substring1_eq_take_drop {α : Type u} (T : List α) {p q : ℕ}
    (hp1 : 1 ≤ p) (hpq : p ≤ q) :
    substring1 T p q = (T.drop (p - 1)).take (q + 1 - p) := by
  have hp0 : p ≠ 0 := by omega
  have hlt : ¬ q < p := by omega
  simp [substring1, hp0, hlt]

/-- For `1 ≤ p ≤ |T|`, `substring1 T p p` is the singleton `[T[p - 1]]`. -/
theorem substring1_self {α : Type u} (T : List α) {p : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ T.length) :
    substring1 T p p = [T[p - 1]'(by omega)] := by
  have hp0 : p ≠ 0 := by omega
  have hlt : ¬ p < p := Nat.lt_irrefl p
  simp only [substring1, hp0, hlt, or_self, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [List.take_one_drop_eq_of_lt_length (by omega)]
  rfl

/-- The length of `substring1 T p q` when `1 ≤ p ≤ q ≤ |T|` is `q + 1 - p`. -/
theorem length_substring1 {α : Type u} (T : List α) {p q : ℕ}
    (hp1 : 1 ≤ p) (hpq : p ≤ q) (hqn : q ≤ T.length) :
    (substring1 T p q).length = q + 1 - p := by
  have hp0 : p ≠ 0 := by omega
  have hlt : ¬ q < p := by omega
  simp only [substring1, hp0, hlt, or_self, ↓reduceIte, List.length_take, List.length_drop]
  omega

/-- Indexing into `substring1 T p q` recovers `T[p - 1 + k]`. -/
theorem getElem_substring1 {α : Type u} (T : List α) {p q k : ℕ}
    (hp1 : 1 ≤ p) (hpq : p ≤ q) (hqn : q ≤ T.length)
    (hk : k < (substring1 T p q).length) :
    (substring1 T p q)[k]'hk = T[p - 1 + k]'(by
      rw [length_substring1 T hp1 hpq hqn] at hk; omega) := by
  have hp0 : p ≠ 0 := by omega
  have hlt : ¬ q < p := by omega
  simp only [substring1, hp0, hlt, or_self, ↓reduceIte, List.getElem_take, List.getElem_drop]

/-- A straight-line program (admissible grammar) `G = ⟨X, Σ, R, S⟩` with `numRules` non-terminals
indexed by `Fin numRules`, non-empty right-hand sides, and strict topological order `j < i`
(`main.tex:129-137`). -/
@[ext] structure SLP (α : Type u) where
  /-- Number of non-terminal rules `m`. -/
  numRules : ℕ
  /-- The start non-terminal `S ∈ Fin numRules`. -/
  start : Fin numRules
  /-- Right-hand side `expr_i` of each production `X_i → expr_i`. -/
  rhs : Fin numRules → List (Symbol α (Fin numRules))
  /-- Every right-hand side is non-empty (`expr_i ∈ (Σ ∪ {X_0, ..., X_{i-1}})⁺`). -/
  rhs_ne_nil : ∀ i : Fin numRules, rhs i ≠ []
  /-- Strict acyclicity: non-terminals on `rhs i` have strictly smaller index than `i`. -/
  acyclic : ∀ (i j : Fin numRules), Symbol.nonterminal j ∈ rhs i → j.val < i.val

namespace SLP

variable {α : Type u}

/-- Number of non-terminals is strictly positive because `start : Fin numRules` exists. -/
theorem numRules_pos (G : SLP α) : 0 < G.numRules :=
  Fin.pos G.start

/-- The unique string derived by non-terminal `i` (`main.tex:132`). -/
def expand (G : SLP α) (i : Fin G.numRules) : List α :=
  (G.rhs i).attach.flatMap fun ⟨s, hs⟩ ↦
    match s with
    | .terminal c => [c]
    | .nonterminal j =>
      have : j.val < i.val := G.acyclic i j hs
      G.expand j
termination_by i.val

/-- The unique string derived by a single grammar symbol (terminal or non-terminal). -/
@[expose] def expandSym (G : SLP α) : Symbol α (Fin G.numRules) → List α
  | .terminal c => [c]
  | .nonterminal j => G.expand j

/-- `expandSym` on a terminal returns the singleton string. -/
@[simp] theorem expandSym_terminal (G : SLP α) (c : α) :
    G.expandSym (.terminal c) = [c] := rfl

/-- `expandSym` on a non-terminal returns `G.expand j`. -/
@[simp] theorem expandSym_nonterminal (G : SLP α) (j : Fin G.numRules) :
    G.expandSym (.nonterminal j) = G.expand j := rfl

private theorem flatMap_attach_eq {β γ : Type*} (l : List β) (f : {x // x ∈ l} → List γ)
    (g : β → List γ) (h : ∀ x : {x // x ∈ l}, f x = g x.val) :
    l.attach.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    rw [h ⟨a, List.mem_cons_self⟩]
    congr 1
    exact ih (fun x ↦ f ⟨x.val, List.mem_cons_of_mem _ x.property⟩)
      (fun x ↦ h ⟨x.val, List.mem_cons_of_mem _ x.property⟩)

private theorem foldl_attach_eq {β γ : Type*} (l : List β) (init : γ)
    (f : γ → {x // x ∈ l} → γ) (g : γ → β → γ)
    (h : ∀ (a : γ) (x : {x // x ∈ l}), f a x = g a x.val) :
    l.attach.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.attach_cons, List.foldl_cons, List.foldl_map]
    rw [h init ⟨a, List.mem_cons_self⟩]
    exact ih (g init a) (fun acc x ↦ f acc ⟨x.val, List.mem_cons_of_mem _ x.property⟩)
      (fun acc x ↦ h acc ⟨x.val, List.mem_cons_of_mem _ x.property⟩)

/-- Unfolding equation for `G.expand i` without `List.attach`. -/
theorem expand_eq_flatMap (G : SLP α) (i : Fin G.numRules) :
    G.expand i = (G.rhs i).flatMap G.expandSym := by
  rw [expand]
  refine flatMap_attach_eq (G.rhs i) _ G.expandSym fun ⟨s, hs⟩ ↦ ?_
  cases s <;> rfl

/-- The uncompressed string `T` generated by the start rule `G.start`. -/
@[expose] def text (G : SLP α) : List α :=
  G.expand G.start

/-- `G.text` is the expansion of `G.start`. -/
theorem text_eq_expand_start (G : SLP α) : G.text = G.expand G.start := rfl

/-- The length `|expand i|` of the string derived by non-terminal `i`. -/
@[expose] def expLen (G : SLP α) (i : Fin G.numRules) : ℕ :=
  (G.expand i).length

/-- `G.expLen i` equals `(G.expand i).length`. -/
theorem expLen_eq_length_expand (G : SLP α) (i : Fin G.numRules) :
    G.expLen i = (G.expand i).length := rfl

/-- The expansion length of a single symbol (`1` for terminals, `expLen j` for non-terminals). -/
@[expose] def symLen (G : SLP α) (s : Symbol α (Fin G.numRules)) : ℕ :=
  (G.expandSym s).length

/-- Terminal symbols have expansion length `1`. -/
@[simp] theorem symLen_terminal (G : SLP α) (c : α) :
    G.symLen (.terminal c) = 1 := rfl

/-- Non-terminal symbols have expansion length `G.expLen j`. -/
@[simp] theorem symLen_nonterminal (G : SLP α) (j : Fin G.numRules) :
    G.symLen (.nonterminal j) = G.expLen j := rfl

/-- `expLen i` is the sum of `symLen` over `G.rhs i`. -/
theorem expLen_eq_sum_rhs (G : SLP α) (i : Fin G.numRules) :
    G.expLen i = ((G.rhs i).map G.symLen).sum := by
  rw [expLen, expand_eq_flatMap, List.length_flatMap]
  rfl

/-- Every non-terminal derives a non-empty string (`0 < G.expLen i`). -/
theorem expLen_pos (G : SLP α) (i : Fin G.numRules) : 0 < G.expLen i := by
  induction hn : i.val using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    subst hn
    rw [expLen_eq_sum_rhs]
    obtain ⟨s, rest, hr⟩ := List.exists_cons_of_ne_nil (G.rhs_ne_nil i)
    rw [hr, List.map_cons, List.sum_cons]
    have hs : 0 < G.symLen s := by
      cases s with
      | terminal c => simp
      | nonterminal j =>
        have hlt : j.val < i.val := G.acyclic i j (by rw [hr]; exact List.mem_cons_self)
        exact ih j.val hlt j rfl
    omega

/-- Every grammar symbol has strictly positive expansion length. -/
theorem symLen_pos (G : SLP α) (s : Symbol α (Fin G.numRules)) : 0 < G.symLen s := by
  cases s with
  | terminal c => simp
  | nonterminal j => exact G.expLen_pos j

/-- The uncompressed string `G.text` has strictly positive length. -/
theorem text_length_pos (G : SLP α) : 0 < G.text.length :=
  G.expLen_pos G.start

/-- Any symbol appearing in `G.rhs i` has expansion length at most `G.expLen i`. -/
theorem symLen_le_expLen_of_mem_rhs (G : SLP α) {i : Fin G.numRules}
    {s : Symbol α (Fin G.numRules)} (hs : s ∈ G.rhs i) :
    G.symLen s ≤ G.expLen i := by
  rw [expLen_eq_sum_rhs]
  exact List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hs)

/-- Any non-terminal appearing in `G.rhs i` has expansion length at most `G.expLen i`. -/
theorem expLen_le_of_mem_rhs (G : SLP α) {i j : Fin G.numRules}
    (hj : Symbol.nonterminal j ∈ G.rhs i) :
    G.expLen j ≤ G.expLen i :=
  G.symLen_le_expLen_of_mem_rhs hj

/-- If `G.rhs i` has length at least `2`, every symbol in `G.rhs i` has strictly smaller expansion
length than `G.expLen i`. -/
theorem symLen_lt_expLen_of_mem_rhs (G : SLP α) {i : Fin G.numRules}
    {s : Symbol α (Fin G.numRules)} (hs : s ∈ G.rhs i) (hlen : 2 ≤ (G.rhs i).length) :
    G.symLen s < G.expLen i := by
  rw [expLen_eq_sum_rhs]
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hs
  have hne : l₁ ≠ [] ∨ l₂ ≠ [] := by
    by_contra h
    push Not at h
    rcases h with ⟨rfl, rfl⟩
    simp [hsplit] at hlen
  rw [hsplit, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  have hother : 0 < (l₁.map G.symLen).sum + (l₂.map G.symLen).sum := by
    rcases hne with h1 | h2
    · obtain ⟨t, tl, rfl⟩ := List.exists_cons_of_ne_nil h1
      have ht := G.symLen_pos t
      simp only [List.map_cons, List.sum_cons]
      omega
    · obtain ⟨t, tl, rfl⟩ := List.exists_cons_of_ne_nil h2
      have ht := G.symLen_pos t
      simp only [List.map_cons, List.sum_cons]
      omega
  omega

/-- The size `size(G) = ∑ i, |expr_i|` of the grammar (`main.tex:131`). -/
@[expose] def size (G : SLP α) : ℕ :=
  ∑ i : Fin G.numRules, (G.rhs i).length

/-- `G.size` equals the sum of all production right-hand side lengths. -/
theorem size_eq_sum_rhs_length (G : SLP α) :
    G.size = ∑ i : Fin G.numRules, (G.rhs i).length := rfl

/-- Every `SLP` has size at least `G.numRules`. -/
theorem numRules_le_size (G : SLP α) : G.numRules ≤ G.size := by
  rw [size]
  calc
    G.numRules = ∑ _i : Fin G.numRules, 1 := by simp
    _ ≤ ∑ i : Fin G.numRules, (G.rhs i).length := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact List.length_pos_of_ne_nil (G.rhs_ne_nil i)

/-- Height of the derivation subtree rooted at non-terminal `i` (terminal rules have height `1`,
and internal rules have height `1 + max` of child heights; `main.tex:134`). -/
def heightOf (G : SLP α) (i : Fin G.numRules) : ℕ :=
  1 + (G.rhs i).attach.foldl (fun acc ⟨s, hs⟩ ↦
    match s with
    | .terminal _ => acc
    | .nonterminal j =>
      have : j.val < i.val := G.acyclic i j hs
      max acc (G.heightOf j)) 0
termination_by i.val

/-- Height of a single grammar symbol (`0` for terminals, `heightOf j` for non-terminals). -/
@[expose] def symHeight (G : SLP α) : Symbol α (Fin G.numRules) → ℕ
  | .terminal _ => 0
  | .nonterminal j => G.heightOf j

/-- Terminal symbols have height `0`. -/
@[simp] theorem symHeight_terminal (G : SLP α) (c : α) :
    G.symHeight (.terminal c) = 0 := rfl

/-- Non-terminal symbols have height `G.heightOf j`. -/
@[simp] theorem symHeight_nonterminal (G : SLP α) (j : Fin G.numRules) :
    G.symHeight (.nonterminal j) = G.heightOf j := rfl

private theorem foldl_max_init (l : List ℕ) (a : ℕ) :
    l.foldl max a = max a (l.foldl max 0) := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (max a x), ih (max 0 x)]
    omega

private theorem le_foldl_max_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) (a : ℕ) :
    x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · rw [foldl_max_init]
      exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact ih hmem _

private theorem foldl_max_le {l : List ℕ} {a b : ℕ} (ha : a ≤ b) (hl : ∀ x ∈ l, x ≤ b) :
    l.foldl max a ≤ b := by
  induction l generalizing a with
  | nil => exact ha
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact ih (max_le ha (hl y List.mem_cons_self)) (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))

/-- Unfolding equation for `heightOf` without `List.attach`. -/
theorem heightOf_eq (G : SLP α) (i : Fin G.numRules) :
    G.heightOf i = 1 + ((G.rhs i).map G.symHeight).foldl max 0 := by
  rw [heightOf]
  congr 1
  rw [List.foldl_map]
  refine foldl_attach_eq (G.rhs i) 0 _ (fun acc s ↦ max acc (G.symHeight s)) fun acc ⟨s, hs⟩ ↦ ?_
  cases s with
  | terminal c => simp [symHeight]
  | nonterminal j => rfl

/-- Every non-terminal has strictly positive derivation-tree height. -/
theorem heightOf_pos (G : SLP α) (i : Fin G.numRules) : 0 < G.heightOf i := by
  rw [heightOf_eq]
  omega

/-- Every non-terminal occurring in `G.rhs i` has strictly smaller derivation height than `i`. -/
theorem heightOf_lt_of_mem_rhs (G : SLP α) {i j : Fin G.numRules}
    (hj : Symbol.nonterminal j ∈ G.rhs i) :
    G.heightOf j < G.heightOf i := by
  rw [heightOf_eq G i]
  have hle : G.heightOf j ≤ ((G.rhs i).map G.symHeight).foldl max 0 :=
    le_foldl_max_of_mem (List.mem_map_of_mem (f := G.symHeight) hj) 0
  omega

/-- Height `h(G)` of the derivation tree of `G` (`main.tex:134`). -/
@[expose] def height (G : SLP α) : ℕ :=
  G.heightOf G.start

/-- Every `SLP` has strictly positive height. -/
theorem height_pos (G : SLP α) : 0 < G.height :=
  G.heightOf_pos G.start

/-- Height of a single-terminal rule `X_i → c` is `1`. -/
theorem heightOf_eq_one_of_terminal (G : SLP α) {i : Fin G.numRules} {c : α}
    (hr : G.rhs i = [.terminal c]) : G.heightOf i = 1 := by
  rw [heightOf_eq, hr]
  simp

/-- Height of a binary non-terminal rule `X_i → X_l X_r` is `1 + max (heightOf l) (heightOf r)`. -/
theorem heightOf_eq_of_binary (G : SLP α) {i l r : Fin G.numRules}
    (hr : G.rhs i = [.nonterminal l, .nonterminal r]) :
    G.heightOf i = 1 + max (G.heightOf l) (G.heightOf r) := by
  rw [heightOf_eq, hr]
  simp

/-- Direct dependency relation: `j` appears on the right-hand side of rule `i`. -/
@[expose] def DirectDep (G : SLP α) (i j : Fin G.numRules) : Prop :=
  Symbol.nonterminal j ∈ G.rhs i

/-- Characterization of `DirectDep`. -/
theorem directDep_iff (G : SLP α) (i j : Fin G.numRules) :
    G.DirectDep i j ↔ Symbol.nonterminal j ∈ G.rhs i := Iff.rfl

/-- Reachability of non-terminal `j` from non-terminal `i` in the derivation DAG. -/
@[expose] def Reachable (G : SLP α) : Fin G.numRules → Fin G.numRules → Prop :=
  Relation.ReflTransGen G.DirectDep

/-- Every non-terminal is reachable from the start symbol (`main.tex:133`, no useless rules). -/
def IsNoUselessRules (G : SLP α) : Prop :=
  ∀ j : Fin G.numRules, G.Reachable G.start j

/-- Characterization of `IsNoUselessRules`. -/
theorem isNoUselessRules_iff (G : SLP α) :
    G.IsNoUselessRules ↔ ∀ j : Fin G.numRules, G.Reachable G.start j :=
  Iff.rfl

/-- Reachability respects the topological index order `j.val ≤ i.val`. -/
theorem val_le_of_reachable (G : SLP α) {i j : Fin G.numRules} (h : G.Reachable i j) :
    j.val ≤ i.val := by
  induction h with
  | refl => exact le_refl _
  | tail _ hstep ih => exact le_trans (Nat.le_of_lt (G.acyclic _ _ hstep)) ih

/-- Reachability respects expansion lengths: `expLen j ≤ expLen i`. -/
theorem expLen_le_of_reachable (G : SLP α) {i j : Fin G.numRules} (h : G.Reachable i j) :
    G.expLen j ≤ G.expLen i := by
  induction h with
  | refl => exact le_refl _
  | tail _ hstep ih => exact le_trans (G.expLen_le_of_mem_rhs hstep) ih

/-- If `G` has no useless rules, every non-terminal index is `≤ G.start`, so `G.start` is last. -/
theorem start_val_eq_pred_of_noUseless (G : SLP α) (hnu : G.IsNoUselessRules) :
    G.start.val + 1 = G.numRules := by
  have hmax : ∀ j : Fin G.numRules, j.val ≤ G.start.val :=
    fun j ↦ G.val_le_of_reachable (hnu j)
  have hpos := G.numRules_pos
  have hlast : G.numRules - 1 ≤ G.start.val :=
    hmax ⟨G.numRules - 1, Nat.sub_lt hpos Nat.one_pos⟩
  have hlt := G.start.isLt
  omega

/-- If `G` has no useless rules, every non-terminal has expansion length at most `|G.text|`. -/
theorem expLen_le_text_length_of_noUseless (G : SLP α) (hnu : G.IsNoUselessRules)
    (j : Fin G.numRules) : G.expLen j ≤ G.text.length :=
  G.expLen_le_of_reachable (hnu j)

/-- A grammar has no unary non-terminal rules (`X_i → X_j`) when every production is either a
single terminal `X_i → c` or has right-hand side length at least `2`. -/
def IsNoUnaryNonterminal (G : SLP α) : Prop :=
  ∀ i : Fin G.numRules, (∃ c : α, G.rhs i = [.terminal c]) ∨ 2 ≤ (G.rhs i).length

/-- Characterization of `IsNoUnaryNonterminal`. -/
theorem isNoUnaryNonterminal_iff (G : SLP α) :
    G.IsNoUnaryNonterminal ↔
      ∀ i : Fin G.numRules, (∃ c : α, G.rhs i = [.terminal c]) ∨ 2 ≤ (G.rhs i).length :=
  Iff.rfl

/-- Without unary non-terminal rules, derivation height is bounded by expansion length. -/
theorem heightOf_le_expLen_of_noUnary (G : SLP α) (hnu : G.IsNoUnaryNonterminal)
    (i : Fin G.numRules) : G.heightOf i ≤ G.expLen i := by
  induction hn : i.val using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    subst hn
    rcases hnu i with ⟨c, hc⟩ | hlen
    · rw [G.heightOf_eq_one_of_terminal hc, expLen_eq_sum_rhs, hc]
      simp
    · rw [heightOf_eq]
      have hfold : ((G.rhs i).map G.symHeight).foldl max 0 ≤ G.expLen i - 1 := by
        refine foldl_max_le (Nat.zero_le _) ?_
        intro x hx
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
        cases s with
        | terminal _ => exact Nat.zero_le _
        | nonterminal j =>
          have hlt_idx : j.val < i.val := G.acyclic i j hs
          have hih := ih j.val hlt_idx j rfl
          have hlt_len : G.expLen j < G.expLen i := G.symLen_lt_expLen_of_mem_rhs hs hlen
          simp only [symHeight_nonterminal]
          omega
      have hpos := G.expLen_pos i
      omega

/-- Without unary non-terminal rules, the height of `G` is at most `|G.text|`. -/
theorem height_le_text_length_of_noUnary (G : SLP α) (hnu : G.IsNoUnaryNonterminal) :
    G.height ≤ G.text.length :=
  G.heightOf_le_expLen_of_noUnary hnu G.start

/-- Predicate asserting a production right-hand side is in Chomsky normal form: `c` or `X_l X_r`
(`main.tex:138`). -/
def IsCNFRhs {N : Type*} (rhs : List (Symbol α N)) : Prop :=
  (∃ c : α, rhs = [.terminal c]) ∨ (∃ l r : N, rhs = [.nonterminal l, .nonterminal r])

/-- Characterization of `IsCNFRhs`. -/
theorem isCNFRhs_iff {N : Type*} (rhs : List (Symbol α N)) :
    IsCNFRhs rhs ↔
      (∃ c : α, rhs = [.terminal c]) ∨ (∃ l r : N, rhs = [.nonterminal l, .nonterminal r]) :=
  Iff.rfl

/-- A CNF grammar (`G_CNF`): every rule (including `start`) has the form `X_i → c` or
`X_i → X_l X_r` (`main.tex:138`). -/
def IsCNF (G : SLP α) : Prop :=
  ∀ i : Fin G.numRules, IsCNFRhs (G.rhs i)

/-- Characterization of `IsCNF`. -/
theorem isCNF_iff (G : SLP α) :
    G.IsCNF ↔ ∀ i : Fin G.numRules,
      (∃ c : α, G.rhs i = [.terminal c]) ∨
      (∃ l r : Fin G.numRules, G.rhs i = [.nonterminal l, .nonterminal r]) :=
  Iff.rfl

/-- A RePair grammar (`G_RePair`): every non-start rule is in CNF, while the start rule may have
an arbitrary non-empty right-hand side (`main.tex:139`). -/
def IsRePair (G : SLP α) : Prop :=
  ∀ i : Fin G.numRules, i ≠ G.start → IsCNFRhs (G.rhs i)

/-- Characterization of `IsRePair`. -/
theorem isRePair_iff (G : SLP α) :
    G.IsRePair ↔ ∀ i : Fin G.numRules, i ≠ G.start →
      (∃ c : α, G.rhs i = [.terminal c]) ∨
      (∃ l r : Fin G.numRules, G.rhs i = [.nonterminal l, .nonterminal r]) :=
  Iff.rfl

/-- Every CNF grammar is a RePair grammar (`main.tex:138-139`). -/
theorem isRePair_of_isCNF {G : SLP α} (h : G.IsCNF) : G.IsRePair :=
  fun i _ ↦ h i

/-- Every CNF grammar has no unary non-terminal rules. -/
theorem isNoUnaryNonterminal_of_isCNF {G : SLP α} (h : G.IsCNF) : G.IsNoUnaryNonterminal := by
  intro i
  rcases h i with ⟨c, hc⟩ | ⟨l, r, hlr⟩
  · exact Or.inl ⟨c, hc⟩
  · exact Or.inr (by simp [hlr])

/-- Every CNF grammar has height at most `|G.text|`. -/
theorem height_le_text_length_of_isCNF {G : SLP α} (h : G.IsCNF) : G.height ≤ G.text.length :=
  G.height_le_text_length_of_noUnary (isNoUnaryNonterminal_of_isCNF h)

/-- A length-ordered SLP (`main.tex:491-492, 515`): non-terminals are sorted in non-decreasing
order of expansion length, with the start rule last. -/
def IsLengthOrdered (G : SLP α) : Prop :=
  Monotone G.expLen ∧ G.start.val + 1 = G.numRules

/-- Characterization of `IsLengthOrdered`. -/
theorem isLengthOrdered_iff (G : SLP α) :
    G.IsLengthOrdered ↔ Monotone G.expLen ∧ G.start.val + 1 = G.numRules :=
  Iff.rfl

/-! ### Bridge to Mathlib `ContextFreeGrammar` and Admissibility -/

/-- Canonical embedding of an `SLP` as a Mathlib `ContextFreeGrammar` (`main.tex:125, 129`). -/
@[expose] noncomputable def toCFG (G : SLP α) : ContextFreeGrammar α where
  NT := Fin G.numRules
  initial := G.start
  rules := @Finset.image (Fin G.numRules) (ContextFreeRule α (Fin G.numRules))
    (Classical.decEq _) (fun i ↦ ⟨i, G.rhs i⟩) Finset.univ

/-- Membership characterization for `G.toCFG.rules`. -/
theorem mem_toCFG_rules (G : SLP α) (r : ContextFreeRule α (Fin G.numRules)) :
    r ∈ G.toCFG.rules ↔ ∃ i : Fin G.numRules, r = ⟨i, G.rhs i⟩ := by
  change r ∈ @Finset.image (Fin G.numRules) (ContextFreeRule α (Fin G.numRules))
    (Classical.decEq _) (fun i ↦ ⟨i, G.rhs i⟩) Finset.univ ↔ _
  rw [@Finset.mem_image _ _ (Classical.decEq _)]
  constructor
  · rintro ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, Finset.mem_univ i, rfl⟩

/-- Every non-terminal `i` derives its expansion `G.expand i` in `G.toCFG`. -/
theorem derives_expand (G : SLP α) (i : Fin G.numRules) :
    G.toCFG.Derives [.nonterminal i] ((G.expand i).map .terminal) := by
  induction hn : i.val using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    subst hn
    have hstep : G.toCFG.Produces [.nonterminal i] (G.rhs i) :=
      (ContextFreeGrammar.produces_nonterminal_iff (g := G.toCFG)).mpr
        ⟨⟨i, G.rhs i⟩, (G.mem_toCFG_rules _).mpr ⟨i, rfl⟩, rfl, rfl⟩
    rw [G.expand_eq_flatMap]
    refine hstep.trans_derives ?_
    have hlist : ∀ u : List (Symbol α (Fin G.numRules)),
        (∀ j, Symbol.nonterminal j ∈ u → j.val < i.val) →
        G.toCFG.Derives u ((u.flatMap G.expandSym).map .terminal) := by
      intro u hu
      induction u with
      | nil => exact ContextFreeGrammar.Derives.refl []
      | cons s rest ihu =>
        simp only [List.flatMap_cons, List.map_append]
        have hs : G.toCFG.Derives [s] ((G.expandSym s).map .terminal) := by
          cases s with
          | terminal c => exact ContextFreeGrammar.Derives.refl [.terminal c]
          | nonterminal j =>
            exact ih j.val (hu j List.mem_cons_self) j rfl
        have hrest : G.toCFG.Derives rest ((rest.flatMap G.expandSym).map .terminal) :=
          ihu (fun j hj ↦ hu j (List.mem_cons_of_mem _ hj))
        exact ContextFreeGrammar.Derives.append (g := G.toCFG) (u := [s]) (v := rest) hs hrest
    exact hlist (G.rhs i) (fun j hj ↦ G.acyclic i j hj)

/-- Every terminal string derived by non-terminal `i` in `G.toCFG` equals `G.expand i`. -/
theorem eq_expand_of_derives (G : SLP α) (i : Fin G.numRules) (w : List α)
    (h : G.toCFG.Derives [.nonterminal i] (w.map .terminal)) :
    w = G.expand i := by
  induction hn : i.val using Nat.strong_induction_on generalizing i w with
  | _ n ih =>
    subst hn
    rcases (ContextFreeGrammar.derives_nonterminal_iff (g := G.toCFG)).mp h with
      heq | ⟨r, hr, hri, hd⟩
    · obtain ⟨a, -, ha⟩ := List.map_eq_singleton_iff.mp heq
      cases ha
    · obtain ⟨k, rfl⟩ := (G.mem_toCFG_rules r).mp hr
      dsimp at hri
      have hki : k = i := hri
      subst hki
      rw [G.expand_eq_flatMap]
      have hlist : ∀ (u : List (Symbol α (Fin G.numRules))) (v : List α),
          (∀ j, Symbol.nonterminal j ∈ u → j.val < k.val) →
          G.toCFG.Derives u (v.map .terminal) →
          v = u.flatMap G.expandSym := by
        intro u v hu hdu
        induction u generalizing v with
        | nil =>
          have hnil : v.map Symbol.terminal = ([] : List (Symbol α (Fin G.numRules))) :=
            (ContextFreeGrammar.derives_map_terminal_iff (g := G.toCFG) (w := [])).mp hdu
          exact List.map_eq_nil_iff.mp hnil
        | cons s rest ihu =>
          have hdu' : G.toCFG.Derives ([s] ++ rest) (v.map .terminal) := hdu
          obtain ⟨x, y, hx, hy, hxy⟩ := ContextFreeGrammar.Derives.append_split hdu'
          obtain ⟨vx, vy, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
          rw [List.flatMap_cons]
          congr 1
          · cases s with
            | terminal c =>
              have hterm : vx.map Symbol.terminal = ([c] : List α).map Symbol.terminal :=
                (ContextFreeGrammar.derives_map_terminal_iff (g := G.toCFG) (w := [c])).mp hx
              exact List.map_injective_iff.mpr (fun _ _ ↦ Symbol.terminal.inj) hterm
            | nonterminal j =>
              exact ih j.val (hu j List.mem_cons_self) j vx hx rfl
          · exact ihu vy (fun j hj ↦ hu j (List.mem_cons_of_mem _ hj)) hy
      exact hlist (G.rhs k) w (fun j hj ↦ G.acyclic k j hj) hd

/-- Admissibility theorem (`main.tex:125, 132`): the language generated by `G.toCFG` consists
solely of the unique string `G.text`. -/
theorem language_toCFG_eq_singleton (G : SLP α) :
    G.toCFG.language = {G.text} := by
  ext w
  simp only [ContextFreeGrammar.mem_language_iff]
  exact ⟨G.eq_expand_of_derives G.start w, fun hw ↦ hw ▸ G.derives_expand G.start⟩

/-! ### Bridge to `Cslib.ChomskyNormalFormGrammar` -/

/-- Convert a CNF production right-hand side to a `Cslib.ChomskyNormalFormRule`. -/
private noncomputable def cnfRuleOf (G : SLP α) (hcnf : G.IsCNF) (i : Fin G.numRules) :
    Cslib.ChomskyNormalFormRule α (Fin G.numRules) := by
  classical
  exact if hc : ∃ c : α, G.rhs i = [.terminal c] then
    .leaf i hc.choose
  else
    have hbin : ∃ l r : Fin G.numRules, G.rhs i = [.nonterminal l, .nonterminal r] :=
      (hcnf i).resolve_left hc
    .node i hbin.choose hbin.choose_spec.choose

private theorem toContextFreeRule_cnfRuleOf (G : SLP α) (hcnf : G.IsCNF) (i : Fin G.numRules) :
    (G.cnfRuleOf hcnf i).toContextFreeRule = ⟨i, G.rhs i⟩ := by
  classical
  unfold cnfRuleOf
  split_ifs with hc
  · change ContextFreeRule.mk i [.terminal hc.choose] = ⟨i, G.rhs i⟩
    congr 1
    exact hc.choose_spec.symm
  · have hbin : ∃ l r : Fin G.numRules, G.rhs i = [.nonterminal l, .nonterminal r] :=
      (hcnf i).resolve_left hc
    change ContextFreeRule.mk i [.nonterminal hbin.choose, .nonterminal hbin.choose_spec.choose] =
      ⟨i, G.rhs i⟩
    congr 1
    exact hbin.choose_spec.choose_spec.symm

/-- Canonical embedding of a CNF `SLP` into `Cslib.ChomskyNormalFormGrammar` (`main.tex:138`). -/
noncomputable def toCNF (G : SLP α) (hcnf : G.IsCNF) :
    Cslib.ChomskyNormalFormGrammar α where
  NT := Fin G.numRules
  initial := G.start
  rules := (List.finRange G.numRules).map (G.cnfRuleOf hcnf)
  nilRule := false
  initial_notMem_output := by simp

/-- The underlying `ContextFreeGrammar` of `G.toCNF hcnf` agrees with `G.toCFG`. -/
theorem toCNF_toCFG_eq (G : SLP α) (hcnf : G.IsCNF) :
    (G.toCNF hcnf).toCFG = G.toCFG := by
  classical
  have hrules : (G.toCNF hcnf).toCFG.rules = G.toCFG.rules := by
    ext r
    change r ∈ (G.toCNF hcnf).toCFG.rules ↔ r ∈ G.toCFG.rules
    rw [(G.toCNF hcnf).mem_toCFG_rules]
    have hmemG : r ∈ G.toCFG.rules ↔ ∃ i : Fin G.numRules, r = ⟨i, G.rhs i⟩ :=
      G.mem_toCFG_rules r
    rw [hmemG]
    change (∃ r' ∈ (List.finRange G.numRules).map (G.cnfRuleOf hcnf),
        r'.toContextFreeRule = r) ∨ (false = true ∧ r = ⟨G.start, []⟩) ↔ _
    simp only [Bool.false_eq_true, false_and, or_false, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, G.toContextFreeRule_cnfRuleOf hcnf i⟩
    · rintro ⟨i, rfl⟩
      exact ⟨G.cnfRuleOf hcnf i, ⟨i, rfl⟩, G.toContextFreeRule_cnfRuleOf hcnf i⟩
  change ContextFreeGrammar.mk (Fin G.numRules) G.start (G.toCNF hcnf).toCFG.rules =
    ContextFreeGrammar.mk (Fin G.numRules) G.start G.toCFG.rules
  rw [hrules]

/-- A CNF `SLP` embedded as `Cslib.ChomskyNormalFormGrammar` generates the singleton `{G.text}`. -/
theorem language_toCNF_eq_singleton (G : SLP α) (hcnf : G.IsCNF) :
    (G.toCNF hcnf).toCFG.language = {G.text} := by
  rw [G.toCNF_toCFG_eq hcnf]
  exact G.language_toCFG_eq_singleton

/-! ### Bottom-Up Length Computation (`main.tex:89, 471`) -/

/-- One bottom-up DP step computing the expansion length of rule `i` from previously computed
entries in `acc`. -/
@[expose] def dpLengthsStep (G : SLP α) (acc : Array ℕ) (i : Fin G.numRules) : ℕ :=
  (G.rhs i).foldl (fun s sym ↦
    s + match sym with
      | .terminal _ => 1
      | .nonterminal j => acc.getD j.val 0) 0

/-- Bottom-up length lookup table `A` storing the expansion length of each non-terminal
(`main.tex:89, 471`). -/
def dpLengthsArray (G : SLP α) : Array ℕ :=
  (List.finRange G.numRules).foldl (fun acc i ↦ acc.push (G.dpLengthsStep acc i)) #[]

private theorem foldl_add_init {β : Type*} (l : List β) (f : β → ℕ) (a : ℕ) :
    l.foldl (fun s x ↦ s + f x) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (a + f x)]
    omega

private theorem dpLengthsArray_prefix (G : SLP α) (k : ℕ) (hk : k ≤ G.numRules) :
    ∃ hsz : (((List.finRange G.numRules).take k).foldl
        (fun acc i ↦ acc.push (G.dpLengthsStep acc i)) #[]).size = k,
      ∀ (j : ℕ) (hj : j < k),
        (((List.finRange G.numRules).take k).foldl
          (fun acc i ↦ acc.push (G.dpLengthsStep acc i)) #[])[j]'(hsz.symm ▸ hj) =
          G.expLen ⟨j, by omega⟩ := by
  induction k with
  | zero =>
    exact ⟨rfl, fun j hj ↦ by omega⟩
  | succ k ih =>
    have hkle : k ≤ G.numRules := by omega
    obtain ⟨hsz, hget⟩ := ih hkle
    set prev := ((List.finRange G.numRules).take k).foldl
      (fun acc i ↦ acc.push (G.dpLengthsStep acc i)) #[]
    have htake : (List.finRange G.numRules).take (k + 1) =
        (List.finRange G.numRules).take k ++ [⟨k, by omega⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    have hfold : ((List.finRange G.numRules).take (k + 1)).foldl
        (fun acc i ↦ acc.push (G.dpLengthsStep acc i)) #[] =
        prev.push (G.dpLengthsStep prev ⟨k, by omega⟩) := by
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hstep : G.dpLengthsStep prev ⟨k, by omega⟩ = G.expLen ⟨k, by omega⟩ := by
      rw [dpLengthsStep, foldl_add_init, Nat.zero_add, expLen_eq_sum_rhs]
      congr 1
      refine List.map_congr_left fun sym hsym ↦ ?_
      cases sym with
      | terminal c => rfl
      | nonterminal j =>
        have hjlt : j.val < k := G.acyclic ⟨k, by omega⟩ j hsym
        simp only [Array.getD, hsz, hjlt, ↓reduceDIte, symLen_nonterminal]
        exact hget j.val hjlt
    have hsz' : (prev.push (G.dpLengthsStep prev ⟨k, by omega⟩)).size = k + 1 := by
      rw [Array.size_push, hsz]
    refine ⟨by rw [hfold]; exact hsz', fun j hj ↦ ?_⟩
    simp only [hfold]
    by_cases hjk : j < k
    · rw [Array.getElem_push_lt (by omega)]
      exact hget j hjk
    · have hjeq : j = k := by omega
      subst hjeq
      have hidx : prev.size = j := hsz
      simp [Array.getElem_push, hidx, hstep]

/-- The bottom-up length table has size `G.numRules`. -/
theorem size_dpLengthsArray (G : SLP α) : G.dpLengthsArray.size = G.numRules := by
  obtain ⟨hsz, _⟩ := G.dpLengthsArray_prefix G.numRules (le_refl _)
  rw [List.take_of_length_le (by simp)] at hsz
  exact hsz

/-- Every entry `A[i]` computed by `dpLengthsArray` equals `G.expLen i` (`main.tex:89, 471`). -/
theorem dpLengthsArray_getElem (G : SLP α) (i : Fin G.numRules) :
    G.dpLengthsArray[i.val]'(by rw [G.size_dpLengthsArray]; exact i.isLt) = G.expLen i := by
  obtain ⟨hsz, hget⟩ := G.dpLengthsArray_prefix G.numRules (le_refl _)
  have htake : (List.finRange G.numRules).take G.numRules = List.finRange G.numRules :=
    List.take_of_length_le (by simp)
  simpa only [dpLengthsArray, htake] using hget i.val i.isLt

private theorem sum_map_finRange {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, List.sum_cons, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih (f ∘ Fin.succ))

/-- The total number of per-symbol additions in `dpLengthsArray` equals `G.size`
(`O(size(G))` preprocessing time, `main.tex:89`). -/
theorem dpLengths_additions_eq_size (G : SLP α) :
    ((List.finRange G.numRules).map fun i ↦ (G.rhs i).length).sum = G.size := by
  rw [size, sum_map_finRange]

/-! ### Linear-Size SLP-to-CNF Conversion (`main.tex:140`, Lohrey 2012) -/

/-- Incremental builder state for CNF rules: a list of acyclic CNF rules. -/
private structure CNFBuilder (α : Type u) where
  rules : List (List (Symbol α ℕ))
  isCNF : ∀ i (hi : i < rules.length),
    (∃ c : α, rules[i] = [.terminal c]) ∨
    (∃ l r : ℕ, l < i ∧ r < i ∧ rules[i] = [.nonterminal l, .nonterminal r])

private def CNFBuilder.addLeaf (B : CNFBuilder α) (c : α) : CNFBuilder α where
  rules := B.rules ++ [[.terminal c]]
  isCNF := by
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < B.rules.length
    · rw [List.getElem_append_left hlt]
      exact B.isCNF i hlt
    · have heq : i = B.rules.length := by omega
      subst heq
      rw [List.getElem_append_right (le_refl _)]
      exact Or.inl ⟨c, by simp⟩

private def CNFBuilder.addNode (B : CNFBuilder α) {l r : ℕ}
    (hl : l < B.rules.length) (hr : r < B.rules.length) : CNFBuilder α where
  rules := B.rules ++ [[.nonterminal l, .nonterminal r]]
  isCNF := by
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < B.rules.length
    · rw [List.getElem_append_left hlt]
      exact B.isCNF i hlt
    · have heq : i = B.rules.length := by omega
      subst heq
      rw [List.getElem_append_right (le_refl _)]
      exact Or.inr ⟨l, r, hl, hr, by simp⟩

private def CNFBuilder.eval (B : CNFBuilder α) (i : ℕ) : List α :=
  match B.rules[i]? with
  | some [.terminal c] => [c]
  | some [.nonterminal l, .nonterminal r] =>
    if l < i ∧ r < i then B.eval l ++ B.eval r else []
  | _ => []
termination_by i

private theorem CNFBuilder.eval_addLeaf_lt (B : CNFBuilder α) (c : α) (i : ℕ)
    (hi : i < B.rules.length) :
    (B.addLeaf c).eval i = B.eval i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    unfold eval
    have hget : (B.addLeaf c).rules[i]? = some (B.rules[i]'hi) := by
      simp [addLeaf, List.getElem?_append_left hi, hi]
    have hgetB : B.rules[i]? = some (B.rules[i]'hi) := List.getElem?_eq_getElem hi
    rw [hget, hgetB]
    rcases B.isCNF i hi with ⟨a, ha⟩ | ⟨l, r, hl, hr, hlr⟩
    · simp [ha]
    · simp only [hlr, hl, hr, and_self, ↓reduceIte]
      rw [ih l hl (by omega), ih r hr (by omega)]

private theorem CNFBuilder.eval_addLeaf_last (B : CNFBuilder α) (c : α) :
    (B.addLeaf c).eval B.rules.length = [c] := by
  unfold eval
  have hget : (B.addLeaf c).rules[B.rules.length]? = some [.terminal c] := by
    simp [addLeaf]
  rw [hget]

private theorem CNFBuilder.eval_addNode_lt (B : CNFBuilder α) {l r : ℕ}
    (hl : l < B.rules.length) (hr : r < B.rules.length) (i : ℕ) (hi : i < B.rules.length) :
    (B.addNode hl hr).eval i = B.eval i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    unfold eval
    have hget : (B.addNode hl hr).rules[i]? = some (B.rules[i]'hi) := by
      simp [addNode, List.getElem?_append_left hi, hi]
    have hgetB : B.rules[i]? = some (B.rules[i]'hi) := List.getElem?_eq_getElem hi
    rw [hget, hgetB]
    rcases B.isCNF i hi with ⟨a, ha⟩ | ⟨l', r', hl', hr', hlr'⟩
    · simp [ha]
    · simp only [hlr', hl', hr', and_self, ↓reduceIte]
      rw [ih l' hl' (by omega), ih r' hr' (by omega)]

private theorem CNFBuilder.eval_addNode_last (B : CNFBuilder α) {l r : ℕ}
    (hl : l < B.rules.length) (hr : r < B.rules.length) :
    (B.addNode hl hr).eval B.rules.length = B.eval l ++ B.eval r := by
  conv_lhs => unfold eval
  have hget : (B.addNode hl hr).rules[B.rules.length]? = some [.nonterminal l, .nonterminal r] := by
    simp [addNode]
  rw [hget]
  simp only [hl, hr, and_self, ↓reduceIte]
  rw [B.eval_addNode_lt hl hr l hl, B.eval_addNode_lt hl hr r hr]

private def CNFBuilder.totalSize (B : CNFBuilder α) : ℕ :=
  (B.rules.map List.length).sum

private theorem CNFBuilder.totalSize_addLeaf (B : CNFBuilder α) (c : α) :
    (B.addLeaf c).totalSize = B.totalSize + 1 := by
  simp [totalSize, addLeaf]

private theorem CNFBuilder.totalSize_addNode (B : CNFBuilder α) {l r : ℕ}
    (hl : l < B.rules.length) (hr : r < B.rules.length) :
    (B.addNode hl hr).totalSize = B.totalSize + 2 := by
  simp [totalSize, addNode]

private theorem CNFBuilder.toSLP (B : CNFBuilder α) (s : ℕ) (hs : s < B.rules.length) :
    ∃ G' : SLP α, G'.IsCNF ∧ G'.text = B.eval s ∧ G'.size = B.totalSize := by
  let m := B.rules.length
  let mapSym : Fin m → Symbol α ℕ → Symbol α (Fin m) := fun i sym ↦
    match sym with
    | .terminal c => .terminal c
    | .nonterminal j => if hj : j < m then .nonterminal ⟨j, hj⟩ else .nonterminal i
  let rhsFn : Fin m → List (Symbol α (Fin m)) := fun i ↦
    (B.rules[i.val]'i.isLt).map (mapSym i)
  have hrhs_cnf : ∀ i : Fin m,
      (∃ c, B.rules[i.val]'i.isLt = [.terminal c] ∧ rhsFn i = [.terminal c]) ∨
      (∃ l r : Fin m, l.val < i.val ∧ r.val < i.val ∧
        B.rules[i.val]'i.isLt = [.nonterminal l.val, .nonterminal r.val] ∧
        rhsFn i = [.nonterminal l, .nonterminal r]) := by
    intro i
    rcases B.isCNF i.val i.isLt with ⟨c, hc⟩ | ⟨l, r, hl, hr, hlr⟩
    · refine Or.inl ⟨c, hc, ?_⟩
      simp [rhsFn, mapSym, hc]
    · have hlm : l < m := by omega
      have hrm : r < m := by omega
      refine Or.inr ⟨⟨l, hlm⟩, ⟨r, hrm⟩, hl, hr, hlr, ?_⟩
      simp [rhsFn, mapSym, hlr, hlm, hrm]
  let G' : SLP α :=
    { numRules := m
      start := ⟨s, hs⟩
      rhs := rhsFn
      rhs_ne_nil := fun i ↦ by
        rcases hrhs_cnf i with ⟨c, -, h⟩ | ⟨l, r, -, -, -, h⟩ <;> simp [h]
      acyclic := fun i j hj ↦ by
        rcases hrhs_cnf i with ⟨c, -, h⟩ | ⟨l, r, hl, hr, -, h⟩
        · simp [h] at hj
        · rw [h] at hj
          simp only [List.mem_cons, List.not_mem_nil, or_false, Symbol.nonterminal.injEq] at hj
          rcases hj with rfl | rfl <;> assumption }
  have hisCNF : G'.IsCNF := by
    intro i
    rcases hrhs_cnf i with ⟨c, -, h⟩ | ⟨l, r, -, -, -, h⟩
    · exact Or.inl ⟨c, h⟩
    · exact Or.inr ⟨l, r, h⟩
  have heval : ∀ (n : ℕ) (hn : n < m), G'.expand ⟨n, hn⟩ = B.eval n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      let i : Fin m := ⟨n, hn⟩
      rw [G'.expand_eq_flatMap]
      rcases hrhs_cnf i with ⟨c, hc, h⟩ | ⟨l, r, hl, hr, hlr, h⟩
      · have hev : B.eval n = [c] := by
          conv_lhs => unfold CNFBuilder.eval
          rw [List.getElem?_eq_getElem hn, hc]
        have hrhs : G'.rhs i = [.terminal c] := h
        rw [hrhs, hev]
        rfl
      · have hl' : l.val < n := hl
        have hr' : r.val < n := hr
        have hev : B.eval n = B.eval l.val ++ B.eval r.val := by
          conv_lhs => unfold CNFBuilder.eval
          rw [List.getElem?_eq_getElem hn, hlr]
          simp only [hl', hr', and_self, ↓reduceIte]
        have hrhs : G'.rhs i = [.nonterminal l, .nonterminal r] := h
        rw [hrhs, hev]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, expandSym_nonterminal]
        rw [ih l.val hl' l.isLt, ih r.val hr' r.isLt]
  have hsize : G'.size = B.totalSize := by
    rw [SLP.size, CNFBuilder.totalSize, ← sum_map_finRange]
    have hlen : (List.finRange m).map (fun i ↦ (rhsFn i).length) = B.rules.map List.length := by
      refine List.ext_getElem (by simp [m]) fun idx h1 h2 ↦ ?_
      simp only [List.getElem_map, List.getElem_finRange, rhsFn, List.length_map, Fin.val_cast]
    exact congrArg List.sum hlen
  exact ⟨G', hisCNF, heval s hs, hsize⟩

/-- Convert a list of symbols (whose non-terminals are already mapped into `B`) into a single CNF
non-terminal index in an extended builder `B'`, adding at most `3 * u.length` to `totalSize`. -/
private theorem CNFBuilder.compileList (G : SLP α) (B : CNFBuilder α)
    (k : ℕ) (φ : ∀ j : Fin G.numRules, j.val < k → Fin B.rules.length)
    (hφ : ∀ (j : Fin G.numRules) (hj : j.val < k),
      B.eval (φ j hj).val = G.expand j)
    (u : List (Symbol α (Fin G.numRules))) (hu_ne : u ≠ [])
    (hu_lt : ∀ j, Symbol.nonterminal j ∈ u → j.val < k) :
    ∃ (B' : CNFBuilder α) (idx : Fin B'.rules.length),
      B.rules.length ≤ B'.rules.length ∧
      (∀ (i : ℕ), i < B.rules.length → B'.eval i = B.eval i) ∧
      B'.eval idx.val = u.flatMap G.expandSym ∧
      B'.totalSize ≤ B.totalSize + 3 * u.length := by
  induction u generalizing B with
  | nil => exact absurd rfl hu_ne
  | cons s rest ih =>
    have hhead : ∃ (B1 : CNFBuilder α) (headIdx : Fin B1.rules.length),
        B.rules.length ≤ B1.rules.length ∧
        (∀ (i : ℕ), i < B.rules.length → B1.eval i = B.eval i) ∧
        B1.eval headIdx.val = G.expandSym s ∧
        B1.totalSize ≤ B.totalSize + 1 := by
      cases s with
      | terminal c =>
        refine ⟨B.addLeaf c, ⟨B.rules.length, by simp [CNFBuilder.addLeaf]⟩,
          by simp [CNFBuilder.addLeaf], fun i hi ↦ B.eval_addLeaf_lt c i hi,
          B.eval_addLeaf_last c, by rw [B.totalSize_addLeaf]⟩
      | nonterminal j =>
        have hj : j.val < k := hu_lt j List.mem_cons_self
        exact ⟨B, φ j hj, le_refl _, fun _ _ ↦ rfl, hφ j hj, Nat.le_succ _⟩
    obtain ⟨B1, headIdx, hlen1, hev1, hhead_ev, hsize1⟩ := hhead
    cases rest with
    | nil =>
      refine ⟨B1, headIdx, hlen1, hev1, ?_, by simp; omega⟩
      simpa using hhead_ev
    | cons s2 rest2 =>
      let φ1 : ∀ j : Fin G.numRules, j.val < k → Fin B1.rules.length :=
        fun j hj ↦ ⟨(φ j hj).val, by have := (φ j hj).isLt; omega⟩
      have hφ1 : ∀ (j : Fin G.numRules) (hj : j.val < k),
          B1.eval (φ1 j hj).val = G.expand j := fun j hj ↦ by
        rw [hev1 (φ j hj).val (φ j hj).isLt, hφ j hj]
      obtain ⟨B2, tailIdx, hlen2, hev2, htail_ev, hsize2⟩ :=
        ih B1 φ1 hφ1 (List.cons_ne_nil _ _)
          (fun j hj ↦ hu_lt j (List.mem_cons_of_mem _ hj))
      have hhead_lt : headIdx.val < B2.rules.length := by have := headIdx.isLt; omega
      let B3 := B2.addNode hhead_lt tailIdx.isLt
      refine ⟨B3, ⟨B2.rules.length, by simp [B3, CNFBuilder.addNode]⟩,
        by simp [B3, CNFBuilder.addNode]; omega, ?_, ?_, ?_⟩
      · intro i hi
        rw [B2.eval_addNode_lt hhead_lt tailIdx.isLt i (by omega),
          hev2 i (by omega), hev1 i hi]
      · rw [B2.eval_addNode_last hhead_lt tailIdx.isLt, hev2 headIdx.val headIdx.isLt,
          hhead_ev, htail_ev]
        rfl
      · rw [B2.totalSize_addNode hhead_lt tailIdx.isLt]
        simp only [List.length_cons] at hsize2 ⊢
        omega

/-- Every `SLP` can be converted to an equivalent CNF `SLP` generating the same string `G.text`,
with size at most `3 * G.size` (`main.tex:140`, Lohrey 2012). -/
theorem exists_equiv_cnf (G : SLP α) :
    ∃ G' : SLP α, G'.IsCNF ∧ G'.text = G.text ∧ G'.size ≤ 3 * G.size := by
  have hprefix : ∀ (k : ℕ), k ≤ G.numRules →
      ∃ (B : CNFBuilder α) (φ : ∀ j : Fin G.numRules, j.val < k → Fin B.rules.length),
        (∀ (j : Fin G.numRules) (hj : j.val < k),
          B.eval (φ j hj).val = G.expand j) ∧
        B.totalSize ≤ 3 * ∑ j ∈ (Finset.univ.filter fun j : Fin G.numRules ↦ j.val < k),
          (G.rhs j).length := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨⟨[], fun i hi ↦ by simp at hi⟩, fun j hj ↦ by omega,
        fun j hj ↦ by omega, by simp [CNFBuilder.totalSize]⟩
    | succ k ih =>
      intro hk
      obtain ⟨B, φ, hφ, hsize⟩ := ih (by omega)
      let ik : Fin G.numRules := ⟨k, by omega⟩
      obtain ⟨B', idx, hlen', hev', hidx_ev, hsize'⟩ :=
        CNFBuilder.compileList G B k φ hφ (G.rhs ik) (G.rhs_ne_nil ik)
          (fun j hj ↦ G.acyclic ik j hj)
      let φ' : ∀ j : Fin G.numRules, j.val < k + 1 → Fin B'.rules.length := fun j hj ↦
        if hlt : j.val < k then
          ⟨(φ j hlt).val, by have := (φ j hlt).isLt; omega⟩
        else idx
      refine ⟨B', φ', ?_, ?_⟩
      · intro j hj
        by_cases hlt : j.val < k
        · simp only [φ', hlt, ↓reduceDIte]
          rw [hev' (φ j hlt).val (φ j hlt).isLt, hφ j hlt]
        · have hjeq : j = ik := Fin.ext (by dsimp [ik]; omega)
          subst hjeq
          simp only [φ', hlt, ↓reduceDIte]
          rw [hidx_ev, ← G.expand_eq_flatMap]
      · have hfilt : (Finset.univ.filter fun j : Fin G.numRules ↦ j.val < k + 1) =
            insert ik (Finset.univ.filter fun j : Fin G.numRules ↦ j.val < k) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, ik]
          omega
        have hnotmem : ik ∉ (Finset.univ.filter fun j : Fin G.numRules ↦ j.val < k) := by
          simp [ik]
        rw [hfilt, Finset.sum_insert hnotmem]
        calc
          B'.totalSize ≤ B.totalSize + 3 * (G.rhs ik).length := hsize'
          _ ≤ 3 * ∑ j ∈ (Finset.univ.filter fun j : Fin G.numRules ↦ j.val < k),
                (G.rhs j).length + 3 * (G.rhs ik).length := Nat.add_le_add_right hsize _
          _ = 3 * ((G.rhs ik).length +
                ∑ j ∈ (Finset.univ.filter fun j : Fin G.numRules ↦ j.val < k),
                  (G.rhs j).length) := by rw [Nat.mul_add, Nat.add_comm]
  obtain ⟨B, φ, hφ, hsize⟩ := hprefix G.numRules (le_refl _)
  have hsum : (Finset.univ.filter fun j : Fin G.numRules ↦ j.val < G.numRules) = Finset.univ := by
    ext j
    simp
  rw [hsum] at hsize
  let s := φ G.start G.start.isLt
  obtain ⟨G', hcnf, htext, hgsize⟩ := B.toSLP s.val s.isLt
  refine ⟨G', hcnf, ?_, ?_⟩
  · rw [htext]
    exact hφ G.start G.start.isLt
  · rw [hgsize, SLP.size]
    exact hsize

end SLP

end Papers.arxiv_2407_08190
