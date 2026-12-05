module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng He, Matan Kotler-Berkowitz, Harry
   Liuson, Zeyu Nie, "A Critique of Du's "A Polynomial-Time Algorithm for 3-SAT",
   arXiv:2404.04395, https://arxiv.org/abs/2404.04395. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Sym.Sym2
import Mathlib.Data.List.Forall2

/-!
# Preliminaries, Checking Trees, Contradiction Pairs, and Destroyed Checking Trees

This module formalizes Section 2 (`main.tex:103-110`) and Section 3 through Subsection 3.1
(`main.tex:111-152`) of Yumeng He, Matan Kotler-Berkowitz, Harry Liuson, and Zeyu Nie,
*"A Critique of Du's 'A Polynomial-Time Algorithm for 3-SAT'"* (`arXiv:2404.04395`),
under standard Lean axioms on canonical `Cslib.Logic.PL` and `Cslib.Complexity` carriers.

## Main definitions

* `Papers.arxiv_2404_04395.IsKCNF`, `Papers.arxiv_2404_04395.IsThreeCNF`: $k$-CNF and 3-CNF
  width predicates (`main.tex:104-105`).
* `Papers.arxiv_2404_04395.ThreeSAT`: the 3-CNF satisfiability problem, recalling
  `Cslib.Complexity.ThreeSAT` (`main.tex:106`).
* `Papers.arxiv_2404_04395.CheckingTree`, `Papers.arxiv_2404_04395.prefixCheckingTree`:
  checking trees as sequences of clause layers and iterative prefixes $T^{(k)}$
  (Definition 1, `main.tex:118-120`).
* `Papers.arxiv_2404_04395.IsLiteralConsistent`, `Papers.arxiv_2404_04395.IsLongPath`:
  long paths selecting one literal per layer without complementary literals
  (Definition 2, `main.tex:121-123`).
* `Papers.arxiv_2404_04395.IsDirectContradictionPair` (`\label{d:direct-contra}`,
  `main.tex:124-126`), `Papers.arxiv_2404_04395.IsIndirectContradictionPair`
  (`\label{d:indirect-contra}`, `main.tex:127-129`),
  `Papers.arxiv_2404_04395.IsContradictionPair`, and
  `Papers.arxiv_2404_04395.StandardCheckingTree` (`\label{d:std-checking-tree}`,
  `main.tex:131-133`).
* `Papers.arxiv_2404_04395.destroyClause`, `Papers.arxiv_2404_04395.destroyTree`:
  destroyed checking tree $D(T, S)$ removing $\bar{s}$ for every $s \in S$
  (Definition 6, `main.tex:143-146`).

## Main results

* `Papers.arxiv_2404_04395.threeSAT_npComplete`,
  `Papers.arxiv_2404_04395.p_eq_np_of_threeSAT_mem_P`: 3-SAT is NP-complete, and
  $\mathrm{3\text{-}SAT} \in \mathrm{P}$ implies $\mathrm{P} = \mathrm{NP}$ (`main.tex:109`).
* `Papers.arxiv_2404_04395.exists_isLongPath_iff_satisfiable`: a checking tree has a long path
  if and only if the corresponding CNF formula is satisfiable (`main.tex:135`).
* `Papers.arxiv_2404_04395.isContradictionPair_append_singleton_of_forall_destroyTree_unsat`:
  if $D(T^{(k)}, \{x, y, v\})$ is unsatisfiable for every $v \in C_{k+1}$, then $(x, y)$ is a
  contradiction pair in $T^{(k+1)}$ (`main.tex:147`).
* `Papers.arxiv_2404_04395.StandardCheckingTree.not_satisfiable_iff_forall_units_mem_contraPairs`,
  and layer-pair variant `not_satisfiable_iff_exists_layers_subset_contraPairs`:
  a nonempty standard checking tree is unsatisfiable iff its contradiction-pair set contains every
  pair of units in some layers (equivalently, all layers) of $T$ (`main.tex:151`).
-/

public section

namespace Papers.arxiv_2404_04395

open Cslib.Logic.PL Cslib.Complexity

/-! ### Section 2: Preliminaries (`main.tex:103-110`) -/

section Preliminaries

variable {V : Type*}

/-- A CNF formula is in `$k$-CNF form` when every clause contains at most `k` literals
(`main.tex:104`). -/
@[expose]
def IsKCNF (k : ℕ) (φ : CNF V) : Prop :=
  ∀ c ∈ φ, c.length ≤ k

/-- Characterization of `IsKCNF` (`main.tex:104`). -/
theorem isKCNF_iff (k : ℕ) (φ : CNF V) :
    IsKCNF k φ ↔ ∀ c ∈ φ, c.length ≤ k :=
  Iff.rfl

/-- The empty CNF formula is in `k`-CNF form for every `k`. -/
@[simp]
theorem isKCNF_nil (k : ℕ) : IsKCNF k ([] : CNF V) := by
  intro c hc
  cases hc

/-- Consing a clause preserves `k`-CNF form iff its length is at most `k`. -/
@[simp]
theorem isKCNF_cons (k : ℕ) (c : Clause V) (φ : CNF V) :
    IsKCNF k (c :: φ) ↔ c.length ≤ k ∧ IsKCNF k φ :=
  List.forall_mem_cons

/-- Appending two formulas preserves `k`-CNF form iff both summands are in `k`-CNF form. -/
theorem isKCNF_append (k : ℕ) (φ ψ : CNF V) :
    IsKCNF k (φ ++ ψ) ↔ IsKCNF k φ ∧ IsKCNF k ψ :=
  List.forall_mem_append

/-- A CNF formula is in `3-CNF form` when every clause has at most `3` literals
(`main.tex:104-105`). -/
@[expose]
def IsThreeCNF (φ : CNF V) : Prop :=
  IsKCNF 3 φ

/-- Characterization of `IsThreeCNF` (`main.tex:104-105`). -/
theorem isThreeCNF_iff (φ : CNF V) :
    IsThreeCNF φ ↔ ∀ c ∈ φ, c.length ≤ 3 :=
  Iff.rfl

/-- The empty CNF formula is a 3-CNF formula. -/
@[simp]
theorem isThreeCNF_nil : IsThreeCNF ([] : CNF V) :=
  isKCNF_nil 3

/-- Consing a clause preserves 3-CNF form iff its length is at most `3`. -/
@[simp]
theorem isThreeCNF_cons (c : Clause V) (φ : CNF V) :
    IsThreeCNF (c :: φ) ↔ c.length ≤ 3 ∧ IsThreeCNF φ :=
  isKCNF_cons 3 c φ

/-- Appending two 3-CNF formulas preserves 3-CNF form. -/
theorem isThreeCNF_append (φ ψ : CNF V) :
    IsThreeCNF (φ ++ ψ) ↔ IsThreeCNF φ ∧ IsThreeCNF ψ :=
  isKCNF_append 3 φ ψ

end Preliminaries

/-- The concrete 3-CNF example `(a ∨ b ∨ c) ∧ (d ∨ ¬b)` on four variables `0, 1, 2, 3`
(`main.tex:105`). -/
def prelimExampleCNF : CNF (Fin 4) :=
  [[(0, true), (1, true), (2, true)], [(3, true), (1, false)]]

/-- The formula `(a ∨ b ∨ c) ∧ (d ∨ ¬b)` from `main.tex:105` is in 3-CNF form and satisfiable. -/
theorem prelimExampleCNF_isThreeCNF_and_satisfiable :
    IsThreeCNF prelimExampleCNF ∧ prelimExampleCNF.Satisfiable := by
  refine ⟨?_, ⟨fun _ => true, by decide⟩⟩
  simp only [prelimExampleCNF, isThreeCNF_cons, isThreeCNF_nil, List.length_cons, List.length_nil]
  decide

/-- The 3-CNF satisfiability decision problem `3-SAT`, recalled directly from
`Cslib.Complexity.ThreeSAT` (`main.tex:106`). -/
abbrev ThreeSAT : Set (CNF ℕ) :=
  Cslib.Complexity.ThreeSAT

/-- Membership in `ThreeSAT` holds iff the formula is in 3-CNF form and satisfiable
(`main.tex:106`). -/
theorem mem_threeSAT_iff (φ : CNF ℕ) :
    φ ∈ ThreeSAT ↔ IsThreeCNF φ ∧ φ.Satisfiable :=
  Iff.rfl

/-- `3-SAT` is `NP`-complete under the canonical binary CNF encoding `encCNF`, recalled from
`Cslib.Complexity.ThreeSAT_npComplete` (`main.tex:109`). -/
theorem threeSAT_npComplete : NPComplete encCNF ThreeSAT :=
  Cslib.Complexity.ThreeSAT_npComplete

/-- If `3-SAT` is decidable in polynomial time (`ThreeSAT ∈ P encCNF`), then `P = NP` across all
instance encodings (`main.tex:109`). -/
theorem p_eq_np_of_threeSAT_mem_P (h : ThreeSAT ∈ P encCNF) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  Cslib.Complexity.NPComplete.P_eq_NP_of_mem_P Cslib.Complexity.ThreeSAT_npComplete h enc

/-! ### Section 3: Checking Trees, Long Paths, and Contradiction Pairs (`main.tex:118-136`) -/

section CheckingTrees

variable {V : Type*}

/-- **Definition 1 (Checking Tree)** (`main.tex:118-120`): a checking tree is a sequence of
clause layers over variables `V`. Each layer is a `Cslib.Logic.PL.Clause V` of literals ("units"),
so a checking tree is canonically a `Cslib.Logic.PL.CNF V`. -/
abbrev CheckingTree (V : Type*) : Type _ :=
  CNF V

/-- The `(k + 1)`-layer iterative prefix $T^{(k)} = (T_0, \ldots, T_k)$ of a formula `φ`
(`main.tex:119`). -/
def prefixCheckingTree (φ : CNF V) (k : ℕ) : CheckingTree V :=
  φ.take (k + 1)

/-- When `k < φ.length`, `prefixCheckingTree φ k` has exactly `k + 1` layers (`main.tex:119`). -/
theorem length_prefixCheckingTree_of_lt {φ : CNF V} {k : ℕ} (hk : k < φ.length) :
    (prefixCheckingTree φ k).length = k + 1 := by
  simp only [prefixCheckingTree, List.length_take]
  omega

/-- Taking an iterative prefix preserves the 3-CNF layer-width bound (`main.tex:119`). -/
theorem isThreeCNF_prefixCheckingTree {φ : CNF V} (hφ : IsThreeCNF φ) (k : ℕ) :
    IsThreeCNF (prefixCheckingTree φ k) := by
  intro c hc
  exact hφ c (List.mem_of_mem_take hc)

/-- A list of literals `P` is consistent when no two literals in `P` are negations of each other
(`main.tex:122`). -/
@[expose]
def IsLiteralConsistent (P : List (Literal V)) : Prop :=
  ∀ u ∈ P, ∀ v ∈ P, u ≠ Std.Sat.Literal.negate v

/-- Characterization of `IsLiteralConsistent` (`main.tex:122`). -/
theorem isLiteralConsistent_iff (P : List (Literal V)) :
    IsLiteralConsistent P ↔ ∀ u ∈ P, ∀ v ∈ P, u ≠ Std.Sat.Literal.negate v :=
  Iff.rfl

/-- The empty literal list is consistent. -/
@[simp]
theorem isLiteralConsistent_nil : IsLiteralConsistent ([] : List (Literal V)) := by
  intro u hu
  cases hu

/-- No literal equals its own negation. -/
theorem literal_ne_negate_self (u : Literal V) : u ≠ Std.Sat.Literal.negate u := by
  rcases u with ⟨x, _ | _⟩ <;> simp [Std.Sat.Literal.negate]

/-- Consing `u` onto `P` is consistent iff `P` is consistent and `u.negate ∉ P`. -/
theorem isLiteralConsistent_cons_iff (u : Literal V) (P : List (Literal V)) :
    IsLiteralConsistent (u :: P) ↔ Std.Sat.Literal.negate u ∉ P ∧ IsLiteralConsistent P := by
  constructor
  · intro h
    refine ⟨fun hneg => h (Std.Sat.Literal.negate u) (List.mem_cons_of_mem u hneg)
      u List.mem_cons_self rfl, fun a ha b hb =>
      h a (List.mem_cons_of_mem u ha) b (List.mem_cons_of_mem u hb)⟩
  · rintro ⟨hnot, hP⟩ a ha b hb hab
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact literal_ne_negate_self b hab
    · subst hab
      exact hnot (by simpa only [negate_negate] using hb')
    · exact hnot (hab ▸ ha')
    · exact hP a ha' b hb' hab

/-- In a consistent list `P`, the negation of any member of `P` does not belong to `P`. -/
theorem IsLiteralConsistent.negate_notMem {P : List (Literal V)} (hP : IsLiteralConsistent P)
    {u : Literal V} (hu : u ∈ P) : Std.Sat.Literal.negate u ∉ P := fun hneg =>
  hP (Std.Sat.Literal.negate u) hneg u hu rfl

/-- Consistency is preserved under literal-subset containment. -/
theorem IsLiteralConsistent.mono {P Q : List (Literal V)} (hQ : IsLiteralConsistent Q)
    (hsub : ∀ u ∈ P, u ∈ Q) : IsLiteralConsistent P := fun u hu v hv =>
  hQ u (hsub u hu) v (hsub v hv)

/-- **Definition 2 (Long Path)** (`main.tex:121-123`): for a checking tree `T` with `m` layers, a
long path `P` is a list of literals selecting one literal from each layer of `T` in order such
that no two literals in `P` are negations of each other. -/
@[expose]
def IsLongPath (T : CheckingTree V) (P : List (Literal V)) : Prop :=
  List.Forall₂ (· ∈ ·) P T ∧ IsLiteralConsistent P

/-- Characterization of `IsLongPath` (`main.tex:121-123`). -/
theorem isLongPath_iff (T : CheckingTree V) (P : List (Literal V)) :
    IsLongPath T P ↔ List.Forall₂ (· ∈ ·) P T ∧ IsLiteralConsistent P :=
  Iff.rfl

/-- A long path of the empty checking tree is necessarily `[]`. -/
@[simp]
theorem isLongPath_nil_iff (P : List (Literal V)) :
    IsLongPath ([] : CheckingTree V) P ↔ P = [] := by
  simp only [IsLongPath, List.forall₂_nil_right_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, h ▸ isLiteralConsistent_nil⟩⟩

/-- Every long path of `T` has the same length as `T`. -/
theorem IsLongPath.length_eq {T : CheckingTree V} {P : List (Literal V)} (h : IsLongPath T P) :
    P.length = T.length :=
  h.1.length_eq

/-- Layer-indexed characterization of `IsLongPath` matching `main.tex:122`: `P` has length
`T.length`, `P[k] ∈ T[k]` for each layer `k`, and no two literals in `P` are negations of each
other. -/
theorem isLongPath_iff_getElem (T : CheckingTree V) (P : List (Literal V)) :
    IsLongPath T P ↔
      ∃ hlen : P.length = T.length,
        (∀ (k : ℕ) (hk : k < T.length), P[k]'(hlen.symm ▸ hk) ∈ T[k]) ∧
          IsLiteralConsistent P := by
  rw [IsLongPath, List.forall₂_iff_get]
  constructor
  · rintro ⟨⟨hlen, hget⟩, hcons⟩
    exact ⟨hlen, fun k hk => hget k (hlen.symm ▸ hk) hk, hcons⟩
  · rintro ⟨hlen, hget, hcons⟩
    exact ⟨⟨hlen, fun k _ hk => hget k hk⟩, hcons⟩

/-- A long path `P` of `T` contains at least one literal from every clause `c ∈ T`. -/
theorem IsLongPath.exists_mem_of_mem {T : CheckingTree V} {P : List (Literal V)}
    (h : IsLongPath T P) {c : Clause V} (hc : c ∈ T) : ∃ u ∈ c, u ∈ P := by
  obtain ⟨hfor, -⟩ := h
  induction hfor with
  | nil => cases hc
  | @cons u d P' T' huc _ ih =>
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact ⟨u, huc, List.mem_cons_self⟩
    · obtain ⟨w, hwc, hwP⟩ := ih hc'
      exact ⟨w, hwc, List.mem_cons_of_mem u hwP⟩

/-- Every literal on a long path `P` of `T` occurs in `T.flatten`. -/
theorem IsLongPath.mem_flatten {T : CheckingTree V} {P : List (Literal V)}
    (h : IsLongPath T P) {u : Literal V} (hu : u ∈ P) : u ∈ T.flatten := by
  obtain ⟨hfor, -⟩ := h
  induction hfor with
  | nil => cases hu
  | @cons w d P' T' hwd _ ih =>
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact List.mem_flatten.mpr ⟨d, List.mem_cons_self, hwd⟩
    · obtain ⟨c, hc, huc⟩ := List.mem_flatten.mp (ih hu')
      exact List.mem_flatten.mpr ⟨c, List.mem_cons_of_mem d hc, huc⟩

/-- Widening each clause of `T₁` into the corresponding clause of `T₂` preserves long paths. -/
theorem IsLongPath.mono_clauses {T₁ T₂ : CheckingTree V} {P : List (Literal V)}
    (h : IsLongPath T₁ P) (hsub : List.Forall₂ (fun c₁ c₂ => ∀ u ∈ c₁, u ∈ c₂) T₁ T₂) :
    IsLongPath T₂ P := by
  have hmono : ∀ {L : List (Literal V)} {A B : CheckingTree V},
      List.Forall₂ (· ∈ ·) L A →
        List.Forall₂ (fun c₁ c₂ => ∀ u ∈ c₁, u ∈ c₂) A B → List.Forall₂ (· ∈ ·) L B := by
    intro L A B hLA hAB
    induction hLA generalizing B with
    | nil =>
      cases hAB
      exact .nil
    | cons huc _ ih =>
      cases hAB with
      | cons hle hrest => exact .cons (hle _ huc) (ih hrest)
  exact ⟨hmono h.1 hsub, h.2⟩

/-- Decompose a long path of `T ++ [cNext]` into a long path of `T` and a literal in `cNext`. -/
theorem IsLongPath.of_append_singleton {T : CheckingTree V} {cNext : Clause V}
    {P' : List (Literal V)} (h : IsLongPath (T ++ [cNext]) P') :
    ∃ P v, P' = P ++ [v] ∧ IsLongPath T P ∧ v ∈ cNext := by
  have hsplit : ∀ {A : CheckingTree V} {L : List (Literal V)},
      List.Forall₂ (· ∈ ·) L (A ++ [cNext]) →
        ∃ P v, L = P ++ [v] ∧ List.Forall₂ (· ∈ ·) P A ∧ v ∈ cNext := by
    intro A
    induction A with
    | nil =>
      intro L hL
      obtain ⟨v, rest, hvc, hnil, rfl⟩ := List.forall₂_cons_right_iff.mp hL
      rw [List.forall₂_nil_right_iff] at hnil
      subst hnil
      exact ⟨[], v, rfl, .nil, hvc⟩
    | cons c A' ih =>
      intro L hL
      obtain ⟨u, L', huc, hL', rfl⟩ := List.forall₂_cons_right_iff.mp hL
      obtain ⟨P, v, rfl, hPA', hvc⟩ := ih hL'
      exact ⟨u :: P, v, rfl, .cons huc hPA', hvc⟩
  obtain ⟨P, v, rfl, hPT, hvc⟩ := hsplit h.1
  exact ⟨P, v, rfl, ⟨hPT, h.2.mono fun u hu => List.mem_append_left [v] hu⟩, hvc⟩

/-- Helper constructing a literal transversal satisfied by a satisfying truth assignment `σ`. -/
private theorem exists_forall₂_eval_of_eval_eq_true {T : CheckingTree V} {σ : V → Bool}
    (hσ : T.eval σ = true) :
    ∃ P : List (Literal V), List.Forall₂ (· ∈ ·) P T ∧ ∀ u ∈ P, σ u.1 = u.2 := by
  induction T with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons c rest ih =>
    rw [CNF.eval_cons, Bool.and_eq_true] at hσ
    obtain ⟨u, huc, huσ⟩ := (Clause.eval_eq_true_iff σ c).mp hσ.1
    obtain ⟨P', hfor', hP'⟩ := ih hσ.2
    refine ⟨u :: P', .cons huc hfor', fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact huσ
    · exact hP' w hw'

/-- Any literal list whose literals all evaluate to `true` under `σ` is consistent. -/
theorem isLiteralConsistent_of_eval {P : List (Literal V)} {σ : V → Bool}
    (hσ : ∀ u ∈ P, σ u.1 = u.2) : IsLiteralConsistent P := by
  rintro u hu ⟨x, b⟩ hv rfl
  have h1 := hσ (Std.Sat.Literal.negate (x, b)) hu
  have h2 := hσ (x, b) hv
  cases b <;> simp_all [Std.Sat.Literal.negate]

/-- A consistent literal list `P` admits a Boolean assignment making every literal in `P`
evaluate to `true`. -/
theorem IsLiteralConsistent.exists_assignment {P : List (Literal V)} (hP : IsLiteralConsistent P) :
    ∃ σ : V → Bool, ∀ u ∈ P, σ u.1 = u.2 := by
  classical
  refine ⟨fun x => decide ((x, true) ∈ P), fun ⟨x, b⟩ hu => ?_⟩
  cases b
  · have hnot : (x, true) ∉ P := by
      simpa only [Std.Sat.Literal.negate, Bool.not_false] using hP.negate_notMem hu
    simp only [decide_eq_false_iff_not, hnot, not_false_eq_true]
  · simp only [decide_eq_true_eq, hu]

/-- **Long-path characterization of satisfiability** (`main.tex:135`): a checking tree `T` admits
a long path if and only if the CNF formula `T` is satisfiable. -/
theorem exists_isLongPath_iff_satisfiable (T : CheckingTree V) :
    (∃ P, IsLongPath T P) ↔ T.Satisfiable := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨σ, hσ⟩ := hP.2.exists_assignment
    refine ⟨σ, (CNF.eval_eq_true_iff σ T).mpr fun c hc => ?_⟩
    obtain ⟨u, huc, huP⟩ := hP.exists_mem_of_mem hc
    exact (Clause.eval_eq_true_iff σ c).mpr ⟨u, huc, hσ u huP⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨P, hfor, hPσ⟩ := exists_forall₂_eval_of_eval_eq_true hσ
    exact ⟨P, hfor, isLiteralConsistent_of_eval hPσ⟩

/-- **Definition 3 (Direct Contradiction Pair)** (`main.tex:124-126`):
`{a, b}` is a direct contradiction pair when `b` is the negation of `a`. -/
def IsDirectContradictionPair (a b : Literal V) : Prop :=
  b = Std.Sat.Literal.negate a

/-- Symmetry of `IsDirectContradictionPair` (`{a, ā} = {ā, a}`). -/
theorem isDirectContradictionPair_comm (a b : Literal V) :
    IsDirectContradictionPair a b ↔ IsDirectContradictionPair b a := by
  simp only [IsDirectContradictionPair]
  exact ⟨fun h => by rw [h, negate_negate], fun h => by rw [h, negate_negate]⟩

/-- No literal forms a direct contradiction pair with itself. -/
theorem not_isDirectContradictionPair_self (a : Literal V) :
    ¬ IsDirectContradictionPair a a :=
  literal_ne_negate_self a

/-- **Definition 4 (Indirect Contradiction Pair)** (`main.tex:127-129`): for a checking tree
`T`, `{a, b}` is an indirect contradiction pair
when no long path `P` of `T` contains both `a` and `b`. -/
@[expose]
def IsIndirectContradictionPair (T : CheckingTree V) (a b : Literal V) : Prop :=
  ¬ ∃ P, IsLongPath T P ∧ a ∈ P ∧ b ∈ P

/-- Characterization of `IsIndirectContradictionPair` (`main.tex:127-129`). -/
theorem isIndirectContradictionPair_iff (T : CheckingTree V) (a b : Literal V) :
    IsIndirectContradictionPair T a b ↔ ∀ P, IsLongPath T P → a ∈ P → b ∉ P := by
  simp only [IsIndirectContradictionPair, not_exists, not_and]

/-- Symmetry of `IsIndirectContradictionPair`. -/
theorem isIndirectContradictionPair_comm (T : CheckingTree V) (a b : Literal V) :
    IsIndirectContradictionPair T a b ↔ IsIndirectContradictionPair T b a := by
  simp only [IsIndirectContradictionPair, and_comm (a := a ∈ _) (b := b ∈ _)]

/-- Every direct contradiction pair `{a, ā}` is also an indirect contradiction pair of `T`, since
no long path can contain complementary literals. -/
theorem IsDirectContradictionPair.isIndirectContradictionPair {a b : Literal V}
    (h : IsDirectContradictionPair a b) (T : CheckingTree V) :
    IsIndirectContradictionPair T a b := by
  rintro ⟨P, hP, ha, hb⟩
  rw [IsDirectContradictionPair] at h
  exact hP.2.negate_notMem ha (h ▸ hb)

/-- **Contradiction Pair** (`main.tex:131-133`): a pair of literals `{a, b}` is a contradiction
pair of `T` when it is either a direct or an indirect contradiction pair of `T`. -/
def IsContradictionPair (T : CheckingTree V) (a b : Literal V) : Prop :=
  IsDirectContradictionPair a b ∨ IsIndirectContradictionPair T a b

/-- Since direct contradiction pairs cannot co-occur on any long path, `IsContradictionPair T a b`
is equivalent to `IsIndirectContradictionPair T a b`. -/
theorem isContradictionPair_iff_isIndirectContradictionPair (T : CheckingTree V)
    (a b : Literal V) :
    IsContradictionPair T a b ↔ IsIndirectContradictionPair T a b :=
  ⟨fun h => h.elim (fun hd => hd.isIndirectContradictionPair T) id, Or.inr⟩

/-- `{a, b}` is not a contradiction pair of `T` iff some long path `P` of `T` contains both `a`
and `b`. -/
theorem not_isContradictionPair_iff (T : CheckingTree V) (a b : Literal V) :
    ¬ IsContradictionPair T a b ↔ ∃ P, IsLongPath T P ∧ a ∈ P ∧ b ∈ P := by
  rw [isContradictionPair_iff_isIndirectContradictionPair, IsIndirectContradictionPair, not_not]

/-- Symmetry of `IsContradictionPair`. -/
theorem isContradictionPair_comm (T : CheckingTree V) (a b : Literal V) :
    IsContradictionPair T a b ↔ IsContradictionPair T b a := by
  rw [isContradictionPair_iff_isIndirectContradictionPair,
    isContradictionPair_iff_isIndirectContradictionPair, isIndirectContradictionPair_comm]

/-- The set of unordered contradiction pairs `{a, b}` (`Sym2 (Literal V)`) of a checking tree `T`
(`main.tex:131-133`). -/
def contradictionPairSet (T : CheckingTree V) : Set (Sym2 (Literal V)) :=
  {p | Sym2.lift ⟨IsContradictionPair T, fun a b => propext (isContradictionPair_comm T a b)⟩ p}

/-- Membership of an unordered pair `s(a, b)` in `contradictionPairSet T`. -/
@[simp]
theorem mem_contradictionPairSet (T : CheckingTree V) (a b : Literal V) :
    s(a, b) ∈ contradictionPairSet T ↔ IsContradictionPair T a b :=
  Iff.rfl

/-- **Definition 5 (Standard Checking Tree)** (`main.tex:131-133`): a pair `(T, C)` consisting
of a 3-CNF checking tree `T` and the
exact set `C` of contradiction pairs of `T`. -/
@[ext]
structure StandardCheckingTree (V : Type*) where
  /-- The underlying sequence of layers (clauses of width at most `3`). -/
  tree : CheckingTree V
  /-- Every layer of a checking tree in 3-SAT has at most three units (`main.tex:114`). -/
  isThreeCNF : IsThreeCNF tree
  /-- The set `C` of unordered contradiction pairs of `tree`. -/
  contraPairs : Set (Sym2 (Literal V))
  /-- `contraPairs` equals the exact set of direct and indirect contradiction pairs of `tree`. -/
  contraPairs_eq : contraPairs = contradictionPairSet tree

/-- Canonical empty `StandardCheckingTree`. -/
instance instInhabitedStandardCheckingTree : Inhabited (StandardCheckingTree V) :=
  ⟨⟨[], isThreeCNF_nil, contradictionPairSet [], rfl⟩⟩

/-- Canonical constructor building the `StandardCheckingTree` associated with a 3-CNF `T`. -/
@[expose, simps]
def StandardCheckingTree.ofThreeCNF {T : CheckingTree V} (hT : IsThreeCNF T) :
    StandardCheckingTree V where
  tree := T
  isThreeCNF := hT
  contraPairs := contradictionPairSet T
  contraPairs_eq := rfl

/-- Membership in `S.contraPairs` holds iff the two literals form a contradiction pair of
`S.tree`. -/
theorem StandardCheckingTree.mem_contraPairs_iff (S : StandardCheckingTree V) (a b : Literal V) :
    s(a, b) ∈ S.contraPairs ↔ IsContradictionPair S.tree a b := by
  rw [S.contraPairs_eq, mem_contradictionPairSet]

end CheckingTrees

/-! ### Subsection 3.1: Destroyed Checking Trees (`main.tex:141-152`) -/

section DestroyedCheckingTrees

variable {V : Type*}

/-- Remove from a clause `c` every literal whose negation belongs to `S`
(Definition 6, `main.tex:143-146`). -/
@[expose]
def destroyClause [DecidableEq V] (S : Finset (Literal V)) (c : Clause V) : Clause V :=
  c.filter fun m => decide (Std.Sat.Literal.negate m ∉ S)

/-- **Definition 6 (Destroyed Checking Tree)** (`main.tex:143-146`): `D(T, S)` removes all
occurrences of `s̄` (`Std.Sat.Literal.negate s`) for every `s ∈ S` across all layers of `T`. -/
@[expose]
def destroyTree [DecidableEq V] (T : CheckingTree V) (S : Finset (Literal V)) : CheckingTree V :=
  T.map (destroyClause S)

/-- Membership in `destroyClause S c`: `m` survives iff `m ∈ c` and `m.negate ∉ S`. -/
@[simp]
theorem mem_destroyClause [DecidableEq V] (S : Finset (Literal V)) (c : Clause V) (m : Literal V) :
    m ∈ destroyClause S c ↔ m ∈ c ∧ Std.Sat.Literal.negate m ∉ S := by
  simp only [destroyClause, List.mem_filter, decide_eq_true_eq]

/-- Destroying literals in the empty clause gives the empty clause. -/
@[simp]
theorem destroyClause_nil [DecidableEq V] (S : Finset (Literal V)) :
    destroyClause S ([] : Clause V) = [] :=
  rfl

/-- Cons equation for `destroyClause`: keeps `m` iff `m.negate ∉ S`. -/
@[simp]
theorem destroyClause_cons [DecidableEq V] (S : Finset (Literal V)) (m : Literal V)
    (c : Clause V) :
    destroyClause S (m :: c) =
      if Std.Sat.Literal.negate m ∉ S then m :: destroyClause S c else destroyClause S c := by
  by_cases hm : Std.Sat.Literal.negate m ∉ S <;>
    simp [destroyClause, hm]

/-- When no literal of `c` has its negation in `S`, `destroyClause S c = c`. -/
theorem destroyClause_eq_self_of_forall_notMem [DecidableEq V] {S : Finset (Literal V)}
    {c : Clause V} (h : ∀ m ∈ c, Std.Sat.Literal.negate m ∉ S) :
    destroyClause S c = c := by
  simp only [destroyClause, List.filter_eq_self, decide_eq_true_eq]
  exact h

/-- Destroying literals in the empty checking tree gives the empty checking tree. -/
@[simp]
theorem destroyTree_nil [DecidableEq V] (S : Finset (Literal V)) :
    destroyTree ([] : CheckingTree V) S = [] :=
  rfl

/-- `destroyTree` distributes over `cons`. -/
@[simp]
theorem destroyTree_cons [DecidableEq V] (c : Clause V) (T : CheckingTree V)
    (S : Finset (Literal V)) :
    destroyTree (c :: T) S = destroyClause S c :: destroyTree T S :=
  rfl

/-- `destroyTree` distributes over `append`. -/
@[simp]
theorem destroyTree_append [DecidableEq V] (T₁ T₂ : CheckingTree V) (S : Finset (Literal V)) :
    destroyTree (T₁ ++ T₂) S = destroyTree T₁ S ++ destroyTree T₂ S :=
  List.map_append

/-- `destroyTree` preserves the number of layers. -/
@[simp]
theorem length_destroyTree [DecidableEq V] (T : CheckingTree V) (S : Finset (Literal V)) :
    (destroyTree T S).length = T.length :=
  List.length_map _

/-- Deleting literals from a clause never increases its width. -/
theorem length_destroyClause_le [DecidableEq V] (S : Finset (Literal V)) (c : Clause V) :
    (destroyClause S c).length ≤ c.length :=
  List.length_filter_le _ _

/-- `destroyTree` preserves the 3-CNF layer-width bound. -/
theorem isThreeCNF_destroyTree [DecidableEq V] {T : CheckingTree V} (hT : IsThreeCNF T)
    (S : Finset (Literal V)) : IsThreeCNF (destroyTree T S) := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  exact (length_destroyClause_le S c).trans (hT c hc)

/-- Explicit positive-variable polarity case of Definition 6 (`main.tex:145`): if `x = (v, true)`
is in `S`, all occurrences of `x̄ = (v, false)` are removed from `destroyTree T S`. -/
theorem neg_notMem_destroyTree_of_pos_mem [DecidableEq V] {T : CheckingTree V}
    {S : Finset (Literal V)} {v : V} (hv : (v, true) ∈ S) {c : Clause V}
    (hc : c ∈ destroyTree T S) : (v, false) ∉ c := by
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
  rw [mem_destroyClause]
  rintro ⟨-, hnot⟩
  exact hnot (by simpa only [Std.Sat.Literal.negate, Bool.not_false] using hv)

/-- Explicit negative-variable polarity case of Definition 6 (`main.tex:145`): if `x̄ = (v, false)`
is in `S`, all occurrences of `x = (v, true)` are removed from `destroyTree T S`. -/
theorem pos_notMem_destroyTree_of_neg_mem [DecidableEq V] {T : CheckingTree V}
    {S : Finset (Literal V)} {v : V} (hv : (v, false) ∈ S) {c : Clause V}
    (hc : c ∈ destroyTree T S) : (v, true) ∉ c := by
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
  rw [mem_destroyClause]
  rintro ⟨-, hnot⟩
  exact hnot (by simpa only [Std.Sat.Literal.negate, Bool.not_true] using hv)

/-- Every long path of `destroyTree T S` is also a long path of `T`. -/
theorem IsLongPath.of_destroyTree [DecidableEq V] {T : CheckingTree V} {S : Finset (Literal V)}
    {P : List (Literal V)} (h : IsLongPath (destroyTree T S) P) : IsLongPath T P := by
  have hsub : ∀ cs : CheckingTree V,
      List.Forall₂ (fun c₁ c₂ => ∀ u ∈ c₁, u ∈ c₂) (destroyTree cs S) cs := by
    intro cs
    induction cs with
    | nil => exact .nil
    | cons c rest ih => exact .cons (fun u hu => (mem_destroyClause S c u).mp hu |>.1) ih
  exact h.mono_clauses (hsub T)

/-- If `destroyTree T S` is satisfiable, then `T` is satisfiable. -/
theorem satisfiable_of_destroyTree_satisfiable [DecidableEq V] {T : CheckingTree V}
    {S : Finset (Literal V)} (h : (destroyTree T S).Satisfiable) : T.Satisfiable := by
  rw [← exists_isLongPath_iff_satisfiable] at h ⊢
  obtain ⟨P, hP⟩ := h
  exact ⟨P, hP.of_destroyTree⟩

/-- A long path `P` of `T` that avoids `s̄` for all `s ∈ S` remains a long path of
`destroyTree T S`. -/
theorem IsLongPath.to_destroyTree [DecidableEq V] {T : CheckingTree V} {S : Finset (Literal V)}
    {P : List (Literal V)} (h : IsLongPath T P)
    (hS : ∀ s ∈ S, Std.Sat.Literal.negate s ∉ P) :
    IsLongPath (destroyTree T S) P := by
  refine ⟨?_, h.2⟩
  obtain ⟨hfor, -⟩ := h
  induction hfor with
  | nil => exact .nil
  | @cons u c P' T' huc _ ih =>
    have huS : Std.Sat.Literal.negate u ∉ S := fun hmem =>
      hS (Std.Sat.Literal.negate u) hmem (by simpa only [negate_negate] using List.mem_cons_self)
    exact .cons ((mem_destroyClause S c u).mpr ⟨huc, huS⟩)
      (ih fun s hs hsp => hS s hs (List.mem_cons_of_mem u hsp))

/-- **Layer-addition contradiction-pair soundness** (`main.tex:147`): if for every literal
`v ∈ cNext` in the new layer $C_{k+1}$, the destroyed checking tree $D(T^{(k)}, \{x, y, v\})$ is
unsatisfiable, then `(x, y)` is a contradiction pair in $T^{(k+1)} = T^{(k)} ++ [C_{k+1}]$. -/
theorem isContradictionPair_append_singleton_of_forall_destroyTree_unsat [DecidableEq V]
    {T : CheckingTree V} {cNext : Clause V} {x y : Literal V}
    (hunsat : ∀ v ∈ cNext, ¬ (destroyTree T {x, y, v}).Satisfiable) :
    IsContradictionPair (T ++ [cNext]) x y := by
  rw [isContradictionPair_iff_isIndirectContradictionPair]
  rintro ⟨P', hP', hx, hy⟩
  obtain ⟨P, v, rfl, hP, hvc⟩ := hP'.of_append_singleton
  have hcons' := hP'.2
  have hvP' : v ∈ P ++ [v] := List.mem_append_right P (List.mem_singleton.mpr rfl)
  have hPdest : IsLongPath (destroyTree T {x, y, v}) P := by
    refine hP.to_destroyTree fun s hs hsP => ?_
    have hsP' : Std.Sat.Literal.negate s ∈ P ++ [v] := List.mem_append_left [v] hsP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact hcons'.negate_notMem hx hsP'
    · exact hcons'.negate_notMem hy hsP'
    · exact hcons'.negate_notMem hvP' hsP'
  exact hunsat v hvc ((exists_isLongPath_iff_satisfiable _).mp ⟨P, hPdest⟩)

/-- **Simplified unsatisfiability criterion via layer pairs** (`main.tex:151`): a nonempty
standard checking tree `(T, R)` is unsatisfiable if and only if `R` contains every pair of units
between some layers `c₁, c₂ ∈ T`. -/
theorem StandardCheckingTree.not_satisfiable_iff_exists_layers_subset_contraPairs
    (S : StandardCheckingTree V) (hne : S.tree ≠ []) :
    ¬ S.tree.Satisfiable ↔
      ∃ c₁ ∈ S.tree, ∃ c₂ ∈ S.tree, ∀ u ∈ c₁, ∀ v ∈ c₂, s(u, v) ∈ S.contraPairs := by
  rw [← exists_isLongPath_iff_satisfiable]
  constructor
  · intro hno
    cases hT : S.tree with
    | nil => exact absurd hT hne
    | cons c₀ rest =>
      refine ⟨c₀, List.mem_cons_self, c₀, List.mem_cons_self, fun u _ v _ => ?_⟩
      rw [S.mem_contraPairs_iff, isContradictionPair_iff_isIndirectContradictionPair]
      rintro ⟨P, hP, -, -⟩
      exact hno ⟨P, hT ▸ hP⟩
  · rintro ⟨c₁, hc₁, c₂, hc₂, hall⟩ ⟨P, hP⟩
    obtain ⟨u, huc₁, huP⟩ := hP.exists_mem_of_mem hc₁
    obtain ⟨v, hvc₂, hvP⟩ := hP.exists_mem_of_mem hc₂
    have hcontra := (S.mem_contraPairs_iff u v).mp (hall u huc₁ v hvc₂)
    exact (not_isContradictionPair_iff S.tree u v).mpr ⟨P, hP, huP, hvP⟩ hcontra

/-- **Simplified unsatisfiability criterion across all units** (`main.tex:151`): a nonempty
standard checking tree `(T, R)` is unsatisfiable if and only if `R` contains every pair of units
occurring in `T`. -/
theorem StandardCheckingTree.not_satisfiable_iff_forall_units_mem_contraPairs
    (S : StandardCheckingTree V) (hne : S.tree ≠ []) :
    ¬ S.tree.Satisfiable ↔
      ∀ u ∈ S.tree.flatten, ∀ v ∈ S.tree.flatten, s(u, v) ∈ S.contraPairs := by
  rw [← exists_isLongPath_iff_satisfiable]
  constructor
  · intro hno u _ v _
    rw [S.mem_contraPairs_iff, isContradictionPair_iff_isIndirectContradictionPair]
    rintro ⟨P, hP, -, -⟩
    exact hno ⟨P, hP⟩
  · intro hall ⟨P, hP⟩
    cases hT : S.tree with
    | nil => exact hne hT
    | cons c₀ rest =>
      obtain ⟨u, huc₀, huP⟩ := hP.exists_mem_of_mem (hT ▸ List.mem_cons_self)
      have huflat : u ∈ S.tree.flatten := hP.mem_flatten huP
      have hcontra := (S.mem_contraPairs_iff u u).mp (hall u huflat u huflat)
      exact (not_isContradictionPair_iff S.tree u u).mpr ⟨P, hP, huP, huP⟩ hcontra

end DestroyedCheckingTrees

end Papers.arxiv_2404_04395
