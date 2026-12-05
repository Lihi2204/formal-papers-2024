module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Finkelstein, "Generalized
   Fixed-Depth Prefix and Postfix Symbolic Regression Grammars", arXiv:2410.08137,
   https://arxiv.org/abs/2410.08137. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08137.PostfixGrammar

/-!
# Unary-Only Postfix Counterexample and Sharp Repair (`N_B = 0`)

Formalization-note counterexample and sharp repair for the literal Section 2.4 leaf rule
(`main.tex:264`) of Edward Finkelstein, *Generalized Fixed-Depth Prefix and Postfix Symbolic
Regression Grammars* (`arXiv:2410.08137`).

The Abstract (`main.tex:49`) and Section 2.2 (`main.tex:238`) state that the grammars handle
arbitrary sets of operands, unary operators **and/or** binary operators. When no binary operators
are available (`N_B = 0`, `IsEmpty B`) and `N ≥ 1`, the literal Section 2.4 leaf rule
(`minDepth ≤ N` after pushing a leaf) allows a second leaf `[leaf, leaf]` whose stack-folded
depth is `1 ≤ N`, entering a dead end that cannot be reduced to a single tree without a binary
operator. Guarding the subsequent-step leaf rule with `Nonempty B` restores full faultlessness
under the exact same minimal hypothesis (`Nonempty L ∧ (N = 0 ∨ Nonempty U ∨ Nonempty B)`) as
the prefix grammar, while coinciding identically with Section 2.4 whenever `N_B ≥ 1`.

## Main definitions

- `Papers.arxiv_2410_08137.postfixAllowedRepaired`: Section 2.4 postfix legal-token predicate
  with `Nonempty B` guarding subsequent-step leaf insertions.
- `Papers.arxiv_2410_08137.PostfixGrammarRepairedDerives` and
  `Papers.arxiv_2410_08137.postfixGrammarRepairedLang`: derivations and complete language of the
  repaired postfix grammar.

## Main results

- `postfixGrammar_dead_end_of_isEmpty_binary` and
  `postfixGrammar_dead_end_counterexample_of_isEmpty_binary`: general and concrete (`N = 1`)
  counterexamples showing the literal Section 2.4 leaf rule enters an uncompletable dead end when
  `N_B = 0`.
- `postfixAllowedRepaired_iff_postfixAllowed_of_nonempty_binary`: exact agreement with Section
  2.4 whenever `N_B ≥ 1`.
- `postfixAllowedRepaired_leaf_iff_exists_completion`: semantic equivalence of the repaired leaf
  rule with existence of a depth-`≤ N` completion over `(L, U, B)`.
- `postfixGrammarRepaired_sound`, `postfixGrammarRepaired_complete`,
  `postfixGrammarRepairedLang_eq_postfixDepthLang`, `postfixGrammarRepaired_terminal_iff_complete`,
  `postfixGrammarRepaired_length_le`, and `postfixGrammarRepaired_no_dead_ends`: complete
  soundness, universality, termination, and dead-end freedom for all `(L, U, B)`.
-/

public section

namespace Papers.arxiv_2410_08137

universe u v w

section PostfixRepair

variable {L : Type u} {U : Type v} {B : Type w}

/-- When `B` is empty (`N_B = 0`), every expression tree has exactly `1` leaf in its postfix
serialization. -/
theorem numLeaves_toPostfix_eq_one_of_isEmpty_binary [IsEmpty B] (e : Expr L U B) :
    numLeaves e.toPostfix = 1 := by
  induction e with
  | leaf _ =>
    simp only [Expr.toPostfix_leaf, numLeaves_cons, numLeaves_nil, Token.isLeaf_leaf, ↓reduceIte]
  | unary _ _ ih =>
    simp only [Expr.toPostfix_unary, numLeaves_append, numLeaves_cons, numLeaves_nil,
      Token.isLeaf_unary, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact ih
  | binary op _ _ _ _ => exact (IsEmpty.false op).elim

/-- **General Counterexample (`N_B = 0`, `N ≥ 1`)** to the literal Section 2.4 leaf rule
(`main.tex:264`) for unary-only operator alphabets (cf. Abstract `main.tex:49`, Section 2.2
`main.tex:238`): for any `N ≥ 1`, any `l : L`, and `[IsEmpty B]`, the two-leaf word
`[.leaf l, .leaf l]` is derived by `PostfixGrammarDerives N`, yet cannot be completed to any
valid expression tree over `(L, U, B)`. -/
theorem postfixGrammar_dead_end_of_isEmpty_binary [IsEmpty B] {N : ℕ} (hN : 1 ≤ N) (l : L) :
    PostfixGrammarDerives (L := L) (U := U) (B := B) N [.leaf l, .leaf l] ∧
      ∀ e : Expr L U B, ¬ ([.leaf l, .leaf l] <+: e.toPostfix) := by
  constructor
  · have h1 : PostfixGrammarDerives (L := L) (U := U) (B := B) N [.leaf l] := by
      simpa only [List.nil_append] using
        PostfixGrammarDerives.snoc (PostfixGrammarDerives.nil (N := N))
          ((postfixAllowed_nil_iff N (.leaf l)).mpr (Token.isLeaf_leaf l))
    have h2 : postfixAllowed (L := L) (U := U) (B := B) N [.leaf l] (.leaf l) := by
      rw [postfixAllowed_leaf_of_ne_nil (List.cons_ne_nil _ _)]
      simp only [PostfixState.run_cons, PostfixState.step_leaf, PostfixState.init_stack,
        PostfixState.init_binaryCount, PostfixState.init_leafCount, PostfixState.runFrom_nil,
        PostfixState.minDepth_mk, postfixFoldDepth_zero_cons, postfixFoldDepth_singleton,
        Nat.zero_add]
      exact hN
    exact PostfixGrammarDerives.snoc h1 h2
  · intro e hpre
    obtain ⟨v, hv⟩ := hpre
    have hcnt := numLeaves_toPostfix_eq_one_of_isEmpty_binary e
    rw [← hv, numLeaves_append] at hcnt
    simp only [numLeaves_cons, numLeaves_nil, Token.isLeaf_leaf, ↓reduceIte] at hcnt
    omega

/-- **Concrete Terminal Dead-End Counterexample (`N = 1`, `N_L = 1`, `N_U = 1`, `N_B = 0`)**:
at depth `N = 1` over `L = Unit`, `U = Unit`, `B = Empty`, the literal Section 2.4 postfix
grammar derives `[.leaf (), .leaf ()]`, at which no further token is allowed, yet the word is
invalid (`∉ postfixGrammarLang 1`). -/
theorem postfixGrammar_dead_end_counterexample_of_isEmpty_binary :
    let w : List (Token Unit Unit Empty) := [.leaf (), .leaf ()]
    PostfixGrammarDerives 1 w ∧
      (∀ t : Token Unit Unit Empty, ¬ postfixAllowed 1 w t) ∧
      w ∉ postfixGrammarLang 1 := by
  intro w
  obtain ⟨hder, hno⟩ :=
    postfixGrammar_dead_end_of_isEmpty_binary (L := Unit) (U := Unit) (B := Empty) (le_refl 1) ()
  refine ⟨hder, ?_, ?_⟩
  · intro t ht
    cases t with
    | binary b => exact b.elim
    | leaf l =>
      rw [postfixAllowed_leaf_of_ne_nil (List.cons_ne_nil _ _)] at ht
      simp only [PostfixState.run_cons, PostfixState.runFrom_cons, PostfixState.step_leaf,
        PostfixState.init_stack, PostfixState.init_binaryCount, PostfixState.init_leafCount,
        PostfixState.runFrom_nil, PostfixState.minDepth_mk,
        postfixFoldDepth_cons_cons, postfixFoldDepth_singleton] at ht
      omega
    | unary op =>
      rw [postfixAllowed_unary_of_ne_nil (List.cons_ne_nil _ _)] at ht
      have hle := ht.2
      simp only [PostfixState.run_cons, PostfixState.runFrom_cons, PostfixState.step_leaf,
        PostfixState.init_stack, PostfixState.init_binaryCount, PostfixState.init_leafCount,
        PostfixState.runFrom_nil, PostfixState.step_unary_cons, PostfixState.minDepth_mk,
        postfixFoldDepth_cons_cons, postfixFoldDepth_singleton] at hle
      omega
  · intro hmem
    obtain ⟨e, ⟨_, he⟩, _⟩ := postfixGrammar_sound hmem
    exact hno e ⟨[], by simpa only [List.append_nil] using he.symm⟩

/-- Repaired legal-token predicate for the Fixed-Depth Postfix Grammar: identical to Section 2.4
(`postfixAllowed`), except that a leaf node after step 1 also requires `Nonempty B` (matching the
semantic requirement that adding a leaf can still yield a valid expression over `(L, U, B)` of
depth `≤ N`). -/
def postfixAllowedRepaired (N : ℕ) (w : List (Token L U B)) (t : Token L U B) : Prop :=
  if w = [] then
    t.isLeaf = true
  else
    let st := PostfixState.run w
    match t with
    | .unary _ => 1 ≤ st.leafCount ∧ (st.step t).minDepth ≤ N
    | .binary _ => st.binaryCount ≠ st.leafCount - 1
    | .leaf _ => Nonempty B ∧ (st.step t).minDepth ≤ N

/-- Left-to-right derivations under the repaired Fixed-Depth Postfix Grammar. -/
inductive PostfixGrammarRepairedDerives (N : ℕ) : List (Token L U B) → Prop
  | nil : PostfixGrammarRepairedDerives N []
  | snoc {w : List (Token L U B)} {t : Token L U B}
      (hw : PostfixGrammarRepairedDerives N w) (ht : postfixAllowedRepaired N w t) :
      PostfixGrammarRepairedDerives N (w ++ [t])

/-- Formal language of complete depth-`N` expressions accepted by the repaired postfix grammar. -/
def postfixGrammarRepairedLang (N : ℕ) : Language (Token L U B) :=
  { w | PostfixGrammarRepairedDerives N w ∧ (PostfixState.run w).isComplete = true ∧
      (PostfixState.run w).minDepth = N }

/-- Membership characterization for `postfixGrammarRepairedLang`. -/
theorem mem_postfixGrammarRepairedLang_iff (N : ℕ) (w : List (Token L U B)) :
    w ∈ postfixGrammarRepairedLang (L := L) (U := U) (B := B) N ↔
      PostfixGrammarRepairedDerives N w ∧ (PostfixState.run w).isComplete = true ∧
        (PostfixState.run w).minDepth = N := by rfl

/-- Any token allowed by `postfixAllowedRepaired` is also allowed by the literal Section 2.4 rule
`postfixAllowed`. -/
theorem postfixAllowed_of_repaired {N : ℕ} {w : List (Token L U B)} {t : Token L U B}
    (ht : postfixAllowedRepaired N w t) : postfixAllowed N w t := by
  by_cases hw : w = []
  · subst hw
    rw [postfixAllowed_nil_iff]
    simpa only [postfixAllowedRepaired, ↓reduceIte] using ht
  · cases t with
    | leaf l =>
      rw [postfixAllowed_leaf_of_ne_nil hw]
      simp only [postfixAllowedRepaired, hw, ↓reduceIte] at ht
      exact ht.2
    | unary op =>
      rw [postfixAllowed_unary_of_ne_nil hw]
      simpa only [postfixAllowedRepaired, hw, ↓reduceIte] using ht
    | binary op =>
      rw [postfixAllowed_binary_of_ne_nil hw]
      simpa only [postfixAllowedRepaired, hw, ↓reduceIte] using ht

/-- Whenever binary operators exist (`[Nonempty B]`), the repaired postfix rule coincides
identically with the literal Section 2.4 rule `postfixAllowed`. -/
theorem postfixAllowedRepaired_iff_postfixAllowed_of_nonempty_binary [Nonempty B]
    (N : ℕ) (w : List (Token L U B)) (t : Token L U B) :
    postfixAllowedRepaired N w t ↔ postfixAllowed N w t := by
  refine ⟨postfixAllowed_of_repaired, ?_⟩
  intro ht
  by_cases hw : w = []
  · subst hw
    rw [postfixAllowed_nil_iff] at ht
    simpa only [postfixAllowedRepaired, ↓reduceIte] using ht
  · cases t with
    | leaf l =>
      rw [postfixAllowed_leaf_of_ne_nil hw] at ht
      simp only [postfixAllowedRepaired, hw, ↓reduceIte]
      exact ⟨‹Nonempty B›, ht⟩
    | unary op =>
      rw [postfixAllowed_unary_of_ne_nil hw] at ht
      simpa only [postfixAllowedRepaired, hw, ↓reduceIte] using ht
    | binary op =>
      rw [postfixAllowed_binary_of_ne_nil hw] at ht
      simpa only [postfixAllowedRepaired, hw, ↓reduceIte] using ht

/-- Every repaired postfix derivation is also a literal Section 2.4 derivation. -/
theorem PostfixGrammarRepairedDerives.toLiteral {N : ℕ} {w : List (Token L U B)}
    (hw : PostfixGrammarRepairedDerives N w) : PostfixGrammarDerives N w := by
  induction hw with
  | nil => exact .nil
  | snoc _ ht ih => exact .snoc ih (postfixAllowed_of_repaired ht)

/-- Semantic equivalence of the repaired leaf rule on any nonempty reachable partial postfix
string: a leaf is allowed iff appending it can yield a valid expression over `(L, U, B)` of
depth `≤ N`. -/
theorem postfixAllowedRepaired_leaf_iff_exists_completion {N : ℕ} {w : List (Token L U B)}
    (hw : PostfixGrammarRepairedDerives N w) (hne : w ≠ []) (l : L) :
    postfixAllowedRepaired N w (.leaf l) ↔
      ∃ e : Expr L U B, (w ++ [.leaf l]) <+: e.toPostfix ∧ e.depth ≤ N := by
  obtain ⟨st, hparse, hne_imp, _⟩ := postfixGrammarDerives_invariant hw.toLiteral
  have hst_ne : st ≠ [] := hne_imp hne
  have hparse' : postfixParse (w ++ [.leaf l]) = some (.leaf l :: st) := by
    rw [postfixParse_append, hparse]
    simp only [postfixParseFrom_cons, postfixParseStep_leaf, postfixParseFrom_nil]
  constructor
  · intro hall
    simp only [postfixAllowedRepaired, hne, ↓reduceIte] at hall
    obtain ⟨hB, hle⟩ := hall
    have : Nonempty B := hB
    obtain ⟨⟨e, hpre, hdep⟩, _⟩ :=
      PostfixState.minDepth_eq_min_of_postfixParse (List.cons_ne_nil _ _) hparse'
    have hstep_eq :
        PostfixState.run (w ++ [.leaf l]) = (PostfixState.run w).step (.leaf l : Token L U B) := by
      simp only [PostfixState.run_append, PostfixState.runFrom_cons, PostfixState.runFrom_nil]
    rw [hstep_eq] at hdep
    exact ⟨e, hpre, hdep ▸ hle⟩
  · rintro ⟨e, hpre, hdep⟩
    simp only [postfixAllowedRepaired, hne, ↓reduceIte]
    constructor
    · by_contra hnoB
      have : IsEmpty B := not_nonempty_iff.mp hnoB
      have h1 := numLeaves_toPostfix_eq_one_of_isEmpty_binary e
      obtain ⟨v, hv⟩ := hpre
      rw [← hv, numLeaves_append, numLeaves_append] at h1
      simp only [numLeaves_cons, numLeaves_nil, Token.isLeaf_leaf, ↓reduceIte] at h1
      have hcnt := postfixParse_stack_length_add_numBinary hparse
      have hpos : 0 < st.length := List.length_pos_of_ne_nil hst_ne
      omega
    · obtain ⟨st', hparse'', _, hle⟩ :=
        postfixParse_of_prefix_toPostfix (List.append_ne_nil_of_left_ne_nil hne _) hpre
      rw [hparse'] at hparse''
      cases hparse''
      have hrun' := PostfixState.run_eq_of_postfixParse hparse'
      have hstep_eq :
          (PostfixState.run w).step (.leaf l : Token L U B) =
            PostfixState.run (w ++ [.leaf l]) := by
        simp only [PostfixState.run_append, PostfixState.runFrom_cons, PostfixState.runFrom_nil]
      rw [hstep_eq, hrun', PostfixState.minDepth_mk]
      exact le_trans hle hdep

/-- **Soundness of the Repaired Postfix Grammar**: every complete depth-`N` string parses
uniquely to an expression tree of exact depth `N`. -/
theorem postfixGrammarRepaired_sound {N : ℕ} {w : List (Token L U B)}
    (hw : w ∈ postfixGrammarRepairedLang N) :
    ∃! e : Expr L U B, e.depth = N ∧ e.toPostfix = w := by
  rw [mem_postfixGrammarRepairedLang_iff] at hw
  exact postfixGrammar_sound ((mem_postfixGrammarLang_iff N w).mpr ⟨hw.1.toLiteral, hw.2.1, hw.2.2⟩)

/-- **Completeness (Universality) of the Repaired Postfix Grammar**: every expression tree of
exact depth `N` over ANY `(L, U, B)` is generated by the repaired postfix grammar. -/
theorem postfixGrammarRepaired_complete {N : ℕ} (e : Expr L U B) (hdepth : e.depth = N) :
    e.toPostfix ∈ postfixGrammarRepairedLang N := by
  suffices hpre : ∀ w : List (Token L U B), w <+: e.toPostfix →
      PostfixGrammarRepairedDerives N w by
    rw [mem_postfixGrammarRepairedLang_iff]
    refine ⟨hpre e.toPostfix (List.prefix_refl _), ?_, ?_⟩
    · rw [PostfixState.isComplete_iff, PostfixState.run_toPostfix]; rfl
    · rw [PostfixState.run_toPostfix, PostfixState.minDepth_mk]
      simpa only [postfixFoldDepth_singleton] using hdepth
  intro w
  induction w using List.reverseRecOn with
  | nil => intro _; exact .nil
  | append_singleton w t ih =>
    intro hwt
    have hw : w <+: e.toPostfix := List.IsPrefix.trans (List.prefix_append w [t]) hwt
    have hder := ih hw
    refine .snoc hder ?_
    by_cases hnil : w = []
    · subst hnil
      simp only [postfixAllowedRepaired, ↓reduceIte]
      obtain ⟨st, hparse, _, _⟩ := postfixParse_of_prefix_toPostfix (List.cons_ne_nil t []) hwt
      cases t with
      | leaf _ => exact Token.isLeaf_leaf _
      | unary _ => simp only [postfixParse_singleton_unary, reduceCtorEq] at hparse
      | binary _ =>
        simp only [postfixParse_singleton_binary, reduceCtorEq] at hparse
    · cases t with
      | leaf l =>
        exact (postfixAllowedRepaired_leaf_iff_exists_completion hder hnil l).mpr
          ⟨e, hwt, le_of_eq hdepth⟩
      | unary op =>
        obtain ⟨st, hparse, hst_ne, _⟩ := postfixParse_of_prefix_toPostfix hnil hw
        obtain ⟨st', hparse', _, hle'⟩ :=
          postfixParse_of_prefix_toPostfix (List.append_ne_nil_of_left_ne_nil hnil _) hwt
        have hrun := PostfixState.run_eq_of_postfixParse hparse
        have hrun' := PostfixState.run_eq_of_postfixParse hparse'
        have hcnt := postfixParse_stack_length_add_numBinary hparse
        simp only [postfixAllowedRepaired, hnil, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · rw [hrun]; dsimp only
          have := List.length_pos_of_ne_nil hst_ne; omega
        · have hstep_eq :
              (PostfixState.run w).step (.unary op : Token L U B) =
                PostfixState.run (w ++ [.unary op]) := by
            simp only [PostfixState.run_append, PostfixState.runFrom_cons,
              PostfixState.runFrom_nil]
          rw [hstep_eq, hrun', PostfixState.minDepth_mk]
          omega
      | binary op =>
        have : Nonempty B := ⟨op⟩
        rw [postfixAllowedRepaired_iff_postfixAllowed_of_nonempty_binary]
        obtain ⟨st, hparse, hst_ne, _⟩ := postfixParse_of_prefix_toPostfix hnil hw
        obtain ⟨st', hparse', _, _⟩ :=
          postfixParse_of_prefix_toPostfix (List.append_ne_nil_of_left_ne_nil hnil _) hwt
        have hrun := PostfixState.run_eq_of_postfixParse hparse
        have hcnt := postfixParse_stack_length_add_numBinary hparse
        rw [postfixAllowed_binary_of_ne_nil hnil, hrun]
        dsimp only
        rw [postfixParse_append, hparse] at hparse'
        simp only [postfixParseFrom_cons] at hparse'
        cases st with
        | nil => exact (hst_ne rfl).elim
        | cons r rest =>
          cases rest with
          | nil =>
            simp only [postfixParseStep_binary_singleton, reduceCtorEq] at hparse'
          | cons l tail =>
            simp only [List.length_cons] at hcnt
            omega

/-- **Exact Language Characterization of the Repaired Postfix Grammar**:
`postfixGrammarRepairedLang N = postfixDepthLang N` for all `(L, U, B)`. -/
theorem postfixGrammarRepairedLang_eq_postfixDepthLang (N : ℕ) :
    postfixGrammarRepairedLang (L := L) (U := U) (B := B) N = postfixDepthLang N := by
  ext w
  rw [mem_postfixDepthLang_iff]
  constructor
  · intro hw
    obtain ⟨e, he, _⟩ := postfixGrammarRepaired_sound hw
    exact ⟨e, he⟩
  · rintro ⟨e, hdepth, rfl⟩
    exact postfixGrammarRepaired_complete e hdepth

/-- Stack-size invariant when `IsEmpty B`: every repaired derivation with `N_B = 0` has stack
size at most `1` (at most one leaf and no binary operators). -/
private theorem postfixGrammarRepaired_stack_singleton_of_isEmpty_binary [IsEmpty B] {N : ℕ}
    {w : List (Token L U B)} (hw : PostfixGrammarRepairedDerives N w) (hne : w ≠ []) :
    ∃ e : Expr L U B, postfixParse w = some [e] ∧ e.depth ≤ N := by
  induction hw with
  | nil => exact (hne rfl).elim
  | @snoc w t hw ht ih =>
    by_cases hnil : w = []
    · subst hnil
      simp only [postfixAllowedRepaired, ↓reduceIte] at ht
      cases t with
      | leaf l =>
        refine ⟨.leaf l, ?_, by simp only [Expr.depth_leaf, Nat.zero_le]⟩
        simp only [List.nil_append, postfixParse_singleton_leaf]
      | unary _ => simp only [Token.isLeaf_unary, Bool.false_eq_true] at ht
      | binary b => exact (IsEmpty.false b).elim
    · obtain ⟨e, hparse, _⟩ := ih hnil
      cases t with
      | leaf l =>
        simp only [postfixAllowedRepaired, hnil, ↓reduceIte] at ht
        obtain ⟨b⟩ := ht.1
        exact (IsEmpty.false b).elim
      | binary b => exact (IsEmpty.false b).elim
      | unary op =>
        simp only [postfixAllowedRepaired, hnil, ↓reduceIte] at ht
        have hparse' : postfixParse (w ++ [.unary op]) = some [.unary op e] := by
          rw [postfixParse_append, hparse]
          simp only [postfixParseFrom_cons, postfixParseStep_unary_cons, postfixParseFrom_nil]
        have hrun := PostfixState.run_eq_of_postfixParse hparse
        have hle := ht.2
        rw [hrun] at hle
        simp only [List.map_cons, List.map_nil, PostfixState.step_unary_cons,
          PostfixState.minDepth_mk, postfixFoldDepth_singleton] at hle
        exact ⟨.unary op e, hparse', by simpa only [Expr.depth_unary] using hle⟩

/-- **Termination Length Bound for the Repaired Postfix Grammar**:
unconditionally (for ALL `(L, U, B)`), every repaired derivation has length at most
`2 ^ (N + 1) - 1`. -/
theorem postfixGrammarRepaired_length_le {N : ℕ} {w : List (Token L U B)}
    (hw : PostfixGrammarRepairedDerives N w) : w.length ≤ 2 ^ (N + 1) - 1 := by
  by_cases hB : Nonempty B
  · exact postfixGrammar_length_le (Or.inr hB) hw.toLiteral
  · have : IsEmpty B := not_nonempty_iff.mp hB
    by_cases hnil : w = []
    · subst hnil; simp only [List.length_nil, Nat.zero_le]
    · obtain ⟨e, hparse, hdep⟩ := postfixGrammarRepaired_stack_singleton_of_isEmpty_binary hw hnil
      have hto := eq_toPostfix_of_postfixParse_singleton hparse
      rw [← hto, Expr.toPostfix_length]
      have hbound := e.size_add_one_le_two_pow_depth_add_one
      have hpow : 2 ^ (e.depth + 1) ≤ 2 ^ (N + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- **Terminal-state characterization for the Repaired Postfix Grammar**:
assuming `[Nonempty L]` and (`N = 0 ∨ Nonempty U ∨ Nonempty B`) — the exact minimal condition
for a depth-`N` expression to exist — a repaired derivation has no legal next token iff it is a
complete expression of exact depth `N`. -/
theorem postfixGrammarRepaired_terminal_iff_complete [Nonempty L] {N : ℕ}
    (hOp : N = 0 ∨ Nonempty U ∨ Nonempty B) {w : List (Token L U B)}
    (hw : PostfixGrammarRepairedDerives N w) :
    (∀ t : Token L U B, ¬ postfixAllowedRepaired N w t) ↔ w ∈ postfixGrammarRepairedLang N := by
  constructor
  · intro hterm
    by_cases hB : Nonempty B
    · have : Nonempty B := hB
      have hterm_lit : ∀ t : Token L U B, ¬ postfixAllowed N w t := fun t ht ↦
        hterm t ((postfixAllowedRepaired_iff_postfixAllowed_of_nonempty_binary N w t).mpr ht)
      have hmem := (postfixGrammar_terminal_iff_complete (Or.inr hB) hw.toLiteral).mp hterm_lit
      rw [mem_postfixGrammarLang_iff] at hmem
      exact (mem_postfixGrammarRepairedLang_iff N w).mpr ⟨hw, hmem.2.1, hmem.2.2⟩
    · have : IsEmpty B := not_nonempty_iff.mp hB
      by_cases hnil : w = []
      · subst hnil
        obtain ⟨l⟩ := ‹Nonempty L›
        exact (hterm (.leaf l) (by simp only [postfixAllowedRepaired, ↓reduceIte,
          Token.isLeaf_leaf])).elim
      · obtain ⟨e, hparse, hdep⟩ :=
          postfixGrammarRepaired_stack_singleton_of_isEmpty_binary hw hnil
        have hrun := PostfixState.run_eq_of_postfixParse hparse
        rw [mem_postfixGrammarRepairedLang_iff]
        refine ⟨hw, ?_, ?_⟩
        · rw [PostfixState.isComplete_iff, hrun]
          simp only [List.length_map, List.length_singleton]
        · rw [hrun, PostfixState.minDepth_mk]
          simp only [List.map_cons, List.map_nil, postfixFoldDepth_singleton]
          by_contra hne_dep
          have hlt : e.depth < N := by omega
          rcases hOp with rfl | hU | hB'
          · omega
          · obtain ⟨op⟩ := hU
            apply hterm (.unary op)
            simp only [postfixAllowedRepaired, hnil, ↓reduceIte, hrun, List.map_cons, List.map_nil,
              PostfixState.step_unary_cons, PostfixState.minDepth_mk, postfixFoldDepth_singleton]
            have hcnt := postfixParse_stack_length_add_numBinary hparse
            simp only [List.length_singleton] at hcnt
            omega
          · exact (hB hB').elim
  · intro hmem t ht
    rw [mem_postfixGrammarRepairedLang_iff] at hmem
    have hlit : w ∈ postfixGrammarLang N :=
      (mem_postfixGrammarLang_iff N w).mpr ⟨hmem.1.toLiteral, hmem.2.1, hmem.2.2⟩
    exact not_postfixAllowed_of_mem_lang hlit t (postfixAllowed_of_repaired ht)

/-- **Dead-End Freedom (Strong Faultlessness) of the Repaired Postfix Grammar**:
for ALL `(L, U, B)` with `[Nonempty L]` and (`N = 0 ∨ Nonempty U ∨ Nonempty B`), every partial
derivation extends via legal moves to a complete depth-`N` expression. -/
theorem postfixGrammarRepaired_no_dead_ends [Nonempty L] {N : ℕ}
    (hOp : N = 0 ∨ Nonempty U ∨ Nonempty B) {w : List (Token L U B)}
    (hw : PostfixGrammarRepairedDerives N w) :
    ∃ v : List (Token L U B), w ++ v ∈ postfixGrammarRepairedLang N := by
  generalize hfuel : 2 ^ (N + 1) - w.length = k
  induction k using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    by_cases hc : w ∈ postfixGrammarRepairedLang N
    · exact ⟨[], by simpa only [List.append_nil] using hc⟩
    · have hnotTerm : ¬ ∀ t : Token L U B, ¬ postfixAllowedRepaired N w t := by
        intro hterm
        exact hc ((postfixGrammarRepaired_terminal_iff_complete hOp hw).mp hterm)
      push Not at hnotTerm
      obtain ⟨t, ht⟩ := hnotTerm
      have hw' : PostfixGrammarRepairedDerives N (w ++ [t]) := .snoc hw ht
      have hlen' : (w ++ [t]).length ≤ 2 ^ (N + 1) - 1 := postfixGrammarRepaired_length_le hw'
      simp only [List.length_append, List.length_singleton] at hlen'
      have hpow : 1 ≤ 2 ^ (N + 1) := Nat.one_le_two_pow
      obtain ⟨v, hv⟩ := ih (2 ^ (N + 1) - (w ++ [t]).length) (by
        simp only [List.length_append, List.length_singleton]; omega) hw' rfl
      exact ⟨t :: v, by simpa only [List.append_assoc, List.singleton_append] using hv⟩

end PostfixRepair

end Papers.arxiv_2410_08137
