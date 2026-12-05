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

public import Papers.arxiv_2410_08137.Defs

/-!
# Fixed-Depth Postfix Symbolic Regression Grammar

Formalization of the fixed-depth postfix (Reverse Polish notation) symbolic regression grammar
from Section 2.4 (`main.tex:255-265`) and its stack-based depth and completeness characterization
referenced in Section 2.5 (`main.tex:267-268`) of Edward Finkelstein, *Generalized Fixed-Depth
Prefix and Postfix Symbolic Regression Grammars* (`arXiv:2410.08137`).

For the unary-only (`N_B = 0`, `N ≥ 1`) dead-end counterexample to the literal Section 2.4 leaf
rule and its sharp repair, see `Papers.arxiv_2410_08137.PostfixRepair`.

## Main definitions

- `Papers.arxiv_2410_08137.postfixFoldDepth`: right-to-left stack-folding minimum depth
  functional for a postfix depth stack.
- `Papers.arxiv_2410_08137.postfixParse`: exact Reverse Polish notation tree-stack parser.
- `Papers.arxiv_2410_08137.PostfixState`: stack state tracking subtree depths and binary/leaf
  token counts.
- `Papers.arxiv_2410_08137.postfixAllowed`, `PostfixGrammarDerives`, `postfixGrammarLang`:
  exact literal Section 2.4 postfix grammar (`main.tex:255-265`).

## Main results

- `postfixFoldDepth_binary_eq` and `postfixFoldDepth_zero_cons`: invariance of `postfixFoldDepth`
  under binary reductions (explaining why Section 2.4's binary rule omits a depth check) and
  exact agreement between leaf-push and unary-increment depths.
- `postfixGrammar_sound`, `postfixGrammar_complete`, `postfixGrammarLang_eq_postfixDepthLang`:
  exact language characterization of the Section 2.4 postfix grammar for all `(L, U, B)`.
- `postfixGrammar_terminal_iff_complete`, `postfixGrammar_length_le`, and
  `postfixGrammar_no_dead_ends`: dead-end freedom and termination within `2 ^ (N + 1) - 1` steps
  whenever `N_L ≥ 1` and (`N = 0` or `N_B ≥ 1`).
-/

public section

namespace Papers.arxiv_2410_08137

universe u v w

/-! ### Stack-Folding Minimum Depth -/

/-- Minimum completion depth of a postfix depth stack (top of stack at the head), computed by
repeatedly folding the top two entries `d₁, d₂` into `max d₂ d₁ + 1` via binary operators. -/
def postfixFoldDepth : List ℕ → ℕ
  | [] => 0
  | [d] => d
  | d₁ :: d₂ :: rest => postfixFoldDepth ((max d₂ d₁ + 1) :: rest)
termination_by s => s.length

@[simp]
theorem postfixFoldDepth_nil : postfixFoldDepth [] = 0 := by
  rw [postfixFoldDepth]

@[simp]
theorem postfixFoldDepth_singleton (d : ℕ) : postfixFoldDepth [d] = d := by
  rw [postfixFoldDepth]

@[simp]
theorem postfixFoldDepth_cons_cons (d₁ d₂ : ℕ) (rest : List ℕ) :
    postfixFoldDepth (d₁ :: d₂ :: rest) = postfixFoldDepth ((max d₂ d₁ + 1) :: rest) := by
  rw [postfixFoldDepth]

/-- Invariance of `postfixFoldDepth` under a binary reduction on the top two stack entries
(justifying Section 2.4's depth-free binary rule, `main.tex:262`). -/
theorem postfixFoldDepth_binary_eq (d₁ d₂ : ℕ) (rest : List ℕ) :
    postfixFoldDepth ((max d₂ d₁ + 1) :: rest) = postfixFoldDepth (d₁ :: d₂ :: rest) :=
  (postfixFoldDepth_cons_cons d₁ d₂ rest).symm

/-- Pushing a leaf (`depth = 0`) onto a nonempty stack produces the exact same folded minimum
depth as applying a unary operator (`+ 1`) to the top of the stack. -/
theorem postfixFoldDepth_zero_cons (d : ℕ) (rest : List ℕ) :
    postfixFoldDepth (0 :: d :: rest) = postfixFoldDepth ((d + 1) :: rest) := by
  simp only [postfixFoldDepth_cons_cons, Nat.max_zero]

/-- Pointwise monotonicity of `postfixFoldDepth`. -/
theorem postfixFoldDepth_mono {s₁ s₂ : List ℕ} (h : List.Forall₂ (· ≤ ·) s₁ s₂) :
    postfixFoldDepth s₁ ≤ postfixFoldDepth s₂ := by
  induction s₁ using postfixFoldDepth.induct generalizing s₂ with
  | case1 =>
    cases h
    simp only [postfixFoldDepth_nil, le_refl]
  | case2 d =>
    cases h with
    | cons hle hnil =>
      cases hnil
      simpa only [postfixFoldDepth_singleton] using hle
  | case3 d₁ d₂ rest ih =>
    cases h with
    | cons h1 hrest =>
      cases hrest with
      | cons h2 htail =>
        simp only [postfixFoldDepth_cons_cons]
        apply ih
        refine List.Forall₂.cons ?_ htail
        omega

/-- Incrementing the top entry of a nonempty stack never decreases `postfixFoldDepth`. -/
theorem postfixFoldDepth_le_cons_succ (d : ℕ) (rest : List ℕ) :
    postfixFoldDepth (d :: rest) ≤ postfixFoldDepth ((d + 1) :: rest) := by
  apply postfixFoldDepth_mono
  refine List.Forall₂.cons (Nat.le_succ d) ?_
  induction rest with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (le_refl _) ih

/-- Pushing a leaf (`0`) onto a nonempty stack never decreases `postfixFoldDepth`. -/
theorem postfixFoldDepth_le_zero_cons (d : ℕ) (rest : List ℕ) :
    postfixFoldDepth (d :: rest) ≤ postfixFoldDepth (0 :: d :: rest) := by
  rw [postfixFoldDepth_zero_cons]
  exact postfixFoldDepth_le_cons_succ d rest

/-- Lower bound on `postfixFoldDepth` in terms of the top entry and remaining stack height. -/
theorem head_add_length_le_postfixFoldDepth (x : ℕ) (ys : List ℕ) :
    x + ys.length ≤ postfixFoldDepth (x :: ys) := by
  induction ys generalizing x with
  | nil => simp only [List.length_nil, Nat.add_zero, postfixFoldDepth_singleton, le_refl]
  | cons y zs ih =>
    simp only [List.length_cons, postfixFoldDepth_cons_cons]
    have h1 := ih (max y x + 1)
    omega

/-- Any stack `s` has `s.length ≤ postfixFoldDepth s + 1`. -/
theorem length_le_postfixFoldDepth_add_one : ∀ s : List ℕ, s.length ≤ postfixFoldDepth s + 1
  | [] => by simp only [List.length_nil, postfixFoldDepth_nil, Nat.zero_le]
  | d :: rest => by
    have h := head_add_length_le_postfixFoldDepth d rest
    simp only [List.length_cons]
    omega

/-! ### Exact RPN Tree-Stack Parser -/

section PostfixParse

variable {L : Type u} {U : Type v} {B : Type w}

/-- Single-token transition of the exact Reverse Polish notation expression-tree stack parser. -/
def postfixParseStep (st : List (Expr L U B)) : Token L U B → Option (List (Expr L U B))
  | .leaf l => some (.leaf l :: st)
  | .unary op =>
    match st with
    | e :: rest => some (.unary op e :: rest)
    | [] => none
  | .binary op =>
    match st with
    | r :: l :: rest => some (.binary op l r :: rest)
    | _ => none

/-- Run the RPN tree-stack parser from an initial expression stack `st`. -/
def postfixParseFrom (st : List (Expr L U B)) :
    List (Token L U B) → Option (List (Expr L U B))
  | [] => some st
  | t :: rest =>
    match postfixParseStep st t with
    | some st' => postfixParseFrom st' rest
    | none => none

/-- Parse a postfix token list from the empty stack. -/
def postfixParse (w : List (Token L U B)) : Option (List (Expr L U B)) :=
  postfixParseFrom [] w

@[simp]
theorem postfixParseStep_leaf (st : List (Expr L U B)) (l : L) :
    postfixParseStep st (.leaf l) = some (.leaf l :: st) := by rfl

@[simp]
theorem postfixParseStep_unary_cons (op : U) (e : Expr L U B) (rest : List (Expr L U B)) :
    postfixParseStep (e :: rest) (.unary op) = some (.unary op e :: rest) := by rfl

@[simp]
theorem postfixParseStep_binary_cons (op : B) (r l : Expr L U B) (rest : List (Expr L U B)) :
    postfixParseStep (r :: l :: rest) (.binary op) = some (.binary op l r :: rest) := by rfl

@[simp]
theorem postfixParseStep_binary_singleton (op : B) (r : Expr L U B) :
    postfixParseStep [r] (.binary op) = none := by rfl

@[simp]
theorem postfixParseFrom_nil (st : List (Expr L U B)) :
    postfixParseFrom st [] = some st := by rfl

@[simp]
theorem postfixParseFrom_cons (st : List (Expr L U B)) (t : Token L U B)
    (w : List (Token L U B)) :
    postfixParseFrom st (t :: w) =
      match postfixParseStep st t with
      | some st' => postfixParseFrom st' w
      | none => none := by rfl

theorem postfixParseFrom_append (st : List (Expr L U B)) (w₁ w₂ : List (Token L U B)) :
    postfixParseFrom st (w₁ ++ w₂) =
      match postfixParseFrom st w₁ with
      | some st' => postfixParseFrom st' w₂
      | none => none := by
  induction w₁ generalizing st with
  | nil => simp only [List.nil_append, postfixParseFrom_nil]
  | cons t tl ih =>
    simp only [List.cons_append, postfixParseFrom_cons]
    cases postfixParseStep st t with
    | none => rfl
    | some st' => exact ih st'

theorem postfixParse_append (w₁ w₂ : List (Token L U B)) :
    postfixParse (w₁ ++ w₂) =
      match postfixParse w₁ with
      | some st' => postfixParseFrom st' w₂
      | none => none :=
  postfixParseFrom_append [] w₁ w₂

@[simp]
theorem postfixParse_nil : postfixParse ([] : List (Token L U B)) = some [] := by rfl

@[simp]
theorem postfixParse_singleton_leaf (l : L) :
    postfixParse ([Token.leaf l] : List (Token L U B)) = some [.leaf l] := by rfl

@[simp]
theorem postfixParse_singleton_unary (op : U) :
    postfixParse ([Token.unary op] : List (Token L U B)) = none := by rfl

@[simp]
theorem postfixParse_singleton_binary (op : B) :
    postfixParse ([Token.binary op] : List (Token L U B)) = none := by rfl

/-- Feeding a complete postfix serialization `e.toPostfix` pushes `e` onto any tree stack `st`. -/
theorem postfixParseFrom_toPostfix (st : List (Expr L U B)) (e : Expr L U B) :
    postfixParseFrom st e.toPostfix = some (e :: st) := by
  induction e generalizing st with
  | leaf l =>
    simp only [Expr.toPostfix_leaf, postfixParseFrom_cons, postfixParseStep_leaf,
      postfixParseFrom_nil]
  | unary op e ih =>
    simp only [Expr.toPostfix_unary, postfixParseFrom_append, ih, postfixParseFrom_cons,
      postfixParseStep_unary_cons, postfixParseFrom_nil]
  | binary op l r ihl ihr =>
    simp only [Expr.toPostfix_binary, postfixParseFrom_append, ihl, ihr, postfixParseFrom_cons,
      postfixParseStep_binary_cons, postfixParseFrom_nil]

/-- `postfixParse e.toPostfix = some [e]` for every expression tree `e`. -/
theorem postfixParse_toPostfix (e : Expr L U B) : postfixParse e.toPostfix = some [e] :=
  postfixParseFrom_toPostfix [] e

/-- Concatenation of postfix serializations of a stack of expression trees (bottom to top). -/
def postfixStackTokens : List (Expr L U B) → List (Token L U B)
  | [] => []
  | e :: rest => postfixStackTokens rest ++ e.toPostfix

@[simp]
theorem postfixStackTokens_nil :
    postfixStackTokens ([] : List (Expr L U B)) = [] := by rfl

@[simp]
theorem postfixStackTokens_cons (e : Expr L U B) (rest : List (Expr L U B)) :
    postfixStackTokens (e :: rest) = postfixStackTokens rest ++ e.toPostfix := by rfl

theorem postfixStackTokens_step {st st' : List (Expr L U B)} {t : Token L U B}
    (h : postfixParseStep st t = some st') :
    postfixStackTokens st' = postfixStackTokens st ++ [t] := by
  cases t with
  | leaf l =>
    simp only [postfixParseStep_leaf, Option.some.injEq] at h
    subst h
    simp only [postfixStackTokens_cons, Expr.toPostfix_leaf]
  | unary op =>
    cases st with
    | nil => simp only [postfixParseStep, reduceCtorEq] at h
    | cons e rest =>
      simp only [postfixParseStep_unary_cons, Option.some.injEq] at h
      subst h
      simp only [postfixStackTokens_cons, Expr.toPostfix_unary, List.append_assoc]
  | binary op =>
    cases st with
    | nil => simp only [postfixParseStep, reduceCtorEq] at h
    | cons r rest =>
      cases rest with
      | nil => simp only [postfixParseStep, reduceCtorEq] at h
      | cons l tail =>
        simp only [postfixParseStep_binary_cons, Option.some.injEq] at h
        subst h
        simp only [postfixStackTokens_cons, Expr.toPostfix_binary, List.append_assoc]

theorem postfixStackTokens_of_parseFrom {st st' : List (Expr L U B)} {w : List (Token L U B)}
    (h : postfixParseFrom st w = some st') :
    postfixStackTokens st' = postfixStackTokens st ++ w := by
  induction w generalizing st with
  | nil =>
    simp only [postfixParseFrom_nil, Option.some.injEq] at h
    subst h
    simp only [List.append_nil]
  | cons t tl ih =>
    simp only [postfixParseFrom_cons] at h
    cases hstep : postfixParseStep st t with
    | none => rw [hstep] at h; exact nomatch h
    | some st₁ =>
      rw [hstep] at h
      rw [ih h, postfixStackTokens_step hstep, List.append_assoc, List.singleton_append]

/-- Any token list parsing to a singleton stack `[e]` is identically `e.toPostfix`. -/
theorem eq_toPostfix_of_postfixParse_singleton {w : List (Token L U B)} {e : Expr L U B}
    (h : postfixParse w = some [e]) : e.toPostfix = w := by
  have ht := postfixStackTokens_of_parseFrom h
  simpa only [postfixStackTokens_cons, postfixStackTokens_nil, List.nil_append] using ht

/-- Every RPN parser step from a nonempty tree stack is monotone in `postfixFoldDepth`. -/
theorem postfixFoldDepth_le_of_parseStep {st st' : List (Expr L U B)} {t : Token L U B}
    (hne : st ≠ []) (h : postfixParseStep st t = some st') :
    postfixFoldDepth (st.map Expr.depth) ≤ postfixFoldDepth (st'.map Expr.depth) ∧ st' ≠ [] := by
  cases t with
  | leaf l =>
    simp only [postfixParseStep_leaf, Option.some.injEq] at h
    subst h
    cases st with
    | nil => exact (hne rfl).elim
    | cons e rest =>
      refine ⟨?_, List.cons_ne_nil _ _⟩
      simp only [List.map_cons, Expr.depth_leaf]
      exact postfixFoldDepth_le_zero_cons e.depth (rest.map Expr.depth)
  | unary op =>
    cases st with
    | nil => exact (hne rfl).elim
    | cons e rest =>
      simp only [postfixParseStep_unary_cons, Option.some.injEq] at h
      subst h
      refine ⟨?_, List.cons_ne_nil _ _⟩
      simp only [List.map_cons, Expr.depth_unary]
      exact postfixFoldDepth_le_cons_succ e.depth (rest.map Expr.depth)
  | binary op =>
    cases st with
    | nil => exact (hne rfl).elim
    | cons r rest =>
      cases rest with
      | nil => simp only [postfixParseStep, reduceCtorEq] at h
      | cons l tail =>
        simp only [postfixParseStep_binary_cons, Option.some.injEq] at h
        subst h
        refine ⟨?_, List.cons_ne_nil _ _⟩
        simp only [List.map_cons, Expr.depth_binary, postfixFoldDepth_cons_cons, le_refl]

/-- Any multi-step RPN parse from a nonempty stack is monotone in `postfixFoldDepth`. -/
theorem postfixFoldDepth_le_of_parseFrom {st st' : List (Expr L U B)} {w : List (Token L U B)}
    (hne : st ≠ []) (h : postfixParseFrom st w = some st') :
    postfixFoldDepth (st.map Expr.depth) ≤ postfixFoldDepth (st'.map Expr.depth) ∧ st' ≠ [] := by
  induction w generalizing st with
  | nil =>
    simp only [postfixParseFrom_nil, Option.some.injEq] at h
    subst h
    exact ⟨le_refl _, hne⟩
  | cons t tl ih =>
    simp only [postfixParseFrom_cons] at h
    cases hstep : postfixParseStep st t with
    | none => rw [hstep] at h; exact nomatch h
    | some st₁ =>
      rw [hstep] at h
      obtain ⟨h1, hne1⟩ := postfixFoldDepth_le_of_parseStep hne hstep
      obtain ⟨h2, hne2⟩ := ih hne1 h
      exact ⟨le_trans h1 h2, hne2⟩

/-- Folding a nonempty expression stack with `st.length - 1` copies of a binary operator `b`
reduces it to a single expression tree of exact depth `postfixFoldDepth (st.map Expr.depth)`. -/
theorem exists_binary_fold_completion (b : B) :
    ∀ (st : List (Expr L U B)), st ≠ [] →
      ∃ e : Expr L U B,
        postfixParseFrom st (List.replicate (st.length - 1) (.binary b)) = some [e] ∧
          e.depth = postfixFoldDepth (st.map Expr.depth) := by
  intro st
  generalize hlen : st.length = n
  induction n generalizing st with
  | zero =>
    intro hne
    exact (hne (List.eq_nil_of_length_eq_zero hlen)).elim
  | succ m ih =>
    intro hne
    cases st with
    | nil => exact (hne rfl).elim
    | cons e₁ rest =>
      cases rest with
      | nil =>
        have hm : m = 0 := by simp only [List.length_singleton] at hlen; omega
        subst hm
        refine ⟨e₁, ?_, ?_⟩
        · simp only [Nat.sub_self, List.replicate_zero, postfixParseFrom_nil]
        · simp only [List.map_cons, List.map_nil, postfixFoldDepth_singleton]
      | cons e₂ tail =>
        have hstep : postfixParseStep (e₁ :: e₂ :: tail) (.binary b) =
            some (.binary b e₂ e₁ :: tail) := by rfl
        have hlen' : (Expr.binary b e₂ e₁ :: tail).length = m := by
          simp only [List.length_cons] at hlen ⊢
          omega
        have hm_pos : 1 ≤ m := by simp only [List.length_cons] at hlen; omega
        obtain ⟨e, hparse, hdep⟩ := ih (.binary b e₂ e₁ :: tail) hlen' (List.cons_ne_nil _ _)
        refine ⟨e, ?_, ?_⟩
        · have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
          rw [hsub, List.replicate_succ, postfixParseFrom_cons, hstep]
          exact hparse
        · rw [hdep]
          simp only [List.map_cons, Expr.depth_binary, postfixFoldDepth_cons_cons]

/-- Stack-size invariant: `st.length + numBinary w = numLeaves w` after parsing `w`. -/
theorem postfixParse_stack_length_add_numBinary {w : List (Token L U B)} {st : List (Expr L U B)}
    (h : postfixParse w = some st) :
    st.length + numBinary w = numLeaves w := by
  suffices aux : ∀ (st₀ st₁ : List (Expr L U B)) (u : List (Token L U B)),
      postfixParseFrom st₀ u = some st₁ →
        st₁.length + numBinary u = st₀.length + numLeaves u by
    simpa only [List.length_nil, Nat.zero_add] using aux [] st w h
  intro st₀ st₁ u
  induction u generalizing st₀ with
  | nil =>
    intro h'
    simp only [postfixParseFrom_nil, Option.some.injEq] at h'
    subst h'
    simp only [numBinary_nil, numLeaves_nil, Nat.add_zero]
  | cons t tl ih =>
    intro h'
    simp only [postfixParseFrom_cons] at h'
    cases hstep : postfixParseStep st₀ t with
    | none => rw [hstep] at h'; exact nomatch h'
    | some st_mid =>
      rw [hstep] at h'
      have ih' := ih st_mid h'
      cases t with
      | leaf l =>
        simp only [postfixParseStep_leaf, Option.some.injEq] at hstep
        subst hstep
        simp only [List.length_cons, numBinary_cons, Token.isBinary_leaf, Bool.false_eq_true,
          ↓reduceIte, Nat.add_zero, numLeaves_cons, Token.isLeaf_leaf] at ih' ⊢
        omega
      | unary op =>
        cases st₀ with
        | nil => simp only [postfixParseStep, reduceCtorEq] at hstep
        | cons e rest =>
          simp only [postfixParseStep_unary_cons, Option.some.injEq] at hstep
          subst hstep
          simp only [List.length_cons, numBinary_cons, Token.isBinary_unary, Bool.false_eq_true,
            ↓reduceIte, Nat.add_zero, numLeaves_cons, Token.isLeaf_unary] at ih' ⊢
          omega
      | binary op =>
        cases st₀ with
        | nil => simp only [postfixParseStep, reduceCtorEq] at hstep
        | cons r rest =>
          cases rest with
          | nil => simp only [postfixParseStep, reduceCtorEq] at hstep
          | cons l tail =>
            simp only [postfixParseStep_binary_cons, Option.some.injEq] at hstep
            subst hstep
            simp only [List.length_cons, numBinary_cons, Token.isBinary_binary, ↓reduceIte,
              numLeaves_cons, Token.isLeaf_binary, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
            omega

/-- Every nonempty prefix `w` of a complete postfix expression `e.toPostfix` parses to a nonempty
tree stack `st` with `postfixFoldDepth (st.map Expr.depth) ≤ e.depth`. -/
theorem postfixParse_of_prefix_toPostfix {w : List (Token L U B)} {e : Expr L U B}
    (hwne : w ≠ []) (hpre : w <+: e.toPostfix) :
    ∃ st : List (Expr L U B),
      postfixParse w = some st ∧ st ≠ [] ∧ postfixFoldDepth (st.map Expr.depth) ≤ e.depth := by
  obtain ⟨v, hv⟩ := hpre
  have hfull := postfixParse_toPostfix e
  rw [← hv, postfixParse_append] at hfull
  cases hparse : postfixParse w with
  | none => rw [hparse] at hfull; exact nomatch hfull
  | some st =>
    rw [hparse] at hfull
    have hst_ne : st ≠ [] := by
      intro hnil
      subst hnil
      have ht := postfixStackTokens_of_parseFrom hparse
      simp only [postfixStackTokens_nil, List.nil_append] at ht
      exact hwne ht.symm
    obtain ⟨hle, _⟩ := postfixFoldDepth_le_of_parseFrom hst_ne hfull
    simp only [List.map_cons, List.map_nil, postfixFoldDepth_singleton] at hle
    exact ⟨st, rfl, hst_ne, hle⟩

end PostfixParse

/-! ### Depth-Only Postfix Stack State Machine -/

/-- Depth-only stack state for tracking Reverse Polish notation partial expressions
(Section 2.5, `main.tex:268`). -/
@[ext]
structure PostfixState where
  /-- Subtree depths on the RPN stack, top of stack at the head. -/
  stack : List ℕ
  /-- Number of binary operators seen so far. -/
  binaryCount : ℕ
  /-- Number of leaf tokens seen so far. -/
  leafCount : ℕ
  deriving DecidableEq, Repr

namespace PostfixState

variable {L : Type u} {U : Type v} {B : Type w}

/-- Initial empty postfix stack state. -/
def init : PostfixState :=
  ⟨[], 0, 0⟩

/-- Minimum completion depth of the current postfix stack (`postfixFoldDepth st.stack`). -/
def minDepth (st : PostfixState) : ℕ :=
  postfixFoldDepth st.stack

/-- Whether the postfix stack holds a single completed expression (`stack.length = 1`). -/
def isComplete (st : PostfixState) : Bool :=
  decide (st.stack.length = 1)

/-- Single-token transition of the depth-only postfix stack machine. -/
def step (st : PostfixState) : Token L U B → PostfixState
  | .leaf _ => ⟨0 :: st.stack, st.binaryCount, st.leafCount + 1⟩
  | .unary _ =>
    match st.stack with
    | d :: rest => ⟨(d + 1) :: rest, st.binaryCount, st.leafCount⟩
    | [] => st
  | .binary _ =>
    match st.stack with
    | d₁ :: d₂ :: rest => ⟨(max d₂ d₁ + 1) :: rest, st.binaryCount + 1, st.leafCount⟩
    | _ => ⟨st.stack, st.binaryCount + 1, st.leafCount⟩

/-- Run the depth-only postfix stack machine from a starting state `st`. -/
def runFrom (st : PostfixState) (w : List (Token L U B)) : PostfixState :=
  w.foldl step st

/-- Run the depth-only postfix stack machine from `init`. -/
def run (w : List (Token L U B)) : PostfixState :=
  runFrom init w

@[simp]
theorem minDepth_mk (s : List ℕ) (nb nl : ℕ) :
    (PostfixState.mk s nb nl).minDepth = postfixFoldDepth s := by rfl

@[simp]
theorem step_leaf (st : PostfixState) (l : L) :
    st.step (Token.leaf l : Token L U B) = ⟨0 :: st.stack, st.binaryCount, st.leafCount + 1⟩ := by
  rfl

@[simp]
theorem step_unary_cons (d : ℕ) (rest : List ℕ) (nb nl : ℕ) (op : U) :
    (PostfixState.mk (d :: rest) nb nl).step (Token.unary op : Token L U B) =
      ⟨(d + 1) :: rest, nb, nl⟩ := by rfl

@[simp]
theorem step_binary_cons (d₁ d₂ : ℕ) (rest : List ℕ) (nb nl : ℕ) (op : B) :
    (PostfixState.mk (d₁ :: d₂ :: rest) nb nl).step (Token.binary op : Token L U B) =
      ⟨(max d₂ d₁ + 1) :: rest, nb + 1, nl⟩ := by rfl

@[simp]
theorem runFrom_nil (st : PostfixState) :
    runFrom st ([] : List (Token L U B)) = st := by rfl

@[simp]
theorem runFrom_cons (st : PostfixState) (t : Token L U B) (w : List (Token L U B)) :
    runFrom st (t :: w) = runFrom (st.step t) w := by rfl

@[simp]
theorem runFrom_append (st : PostfixState) (w₁ w₂ : List (Token L U B)) :
    runFrom st (w₁ ++ w₂) = runFrom (runFrom st w₁) w₂ := by
  simp only [runFrom, List.foldl_append]

@[simp]
theorem run_nil : run ([] : List (Token L U B)) = init := by rfl

@[simp]
theorem run_cons (t : Token L U B) (w : List (Token L U B)) :
    run (t :: w) = runFrom (init.step t) w := by rfl

@[simp]
theorem init_stack : init.stack = [] := by rfl

@[simp]
theorem init_binaryCount : init.binaryCount = 0 := by rfl

@[simp]
theorem init_leafCount : init.leafCount = 0 := by rfl

@[simp]
theorem run_append (w₁ w₂ : List (Token L U B)) :
    run (w₁ ++ w₂) = runFrom (run w₁) w₂ := by
  simp only [run, runFrom_append]

theorem isComplete_iff (st : PostfixState) :
    st.isComplete = true ↔ st.stack.length = 1 := by
  simp only [isComplete, decide_eq_true_eq]

/-- Exact synchronization between the depth-only `PostfixState` machine and the full expression
stack parser `postfixParse`. -/
theorem run_eq_of_postfixParse {w : List (Token L U B)} {st : List (Expr L U B)}
    (h : postfixParse w = some st) :
    run w = ⟨st.map Expr.depth, numBinary w, numLeaves w⟩ := by
  suffices aux : ∀ (st₀ st₁ : List (Expr L U B)) (nb nl : ℕ) (u : List (Token L U B)),
      postfixParseFrom st₀ u = some st₁ →
        runFrom ⟨st₀.map Expr.depth, nb, nl⟩ u =
          ⟨st₁.map Expr.depth, nb + numBinary u, nl + numLeaves u⟩ by
    simpa only [run, init, List.map_nil, Nat.zero_add] using aux [] st 0 0 w h
  intro st₀ st₁ nb nl u
  induction u generalizing st₀ nb nl with
  | nil =>
    intro h'
    simp only [postfixParseFrom_nil, Option.some.injEq] at h'
    subst h'
    simp only [runFrom_nil, numBinary_nil, numLeaves_nil, Nat.add_zero]
  | cons t tl ih =>
    intro h'
    simp only [postfixParseFrom_cons] at h'
    cases hstep : postfixParseStep st₀ t with
    | none => rw [hstep] at h'; exact nomatch h'
    | some st_mid =>
      rw [hstep] at h'
      simp only [runFrom_cons]
      cases t with
      | leaf l =>
        simp only [postfixParseStep_leaf, Option.some.injEq] at hstep
        subst hstep
        have hstep_eq :
            PostfixState.step ⟨st₀.map Expr.depth, nb, nl⟩ (.leaf l : Token L U B) =
              ⟨(Expr.leaf l :: st₀).map Expr.depth, nb, nl + 1⟩ := by
          simp only [step_leaf, List.map_cons, Expr.depth_leaf]
        rw [hstep_eq, ih _ _ _ h']
        simp only [numBinary_cons, Token.isBinary_leaf, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero, numLeaves_cons, Token.isLeaf_leaf]
        refine PostfixState.ext rfl rfl ?_
        dsimp only
        omega
      | unary op =>
        cases st₀ with
        | nil => simp only [postfixParseStep, reduceCtorEq] at hstep
        | cons e rest =>
          simp only [postfixParseStep_unary_cons, Option.some.injEq] at hstep
          subst hstep
          have hstep_eq :
              PostfixState.step ⟨(e :: rest).map Expr.depth, nb, nl⟩ (.unary op : Token L U B) =
                ⟨(Expr.unary op e :: rest).map Expr.depth, nb, nl⟩ := by
            simp only [step, List.map_cons, Expr.depth_unary]
          rw [hstep_eq, ih _ _ _ h']
          simp only [numBinary_cons, Token.isBinary_unary, Bool.false_eq_true, ↓reduceIte,
            Nat.add_zero, numLeaves_cons, Token.isLeaf_unary]
      | binary op =>
        cases st₀ with
        | nil => simp only [postfixParseStep, reduceCtorEq] at hstep
        | cons r rest =>
          cases rest with
          | nil => simp only [postfixParseStep, reduceCtorEq] at hstep
          | cons l tail =>
            simp only [postfixParseStep_binary_cons, Option.some.injEq] at hstep
            subst hstep
            have hstep_eq :
                PostfixState.step ⟨(r :: l :: tail).map Expr.depth, nb, nl⟩
                  (.binary op : Token L U B) =
                  ⟨(Expr.binary op l r :: tail).map Expr.depth, nb + 1, nl⟩ := by
              simp only [step, List.map_cons, Expr.depth_binary]
            rw [hstep_eq, ih _ _ _ h']
            simp only [numBinary_cons, Token.isBinary_binary, ↓reduceIte,
              numLeaves_cons, Token.isLeaf_binary, Bool.false_eq_true, Nat.add_zero]
            refine PostfixState.ext rfl ?_ rfl
            dsimp only
            omega

/-- On any complete postfix expression `e.toPostfix`, the stack has singleton `[e.depth]`. -/
theorem run_toPostfix (e : Expr L U B) :
    run e.toPostfix = ⟨[e.depth], numBinary e.toPostfix, numLeaves e.toPostfix⟩ := by
  simpa only [List.map_cons, List.map_nil] using run_eq_of_postfixParse (postfixParse_toPostfix e)

/-- Exact minimum completion depth theorem for postfix partial strings when `[Nonempty B]`. -/
theorem minDepth_eq_min_of_postfixParse [Nonempty B] {w : List (Token L U B)}
    {st : List (Expr L U B)} (hne : st ≠ []) (h : postfixParse w = some st) :
    (∃ e : Expr L U B, w <+: e.toPostfix ∧ e.depth = (run w).minDepth) ∧
      (∀ e : Expr L U B, w <+: e.toPostfix → (run w).minDepth ≤ e.depth) := by
  have hrun := run_eq_of_postfixParse h
  constructor
  · obtain ⟨b⟩ := ‹Nonempty B›
    obtain ⟨e, hparse_comp, hdep⟩ := exists_binary_fold_completion b st hne
    have hfull : postfixParse (w ++ List.replicate (st.length - 1) (.binary b)) = some [e] := by
      rw [postfixParse_append, h]
      exact hparse_comp
    have hto := eq_toPostfix_of_postfixParse_singleton hfull
    refine ⟨e, ⟨List.replicate (st.length - 1) (.binary b), hto.symm⟩, ?_⟩
    rw [hrun, minDepth, hdep]
  · intro e hpre
    have hwne : w ≠ [] := by
      intro hnil
      subst hnil
      simp only [postfixParse, postfixParseFrom_nil, Option.some.injEq] at h
      exact hne h.symm
    obtain ⟨st', hparse', _, hle⟩ := postfixParse_of_prefix_toPostfix hwne hpre
    rw [h] at hparse'
    cases hparse'
    rw [hrun, minDepth]
    exact hle

end PostfixState

/-! ### Section 2.4 Literal Fixed-Depth Postfix Grammar -/

section PostfixGrammar

variable {L : Type u} {U : Type v} {B : Type w}

/-- Exact literal legal-token predicate of the Fixed-Depth Postfix Grammar (Section 2.4,
`main.tex:255-265`):
- First step (`w = []`): only leaf nodes are allowed.
- Subsequent steps (`w ≠ []`):
  - Unary operators: `num_leaves ≥ 1` and adding the unary operator keeps `minDepth ≤ N`.
  - Binary operators: `num_binary ≠ num_leaves - 1`.
  - Leaf nodes: adding the leaf node keeps `minDepth ≤ N`. -/
def postfixAllowed (N : ℕ) (w : List (Token L U B)) (t : Token L U B) : Prop :=
  if w = [] then
    t.isLeaf = true
  else
    let st := PostfixState.run w
    match t with
    | .unary _ => 1 ≤ st.leafCount ∧ (st.step t).minDepth ≤ N
    | .binary _ => st.binaryCount ≠ st.leafCount - 1
    | .leaf _ => (st.step t).minDepth ≤ N

/-- Left-to-right derivations under the literal Section 2.4 Fixed-Depth Postfix Grammar. -/
inductive PostfixGrammarDerives (N : ℕ) : List (Token L U B) → Prop
  | nil : PostfixGrammarDerives N []
  | snoc {w : List (Token L U B)} {t : Token L U B}
      (hw : PostfixGrammarDerives N w) (ht : postfixAllowed N w t) :
      PostfixGrammarDerives N (w ++ [t])

/-- Formal language of complete depth-`N` expressions accepted by the Section 2.4 Postfix
Grammar (stopping when complete with depth `N`, Section 3.1 `main.tex:357`). -/
def postfixGrammarLang (N : ℕ) : Language (Token L U B) :=
  { w | PostfixGrammarDerives N w ∧ (PostfixState.run w).isComplete = true ∧
      (PostfixState.run w).minDepth = N }

/-- Membership characterization for `postfixGrammarLang`. -/
theorem mem_postfixGrammarLang_iff (N : ℕ) (w : List (Token L U B)) :
    w ∈ postfixGrammarLang (L := L) (U := U) (B := B) N ↔
      PostfixGrammarDerives N w ∧ (PostfixState.run w).isComplete = true ∧
        (PostfixState.run w).minDepth = N := by rfl

/-- Step-0 rule of Section 2.4 (`main.tex:256`). -/
theorem postfixAllowed_nil_iff (N : ℕ) (t : Token L U B) :
    postfixAllowed N [] t ↔ t.isLeaf = true := by
  simp only [postfixAllowed, ↓reduceIte]

/-- Unary rule of Section 2.4 (`main.tex:260`). -/
theorem postfixAllowed_unary_of_ne_nil {N : ℕ} {w : List (Token L U B)} (hw : w ≠ []) (op : U) :
    postfixAllowed N w (.unary op) ↔
      1 ≤ (PostfixState.run w).leafCount ∧
        ((PostfixState.run w).step (.unary op : Token L U B)).minDepth ≤ N := by
  simp only [postfixAllowed, hw, ↓reduceIte]

/-- Binary rule of Section 2.4 (`main.tex:262`). -/
theorem postfixAllowed_binary_of_ne_nil {N : ℕ} {w : List (Token L U B)} (hw : w ≠ []) (op : B) :
    postfixAllowed N w (.binary op) ↔
      (PostfixState.run w).binaryCount ≠ (PostfixState.run w).leafCount - 1 := by
  simp only [postfixAllowed, hw, ↓reduceIte]

/-- Leaf rule of Section 2.4 (`main.tex:264`). -/
theorem postfixAllowed_leaf_of_ne_nil {N : ℕ} {w : List (Token L U B)} (hw : w ≠ []) (l : L) :
    postfixAllowed N w (.leaf l) ↔
      ((PostfixState.run w).step (.leaf l : Token L U B)).minDepth ≤ N := by
  simp only [postfixAllowed, hw, ↓reduceIte]

/-- Invariant of every literal Section 2.4 derivation: every derived word parses cleanly without
stack underflow, has `minDepth ≤ N`, and whenever nonempty has a nonempty tree stack. -/
theorem postfixGrammarDerives_invariant {N : ℕ} {w : List (Token L U B)}
    (hw : PostfixGrammarDerives N w) :
    ∃ st : List (Expr L U B),
      postfixParse w = some st ∧
        (w ≠ [] → st ≠ []) ∧
        (PostfixState.run w).minDepth ≤ N := by
  induction hw with
  | nil =>
    refine ⟨[], rfl, fun h ↦ (h rfl).elim, ?_⟩
    simp only [PostfixState.run_nil, PostfixState.init, PostfixState.minDepth,
      postfixFoldDepth_nil, Nat.zero_le]
  | @snoc w t hw ht ih =>
    obtain ⟨st, hparse, hne_imp, hmin⟩ := ih
    have hrun := PostfixState.run_eq_of_postfixParse hparse
    by_cases hw_nil : w = []
    · subst hw_nil
      rw [postfixAllowed_nil_iff] at ht
      cases t with
      | leaf l =>
        refine ⟨[.leaf l], ?_, fun _ ↦ List.cons_ne_nil _ _, ?_⟩
        · simp only [List.nil_append, postfixParse, postfixParseFrom_cons, postfixParseStep_leaf,
            postfixParseFrom_nil]
        · simp only [List.nil_append, PostfixState.run, PostfixState.runFrom_cons,
            PostfixState.init, PostfixState.step_leaf, PostfixState.runFrom_nil,
            PostfixState.minDepth, postfixFoldDepth_singleton, Nat.zero_le]
      | unary _ => simp only [Token.isLeaf_unary, Bool.false_eq_true] at ht
      | binary _ => simp only [Token.isLeaf_binary, Bool.false_eq_true] at ht
    · have hst_ne : st ≠ [] := hne_imp hw_nil
      have hcnt := postfixParse_stack_length_add_numBinary hparse
      cases t with
      | leaf l =>
        rw [postfixAllowed_leaf_of_ne_nil hw_nil] at ht
        refine ⟨.leaf l :: st, ?_, fun _ ↦ List.cons_ne_nil _ _, ?_⟩
        · rw [postfixParse_append, hparse]
          simp only [postfixParseFrom_cons, postfixParseStep_leaf, postfixParseFrom_nil]
        · simpa only [PostfixState.run_append, PostfixState.runFrom_cons,
            PostfixState.runFrom_nil] using ht
      | unary op =>
        rw [postfixAllowed_unary_of_ne_nil hw_nil] at ht
        cases st with
        | nil => exact (hst_ne rfl).elim
        | cons e rest =>
          refine ⟨.unary op e :: rest, ?_, fun _ ↦ List.cons_ne_nil _ _, ?_⟩
          · rw [postfixParse_append, hparse]
            simp only [postfixParseFrom_cons, postfixParseStep_unary_cons, postfixParseFrom_nil]
          · simpa only [PostfixState.run_append, PostfixState.runFrom_cons,
              PostfixState.runFrom_nil] using ht.2
      | binary op =>
        rw [postfixAllowed_binary_of_ne_nil hw_nil] at ht
        rw [hrun] at ht
        dsimp only at ht
        cases st with
        | nil => exact (hst_ne rfl).elim
        | cons r rest =>
          cases rest with
          | nil =>
            simp only [List.length_singleton] at hcnt
            omega
          | cons l tail =>
            refine ⟨.binary op l r :: tail, ?_, fun _ ↦ List.cons_ne_nil _ _, ?_⟩
            · rw [postfixParse_append, hparse]
              simp only [postfixParseFrom_cons, postfixParseStep_binary_cons, postfixParseFrom_nil]
            · have hparse' : postfixParse (w ++ [.binary op]) = some (.binary op l r :: tail) := by
                rw [postfixParse_append, hparse]
                simp only [postfixParseFrom_cons, postfixParseStep_binary_cons,
                  postfixParseFrom_nil]
              have hrun' := PostfixState.run_eq_of_postfixParse hparse'
              rw [hrun', PostfixState.minDepth]
              rw [hrun, PostfixState.minDepth] at hmin
              simpa only [List.map_cons, Expr.depth_binary, postfixFoldDepth_cons_cons] using hmin

/-- **Soundness of the Section 2.4 Postfix Grammar** (Abstract, §1, §2.4,
`main.tex:49,61,255`): every complete depth-`N` string generated by the postfix grammar is the
postfix serialization of a unique expression tree of exact depth `N`. -/
theorem postfixGrammar_sound {N : ℕ} {w : List (Token L U B)}
    (hw : w ∈ postfixGrammarLang N) :
    ∃! e : Expr L U B, e.depth = N ∧ e.toPostfix = w := by
  obtain ⟨hder, hcomp, hdep⟩ := hw
  obtain ⟨st, hparse, _, _⟩ := postfixGrammarDerives_invariant hder
  have hrun := PostfixState.run_eq_of_postfixParse hparse
  rw [PostfixState.isComplete_iff, hrun] at hcomp
  dsimp only at hcomp
  rw [List.length_map] at hcomp
  cases st with
  | nil => simp only [List.length_nil, Nat.zero_ne_one] at hcomp
  | cons e rest =>
    cases rest with
    | cons _ _ => simp only [List.length_cons, Nat.add_eq_right] at hcomp; omega
    | nil =>
      have hto := eq_toPostfix_of_postfixParse_singleton hparse
      rw [hrun, PostfixState.minDepth] at hdep
      simp only [List.map_cons, List.map_nil, postfixFoldDepth_singleton] at hdep
      refine ⟨e, ⟨hdep, hto⟩, ?_⟩
      rintro e' ⟨_, he'⟩
      exact Expr.toPostfix_injective (he'.trans hto.symm)

/-- **Completeness (Universality) of the Section 2.4 Postfix Grammar** (Abstract, §1, §2.4,
`main.tex:49,61,237,255`): every expression tree of exact depth `N` over ANY `(L, U, B)` has its
postfix serialization generated step-by-step by the Section 2.4 postfix grammar. -/
theorem postfixGrammar_complete {N : ℕ} (e : Expr L U B) (hdepth : e.depth = N) :
    e.toPostfix ∈ postfixGrammarLang N := by
  suffices hpre : ∀ w : List (Token L U B), w <+: e.toPostfix → PostfixGrammarDerives N w by
    refine ⟨hpre e.toPostfix (List.prefix_refl _), ?_, ?_⟩
    · rw [PostfixState.isComplete_iff, PostfixState.run_toPostfix]
      rfl
    · rw [PostfixState.run_toPostfix, PostfixState.minDepth]
      simpa only [postfixFoldDepth_singleton] using hdepth
  intro w
  induction w using List.reverseRecOn with
  | nil => intro _; exact .nil
  | append_singleton w t ih =>
    intro hwt
    have hw : w <+: e.toPostfix := List.IsPrefix.trans (List.prefix_append w [t]) hwt
    refine .snoc (ih hw) ?_
    cases w with
    | nil =>
      rw [postfixAllowed_nil_iff]
      obtain ⟨st, hparse, _, _⟩ := postfixParse_of_prefix_toPostfix (List.cons_ne_nil t []) hwt
      cases t with
      | leaf _ => exact Token.isLeaf_leaf _
      | unary _ => simp only [postfixParse, postfixParseFrom_cons,
          postfixParseStep, reduceCtorEq] at hparse
      | binary _ => simp only [postfixParse, postfixParseFrom_cons,
          postfixParseStep, reduceCtorEq] at hparse
    | cons t₀ ws =>
      have hwne : t₀ :: ws ≠ [] := List.cons_ne_nil _ _
      obtain ⟨st, hparse, hst_ne, _⟩ := postfixParse_of_prefix_toPostfix hwne hw
      obtain ⟨st', hparse', _, hle'⟩ :=
        postfixParse_of_prefix_toPostfix (List.append_ne_nil_of_left_ne_nil hwne _) hwt
      have hrun := PostfixState.run_eq_of_postfixParse hparse
      have hrun' := PostfixState.run_eq_of_postfixParse hparse'
      have hcnt := postfixParse_stack_length_add_numBinary hparse
      have hstep_min : ((PostfixState.run (t₀ :: ws)).step t).minDepth ≤ N := by
        have hEq : (PostfixState.run (t₀ :: ws)).step t = PostfixState.run (t₀ :: ws ++ [t]) := by
          simp only [PostfixState.run_append, PostfixState.runFrom_cons, PostfixState.runFrom_nil]
        rw [hEq, hrun', PostfixState.minDepth]
        dsimp only
        omega
      cases t with
      | leaf l =>
        rw [postfixAllowed_leaf_of_ne_nil hwne]
        exact hstep_min
      | unary op =>
        rw [postfixAllowed_unary_of_ne_nil hwne]
        refine ⟨?_, hstep_min⟩
        rw [hrun]
        dsimp only
        have hpos : 0 < st.length := List.length_pos_of_ne_nil hst_ne
        omega
      | binary op =>
        rw [postfixAllowed_binary_of_ne_nil hwne]
        rw [hrun]
        dsimp only
        rw [postfixParse_append, hparse] at hparse'
        simp only [postfixParseFrom_cons] at hparse'
        cases st with
        | nil => exact (hst_ne rfl).elim
        | cons r rest =>
          cases rest with
          | nil => simp only [postfixParseStep, reduceCtorEq] at hparse'
          | cons l tail =>
            simp only [List.length_cons] at hcnt
            omega

/-- **Exact Language Characterization of the Section 2.4 Postfix Grammar**:
the set of complete depth-`N` expressions generated by the postfix grammar is identically
`postfixDepthLang N`. -/
theorem postfixGrammarLang_eq_postfixDepthLang (N : ℕ) :
    postfixGrammarLang (L := L) (U := U) (B := B) N = postfixDepthLang N := by
  ext w
  rw [mem_postfixGrammarLang_iff, mem_postfixDepthLang_iff]
  constructor
  · intro hw
    obtain ⟨e, he, _⟩ := postfixGrammar_sound hw
    exact ⟨e, he⟩
  · rintro ⟨e, hdepth, rfl⟩
    exact postfixGrammar_complete e hdepth

/-- Once a postfix derivation reaches a complete depth-`N` expression (`stack = [N]`), NO further
token is allowed by the Section 2.4 grammar. -/
theorem not_postfixAllowed_of_mem_lang {N : ℕ} {w : List (Token L U B)}
    (hw : w ∈ postfixGrammarLang N) (t : Token L U B) :
    ¬ postfixAllowed N w t := by
  obtain ⟨e, ⟨hdep, rfl⟩, _⟩ := postfixGrammar_sound hw
  have hwne : e.toPostfix ≠ [] := e.toPostfix_ne_nil
  have hrun := PostfixState.run_toPostfix e
  have hcnt := e.numLeaves_toPostfix_eq_numBinary_add_one
  cases t with
  | leaf l =>
    rw [postfixAllowed_leaf_of_ne_nil hwne, hrun, PostfixState.step_leaf, PostfixState.minDepth]
    simp only [postfixFoldDepth_zero_cons, postfixFoldDepth_singleton]
    omega
  | unary op =>
    rw [postfixAllowed_unary_of_ne_nil hwne, hrun]
    rintro ⟨_, hle⟩
    simp only [PostfixState.step, PostfixState.minDepth, postfixFoldDepth_singleton] at hle
    omega
  | binary op =>
    rw [postfixAllowed_binary_of_ne_nil hwne, hrun]
    dsimp only
    omega

/-- **Terminal-state characterization for Section 2.4 Postfix Grammar**:
assuming `[Nonempty L]` and (`N = 0` or `Nonempty B`), a derived postfix string has no legal next
token iff it is a complete expression of exact depth `N`. -/
theorem postfixGrammar_terminal_iff_complete [Nonempty L] {N : ℕ}
    (hB : N = 0 ∨ Nonempty B) {w : List (Token L U B)}
    (hw : PostfixGrammarDerives N w) :
    (∀ t : Token L U B, ¬ postfixAllowed N w t) ↔ w ∈ postfixGrammarLang N := by
  constructor
  · intro hterm
    obtain ⟨st, hparse, hne_imp, hmin⟩ := postfixGrammarDerives_invariant hw
    have hrun := PostfixState.run_eq_of_postfixParse hparse
    have hcnt := postfixParse_stack_length_add_numBinary hparse
    by_cases hw_nil : w = []
    · subst hw_nil
      obtain ⟨l⟩ := ‹Nonempty L›
      exact (hterm (.leaf l) ((postfixAllowed_nil_iff N _).mpr (Token.isLeaf_leaf l))).elim
    · have hst_ne : st ≠ [] := hne_imp hw_nil
      cases st with
      | nil => exact (hst_ne rfl).elim
      | cons e₁ rest =>
        cases rest with
        | nil =>
          refine ⟨hw, ?_, ?_⟩
          · rw [PostfixState.isComplete_iff, hrun]
            simp only [List.length_map, List.length_singleton]
          · rw [hrun, PostfixState.minDepth] at hmin ⊢
            simp only [List.map_cons, List.map_nil, postfixFoldDepth_singleton] at hmin ⊢
            by_contra hne_dep
            have hlt : e₁.depth < N := by omega
            obtain ⟨l⟩ := ‹Nonempty L›
            apply hterm (.leaf l)
            rw [postfixAllowed_leaf_of_ne_nil hw_nil, hrun, PostfixState.step_leaf,
              PostfixState.minDepth]
            simp only [List.map_cons, List.map_nil, postfixFoldDepth_zero_cons,
              postfixFoldDepth_singleton]
            omega
        | cons e₂ tail =>
          exfalso
          rcases hB with rfl | hBne
          · rw [hrun, PostfixState.minDepth] at hmin
            simp only [List.map_cons, postfixFoldDepth_cons_cons] at hmin
            have hpos := head_add_length_le_postfixFoldDepth (max e₂.depth e₁.depth + 1)
              (tail.map Expr.depth)
            omega
          · obtain ⟨b⟩ := hBne
            apply hterm (.binary b)
            rw [postfixAllowed_binary_of_ne_nil hw_nil, hrun]
            dsimp only
            simp only [List.length_cons] at hcnt
            omega
  · intro hmem t
    exact not_postfixAllowed_of_mem_lang hmem t

/-- **Termination Length Bound for Section 2.4 Postfix Grammar**:
assuming `N = 0 ∨ Nonempty B`, every partial derivation has length at most `2 ^ (N + 1) - 1`. -/
theorem postfixGrammar_length_le {N : ℕ} (hB : N = 0 ∨ Nonempty B) {w : List (Token L U B)}
    (hw : PostfixGrammarDerives N w) : w.length ≤ 2 ^ (N + 1) - 1 := by
  by_cases hw_nil : w = []
  · subst hw_nil; simp only [List.length_nil, Nat.zero_le]
  · obtain ⟨st, hparse, hne_imp, hmin⟩ := postfixGrammarDerives_invariant hw
    have hst_ne : st ≠ [] := hne_imp hw_nil
    rcases hB with rfl | hBne
    · have hrun := PostfixState.run_eq_of_postfixParse hparse
      rw [hrun, PostfixState.minDepth] at hmin
      cases st with
      | nil => exact (hst_ne rfl).elim
      | cons e rest =>
        cases rest with
        | nil =>
          simp only [List.map_cons, List.map_nil, postfixFoldDepth_singleton,
            Nat.le_zero] at hmin
          have hto := eq_toPostfix_of_postfixParse_singleton hparse
          rw [← hto, Expr.toPostfix_length]
          have hbound := e.size_add_one_le_two_pow_depth_add_one
          rw [hmin] at hbound
          omega
        | cons e₂ tail =>
          simp only [List.map_cons, postfixFoldDepth_cons_cons] at hmin
          have hpos := head_add_length_le_postfixFoldDepth (max e₂.depth e.depth + 1)
            (tail.map Expr.depth)
          omega
    · have : Nonempty B := hBne
      obtain ⟨⟨e, ⟨v, hv⟩, hdep⟩, _⟩ := PostfixState.minDepth_eq_min_of_postfixParse hst_ne hparse
      have hlen : w.length ≤ e.size := by
        have := congrArg List.length hv
        rw [List.length_append, Expr.toPostfix_length] at this
        omega
      have hbound := e.size_add_one_le_two_pow_depth_add_one
      have hpow : 2 ^ (e.depth + 1) ≤ 2 ^ (N + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- **Dead-End Freedom (Strong Faultlessness) of the Section 2.4 Postfix Grammar**
(Abstract, §1.1, §2.4, `main.tex:49,68,255`):
assuming `[Nonempty L]` and (`N = 0` or `Nonempty B`), every partial derivation can be extended
via legal grammar moves to a complete depth-`N` expression. -/
theorem postfixGrammar_no_dead_ends [Nonempty L] {N : ℕ} (hB : N = 0 ∨ Nonempty B)
    {w : List (Token L U B)} (hw : PostfixGrammarDerives N w) :
    ∃ v : List (Token L U B), w ++ v ∈ postfixGrammarLang N := by
  generalize hfuel : 2 ^ (N + 1) - w.length = k
  induction k using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    by_cases hc : w ∈ postfixGrammarLang N
    · exact ⟨[], by simpa only [List.append_nil] using hc⟩
    · have hnotTerm : ¬ ∀ t : Token L U B, ¬ postfixAllowed N w t := by
        intro hterm
        exact hc ((postfixGrammar_terminal_iff_complete hB hw).mp hterm)
      push Not at hnotTerm
      obtain ⟨t, ht⟩ := hnotTerm
      have hw' : PostfixGrammarDerives N (w ++ [t]) := .snoc hw ht
      have hlen' : (w ++ [t]).length ≤ 2 ^ (N + 1) - 1 := postfixGrammar_length_le hB hw'
      simp only [List.length_append, List.length_singleton] at hlen'
      have hpow : 1 ≤ 2 ^ (N + 1) := Nat.one_le_two_pow
      obtain ⟨v, hv⟩ := ih (2 ^ (N + 1) - (w ++ [t]).length) (by
        simp only [List.length_append, List.length_singleton]; omega) hw' rfl
      exact ⟨t :: v, by simpa only [List.append_assoc, List.singleton_append] using hv⟩

end PostfixGrammar

end Papers.arxiv_2410_08137
