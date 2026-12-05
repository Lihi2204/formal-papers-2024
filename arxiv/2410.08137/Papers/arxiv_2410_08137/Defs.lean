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

public import Mathlib.Computability.Language
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum

/-!
# Expression Trees, Tokens, and Prefix/Postfix Serializations

Core definitions and foundational properties for Edward Finkelstein's paper
*Generalized Fixed-Depth Prefix and Postfix Symbolic Regression Grammars* (`arXiv:2410.08137`),
covering Sections 1, 2.1, and 2.2 (`main.tex:54-73, 155-196, 235-238`).

## Main definitions

- `Papers.arxiv_2410_08137.Token`: token alphabet of leaves (`L`), unary operators (`U`), and
  binary operators (`B`).
- `Papers.arxiv_2410_08137.Expr`: symbolic expression trees over `(L, U, B)` with `depth`,
  `size`, `mirror`, and semantic `eval`.
- `Papers.arxiv_2410_08137.Expr.toPrefix` and `Papers.arxiv_2410_08137.Expr.toPostfix`:
  pre-order (Polish) and post-order (Reverse Polish) token serializations.
- `Papers.arxiv_2410_08137.prefixDepthLang` and `Papers.arxiv_2410_08137.postfixDepthLang`:
  the formal languages (`Language (Token L U B)`) of valid prefix and postfix expressions of
  exact depth `N`.

## Main results

- `card_token`: $N_T = N_U + N_B + N_L$ (`main.tex:238`).
- `toPrefix_injective` and `toPostfix_injective`: parenthesis-free unique parseability of prefix
  and postfix expressions (`main.tex:64`).
- `toPrefix_prefix_free` and `toPostfix_extend_unary` / `toPostfix_extend_binary`: prefix
  expressions cannot be extended without modifying a leaf, whereas postfix expressions expand
  upward from the root (`main.tex:196`).
- `size_le_two_pow_depth_add_one_sub_one`: every expression tree of depth `d` has size at most
  `2 ^ (d + 1) - 1`.
- `prefixDepthEquivPostfixDepth`: canonical bijection between fixed-depth prefix and postfix
  languages.
-/

public section

namespace Papers.arxiv_2410_08137

universe u v w

/-- A symbolic regression token: a leaf operand (`L`), a unary operator (`U`), or a binary
operator (`B`), following Section 1 (`main.tex:56-60`) and Section 2.2 (`main.tex:238`). -/
inductive Token (L : Type u) (U : Type v) (B : Type w) : Type max u v w
  | leaf (l : L) : Token L U B
  | unary (u : U) : Token L U B
  | binary (b : B) : Token L U B
  deriving DecidableEq, Repr

namespace Token

variable {L : Type u} {U : Type v} {B : Type w}

/-- Equivalence between `Token L U B` and `(U ⊕ B) ⊕ L`, matching `N_T = N_U + N_B + N_L`. -/
def equivSum : Token L U B ≃ (U ⊕ B) ⊕ L where
  toFun
    | .leaf l => Sum.inr l
    | .unary op => Sum.inl (Sum.inl op)
    | .binary op => Sum.inl (Sum.inr op)
  invFun
    | Sum.inr l => .leaf l
    | Sum.inl (Sum.inl op) => .unary op
    | Sum.inl (Sum.inr op) => .binary op
  left_inv t := by cases t <;> rfl
  right_inv s := by rcases s with (op | op) | l <;> rfl

instance instFintype [Fintype L] [Fintype U] [Fintype B] : Fintype (Token L U B) :=
  Fintype.ofEquiv ((U ⊕ B) ⊕ L) equivSum.symm

/-- Total number of tokens equals `N_U + N_B + N_L` (Section 2.2, `main.tex:238`). -/
theorem card_token [Fintype L] [Fintype U] [Fintype B] :
    Fintype.card (Token L U B) = Fintype.card U + Fintype.card B + Fintype.card L := by
  calc
    Fintype.card (Token L U B) = Fintype.card ((U ⊕ B) ⊕ L) := Fintype.card_congr equivSum
    _ = Fintype.card U + Fintype.card B + Fintype.card L := by
      simp only [Fintype.card_sum]

/-- Arity of a token: `0` for leaves, `1` for unary operators, `2` for binary operators. -/
def arity : Token L U B → ℕ
  | .leaf _ => 0
  | .unary _ => 1
  | .binary _ => 2

@[simp]
theorem arity_leaf (l : L) : (Token.leaf l : Token L U B).arity = 0 := by rfl

@[simp]
theorem arity_unary (op : U) : (Token.unary op : Token L U B).arity = 1 := by rfl

@[simp]
theorem arity_binary (op : B) : (Token.binary op : Token L U B).arity = 2 := by rfl

/-- Boolean test for whether a token is a leaf node. -/
def isLeaf : Token L U B → Bool
  | .leaf _ => true
  | _ => false

/-- Boolean test for whether a token is a unary operator. -/
def isUnary : Token L U B → Bool
  | .unary _ => true
  | _ => false

/-- Boolean test for whether a token is a binary operator. -/
def isBinary : Token L U B → Bool
  | .binary _ => true
  | _ => false

@[simp]
theorem isLeaf_leaf (l : L) : (Token.leaf l : Token L U B).isLeaf = true := by rfl

@[simp]
theorem isLeaf_unary (op : U) : (Token.unary op : Token L U B).isLeaf = false := by rfl

@[simp]
theorem isLeaf_binary (op : B) : (Token.binary op : Token L U B).isLeaf = false := by rfl

@[simp]
theorem isUnary_leaf (l : L) : (Token.leaf l : Token L U B).isUnary = false := by rfl

@[simp]
theorem isUnary_unary (op : U) : (Token.unary op : Token L U B).isUnary = true := by rfl

@[simp]
theorem isUnary_binary (op : B) : (Token.binary op : Token L U B).isUnary = false := by rfl

@[simp]
theorem isBinary_leaf (l : L) : (Token.leaf l : Token L U B).isBinary = false := by rfl

@[simp]
theorem isBinary_unary (op : U) : (Token.unary op : Token L U B).isBinary = false := by rfl

@[simp]
theorem isBinary_binary (op : B) : (Token.binary op : Token L U B).isBinary = true := by rfl

end Token

section TokenCounts

variable {L : Type u} {U : Type v} {B : Type w}

/-- Number of leaf tokens in a token list (`num_leaves` in Sections 2.3–2.4). -/
def numLeaves (w : List (Token L U B)) : ℕ :=
  w.countP Token.isLeaf

/-- Number of unary operator tokens in a token list. -/
def numUnary (w : List (Token L U B)) : ℕ :=
  w.countP Token.isUnary

/-- Number of binary operator tokens in a token list (`num_binary` in Sections 2.3–2.4). -/
def numBinary (w : List (Token L U B)) : ℕ :=
  w.countP Token.isBinary

@[simp]
theorem numLeaves_nil : numLeaves ([] : List (Token L U B)) = 0 := by rfl

@[simp]
theorem numUnary_nil : numUnary ([] : List (Token L U B)) = 0 := by rfl

@[simp]
theorem numBinary_nil : numBinary ([] : List (Token L U B)) = 0 := by rfl

@[simp]
theorem numLeaves_cons (t : Token L U B) (w : List (Token L U B)) :
    numLeaves (t :: w) = numLeaves w + if t.isLeaf then 1 else 0 := by
  simp only [numLeaves, List.countP_cons]

@[simp]
theorem numUnary_cons (t : Token L U B) (w : List (Token L U B)) :
    numUnary (t :: w) = numUnary w + if t.isUnary then 1 else 0 := by
  simp only [numUnary, List.countP_cons]

@[simp]
theorem numBinary_cons (t : Token L U B) (w : List (Token L U B)) :
    numBinary (t :: w) = numBinary w + if t.isBinary then 1 else 0 := by
  simp only [numBinary, List.countP_cons]

@[simp]
theorem numLeaves_append (w₁ w₂ : List (Token L U B)) :
    numLeaves (w₁ ++ w₂) = numLeaves w₁ + numLeaves w₂ := by
  simp only [numLeaves, List.countP_append]

@[simp]
theorem numUnary_append (w₁ w₂ : List (Token L U B)) :
    numUnary (w₁ ++ w₂) = numUnary w₁ + numUnary w₂ := by
  simp only [numUnary, List.countP_append]

@[simp]
theorem numBinary_append (w₁ w₂ : List (Token L U B)) :
    numBinary (w₁ ++ w₂) = numBinary w₁ + numBinary w₂ := by
  simp only [numBinary, List.countP_append]

/-- Every token list decomposes by length into its counts of leaves, unary, and binary tokens. -/
theorem length_eq_numLeaves_add_numUnary_add_numBinary (w : List (Token L U B)) :
    w.length = numLeaves w + numUnary w + numBinary w := by
  induction w with
  | nil => simp only [List.length_nil, numLeaves_nil, numUnary_nil, numBinary_nil, Nat.add_zero]
  | cons t tl ih =>
    cases t <;> simp only [List.length_cons, numLeaves_cons, numUnary_cons, numBinary_cons,
      Token.isLeaf_leaf, Token.isLeaf_unary, Token.isLeaf_binary,
      Token.isUnary_leaf, Token.isUnary_unary, Token.isUnary_binary,
      Token.isBinary_leaf, Token.isBinary_unary, Token.isBinary_binary,
      ↓reduceIte, Bool.false_eq_true] <;> omega

end TokenCounts

/-- A rooted symbolic expression tree built from leaf operands (`L`), unary operators (`U`), and
binary operators (`B`), following Sections 1 and 2 (`main.tex:55-64, 155-196`). -/
inductive Expr (L : Type u) (U : Type v) (B : Type w) : Type max u v w
  | leaf (l : L) : Expr L U B
  | unary (u : U) (arg : Expr L U B) : Expr L U B
  | binary (b : B) (left right : Expr L U B) : Expr L U B
  deriving DecidableEq, Repr

namespace Expr

variable {L : Type u} {U : Type v} {B : Type w}

/-- Depth (height, measured in edges from root to deepest leaf) of an expression tree.
A single leaf has depth `0` (matching Section 2.3, `main.tex:240`, and Tables 1–2). -/
def depth : Expr L U B → ℕ
  | .leaf _ => 0
  | .unary _ e => e.depth + 1
  | .binary _ l r => max l.depth r.depth + 1

@[simp]
theorem depth_leaf (l : L) : (Expr.leaf l : Expr L U B).depth = 0 := by rfl

@[simp]
theorem depth_unary (op : U) (e : Expr L U B) : (Expr.unary op e).depth = e.depth + 1 := by rfl

@[simp]
theorem depth_binary (op : B) (l r : Expr L U B) :
    (Expr.binary op l r).depth = max l.depth r.depth + 1 := by rfl

/-- Total number of nodes (tokens) in an expression tree. -/
def size : Expr L U B → ℕ
  | .leaf _ => 1
  | .unary _ e => e.size + 1
  | .binary _ l r => l.size + r.size + 1

@[simp]
theorem size_leaf (l : L) : (Expr.leaf l : Expr L U B).size = 1 := by rfl

@[simp]
theorem size_unary (op : U) (e : Expr L U B) : (Expr.unary op e).size = e.size + 1 := by rfl

@[simp]
theorem size_binary (op : B) (l r : Expr L U B) :
    (Expr.binary op l r).size = l.size + r.size + 1 := by rfl

/-- Every expression tree has at least one node. -/
theorem size_pos (e : Expr L U B) : 0 < e.size := by
  cases e <;> simp only [size_leaf, size_unary, size_binary] <;> omega

/-- An expression tree's depth is strictly less than its number of nodes. -/
theorem depth_lt_size (e : Expr L U B) : e.depth < e.size := by
  induction e with
  | leaf _ => simp only [depth_leaf, size_leaf, Nat.zero_lt_one]
  | unary _ e ih =>
    simp only [depth_unary, size_unary]
    omega
  | binary _ l r ihl ihr =>
    simp only [depth_binary, size_binary]
    have hl := l.size_pos
    have hr := r.size_pos
    omega

/-- Upper bound on the size of a tree of depth `d`: `e.size + 1 ≤ 2 ^ (e.depth + 1)`
(equivalently `e.size ≤ 2 ^ (e.depth + 1) - 1`). -/
theorem size_add_one_le_two_pow_depth_add_one (e : Expr L U B) :
    e.size + 1 ≤ 2 ^ (e.depth + 1) := by
  induction e with
  | leaf _ => simp only [size_leaf, depth_leaf, Nat.zero_add, pow_one, le_refl]
  | unary _ e ih =>
    simp only [size_unary, depth_unary, pow_succ]
    have hpow : 1 ≤ 2 ^ (e.depth + 1) := Nat.one_le_two_pow
    omega
  | binary _ l r ihl ihr =>
    simp only [size_binary, depth_binary, pow_succ]
    have hl : 2 ^ (l.depth + 1) ≤ 2 ^ (max l.depth r.depth + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (le_max_left _ _) 1)
    have hr : 2 ^ (r.depth + 1) ≤ 2 ^ (max l.depth r.depth + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (le_max_right _ _) 1)
    omega

/-- Size bound in subtraction form: `e.size ≤ 2 ^ (e.depth + 1) - 1`. -/
theorem size_le_two_pow_depth_add_one_sub_one (e : Expr L U B) :
    e.size ≤ 2 ^ (e.depth + 1) - 1 := by
  have h := e.size_add_one_le_two_pow_depth_add_one
  omega

/-- Semantic evaluation of a symbolic expression tree into any target carrier `α`
(Section 1, `main.tex:55-60`). -/
def eval {α : Type*} (evalL : L → α) (evalU : U → α → α) (evalB : B → α → α → α) :
    Expr L U B → α
  | .leaf l => evalL l
  | .unary op e => evalU op (e.eval evalL evalU evalB)
  | .binary op l r => evalB op (l.eval evalL evalU evalB) (r.eval evalL evalU evalB)

@[simp]
theorem eval_leaf {α : Type*} (evalL : L → α) (evalU : U → α → α) (evalB : B → α → α → α)
    (l : L) : (Expr.leaf l : Expr L U B).eval evalL evalU evalB = evalL l := by rfl

@[simp]
theorem eval_unary {α : Type*} (evalL : L → α) (evalU : U → α → α) (evalB : B → α → α → α)
    (op : U) (e : Expr L U B) :
    (Expr.unary op e).eval evalL evalU evalB = evalU op (e.eval evalL evalU evalB) := by rfl

@[simp]
theorem eval_binary {α : Type*} (evalL : L → α) (evalU : U → α → α) (evalB : B → α → α → α)
    (op : B) (l r : Expr L U B) :
    (Expr.binary op l r).eval evalL evalU evalB =
      evalB op (l.eval evalL evalU evalB) (r.eval evalL evalU evalB) := by rfl

/-- Left-right mirror reflection of an expression tree, swapping children at every binary node. -/
def mirror : Expr L U B → Expr L U B
  | .leaf l => .leaf l
  | .unary op e => .unary op e.mirror
  | .binary op l r => .binary op r.mirror l.mirror

@[simp]
theorem mirror_leaf (l : L) : (Expr.leaf l : Expr L U B).mirror = .leaf l := by rfl

@[simp]
theorem mirror_unary (op : U) (e : Expr L U B) :
    (Expr.unary op e).mirror = .unary op e.mirror := by rfl

@[simp]
theorem mirror_binary (op : B) (l r : Expr L U B) :
    (Expr.binary op l r).mirror = .binary op r.mirror l.mirror := by rfl

@[simp]
theorem mirror_mirror (e : Expr L U B) : e.mirror.mirror = e := by
  induction e with
  | leaf _ => rfl
  | unary _ _ ih => simp only [mirror_unary, ih]
  | binary _ _ _ ihl ihr => simp only [mirror_binary, ihl, ihr]

@[simp]
theorem depth_mirror (e : Expr L U B) : e.mirror.depth = e.depth := by
  induction e with
  | leaf _ => rfl
  | unary _ _ ih => simp only [mirror_unary, depth_unary, ih]
  | binary _ _ _ ihl ihr =>
    simp only [mirror_binary, depth_binary, ihl, ihr, max_comm]

@[simp]
theorem size_mirror (e : Expr L U B) : e.mirror.size = e.size := by
  induction e with
  | leaf _ => rfl
  | unary _ _ ih => simp only [mirror_unary, size_unary, ih]
  | binary _ _ _ ihl ihr =>
    simp only [mirror_binary, size_binary, ihl, ihr]
    omega

/-- Pre-order (Polish / prefix) serialization of an expression tree
(Section 2.1, `main.tex:155-194`). -/
def toPrefix : Expr L U B → List (Token L U B)
  | .leaf l => [.leaf l]
  | .unary op e => .unary op :: e.toPrefix
  | .binary op l r => .binary op :: (l.toPrefix ++ r.toPrefix)

@[simp]
theorem toPrefix_leaf (l : L) : (Expr.leaf l : Expr L U B).toPrefix = [.leaf l] := by rfl

@[simp]
theorem toPrefix_unary (op : U) (e : Expr L U B) :
    (Expr.unary op e).toPrefix = .unary op :: e.toPrefix := by rfl

@[simp]
theorem toPrefix_binary (op : B) (l r : Expr L U B) :
    (Expr.binary op l r).toPrefix = .binary op :: (l.toPrefix ++ r.toPrefix) := by rfl

/-- Post-order (Reverse Polish / postfix) serialization of an expression tree
(Section 2.1, `main.tex:155-194`). -/
def toPostfix : Expr L U B → List (Token L U B)
  | .leaf l => [.leaf l]
  | .unary op e => e.toPostfix ++ [.unary op]
  | .binary op l r => l.toPostfix ++ r.toPostfix ++ [.binary op]

@[simp]
theorem toPostfix_leaf (l : L) : (Expr.leaf l : Expr L U B).toPostfix = [.leaf l] := by rfl

@[simp]
theorem toPostfix_unary (op : U) (e : Expr L U B) :
    (Expr.unary op e).toPostfix = e.toPostfix ++ [.unary op] := by rfl

@[simp]
theorem toPostfix_binary (op : B) (l r : Expr L U B) :
    (Expr.binary op l r).toPostfix = l.toPostfix ++ r.toPostfix ++ [.binary op] := by rfl

@[simp]
theorem toPrefix_length (e : Expr L U B) : e.toPrefix.length = e.size := by
  induction e with
  | leaf _ => rfl
  | unary _ _ ih => simp only [toPrefix_unary, List.length_cons, size_unary, ih]
  | binary _ _ _ ihl ihr =>
    simp only [toPrefix_binary, List.length_cons, List.length_append, size_binary, ihl, ihr]

@[simp]
theorem toPostfix_length (e : Expr L U B) : e.toPostfix.length = e.size := by
  induction e with
  | leaf _ => rfl
  | unary _ _ ih => simp only [toPostfix_unary, List.length_append, List.length_singleton,
      size_unary, ih]
  | binary _ _ _ ihl ihr =>
    simp only [toPostfix_binary, List.length_append, List.length_singleton, size_binary, ihl, ihr]

/-- Every prefix serialization is nonempty. -/
theorem toPrefix_ne_nil (e : Expr L U B) : e.toPrefix ≠ [] := by
  cases e <;> simp only [toPrefix_leaf, toPrefix_unary, toPrefix_binary, ne_eq,
    List.cons_ne_nil, not_false_eq_true]

/-- Every postfix serialization is nonempty. -/
theorem toPostfix_ne_nil (e : Expr L U B) : e.toPostfix ≠ [] := by
  cases e <;> simp only [toPostfix_leaf, toPostfix_unary, toPostfix_binary, ne_eq,
    List.cons_ne_nil, List.append_eq_nil_iff, not_and, not_false_eq_true, implies_true]

/-- Reversing the postfix serialization produces the prefix serialization of the mirrored tree. -/
theorem toPostfix_reverse_eq_toPrefix_mirror (e : Expr L U B) :
    e.toPostfix.reverse = e.mirror.toPrefix := by
  induction e with
  | leaf _ => rfl
  | unary _ _ ih =>
    simp only [toPostfix_unary, List.reverse_append, List.reverse_singleton,
      List.singleton_append, mirror_unary, toPrefix_unary, ih]
  | binary _ _ _ ihl ihr =>
    simp only [toPostfix_binary, List.reverse_append, List.reverse_singleton,
      List.singleton_append, mirror_binary, toPrefix_binary, ihl, ihr]

/-- Reversing the prefix serialization produces the postfix serialization of the mirrored tree. -/
theorem toPrefix_reverse_eq_toPostfix_mirror (e : Expr L U B) :
    e.toPrefix.reverse = e.mirror.toPostfix := by
  have h := e.mirror.toPostfix_reverse_eq_toPrefix_mirror
  rw [mirror_mirror] at h
  rw [← h, List.reverse_reverse]

/-- Leaf and binary counts of a prefix serialization satisfy `numLeaves = numBinary + 1`. -/
theorem numLeaves_toPrefix_eq_numBinary_add_one (e : Expr L U B) :
    numLeaves e.toPrefix = numBinary e.toPrefix + 1 := by
  induction e with
  | leaf _ => simp only [toPrefix_leaf, numLeaves_cons, numLeaves_nil, Token.isLeaf_leaf,
      ↓reduceIte, numBinary_cons, numBinary_nil, Token.isBinary_leaf, Bool.false_eq_true]
  | unary _ _ ih =>
    simp only [toPrefix_unary, numLeaves_cons, Token.isLeaf_unary, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero, numBinary_cons, Token.isBinary_unary]
    exact ih
  | binary _ _ _ ihl ihr =>
    simp only [toPrefix_binary, numLeaves_cons, Token.isLeaf_binary, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero, numLeaves_append, numBinary_cons, Token.isBinary_binary, numBinary_append]
    omega

/-- Leaf and binary counts of a postfix serialization satisfy `numLeaves = numBinary + 1`. -/
theorem numLeaves_toPostfix_eq_numBinary_add_one (e : Expr L U B) :
    numLeaves e.toPostfix = numBinary e.toPostfix + 1 := by
  induction e with
  | leaf _ => simp only [toPostfix_leaf, numLeaves_cons, numLeaves_nil, Token.isLeaf_leaf,
      ↓reduceIte, numBinary_cons, numBinary_nil, Token.isBinary_leaf, Bool.false_eq_true]
  | unary _ _ ih =>
    simp only [toPostfix_unary, numLeaves_append, numLeaves_cons, numLeaves_nil,
      Token.isLeaf_unary, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, numBinary_append,
      numBinary_cons, numBinary_nil, Token.isBinary_unary]
    exact ih
  | binary _ _ _ ihl ihr =>
    simp only [toPostfix_binary, numLeaves_append, numLeaves_cons, numLeaves_nil,
      Token.isLeaf_binary, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, numBinary_append,
      numBinary_cons, numBinary_nil, Token.isBinary_binary]
    omega

/-- Prefix unique decomposition: if `e₁.toPrefix ++ r₁ = e₂.toPrefix ++ r₂`, then both the
expression trees and the trailing remainders agree. -/
theorem toPrefix_append_inj {e₁ e₂ : Expr L U B} {r₁ r₂ : List (Token L U B)}
    (h : e₁.toPrefix ++ r₁ = e₂.toPrefix ++ r₂) : e₁ = e₂ ∧ r₁ = r₂ := by
  induction e₁ generalizing e₂ r₁ r₂ with
  | leaf l₁ =>
    cases e₂ with
    | leaf l₂ =>
      simp only [toPrefix_leaf, List.singleton_append, List.cons.injEq, Token.leaf.injEq] at h
      exact ⟨congrArg Expr.leaf h.1, h.2⟩
    | unary op e₂ =>
      simp only [toPrefix_leaf, toPrefix_unary, List.cons_append,
        List.cons.injEq, reduceCtorEq, false_and] at h
    | binary op l₂ r₂' =>
      simp only [toPrefix_leaf, toPrefix_binary, List.cons_append,
        List.cons.injEq, reduceCtorEq, false_and] at h
  | unary op₁ e₁ ih =>
    cases e₂ with
    | leaf l₂ =>
      simp only [toPrefix_unary, toPrefix_leaf, List.cons_append,
        List.cons.injEq, reduceCtorEq, false_and] at h
    | unary op₂ e₂ =>
      simp only [toPrefix_unary, List.cons_append, List.cons.injEq, Token.unary.injEq] at h
      obtain ⟨he, hr⟩ := ih h.2
      exact ⟨by rw [h.1, he], hr⟩
    | binary op₂ l₂ r₂' =>
      simp only [toPrefix_unary, toPrefix_binary, List.cons_append, List.cons.injEq,
        reduceCtorEq, false_and] at h
  | binary op₁ l₁ r₁' ihl ihr =>
    cases e₂ with
    | leaf l₂ =>
      simp only [toPrefix_binary, toPrefix_leaf, List.cons_append,
        List.cons.injEq, reduceCtorEq, false_and] at h
    | unary op₂ e₂ =>
      simp only [toPrefix_binary, toPrefix_unary, List.cons_append, List.cons.injEq,
        reduceCtorEq, false_and] at h
    | binary op₂ l₂ r₂' =>
      simp only [toPrefix_binary, List.cons_append, List.append_assoc, List.cons.injEq,
        Token.binary.injEq] at h
      obtain ⟨hl, hrest⟩ := ihl h.2
      obtain ⟨hr, hrem⟩ := ihr hrest
      exact ⟨by rw [h.1, hl, hr], hrem⟩

/-- Prefix (Polish) notation uniquely determines the expression tree without parentheses
(Section 1.1, `main.tex:64`). -/
theorem toPrefix_injective : Function.Injective (toPrefix (L := L) (U := U) (B := B)) := by
  intro e₁ e₂ h
  have h' : e₁.toPrefix ++ [] = e₂.toPrefix ++ [] := by
    simp only [List.append_nil, h]
  exact (toPrefix_append_inj h').1

/-- Prefix-free property: no completed prefix expression is a proper prefix of another, so a
completed prefix expression cannot be extended upward by appending tokens
(Section 2.1, `main.tex:196`). -/
theorem toPrefix_prefix_free {e₁ e₂ : Expr L U B} (h : e₁.toPrefix <+: e₂.toPrefix) :
    e₁ = e₂ := by
  obtain ⟨v, hv⟩ := h
  have h' : e₁.toPrefix ++ v = e₂.toPrefix ++ [] := by
    simpa only [List.append_nil] using hv
  exact (toPrefix_append_inj h').1

/-- Appending any nonempty suffix to a completed prefix expression never produces a valid
prefix expression (Section 2.1, `main.tex:196`). -/
theorem toPrefix_append_ne_toPrefix {e₁ e₂ : Expr L U B} {v : List (Token L U B)}
    (hv : v ≠ []) : e₁.toPrefix ++ v ≠ e₂.toPrefix := by
  intro h
  have h' : e₁.toPrefix ++ v = e₂.toPrefix ++ [] := by
    simpa only [List.append_nil] using h
  exact hv (toPrefix_append_inj h').2

/-- Postfix unique suffix decomposition: if `l₁ ++ e₁.toPostfix = l₂ ++ e₂.toPostfix`, then both
the leading prefixes and the expression trees agree. -/
theorem toPostfix_append_inj {e₁ e₂ : Expr L U B} {l₁ l₂ : List (Token L U B)}
    (h : l₁ ++ e₁.toPostfix = l₂ ++ e₂.toPostfix) : l₁ = l₂ ∧ e₁ = e₂ := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, toPostfix_reverse_eq_toPrefix_mirror] at hrev
  obtain ⟨hm, hl⟩ := toPrefix_append_inj hrev
  refine ⟨List.reverse_injective hl, ?_⟩
  have := congrArg mirror hm
  simpa only [mirror_mirror] using this

/-- Postfix (Reverse Polish) notation uniquely determines the expression tree without parentheses
(Section 1.1, `main.tex:64`). -/
theorem toPostfix_injective : Function.Injective (toPostfix (L := L) (U := U) (B := B)) := by
  intro e₁ e₂ h
  have h' : [] ++ e₁.toPostfix = [] ++ e₂.toPostfix := by
    simp only [List.nil_append, h]
  exact (toPostfix_append_inj h').2

/-- Postfix-free (suffix-free) property: no completed postfix expression is a proper suffix of
another. -/
theorem toPostfix_suffix_free {e₁ e₂ : Expr L U B} (h : e₁.toPostfix <:+ e₂.toPostfix) :
    e₁ = e₂ := by
  obtain ⟨u, hu⟩ := h
  have h' : u ++ e₁.toPostfix = [] ++ e₂.toPostfix := by
    simpa only [List.nil_append] using hu
  exact (toPostfix_append_inj h').2

/-- Postfix upward expansion via a unary operator: appending a unary token to a completed postfix
expression yields a valid postfix expression of depth `e.depth + 1`
(Section 2.1, `main.tex:196`). -/
theorem toPostfix_extend_unary (e : Expr L U B) (op : U) :
    e.toPostfix ++ [.unary op] = (Expr.unary op e).toPostfix ∧
      (Expr.unary op e).depth = e.depth + 1 := by
  exact ⟨rfl, rfl⟩

/-- Postfix upward expansion via a binary operator: appending another postfix expression and a
binary token extends a completed postfix expression upward from the root
(Section 2.1, `main.tex:196`). -/
theorem toPostfix_extend_binary (e₁ e₂ : Expr L U B) (op : B) :
    e₁.toPostfix ++ e₂.toPostfix ++ [.binary op] = (Expr.binary op e₁ e₂).toPostfix ∧
      (Expr.binary op e₁ e₂).depth = max e₁.depth e₂.depth + 1 := by
  exact ⟨rfl, rfl⟩

end Expr

section FixedDepthLanguages

variable {L : Type u} {U : Type v} {B : Type w}

/-- The formal language of valid prefix (Polish notation) expressions of exact depth `N`. -/
def prefixDepthLang (N : ℕ) : Language (Token L U B) :=
  { w | ∃ e : Expr L U B, e.depth = N ∧ e.toPrefix = w }

/-- The formal language of valid postfix (Reverse Polish notation) expressions of exact
depth `N`. -/
def postfixDepthLang (N : ℕ) : Language (Token L U B) :=
  { w | ∃ e : Expr L U B, e.depth = N ∧ e.toPostfix = w }

/-- Membership characterization for `prefixDepthLang`. -/
theorem mem_prefixDepthLang_iff (N : ℕ) (w : List (Token L U B)) :
    w ∈ prefixDepthLang (L := L) (U := U) (B := B) N ↔
      ∃ e : Expr L U B, e.depth = N ∧ e.toPrefix = w := by rfl

/-- Membership characterization for `postfixDepthLang`. -/
theorem mem_postfixDepthLang_iff (N : ℕ) (w : List (Token L U B)) :
    w ∈ postfixDepthLang (L := L) (U := U) (B := B) N ↔
      ∃ e : Expr L U B, e.depth = N ∧ e.toPostfix = w := by rfl

/-- Every word in `prefixDepthLang N` has length at most `2 ^ (N + 1) - 1`. -/
theorem length_le_of_mem_prefixDepthLang {N : ℕ} {w : List (Token L U B)}
    (hw : w ∈ prefixDepthLang N) : w.length ≤ 2 ^ (N + 1) - 1 := by
  obtain ⟨e, rfl, rfl⟩ := hw
  rw [Expr.toPrefix_length]
  exact e.size_le_two_pow_depth_add_one_sub_one

/-- Every word in `postfixDepthLang N` has length at most `2 ^ (N + 1) - 1`. -/
theorem length_le_of_mem_postfixDepthLang {N : ℕ} {w : List (Token L U B)}
    (hw : w ∈ postfixDepthLang N) : w.length ≤ 2 ^ (N + 1) - 1 := by
  obtain ⟨e, rfl, rfl⟩ := hw
  rw [Expr.toPostfix_length]
  exact e.size_le_two_pow_depth_add_one_sub_one

/-- Bijection between depth-`N` expression trees and depth-`N` prefix strings. -/
noncomputable def exprDepthEquivPrefixDepth (N : ℕ) :
    { e : Expr L U B // e.depth = N } ≃
      { w // w ∈ prefixDepthLang (L := L) (U := U) (B := B) N } :=
  Equiv.ofBijective
    (fun e ↦ ⟨e.1.toPrefix, ⟨e.1, e.2, rfl⟩⟩)
    ⟨by
      rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ h
      exact Subtype.ext (Expr.toPrefix_injective (congrArg Subtype.val h)),
     by
      rintro ⟨w, e, hdepth, rfl⟩
      exact ⟨⟨e, hdepth⟩, rfl⟩⟩

/-- Bijection between depth-`N` expression trees and depth-`N` postfix strings. -/
noncomputable def exprDepthEquivPostfixDepth (N : ℕ) :
    { e : Expr L U B // e.depth = N } ≃
      { w // w ∈ postfixDepthLang (L := L) (U := U) (B := B) N } :=
  Equiv.ofBijective
    (fun e ↦ ⟨e.1.toPostfix, ⟨e.1, e.2, rfl⟩⟩)
    ⟨by
      rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ h
      exact Subtype.ext (Expr.toPostfix_injective (congrArg Subtype.val h)),
     by
      rintro ⟨w, e, hdepth, rfl⟩
      exact ⟨⟨e, hdepth⟩, rfl⟩⟩

/-- Canonical bijection between the depth-`N` prefix and postfix expression languages. -/
noncomputable def prefixDepthEquivPostfixDepth (N : ℕ) :
    { w // w ∈ prefixDepthLang (L := L) (U := U) (B := B) N } ≃
      { w // w ∈ postfixDepthLang (L := L) (U := U) (B := B) N } :=
  (exprDepthEquivPrefixDepth N).symm.trans (exprDepthEquivPostfixDepth N)

/-- Existence of an expression tree of exact depth `N` when leaves exist and (for `N > 0`) at
least one operator exists. -/
theorem exists_expr_of_depth (N : ℕ) [Nonempty L] (hOp : N = 0 ∨ Nonempty U ∨ Nonempty B) :
    ∃ e : Expr L U B, e.depth = N := by
  obtain ⟨l⟩ := ‹Nonempty L›
  induction N with
  | zero => exact ⟨.leaf l, by rfl⟩
  | succ n ih =>
    rcases hOp with h0 | hU | hB
    · exact (Nat.succ_ne_zero n h0).elim
    · obtain ⟨op⟩ := hU
      obtain ⟨e, he⟩ := ih (Or.inr (Or.inl ⟨op⟩))
      exact ⟨.unary op e, by simp only [Expr.depth_unary, he]⟩
    · obtain ⟨op⟩ := hB
      obtain ⟨e, he⟩ := ih (Or.inr (Or.inr ⟨op⟩))
      exact ⟨.binary op e (.leaf l), by simp only [Expr.depth_binary, Expr.depth_leaf, he]; omega⟩

/-- Necessary and sufficient condition for the existence of a depth-`N` expression tree. -/
theorem exists_expr_of_depth_iff (N : ℕ) :
    (∃ e : Expr L U B, e.depth = N) ↔ Nonempty L ∧ (N = 0 ∨ Nonempty U ∨ Nonempty B) := by
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨?_, ?_⟩
    · induction e with
      | leaf l => exact ⟨l⟩
      | unary _ _ ih => exact ih
      | binary _ _ _ ihl _ => exact ihl
    · cases e with
      | leaf _ => exact Or.inl rfl
      | unary op _ => exact Or.inr (Or.inl ⟨op⟩)
      | binary op _ _ => exact Or.inr (Or.inr ⟨op⟩)
  · rintro ⟨hL, hOp⟩
    exact exists_expr_of_depth N hOp

end FixedDepthLanguages

end Papers.arxiv_2410_08137
