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

public import Papers.arxiv_2410_08137.PrefixGrammar
public import Papers.arxiv_2410_08137.PostfixRepair

/-!
# Grasp-Bound Subexpression Slicing and Depth-Preserving GP/SA Operations

Formalization of the list-level subexpression identification (right grasp bound for prefix, left
grasp bound for postfix) and depth-preserving mutation and crossover operations from Sections 3.4
and 3.5 (`main.tex:517-531`) of Edward Finkelstein, *Generalized Fixed-Depth Prefix and Postfix
Symbolic Regression Grammars* (`arXiv:2410.08137`).

## Main definitions

- `Papers.arxiv_2410_08137.prefixSubexprLen`, `prefixSubexprSlice`, `prefixSplice`: right
  grasp-bound length, contiguous slice extraction, and direct list-level splicing on prefix token
  lists without constructing an intermediate tree.
- `Papers.arxiv_2410_08137.postfixSubexprLen`, `postfixSubexprSlice`, `postfixSplice`: left
  grasp-bound length, contiguous slice extraction, and direct list-level splicing on postfix
  token lists.
- `Papers.arxiv_2410_08137.Expr.preorderSubtrees`, `Expr.replaceAtPreorder`,
  `Expr.postorderSubtrees`, `Expr.replaceAtPostorder`: tree-level pre-order and post-order
  subexpression indexing and replacement.

## Main results

- `prefixSubexprSlice_toPrefix` and `prefixSplice_toPrefix`: right grasp-bound slicing and
  splicing directly on prefix token lists match tree-level pre-order subexpression extraction and
  replacement exactly (`main.tex:519, 523`).
- `postfixSubexprSlice_toPostfix` and `postfixSplice_toPostfix`: left grasp-bound slicing and
  splicing directly on postfix token lists match tree-level post-order subexpression extraction
  and replacement exactly (`main.tex:519, 523`).
- `exists_preorderSubtree_of_depth` and `exists_postorderSubtree_of_depth`: every expression tree
  of depth `N` contains at least one subexpression of every depth `n ∈ [0, N]` (guaranteeing
  nonemptiness of the candidate subexpression pool in Sections 3.4 and 3.5).
- `prefixMutation_preserves_lang`, `prefixCrossover_preserves_lang`,
  `postfixMutation_preserves_lang`, and `postfixCrossover_preserves_lang`: list-level mutation
  and crossover preserve syntactic validity and exact expression depth `N` (`main.tex:519`).
-/

public section

namespace Papers.arxiv_2410_08137

universe u v w

/-! ### Prefix Right-Grasp Bound and List-Level Splicing -/

section PrefixGrasp

variable {L : Type u} {U : Type v} {B : Type w}

/-- Right-to-left arity-balanced scan on a prefix token list: starting with `need` open operand
slots, returns the number of tokens consumed when `need` first reaches `0`. -/
def prefixScan : ℕ → List (Token L U B) → Option ℕ
  | 0, _ => some 0
  | _ + 1, [] => none
  | k + 1, .leaf _ :: tl => (prefixScan k tl).map (· + 1)
  | k + 1, .unary _ :: tl => (prefixScan (k + 1) tl).map (· + 1)
  | k + 1, .binary _ :: tl => (prefixScan (k + 2) tl).map (· + 1)

@[simp]
theorem prefixScan_zero (l : List (Token L U B)) : prefixScan 0 l = some 0 := by
  cases l <;> rfl

@[simp]
theorem prefixScan_succ_nil (k : ℕ) :
    prefixScan (k + 1) ([] : List (Token L U B)) = none := by rfl

@[simp]
theorem prefixScan_succ_leaf (k : ℕ) (l : L) (tl : List (Token L U B)) :
    prefixScan (k + 1) (.leaf l :: tl) = (prefixScan k tl).map (· + 1) := by rfl

@[simp]
theorem prefixScan_succ_unary (k : ℕ) (op : U) (tl : List (Token L U B)) :
    prefixScan (k + 1) (.unary op :: tl) = (prefixScan (k + 1) tl).map (· + 1) := by rfl

@[simp]
theorem prefixScan_succ_binary (k : ℕ) (op : B) (tl : List (Token L U B)) :
    prefixScan (k + 1) (.binary op :: tl) = (prefixScan (k + 2) tl).map (· + 1) := by rfl

/-- Length of the leading complete prefix subexpression (right grasp-bound span, Section 3.4,
`main.tex:523`). -/
def prefixSubexprLen (l : List (Token L U B)) : Option ℕ :=
  prefixScan 1 l

/-- Extract the contiguous prefix subexpression slice starting at index `i` using the right grasp
bound without building an intermediate tree. -/
def prefixSubexprSlice (w : List (Token L U B)) (i : ℕ) : Option (List (Token L U B)) :=
  (prefixSubexprLen (w.drop i)).map (fun len ↦ (w.drop i).take len)

/-- Directly replace the right-grasp prefix subexpression slice starting at index `i` with `rep`
on the raw token list (Section 3.4, `main.tex:519-523`). -/
def prefixSplice (w : List (Token L U B)) (i : ℕ) (rep : List (Token L U B)) :
    Option (List (Token L U B)) :=
  (prefixSubexprLen (w.drop i)).map (fun len ↦ w.take i ++ rep ++ w.drop (i + len))

/-- Exact behavior of `prefixScan` across any complete prefix subexpression `e.toPrefix`. -/
theorem prefixScan_toPrefix_append (k : ℕ) (e : Expr L U B) (rest : List (Token L U B)) :
    prefixScan (k + 1) (e.toPrefix ++ rest) = (prefixScan k rest).map (· + e.size) := by
  induction e generalizing k rest with
  | leaf l =>
    simp only [Expr.toPrefix_leaf, Expr.size_leaf, List.singleton_append, prefixScan_succ_leaf]
  | unary op e ih =>
    simp only [Expr.toPrefix_unary, Expr.size_unary, List.cons_append, prefixScan_succ_unary, ih,
      Option.map_map]
    congr 1
  | binary op l r ihl ihr =>
    simp only [Expr.toPrefix_binary, Expr.size_binary, List.cons_append, List.append_assoc,
      prefixScan_succ_binary, ihl, ihr, Option.map_map]
    congr 1
    funext x
    dsimp only [Function.comp_apply]
    omega

/-- The right grasp-bound span of `e.toPrefix ++ rest` is identically `e.size`. -/
theorem prefixSubexprLen_toPrefix_append (e : Expr L U B) (rest : List (Token L U B)) :
    prefixSubexprLen (e.toPrefix ++ rest) = some e.size := by
  simp only [prefixSubexprLen, prefixScan_toPrefix_append, prefixScan_zero, Option.map_some,
    Nat.zero_add]

/-- Pre-order list of all subtrees of an expression tree `e`. -/
def Expr.preorderSubtrees : Expr L U B → List (Expr L U B)
  | .leaf l => [.leaf l]
  | .unary op e => .unary op e :: e.preorderSubtrees
  | .binary op l r => .binary op l r :: (l.preorderSubtrees ++ r.preorderSubtrees)

@[simp]
theorem Expr.preorderSubtrees_leaf (l : L) :
    (Expr.leaf l : Expr L U B).preorderSubtrees = [.leaf l] := by rfl

@[simp]
theorem Expr.preorderSubtrees_unary (op : U) (e : Expr L U B) :
    (Expr.unary op e).preorderSubtrees = .unary op e :: e.preorderSubtrees := by rfl

@[simp]
theorem Expr.preorderSubtrees_binary (op : B) (l r : Expr L U B) :
    (Expr.binary op l r).preorderSubtrees =
      .binary op l r :: (l.preorderSubtrees ++ r.preorderSubtrees) := by rfl

@[simp]
theorem Expr.preorderSubtrees_length (e : Expr L U B) :
    e.preorderSubtrees.length = e.size := by
  induction e with
  | leaf _ => simp only [preorderSubtrees_leaf, List.length_singleton, size_leaf]
  | unary _ _ ih => simp only [preorderSubtrees_unary, List.length_cons, size_unary, ih]
  | binary _ _ _ ihl ihr =>
    simp only [preorderSubtrees_binary, List.length_cons, List.length_append, size_binary, ihl, ihr]

/-- Replace the `i`-th pre-order subtree of `e` with `sub`. -/
def Expr.replaceAtPreorder : Expr L U B → ℕ → Expr L U B → Expr L U B
  | _, 0, sub => sub
  | .leaf l, _ + 1, _ => .leaf l
  | .unary op e, i + 1, sub => .unary op (e.replaceAtPreorder i sub)
  | .binary op l r, i + 1, sub =>
    if i < l.size then
      .binary op (l.replaceAtPreorder i sub) r
    else
      .binary op l (r.replaceAtPreorder (i - l.size) sub)

@[simp]
theorem Expr.replaceAtPreorder_zero (e sub : Expr L U B) :
    e.replaceAtPreorder 0 sub = sub := by
  cases e <;> rfl

@[simp]
theorem Expr.replaceAtPreorder_unary_succ (op : U) (e sub : Expr L U B) (i : ℕ) :
    (Expr.unary op e).replaceAtPreorder (i + 1) sub = .unary op (e.replaceAtPreorder i sub) := by
  rfl

@[simp]
theorem Expr.replaceAtPreorder_binary_succ (op : B) (l r sub : Expr L U B) (i : ℕ) :
    (Expr.binary op l r).replaceAtPreorder (i + 1) sub =
      if i < l.size then .binary op (l.replaceAtPreorder i sub) r
      else .binary op l (r.replaceAtPreorder (i - l.size) sub) := by rfl

/-- Exact prefix split at pre-order index `i < e.size`: `e.toPrefix` decomposes as
`pre ++ s.toPrefix ++ suf` with `pre.length = i`, and replacing the `i`-th pre-order subtree with
`sub` produces `pre ++ sub.toPrefix ++ suf`. -/
theorem toPrefix_split_preorder (e sub : Expr L U B) (i : ℕ) (hi : i < e.size) :
    ∃ pre suf : List (Token L U B),
      pre.length = i ∧
        e.toPrefix =
          pre ++ (e.preorderSubtrees[i]'(by rw [e.preorderSubtrees_length]; exact hi)).toPrefix ++
            suf ∧
        (e.replaceAtPreorder i sub).toPrefix = pre ++ sub.toPrefix ++ suf := by
  induction e generalizing i with
  | leaf l =>
    have hi0 : i = 0 := by simp only [Expr.size_leaf] at hi; omega
    subst hi0
    exact ⟨[], [], rfl, by simp only [Expr.toPrefix_leaf, Expr.preorderSubtrees_leaf,
      List.getElem_cons_zero, List.nil_append, List.append_nil],
      by simp only [Expr.replaceAtPreorder_zero, List.nil_append, List.append_nil]⟩
  | unary op e ih =>
    cases i with
    | zero =>
      exact ⟨[], [], rfl, by simp only [Expr.preorderSubtrees_unary, List.getElem_cons_zero,
        List.nil_append, List.append_nil],
        by simp only [Expr.replaceAtPreorder_zero, List.nil_append, List.append_nil]⟩
    | succ j =>
      have hj : j < e.size := by simp only [Expr.size_unary] at hi; omega
      obtain ⟨pre, suf, hlen, heq, hrep⟩ := ih j hj
      refine ⟨.unary op :: pre, suf, by simp only [List.length_cons, hlen], ?_, ?_⟩
      · simp only [Expr.toPrefix_unary, Expr.preorderSubtrees_unary, List.getElem_cons_succ,
          List.cons_append, heq]
      · simp only [Expr.replaceAtPreorder_unary_succ, Expr.toPrefix_unary, List.cons_append, hrep]
  | binary op l r ihl ihr =>
    cases i with
    | zero =>
      exact ⟨[], [], rfl, by simp only [Expr.preorderSubtrees_binary, List.getElem_cons_zero,
        List.nil_append, List.append_nil],
        by simp only [Expr.replaceAtPreorder_zero, List.nil_append, List.append_nil]⟩
    | succ j =>
      by_cases hjl : j < l.size
      · obtain ⟨pre, suf, hlen, heq, hrep⟩ := ihl j hjl
        refine ⟨.binary op :: pre, suf ++ r.toPrefix, by simp only [List.length_cons, hlen], ?_, ?_⟩
        · have hget : (Expr.binary op l r).preorderSubtrees[j + 1]'(by
              rw [Expr.preorderSubtrees_length]; exact hi) =
              l.preorderSubtrees[j]'(by rw [l.preorderSubtrees_length]; exact hjl) := by
            simp only [Expr.preorderSubtrees_binary, List.getElem_cons_succ]
            rw [List.getElem_append_left (by rw [l.preorderSubtrees_length]; exact hjl)]
          rw [hget, Expr.toPrefix_binary, heq]
          simp only [List.cons_append, List.append_assoc]
        · simp only [Expr.replaceAtPreorder_binary_succ, hjl, ↓reduceIte, Expr.toPrefix_binary,
            hrep, List.cons_append, List.append_assoc]
      · have hjr : j - l.size < r.size := by simp only [Expr.size_binary] at hi; omega
        obtain ⟨pre, suf, hlen, heq, hrep⟩ := ihr (j - l.size) hjr
        refine ⟨.binary op :: (l.toPrefix ++ pre), suf, ?_, ?_, ?_⟩
        · simp only [List.length_cons, List.length_append, Expr.toPrefix_length, hlen]
          omega
        · have hget : (Expr.binary op l r).preorderSubtrees[j + 1]'(by
              rw [Expr.preorderSubtrees_length]; exact hi) =
              r.preorderSubtrees[j - l.size]'(by rw [r.preorderSubtrees_length]; exact hjr) := by
            simp only [Expr.preorderSubtrees_binary, List.getElem_cons_succ]
            rw [List.getElem_append_right (by rw [l.preorderSubtrees_length]; omega)]
            simp only [Expr.preorderSubtrees_length]
          rw [hget, Expr.toPrefix_binary, heq]
          simp only [List.cons_append, List.append_assoc]
        · simp only [Expr.replaceAtPreorder_binary_succ, hjl, ↓reduceIte, Expr.toPrefix_binary,
            hrep, List.cons_append, List.append_assoc]

/-- Right grasp-bound slice extraction directly on `e.toPrefix` recovers the exact prefix
serialization of the `i`-th pre-order subtree (Section 3.4, `main.tex:523`). -/
theorem prefixSubexprSlice_toPrefix (e : Expr L U B) (i : ℕ) (hi : i < e.size) :
    prefixSubexprSlice e.toPrefix i =
      some (e.preorderSubtrees[i]'(by rw [e.preorderSubtrees_length]; exact hi)).toPrefix := by
  obtain ⟨pre, suf, hlen, heq, _⟩ := toPrefix_split_preorder e e i hi
  set s := e.preorderSubtrees[i]'(by rw [e.preorderSubtrees_length]; exact hi)
  have hdrop : e.toPrefix.drop i = s.toPrefix ++ suf := by
    rw [heq, List.append_assoc, List.drop_left' hlen]
  simp only [prefixSubexprSlice, hdrop, prefixSubexprLen_toPrefix_append, Option.map_some]
  congr 1
  exact List.take_left' s.toPrefix_length

/-- Direct list-level prefix splicing (`prefixSplice`) matches tree-level pre-order replacement
without constructing an intermediate tree (Section 3.4, `main.tex:519, 523`). -/
theorem prefixSplice_toPrefix (e sub : Expr L U B) (i : ℕ) (hi : i < e.size) :
    prefixSplice e.toPrefix i sub.toPrefix = some (e.replaceAtPreorder i sub).toPrefix := by
  obtain ⟨pre, suf, hlen, heq, hrep⟩ := toPrefix_split_preorder e sub i hi
  set s := e.preorderSubtrees[i]'(by rw [e.preorderSubtrees_length]; exact hi)
  have hdrop : e.toPrefix.drop i = s.toPrefix ++ suf := by
    rw [heq, List.append_assoc, List.drop_left' hlen]
  have htake : e.toPrefix.take i = pre := by
    rw [heq, List.append_assoc, List.take_left' hlen]
  have hdrop2 : e.toPrefix.drop (i + s.size) = suf := by
    rw [heq, List.drop_left' (by rw [List.length_append, hlen, s.toPrefix_length])]
  simp only [prefixSplice, hdrop, prefixSubexprLen_toPrefix_append, Option.map_some, htake,
    hdrop2, hrep]

/-- Replacing any pre-order subtree `s` with a tree `sub` of the same depth leaves the overall
expression depth unchanged (Section 3.4, `main.tex:519`). -/
theorem depth_replaceAtPreorder_eq (e sub : Expr L U B) (i : ℕ) (hi : i < e.size)
    (hdep : sub.depth =
      (e.preorderSubtrees[i]'(by rw [e.preorderSubtrees_length]; exact hi)).depth) :
    (e.replaceAtPreorder i sub).depth = e.depth := by
  induction e generalizing i with
  | leaf l =>
    have hi0 : i = 0 := by simp only [Expr.size_leaf] at hi; omega
    subst hi0
    simpa only [Expr.replaceAtPreorder_zero, Expr.preorderSubtrees_leaf,
      List.getElem_cons_zero] using hdep
  | unary op e ih =>
    cases i with
    | zero =>
      simpa only [Expr.replaceAtPreorder_zero, Expr.preorderSubtrees_unary,
        List.getElem_cons_zero] using hdep
    | succ j =>
      have hj : j < e.size := by simp only [Expr.size_unary] at hi; omega
      simp only [Expr.preorderSubtrees_unary, List.getElem_cons_succ] at hdep
      simp only [Expr.replaceAtPreorder_unary_succ, Expr.depth_unary, ih j hj hdep]
  | binary op l r ihl ihr =>
    cases i with
    | zero =>
      simpa only [Expr.replaceAtPreorder_zero, Expr.preorderSubtrees_binary,
        List.getElem_cons_zero] using hdep
    | succ j =>
      by_cases hjl : j < l.size
      · have hget : (Expr.binary op l r).preorderSubtrees[j + 1]'(by
            rw [Expr.preorderSubtrees_length]; exact hi) =
            l.preorderSubtrees[j]'(by rw [l.preorderSubtrees_length]; exact hjl) := by
          simp only [Expr.preorderSubtrees_binary, List.getElem_cons_succ]
          rw [List.getElem_append_left (by rw [l.preorderSubtrees_length]; exact hjl)]
        rw [hget] at hdep
        simp only [Expr.replaceAtPreorder_binary_succ, hjl, ↓reduceIte, Expr.depth_binary,
          ihl j hjl hdep]
      · have hjr : j - l.size < r.size := by simp only [Expr.size_binary] at hi; omega
        have hget : (Expr.binary op l r).preorderSubtrees[j + 1]'(by
            rw [Expr.preorderSubtrees_length]; exact hi) =
            r.preorderSubtrees[j - l.size]'(by rw [r.preorderSubtrees_length]; exact hjr) := by
          simp only [Expr.preorderSubtrees_binary, List.getElem_cons_succ]
          rw [List.getElem_append_right (by rw [l.preorderSubtrees_length]; omega)]
          simp only [Expr.preorderSubtrees_length]
        rw [hget] at hdep
        simp only [Expr.replaceAtPreorder_binary_succ, hjl, ↓reduceIte, Expr.depth_binary,
          ihr (j - l.size) hjr hdep]

/-- **Nonemptiness of depth-`n` pre-order subexpressions**: every expression tree `e` contains at
least one subexpression of exact depth `n` for every `0 ≤ n ≤ e.depth` (ensuring GP mutation,
GP crossover, and SA perturbation always find at least one depth-`n` subexpression, Sections 3.4
and 3.5, `main.tex:520-527`). -/
theorem exists_preorderSubtree_of_depth (e : Expr L U B) {n : ℕ} (hn : n ≤ e.depth) :
    ∃ (i : ℕ) (hi : i < e.size),
      (e.preorderSubtrees[i]'(by rw [e.preorderSubtrees_length]; exact hi)).depth = n := by
  induction e with
  | leaf l =>
    have hn0 : n = 0 := by simp only [Expr.depth_leaf] at hn; omega
    subst hn0
    exact ⟨0, by simp only [Expr.size_leaf, Nat.zero_lt_one],
      by simp only [Expr.preorderSubtrees_leaf, List.getElem_cons_zero, Expr.depth_leaf]⟩
  | unary op e ih =>
    by_cases htop : n = e.depth + 1
    · exact ⟨0, by simp only [Expr.size_unary]; omega,
        by simp only [Expr.preorderSubtrees_unary, List.getElem_cons_zero, Expr.depth_unary, htop]⟩
    · have hn' : n ≤ e.depth := by simp only [Expr.depth_unary] at hn; omega
      obtain ⟨i, hi, hdep⟩ := ih hn'
      exact ⟨i + 1, by simp only [Expr.size_unary]; omega,
        by simpa only [Expr.preorderSubtrees_unary, List.getElem_cons_succ] using hdep⟩
  | binary op l r ihl ihr =>
    by_cases htop : n = max l.depth r.depth + 1
    · exact ⟨0, by simp only [Expr.size_binary]; omega,
        by simp only [Expr.preorderSubtrees_binary, List.getElem_cons_zero, Expr.depth_binary,
          htop]⟩
    · have hn' : n ≤ max l.depth r.depth := by simp only [Expr.depth_binary] at hn; omega
      rcases le_max_iff.mp hn' with hnl | hnr
      · obtain ⟨i, hi, hdep⟩ := ihl hnl
        refine ⟨i + 1, by simp only [Expr.size_binary]; omega, ?_⟩
        simp only [Expr.preorderSubtrees_binary, List.getElem_cons_succ]
        rw [List.getElem_append_left (by rw [l.preorderSubtrees_length]; exact hi)]
        exact hdep
      · obtain ⟨i, hi, hdep⟩ := ihr hnr
        refine ⟨l.size + i + 1, by simp only [Expr.size_binary]; omega, ?_⟩
        simp only [Expr.preorderSubtrees_binary, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [l.preorderSubtrees_length]; omega)]
        simp only [Expr.preorderSubtrees_length, Nat.add_sub_cancel_left]
        exact hdep

/-- **Prefix Mutation Depth-Preservation Theorem** (Section 3.4, `main.tex:519-520`; Section 3.5,
`main.tex:527`): splicing any depth-`n` prefix expression into a depth-`n` right-grasp slice of a
depth-`N` prefix expression yields a valid depth-`N` prefix expression in `prefixGrammarLang N`. -/
theorem prefixMutation_preserves_lang {N n : ℕ} (e sub : Expr L U B)
    (he : e.depth = N) (i : ℕ) (hi : i < e.size)
    (hs : (e.preorderSubtrees[i]'(by rw [e.preorderSubtrees_length]; exact hi)).depth = n)
    (hsub : sub.depth = n) :
    ∃ w' : List (Token L U B),
      prefixSplice e.toPrefix i sub.toPrefix = some w' ∧ w' ∈ prefixGrammarLang N := by
  refine ⟨(e.replaceAtPreorder i sub).toPrefix, prefixSplice_toPrefix e sub i hi, ?_⟩
  apply prefixGrammar_complete
  rw [depth_replaceAtPreorder_eq e sub i hi (hsub.trans hs.symm), he]

/-- **Prefix Crossover Depth-Preservation Theorem** (Section 3.4, `main.tex:519, 521`): swapping
any two depth-`n` right-grasp slices between two prefix expressions of depths `N₁` and `N₂`
produces two valid expressions preserving the exact depths `N₁` and `N₂`. -/
theorem prefixCrossover_preserves_lang {N₁ N₂ n : ℕ} (e₁ e₂ : Expr L U B)
    (he₁ : e₁.depth = N₁) (he₂ : e₂.depth = N₂)
    (i₁ : ℕ) (hi₁ : i₁ < e₁.size) (i₂ : ℕ) (hi₂ : i₂ < e₂.size)
    (hs₁ : (e₁.preorderSubtrees[i₁]'(by rw [e₁.preorderSubtrees_length]; exact hi₁)).depth = n)
    (hs₂ : (e₂.preorderSubtrees[i₂]'(by rw [e₂.preorderSubtrees_length]; exact hi₂)).depth = n) :
    ∃ (w₁' w₂' : List (Token L U B)),
      prefixSplice e₁.toPrefix i₁
          (e₂.preorderSubtrees[i₂]'(by rw [e₂.preorderSubtrees_length]; exact hi₂)).toPrefix =
          some w₁' ∧
        prefixSplice e₂.toPrefix i₂
          (e₁.preorderSubtrees[i₁]'(by rw [e₁.preorderSubtrees_length]; exact hi₁)).toPrefix =
          some w₂' ∧
        w₁' ∈ prefixGrammarLang N₁ ∧ w₂' ∈ prefixGrammarLang N₂ := by
  obtain ⟨w₁', hsp₁, hmem₁⟩ := prefixMutation_preserves_lang e₁
    (e₂.preorderSubtrees[i₂]'(by rw [e₂.preorderSubtrees_length]; exact hi₂)) he₁ i₁ hi₁ hs₁ hs₂
  obtain ⟨w₂', hsp₂, hmem₂⟩ := prefixMutation_preserves_lang e₂
    (e₁.preorderSubtrees[i₁]'(by rw [e₁.preorderSubtrees_length]; exact hi₁)) he₂ i₂ hi₂ hs₂ hs₁
  exact ⟨w₁', w₂', hsp₁, hsp₂, hmem₁, hmem₂⟩

end PrefixGrasp

/-! ### Postfix Left-Grasp Bound and List-Level Splicing -/

section PostfixGrasp

variable {L : Type u} {U : Type v} {B : Type w}

/-- Left grasp-bound subexpression length ending at index `i` of a postfix token list (scanning
leftward from `i`, i.e., scanning rightward on `(w.take (i + 1)).reverse`; Section 3.4,
`main.tex:523` and footnote 4). -/
def postfixSubexprLen (w : List (Token L U B)) (i : ℕ) : Option ℕ :=
  prefixSubexprLen (w.take (i + 1)).reverse

/-- Extract the contiguous postfix subexpression slice ending at index `i` via the left grasp
bound without building an intermediate tree. -/
def postfixSubexprSlice (w : List (Token L U B)) (i : ℕ) : Option (List (Token L U B)) :=
  (postfixSubexprLen w i).map (fun len ↦ (w.drop (i + 1 - len)).take len)

/-- Directly replace the left-grasp postfix subexpression slice ending at index `i` with `rep` on
the raw token list (Section 3.4, `main.tex:519-523`). -/
def postfixSplice (w : List (Token L U B)) (i : ℕ) (rep : List (Token L U B)) :
    Option (List (Token L U B)) :=
  (postfixSubexprLen w i).map (fun len ↦ w.take (i + 1 - len) ++ rep ++ w.drop (i + 1))

/-- Post-order list of all subtrees of an expression tree `e`. -/
def Expr.postorderSubtrees : Expr L U B → List (Expr L U B)
  | .leaf l => [.leaf l]
  | .unary op e => e.postorderSubtrees ++ [.unary op e]
  | .binary op l r => l.postorderSubtrees ++ r.postorderSubtrees ++ [.binary op l r]

@[simp]
theorem Expr.postorderSubtrees_leaf (l : L) :
    (Expr.leaf l : Expr L U B).postorderSubtrees = [.leaf l] := by rfl

@[simp]
theorem Expr.postorderSubtrees_unary (op : U) (e : Expr L U B) :
    (Expr.unary op e).postorderSubtrees = e.postorderSubtrees ++ [.unary op e] := by rfl

@[simp]
theorem Expr.postorderSubtrees_binary (op : B) (l r : Expr L U B) :
    (Expr.binary op l r).postorderSubtrees =
      l.postorderSubtrees ++ r.postorderSubtrees ++ [.binary op l r] := by rfl

@[simp]
theorem Expr.postorderSubtrees_length (e : Expr L U B) :
    e.postorderSubtrees.length = e.size := by
  induction e with
  | leaf _ => simp only [postorderSubtrees_leaf, List.length_singleton, size_leaf]
  | unary _ _ ih =>
    simp only [postorderSubtrees_unary, List.length_append, List.length_singleton, size_unary, ih]
  | binary _ _ _ ihl ihr =>
    simp only [postorderSubtrees_binary, List.length_append, List.length_singleton, size_binary,
      ihl, ihr]

/-- Replace the `i`-th post-order subtree of `e` with `sub`. -/
def Expr.replaceAtPostorder : Expr L U B → ℕ → Expr L U B → Expr L U B
  | .leaf l, i, sub => if i = 0 then sub else .leaf l
  | .unary op e, i, sub =>
    if i < e.size then .unary op (e.replaceAtPostorder i sub)
    else if i = e.size then sub
    else .unary op e
  | .binary op l r, i, sub =>
    if i < l.size then .binary op (l.replaceAtPostorder i sub) r
    else if i < l.size + r.size then .binary op l (r.replaceAtPostorder (i - l.size) sub)
    else if i = l.size + r.size then sub
    else .binary op l r

@[simp]
theorem Expr.replaceAtPostorder_leaf (l : L) (i : ℕ) (sub : Expr L U B) :
    (Expr.leaf l : Expr L U B).replaceAtPostorder i sub = if i = 0 then sub else .leaf l := by rfl

@[simp]
theorem Expr.replaceAtPostorder_unary (op : U) (e sub : Expr L U B) (i : ℕ) :
    (Expr.unary op e).replaceAtPostorder i sub =
      if i < e.size then .unary op (e.replaceAtPostorder i sub)
      else if i = e.size then sub
      else .unary op e := by rfl

@[simp]
theorem Expr.replaceAtPostorder_binary (op : B) (l r sub : Expr L U B) (i : ℕ) :
    (Expr.binary op l r).replaceAtPostorder i sub =
      if i < l.size then .binary op (l.replaceAtPostorder i sub) r
      else if i < l.size + r.size then .binary op l (r.replaceAtPostorder (i - l.size) sub)
      else if i = l.size + r.size then sub
      else .binary op l r := by rfl

/-- Exact postfix split at post-order index `i < e.size`: `e.toPostfix` decomposes as
`pre ++ s.toPostfix ++ suf` with `pre.length + s.size = i + 1`, and replacing the `i`-th
post-order subtree with `sub` produces `pre ++ sub.toPostfix ++ suf`. -/
theorem toPostfix_split_postorder (e sub : Expr L U B) (i : ℕ) (hi : i < e.size) :
    ∃ pre suf : List (Token L U B),
      pre.length + (e.postorderSubtrees[i]'(by rw [e.postorderSubtrees_length]; exact hi)).size =
          i + 1 ∧
        e.toPostfix =
          pre ++ (e.postorderSubtrees[i]'(by
            rw [e.postorderSubtrees_length]; exact hi)).toPostfix ++ suf ∧
        (e.replaceAtPostorder i sub).toPostfix = pre ++ sub.toPostfix ++ suf := by
  induction e generalizing i with
  | leaf l =>
    have hi0 : i = 0 := by simp only [Expr.size_leaf] at hi; omega
    subst hi0
    refine ⟨[], [], ?_, ?_, ?_⟩
    · simp only [List.length_nil, Expr.postorderSubtrees_leaf, List.getElem_cons_zero,
        Expr.size_leaf, Nat.zero_add]
    · simp only [Expr.toPostfix_leaf, Expr.postorderSubtrees_leaf, List.getElem_cons_zero,
        List.nil_append, List.append_nil]
    · simp only [Expr.replaceAtPostorder_leaf, ↓reduceIte, List.nil_append, List.append_nil]
  | unary op e ih =>
    by_cases hlt : i < e.size
    · obtain ⟨pre, suf, hlen, heq, hrep⟩ := ih i hlt
      have hget : (Expr.unary op e).postorderSubtrees[i]'(by
          rw [Expr.postorderSubtrees_length]; exact hi) =
          e.postorderSubtrees[i]'(by rw [e.postorderSubtrees_length]; exact hlt) := by
        simp only [Expr.postorderSubtrees_unary]
        rw [List.getElem_append_left (by rw [e.postorderSubtrees_length]; exact hlt)]
      refine ⟨pre, suf ++ [.unary op], ?_, ?_, ?_⟩
      · rw [hget]; exact hlen
      · rw [hget, Expr.toPostfix_unary, heq]
        simp only [List.append_assoc]
      · simp only [Expr.replaceAtPostorder_unary, hlt, ↓reduceIte, Expr.toPostfix_unary, hrep,
          List.append_assoc]
    · have heq_i : i = e.size := by simp only [Expr.size_unary] at hi; omega
      have hget : (Expr.unary op e).postorderSubtrees[i]'(by
          rw [Expr.postorderSubtrees_length]; exact hi) = .unary op e := by
        simp only [Expr.postorderSubtrees_unary]
        rw [List.getElem_append_right (by rw [e.postorderSubtrees_length]; omega)]
        simp only [Expr.postorderSubtrees_length, heq_i, Nat.sub_self, List.getElem_cons_zero]
      refine ⟨[], [], ?_, ?_, ?_⟩
      · rw [hget]; simp only [List.length_nil, Expr.size_unary, Nat.zero_add, heq_i]
      · rw [hget]; simp only [List.nil_append, List.append_nil]
      · simp only [Expr.replaceAtPostorder_unary, hlt, ↓reduceIte]
        simp only [heq_i, ↓reduceIte, List.nil_append, List.append_nil]
  | binary op l r ihl ihr =>
    by_cases hl : i < l.size
    · obtain ⟨pre, suf, hlen, heq, hrep⟩ := ihl i hl
      have hget : (Expr.binary op l r).postorderSubtrees[i]'(by
          rw [Expr.postorderSubtrees_length]; exact hi) =
          l.postorderSubtrees[i]'(by rw [l.postorderSubtrees_length]; exact hl) := by
        simp only [Expr.postorderSubtrees_binary]
        rw [List.getElem_append_left (by
          rw [List.length_append, l.postorderSubtrees_length]; omega)]
        rw [List.getElem_append_left (by rw [l.postorderSubtrees_length]; exact hl)]
      refine ⟨pre, suf ++ r.toPostfix ++ [.binary op], ?_, ?_, ?_⟩
      · rw [hget]; exact hlen
      · rw [hget, Expr.toPostfix_binary, heq]
        simp only [List.append_assoc]
      · simp only [Expr.replaceAtPostorder_binary, hl, ↓reduceIte, Expr.toPostfix_binary, hrep,
          List.append_assoc]
    · by_cases hr : i < l.size + r.size
      · have hjr : i - l.size < r.size := by omega
        obtain ⟨pre, suf, hlen, heq, hrep⟩ := ihr (i - l.size) hjr
        have hget : (Expr.binary op l r).postorderSubtrees[i]'(by
            rw [Expr.postorderSubtrees_length]; exact hi) =
            r.postorderSubtrees[i - l.size]'(by rw [r.postorderSubtrees_length]; exact hjr) := by
          simp only [Expr.postorderSubtrees_binary]
          rw [List.getElem_append_left (by
            rw [List.length_append, l.postorderSubtrees_length, r.postorderSubtrees_length]
            exact hr)]
          rw [List.getElem_append_right (by rw [l.postorderSubtrees_length]; omega)]
          simp only [Expr.postorderSubtrees_length]
        refine ⟨l.toPostfix ++ pre, suf ++ [.binary op], ?_, ?_, ?_⟩
        · rw [hget, List.length_append, Expr.toPostfix_length]
          omega
        · rw [hget, Expr.toPostfix_binary, heq]
          simp only [List.append_assoc]
        · simp only [Expr.replaceAtPostorder_binary, hl, hr, ↓reduceIte, Expr.toPostfix_binary,
            hrep, List.append_assoc]
      · have heq_i : i = l.size + r.size := by simp only [Expr.size_binary] at hi; omega
        have hget : (Expr.binary op l r).postorderSubtrees[i]'(by
            rw [Expr.postorderSubtrees_length]; exact hi) = .binary op l r := by
          simp only [Expr.postorderSubtrees_binary]
          rw [List.getElem_append_right (by
            rw [List.length_append, l.postorderSubtrees_length, r.postorderSubtrees_length]
            omega)]
          simp only [List.length_append, Expr.postorderSubtrees_length, heq_i, Nat.sub_self,
            List.getElem_cons_zero]
        refine ⟨[], [], ?_, ?_, ?_⟩
        · rw [hget]; simp only [List.length_nil, Expr.size_binary, Nat.zero_add, heq_i]
        · rw [hget]; simp only [List.nil_append, List.append_nil]
        · simp only [Expr.replaceAtPostorder_binary, hl, hr, ↓reduceIte]
          simp only [heq_i, ↓reduceIte, List.nil_append, List.append_nil]

/-- The left grasp-bound span ending at post-order index `i` in `e.toPostfix` is identically the
size of the `i`-th post-order subtree (Section 3.4, `main.tex:523` and footnote 4). -/
theorem postfixSubexprLen_toPostfix (e : Expr L U B) (i : ℕ) (hi : i < e.size) :
    postfixSubexprLen e.toPostfix i =
      some (e.postorderSubtrees[i]'(by rw [e.postorderSubtrees_length]; exact hi)).size := by
  obtain ⟨pre, suf, hlen, heq, _⟩ := toPostfix_split_postorder e e i hi
  set s := e.postorderSubtrees[i]'(by rw [e.postorderSubtrees_length]; exact hi)
  have htake : e.toPostfix.take (i + 1) = pre ++ s.toPostfix := by
    rw [heq, List.take_left' (by rw [List.length_append, s.toPostfix_length]; exact hlen)]
  simp only [postfixSubexprLen, htake, List.reverse_append,
    Expr.toPostfix_reverse_eq_toPrefix_mirror, prefixSubexprLen_toPrefix_append, Expr.size_mirror]

/-- Left grasp-bound slice extraction directly on `e.toPostfix` recovers the exact postfix
serialization of the `i`-th post-order subtree (Section 3.4, `main.tex:523`). -/
theorem postfixSubexprSlice_toPostfix (e : Expr L U B) (i : ℕ) (hi : i < e.size) :
    postfixSubexprSlice e.toPostfix i =
      some (e.postorderSubtrees[i]'(by rw [e.postorderSubtrees_length]; exact hi)).toPostfix := by
  obtain ⟨pre, suf, hlen, heq, _⟩ := toPostfix_split_postorder e e i hi
  set s := e.postorderSubtrees[i]'(by rw [e.postorderSubtrees_length]; exact hi)
  have hlen_eq : postfixSubexprLen e.toPostfix i = some s.size :=
    postfixSubexprLen_toPostfix e i hi
  have hsub : i + 1 - s.size = pre.length := by omega
  simp only [postfixSubexprSlice, hlen_eq, Option.map_some, hsub]
  congr 1
  rw [heq, List.append_assoc, List.drop_left' rfl, List.take_left' s.toPostfix_length]

/-- Direct list-level postfix splicing (`postfixSplice`) matches tree-level post-order
replacement without constructing an intermediate tree (Section 3.4, `main.tex:519, 523`). -/
theorem postfixSplice_toPostfix (e sub : Expr L U B) (i : ℕ) (hi : i < e.size) :
    postfixSplice e.toPostfix i sub.toPostfix = some (e.replaceAtPostorder i sub).toPostfix := by
  obtain ⟨pre, suf, hlen, heq, hrep⟩ := toPostfix_split_postorder e sub i hi
  set s := e.postorderSubtrees[i]'(by rw [e.postorderSubtrees_length]; exact hi)
  have hlen_eq : postfixSubexprLen e.toPostfix i = some s.size :=
    postfixSubexprLen_toPostfix e i hi
  have hsub : i + 1 - s.size = pre.length := by omega
  have htake : e.toPostfix.take pre.length = pre := by
    rw [heq, List.append_assoc, List.take_left' rfl]
  have hdrop : e.toPostfix.drop (i + 1) = suf := by
    rw [heq, List.drop_left' (by rw [List.length_append, s.toPostfix_length]; exact hlen)]
  simp only [postfixSplice, hlen_eq, Option.map_some, hsub, htake, hdrop, hrep]

/-- Replacing any post-order subtree `s` with a tree `sub` of the same depth leaves the overall
expression depth unchanged (Section 3.4, `main.tex:519`). -/
theorem depth_replaceAtPostorder_eq (e sub : Expr L U B) (i : ℕ) (hi : i < e.size)
    (hdep : sub.depth =
      (e.postorderSubtrees[i]'(by rw [e.postorderSubtrees_length]; exact hi)).depth) :
    (e.replaceAtPostorder i sub).depth = e.depth := by
  induction e generalizing i with
  | leaf l =>
    have hi0 : i = 0 := by simp only [Expr.size_leaf] at hi; omega
    subst hi0
    simpa only [Expr.replaceAtPostorder_leaf, ↓reduceIte, Expr.postorderSubtrees_leaf,
      List.getElem_cons_zero] using hdep
  | unary op e ih =>
    by_cases hlt : i < e.size
    · have hget : (Expr.unary op e).postorderSubtrees[i]'(by
          rw [Expr.postorderSubtrees_length]; exact hi) =
          e.postorderSubtrees[i]'(by rw [e.postorderSubtrees_length]; exact hlt) := by
        simp only [Expr.postorderSubtrees_unary]
        rw [List.getElem_append_left (by rw [e.postorderSubtrees_length]; exact hlt)]
      rw [hget] at hdep
      simp only [Expr.replaceAtPostorder_unary, hlt, ↓reduceIte, Expr.depth_unary, ih i hlt hdep]
    · have heq_i : i = e.size := by simp only [Expr.size_unary] at hi; omega
      have hget : (Expr.unary op e).postorderSubtrees[i]'(by
          rw [Expr.postorderSubtrees_length]; exact hi) = .unary op e := by
        simp only [Expr.postorderSubtrees_unary]
        rw [List.getElem_append_right (by rw [e.postorderSubtrees_length]; omega)]
        simp only [Expr.postorderSubtrees_length, heq_i, Nat.sub_self, List.getElem_cons_zero]
      rw [hget] at hdep
      simp only [Expr.replaceAtPostorder_unary, hlt, ↓reduceIte]
      simp only [heq_i, ↓reduceIte]
      exact hdep
  | binary op l r ihl ihr =>
    by_cases hl : i < l.size
    · have hget : (Expr.binary op l r).postorderSubtrees[i]'(by
          rw [Expr.postorderSubtrees_length]; exact hi) =
          l.postorderSubtrees[i]'(by rw [l.postorderSubtrees_length]; exact hl) := by
        simp only [Expr.postorderSubtrees_binary]
        rw [List.getElem_append_left (by
          rw [List.length_append, l.postorderSubtrees_length]; omega)]
        rw [List.getElem_append_left (by rw [l.postorderSubtrees_length]; exact hl)]
      rw [hget] at hdep
      simp only [Expr.replaceAtPostorder_binary, hl, ↓reduceIte, Expr.depth_binary, ihl i hl hdep]
    · by_cases hr : i < l.size + r.size
      · have hjr : i - l.size < r.size := by omega
        have hget : (Expr.binary op l r).postorderSubtrees[i]'(by
            rw [Expr.postorderSubtrees_length]; exact hi) =
            r.postorderSubtrees[i - l.size]'(by rw [r.postorderSubtrees_length]; exact hjr) := by
          simp only [Expr.postorderSubtrees_binary]
          rw [List.getElem_append_left (by
            rw [List.length_append, l.postorderSubtrees_length, r.postorderSubtrees_length]
            exact hr)]
          rw [List.getElem_append_right (by rw [l.postorderSubtrees_length]; omega)]
          simp only [Expr.postorderSubtrees_length]
        rw [hget] at hdep
        simp only [Expr.replaceAtPostorder_binary, hl, hr, ↓reduceIte, Expr.depth_binary,
          ihr (i - l.size) hjr hdep]
      · have heq_i : i = l.size + r.size := by simp only [Expr.size_binary] at hi; omega
        have hget : (Expr.binary op l r).postorderSubtrees[i]'(by
            rw [Expr.postorderSubtrees_length]; exact hi) = .binary op l r := by
          simp only [Expr.postorderSubtrees_binary]
          rw [List.getElem_append_right (by
            rw [List.length_append, l.postorderSubtrees_length, r.postorderSubtrees_length]
            omega)]
          simp only [List.length_append, Expr.postorderSubtrees_length, heq_i, Nat.sub_self,
            List.getElem_cons_zero]
        rw [hget] at hdep
        simp only [Expr.replaceAtPostorder_binary, hl, hr, ↓reduceIte]
        simp only [heq_i, ↓reduceIte]
        exact hdep

/-- **Nonemptiness of depth-`n` post-order subexpressions**: every expression tree `e` contains
at least one post-order subexpression of exact depth `n` for every `0 ≤ n ≤ e.depth`. -/
theorem exists_postorderSubtree_of_depth (e : Expr L U B) {n : ℕ} (hn : n ≤ e.depth) :
    ∃ (i : ℕ) (hi : i < e.size),
      (e.postorderSubtrees[i]'(by rw [e.postorderSubtrees_length]; exact hi)).depth = n := by
  induction e with
  | leaf l =>
    have hn0 : n = 0 := by simp only [Expr.depth_leaf] at hn; omega
    subst hn0
    exact ⟨0, by simp only [Expr.size_leaf, Nat.zero_lt_one],
      by simp only [Expr.postorderSubtrees_leaf, List.getElem_cons_zero, Expr.depth_leaf]⟩
  | unary op e ih =>
    by_cases htop : n = e.depth + 1
    · refine ⟨e.size, by simp only [Expr.size_unary]; omega, ?_⟩
      simp only [Expr.postorderSubtrees_unary]
      rw [List.getElem_append_right (by rw [e.postorderSubtrees_length])]
      simp only [Expr.postorderSubtrees_length, Nat.sub_self, List.getElem_cons_zero,
        Expr.depth_unary, htop]
    · have hn' : n ≤ e.depth := by simp only [Expr.depth_unary] at hn; omega
      obtain ⟨i, hi, hdep⟩ := ih hn'
      refine ⟨i, by simp only [Expr.size_unary]; omega, ?_⟩
      simp only [Expr.postorderSubtrees_unary]
      rw [List.getElem_append_left (by rw [e.postorderSubtrees_length]; exact hi)]
      exact hdep
  | binary op l r ihl ihr =>
    by_cases htop : n = max l.depth r.depth + 1
    · refine ⟨l.size + r.size, by simp only [Expr.size_binary]; omega, ?_⟩
      simp only [Expr.postorderSubtrees_binary]
      rw [List.getElem_append_right (by
        rw [List.length_append, l.postorderSubtrees_length, r.postorderSubtrees_length])]
      simp only [List.length_append, Expr.postorderSubtrees_length, Nat.sub_self,
        List.getElem_cons_zero, Expr.depth_binary, htop]
    · have hn' : n ≤ max l.depth r.depth := by simp only [Expr.depth_binary] at hn; omega
      rcases le_max_iff.mp hn' with hnl | hnr
      · obtain ⟨i, hi, hdep⟩ := ihl hnl
        refine ⟨i, by simp only [Expr.size_binary]; omega, ?_⟩
        simp only [Expr.postorderSubtrees_binary]
        rw [List.getElem_append_left (by
          rw [List.length_append, l.postorderSubtrees_length]; omega)]
        rw [List.getElem_append_left (by rw [l.postorderSubtrees_length]; exact hi)]
        exact hdep
      · obtain ⟨i, hi, hdep⟩ := ihr hnr
        refine ⟨l.size + i, by simp only [Expr.size_binary]; omega, ?_⟩
        simp only [Expr.postorderSubtrees_binary]
        rw [List.getElem_append_left (by
          rw [List.length_append, l.postorderSubtrees_length, r.postorderSubtrees_length]; omega)]
        rw [List.getElem_append_right (by rw [l.postorderSubtrees_length]; omega)]
        simp only [Expr.postorderSubtrees_length, Nat.add_sub_cancel_left]
        exact hdep

/-- **Postfix Mutation Depth-Preservation Theorem** (Section 3.4, `main.tex:519-520`; Section
3.5, `main.tex:527`): splicing any depth-`n` postfix expression into a depth-`n` left-grasp slice
of a depth-`N` postfix expression yields a valid depth-`N` postfix expression in both
`postfixGrammarLang N` and `postfixGrammarRepairedLang N`. -/
theorem postfixMutation_preserves_lang {N n : ℕ} (e sub : Expr L U B)
    (he : e.depth = N) (i : ℕ) (hi : i < e.size)
    (hs : (e.postorderSubtrees[i]'(by rw [e.postorderSubtrees_length]; exact hi)).depth = n)
    (hsub : sub.depth = n) :
    ∃ w' : List (Token L U B),
      postfixSplice e.toPostfix i sub.toPostfix = some w' ∧
        w' ∈ postfixGrammarLang N ∧ w' ∈ postfixGrammarRepairedLang N := by
  refine ⟨(e.replaceAtPostorder i sub).toPostfix, postfixSplice_toPostfix e sub i hi, ?_, ?_⟩
  · apply postfixGrammar_complete
    rw [depth_replaceAtPostorder_eq e sub i hi (hsub.trans hs.symm), he]
  · apply postfixGrammarRepaired_complete
    rw [depth_replaceAtPostorder_eq e sub i hi (hsub.trans hs.symm), he]

/-- **Postfix Crossover Depth-Preservation Theorem** (Section 3.4, `main.tex:519, 521`): swapping
any two depth-`n` left-grasp slices between two postfix expressions of depths `N₁` and `N₂`
produces two valid expressions preserving the exact depths `N₁` and `N₂`. -/
theorem postfixCrossover_preserves_lang {N₁ N₂ n : ℕ} (e₁ e₂ : Expr L U B)
    (he₁ : e₁.depth = N₁) (he₂ : e₂.depth = N₂)
    (i₁ : ℕ) (hi₁ : i₁ < e₁.size) (i₂ : ℕ) (hi₂ : i₂ < e₂.size)
    (hs₁ : (e₁.postorderSubtrees[i₁]'(by rw [e₁.postorderSubtrees_length]; exact hi₁)).depth = n)
    (hs₂ : (e₂.postorderSubtrees[i₂]'(by rw [e₂.postorderSubtrees_length]; exact hi₂)).depth = n) :
    ∃ (w₁' w₂' : List (Token L U B)),
      postfixSplice e₁.toPostfix i₁
          (e₂.postorderSubtrees[i₂]'(by rw [e₂.postorderSubtrees_length]; exact hi₂)).toPostfix =
          some w₁' ∧
        postfixSplice e₂.toPostfix i₂
          (e₁.postorderSubtrees[i₁]'(by rw [e₁.postorderSubtrees_length]; exact hi₁)).toPostfix =
          some w₂' ∧
        w₁' ∈ postfixGrammarLang N₁ ∧ w₂' ∈ postfixGrammarLang N₂ := by
  obtain ⟨w₁', hsp₁, hmem₁, _⟩ := postfixMutation_preserves_lang e₁
    (e₂.postorderSubtrees[i₂]'(by rw [e₂.postorderSubtrees_length]; exact hi₂)) he₁ i₁ hi₁ hs₁ hs₂
  obtain ⟨w₂', hsp₂, hmem₂, _⟩ := postfixMutation_preserves_lang e₂
    (e₁.postorderSubtrees[i₁]'(by rw [e₁.postorderSubtrees_length]; exact hi₁)) he₂ i₂ hi₂ hs₂ hs₁
  exact ⟨w₁', w₂', hsp₁, hsp₂, hmem₁, hmem₂⟩

end PostfixGrasp

end Papers.arxiv_2410_08137
