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
# Fixed-Depth Prefix Symbolic Regression Grammar

Formalization of the faultless, fixed-depth prefix (Polish notation) symbolic regression grammar
from Section 2.3 (`main.tex:239-253`) and the stack-based depth and completeness characterization
referenced in Section 2.5 (`main.tex:267-268`) of Edward Finkelstein, *Generalized Fixed-Depth
Prefix and Postfix Symbolic Regression Grammars* (`arXiv:2410.08137`).

## Main definitions

- `Papers.arxiv_2410_08137.PrefixState`: stack state tracking open operator arities, minimum
  completion depth, binary operator count, and leaf count along a partial prefix string.
- `Papers.arxiv_2410_08137.prefixAllowed`: exact legal-token rule of Section 2.3
  (`main.tex:239-253`).
- `Papers.arxiv_2410_08137.PrefixGrammarDerives` and
  `Papers.arxiv_2410_08137.prefixGrammarLang`: left-to-right derivations and accepted language
  of the fixed-depth prefix grammar.

## Main results

- `PrefixState.run_toPrefix`: the stack machine computes exact depth and completeness on every
  valid prefix expression.
- `prefixState_minDepth_eq_min`: on every reachable partial prefix string,
  `(PrefixState.run w).minDepth` equals the exact minimum depth of any complete expression
  extending `w`, so the stack rules match the semantic "can yield an expression with depth ≤ N"
  criterion (`prefixAllowed_unary_iff_exists_completion`,
  `prefixAllowed_binary_iff_exists_completion`).
- `prefixGrammar_sound` and `prefixGrammar_complete`: exact soundness and universality of the
  Section 2.3 prefix grammar.
- `prefixGrammarLang_eq_prefixDepthLang`: the complete language of the depth-`N` prefix grammar is
  exactly `prefixDepthLang N`.
- `prefixGrammar_no_dead_ends`, `prefixGrammar_terminal_iff_complete`, and
  `prefixGrammar_length_le`: faultlessness (dead-end freedom) and guaranteed termination within
  `2 ^ (N + 1) - 1` steps.
-/

public section

namespace Papers.arxiv_2410_08137

universe u v w

/-- Consume one completed operand on a prefix open-arity stack: pop fulfilled `1`-slot ancestors
and decrement the innermost `≥ 2`-slot ancestor by `1`. -/
def prefixConsumeLeaf : List ℕ → List ℕ
  | [] => []
  | 0 :: rest => prefixConsumeLeaf rest
  | 1 :: rest => prefixConsumeLeaf rest
  | (k + 2) :: rest => (k + 1) :: rest

@[simp]
theorem prefixConsumeLeaf_nil : prefixConsumeLeaf [] = [] := by rfl

@[simp]
theorem prefixConsumeLeaf_zero (rest : List ℕ) :
    prefixConsumeLeaf (0 :: rest) = prefixConsumeLeaf rest := by rfl

@[simp]
theorem prefixConsumeLeaf_one (rest : List ℕ) :
    prefixConsumeLeaf (1 :: rest) = prefixConsumeLeaf rest := by rfl

@[simp]
theorem prefixConsumeLeaf_add_two (k : ℕ) (rest : List ℕ) :
    prefixConsumeLeaf ((k + 2) :: rest) = (k + 1) :: rest := by rfl

/-- Stack state of the left-to-right Polish-notation depth and completeness tracker
(Section 2.5, `main.tex:268`). -/
@[ext]
structure PrefixState where
  /-- Remaining operand slots for open ancestor operators, innermost at the head. -/
  stack : List ℕ
  /-- Minimum completion depth of the partial prefix seen so far (`0` when empty). -/
  minDepth : ℕ
  /-- Number of binary operators seen so far. -/
  numBinary : ℕ
  /-- Number of leaf tokens seen so far. -/
  numLeaves : ℕ
  /-- Whether at least one token has been read. -/
  started : Bool
  deriving DecidableEq, Repr

namespace PrefixState

variable {L : Type u} {U : Type v} {B : Type w}

/-- Initial empty prefix stack state. -/
def init : PrefixState :=
  ⟨[], 0, 0, 0, false⟩

/-- Whether a prefix state represents a completed expression (`num_leaves == num_binary + 1`
after reading at least one token). -/
def isComplete (st : PrefixState) : Bool :=
  st.started && decide (st.numLeaves = st.numBinary + 1)

/-- Single-token state transition of the prefix stack machine. -/
def step (st : PrefixState) : Token L U B → PrefixState
  | .leaf _ =>
    ⟨prefixConsumeLeaf st.stack, max st.minDepth st.stack.length,
      st.numBinary, st.numLeaves + 1, true⟩
  | .unary _ =>
    ⟨1 :: st.stack, max st.minDepth (st.stack.length + 1),
      st.numBinary, st.numLeaves, true⟩
  | .binary _ =>
    ⟨2 :: st.stack, max st.minDepth (st.stack.length + 1),
      st.numBinary + 1, st.numLeaves, true⟩

/-- Run the prefix stack machine starting from an arbitrary state `st`. -/
def runFrom (st : PrefixState) (w : List (Token L U B)) : PrefixState :=
  w.foldl step st

/-- Run the prefix stack machine from the initial empty state. -/
def run (w : List (Token L U B)) : PrefixState :=
  runFrom init w

@[simp]
theorem step_leaf (st : PrefixState) (l : L) :
    st.step (Token.leaf l : Token L U B) =
      ⟨prefixConsumeLeaf st.stack, max st.minDepth st.stack.length,
        st.numBinary, st.numLeaves + 1, true⟩ := by rfl

@[simp]
theorem step_unary (st : PrefixState) (op : U) :
    st.step (Token.unary op : Token L U B) =
      ⟨1 :: st.stack, max st.minDepth (st.stack.length + 1),
        st.numBinary, st.numLeaves, true⟩ := by rfl

@[simp]
theorem step_binary (st : PrefixState) (op : B) :
    st.step (Token.binary op : Token L U B) =
      ⟨2 :: st.stack, max st.minDepth (st.stack.length + 1),
        st.numBinary + 1, st.numLeaves, true⟩ := by rfl

@[simp]
theorem runFrom_nil (st : PrefixState) :
    runFrom st ([] : List (Token L U B)) = st := by rfl

@[simp]
theorem runFrom_cons (st : PrefixState) (t : Token L U B) (w : List (Token L U B)) :
    runFrom st (t :: w) = runFrom (st.step t) w := by rfl

@[simp]
theorem runFrom_append (st : PrefixState) (w₁ w₂ : List (Token L U B)) :
    runFrom st (w₁ ++ w₂) = runFrom (runFrom st w₁) w₂ := by
  simp only [runFrom, List.foldl_append]

@[simp]
theorem run_nil : run ([] : List (Token L U B)) = init := by rfl

@[simp]
theorem run_append (w₁ w₂ : List (Token L U B)) :
    run (w₁ ++ w₂) = runFrom (run w₁) w₂ := by
  simp only [run, runFrom_append]

theorem isComplete_iff (st : PrefixState) :
    st.isComplete = true ↔ st.started = true ∧ st.numLeaves = st.numBinary + 1 := by
  simp only [isComplete, Bool.and_eq_true, decide_eq_true_eq]

/-- `minDepth` never decreases across a single transition. -/
theorem le_step_minDepth (st : PrefixState) (t : Token L U B) :
    st.minDepth ≤ (st.step t).minDepth := by
  cases t <;> simp only [step_leaf, step_unary, step_binary, le_max_left]

/-- `minDepth` never decreases across any sequence of transitions. -/
theorem le_runFrom_minDepth (st : PrefixState) (w : List (Token L U B)) :
    st.minDepth ≤ (runFrom st w).minDepth := by
  induction w generalizing st with
  | nil => exact le_refl _
  | cons t tl ih =>
    simp only [runFrom_cons]
    exact le_trans (le_step_minDepth st t) (ih (st.step t))

/-- Exact `numBinary` count maintained by `runFrom`. -/
theorem runFrom_numBinary (st : PrefixState) (w : List (Token L U B)) :
    (runFrom st w).numBinary = st.numBinary + Papers.arxiv_2410_08137.numBinary w := by
  induction w generalizing st with
  | nil => simp only [runFrom_nil, numBinary_nil, Nat.add_zero]
  | cons t tl ih =>
    cases t <;> simp only [runFrom_cons, step_leaf, step_unary, step_binary, ih, numBinary_cons,
      Token.isBinary_leaf, Token.isBinary_unary, Token.isBinary_binary,
      ↓reduceIte, Bool.false_eq_true] <;> omega

/-- Exact `numLeaves` count maintained by `runFrom`. -/
theorem runFrom_numLeaves (st : PrefixState) (w : List (Token L U B)) :
    (runFrom st w).numLeaves = st.numLeaves + Papers.arxiv_2410_08137.numLeaves w := by
  induction w generalizing st with
  | nil => simp only [runFrom_nil, numLeaves_nil, Nat.add_zero]
  | cons t tl ih =>
    cases t <;> simp only [runFrom_cons, step_leaf, step_unary, step_binary, ih, numLeaves_cons,
      Token.isLeaf_leaf, Token.isLeaf_unary, Token.isLeaf_binary,
      ↓reduceIte, Bool.false_eq_true] <;> omega

@[simp]
theorem run_numBinary (w : List (Token L U B)) :
    (run w).numBinary = Papers.arxiv_2410_08137.numBinary w := by
  simp only [run, runFrom_numBinary, init, Nat.zero_add]

@[simp]
theorem run_numLeaves (w : List (Token L U B)) :
    (run w).numLeaves = Papers.arxiv_2410_08137.numLeaves w := by
  simp only [run, runFrom_numLeaves, init, Nat.zero_add]

/-- Once `started` is true, it remains true. -/
theorem runFrom_started_of_true {st : PrefixState} (h : st.started = true)
    (w : List (Token L U B)) : (runFrom st w).started = true := by
  induction w generalizing st with
  | nil => exact h
  | cons t tl ih =>
    simp only [runFrom_cons]
    apply ih
    cases t <;> rfl

/-- `started` tracks nonemptiness of the token list. -/
theorem run_started_eq_true_iff (w : List (Token L U B)) :
    (run w).started = true ↔ w ≠ [] := by
  cases w with
  | nil => simp only [run_nil, init, Bool.false_eq_true, ne_eq, not_true_eq_false]
  | cons t tl =>
    simp only [run, runFrom_cons, ne_eq, List.cons_ne_nil, not_false_eq_true, iff_true]
    apply runFrom_started_of_true
    cases t <;> rfl

/-- Exact effect of feeding a complete expression's prefix serialization into any state `st`. -/
theorem runFrom_toPrefix (st : PrefixState) (e : Expr L U B) :
    runFrom st e.toPrefix =
      ⟨prefixConsumeLeaf st.stack,
        max st.minDepth (st.stack.length + e.depth),
        st.numBinary + Papers.arxiv_2410_08137.numBinary e.toPrefix,
        st.numLeaves + Papers.arxiv_2410_08137.numLeaves e.toPrefix,
        true⟩ := by
  induction e generalizing st with
  | leaf l =>
    simp only [Expr.toPrefix_leaf, Expr.depth_leaf, runFrom_cons, step_leaf, runFrom_nil,
      Nat.add_zero, numBinary_cons, numBinary_nil, Token.isBinary_leaf, Bool.false_eq_true,
      ↓reduceIte, numLeaves_cons, numLeaves_nil, Token.isLeaf_leaf]
  | unary op e ih =>
    simp only [Expr.toPrefix_unary, Expr.depth_unary, runFrom_cons, step_unary, ih,
      prefixConsumeLeaf_one, List.length_cons, numBinary_cons, Token.isBinary_unary,
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero, numLeaves_cons, Token.isLeaf_unary]
    congr 1
    omega
  | binary op l r ihl ihr =>
    simp only [Expr.toPrefix_binary, Expr.depth_binary, runFrom_cons, step_binary, runFrom_append,
      ihl, ihr, prefixConsumeLeaf_add_two, Nat.zero_add, prefixConsumeLeaf_one, List.length_cons,
      numBinary_cons, Token.isBinary_binary, ↓reduceIte, numBinary_append,
      numLeaves_cons, Token.isLeaf_binary, Bool.false_eq_true, Nat.add_zero, numLeaves_append]
    refine PrefixState.ext rfl ?_ ?_ ?_ rfl <;> dsimp only <;> omega

/-- On any complete prefix expression `e.toPrefix`, the stack empties and `minDepth = e.depth`. -/
theorem run_toPrefix (e : Expr L U B) :
    run e.toPrefix =
      ⟨[], e.depth, Papers.arxiv_2410_08137.numBinary e.toPrefix,
        Papers.arxiv_2410_08137.numLeaves e.toPrefix, true⟩ := by
  simp only [run, runFrom_toPrefix, init, prefixConsumeLeaf_nil, List.length_nil, Nat.zero_add,
    Nat.max_eq_right (Nat.zero_le _)]

/-- On any prefix `w` of a valid prefix expression `e.toPrefix`, `(run w).minDepth ≤ e.depth`. -/
theorem minDepth_le_of_prefix_toPrefix {w : List (Token L U B)} {e : Expr L U B}
    (h : w <+: e.toPrefix) : (run w).minDepth ≤ e.depth := by
  obtain ⟨v, hv⟩ := h
  have hrun := congrArg PrefixState.minDepth (run_toPrefix e)
  dsimp only at hrun
  rw [← hv, run_append] at hrun
  have hle := le_runFrom_minDepth (run w) v
  omega

end PrefixState

/-! ### Exact Prefix-Zipper Semantics -/

section PrefixZipper

variable {L : Type u} {U : Type v} {B : Type w}

/-- Open ancestor frames along a partial prefix parse, witnessing the exact partial tree built so
far. -/
private inductive PrefixFrame (L : Type u) (U : Type v) (B : Type w) : Type max u v w
  | unary (op : U) : PrefixFrame L U B
  | binaryLeft (op : B) : PrefixFrame L U B
  | binaryRight (op : B) (left : Expr L U B) : PrefixFrame L U B

private def PrefixFrame.arityLeft : PrefixFrame L U B → ℕ
  | .unary _ => 1
  | .binaryLeft _ => 2
  | .binaryRight _ _ => 1

private def PrefixFrame.prefixTokens : PrefixFrame L U B → List (Token L U B)
  | .unary op => [.unary op]
  | .binaryLeft op => [.binary op]
  | .binaryRight op left => .binary op :: left.toPrefix

private def framesPrefix : List (PrefixFrame L U B) → List (Token L U B)
  | [] => []
  | f :: rest => framesPrefix rest ++ f.prefixTokens

private def framesDepth : List (PrefixFrame L U B) → ℕ
  | [] => 0
  | .unary _ :: rest => max (framesDepth rest) (rest.length + 1)
  | .binaryLeft _ :: rest => max (framesDepth rest) (rest.length + 1)
  | .binaryRight _ left :: rest => max (framesDepth rest) (rest.length + 1 + left.depth)

private def framesOpenSlots : List (PrefixFrame L U B) → ℕ
  | [] => 0
  | .unary _ :: rest => framesOpenSlots rest
  | .binaryLeft _ :: rest => framesOpenSlots rest + 1
  | .binaryRight _ _ :: rest => framesOpenSlots rest

private theorem framesLength_le_framesDepth (fs : List (PrefixFrame L U B)) :
    fs.length ≤ framesDepth fs := by
  cases fs with
  | nil => exact le_refl 0
  | cons f rest =>
    cases f with
    | unary _ => simp only [List.length_cons, framesDepth, le_max_right]
    | binaryLeft _ => simp only [List.length_cons, framesDepth, le_max_right]
    | binaryRight _ left =>
      simp only [List.length_cons, framesDepth]
      omega

/-- Plug a completed subtree `e` into an open ancestor frame stack, yielding either a finished
root expression (`Sum.inl`) or the updated open frame stack (`Sum.inr`). -/
private def plugFrames :
    List (PrefixFrame L U B) → Expr L U B → Expr L U B ⊕ List (PrefixFrame L U B)
  | [], e => Sum.inl e
  | .unary op :: rest, e => plugFrames rest (.unary op e)
  | .binaryLeft op :: rest, e => Sum.inr (.binaryRight op e :: rest)
  | .binaryRight op left :: rest, e => plugFrames rest (.binary op left e)

private theorem plugFrames_spec (fs : List (PrefixFrame L U B)) (e : Expr L U B) :
    match plugFrames fs e with
    | Sum.inl root =>
      root.toPrefix = framesPrefix fs ++ e.toPrefix ∧
        root.depth = max (framesDepth fs) (fs.length + e.depth) ∧
        prefixConsumeLeaf (fs.map PrefixFrame.arityLeft) = []
    | Sum.inr fs' =>
      framesPrefix fs' = framesPrefix fs ++ e.toPrefix ∧
        framesDepth fs' = max (framesDepth fs) (fs.length + e.depth) ∧
        fs'.map PrefixFrame.arityLeft = prefixConsumeLeaf (fs.map PrefixFrame.arityLeft) ∧
        framesOpenSlots fs' + 1 = framesOpenSlots fs ∧
        fs' ≠ [] := by
  induction fs generalizing e with
  | nil =>
    simp only [plugFrames, framesPrefix, List.nil_append, framesDepth, List.length_nil,
      Nat.zero_add, Nat.max_eq_right (Nat.zero_le _), List.map_nil, prefixConsumeLeaf_nil,
      and_self]
  | cons f rest ih =>
    cases f with
    | unary op =>
      have h := ih (.unary op e)
      simp only [plugFrames]
      cases hplug : plugFrames rest (.unary op e) with
      | inl root =>
        rw [hplug] at h
        refine ⟨?_, ?_, ?_⟩
        · simpa only [framesPrefix, PrefixFrame.prefixTokens, List.append_assoc,
            List.singleton_append, Expr.toPrefix_unary] using h.1
        · rw [h.2.1]
          simp only [framesDepth, List.length_cons, Expr.depth_unary]
          omega
        · simpa only [List.map_cons, PrefixFrame.arityLeft, prefixConsumeLeaf_one] using h.2.2
      | inr fs' =>
        rw [hplug] at h
        refine ⟨?_, ?_, ?_, ?_, h.2.2.2.2⟩
        · simpa only [framesPrefix, PrefixFrame.prefixTokens, List.append_assoc,
            List.singleton_append, Expr.toPrefix_unary] using h.1
        · rw [h.2.1]
          simp only [framesDepth, List.length_cons, Expr.depth_unary]
          omega
        · simpa only [List.map_cons, PrefixFrame.arityLeft, prefixConsumeLeaf_one] using h.2.2.1
        · simpa only [framesOpenSlots] using h.2.2.2.1
    | binaryLeft op =>
      simp only [plugFrames, framesPrefix, PrefixFrame.prefixTokens, List.append_assoc,
        List.singleton_append, framesDepth, List.length_cons, List.map_cons,
        PrefixFrame.arityLeft, prefixConsumeLeaf_add_two, framesOpenSlots, ne_eq,
        List.cons_ne_nil, not_false_eq_true, and_true, true_and]
      omega
    | binaryRight op left =>
      have h := ih (.binary op left e)
      simp only [plugFrames]
      cases hplug : plugFrames rest (.binary op left e) with
      | inl root =>
        rw [hplug] at h
        refine ⟨?_, ?_, ?_⟩
        · simpa only [framesPrefix, PrefixFrame.prefixTokens, List.append_assoc,
            List.cons_append, Expr.toPrefix_binary] using h.1
        · rw [h.2.1]
          simp only [framesDepth, List.length_cons, Expr.depth_binary]
          omega
        · simpa only [List.map_cons, PrefixFrame.arityLeft, prefixConsumeLeaf_one] using h.2.2
      | inr fs' =>
        rw [hplug] at h
        refine ⟨?_, ?_, ?_, ?_, h.2.2.2.2⟩
        · simpa only [framesPrefix, PrefixFrame.prefixTokens, List.append_assoc,
            List.cons_append, Expr.toPrefix_binary] using h.1
        · rw [h.2.1]
          simp only [framesDepth, List.length_cons, Expr.depth_binary]
          omega
        · simpa only [List.map_cons, PrefixFrame.arityLeft, prefixConsumeLeaf_one] using h.2.2.1
        · simpa only [framesOpenSlots] using h.2.2.2.1

/-- Complete any open prefix frame stack `fs` by filling all remaining operand slots with the
leaf `l`, achieving exact depth `framesDepth fs`. -/
private theorem exists_leaf_completion (l : L) (fs : List (PrefixFrame L U B)) :
    ∃ (k : ℕ) (e : Expr L U B),
      e.toPrefix = framesPrefix fs ++ List.replicate k (.leaf l) ∧
        e.depth = framesDepth fs ∧
        k = framesOpenSlots fs + 1 := by
  generalize hn : framesOpenSlots fs = m
  induction m generalizing fs with
  | zero =>
    have hspec := plugFrames_spec fs (.leaf l)
    cases hplug : plugFrames fs (.leaf l) with
    | inl root =>
      rw [hplug] at hspec
      refine ⟨1, root, ?_, ?_, by omega⟩
      · simpa only [List.replicate_one, Expr.toPrefix_leaf] using hspec.1
      · rw [hspec.2.1]
        have hlen := framesLength_le_framesDepth fs
        simp only [Expr.depth_leaf, Nat.add_zero]
        omega
    | inr fs' =>
      rw [hplug] at hspec
      omega
  | succ m ih =>
    have hspec := plugFrames_spec fs (.leaf l)
    cases hplug : plugFrames fs (.leaf l) with
    | inl root =>
      rw [hplug] at hspec
      have hcnt : numLeaves root.toPrefix = numBinary root.toPrefix + 1 :=
        root.numLeaves_toPrefix_eq_numBinary_add_one
      -- We show directly that `plugFrames fs e = Sum.inl _` implies `framesOpenSlots fs = 0`.
      exfalso
      have hzero : ∀ (gs : List (PrefixFrame L U B)) (e : Expr L U B) (r : Expr L U B),
          plugFrames gs e = Sum.inl r → framesOpenSlots gs = 0 := by
        intro gs
        induction gs with
        | nil => intro _ _ _; rfl
        | cons g rest ihg =>
          intro e r h
          cases g with
          | unary _ => exact ihg _ _ h
          | binaryLeft _ => simp only [plugFrames, reduceCtorEq] at h
          | binaryRight _ _ => exact ihg _ _ h
      have := hzero fs (.leaf l) root hplug
      omega
    | inr fs' =>
      rw [hplug] at hspec
      obtain ⟨k, root, hpre, hdep, hk⟩ := ih fs' (by omega)
      refine ⟨k + 1, root, ?_, ?_, by omega⟩
      · rw [hpre, hspec.1, List.append_assoc, Expr.toPrefix_leaf, List.singleton_append,
          ← List.replicate_succ]
      · rw [hdep, hspec.2.1]
        have hlen := framesLength_le_framesDepth fs
        simp only [Expr.depth_leaf, Nat.add_zero]
        omega

/-- Representation of a valid partial or completed prefix string via the prefix zipper. -/
private inductive PrefixZipperState (L : Type u) (U : Type v) (B : Type w) : Type max u v w
  | empty : PrefixZipperState L U B
  | openStack (fs : List (PrefixFrame L U B)) (hne : fs ≠ []) : PrefixZipperState L U B
  | done (e : Expr L U B) : PrefixZipperState L U B

private def PrefixZipperState.matchesWord (w : List (Token L U B)) :
    PrefixZipperState L U B → Prop
  | .empty => w = []
  | .openStack fs _ =>
    framesPrefix fs = w ∧
      (PrefixState.run w).stack = fs.map PrefixFrame.arityLeft ∧
      (PrefixState.run w).minDepth = framesDepth fs ∧
      (PrefixState.run w).numLeaves + (framesOpenSlots fs + 1) =
        (PrefixState.run w).numBinary + 1 ∧
      w ≠ []
  | .done e => e.toPrefix = w

private theorem PrefixZipperState.step_matches {w : List (Token L U B)}
    {z : PrefixZipperState L U B}
    (hz : z.matchesWord w) (t : Token L U B)
    (hnotDone : ∀ e, z ≠ .done e) :
    ∃ z' : PrefixZipperState L U B, z'.matchesWord (w ++ [t]) := by
  cases z with
  | done e => exact (hnotDone e rfl).elim
  | empty =>
    subst hz
    cases t with
    | leaf l =>
      exact ⟨.done (.leaf l), by simp only [PrefixZipperState.matchesWord, Expr.toPrefix_leaf,
        List.nil_append]⟩
    | unary op =>
      refine ⟨.openStack [.unary op] (List.cons_ne_nil _ _), ?_⟩
      simp only [PrefixZipperState.matchesWord, framesPrefix, PrefixFrame.prefixTokens,
        List.nil_append, PrefixState.run, PrefixState.runFrom_cons, PrefixState.init,
        PrefixState.step_unary, PrefixState.runFrom_nil, List.map_cons, List.map_nil,
        PrefixFrame.arityLeft, framesDepth, List.length_nil, Nat.zero_add,
        Nat.max_eq_right (Nat.zero_le _), framesOpenSlots, ne_eq, List.cons_ne_nil,
        not_false_eq_true, and_self]
    | binary op =>
      refine ⟨.openStack [.binaryLeft op] (List.cons_ne_nil _ _), ?_⟩
      simp only [PrefixZipperState.matchesWord, framesPrefix, PrefixFrame.prefixTokens,
        List.nil_append, PrefixState.run, PrefixState.runFrom_cons, PrefixState.init,
        PrefixState.step_binary, PrefixState.runFrom_nil, List.map_cons, List.map_nil,
        PrefixFrame.arityLeft, framesDepth, List.length_nil, Nat.zero_add,
        Nat.max_eq_right (Nat.zero_le _), framesOpenSlots, ne_eq, List.cons_ne_nil,
        not_false_eq_true, and_self]
  | openStack fs hne =>
    obtain ⟨hpre, hstk, hdep, hcnt, hwne⟩ := hz
    cases t with
    | unary op =>
      refine ⟨.openStack (.unary op :: fs) (List.cons_ne_nil _ _), ?_⟩
      refine ⟨?_, ?_, ?_, ?_, List.append_ne_nil_of_left_ne_nil hwne _⟩
      · simp only [framesPrefix, PrefixFrame.prefixTokens, hpre]
      · simp only [PrefixState.run_append, PrefixState.runFrom_cons, PrefixState.step_unary,
          PrefixState.runFrom_nil, hstk, List.map_cons, PrefixFrame.arityLeft]
      · simp only [PrefixState.run_append, PrefixState.runFrom_cons, PrefixState.step_unary,
          PrefixState.runFrom_nil, hdep, hstk, List.length_map, framesDepth]
      · simp only [PrefixState.run_append, PrefixState.runFrom_cons, PrefixState.step_unary,
          PrefixState.runFrom_nil, framesOpenSlots]
        exact hcnt
    | binary op =>
      refine ⟨.openStack (.binaryLeft op :: fs) (List.cons_ne_nil _ _), ?_⟩
      refine ⟨?_, ?_, ?_, ?_, List.append_ne_nil_of_left_ne_nil hwne _⟩
      · simp only [framesPrefix, PrefixFrame.prefixTokens, hpre]
      · simp only [PrefixState.run_append, PrefixState.runFrom_cons, PrefixState.step_binary,
          PrefixState.runFrom_nil, hstk, List.map_cons, PrefixFrame.arityLeft]
      · simp only [PrefixState.run_append, PrefixState.runFrom_cons, PrefixState.step_binary,
          PrefixState.runFrom_nil, hdep, hstk, List.length_map, framesDepth]
      · simp only [PrefixState.run_append, PrefixState.runFrom_cons, PrefixState.step_binary,
          PrefixState.runFrom_nil, framesOpenSlots]
        omega
    | leaf l =>
      have hspec := plugFrames_spec fs (.leaf l)
      cases hplug : plugFrames fs (.leaf l) with
      | inl root =>
        rw [hplug] at hspec
        refine ⟨.done root, ?_⟩
        simpa only [PrefixZipperState.matchesWord, hpre, Expr.toPrefix_leaf] using hspec.1
      | inr fs' =>
        rw [hplug] at hspec
        refine ⟨.openStack fs' hspec.2.2.2.2, ?_⟩
        refine ⟨?_, ?_, ?_, ?_, List.append_ne_nil_of_left_ne_nil hwne _⟩
        · simpa only [hpre, Expr.toPrefix_leaf] using hspec.1
        · simp only [PrefixState.run_append, PrefixState.runFrom_cons, PrefixState.step_leaf,
            PrefixState.runFrom_nil, hstk, hspec.2.2.1]
        · simp only [PrefixState.run_append, PrefixState.runFrom_cons, PrefixState.step_leaf,
            PrefixState.runFrom_nil, hdep, hstk, List.length_map, hspec.2.1, Expr.depth_leaf,
            Nat.add_zero]
        · simp only [PrefixState.run_append, PrefixState.runFrom_cons, PrefixState.step_leaf,
            PrefixState.runFrom_nil]
          omega

end PrefixZipper

/-! ### Section 2.3 Fixed-Depth Prefix Grammar -/

section PrefixGrammar

variable {L : Type u} {U : Type v} {B : Type w}

/-- Legal-token predicate of the Fixed-Depth Prefix Grammar (Section 2.3, `main.tex:239-253`).
- On the first step (`w = []`): leaves iff `N = 0`; unary or binary operators iff `N > 0`.
- On subsequent steps (`w ≠ []`):
  - Unary / binary operators are legal iff the current expression is not yet complete and
    appending the operator keeps `minDepth ≤ N`.
  - Leaves are legal iff both forbidden conditions of Section 2.3 fail:
    (1) `num_leaves ≠ num_binary + 1`, and
    (2) `¬ (next_min_depth < N ∧ num_leaves = num_binary)`. -/
def prefixAllowed (N : ℕ) (w : List (Token L U B)) (t : Token L U B) : Prop :=
  if w = [] then
    if N = 0 then
      t.isLeaf = true
    else
      t.isUnary = true ∨ t.isBinary = true
  else
    let st := PrefixState.run w
    let st' := st.step t
    match t with
    | .unary _ => st.numLeaves ≠ st.numBinary + 1 ∧ st'.minDepth ≤ N
    | .binary _ => st.numLeaves ≠ st.numBinary + 1 ∧ st'.minDepth ≤ N
    | .leaf _ =>
      st.numLeaves ≠ st.numBinary + 1 ∧ ¬ (st'.minDepth < N ∧ st.numLeaves = st.numBinary)

/-- Left-to-right derivations under the Section 2.3 Fixed-Depth Prefix Grammar
(Section 2.2, `main.tex:237`). -/
inductive PrefixGrammarDerives (N : ℕ) : List (Token L U B) → Prop
  | nil : PrefixGrammarDerives N []
  | snoc {w : List (Token L U B)} {t : Token L U B}
      (hw : PrefixGrammarDerives N w) (ht : prefixAllowed N w t) :
      PrefixGrammarDerives N (w ++ [t])

/-- Formal language of complete expressions accepted by the Section 2.3 Fixed-Depth Prefix
Grammar. -/
def prefixGrammarLang (N : ℕ) : Language (Token L U B) :=
  { w | PrefixGrammarDerives N w ∧ (PrefixState.run w).isComplete = true }

/-- Membership characterization for `prefixGrammarLang`. -/
theorem mem_prefixGrammarLang_iff (N : ℕ) (w : List (Token L U B)) :
    w ∈ prefixGrammarLang (L := L) (U := U) (B := B) N ↔
      PrefixGrammarDerives N w ∧ (PrefixState.run w).isComplete = true := by rfl

/-- Step-0 rule of Section 2.3 (`main.tex:240`). -/
theorem prefixAllowed_nil_iff (N : ℕ) (t : Token L U B) :
    prefixAllowed N [] t ↔
      (N = 0 ∧ t.isLeaf = true) ∨ (N ≠ 0 ∧ (t.isUnary = true ∨ t.isBinary = true)) := by
  simp only [prefixAllowed, ↓reduceIte]
  by_cases hN : N = 0
  · simp only [hN, ↓reduceIte, true_and, ne_eq, not_true_eq_false, false_and, or_false]
  · simp only [hN, ↓reduceIte, false_and, ne_eq, not_false_eq_true, true_and, false_or]

/-- Unary rule of Section 2.3 (`main.tex:244`). -/
theorem prefixAllowed_unary_of_ne_nil {N : ℕ} {w : List (Token L U B)} (hw : w ≠ []) (op : U) :
    prefixAllowed N w (.unary op) ↔
      (PrefixState.run w).numLeaves ≠ (PrefixState.run w).numBinary + 1 ∧
        ((PrefixState.run w).step (.unary op : Token L U B)).minDepth ≤ N := by
  simp only [prefixAllowed, hw, ↓reduceIte]

/-- Binary rule of Section 2.3 (`main.tex:246`). -/
theorem prefixAllowed_binary_of_ne_nil {N : ℕ} {w : List (Token L U B)} (hw : w ≠ []) (op : B) :
    prefixAllowed N w (.binary op) ↔
      (PrefixState.run w).numLeaves ≠ (PrefixState.run w).numBinary + 1 ∧
        ((PrefixState.run w).step (.binary op : Token L U B)).minDepth ≤ N := by
  simp only [prefixAllowed, hw, ↓reduceIte]

/-- Leaf rule of Section 2.3 (`main.tex:247-252`). -/
theorem prefixAllowed_leaf_of_ne_nil {N : ℕ} {w : List (Token L U B)} (hw : w ≠ []) (l : L) :
    prefixAllowed N w (.leaf l) ↔
      (PrefixState.run w).numLeaves ≠ (PrefixState.run w).numBinary + 1 ∧
        ¬ (((PrefixState.run w).step (.leaf l : Token L U B)).minDepth < N ∧
            (PrefixState.run w).numLeaves = (PrefixState.run w).numBinary) := by
  simp only [prefixAllowed, hw, ↓reduceIte]

/-- No token is allowed once a prefix derivation reaches a complete expression. -/
theorem not_prefixAllowed_of_isComplete {N : ℕ} {w : List (Token L U B)}
    (hc : (PrefixState.run w).isComplete = true) (t : Token L U B) :
    ¬ prefixAllowed N w t := by
  rw [PrefixState.isComplete_iff, PrefixState.run_started_eq_true_iff] at hc
  cases t with
  | leaf l =>
    rw [prefixAllowed_leaf_of_ne_nil hc.1]
    exact fun h ↦ h.1 hc.2
  | unary op =>
    rw [prefixAllowed_unary_of_ne_nil hc.1]
    exact fun h ↦ h.1 hc.2
  | binary op =>
    rw [prefixAllowed_binary_of_ne_nil hc.1]
    exact fun h ↦ h.1 hc.2

/-- Every derived prefix string matches a valid zipper state with `minDepth ≤ N`, and if complete,
its exact depth equals `N`. -/
private theorem prefixGrammarDerives_invariant {N : ℕ} {w : List (Token L U B)}
    (hw : PrefixGrammarDerives N w) :
    ∃ z : PrefixZipperState L U B, z.matchesWord w ∧
      (PrefixState.run w).minDepth ≤ N ∧
      (∀ e, z = .done e → e.depth = N) := by
  induction hw with
  | nil =>
    exact ⟨.empty, rfl, Nat.zero_le N, fun _ h ↦ nomatch h⟩
  | @snoc w t hw ht ih =>
    obtain ⟨z, hz, hmin, hdone⟩ := ih
    have hnotDone : ∀ e, z ≠ .done e := by
      rintro e rfl
      have hc : (PrefixState.run w).isComplete = true := by
        rw [PrefixState.isComplete_iff, ← hz, PrefixState.run_toPrefix]
        exact ⟨rfl, e.numLeaves_toPrefix_eq_numBinary_add_one⟩
      exact not_prefixAllowed_of_isComplete hc t ht
    obtain ⟨z', hz'⟩ := PrefixZipperState.step_matches hz t hnotDone
    refine ⟨z', hz', ?_, ?_⟩
    · cases z with
      | done e => exact (hnotDone e rfl).elim
      | empty =>
        subst hz
        rw [prefixAllowed_nil_iff] at ht
        rcases ht with ⟨rfl, hleaf⟩ | ⟨hN, hop⟩
        · cases t with
          | leaf l =>
            simp only [List.nil_append, PrefixState.run, PrefixState.runFrom_cons,
              PrefixState.init, PrefixState.step_leaf, PrefixState.runFrom_nil,
              List.length_nil, Nat.max_self, le_refl]
          | unary _ => simp only [Token.isLeaf_unary, Bool.false_eq_true] at hleaf
          | binary _ => simp only [Token.isLeaf_binary, Bool.false_eq_true] at hleaf
        · cases t with
          | leaf _ =>
            simp only [Token.isUnary_leaf, Token.isBinary_leaf, Bool.false_eq_true, or_self] at hop
          | unary _ =>
            simp only [List.nil_append, PrefixState.run, PrefixState.runFrom_cons,
              PrefixState.init, PrefixState.step_unary, PrefixState.runFrom_nil,
              List.length_nil, Nat.zero_add, Nat.max_eq_right (Nat.zero_le _)]
            omega
          | binary _ =>
            simp only [List.nil_append, PrefixState.run, PrefixState.runFrom_cons,
              PrefixState.init, PrefixState.step_binary, PrefixState.runFrom_nil,
              List.length_nil, Nat.zero_add, Nat.max_eq_right (Nat.zero_le _)]
            omega
      | openStack fs hne =>
        obtain ⟨_, hstk, hdep, _, hwne⟩ := hz
        cases t with
        | unary op =>
          rw [prefixAllowed_unary_of_ne_nil hwne] at ht
          simpa only [PrefixState.run_append, PrefixState.runFrom_cons, PrefixState.runFrom_nil]
            using ht.2
        | binary op =>
          rw [prefixAllowed_binary_of_ne_nil hwne] at ht
          simpa only [PrefixState.run_append, PrefixState.runFrom_cons, PrefixState.runFrom_nil]
            using ht.2
        | leaf l =>
          simp only [PrefixState.run_append, PrefixState.runFrom_cons, PrefixState.step_leaf,
            PrefixState.runFrom_nil]
          have hlen : (PrefixState.run w).stack.length ≤ (PrefixState.run w).minDepth := by
            rw [hstk, hdep, List.length_map]
            exact framesLength_le_framesDepth fs
          omega
    · rintro e rfl
      have hrun : (PrefixState.run (w ++ [t])).minDepth = e.depth := by
        rw [← hz', PrefixState.run_toPrefix]
      cases z with
      | done e₀ => exact (hnotDone e₀ rfl).elim
      | empty =>
        subst hz
        rw [prefixAllowed_nil_iff] at ht
        rcases ht with ⟨rfl, hleaf⟩ | ⟨hN, hop⟩
        · cases t with
          | leaf l =>
            have he : e = .leaf l := by
              apply Expr.toPrefix_injective
              simpa only [PrefixZipperState.matchesWord, List.nil_append, Expr.toPrefix_leaf]
                using hz'
            rw [he, Expr.depth_leaf]
          | unary _ => simp only [Token.isLeaf_unary, Bool.false_eq_true] at hleaf
          | binary _ => simp only [Token.isLeaf_binary, Bool.false_eq_true] at hleaf
        · cases t with
          | leaf _ =>
            simp only [Token.isUnary_leaf, Token.isBinary_leaf, Bool.false_eq_true, or_self] at hop
          | unary op =>
            have hcnt := e.numLeaves_toPrefix_eq_numBinary_add_one
            rw [hz'] at hcnt
            simp only [List.nil_append, numLeaves_cons, numLeaves_nil, Token.isLeaf_unary,
              Bool.false_eq_true, ↓reduceIte, numBinary_cons, numBinary_nil,
              Token.isBinary_unary] at hcnt
            omega
          | binary op =>
            have hcnt := e.numLeaves_toPrefix_eq_numBinary_add_one
            rw [hz'] at hcnt
            simp only [List.nil_append, numLeaves_cons, numLeaves_nil, Token.isLeaf_binary,
              Bool.false_eq_true, ↓reduceIte, numBinary_cons, numBinary_nil,
              Token.isBinary_binary] at hcnt
            omega
      | openStack fs hne =>
        obtain ⟨_, hstk, hdep, hcnt, hwne⟩ := hz
        cases t with
        | unary op =>
          exfalso
          have hcnt_e := e.numLeaves_toPrefix_eq_numBinary_add_one
          rw [hz', numLeaves_append, numBinary_append] at hcnt_e
          simp only [numLeaves_cons, numLeaves_nil, Token.isLeaf_unary, Bool.false_eq_true,
            ↓reduceIte, numBinary_cons, numBinary_nil, Token.isBinary_unary,
            PrefixState.run_numLeaves, PrefixState.run_numBinary] at hcnt_e hcnt
          omega
        | binary op =>
          exfalso
          have hcnt_e := e.numLeaves_toPrefix_eq_numBinary_add_one
          rw [hz', numLeaves_append, numBinary_append] at hcnt_e
          simp only [numLeaves_cons, numLeaves_nil, Token.isLeaf_binary, Bool.false_eq_true,
            ↓reduceIte, numBinary_cons, numBinary_nil, Token.isBinary_binary,
            PrefixState.run_numLeaves, PrefixState.run_numBinary] at hcnt_e hcnt
          omega
        | leaf l =>
          rw [prefixAllowed_leaf_of_ne_nil hwne] at ht
          have hcnt_e := e.numLeaves_toPrefix_eq_numBinary_add_one
          rw [hz', numLeaves_append, numBinary_append] at hcnt_e
          simp only [numLeaves_cons, numLeaves_nil, Token.isLeaf_leaf, ↓reduceIte,
            numBinary_cons, numBinary_nil, Token.isBinary_leaf, Bool.false_eq_true,
            Nat.add_zero, Nat.zero_add] at hcnt_e
          have hlb : (PrefixState.run w).numLeaves = (PrefixState.run w).numBinary := by
            simp only [PrefixState.run_numLeaves, PrefixState.run_numBinary]
            omega
          have hstep : ((PrefixState.run w).step (.leaf l : Token L U B)).minDepth = e.depth := by
            simpa only [PrefixState.run_append, PrefixState.runFrom_cons,
              PrefixState.runFrom_nil] using hrun
          have hge : N ≤ e.depth := by
            by_contra hlt
            push Not at hlt
            exact ht.2 ⟨hstep.symm ▸ hlt, hlb⟩
          have hle : e.depth ≤ N := by
            rw [← hstep, PrefixState.step_leaf]
            dsimp only
            have hlen : (PrefixState.run w).stack.length ≤ (PrefixState.run w).minDepth := by
              rw [hstk, hdep, List.length_map]
              exact framesLength_le_framesDepth fs
            omega
          omega

/-- Exact minimum completion depth theorem: on any nonempty incomplete prefix derivation `w`
with `[Nonempty L]`, `(PrefixState.run w).minDepth` is achieved by a valid completion of `w`,
and every valid completion of `w` has depth at least `(PrefixState.run w).minDepth`. -/
theorem prefixState_minDepth_eq_min [Nonempty L] {N : ℕ} {w : List (Token L U B)}
    (hw : PrefixGrammarDerives N w) (hne : w ≠ []) :
    (∃ e : Expr L U B, w <+: e.toPrefix ∧ e.depth = (PrefixState.run w).minDepth) ∧
      (∀ e : Expr L U B, w <+: e.toPrefix → (PrefixState.run w).minDepth ≤ e.depth) := by
  refine ⟨?_, fun e hpre ↦ PrefixState.minDepth_le_of_prefix_toPrefix hpre⟩
  obtain ⟨z, hz, _, _⟩ := prefixGrammarDerives_invariant hw
  cases z with
  | empty => exact (hne hz).elim
  | done e =>
    refine ⟨e, ⟨[], by rw [List.append_nil]; exact hz.symm⟩, ?_⟩
    rw [← hz, PrefixState.run_toPrefix]
  | openStack fs _ =>
    obtain ⟨l⟩ := ‹Nonempty L›
    obtain ⟨hpre, _, hdep, _, _⟩ := hz
    obtain ⟨k, e, hepre, hedep, _⟩ := exists_leaf_completion l fs
    refine ⟨e, ⟨List.replicate k (.leaf l), ?_⟩, ?_⟩
    · rw [← hpre, hepre]
    · rw [hedep, hdep]

/-- Semantic equivalence of the unary operator rule (Section 2.3, `main.tex:244`): on any
nonempty derived partial prefix string `w`, a unary operator is allowed iff appending it can yield
a valid expression of depth `≤ N`. -/
theorem prefixAllowed_unary_iff_exists_completion [Nonempty L] {N : ℕ} {w : List (Token L U B)}
    (hw : PrefixGrammarDerives N w) (hne : w ≠ []) (op : U) :
    prefixAllowed N w (.unary op) ↔
      ∃ e : Expr L U B, (w ++ [.unary op]) <+: e.toPrefix ∧ e.depth ≤ N := by
  constructor
  · intro hall
    have hw' : PrefixGrammarDerives N (w ++ [.unary op]) := .snoc hw hall
    obtain ⟨⟨e, hpre, hdep⟩, _⟩ :=
      prefixState_minDepth_eq_min hw' (List.append_ne_nil_of_left_ne_nil hne _)
    obtain ⟨_, _, hle, _⟩ := prefixGrammarDerives_invariant hw'
    exact ⟨e, hpre, hdep ▸ hle⟩
  · rintro ⟨e, hpre, hdep⟩
    rw [prefixAllowed_unary_of_ne_nil hne]
    constructor
    · intro hEq
      obtain ⟨z, hz, _, _⟩ := prefixGrammarDerives_invariant hw
      cases z with
      | empty => exact hne hz
      | openStack fs _ =>
        obtain ⟨_, _, _, hcnt, _⟩ := hz
        omega
      | done e₀ =>
        obtain ⟨v, hv⟩ := hpre
        rw [← hz, List.append_assoc] at hv
        exact Expr.toPrefix_append_ne_toPrefix (List.cons_ne_nil _ _) hv
    · have hle := PrefixState.minDepth_le_of_prefix_toPrefix hpre
      simp only [PrefixState.run_append, PrefixState.runFrom_cons, PrefixState.runFrom_nil] at hle
      exact le_trans hle hdep

/-- Semantic equivalence of the binary operator rule (Section 2.3, `main.tex:246`): on any
nonempty derived partial prefix string `w`, a binary operator is allowed iff appending it can yield
a valid expression of depth `≤ N`. -/
theorem prefixAllowed_binary_iff_exists_completion [Nonempty L] {N : ℕ} {w : List (Token L U B)}
    (hw : PrefixGrammarDerives N w) (hne : w ≠ []) (op : B) :
    prefixAllowed N w (.binary op) ↔
      ∃ e : Expr L U B, (w ++ [.binary op]) <+: e.toPrefix ∧ e.depth ≤ N := by
  constructor
  · intro hall
    have hw' : PrefixGrammarDerives N (w ++ [.binary op]) := .snoc hw hall
    obtain ⟨⟨e, hpre, hdep⟩, _⟩ :=
      prefixState_minDepth_eq_min hw' (List.append_ne_nil_of_left_ne_nil hne _)
    obtain ⟨_, _, hle, _⟩ := prefixGrammarDerives_invariant hw'
    exact ⟨e, hpre, hdep ▸ hle⟩
  · rintro ⟨e, hpre, hdep⟩
    rw [prefixAllowed_binary_of_ne_nil hne]
    constructor
    · intro hEq
      obtain ⟨z, hz, _, _⟩ := prefixGrammarDerives_invariant hw
      cases z with
      | empty => exact hne hz
      | openStack fs _ =>
        obtain ⟨_, _, _, hcnt, _⟩ := hz
        omega
      | done e₀ =>
        obtain ⟨v, hv⟩ := hpre
        rw [← hz, List.append_assoc] at hv
        exact Expr.toPrefix_append_ne_toPrefix (List.cons_ne_nil _ _) hv
    · have hle := PrefixState.minDepth_le_of_prefix_toPrefix hpre
      simp only [PrefixState.run_append, PrefixState.runFrom_cons, PrefixState.runFrom_nil] at hle
      exact le_trans hle hdep

/-- **Soundness (Faultlessness) of the Prefix Grammar** (Abstract, §1, §2.3, `main.tex:49,61,239`):
every complete word generated by the depth-`N` prefix grammar is the prefix serialization of a
unique expression tree of exact depth `N`. -/
theorem prefixGrammar_sound {N : ℕ} {w : List (Token L U B)}
    (hw : w ∈ prefixGrammarLang N) :
    ∃! e : Expr L U B, e.depth = N ∧ e.toPrefix = w := by
  obtain ⟨hder, hcomp⟩ := hw
  obtain ⟨z, hz, _, hdone⟩ := prefixGrammarDerives_invariant hder
  rw [PrefixState.isComplete_iff, PrefixState.run_started_eq_true_iff] at hcomp
  cases z with
  | empty => exact (hcomp.1 hz).elim
  | openStack fs _ =>
    obtain ⟨_, _, _, hcnt, _⟩ := hz
    omega
  | done e =>
    refine ⟨e, ⟨hdone e rfl, hz⟩, ?_⟩
    rintro e' ⟨_, he'⟩
    exact Expr.toPrefix_injective (he'.trans hz.symm)

/-- Auxiliary lemma: every proper prefix of `e.toPrefix` has `numLeaves ≤ numBinary`. -/
private theorem numLeaves_le_numBinary_of_strict_prefix_toPrefix {e : Expr L U B}
    {w v : List (Token L U B)} (hv : v ≠ []) (heq : w ++ v = e.toPrefix) :
    numLeaves w ≤ numBinary w := by
  induction e generalizing w v with
  | leaf l =>
    cases w with
    | nil => simp only [numLeaves_nil, numBinary_nil, le_refl]
    | cons t tl =>
      simp only [Expr.toPrefix_leaf, List.cons_append, List.cons.injEq] at heq
      have : tl = [] ∧ v = [] := List.append_eq_nil_iff.mp heq.2
      exact (hv this.2).elim
  | unary op e ih =>
    cases w with
    | nil => simp only [numLeaves_nil, numBinary_nil, le_refl]
    | cons t tl =>
      simp only [Expr.toPrefix_unary, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, heq₂⟩
      simp only [numLeaves_cons, Token.isLeaf_unary, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        numBinary_cons, Token.isBinary_unary]
      exact ih hv heq₂
  | binary op l r ihl ihr =>
    cases w with
    | nil => simp only [numLeaves_nil, numBinary_nil, le_refl]
    | cons t tl =>
      simp only [Expr.toPrefix_binary, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, heq₂⟩
      simp only [numLeaves_cons, Token.isLeaf_binary, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        numBinary_cons, Token.isBinary_binary]
      have hsplit := List.append_eq_append_iff.mp heq₂
      rcases hsplit with ⟨a, htl, hr⟩ | ⟨a, htl, hr⟩
      · cases a with
        | nil =>
          simp only [List.append_nil] at htl
          rw [← htl]
          have hlcnt := l.numLeaves_toPrefix_eq_numBinary_add_one
          omega
        | cons x xs =>
          have hlcnt := ihl (List.cons_ne_nil x xs) htl.symm
          omega
      · subst htl
        cases a with
        | nil =>
          simp only [List.append_nil]
          have hlcnt := l.numLeaves_toPrefix_eq_numBinary_add_one
          omega
        | cons x xs =>
          have hrcnt := ihr hv hr.symm
          have hlcnt := l.numLeaves_toPrefix_eq_numBinary_add_one
          simp only [numLeaves_append, numBinary_append]
          omega

/-- **Completeness (Universality) of the Prefix Grammar** (Abstract, §1, §2.3,
`main.tex:49,61,237,239`): every expression tree of exact depth `N` has its prefix serialization
generated step-by-step by the Section 2.3 prefix grammar. -/
theorem prefixGrammar_complete {N : ℕ} (e : Expr L U B) (hdepth : e.depth = N) :
    e.toPrefix ∈ prefixGrammarLang N := by
  suffices hpre : ∀ w : List (Token L U B), w <+: e.toPrefix → PrefixGrammarDerives N w by
    refine ⟨hpre e.toPrefix (List.prefix_refl _), ?_⟩
    rw [PrefixState.isComplete_iff, PrefixState.run_toPrefix]
    exact ⟨rfl, e.numLeaves_toPrefix_eq_numBinary_add_one⟩
  intro w
  induction w using List.reverseRecOn with
  | nil => intro _; exact .nil
  | append_singleton w t ih =>
    intro hwt
    have hw : w <+: e.toPrefix := List.IsPrefix.trans (List.prefix_append w [t]) hwt
    refine .snoc (ih hw) ?_
    obtain ⟨v, hv⟩ := hwt
    cases w with
    | nil =>
      rw [prefixAllowed_nil_iff]
      simp only [List.nil_append, List.singleton_append] at hv
      cases e with
      | leaf l =>
        simp only [Expr.toPrefix_leaf, List.cons.injEq] at hv
        left
        refine ⟨by rw [← hdepth, Expr.depth_leaf], ?_⟩
        rw [hv.1, Token.isLeaf_leaf]
      | unary op e₁ =>
        simp only [Expr.toPrefix_unary, List.cons.injEq] at hv
        right
        refine ⟨by rw [← hdepth, Expr.depth_unary]; omega, Or.inl ?_⟩
        rw [hv.1, Token.isUnary_unary]
      | binary op l r =>
        simp only [Expr.toPrefix_binary, List.cons.injEq] at hv
        right
        refine ⟨by rw [← hdepth, Expr.depth_binary]; omega, Or.inr ?_⟩
        rw [hv.1, Token.isBinary_binary]
    | cons t₀ ws =>
      have hwne : t₀ :: ws ≠ [] := List.cons_ne_nil _ _
      have hproper : numLeaves (t₀ :: ws) ≤ numBinary (t₀ :: ws) :=
        numLeaves_le_numBinary_of_strict_prefix_toPrefix (List.cons_ne_nil t v)
          (by simpa only [List.append_assoc, List.singleton_append] using hv)
      have hmin_le : ((PrefixState.run (t₀ :: ws)).step t).minDepth ≤ N := by
        have h := PrefixState.minDepth_le_of_prefix_toPrefix ⟨v, hv⟩
        simp only [PrefixState.run_append, PrefixState.runFrom_cons, PrefixState.runFrom_nil] at h
        omega
      cases t with
      | unary op =>
        rw [prefixAllowed_unary_of_ne_nil hwne]
        refine ⟨?_, hmin_le⟩
        simp only [PrefixState.run_numLeaves, PrefixState.run_numBinary]
        omega
      | binary op =>
        rw [prefixAllowed_binary_of_ne_nil hwne]
        refine ⟨?_, hmin_le⟩
        simp only [PrefixState.run_numLeaves, PrefixState.run_numBinary]
        omega
      | leaf l =>
        rw [prefixAllowed_leaf_of_ne_nil hwne]
        refine ⟨?_, ?_⟩
        · simp only [PrefixState.run_numLeaves, PrefixState.run_numBinary]
          omega
        · rintro ⟨hlt, hEq⟩
          have hv_nil : v = [] := by
            by_contra hvne
            have hproper' := numLeaves_le_numBinary_of_strict_prefix_toPrefix hvne hv
            rw [numLeaves_append, numBinary_append] at hproper'
            simp only [numLeaves_cons, numLeaves_nil, Token.isLeaf_leaf, ↓reduceIte,
              numBinary_cons, numBinary_nil, Token.isBinary_leaf, Bool.false_eq_true,
              Nat.zero_add] at hproper'
            simp only [PrefixState.run_numLeaves, PrefixState.run_numBinary,
              numLeaves_cons, numBinary_cons] at hEq
            omega
          subst hv_nil
          simp only [List.append_nil] at hv
          have hrun := congrArg PrefixState.minDepth (PrefixState.run_toPrefix e)
          dsimp only at hrun
          rw [← hv, PrefixState.run_append, PrefixState.runFrom_cons,
            PrefixState.runFrom_nil] at hrun
          omega

/-- **Exact Language Characterization of the Section 2.3 Prefix Grammar**:
the set of complete expressions generated by the depth-`N` prefix grammar is identically
`prefixDepthLang N`. -/
theorem prefixGrammarLang_eq_prefixDepthLang (N : ℕ) :
    prefixGrammarLang (L := L) (U := U) (B := B) N = prefixDepthLang N := by
  ext w
  rw [mem_prefixGrammarLang_iff, mem_prefixDepthLang_iff]
  constructor
  · intro hw
    obtain ⟨e, he, _⟩ := prefixGrammar_sound hw
    exact ⟨e, he⟩
  · rintro ⟨e, hdepth, rfl⟩
    exact prefixGrammar_complete e hdepth

/-- **Terminal-state characterization**: assuming leaves exist and (for `N > 0`) at least one
operator exists, a derived prefix string has no legal next token iff it is already complete
(of exact depth `N`). -/
theorem prefixGrammar_terminal_iff_complete [Nonempty L] {N : ℕ}
    (hOp : N = 0 ∨ Nonempty U ∨ Nonempty B) {w : List (Token L U B)}
    (hw : PrefixGrammarDerives N w) :
    (∀ t : Token L U B, ¬ prefixAllowed N w t) ↔ w ∈ prefixGrammarLang N := by
  constructor
  · intro hterm
    obtain ⟨z, hz, hmin, _⟩ := prefixGrammarDerives_invariant hw
    cases z with
    | empty =>
      subst hz
      obtain ⟨l⟩ := ‹Nonempty L›
      rcases hOp with rfl | hU | hB
      · exact (hterm (.leaf l)
          ((prefixAllowed_nil_iff 0 _).mpr (Or.inl ⟨rfl, Token.isLeaf_leaf l⟩))).elim
      · obtain ⟨op⟩ := hU
        by_cases hN : N = 0
        · exact (hterm (.leaf l)
            ((prefixAllowed_nil_iff N _).mpr (Or.inl ⟨hN, Token.isLeaf_leaf l⟩))).elim
        · exact (hterm (.unary op)
            ((prefixAllowed_nil_iff N _).mpr (Or.inr ⟨hN, Or.inl (Token.isUnary_unary op)⟩))).elim
      · obtain ⟨op⟩ := hB
        by_cases hN : N = 0
        · exact (hterm (.leaf l)
            ((prefixAllowed_nil_iff N _).mpr (Or.inl ⟨hN, Token.isLeaf_leaf l⟩))).elim
        · exact (hterm (.binary op)
            ((prefixAllowed_nil_iff N _).mpr
              (Or.inr ⟨hN, Or.inr (Token.isBinary_binary op)⟩))).elim
    | done e =>
      refine ⟨hw, ?_⟩
      rw [PrefixState.isComplete_iff, ← hz, PrefixState.run_toPrefix]
      exact ⟨rfl, e.numLeaves_toPrefix_eq_numBinary_add_one⟩
    | openStack fs _ =>
      exfalso
      obtain ⟨_, hstk, hdep, hcnt, hwne⟩ := hz
      have hne_comp : (PrefixState.run w).numLeaves ≠ (PrefixState.run w).numBinary + 1 := by
        omega
      by_cases hlt : (PrefixState.run w).minDepth < N
      · have hNne : N ≠ 0 := by omega
        have hlen : (PrefixState.run w).stack.length + 1 ≤ N := by
          rw [hstk, List.length_map]
          have := framesLength_le_framesDepth fs
          omega
        rcases hOp with h0 | hU | hB
        · exact hNne h0
        · obtain ⟨op⟩ := hU
          apply hterm (.unary op)
          rw [prefixAllowed_unary_of_ne_nil hwne]
          refine ⟨hne_comp, ?_⟩
          simp only [PrefixState.step_unary]
          omega
        · obtain ⟨op⟩ := hB
          apply hterm (.binary op)
          rw [prefixAllowed_binary_of_ne_nil hwne]
          refine ⟨hne_comp, ?_⟩
          simp only [PrefixState.step_binary]
          omega
      · obtain ⟨l⟩ := ‹Nonempty L›
        apply hterm (.leaf l)
        rw [prefixAllowed_leaf_of_ne_nil hwne]
        refine ⟨hne_comp, ?_⟩
        rintro ⟨hlt', _⟩
        have := PrefixState.le_step_minDepth (PrefixState.run w) (.leaf l : Token L U B)
        omega
  · intro hmem t
    exact not_prefixAllowed_of_isComplete hmem.2 t

/-- **Termination Length Bound**: every partial derivation of the depth-`N` prefix grammar has
length at most `2 ^ (N + 1) - 1`. -/
theorem prefixGrammar_length_le [Nonempty L] {N : ℕ} {w : List (Token L U B)}
    (hw : PrefixGrammarDerives N w) : w.length ≤ 2 ^ (N + 1) - 1 := by
  by_cases hne : w = []
  · subst hne; simp only [List.length_nil, Nat.zero_le]
  · obtain ⟨⟨e, ⟨v, hv⟩, hdep⟩, _⟩ := prefixState_minDepth_eq_min hw hne
    obtain ⟨_, _, hle, _⟩ := prefixGrammarDerives_invariant hw
    have hlen : w.length ≤ e.size := by
      have := congrArg List.length hv
      rw [List.length_append, Expr.toPrefix_length] at this
      omega
    have hbound := e.size_add_one_le_two_pow_depth_add_one
    have hpow : 2 ^ (e.depth + 1) ≤ 2 ^ (N + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- **Dead-End Freedom (Strong Faultlessness) of the Prefix Grammar** (Abstract, §1.1, §2.3,
`main.tex:49,68,239`): every partial prefix string generated by the Section 2.3 grammar can be
extended via legal grammar transitions to a complete depth-`N` expression. -/
theorem prefixGrammar_no_dead_ends [Nonempty L] {N : ℕ}
    (hOp : N = 0 ∨ Nonempty U ∨ Nonempty B) {w : List (Token L U B)}
    (hw : PrefixGrammarDerives N w) :
    ∃ v : List (Token L U B), w ++ v ∈ prefixGrammarLang N := by
  -- Strong induction on remaining fuel `2 ^ (N + 1) - w.length`.
  generalize hfuel : 2 ^ (N + 1) - w.length = k
  induction k using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    by_cases hc : w ∈ prefixGrammarLang N
    · exact ⟨[], by simpa only [List.append_nil] using hc⟩
    · have hnotTerm : ¬ ∀ t : Token L U B, ¬ prefixAllowed N w t := by
        intro hterm
        exact hc ((prefixGrammar_terminal_iff_complete hOp hw).mp hterm)
      push Not at hnotTerm
      obtain ⟨t, ht⟩ := hnotTerm
      have hw' : PrefixGrammarDerives N (w ++ [t]) := .snoc hw ht
      have hlen' : (w ++ [t]).length ≤ 2 ^ (N + 1) - 1 := prefixGrammar_length_le hw'
      simp only [List.length_append, List.length_singleton] at hlen'
      have hpow : 1 ≤ 2 ^ (N + 1) := Nat.one_le_two_pow
      obtain ⟨v, hv⟩ := ih (2 ^ (N + 1) - (w ++ [t]).length) (by
        simp only [List.length_append, List.length_singleton]; omega) hw' rfl
      exact ⟨t :: v, by simpa only [List.append_assoc, List.singleton_append] using hv⟩

end PrefixGrammar

end Papers.arxiv_2410_08137
