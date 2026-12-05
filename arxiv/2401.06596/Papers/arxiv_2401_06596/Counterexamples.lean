module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Löding, Wolfgang Thomas, "On the
   Boolean Closure of Deterministic Top-Down Tree Automata", arXiv:2401.06596,
   https://arxiv.org/abs/2401.06596, DOI: https://doi.org/10.1142/S0129054123480015. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06596.SetAcceptance
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Regular Tree Languages Outside `Bool(T(DTDA))` and Frontier-Check DTDA

This module formalizes Proposition 3 and the concluding remark on DTDA
with regular frontier-check (§3) of Christof Löding and Wolfgang Thomas,
*On the Boolean Closure of Deterministic Top-Down Tree Automata* (`arXiv:2401.06596`).

## Main definitions

- `ExampleSym`, `exampleRank`: the binary ranked alphabet `Σ = Σ₂ ∪ Σ₀` with `Σ₂ = {a}` and
  `Σ₀ = {c, d, e}`.
- `occursCount`, `OccursLeftOf`: symbol occurrence count and left-of ordering via last common
  ancestor.
- `exampleLangT1`, `exampleLangT2`: the regular tree languages `T₁` (`d` occurs only once) and
  `T₂` (`d` occurs left of `e`).
- `FrontierCheckDTDA`, `IsFrontierCheckDTDARecognizable`: DTDA with regular frontier-check
  (Jurvanen–Potthoff–Thomas 1993).

## Main results

- `not_boolClosure_exampleLangT1`, `not_boolClosure_exampleLangT2`,
  `not_boolClosure_exampleLangT1_and_T2` (Proposition 3): neither `T₁` nor `T₂` belongs
  to `Bool(T(DTDA))`.
- `isRegularTreeLang_exampleLangT1`, `isRegularTreeLang_exampleLangT2`: both `T₁` and `T₂` are
  regular tree languages.
- `IsSetDTDARecognizable.isFrontierCheckDTDARecognizable`,
  `isFrontierCheckDTDARecognizable_exampleLangT1`,
  `isFrontierCheckDTDARecognizable_exampleLangT2`: `Bool(T(DTDA))` is strictly contained in the
  class of tree languages recognized by DTDA with regular frontier-check.
-/

public section

namespace Papers.arxiv_2401_06596

/-! ### Binary ranked alphabet `Σ₂ = {a}, Σ₀ = {c, d, e}` -/

/-- The ranked alphabet `Σ = Σ₂ ∪ Σ₀` with `Σ₂ = {a}` and `Σ₀ = {c, d, e}` of Proposition 3. -/
inductive ExampleSym : Type
  | a | c | d | e
  deriving DecidableEq

/-- Rank function for `ExampleSym`: `|a| = 2`, `|c| = |d| = |e| = 0`. -/
@[expose]
def exampleRank : ExampleSym → ℕ
  | .a => 2
  | .c => 0
  | .d => 0
  | .e => 0

private def leftIdx : Fin (exampleRank .a) := ⟨0, by decide⟩
private def rightIdx : Fin (exampleRank .a) := ⟨1, by decide⟩

private def leafCh {b : ExampleSym} (hb : exampleRank b = 0) :
    Fin (exampleRank b) → RankedTree exampleRank :=
  fun i => Fin.elim0 (hb ▸ i)

/-- Helper constructor for leaf trees over `ExampleSym`. -/
def exampleLeaf : ExampleSym → RankedTree exampleRank
  | .c => .node .c (leafCh rfl)
  | .d => .node .d (leafCh rfl)
  | .e => .node .e (leafCh rfl)
  | .a => .node .c (leafCh rfl)

/-- Helper constructor for an `a`-rooted binary tree over `ExampleSym`. -/
def exampleNode (l r : RankedTree exampleRank) : RankedTree exampleRank :=
  .node .a (fun i => if i.val = 0 then l else r)

/-- Number of occurrences of symbol `s` in a tree over `ExampleSym`. -/
def occursCount (s : ExampleSym) : RankedTree exampleRank → ℕ
  | .node b ch =>
      (if b = s then 1 else 0) +
        match b, ch with
        | .a, ch => occursCount s (ch leftIdx) + occursCount s (ch rightIdx)
        | .c, _ => 0
        | .d, _ => 0
        | .e, _ => 0

/-- Predicate asserting that symbol `s` occurs at some node of `t`. -/
def occursIn (s : ExampleSym) (t : RankedTree exampleRank) : Prop :=
  ∃ u : List ℕ, t.labelAt u = some s

/-- Left-of relation (§3): symbol `s₁` occurs left of symbol `s₂` in `t` iff
there are nodes `u, v ∈ dom(t)` labeled `s₁` and `s₂` whose last common ancestor `w` has `u` in
its left subtree (`w ++ [1] <+: u`) and `v` in its right subtree (`w ++ [2] <+: v`). -/
def OccursLeftOf (s₁ s₂ : ExampleSym) (t : RankedTree exampleRank) : Prop :=
  ∃ u v w : List ℕ,
    t.labelAt u = some s₁ ∧ t.labelAt v = some s₂ ∧
    w ++ [1] <+: u ∧ w ++ [2] <+: v

/-- The tree language `T₁ = {t | d occurs only once in t}` of Proposition 3. -/
def exampleLangT1 : Set (RankedTree exampleRank) :=
  {t | occursCount .d t = 1}

/-- The tree language `T₂ = {t | d occurs left of e in t}` of Proposition 3. -/
def exampleLangT2 : Set (RankedTree exampleRank) :=
  {t | OccursLeftOf .d .e t}

/-! ### Structural properties of `occursCount`, `occursIn`, and `OccursLeftOf` -/

private theorem occursCount_exampleNode (s : ExampleSym) (l r : RankedTree exampleRank) :
    occursCount s (exampleNode l r) =
      (if ExampleSym.a = s then 1 else 0) + (occursCount s l + occursCount s r) := by
  rfl

private theorem occursCount_leaf_d_c : occursCount .d (exampleLeaf .c) = 0 := by rfl
private theorem occursCount_leaf_d_d : occursCount .d (exampleLeaf .d) = 1 := by rfl
private theorem occursCount_leaf_d_e : occursCount .d (exampleLeaf .e) = 0 := by rfl

private theorem labelAt_exampleNode_nil (l r : RankedTree exampleRank) :
    (exampleNode l r).labelAt [] = some .a := by
  rw [exampleNode, RankedTree.labelAt_nil]

private theorem labelAt_exampleNode_cons (l r : RankedTree exampleRank) (k : ℕ) (u : List ℕ) :
    (exampleNode l r).labelAt (k :: u) =
      if k = 1 then l.labelAt u else if k = 2 then r.labelAt u else none := by
  rw [exampleNode, RankedTree.labelAt_cons]
  by_cases h1 : k = 1
  · subst h1; simp [exampleRank]
  · by_cases h2 : k = 2
    · subst h2; simp [exampleRank]
    · have hnot : ¬ (1 ≤ k ∧ k - 1 < exampleRank .a) := by simp [exampleRank]; omega
      simp [h1, h2, hnot]

private theorem labelAt_leaf_eq (b : ExampleSym) (hb : b ≠ .a) (u : List ℕ) :
    (exampleLeaf b).labelAt u = if u = [] then some b else none := by
  cases b with
  | a => exact absurd rfl hb
  | c =>
    cases u with
    | nil => rw [exampleLeaf, RankedTree.labelAt_nil]; rfl
    | cons k v => rw [exampleLeaf, RankedTree.labelAt_cons]; simp [exampleRank]
  | d =>
    cases u with
    | nil => rw [exampleLeaf, RankedTree.labelAt_nil]; rfl
    | cons k v => rw [exampleLeaf, RankedTree.labelAt_cons]; simp [exampleRank]
  | e =>
    cases u with
    | nil => rw [exampleLeaf, RankedTree.labelAt_nil]; rfl
    | cons k v => rw [exampleLeaf, RankedTree.labelAt_cons]; simp [exampleRank]

private theorem occursIn_exampleLeaf (s b : ExampleSym) (hb : b ≠ .a) :
    occursIn s (exampleLeaf b) ↔ b = s := by
  simp only [occursIn, labelAt_leaf_eq b hb]
  constructor
  · rintro ⟨u, hu⟩
    split_ifs at hu with hnil
    exact Option.some.inj hu
  · rintro rfl
    exact ⟨[], by simp⟩

private theorem occursIn_exampleNode (s : ExampleSym) (l r : RankedTree exampleRank) :
    occursIn s (exampleNode l r) ↔ ExampleSym.a = s ∨ occursIn s l ∨ occursIn s r := by
  constructor
  · rintro ⟨u, hu⟩
    cases u with
    | nil =>
      rw [labelAt_exampleNode_nil] at hu
      exact Or.inl (Option.some.inj hu)
    | cons k v =>
      rw [labelAt_exampleNode_cons] at hu
      split_ifs at hu with h1 h2
      · exact Or.inr (Or.inl ⟨v, hu⟩)
      · exact Or.inr (Or.inr ⟨v, hu⟩)
  · rintro (rfl | ⟨v, hv⟩ | ⟨v, hv⟩)
    · exact ⟨[], labelAt_exampleNode_nil l r⟩
    · exact ⟨1 :: v, by rw [labelAt_exampleNode_cons]; simpa using hv⟩
    · exact ⟨2 :: v, by rw [labelAt_exampleNode_cons]; simpa using hv⟩

private theorem not_occursLeftOf_leaf (s₁ s₂ b : ExampleSym) (hb : b ≠ .a) :
    ¬ OccursLeftOf s₁ s₂ (exampleLeaf b) := by
  rintro ⟨u, _, w, hu, _, hwu, _⟩
  rw [labelAt_leaf_eq b hb] at hu
  split_ifs at hu with hnil
  subst hnil
  rcases hwu with ⟨t, ht⟩
  have hlen := congrArg List.length ht
  simp at hlen

private theorem occursLeftOf_exampleNode (s₁ s₂ : ExampleSym) (l r : RankedTree exampleRank) :
    OccursLeftOf s₁ s₂ (exampleNode l r) ↔
      (occursIn s₁ l ∧ occursIn s₂ r) ∨ OccursLeftOf s₁ s₂ l ∨ OccursLeftOf s₁ s₂ r := by
  constructor
  · rintro ⟨u, v, w, hu, hv, ⟨tu, htu⟩, ⟨tv, htv⟩⟩
    cases w with
    | nil =>
      simp only [List.nil_append, List.cons_append] at htu htv
      subst htu htv
      rw [labelAt_exampleNode_cons] at hu hv
      simp only [↓reduceIte, OfNat.ofNat_ne_one] at hu hv
      exact Or.inl ⟨⟨tu, hu⟩, ⟨tv, hv⟩⟩
    | cons k w' =>
      simp only [List.cons_append] at htu htv
      subst htu htv
      rw [labelAt_exampleNode_cons] at hu hv
      split_ifs at hu with h1 h2
      · subst h1
        simp only [↓reduceIte] at hv
        exact Or.inr (Or.inl ⟨w' ++ [1] ++ tu, w' ++ [2] ++ tv, w', hu, hv, ⟨tu, rfl⟩, ⟨tv, rfl⟩⟩)
      · subst h2
        simp only [OfNat.ofNat_ne_one, ↓reduceIte] at hv
        exact Or.inr (Or.inr ⟨w' ++ [1] ++ tu, w' ++ [2] ++ tv, w', hu, hv, ⟨tu, rfl⟩, ⟨tv, rfl⟩⟩)
  · rintro (⟨⟨u, hu⟩, ⟨v, hv⟩⟩ | ⟨u, v, w, hu, hv, ⟨tu, htu⟩, ⟨tv, htv⟩⟩ |
      ⟨u, v, w, hu, hv, ⟨tu, htu⟩, ⟨tv, htv⟩⟩)
    · refine ⟨1 :: u, 2 :: v, [], ?_, ?_, ⟨u, rfl⟩, ⟨v, rfl⟩⟩
      · rw [labelAt_exampleNode_cons]; simpa using hu
      · rw [labelAt_exampleNode_cons]; simpa using hv
    · refine ⟨1 :: u, 1 :: v, 1 :: w, ?_, ?_, ⟨tu, ?_⟩, ⟨tv, ?_⟩⟩
      · rw [labelAt_exampleNode_cons]; simpa using hu
      · rw [labelAt_exampleNode_cons]; simpa using hv
      · simp [htu]
      · simp [htv]
    · refine ⟨2 :: u, 2 :: v, 2 :: w, ?_, ?_, ⟨tu, ?_⟩, ⟨tv, ?_⟩⟩
      · rw [labelAt_exampleNode_cons]; simpa using hu
      · rw [labelAt_exampleNode_cons]; simpa using hv
      · simp [htu]
      · simp [htv]

/-! ### Right-comb trees and outer-frontier state sets -/

/-- Right-comb tree built from a list `ls` of left-child leaf labels, terminated on the right
by a leaf `c`. -/
private def rightComb : List ExampleSym → RankedTree exampleRank
  | [] => exampleLeaf .c
  | b :: ls => exampleNode (exampleLeaf b) (rightComb ls)

private theorem runStateSet_exampleNode {Q : Type*} (A : SetDTDA exampleRank Q) (q : Q)
    (l r : RankedTree exampleRank) :
    A.runStateSet q (exampleNode l r) =
      A.runStateSet (A.deltaNode q .a leftIdx) l ∪
        A.runStateSet (A.deltaNode q .a rightIdx) r := by
  change A.runStateSet q (.node .a _) = _
  rw [SetDTDA.runStateSet_node_ne_zero A q .a (by decide)]
  ext s
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    rcases i with ⟨v, hv⟩
    change v < 2 at hv
    have hv' : v = 0 ∨ v = 1 := by omega
    rcases hv' with rfl | rfl
    · exact Or.inl (by simpa [leftIdx] using hi)
    · exact Or.inr (by simpa [rightIdx] using hi)
  · rintro (hl | hr)
    · exact ⟨leftIdx, by simpa [leftIdx] using hl⟩
    · exact ⟨rightIdx, by simpa [rightIdx] using hr⟩

private theorem runStateSet_rightComb {Q : Type*} (A : SetDTDA exampleRank Q)
    (q : Q) (ls : List ExampleSym) :
    let rStep : Q → Q := fun s => A.deltaNode s .a rightIdx
    let lStep : Q → Q := fun s => A.deltaNode s .a leftIdx
    A.runStateSet q (rightComb ls) =
      {A.deltaLeaf (rStep^[ls.length] q) .c} ∪
        ⋃ i : Fin ls.length, A.runStateSet (lStep (rStep^[i.val] q)) (exampleLeaf ls[i]) := by
  intro rStep lStep
  induction ls generalizing q with
  | nil =>
    rw [rightComb, exampleLeaf, SetDTDA.runStateSet_node_zero A q .c rfl]
    simp
  | cons b ls ih =>
    rw [rightComb, runStateSet_exampleNode, ih (rStep q)]
    have hiter : ∀ m, rStep^[m] (rStep q) = rStep^[m + 1] q := fun m =>
      (Function.iterate_succ_apply rStep m q).symm
    change A.runStateSet (lStep q) (exampleLeaf b) ∪
        ({A.deltaLeaf (rStep^[ls.length] (rStep q)) .c} ∪
          ⋃ i : Fin ls.length,
            A.runStateSet (lStep (rStep^[i.val] (rStep q))) (exampleLeaf ls[i])) =
      {A.deltaLeaf (rStep^[ls.length + 1] q) .c} ∪
        ⋃ i : Fin (ls.length + 1),
          A.runStateSet (lStep (rStep^[i.val] q)) (exampleLeaf (b :: ls)[i])
    rw [hiter ls.length]
    ext s
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
    constructor
    · rintro (hb | hlast | ⟨i, hi⟩)
      · exact Or.inr ⟨⟨0, Nat.succ_pos _⟩, by simpa using hb⟩
      · exact Or.inl hlast
      · refine Or.inr ⟨i.succ, ?_⟩
        rw [Fin.val_succ, ← hiter i.val]
        exact hi
    · rintro (hlast | ⟨i, hi⟩)
      · exact Or.inr (Or.inl hlast)
      · cases i using Fin.cases with
        | zero => exact Or.inl (by simpa using hi)
        | succ j =>
          refine Or.inr (Or.inr ⟨j, ?_⟩)
          rw [Fin.val_succ, ← hiter j.val] at hi
          exact hi

private theorem exists_orbit_period {Q : Type*} [Finite Q] (f : Q → Q) (q₀ : Q) :
    ∃ k p : ℕ, 0 < p ∧ ∀ m : ℕ, f^[k + m * p] q₀ = f^[k] q₀ := by
  have hnotinj : ¬ Function.Injective (fun n : ℕ => f^[n] q₀) := by
    intro hinj
    exact not_finite_iff_infinite.mpr inferInstance (Finite.of_injective _ hinj)
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨i, j, hij, hne⟩
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hne.symm (by omega)
  refine ⟨i, j - i, by omega, ?_⟩
  have hstep : f^[i + (j - i)] q₀ = f^[i] q₀ := by
    have : i + (j - i) = j := by omega
    rw [this, ← hij]
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hadd : i + (m + 1) * (j - i) = (j - i) + (i + m * (j - i)) := by ring
    rw [hadd, Function.iterate_add_apply, ih, ← Function.iterate_add_apply]
    have hcomm : (j - i) + i = i + (j - i) := by omega
    rw [hcomm, hstep]

private theorem count_ofFn_eq_card_filter {α : Type*} [DecidableEq α] {n : ℕ}
    (f : Fin n → α) (x : α) :
    (List.ofFn f).count x = (Finset.univ.filter fun i : Fin n => f i = x).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, ih (fun i : Fin n => f i.succ)]
    have hcard : (Finset.univ.filter fun i : Fin (n + 1) => f i = x).card =
        (Finset.univ.filter fun i : Fin n => f i.succ = x).card +
          if f 0 = x then 1 else 0 := by
      rw [Fin.univ_succ, Finset.filter_cons]
      split_ifs with h0
      · rw [Finset.card_cons, Finset.filter_map, Finset.card_map]
        rfl
      · rw [Finset.filter_map, Finset.card_map]
        simp
    rw [hcard]
    simp [beq_iff_eq]

/-! ### Helper comb properties for `T₁` and `T₂` -/

private theorem occursCount_d_rightComb (ls : List ExampleSym) (hnoa : ∀ b ∈ ls, b ≠ .a) :
    occursCount .d (rightComb ls) = ls.count .d := by
  induction ls with
  | nil => rfl
  | cons b ls ih =>
    have hb : b ≠ .a := hnoa b (List.mem_cons_self ..)
    have hls : ∀ x ∈ ls, x ≠ .a := fun x hx => hnoa x (List.mem_cons_of_mem _ hx)
    simp only [rightComb, occursCount_exampleNode, ih hls]
    have hda : (if ExampleSym.a = .d then 1 else 0) = 0 := by decide
    rw [hda, Nat.zero_add]
    cases b with
    | a => exact absurd rfl hb
    | c => simp [occursCount_leaf_d_c]
    | d => simp [occursCount_leaf_d_d, Nat.add_comm]
    | e => simp [occursCount_leaf_d_e]

private theorem occursIn_rightComb {s : ExampleSym} (hs : s ≠ .a) (hs' : s ≠ .c)
    (ls : List ExampleSym) (hnoa : ∀ b ∈ ls, b ≠ .a) :
    occursIn s (rightComb ls) ↔ s ∈ ls := by
  induction ls with
  | nil =>
    simp [rightComb, occursIn_exampleLeaf s .c (by decide), hs'.symm]
  | cons b ls ih =>
    have hb : b ≠ .a := hnoa b (List.mem_cons_self ..)
    have hls : ∀ x ∈ ls, x ≠ .a := fun x hx => hnoa x (List.mem_cons_of_mem _ hx)
    simp only [rightComb, occursIn_exampleNode, occursIn_exampleLeaf s b hb, ih hls,
      List.mem_cons]
    have hna : ExampleSym.a ≠ s := hs.symm
    tauto

private theorem occursLeftOf_rightComb (ls : List ExampleSym) (hnoa : ∀ b ∈ ls, b ≠ .a) :
    OccursLeftOf .d .e (rightComb ls) ↔
      ∃ (i j : Fin ls.length), i.val < j.val ∧ ls[i] = .d ∧ ls[j] = .e := by
  induction ls with
  | nil =>
    simp [rightComb, not_occursLeftOf_leaf .d .e .c (by decide)]
  | cons b ls ih =>
    have hb : b ≠ .a := hnoa b (List.mem_cons_self ..)
    have hls : ∀ x ∈ ls, x ≠ .a := fun x hx => hnoa x (List.mem_cons_of_mem _ hx)
    rw [rightComb, occursLeftOf_exampleNode]
    simp only [not_occursLeftOf_leaf .d .e b hb, false_or, occursIn_exampleLeaf .d b hb,
      occursIn_rightComb (s := .e) (by decide) (by decide) ls hls, ih hls]
    constructor
    · rintro (⟨rfl, he⟩ | ⟨i, j, hij, hi, hj⟩)
      · rcases List.mem_iff_getElem.mp he with ⟨j, hjlen, hje⟩
        exact ⟨⟨0, Nat.succ_pos _⟩, ⟨j + 1, Nat.succ_lt_succ hjlen⟩, Nat.succ_pos _, rfl, hje⟩
      · exact ⟨i.succ, j.succ, Nat.succ_lt_succ hij, hi, hj⟩
    · rintro ⟨i, j, hij, hi, hj⟩
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j' =>
          left
          refine ⟨hi, List.mem_iff_getElem.mpr ⟨j'.val, j'.isLt, hj⟩⟩
      | succ i' =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j' =>
          right
          exact ⟨i', j', Nat.lt_of_succ_lt_succ hij, hi, hj⟩

/-! ### Proposition 3: `T₁, T₂ ∉ Bool(T(DTDA))` -/

/-- **Proposition 3, part 1**: the language `T₁` of trees in which `d`
occurs exactly once does not belong to `Bool(T(DTDA))`. -/
theorem not_boolClosure_exampleLangT1 :
    ¬ BoolClosure (dtdaTreeLangs exampleRank) exampleLangT1 := by
  intro hbool
  rcases isSetDTDARecognizable_iff.mp ((isSetDTDARecognizable_iff_boolClosure _).mpr hbool) with
    ⟨Q, _, A, hlang⟩
  let rStep : Q → Q := fun s => A.deltaNode s .a rightIdx
  let lStep : Q → Q := fun s => A.deltaNode s .a leftIdx
  rcases exists_orbit_period rStep A.start with ⟨k, p, hp, hper⟩
  let N : ℕ := k + 3 * p
  let f₁ : Fin N → ExampleSym := fun i => if i.val = k then .d else .c
  let f₁' : Fin N → ExampleSym := fun i => if i.val = k ∨ i.val = k + p then .d else .c
  let ls₁ : List ExampleSym := List.ofFn f₁
  let ls₁' : List ExampleSym := List.ofFn f₁'
  have hlen₁ : ls₁.length = N := List.length_ofFn
  have hlen₁' : ls₁'.length = N := List.length_ofFn
  have hk_lt : k < N := by omega
  have hkp_lt : k + p < N := by omega
  have hk2p_lt : k + 2 * p < N := by omega
  have hrun_eq :
      A.runStateSet A.start (rightComb ls₁) = A.runStateSet A.start (rightComb ls₁') := by
    rw [runStateSet_rightComb, runStateSet_rightComb]
    simp only [hlen₁, hlen₁']
    congr 1
    ext s
    simp only [Set.mem_iUnion]
    have hget₁ : ∀ i : Fin ls₁.length, ls₁[i] = f₁ ⟨i.val, hlen₁ ▸ i.isLt⟩ := fun i => by
      simp [ls₁]
    have hget₁' : ∀ i : Fin ls₁'.length, ls₁'[i] = f₁' ⟨i.val, hlen₁' ▸ i.isLt⟩ := fun i => by
      simp [ls₁']
    constructor
    · rintro ⟨i, hi⟩
      rw [hget₁] at hi
      by_cases hik : i.val = k
      · refine ⟨⟨k, hlen₁'.symm ▸ hk_lt⟩, ?_⟩
        rw [hget₁']
        have hf1 : f₁ ⟨i.val, hlen₁ ▸ i.isLt⟩ = .d := by simp [f₁, hik]
        have hf1' : f₁' ⟨k, hk_lt⟩ = .d := by simp [f₁']
        rw [hf1, hik] at hi
        rw [hf1']
        exact hi
      · by_cases hikp : i.val = k + p
        · refine ⟨⟨k + 2 * p, hlen₁'.symm ▸ hk2p_lt⟩, ?_⟩
          rw [hget₁']
          have hst : rStep^[k + 2 * p] A.start = rStep^[k + p] A.start := by
            have h1 := hper 2
            have h2 := hper 1
            simpa [Nat.one_mul, Nat.mul_comm] using h1.trans h2.symm
          have hne1 : k + 2 * p ≠ k := by omega
          have hne2 : k + 2 * p ≠ k + p := by omega
          have hf1 : f₁ ⟨i.val, hlen₁ ▸ i.isLt⟩ = .c := by
            dsimp only [f₁]; split_ifs; rfl
          have hf1' : f₁' ⟨k + 2 * p, hk2p_lt⟩ = .c := by
            dsimp only [f₁']; split_ifs <;> first | rfl | omega
          rw [hf1, hikp] at hi
          rw [hf1']
          change s ∈ A.runStateSet (lStep (rStep^[k + 2 * p] A.start)) (exampleLeaf .c)
          rw [hst]
          exact hi
        · refine ⟨⟨i.val, hlen₁'.symm ▸ (hlen₁ ▸ i.isLt)⟩, ?_⟩
          rw [hget₁']
          have hf1 : f₁ ⟨i.val, hlen₁ ▸ i.isLt⟩ = .c := by simp [f₁, hik]
          have hf1' : f₁' ⟨i.val, hlen₁ ▸ i.isLt⟩ = .c := by simp [f₁', hik, hikp]
          rw [hf1] at hi
          rw [hf1']
          exact hi
    · rintro ⟨i, hi⟩
      rw [hget₁'] at hi
      by_cases hik : i.val = k
      · refine ⟨⟨k, hlen₁.symm ▸ hk_lt⟩, ?_⟩
        rw [hget₁]
        have hf1' : f₁' ⟨i.val, hlen₁' ▸ i.isLt⟩ = .d := by simp [f₁', hik]
        have hf1 : f₁ ⟨k, hk_lt⟩ = .d := by simp [f₁]
        rw [hf1', hik] at hi
        rw [hf1]
        exact hi
      · by_cases hikp : i.val = k + p
        · refine ⟨⟨k, hlen₁.symm ▸ hk_lt⟩, ?_⟩
          rw [hget₁]
          have hst : rStep^[k + p] A.start = rStep^[k] A.start := by
            simpa [Nat.one_mul] using hper 1
          have hf1' : f₁' ⟨i.val, hlen₁' ▸ i.isLt⟩ = .d := by simp [f₁', hikp]
          have hf1 : f₁ ⟨k, hk_lt⟩ = .d := by simp [f₁]
          rw [hf1', hikp] at hi
          rw [hf1]
          change s ∈ A.runStateSet (lStep (rStep^[k] A.start)) (exampleLeaf .d)
          rw [← hst]
          exact hi
        · refine ⟨⟨i.val, hlen₁.symm ▸ (hlen₁' ▸ i.isLt)⟩, ?_⟩
          rw [hget₁]
          have hf1' : f₁' ⟨i.val, hlen₁' ▸ i.isLt⟩ = .c := by simp [f₁', hik, hikp]
          have hf1 : f₁ ⟨i.val, hlen₁' ▸ i.isLt⟩ = .c := by simp [f₁, hik]
          rw [hf1'] at hi
          rw [hf1]
          exact hi
  have hnoa₁ : ∀ b ∈ ls₁, b ≠ .a := by
    intro b hb
    rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩
    dsimp [f₁]; split_ifs <;> decide
  have hnoa₁' : ∀ b ∈ ls₁', b ≠ .a := by
    intro b hb
    rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩
    dsimp [f₁']; split_ifs <;> decide
  have hcount₁ : ls₁.count .d = 1 := by
    rw [count_ofFn_eq_card_filter]
    have hfilt : (Finset.univ.filter fun i : Fin N => f₁ i = .d) = {⟨k, hk_lt⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        f₁]
      split_ifs with h <;> simp [h]
    rw [hfilt, Finset.card_singleton]
  have hcount₁' : ls₁'.count .d = 2 := by
    rw [count_ofFn_eq_card_filter]
    have hfilt : (Finset.univ.filter fun i : Fin N => f₁' i = .d) =
        {⟨k, hk_lt⟩, ⟨k + p, hkp_lt⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, f₁']
      split_ifs with h <;> simp [h]
    rw [hfilt, Finset.card_pair]
    intro heq
    have hval : k = k + p := congrArg Fin.val heq
    omega
  have ht₁_in : rightComb ls₁ ∈ A.language := by
    rw [hlang]
    change occursCount .d (rightComb ls₁) = 1
    rw [occursCount_d_rightComb ls₁ hnoa₁, hcount₁]
  have ht₁'_in : rightComb ls₁' ∈ A.language := by
    rw [SetDTDA.mem_language] at ht₁_in ⊢
    rw [← hrun_eq]
    exact ht₁_in
  rw [hlang] at ht₁'_in
  change occursCount .d (rightComb ls₁') = 1 at ht₁'_in
  rw [occursCount_d_rightComb ls₁' hnoa₁', hcount₁'] at ht₁'_in
  omega

/-- **Proposition 3, part 2**: the language `T₂` of trees in which `d`
occurs left of `e` does not belong to `Bool(T(DTDA))`. -/
theorem not_boolClosure_exampleLangT2 :
    ¬ BoolClosure (dtdaTreeLangs exampleRank) exampleLangT2 := by
  intro hbool
  rcases isSetDTDARecognizable_iff.mp ((isSetDTDARecognizable_iff_boolClosure _).mpr hbool) with
    ⟨Q, _, A, hlang⟩
  let rStep : Q → Q := fun s => A.deltaNode s .a rightIdx
  let lStep : Q → Q := fun s => A.deltaNode s .a leftIdx
  rcases exists_orbit_period rStep A.start with ⟨k, p, hp, hper⟩
  let N : ℕ := k + 3 * p
  let f₂ : Fin N → ExampleSym :=
    fun i => if i.val = k then .d else if i.val = k + p then .e else .c
  let f₂' : Fin N → ExampleSym :=
    fun i => if i.val = k + 2 * p then .d else if i.val = k + p then .e else .c
  let ls₂ : List ExampleSym := List.ofFn f₂
  let ls₂' : List ExampleSym := List.ofFn f₂'
  have hlen₂ : ls₂.length = N := List.length_ofFn
  have hlen₂' : ls₂'.length = N := List.length_ofFn
  have hk_lt : k < N := by omega
  have hkp_lt : k + p < N := by omega
  have hk2p_lt : k + 2 * p < N := by omega
  have hst2 : rStep^[k + 2 * p] A.start = rStep^[k] A.start := by
    simpa [Nat.mul_comm] using hper 2
  have hrun_eq :
      A.runStateSet A.start (rightComb ls₂) = A.runStateSet A.start (rightComb ls₂') := by
    rw [runStateSet_rightComb, runStateSet_rightComb]
    simp only [hlen₂, hlen₂']
    congr 1
    ext s
    simp only [Set.mem_iUnion]
    have hget₂ : ∀ i : Fin ls₂.length, ls₂[i] = f₂ ⟨i.val, hlen₂ ▸ i.isLt⟩ := fun i => by
      simp [ls₂]
    have hget₂' : ∀ i : Fin ls₂'.length, ls₂'[i] = f₂' ⟨i.val, hlen₂' ▸ i.isLt⟩ := fun i => by
      simp [ls₂']
    constructor
    · rintro ⟨i, hi⟩
      rw [hget₂] at hi
      by_cases hik : i.val = k
      · refine ⟨⟨k + 2 * p, hlen₂'.symm ▸ hk2p_lt⟩, ?_⟩
        rw [hget₂']
        have hf2 : f₂ ⟨i.val, hlen₂ ▸ i.isLt⟩ = .d := by simp [f₂, hik]
        have hf2' : f₂' ⟨k + 2 * p, hk2p_lt⟩ = .d := by simp [f₂']
        rw [hf2, hik] at hi
        rw [hf2']
        change s ∈ A.runStateSet (lStep (rStep^[k + 2 * p] A.start)) (exampleLeaf .d)
        rw [hst2]
        exact hi
      · by_cases hik2p : i.val = k + 2 * p
        · refine ⟨⟨k, hlen₂'.symm ▸ hk_lt⟩, ?_⟩
          rw [hget₂']
          have hf2 : f₂ ⟨i.val, hlen₂ ▸ i.isLt⟩ = .c := by
            dsimp only [f₂]; split_ifs <;> first | rfl | omega
          have hf2' : f₂' ⟨k, hk_lt⟩ = .c := by
            dsimp only [f₂']; split_ifs <;> first | rfl | omega
          rw [hf2, hik2p] at hi
          rw [hf2']
          change s ∈ A.runStateSet (lStep (rStep^[k] A.start)) (exampleLeaf .c)
          rw [← hst2]
          exact hi
        · refine ⟨⟨i.val, hlen₂'.symm ▸ (hlen₂ ▸ i.isLt)⟩, ?_⟩
          rw [hget₂']
          have hfeq : f₂' ⟨i.val, hlen₂ ▸ i.isLt⟩ = f₂ ⟨i.val, hlen₂ ▸ i.isLt⟩ := by
            simp [f₂, f₂', hik, hik2p]
          rw [hfeq]
          exact hi
    · rintro ⟨i, hi⟩
      rw [hget₂'] at hi
      by_cases hik2p : i.val = k + 2 * p
      · refine ⟨⟨k, hlen₂.symm ▸ hk_lt⟩, ?_⟩
        rw [hget₂]
        have hf2' : f₂' ⟨i.val, hlen₂' ▸ i.isLt⟩ = .d := by simp [f₂', hik2p]
        have hf2 : f₂ ⟨k, hk_lt⟩ = .d := by simp [f₂]
        rw [hf2', hik2p] at hi
        rw [hf2]
        change s ∈ A.runStateSet (lStep (rStep^[k] A.start)) (exampleLeaf .d)
        rw [← hst2]
        exact hi
      · by_cases hik : i.val = k
        · refine ⟨⟨k + 2 * p, hlen₂.symm ▸ hk2p_lt⟩, ?_⟩
          rw [hget₂]
          have hf2' : f₂' ⟨i.val, hlen₂' ▸ i.isLt⟩ = .c := by
            dsimp only [f₂']; split_ifs <;> first | rfl | omega
          have hf2 : f₂ ⟨k + 2 * p, hk2p_lt⟩ = .c := by
            dsimp only [f₂]; split_ifs <;> first | rfl | omega
          rw [hf2', hik] at hi
          rw [hf2]
          change s ∈ A.runStateSet (lStep (rStep^[k + 2 * p] A.start)) (exampleLeaf .c)
          rw [hst2]
          exact hi
        · refine ⟨⟨i.val, hlen₂.symm ▸ (hlen₂' ▸ i.isLt)⟩, ?_⟩
          rw [hget₂]
          have hfeq : f₂ ⟨i.val, hlen₂' ▸ i.isLt⟩ = f₂' ⟨i.val, hlen₂' ▸ i.isLt⟩ := by
            simp [f₂, f₂', hik, hik2p]
          rw [hfeq]
          exact hi
  have hnoa₂ : ∀ b ∈ ls₂, b ≠ .a := by
    intro b hb
    rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩
    dsimp [f₂]; split_ifs <;> decide
  have hnoa₂' : ∀ b ∈ ls₂', b ≠ .a := by
    intro b hb
    rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩
    dsimp [f₂']; split_ifs <;> decide
  have ht₂_in : rightComb ls₂ ∈ A.language := by
    rw [hlang]
    change OccursLeftOf .d .e (rightComb ls₂)
    rw [occursLeftOf_rightComb ls₂ hnoa₂]
    have hltkp : k < k + p := by omega
    refine ⟨⟨k, hlen₂.symm ▸ hk_lt⟩, ⟨k + p, hlen₂.symm ▸ hkp_lt⟩, hltkp, ?_, ?_⟩
    · simp [ls₂, f₂]
    · simp only [ls₂, Fin.getElem_fin, List.getElem_ofFn, f₂]
      split_ifs <;> first | rfl | omega
  have ht₂'_in : rightComb ls₂' ∈ A.language := by
    rw [SetDTDA.mem_language] at ht₂_in ⊢
    rw [← hrun_eq]
    exact ht₂_in
  rw [hlang] at ht₂'_in
  change OccursLeftOf .d .e (rightComb ls₂') at ht₂'_in
  rw [occursLeftOf_rightComb ls₂' hnoa₂'] at ht₂'_in
  rcases ht₂'_in with ⟨i, j, hij, hi, hj⟩
  have hi' : f₂' ⟨i.val, hlen₂' ▸ i.isLt⟩ = .d := by simpa [ls₂'] using hi
  have hj' : f₂' ⟨j.val, hlen₂' ▸ j.isLt⟩ = .e := by simpa [ls₂'] using hj
  have hival : i.val = k + 2 * p := by
    dsimp only [f₂'] at hi'
    split_ifs at hi' with h1 h2
    exact h1
  have hjval : j.val = k + p := by
    dsimp only [f₂'] at hj'
    split_ifs at hj' with h1 h2
    exact h2
  omega

/-- **Proposition 3**: neither `T₁` nor `T₂` belongs to
`Bool(T(DTDA))`. -/
theorem not_boolClosure_exampleLangT1_and_T2 :
    ¬ BoolClosure (dtdaTreeLangs exampleRank) exampleLangT1 ∧
      ¬ BoolClosure (dtdaTreeLangs exampleRank) exampleLangT2 :=
  ⟨not_boolClosure_exampleLangT1, not_boolClosure_exampleLangT2⟩

/-! ### Regularity of `T₁` and `T₂` -/

/-- `T₁` is a regular tree language (recognized by a 3-state `DBUTA`). -/
theorem isRegularTreeLang_exampleLangT1 : IsRegularTreeLang exampleRank exampleLangT1 := by
  let A : DBUTA exampleRank (Fin 3) := {
    delta := fun s f =>
      match s, f with
      | .c, _ => 0
      | .e, _ => 0
      | .d, _ => 1
      | .a, f =>
          let n := (f leftIdx).val + (f rightIdx).val
          if n = 0 then 0 else if n = 1 then 1 else 2
    accept := {1}
  }
  have heval : ∀ t, (A.eval t).val = min (occursCount .d t) 2 := by
    intro t
    induction t with
    | node s ch ih =>
      rw [DBUTA.eval_node]
      cases s with
      | c => simp [A, occursCount]
      | d => simp [A, occursCount]
      | e => simp [A, occursCount]
      | a =>
        have h0 := ih leftIdx
        have h1 := ih rightIdx
        change (if (A.eval (ch leftIdx)).val + (A.eval (ch rightIdx)).val = 0
            then (0 : Fin 3)
            else if (A.eval (ch leftIdx)).val + (A.eval (ch rightIdx)).val = 1
            then 1 else 2).val =
          min (0 + (occursCount .d (ch leftIdx) + occursCount .d (ch rightIdx))) 2
        rw [h0, h1]
        split_ifs <;> simp <;> omega
  refine isRegularTreeLang_iff.mpr ⟨Fin 3, inferInstance, A, ?_⟩
  ext t
  rw [DBUTA.mem_language]
  simp only [A, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_one]
  rw [heval]
  change min (occursCount .d t) 2 = 1 ↔ occursCount .d t = 1
  omega

/-- `T₂` is a regular tree language (recognized by a `DBUTA` tracking `(hasD, hasE, hasDLeftE)`). -/
theorem isRegularTreeLang_exampleLangT2 : IsRegularTreeLang exampleRank exampleLangT2 := by
  let A : DBUTA exampleRank (Bool × Bool × Bool) := {
    delta := fun s f =>
      match s, f with
      | .c, _ => (false, false, false)
      | .d, _ => (true, false, false)
      | .e, _ => (false, true, false)
      | .a, f =>
          let l := f leftIdx
          let r := f rightIdx
          (l.1 || r.1, l.2.1 || r.2.1, (l.1 && r.2.1) || l.2.2 || r.2.2)
    accept := {q | q.2.2 = true}
  }
  have heval : ∀ t,
      ((A.eval t).1 = true ↔ occursIn .d t) ∧
      ((A.eval t).2.1 = true ↔ occursIn .e t) ∧
      ((A.eval t).2.2 = true ↔ OccursLeftOf .d .e t) := by
    intro t
    induction t with
    | node s ch ih =>
      cases s with
      | c =>
        have hc : RankedTree.node ExampleSym.c ch = exampleLeaf .c := by
          congr 1; funext i; exact Fin.elim0 i
        rw [hc]
        have hA : A.eval (exampleLeaf .c) = (false, false, false) := by
          rw [exampleLeaf, DBUTA.eval_node]
        rw [hA]
        refine ⟨?_, ?_, ?_⟩
        · simp [occursIn_exampleLeaf .d .c (by decide)]
        · simp [occursIn_exampleLeaf .e .c (by decide)]
        · simp [not_occursLeftOf_leaf .d .e .c (by decide)]
      | d =>
        have hd : RankedTree.node ExampleSym.d ch = exampleLeaf .d := by
          congr 1; funext i; exact Fin.elim0 i
        rw [hd]
        have hA : A.eval (exampleLeaf .d) = (true, false, false) := by
          rw [exampleLeaf, DBUTA.eval_node]
        rw [hA]
        refine ⟨?_, ?_, ?_⟩
        · simp [occursIn_exampleLeaf .d .d (by decide)]
        · simp [occursIn_exampleLeaf .e .d (by decide)]
        · simp [not_occursLeftOf_leaf .d .e .d (by decide)]
      | e =>
        have he : RankedTree.node ExampleSym.e ch = exampleLeaf .e := by
          congr 1; funext i; exact Fin.elim0 i
        rw [he]
        have hA : A.eval (exampleLeaf .e) = (false, true, false) := by
          rw [exampleLeaf, DBUTA.eval_node]
        rw [hA]
        refine ⟨?_, ?_, ?_⟩
        · simp [occursIn_exampleLeaf .d .e (by decide)]
        · simp [occursIn_exampleLeaf .e .e (by decide)]
        · simp [not_occursLeftOf_leaf .d .e .e (by decide)]
      | a =>
        have ha : RankedTree.node ExampleSym.a ch = exampleNode (ch leftIdx) (ch rightIdx) := by
          congr 1
          funext i
          rcases i with ⟨v, hv⟩
          change v < 2 at hv
          have hv' : v = 0 ∨ v = 1 := by omega
          rcases hv' with rfl | rfl <;> rfl
        have h0 := ih leftIdx
        have h1 := ih rightIdx
        rw [ha]
        have hA : A.eval (exampleNode (ch leftIdx) (ch rightIdx)) =
            ((A.eval (ch leftIdx)).1 || (A.eval (ch rightIdx)).1,
             (A.eval (ch leftIdx)).2.1 || (A.eval (ch rightIdx)).2.1,
             ((A.eval (ch leftIdx)).1 && (A.eval (ch rightIdx)).2.1) ||
               (A.eval (ch leftIdx)).2.2 || (A.eval (ch rightIdx)).2.2) := by
          rw [exampleNode, DBUTA.eval_node]; rfl
        rw [hA]
        refine ⟨?_, ?_, ?_⟩
        · rw [occursIn_exampleNode]
          simp [Bool.or_eq_true, h0.1, h1.1]
        · rw [occursIn_exampleNode]
          simp [Bool.or_eq_true, h0.2.1, h1.2.1]
        · rw [occursLeftOf_exampleNode]
          simp only [Bool.or_eq_true, Bool.and_eq_true, h0.1, h1.2.1, h0.2.2, h1.2.2]
          tauto
  refine isRegularTreeLang_iff.mpr ⟨Bool × Bool × Bool, inferInstance, A, ?_⟩
  ext t
  rw [DBUTA.mem_language]
  exact (heval t).2.2

/-! ### Remark on DTDA with regular frontier-check (§3) -/

/-- A DTDA with regular frontier-check (§3, Jurvanen–Potthoff–Thomas 1993):
consists of top-down transitions on `Q` paired with a finite word `DFA` over `Q` checking the
left-to-right outer-frontier state sequence. -/
structure FrontierCheckDTDA {α : Type*} (rank : α → ℕ) (Q σ : Type*) where
  /-- Initial top-down state `q₀ ∈ Q`. -/
  start : Q
  /-- Leaf transition function `δ₀ : Q × α₀ → Q`. -/
  deltaLeaf : Q → α → Q
  /-- Inner-node transition function `δᵢ : Q × αᵢ → Qⁱ`. -/
  deltaNode : Q → (a : α) → Fin (rank a) → Q
  /-- Word `DFA` over `Q` checking the outer-frontier state sequence. -/
  checkDFA : DFA Q σ

/-- The left-to-right sequence of states reached at the outer frontier `fr⁺(t)`. -/
def FrontierCheckDTDA.frontierWord {α : Type*} {rank : α → ℕ} {Q σ : Type*}
    (A : FrontierCheckDTDA rank Q σ) : Q → RankedTree rank → List Q
  | q, .node a ch =>
      if rank a = 0 then [A.deltaLeaf q a]
      else (List.finRange (rank a)).flatMap fun i =>
        A.frontierWord (A.deltaNode q a i) (ch i)

/-- Tree language recognized by a `FrontierCheckDTDA`. -/
def FrontierCheckDTDA.language {α : Type*} {rank : α → ℕ} {Q σ : Type*}
    (A : FrontierCheckDTDA rank Q σ) : Set (RankedTree rank) :=
  {t | A.frontierWord A.start t ∈ A.checkDFA.accepts}

/-- Class of tree languages recognized by finite DTDAs with regular frontier-check. -/
def IsFrontierCheckDTDARecognizable {α : Type*} (rank : α → ℕ)
    (T : Set (RankedTree rank)) : Prop :=
  ∃ (Q σ : Type) (_ : Fintype Q) (_ : Fintype σ) (A : FrontierCheckDTDA rank Q σ),
    A.language = T

private theorem mem_frontierWord_iff_mem_runStateSet {α : Type*} {rank : α → ℕ} {Q σ : Type*}
    (A : SetDTDA rank Q) (M : DFA Q σ) (q : Q) (t : RankedTree rank) :
    let F : FrontierCheckDTDA rank Q σ := ⟨A.start, A.deltaLeaf, A.deltaNode, M⟩
    ∀ r : Q, r ∈ F.frontierWord q t ↔ r ∈ A.runStateSet q t := by
  intro F
  induction t generalizing q with
  | node a ch ih =>
    intro r
    by_cases ha : rank a = 0
    · simp [F, FrontierCheckDTDA.frontierWord, SetDTDA.runStateSet_node_zero, ha]
    · rw [SetDTDA.runStateSet_node_ne_zero A q a ha]
      simp only [F, FrontierCheckDTDA.frontierWord, ha, ↓reduceIte, List.mem_flatMap,
        List.mem_finRange, true_and, Set.mem_iUnion]
      exact exists_congr fun i => ih i (A.deltaNode q a i) r

/-- Every `SetDTDA`-recognizable tree language (equivalently, every language in `Bool(T(DTDA))`)
is recognized by a DTDA with regular frontier-check (§3). -/
theorem IsSetDTDARecognizable.isFrontierCheckDTDARecognizable {α : Type*} {rank : α → ℕ}
    {T : Set (RankedTree rank)} (hT : IsSetDTDARecognizable rank T) :
    IsFrontierCheckDTDARecognizable rank T := by
  classical
  rcases isSetDTDARecognizable_iff.mp hT with ⟨Q, hfinQ, A, rfl⟩
  let M : DFA Q (Finset Q) := {
    start := ∅
    step := fun S q => insert q S
    accept := {S | (S : Set Q) ∈ A.acceptFamily}
  }
  have heval : ∀ (S : Finset Q) (w : List Q),
      (M.evalFrom S w : Set Q) = (S : Set Q) ∪ {r | r ∈ w} := by
    intro S w
    induction w generalizing S with
    | nil => simp [M]
    | cons x xs ih =>
      simp only [DFA.evalFrom_cons, ih, M, Finset.coe_insert, List.mem_cons]
      ext r
      simp [or_left_comm, or_assoc]
  let F : FrontierCheckDTDA rank Q (Finset Q) := ⟨A.start, A.deltaLeaf, A.deltaNode, M⟩
  refine ⟨Q, Finset Q, hfinQ, inferInstance, F, ?_⟩
  ext t
  rw [SetDTDA.mem_language]
  change F.frontierWord A.start t ∈ M.accepts ↔ A.runStateSet A.start t ∈ A.acceptFamily
  rw [DFA.mem_accepts]
  change ((M.evalFrom ∅ (F.frontierWord A.start t) : Finset Q) : Set Q) ∈ A.acceptFamily ↔ _
  rw [heval]
  have hset : ((∅ : Finset Q) : Set Q) ∪ {r | r ∈ F.frontierWord A.start t} =
      A.runStateSet A.start t := by
    ext r
    simp only [Finset.coe_empty, Set.empty_union, Set.mem_ofPred_eq]
    exact mem_frontierWord_iff_mem_runStateSet A M A.start t r
  rw [hset]

private theorem frontierWord_id_leaf {σ : Type*} (M : DFA ExampleSym σ)
    (b : ExampleSym) (hb : b ≠ .a) :
    let F : FrontierCheckDTDA exampleRank ExampleSym σ :=
      ⟨.c, fun _ x => x, fun _ _ _ => .c, M⟩
    F.frontierWord .c (exampleLeaf b) = [b] := by
  intro F
  cases b
  · exact absurd rfl hb
  · rfl
  · rfl
  · rfl

private theorem frontierWord_id_node {σ : Type*} (M : DFA ExampleSym σ)
    (l r : RankedTree exampleRank) :
    let F : FrontierCheckDTDA exampleRank ExampleSym σ :=
      ⟨.c, fun _ x => x, fun _ _ _ => .c, M⟩
    F.frontierWord .c (exampleNode l r) = F.frontierWord .c l ++ F.frontierWord .c r := by
  intro F
  change (List.finRange 2).flatMap (fun i => F.frontierWord .c (if i.val = 0 then l else r)) = _
  simp [List.finRange]

/-- `T₁` is recognized by a DTDA with regular frontier-check (§3). -/
theorem isFrontierCheckDTDARecognizable_exampleLangT1 :
    IsFrontierCheckDTDARecognizable exampleRank exampleLangT1 := by
  let M : DFA ExampleSym (Fin 3) := {
    start := 0
    step := fun s x =>
      if x = .d then
        if s = 0 then 1 else 2
      else s
    accept := {1}
  }
  let F : FrontierCheckDTDA exampleRank ExampleSym (Fin 3) :=
    ⟨.c, fun _ x => x, fun _ _ _ => .c, M⟩
  have hcount : ∀ t, (F.frontierWord .c t).count .d = occursCount .d t := by
    intro t
    induction t with
    | node s ch ih =>
      cases s with
      | c =>
        have hc : RankedTree.node ExampleSym.c ch = exampleLeaf .c := by
          congr 1; funext i; exact Fin.elim0 i
        rw [hc, frontierWord_id_leaf M .c (by decide)]
        rfl
      | d =>
        have hd : RankedTree.node ExampleSym.d ch = exampleLeaf .d := by
          congr 1; funext i; exact Fin.elim0 i
        rw [hd, frontierWord_id_leaf M .d (by decide)]
        rfl
      | e =>
        have he : RankedTree.node ExampleSym.e ch = exampleLeaf .e := by
          congr 1; funext i; exact Fin.elim0 i
        rw [he, frontierWord_id_leaf M .e (by decide)]
        rfl
      | a =>
        have ha : RankedTree.node ExampleSym.a ch = exampleNode (ch leftIdx) (ch rightIdx) := by
          congr 1; funext i
          rcases i with ⟨v, hv⟩
          change v < 2 at hv
          have hv' : v = 0 ∨ v = 1 := by omega
          rcases hv' with rfl | rfl <;> rfl
        rw [ha, frontierWord_id_node, List.count_append, ih leftIdx, ih rightIdx,
          occursCount_exampleNode]
        simp
  have hdfa : ∀ (s : Fin 3) (w : List ExampleSym),
      (M.evalFrom s w).val = min (s.val + w.count .d) 2 := by
    intro s w
    induction w generalizing s with
    | nil => simp [M]; omega
    | cons x xs ih =>
      rw [DFA.evalFrom_cons, ih]
      simp only [M, List.count_cons, beq_iff_eq]
      by_cases hx : x = .d
      · subst hx
        simp only [↓reduceIte]
        fin_cases s <;> dsimp <;> omega
      · simp only [hx, ↓reduceIte, Nat.add_zero]
  have hfinSym : Fintype ExampleSym :=
    Fintype.ofEquiv (Fin 4)
      { toFun := fun i => match i.val with | 0 => .a | 1 => .c | 2 => .d | _ => .e
        invFun := fun s => match s with | .a => 0 | .c => 1 | .d => 2 | .e => 3
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun s => by cases s <;> rfl }
  refine ⟨ExampleSym, Fin 3, hfinSym, inferInstance, F, ?_⟩
  ext t
  change F.frontierWord .c t ∈ M.accepts ↔ occursCount .d t = 1
  rw [DFA.mem_accepts]
  change M.evalFrom 0 (F.frontierWord .c t) = 1 ↔ _
  rw [Fin.ext_iff, hdfa 0, hcount]
  simp only [Fin.val_zero, Nat.zero_add, Fin.val_one]
  omega

/-- `T₂` is recognized by a DTDA with regular frontier-check (§3). -/
theorem isFrontierCheckDTDARecognizable_exampleLangT2 :
    IsFrontierCheckDTDARecognizable exampleRank exampleLangT2 := by
  let M : DFA ExampleSym (Fin 3) := {
    start := 0
    step := fun s x =>
      if s = 2 then 2
      else if s = 1 then (if x = .e then 2 else 1)
      else (if x = .d then 1 else 0)
    accept := {2}
  }
  let F : FrontierCheckDTDA exampleRank ExampleSym (Fin 3) :=
    ⟨.c, fun _ x => x, fun _ _ _ => .c, M⟩
  have hmem : ∀ (t : RankedTree exampleRank) (s : ExampleSym), s ≠ .a →
      (s ∈ F.frontierWord .c t ↔ occursIn s t) := by
    intro t s hs
    induction t with
    | node b ch ih =>
      cases b with
      | c =>
        have hc : RankedTree.node ExampleSym.c ch = exampleLeaf .c := by
          congr 1; funext i; exact Fin.elim0 i
        rw [hc, frontierWord_id_leaf M .c (by decide), occursIn_exampleLeaf s .c (by decide)]
        simp [eq_comm]
      | d =>
        have hd : RankedTree.node ExampleSym.d ch = exampleLeaf .d := by
          congr 1; funext i; exact Fin.elim0 i
        rw [hd, frontierWord_id_leaf M .d (by decide), occursIn_exampleLeaf s .d (by decide)]
        simp [eq_comm]
      | e =>
        have he : RankedTree.node ExampleSym.e ch = exampleLeaf .e := by
          congr 1; funext i; exact Fin.elim0 i
        rw [he, frontierWord_id_leaf M .e (by decide), occursIn_exampleLeaf s .e (by decide)]
        simp [eq_comm]
      | a =>
        have ha : RankedTree.node ExampleSym.a ch = exampleNode (ch leftIdx) (ch rightIdx) := by
          congr 1; funext i
          rcases i with ⟨v, hv⟩
          change v < 2 at hv
          have hv' : v = 0 ∨ v = 1 := by omega
          rcases hv' with rfl | rfl <;> rfl
        rw [ha, frontierWord_id_node, List.mem_append, ih leftIdx, ih rightIdx,
          occursIn_exampleNode]
        have hna : ExampleSym.a ≠ s := hs.symm
        tauto
  have hdfa_two : ∀ w, M.evalFrom 2 w = 2 := by
    intro w
    induction w with
    | nil => rfl
    | cons x xs ih => rw [DFA.evalFrom_cons]; exact ih
  have hstep1 : ∀ x : ExampleSym, M.step 1 x = if x = .e then 2 else 1 := fun x => by
    change (if (1 : Fin 3) = 2 then 2 else if (1 : Fin 3) = 1 then
      (if x = .e then 2 else 1) else (if x = .d then 1 else 0)) = _
    simp
  have hstep0 : ∀ x : ExampleSym, M.step 0 x = if x = .d then 1 else 0 := fun x => by
    change (if (0 : Fin 3) = 2 then 2 else if (0 : Fin 3) = 1 then
      (if x = .e then 2 else 1) else (if x = .d then 1 else 0)) = _
    simp
  have hdfa_one : ∀ w, M.evalFrom 1 w = 2 ↔ .e ∈ w := by
    intro w
    induction w with
    | nil => simp [M]
    | cons x xs ih =>
      rw [DFA.evalFrom_cons, hstep1, List.mem_cons]
      by_cases hx : x = .e
      · subst hx
        simp [hdfa_two]
      · have hx' : ExampleSym.e ≠ x := Ne.symm hx
        simp [hx, hx', ih]
  have hdfa_zero_one_or_two : ∀ w, (M.evalFrom 0 w = 1 ∨ M.evalFrom 0 w = 2) ↔ .d ∈ w := by
    intro w
    induction w with
    | nil => simp [M]
    | cons x xs ih =>
      rw [DFA.evalFrom_cons, hstep0, List.mem_cons]
      by_cases hx : x = .d
      · subst hx
        simp only [↓reduceIte, true_or, iff_true]
        clear ih
        induction xs with
        | nil => exact Or.inl rfl
        | cons y ys ihy =>
          rw [DFA.evalFrom_cons, hstep1]
          split_ifs
          · rw [hdfa_two]; exact Or.inr rfl
          · exact ihy
      · have hx' : ExampleSym.d ≠ x := Ne.symm hx
        simp [hx, hx', ih]
  have hdfa_zero_two : ∀ t, M.evalFrom 0 (F.frontierWord .c t) = 2 ↔ OccursLeftOf .d .e t := by
    intro t
    induction t with
    | node b ch ih =>
      cases b with
      | c =>
        have hc : RankedTree.node ExampleSym.c ch = exampleLeaf .c := by
          congr 1; funext i; exact Fin.elim0 i
        rw [hc, frontierWord_id_leaf M .c (by decide)]
        simp [M, not_occursLeftOf_leaf .d .e .c (by decide)]
      | d =>
        have hd : RankedTree.node ExampleSym.d ch = exampleLeaf .d := by
          congr 1; funext i; exact Fin.elim0 i
        rw [hd, frontierWord_id_leaf M .d (by decide)]
        simp [M, not_occursLeftOf_leaf .d .e .d (by decide)]
      | e =>
        have he : RankedTree.node ExampleSym.e ch = exampleLeaf .e := by
          congr 1; funext i; exact Fin.elim0 i
        rw [he, frontierWord_id_leaf M .e (by decide)]
        simp [M, not_occursLeftOf_leaf .d .e .e (by decide)]
      | a =>
        have ha : RankedTree.node ExampleSym.a ch = exampleNode (ch leftIdx) (ch rightIdx) := by
          congr 1; funext i
          rcases i with ⟨v, hv⟩
          change v < 2 at hv
          have hv' : v = 0 ∨ v = 1 := by omega
          rcases hv' with rfl | rfl <;> rfl
        rw [ha, frontierWord_id_node, DFA.evalFrom_of_append, occursLeftOf_exampleNode]
        have h0 := ih leftIdx
        have h1 := ih rightIdx
        have hd0 := hmem (ch leftIdx) .d (by decide)
        have he1 := hmem (ch rightIdx) .e (by decide)
        have hd0' := hdfa_zero_one_or_two (F.frontierWord .c (ch leftIdx))
        have he1' := hdfa_one (F.frontierWord .c (ch rightIdx))
        generalize hs : M.evalFrom 0 (F.frontierWord .c (ch leftIdx)) = s at h0 hd0' ⊢
        fin_cases s <;> dsimp only at h0 hd0' ⊢
        · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, false_iff, or_self] at h0 hd0'
          have hnod : ¬ occursIn .d (ch leftIdx) := fun h => hd0' (hd0.mpr h)
          change M.evalFrom 0 (F.frontierWord .c (ch rightIdx)) = 2 ↔ _
          rw [h1]
          simp [h0, hnod]
        · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, false_iff, true_or, true_iff] at h0 hd0'
          have hhasd : occursIn .d (ch leftIdx) := hd0.mp hd0'
          change M.evalFrom 1 (F.frontierWord .c (ch rightIdx)) = 2 ↔ _
          rw [he1', he1]
          constructor
          · intro he; exact Or.inl ⟨hhasd, he⟩
          · rintro (⟨_, he⟩ | hfalse | hr)
            · exact he
            · exact False.elim (h0 hfalse)
            · have h2 := h1.mpr hr
              have hev : ∀ w, M.evalFrom 0 w = 2 → .e ∈ w := by
                intro w
                induction w with
                | nil => intro h; cases h
                | cons y ys ihy =>
                  rw [DFA.evalFrom_cons, hstep0, List.mem_cons]
                  split_ifs
                  · rw [hdfa_one]; intro h; exact Or.inr h
                  · intro h; exact Or.inr (ihy h)
              exact he1.mp (hev _ h2)
        · simp only [Fin.reduceFinMk, Fin.isValue, true_iff] at h0
          change M.evalFrom 2 (F.frontierWord .c (ch rightIdx)) = 2 ↔ _
          rw [hdfa_two]
          simp [h0]
  have hfinSym : Fintype ExampleSym :=
    Fintype.ofEquiv (Fin 4)
      { toFun := fun i => match i.val with | 0 => .a | 1 => .c | 2 => .d | _ => .e
        invFun := fun s => match s with | .a => 0 | .c => 1 | .d => 2 | .e => 3
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun s => by cases s <;> rfl }
  refine ⟨ExampleSym, Fin 3, hfinSym, inferInstance, F, ?_⟩
  ext t
  change F.frontierWord .c t ∈ M.accepts ↔ OccursLeftOf .d .e t
  rw [DFA.mem_accepts]
  exact hdfa_zero_two t

end Papers.arxiv_2401_06596
