module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan van Brügge, "Liquid Amortization:
   Proving Amortized Complexity with LiquidHaskell (Functional Pearl)", arXiv:2407.13671,
   https://arxiv.org/abs/2407.13671, DOI: https://doi.org/10.1145/3677999.3678282. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.Amortized
public import CslibFrontier.DataStructure.StateTransition.StepFunction
public import PaperLib.Data.Tree.FingerTree

/-!
# Case Study 3: Claessen's 2-3 Finger Trees (`cons`, `snoc`, `glue`, and `append`)

This module formalizes Section 6 (`main.tex:445–798`) and Appendix B (`main.tex:880–912`) of Jan
van Brügge, *Liquid Amortization:
Proving Amortized Complexity with LiquidHaskell (Functional Pearl)* (`arXiv:2407.13671`), recalling
the shared polymorphically recursive 2-3 finger-tree theory of `PaperLib.Data.Tree.FingerTree` with
exact 1-to-1 fidelity to every reflected function, refinement signature, helper lemma, and
amortized complexity proof in the paper, together with an adaptive `Cslib.DataStructure.Amortized`
deque certificate and a linear multi-tree operation-sequence potential telescoping theorem covering
mixed `nil`, `cons`, `snoc`, and `append` operations. All theorems are proved under standard Lean
axioms.

## Main definitions

* `Papers.arxiv_2407_13671.Digit`, `Papers.arxiv_2407_13671.Tuple`,
  `Papers.arxiv_2407_13671.Seq`: Claessen's polymorphically recursive 2-3 finger tree carriers
  (`main.tex:450–456`).
* `Papers.arxiv_2407_13671.cons`, `Papers.arxiv_2407_13671.danger`,
  `Papers.arxiv_2407_13671.pot`, `Papers.arxiv_2407_13671.consT`,
  `Papers.arxiv_2407_13671.snoc`, `Papers.arxiv_2407_13671.snocT`: end insertions, digit
  danger, tree potential, and timing functions (`main.tex:466–503, 883–901`).
* `Papers.arxiv_2407_13671.digitToList`, `Papers.arxiv_2407_13671.toTuples'`,
  `Papers.arxiv_2407_13671.toTuples`, `Papers.arxiv_2407_13671.glue`,
  `Papers.arxiv_2407_13671.seqAppend`, `Papers.arxiv_2407_13671.foldrT`,
  `Papers.arxiv_2407_13671.foldlT`, `Papers.arxiv_2407_13671.glueT`,
  `Papers.arxiv_2407_13671.appendT`, `Papers.arxiv_2407_13671.log2`,
  `Papers.arxiv_2407_13671.tuplesToList`, `Papers.arxiv_2407_13671.seqToList`: concatenation
  operations, higher-order fold timing functions, floor base-2 logarithm, and list flattening
  (`main.tex:520–655`).
* `Papers.arxiv_2407_13671.LinearSeqOp`: non-shared multi-tree operations (`allocNil`, `consAt`,
  `snocAt`, `appendMerge`) testing linear potential telescoping over arbitrary chains including
  binary `append` (`main.tex:133, 141–147, 517, 723–784`).

## Main results

* `Papers.arxiv_2407_13671.consP` (`consAmortized`, `main.tex:506–512`) and
  `Papers.arxiv_2407_13671.snocAmortized` (`main.tex:905–910`): constant amortized bound `≤ 3`
  for `cons` and `snoc`.
* `Papers.arxiv_2407_13671.digitToList_length_bounds` (`main.tex:538–539`),
  `Papers.arxiv_2407_13671.toTuples_length_bounds` (`main.tex:546–548`),
  `Papers.arxiv_2407_13671.toTuples'_length_spec` (`main.tex:553–561`),
  `Papers.arxiv_2407_13671.tuplesToList_length_bounds` (`main.tex:641–643`): all LiquidHaskell
  length refinement types in Section 6.2.
* `Papers.arxiv_2407_13671.foldrTCons` (`main.tex:661–680`),
  `Papers.arxiv_2407_13671.foldlTSnoc` (`main.tex:682–701`),
  `Papers.arxiv_2407_13671.log2Mono` (`main.tex:707–716`),
  `Papers.arxiv_2407_13671.divCancel` (`main.tex:718–721`).
* `Papers.arxiv_2407_13671.glueAmortized` (`main.tex:723–791`),
  `Papers.arxiv_2407_13671.appendAmortized`, and sharpened `glueAmortized_min` /
  `appendAmortized_min`: logarithmic amortized complexity of `glue` and `seqAppend`.
* `Papers.arxiv_2407_13671.linearSeqOps_totalCost_le`: total actual runtime of any non-shared
  chain of `nil`, `cons`, `snoc`, and `append` operations is bounded by the sum of per-step
  amortized charges.
* `Papers.arxiv_2407_13671.fingerDeque_amortized`,
  `Papers.arxiv_2407_13671.fingerDeque_client_empty_le`: adaptive-client `O(1)` amortized deque
  insertion certificate via `Cslib.DataStructure.Amortized`.
* `Papers.arxiv_2407_13671.fingerTree_glue_nonvacuity`: concrete multi-level depth-2 finger-tree
  joint witness exercising recursive `more`-`more` gluing with a 3-element middle buffer.
-/

public section

namespace Papers.arxiv_2407_13671

open PaperLib Cslib.DataStructure

universe u v

/-! ### Section 6 & 6.1 and Appendix B: Finger Trees, `cons`, and `snoc` -/

/-- Prefix/suffix digit `data Digit a = One a | Two a a | Three a a a` (`main.tex:454`). -/
public abbrev Digit (α : Type u) : Type u :=
  PaperLib.FingerDigit α

/-- Internal 2-3 tuple `data Tuple a = Pair a a | Triple a a a` (`main.tex:456`). -/
public abbrev Tuple (α : Type u) : Type u :=
  PaperLib.FingerNode α

/-- Polymorphically recursive finger tree
`data Seq a = Nil | Unit a | More (Digit a) (Seq (Tuple a)) (Digit a)` (`main.tex:450–452`). -/
public abbrev Seq : Type u → Type (u + 1) :=
  PaperLib.FingerTree

/-- Prepend an element to the front of a finger tree (`main.tex:466–475`). -/
public abbrev cons {α : Type u} : α → Seq α → Seq α :=
  PaperLib.FingerTree.cons

/-- Digit danger `danger :: Digit a -> Nat` (`1` on `one`/`three`, `0` on `two`,
`main.tex:480–485`). -/
public abbrev danger {α : Type u} : Digit α → ℕ :=
  PaperLib.FingerDigit.danger

/-- Finger-tree potential function (`phi` in `main.tex:487–493`, written `pot` in
`main.tex:663–756, 906`). -/
public abbrev pot {α : Type u} : Seq α → ℕ :=
  PaperLib.FingerTree.potential

/-- Potential validity (`main.tex:488–493`): `pot Nil = 0`, `pot (Unit x) = 0`, and
`0 ≤ (pot t : ℤ)` for every finger tree `t`. -/
theorem pot_nil_and_nonneg {α : Type u} (t : Seq α) :
    pot (.nil : Seq α) = 0 ∧ 0 ≤ (pot t : ℤ) :=
  ⟨rfl, Int.natCast_nonneg _⟩

/-- Actual step-cost function `consT :: a -> Seq a -> { x : Int | x >= 1 }`
(`main.tex:495–503`). -/
public abbrev consT {α : Type u} : α → Seq α → ℕ :=
  PaperLib.FingerTree.consCost

/-- Positivity refinement `consT x t ≥ 1` (`main.tex:496`). -/
theorem one_le_consT {α : Type u} (x : α) (t : Seq α) : 1 ≤ consT x t :=
  PaperLib.FingerTree.one_le_consCost x t

/-- Amortized complexity theorem `consP` (`main.tex:506–512`, referenced as `consAmortized` at
`main.tex:675`): `consT x t + phi (cons x t) - phi t ≤ 3`. -/
theorem consP {α : Type u} (x : α) (t : Seq α) :
    (consT x t : ℤ) + pot (cons x t) - pot t ≤ 3 :=
  PaperLib.FingerTree.cons_amortized_le x t

/-- Append an element to the back of a finger tree (Appendix B, `main.tex:883–891`). -/
public abbrev snoc {α : Type u} : Seq α → α → Seq α :=
  PaperLib.FingerTree.snoc

/-- Actual step-cost function `snocT :: Seq a -> a -> { x : Int | x >= 1 }`
(Appendix B, `main.tex:893–901`). -/
public abbrev snocT {α : Type u} : Seq α → α → ℕ :=
  PaperLib.FingerTree.snocCost

/-- Positivity refinement `snocT q x ≥ 1` (Appendix B, `main.tex:894`). -/
theorem one_le_snocT {α : Type u} (q : Seq α) (x : α) : 1 ≤ snocT q x :=
  PaperLib.FingerTree.one_le_snocCost q x

/-- Amortized complexity theorem `snocAmortized` (Appendix B, `main.tex:904–910`):
`snocT q x + pot (snoc q x) - pot q ≤ 3`. -/
theorem snocAmortized {α : Type u} (q : Seq α) (x : α) :
    (snocT q x : ℤ) + pot (snoc q x) - pot q ≤ 3 :=
  PaperLib.FingerTree.snoc_amortized_le q x

/-! ### Section 6.2: `glue`, `append`, Refinements, and Logarithmic Amortized Bound -/

/-- Convert a `Digit` to a list of length between `1` and `3` (`toList`, `main.tex:537–543`). -/
public abbrev digitToList {α : Type u} : Digit α → List α :=
  PaperLib.FingerDigit.toList

/-- Length refinement `toList :: Digit a -> { xs : [a] | len xs >= 1 && len xs <= 3 }`
(`main.tex:538–539`). -/
theorem digitToList_length_bounds {α : Type u} (d : Digit α) :
    1 ≤ (digitToList d).length ∧ (digitToList d).length ≤ 3 :=
  ⟨d.one_le_length_toList, d.length_toList_le_three⟩

/-- Greedy 2-3 tuple partitioning helper `toTuples'` (`main.tex:552–567`). -/
public abbrev toTuples' {α : Type u} : List α → List (Tuple α) :=
  PaperLib.FingerNode.ofListAux

/-- Exact piecewise length refinement for `toTuples'` (`main.tex:553–561`). -/
theorem toTuples'_length_spec {α : Type u} {xs : List α}
    (hne : xs.length ≠ 1) (hle : xs.length ≤ 9) :
    (toTuples' xs).length =
      if xs.length = 0 then 0
      else if xs.length ≤ 3 then 1
      else if xs.length ≤ 6 then 2
      else 3 :=
  PaperLib.FingerNode.length_ofListAux_cases hne hle

/-- Group a list of `2` to `9` elements into `1` to `3` internal 2-3 tuples (`toTuples`,
`main.tex:545–550`). -/
public abbrev toTuples {α : Type u} : List α → List (Tuple α) :=
  PaperLib.FingerNode.ofList

/-- Length refinement for `toTuples` (`main.tex:546–548`): for `2 ≤ xs.length ≤ 9`,
`1 ≤ (toTuples xs).length ≤ 3`. -/
theorem toTuples_length_bounds {α : Type u} {xs : List α}
    (hlo : 2 ≤ xs.length) (hhi : xs.length ≤ 9) :
    1 ≤ (toTuples xs).length ∧ (toTuples xs).length ≤ 3 :=
  ⟨PaperLib.FingerNode.one_le_length_ofList hlo, PaperLib.FingerNode.length_ofList_le_three hhi⟩

/-- Three-way finger-tree concatenation `glue` (`main.tex:520–531`). -/
public abbrev glue {α : Type u} : Seq α → List α → Seq α → Seq α :=
  PaperLib.FingerTree.glue

/-- Finger-tree concatenation `append q1 q2 = glue q1 [] q2` (`main.tex:533–535`). -/
public abbrev seqAppend {α : Type u} : Seq α → Seq α → Seq α :=
  PaperLib.FingerTree.append

/-- Higher-order timing function `foldrT` for `List.foldr` (`main.tex:594–602`). -/
public abbrev foldrT {α : Type u} {β : Type v} :
    (α → β → β) → (α → β → ℕ) → β → List α → ℕ :=
  PaperLib.FingerTree.foldrCost

/-- Positivity refinement `foldrT f fT b xs ≥ 1` (`main.tex:595–597`). -/
theorem one_le_foldrT {α : Type u} {β : Type v}
    (f : α → β → β) (fT : α → β → ℕ) (b : β) (xs : List α) :
    1 ≤ foldrT f fT b xs :=
  PaperLib.FingerTree.one_le_foldrCost f fT b xs

/-- Higher-order timing function `foldlT` for `List.foldl` (`main.tex:604–612`). -/
public abbrev foldlT {α : Type u} {β : Type v} :
    (β → α → β) → (β → α → ℕ) → β → List α → ℕ :=
  PaperLib.FingerTree.foldlCost

/-- Positivity refinement `foldlT f fT a xs ≥ 1` (`main.tex:605–607`). -/
theorem one_le_foldlT {α : Type u} {β : Type v}
    (f : β → α → β) (fT : β → α → ℕ) (a : β) (xs : List α) :
    1 ≤ foldlT f fT a xs :=
  PaperLib.FingerTree.one_le_foldlCost f fT a xs

/-- Actual step-cost function `glueT` for `glue` (`main.tex:614–628`). -/
public abbrev glueT {α : Type u} : Seq α → List α → Seq α → ℕ :=
  PaperLib.FingerTree.glueCost

/-- Positivity refinement `glueT q₁ xs q₂ ≥ 1` (`main.tex:615–616`). -/
theorem one_le_glueT {α : Type u} (q₁ : Seq α) (xs : List α) (q₂ : Seq α) :
    1 ≤ glueT q₁ xs q₂ :=
  PaperLib.FingerTree.one_le_glueCost q₁ xs q₂

/-- Actual step-cost function `appendT q₁ q₂ = glueT q₁ [] q₂` for `seqAppend`
(`main.tex:534–535, 617–628`). -/
public abbrev appendT {α : Type u} : Seq α → Seq α → ℕ :=
  PaperLib.FingerTree.appendCost

/-- Recursive floor base-2 logarithm `log2 :: { x : Int | x >= 1 } -> Nat` (`main.tex:634–638`),
defined by `log2 1 = 0` and `log2 n = 1 + log2 (n / 2)` for `n ≥ 2` (totalized with `log2 0 =
  0`). -/
@[expose] def log2 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => 1 + log2 ((n + 2) / 2)

/-- Base equation `log2 1 = 0` (`main.tex:637`). -/
theorem log2_one : log2 1 = 0 := by
  simp [log2]

/-- Defining recursion equation `log2 n = 1 + log2 (n / 2)` for all `n ≥ 2` (`main.tex:638`). -/
theorem log2_of_two_le {n : ℕ} (hn : 2 ≤ n) : log2 n = 1 + log2 (n / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [log2]

/-- Agreement of the paper's recursive `log2` with Mathlib's canonical `Nat.log 2`. -/
@[simp]
theorem log2_eq_natLog (n : ℕ) : log2 n = Nat.log 2 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [log2]
    | 1 => simp [log2]
    | k + 2 =>
      rw [log2, ih ((k + 2) / 2) (by omega),
        Nat.log_of_one_lt_of_le (by decide) (by omega : 2 ≤ k + 2), Nat.add_comm]

/-- Flatten a list of 2-3 tuples to its underlying list (`tuplesToList`, `main.tex:640–648`). -/
public abbrev tuplesToList {α : Type u} : List (Tuple α) → List α :=
  PaperLib.FingerNode.listToList

/-- Length refinement `2 * len x ≤ len (tuplesToList x) ≤ 3 * len x` (`main.tex:641–643`). -/
theorem tuplesToList_length_bounds {α : Type u} (xs : List (Tuple α)) :
    2 * xs.length ≤ (tuplesToList xs).length ∧ (tuplesToList xs).length ≤ 3 * xs.length :=
  ⟨PaperLib.FingerNode.two_mul_length_le_length_listToList xs,
    PaperLib.FingerNode.length_listToList_le_three_mul_length xs⟩

/-- Flatten a finger tree to its represented sequence (`seqToList`, `main.tex:650–655`). -/
public abbrev seqToList {α : Type u} : Seq α → List α :=
  PaperLib.FingerTree.toList

/-- Functional correctness of `cons`, `snoc`, `glue`, and `seqAppend` against `seqToList`. -/
theorem seqToList_ops {α : Type u} (x : α) (q₁ q₂ : Seq α) (xs : List α) :
    seqToList (cons x q₁) = x :: seqToList q₁ ∧
      seqToList (snoc q₁ x) = seqToList q₁ ++ [x] ∧
      seqToList (glue q₁ xs q₂) = seqToList q₁ ++ xs ++ seqToList q₂ ∧
      seqToList (seqAppend q₁ q₂) = seqToList q₁ ++ seqToList q₂ :=
  ⟨q₁.toList_cons x, q₁.toList_snoc x, q₁.toList_glue xs q₂, q₁.toList_append q₂⟩

/-- Amortized fold lemma `foldrTCons` (`main.tex:661–680`):
`foldrT cons consT q xs + pot (foldr cons q xs) - pot q ≤ 3 * len xs + 1`. -/
theorem foldrTCons {α : Type u} (q : Seq α) (xs : List α) :
    (foldrT cons consT q xs : ℤ) + pot (xs.foldr cons q) - pot q ≤ 3 * xs.length + 1 :=
  PaperLib.FingerTree.foldrCost_cons_amortized_le q xs

/-- Amortized fold lemma `foldlTSnoc` (`main.tex:682–701`):
`foldlT snoc snocT q xs + pot (foldl snoc q xs) - pot q ≤ 3 * len xs + 1`. -/
theorem foldlTSnoc {α : Type u} (q : Seq α) (xs : List α) :
    (foldlT snoc snocT q xs : ℤ) + pot (xs.foldl snoc q) - pot q ≤ 3 * xs.length + 1 :=
  PaperLib.FingerTree.foldlCost_snoc_amortized_le q xs

/-- Monotonicity lemma `log2Mono` (`main.tex:707–716`): for `1 ≤ x` and `x ≤ y`,
`log2 x ≤ log2 y`. -/
theorem log2Mono {x y : ℕ} (_ : 1 ≤ x) (hxy : x ≤ y) : log2 x ≤ log2 y := by
  simpa only [log2_eq_natLog] using Nat.log_mono_right hxy

/-- Arithmetic cancellation lemma `divCancel` (`main.tex:718–721`): `(2 * x) / 2 = x`. -/
theorem divCancel (x : ℤ) : (2 * x) / 2 = x :=
  Int.mul_ediv_cancel_left x (by decide)

/-- Headline amortized complexity theorem `glueAmortized` (`main.tex:723–791`): for any finger
trees `q₁, q₂` and any middle list `xs` with `xs.length ≤ 3`,
`glueT q₁ xs q₂ + pot (glue q₁ xs q₂) - pot q₁ - pot q₂ ≤
  log2 (max (len (seqToList q₁) + len (seqToList q₂)) 2) + 14`. -/
theorem glueAmortized {α : Type u} (q₁ : Seq α) {xs : List α} (hxs : xs.length ≤ 3) (q₂ : Seq α) :
    (glueT q₁ xs q₂ : ℤ) + pot (glue q₁ xs q₂) - pot q₁ - pot q₂ ≤
      log2 (max ((seqToList q₁).length + (seqToList q₂).length) 2) + 14 := by
  simpa only [log2_eq_natLog] using PaperLib.FingerTree.glue_amortized_le q₁ hxs q₂

/-- Logarithmic amortized complexity of binary finger-tree concatenation `seqAppend`
(`main.tex:517, 533–535, 723–791`). -/
theorem appendAmortized {α : Type u} (q₁ q₂ : Seq α) :
    (appendT q₁ q₂ : ℤ) + pot (seqAppend q₁ q₂) - pot q₁ - pot q₂ ≤
      log2 (max ((seqToList q₁).length + (seqToList q₂).length) 2) + 14 :=
  glueAmortized q₁ (by simp) q₂

/-- Sharpened `O(log min(|q₁|, |q₂|))` amortized bound for `glue`, strengthening `glueAmortized`
to the smaller input tree's length. -/
theorem glueAmortized_min {α : Type u} (q₁ : Seq α) {xs : List α} (hxs : xs.length ≤ 3)
    (q₂ : Seq α) :
    (glueT q₁ xs q₂ : ℤ) + pot (glue q₁ xs q₂) - pot q₁ - pot q₂ ≤
      log2 (max (min (seqToList q₁).length (seqToList q₂).length) 1) + 14 := by
  simpa only [log2_eq_natLog] using PaperLib.FingerTree.glue_amortized_le_min q₁ hxs q₂

/-- Sharpened `O(log min(|q₁|, |q₂|))` amortized bound for binary concatenation `seqAppend`. -/
theorem appendAmortized_min {α : Type u} (q₁ q₂ : Seq α) :
    (appendT q₁ q₂ : ℤ) + pot (seqAppend q₁ q₂) - pot q₁ - pot q₂ ≤
      log2 (max (min (seqToList q₁).length (seqToList q₂).length) 1) + 14 :=
  glueAmortized_min q₁ (by simp) q₂

/-! ### Non-Shared Multi-Tree Telescoping for Mixed `nil`, `cons`, `snoc`, and `append` -/

/-- A non-shared (linearly consumed) operation on a live stack of finger trees (`main.tex:133,
141–147, 517`): create a fresh empty tree, apply `cons` or `snoc` to the top live tree, or
consume the top two live trees and replace them by their `seqAppend`. -/
inductive LinearSeqOp (α : Type u) : Type u where
  /-- Allocate a fresh empty finger tree `Seq.nil`. -/
  | allocNil : LinearSeqOp α
  /-- Consume the top tree `q` and replace it with `cons x q`. -/
  | consTop (x : α) : LinearSeqOp α
  /-- Consume the top tree `q` and replace it with `snoc q x`. -/
  | snocTop (x : α) : LinearSeqOp α
  /-- Consume the top two trees `q₁, q₂` and replace them with `seqAppend q₁ q₂`. -/
  | appendTop : LinearSeqOp α
  deriving DecidableEq, Repr

/-- Aggregate potential of a pool of live finger trees: the sum of `pot q` over all live trees. -/
@[expose] def poolPotential {α : Type u} : List (Seq α) → ℕ
  | [] => 0
  | q :: qs => pot q + poolPotential qs

/-- Execute one non-shared `LinearSeqOp` on a pool of live finger trees, returning the updated
pool, actual step cost, and amortized charge bound. -/
@[expose] def stepLinearSeqOp {α : Type u} (pool : List (Seq α)) (op : LinearSeqOp α) :
    List (Seq α) × ℕ × ℕ :=
  match op, pool with
  | .allocNil, qs => (.nil :: qs, 0, 0)
  | .consTop x, q :: qs => (cons x q :: qs, consT x q, 3)
  | .snocTop x, q :: qs => (snoc q x :: qs, snocT q x, 3)
  | .appendTop, q₁ :: q₂ :: qs =>
    (seqAppend q₁ q₂ :: qs, appendT q₁ q₂,
      log2 (max ((seqToList q₁).length + (seqToList q₂).length) 2) + 14)
  | _, qs => (qs, 0, 0)

/-- Cumulative `(actualCost, amortizedBound, finalPool)` across a chain of non-shared
`LinearSeqOp` operations. -/
@[expose] def runLinearSeqOps {α : Type u} :
    List (Seq α) → List (LinearSeqOp α) → ℕ × ℕ × List (Seq α)
  | pool, [] => (0, 0, pool)
  | pool, op :: ops =>
    let (pool', c, a) := stepLinearSeqOp pool op
    let (cRest, aRest, poolFinal) := runLinearSeqOps pool' ops
    (c + cRest, a + aRest, poolFinal)

private theorem stepLinearSeqOp_potential_le {α : Type u} (pool : List (Seq α))
    (op : LinearSeqOp α) :
    (stepLinearSeqOp pool op).2.1 + poolPotential (stepLinearSeqOp pool op).1 ≤
      (stepLinearSeqOp pool op).2.2 + poolPotential pool := by
  cases op with
  | allocNil => simp [stepLinearSeqOp, poolPotential]
  | consTop x =>
    cases pool with
    | nil => simp [stepLinearSeqOp]
    | cons q qs =>
      have h := consP x q
      change consT x q + (pot (cons x q) + poolPotential qs) ≤ 3 + (pot q + poolPotential qs)
      omega
  | snocTop x =>
    cases pool with
    | nil => simp [stepLinearSeqOp]
    | cons q qs =>
      have h := snocAmortized q x
      change snocT q x + (pot (snoc q x) + poolPotential qs) ≤ 3 + (pot q + poolPotential qs)
      omega
  | appendTop =>
    match pool with
    | [] => simp [stepLinearSeqOp]
    | [_] => simp [stepLinearSeqOp]
    | q₁ :: q₂ :: qs =>
      have h := appendAmortized q₁ q₂
      change appendT q₁ q₂ + (pot (seqAppend q₁ q₂) + poolPotential qs) ≤
        (log2 (max ((seqToList q₁).length + (seqToList q₂).length) 2) + 14) +
          (pot q₁ + (pot q₂ + poolPotential qs))
      omega

/-- Multi-tree physicist's-method telescoping theorem (`main.tex:133, 141–147, 506–512,
723–784, 905–910`): over any non-shared sequence of `allocNil`, `consTop`, `snocTop`, and
`appendTop` operations starting from an empty pool, cumulative actual runtime never exceeds the
sum of constant (`3`) deque charges and logarithmic (`log2 (max (|q₁| + |q₂|) 2) + 14`) append
charges. -/
theorem linearSeqOps_totalCost_le {α : Type u} (ops : List (LinearSeqOp α)) :
    (runLinearSeqOps ([] : List (Seq α)) ops).1 ≤
      (runLinearSeqOps ([] : List (Seq α)) ops).2.1 := by
  suffices ∀ pool : List (Seq α),
      (runLinearSeqOps pool ops).1 + poolPotential (runLinearSeqOps pool ops).2.2 ≤
        (runLinearSeqOps pool ops).2.1 + poolPotential pool by
    have h := this []
    simp only [poolPotential, Nat.add_zero] at h
    omega
  induction ops with
  | nil => intro pool; simp [runLinearSeqOps]
  | cons op ops ih =>
    intro pool
    have hstep := stepLinearSeqOp_potential_le pool op
    have htail := ih (stepLinearSeqOp pool op).1
    have h1 : (runLinearSeqOps pool (op :: ops)).1 =
        (stepLinearSeqOp pool op).2.1 + (runLinearSeqOps (stepLinearSeqOp pool op).1 ops).1 := rfl
    have h2 : (runLinearSeqOps pool (op :: ops)).2.1 =
        (stepLinearSeqOp pool op).2.2 + (runLinearSeqOps (stepLinearSeqOp pool op).1 ops).2.1 := rfl
    have h3 : (runLinearSeqOps pool (op :: ops)).2.2 =
        (runLinearSeqOps (stepLinearSeqOp pool op).1 ops).2.2 := rfl
    rw [h1, h2, h3]
    omega

/-! ### Adaptive-Client `Cslib.DataStructure.Amortized` Deque Realization -/

/-- Deterministic `Cslib.DataStructure.StateTransitionSpec` for double-ended sequence insertions
(`cons` and `snoc`). -/
abbrev fingerDequeSpec (α : Type u) : StateTransitionSpec :=
  StateTransitionSpec.ofFn
    (State := List α)
    (Op := PaperLib.FingerTree.DequeOp α)
    (Result := fun _ ↦ PUnit.{u + 1})
    (fun s o ↦ match o with
      | .cons x => (x :: s, PUnit.unit)
      | .snoc x => (s ++ [x], PUnit.unit))

/-- Single-operation step on `Seq α`, recording exact `consT` / `snocT` runtime. -/
@[expose] def fingerDequeStep {α : Type u} (q : Seq α) (o : PaperLib.FingerTree.DequeOp α) :
    StepResult (Seq α) (ULift.{u + 1} ℕ) ((fingerDequeSpec α).Result o) :=
  ⟨o.apply q, PUnit.unit, .up (o.cost q)⟩

/-- Native execution relation for `fingerDequeSpec α` backed by `Seq α`. -/
abbrev fingerDequeExec (α : Type u) :
    Execution (fingerDequeSpec α) (Seq α) (ULift.{u + 1} ℕ) :=
  Execution.ofStep fingerDequeStep

/-- Verified `StateTransitionImpl` realizing `fingerDequeSpec α` by polymorphically recursive
2-3 finger trees `Seq α`. -/
@[expose] def fingerDequeImpl (α : Type u) :
    StateTransitionImpl (fingerDequeSpec α) (fingerDequeExec α) :=
  StateTransitionImpl.ofStep (D := fingerDequeSpec α) (fun s q ↦ s = seqToList q)
    fingerDequeStep fun {_ q} o hr _ ↦ by
      subst hr
      cases o with
      | cons x => exact ⟨rfl, (q.toList_cons x).symm⟩
      | snoc x => exact ⟨rfl, (q.toList_snoc x).symm⟩

/-- Upstream `Cslib.DataStructure.Amortized` certificate for finger-tree end insertions
(`main.tex:506–512, 905–910`): uniform constant amortized charge `3` under potential `pot`. -/
theorem fingerDeque_amortized (α : Type u) :
    Amortized (fingerDequeImpl α) ULift.down (fun _ q ↦ pot q) (fun _ _ ↦ 3) :=
  Amortized.ofFn fun {_ q o _ _ _} _ _ he ↦ by
    obtain ⟨rfl, rfl, rfl⟩ := he
    cases o with
    | cons x => exact PaperLib.FingerTree.consCost_add_potential_le x q
    | snoc x => exact PaperLib.FingerTree.snocCost_add_potential_le q x

/-- Every adaptive client performing `m` mixed `cons` and `snoc` operations starting from
`Seq.nil` runs in total actual time at most `3 * m`. -/
theorem fingerDeque_client_empty_le {α β : Type u}
    {p : (fingerDequeSpec α).Client β} {q' : Seq α} {b : β} {traces : List (ULift.{u + 1} ℕ)}
    (he : Executes (fingerDequeExec α) p .nil b q' traces) :
    total ULift.down traces ≤ ((fingerDequeSpec α).clientHistory [] p).length * 3 := by
  have hr : (fingerDequeImpl α).rep [] .nil := rfl
  have hv : (fingerDequeSpec α).ValidHistory [] ((fingerDequeSpec α).clientHistory [] p) :=
    (fingerDequeSpec α).validHistory_of_forall_valid (fun _ _ ↦ trivial) _ _
  have hbound := (fingerDeque_amortized α).client_const hr hv he
  simp only [pot, PaperLib.FingerTree.potential_nil, Nat.add_zero] at hbound
  omega

/-- Concrete non-degenerate joint witness for `glueAmortized` (`main.tex:723–791`): gluing two
10-element multi-level finger trees across a maximal 3-element middle buffer `[11, 12, 13]`
exercises polymorphic recursion through nested `Seq (Tuple ℕ)` spines, satisfies the precondition
`len xs ≤ 3`, yields the exact 23-element sequence `1..23`, has positive potentials, and strictly
satisfies the `log2 (max (10 + 10) 2) + 14 = 18` amortized bound. -/
theorem fingerTree_glue_nonvacuity :
    let q₁ : Seq ℕ := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ).foldr cons .nil
    let xs : List ℕ := [11, 12, 13]
    let q₂ : Seq ℕ := ([14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List ℕ).foldl snoc .nil
    xs.length ≤ 3 ∧
      (seqToList q₁).length = 10 ∧
      (seqToList q₂).length = 10 ∧
      0 < pot q₁ ∧
      0 < pot q₂ ∧
      seqToList (glue q₁ xs q₂) = List.range' 1 23 ∧
      (glueT q₁ xs q₂ : ℤ) + pot (glue q₁ xs q₂) - pot q₁ - pot q₂ ≤
        log2 (max ((seqToList q₁).length + (seqToList q₂).length) 2) + 14 := by
  intro q₁ xs q₂
  refine ⟨by decide, ?_, ?_, by decide, by decide, ?_, glueAmortized q₁ (by decide) q₂⟩
  · simp [q₁]
  · simp [q₂]
  · simp [q₁, xs, q₂, List.range']

end Papers.arxiv_2407_13671
