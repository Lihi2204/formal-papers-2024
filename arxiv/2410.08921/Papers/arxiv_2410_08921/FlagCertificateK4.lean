module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Bjarne Schülke, Shuaichao Wang,
   Haotian Yang, Yixiao Zhang, "Separating hypergraph Turán densities", arXiv:2410.08921,
   https://arxiv.org/abs/2410.08921, DOI: https://doi.org/10.1112/blms.70195. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.TuranDensity

/-!
# Five-Vertex Sum-of-Squares Flag Certificate for `K_4^{(3)}`-Free Hypergraphs

This module constructs an exact integer-valued `5`-vertex sum-of-squares flag certificate for
`3`-uniform hypergraphs avoiding `K_4^{(3)}`, proved under standard Lean axioms. For every finite
`K_4^{(3)}`-free `3`-uniform hypergraph `H` on vertex type `V`, averaging the `5`-vertex kernel
`term5H H` over all injective `5`-tuples `f : Fin 5 ↪ V` yields at most `2304 / 60 = 192 / 5` per
embedding (`sum_term5Mask_le`). Combining this upper bound with the sum-of-squares lower bound in
`Papers.arxiv_2410_08921.UpperBoundK4` proves `π(K_4^{(3)}) ≤ 3 / 5`.

## Main declarations

- `Papers.arxiv_2410_08921.vecA1`, `vecA2`, `vecB1`, `vecD1`: integer weight vectors of the
  sum-of-squares certificate indexed by `3`-bit triple-root link patterns and `1`-bit pair-root
  indicators, together with uniform diagonal bounds `vecA1_sq_add_vecA2_sq_le`, `vecB1_sq_le`,
  and `vecD1_sq_le`.
- `Papers.arxiv_2410_08921.linkPattern`: the `3`-bit link pattern of an external vertex over a
  `3`-vertex root in a `3`-uniform hypergraph.
- `Papers.arxiv_2410_08921.term5H`: the `5`-vertex sum-of-squares certificate functional
  evaluated on an injective `5`-tuple `f : Fin 5 ↪ V`.
- `Papers.arxiv_2410_08921.sum_term5Mask_le`: global `5`-vertex certificate bound
  `60 * ∑ f : Fin 5 ↪ V, term5H H f ≤ 2304 * (Fintype.card (Fin 5 ↪ V) : ℤ)` for every
  `K_4^{(3)}`-free `3`-uniform hypergraph `H`.

## Source correspondence

- `main.tex` (`arXiv:2410.08921`), Section 3
  (, eq. `\eqref{EQ:upper-bound-K43-noflag}`): unconditional
  rational upper bound `π(K_4^{(3)}) ≤ 3 / 5` separating `π(K_4^{(3)})` from the lower bound on
  `π(K_5^{(3)-})`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2410_08921

section FlagCertificateK4

/-- First integer weight vector on `3`-bit link patterns over an active `3`-edge root. -/
def vecA1 : Bool × Bool × Bool → ℤ
  | (false, false, false) => 0
  | (true, false, false) => -4
  | (false, true, false) => -3
  | (true, true, false) => -3
  | (false, false, true) => 4
  | (true, false, true) => 3
  | (false, true, true) => 2
  | (true, true, true) => 0

/-- Definitional unfolding of `vecA1`. -/
lemma vecA1_def :
    vecA1 = fun p ↦ match p with
      | (false, false, false) => 0
      | (true, false, false) => -4
      | (false, true, false) => -3
      | (true, true, false) => -3
      | (false, false, true) => 4
      | (true, false, true) => 3
      | (false, true, true) => 2
      | (true, true, true) => 0 := by rfl

/-- Second integer weight vector on `3`-bit link patterns over an active `3`-edge root. -/
def vecA2 : Bool × Bool × Bool → ℤ
  | (false, false, false) => 0
  | (true, false, false) => -4
  | (false, true, false) => 5
  | (true, true, false) => 0
  | (false, false, true) => 0
  | (true, false, true) => -3
  | (false, true, true) => 3
  | (true, true, true) => 0

/-- Definitional unfolding of `vecA2`. -/
lemma vecA2_def :
    vecA2 = fun p ↦ match p with
      | (false, false, false) => 0
      | (true, false, false) => -4
      | (false, true, false) => 5
      | (true, true, false) => 0
      | (false, false, true) => 0
      | (true, false, true) => -3
      | (false, true, true) => 3
      | (true, true, true) => 0 := by rfl

/-- Integer weight vector on `3`-bit link patterns over a non-edge `3`-vertex root. -/
def vecB1 : Bool × Bool × Bool → ℤ
  | (false, false, false) => -3
  | (true, false, false) => 1
  | (false, true, false) => 1
  | (true, true, false) => -4
  | (false, false, true) => 0
  | (true, false, true) => -4
  | (false, true, true) => -5
  | (true, true, true) => 7

/-- Definitional unfolding of `vecB1`. -/
lemma vecB1_def :
    vecB1 = fun p ↦ match p with
      | (false, false, false) => -3
      | (true, false, false) => 1
      | (false, true, false) => 1
      | (true, true, false) => -4
      | (false, false, true) => 0
      | (true, false, true) => -4
      | (false, true, true) => -5
      | (true, true, true) => 7 := by rfl

/-- Integer weight vector on the `1`-bit edge indicator over a `2`-vertex root. -/
def vecD1 : Bool → ℤ
  | false => 2
  | true => -1

/-- Definitional unfolding of `vecD1`. -/
lemma vecD1_def :
    vecD1 = fun b ↦ match b with
      | false => 2
      | true => -1 := by rfl

/-- Uniform diagonal bound `vecA1 p ^ 2 + vecA2 p ^ 2 ≤ 49` for all `3`-bit link patterns `p`. -/
lemma vecA1_sq_add_vecA2_sq_le (p : Bool × Bool × Bool) :
    vecA1 p ^ 2 + vecA2 p ^ 2 ≤ 49 := by
  rcases p with ⟨b0, b1, b2⟩
  revert b0 b1 b2; decide

/-- Uniform diagonal bound `vecB1 p ^ 2 ≤ 49` for all `3`-bit link patterns `p`. -/
lemma vecB1_sq_le (p : Bool × Bool × Bool) :
    vecB1 p ^ 2 ≤ 49 := by
  rcases p with ⟨b0, b1, b2⟩
  revert b0 b1 b2; decide

/-- Uniform diagonal bound `vecD1 b ^ 2 ≤ 4` for both `2`-vertex root link indicators `b`. -/
lemma vecD1_sq_le (b : Bool) :
    vecD1 b ^ 2 ≤ 4 := by
  cases b <;> decide

/-- The `3`-bit link pattern of vertex `u` with respect to an ordered `3`-vertex root `(x, y, z)`
in a `3`-uniform hypergraph `H`. -/
def linkPattern {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (x y z u : V) : Bool × Bool × Bool :=
  (decide (({x, y, u} : Finset V) ∈ H.edges),
   decide (({x, z, u} : Finset V) ∈ H.edges),
   decide (({y, z, u} : Finset V) ∈ H.edges))

/-- Definitional unfolding of `linkPattern`. -/
lemma linkPattern_def {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) :
    linkPattern H = fun x y z u ↦
      (decide (({x, y, u} : Finset V) ∈ H.edges),
       decide (({x, z, u} : Finset V) ∈ H.edges),
       decide (({y, z, u} : Finset V) ∈ H.edges)) := by rfl

/-- Pointwise evaluation of `linkPattern H x y z u`. -/
@[simp, grind =] lemma linkPattern_apply {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (x y z u : V) :
    linkPattern H x y z u =
      (decide (({x, y, u} : Finset V) ∈ H.edges),
       decide (({x, z, u} : Finset V) ∈ H.edges),
       decide (({y, z, u} : Finset V) ∈ H.edges)) := by rfl

/-- The `5`-vertex sum-of-squares certificate functional evaluated on an injective `5`-tuple
`f : Fin 5 ↪ V` in a `3`-uniform hypergraph `H`. -/
def term5H {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (f : Fin 5 ↪ V) : ℤ :=
  (if ({f 0, f 1, f 2} : Finset V) ∈ H.edges then (64 : ℤ) else 0) +
  (if ({f 0, f 1, f 2} : Finset V) ∈ H.edges then
    vecA1 (linkPattern H (f 0) (f 1) (f 2) (f 3)) *
      vecA1 (linkPattern H (f 0) (f 1) (f 2) (f 4)) +
    vecA2 (linkPattern H (f 0) (f 1) (f 2) (f 3)) *
      vecA2 (linkPattern H (f 0) (f 1) (f 2) (f 4))
  else
    vecB1 (linkPattern H (f 0) (f 1) (f 2) (f 3)) *
      vecB1 (linkPattern H (f 0) (f 1) (f 2) (f 4))) +
  vecD1 (decide (({f 0, f 1, f 3} : Finset V) ∈ H.edges)) *
    vecD1 (decide (({f 0, f 1, f 4} : Finset V) ∈ H.edges))

/-- Definitional unfolding of `term5H`. -/
lemma term5H_def {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) :
    term5H H = fun f ↦
      (if ({f 0, f 1, f 2} : Finset V) ∈ H.edges then (64 : ℤ) else 0) +
      (if ({f 0, f 1, f 2} : Finset V) ∈ H.edges then
        vecA1 (linkPattern H (f 0) (f 1) (f 2) (f 3)) *
          vecA1 (linkPattern H (f 0) (f 1) (f 2) (f 4)) +
        vecA2 (linkPattern H (f 0) (f 1) (f 2) (f 3)) *
          vecA2 (linkPattern H (f 0) (f 1) (f 2) (f 4))
      else
        vecB1 (linkPattern H (f 0) (f 1) (f 2) (f 3)) *
          vecB1 (linkPattern H (f 0) (f 1) (f 2) (f 4))) +
      vecD1 (decide (({f 0, f 1, f 3} : Finset V) ∈ H.edges)) *
        vecD1 (decide (({f 0, f 1, f 4} : Finset V) ∈ H.edges)) := by rfl

/-- Pointwise evaluation of `term5H H f` into edge, triple-root, and pair-root terms. -/
@[simp, grind =] lemma term5H_apply {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (f : Fin 5 ↪ V) :
    term5H H f =
      (if ({f 0, f 1, f 2} : Finset V) ∈ H.edges then (64 : ℤ) else 0) +
      (if ({f 0, f 1, f 2} : Finset V) ∈ H.edges then
        vecA1 (linkPattern H (f 0) (f 1) (f 2) (f 3)) *
          vecA1 (linkPattern H (f 0) (f 1) (f 2) (f 4)) +
        vecA2 (linkPattern H (f 0) (f 1) (f 2) (f 3)) *
          vecA2 (linkPattern H (f 0) (f 1) (f 2) (f 4))
      else
        vecB1 (linkPattern H (f 0) (f 1) (f 2) (f 3)) *
          vecB1 (linkPattern H (f 0) (f 1) (f 2) (f 4))) +
      vecD1 (decide (({f 0, f 1, f 3} : Finset V) ∈ H.edges)) *
        vecD1 (decide (({f 0, f 1, f 4} : Finset V) ∈ H.edges)) := by rfl

private def tripleSet : Fin 10 → Finset (Fin 5)
  | 0 => {0, 1, 2}
  | 1 => {0, 1, 3}
  | 2 => {0, 1, 4}
  | 3 => {0, 2, 3}
  | 4 => {0, 2, 4}
  | 5 => {0, 3, 4}
  | 6 => {1, 2, 3}
  | 7 => {1, 2, 4}
  | 8 => {1, 3, 4}
  | 9 => {2, 3, 4}

private def tripleIdxSorted (x y z : Fin 5) : Fin 10 :=
  match x.val, y.val, z.val with
  | 0, 1, 2 => 0
  | 0, 1, 3 => 1
  | 0, 1, 4 => 2
  | 0, 2, 3 => 3
  | 0, 2, 4 => 4
  | 0, 3, 4 => 5
  | 1, 2, 3 => 6
  | 1, 2, 4 => 7
  | 1, 3, 4 => 8
  | _, _, _ => 9

private def tripleIdx (a b c : Fin 5) : Fin 10 :=
  let p1 := if a ≤ b then (a, b) else (b, a)
  let p2 := if p1.1 ≤ c then (p1.1, c) else (c, p1.1)
  let p3 := if p1.2 ≤ p2.2 then (p1.2, p2.2) else (p2.2, p1.2)
  tripleIdxSorted p2.1 p3.1 p3.2

private lemma tripleSet_tripleIdx :
    ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → tripleSet (tripleIdx a b c) = {a, b, c} := by
  intro a
  fin_cases a <;> decide

private def isK4FreeBits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : Bool :=
  !(b0 && b1 && b3 && b6) &&
  !(b0 && b2 && b4 && b7) &&
  !(b1 && b2 && b5 && b8) &&
  !(b3 && b4 && b5 && b9) &&
  !(b6 && b7 && b8 && b9)

private def isK4FreeMask (m : Nat) : Bool :=
  isK4FreeBits (m.testBit 0) (m.testBit 1) (m.testBit 2) (m.testBit 3) (m.testBit 4)
    (m.testBit 5) (m.testBit 6) (m.testBit 7) (m.testBit 8) (m.testBit 9)

private def hasBit (m : Nat) (a b c : Fin 5) : Bool :=
  m.testBit (tripleIdx a b c).val

private def patBit (m : Nat) (x y z u : Fin 5) : Bool × Bool × Bool :=
  (hasBit m x y u, hasBit m x z u, hasBit m y z u)

private def term5Mask (m : Nat) (x y z u v : Fin 5) : ℤ :=
  let e := hasBit m x y z
  let pu := patBit m x y z u
  let pv := patBit m x y z v
  let core := if e then
      64 + vecA1 pu * vecA1 pv + vecA2 pu * vecA2 pv
    else
      vecB1 pu * vecB1 pv
  core + vecD1 (hasBit m x y u) * vecD1 (hasBit m x y v)

private def tuples5Half : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(0, 1, 2, 3, 4), (0, 1, 3, 2, 4), (0, 1, 4, 2, 3), (0, 2, 1, 3, 4),
   (0, 2, 3, 1, 4), (0, 2, 4, 1, 3), (0, 3, 1, 2, 4), (0, 3, 2, 1, 4),
   (0, 3, 4, 1, 2), (0, 4, 1, 2, 3), (0, 4, 2, 1, 3), (0, 4, 3, 1, 2),
   (1, 0, 2, 3, 4), (1, 0, 3, 2, 4), (1, 0, 4, 2, 3), (1, 2, 0, 3, 4),
   (1, 2, 3, 0, 4), (1, 2, 4, 0, 3), (1, 3, 0, 2, 4), (1, 3, 2, 0, 4),
   (1, 3, 4, 0, 2), (1, 4, 0, 2, 3), (1, 4, 2, 0, 3), (1, 4, 3, 0, 2),
   (2, 0, 1, 3, 4), (2, 0, 3, 1, 4), (2, 0, 4, 1, 3), (2, 1, 0, 3, 4),
   (2, 1, 3, 0, 4), (2, 1, 4, 0, 3), (2, 3, 0, 1, 4), (2, 3, 1, 0, 4),
   (2, 3, 4, 0, 1), (2, 4, 0, 1, 3), (2, 4, 1, 0, 3), (2, 4, 3, 0, 1),
   (3, 0, 1, 2, 4), (3, 0, 2, 1, 4), (3, 0, 4, 1, 2), (3, 1, 0, 2, 4),
   (3, 1, 2, 0, 4), (3, 1, 4, 0, 2), (3, 2, 0, 1, 4), (3, 2, 1, 0, 4),
   (3, 2, 4, 0, 1), (3, 4, 0, 1, 2), (3, 4, 1, 0, 2), (3, 4, 2, 0, 1),
   (4, 0, 1, 2, 3), (4, 0, 2, 1, 3), (4, 0, 3, 1, 2), (4, 1, 0, 2, 3),
   (4, 1, 2, 0, 3), (4, 1, 3, 0, 2), (4, 2, 0, 1, 3), (4, 2, 1, 0, 3),
   (4, 2, 3, 0, 1), (4, 3, 0, 1, 2), (4, 3, 1, 0, 2), (4, 3, 2, 0, 1)]

private lemma length_tuples5Half : tuples5Half.length = 60 := by decide

private lemma tuples5Half_all_distinct :
    tuples5Half.all (fun t ↦
      let a := t.1
      let b := t.2.1
      let c := t.2.2.1
      let d := t.2.2.2.1
      let e := t.2.2.2.2
      decide (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
        c ≠ d ∧ c ≠ e ∧ d ≠ e)) = true := by decide

private lemma distinct_of_mem_tuples5Half {a b c d e : Fin 5}
    (h : (a, b, c, d, e) ∈ tuples5Half) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e :=
  of_decide_eq_true (List.all_eq_true.mp tuples5Half_all_distinct (a, b, c, d, e) h)

private def tuples5HalfBits : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(0, 1, 3, 6, 2, 4, 7), (1, 0, 3, 6, 2, 5, 8), (2, 0, 4, 7, 1, 5, 8),
   (0, 3, 1, 6, 4, 2, 7), (3, 0, 1, 6, 4, 5, 9), (4, 0, 2, 7, 3, 5, 9),
   (1, 3, 0, 6, 5, 2, 8), (3, 1, 0, 6, 5, 4, 9), (5, 1, 2, 8, 3, 4, 9),
   (2, 4, 0, 7, 5, 1, 8), (4, 2, 0, 7, 5, 3, 9), (5, 2, 1, 8, 4, 3, 9),
   (0, 1, 6, 3, 2, 7, 4), (1, 0, 6, 3, 2, 8, 5), (2, 0, 7, 4, 1, 8, 5),
   (0, 6, 1, 3, 7, 2, 4), (6, 0, 1, 3, 7, 8, 9), (7, 0, 2, 4, 6, 8, 9),
   (1, 6, 0, 3, 8, 2, 5), (6, 1, 0, 3, 8, 7, 9), (8, 1, 2, 5, 6, 7, 9),
   (2, 7, 0, 4, 8, 1, 5), (7, 2, 0, 4, 8, 6, 9), (8, 2, 1, 5, 7, 6, 9),
   (0, 3, 6, 1, 4, 7, 2), (3, 0, 6, 1, 4, 9, 5), (4, 0, 7, 2, 3, 9, 5),
   (0, 6, 3, 1, 7, 4, 2), (6, 0, 3, 1, 7, 9, 8), (7, 0, 4, 2, 6, 9, 8),
   (3, 6, 0, 1, 9, 4, 5), (6, 3, 0, 1, 9, 7, 8), (9, 3, 4, 5, 6, 7, 8),
   (4, 7, 0, 2, 9, 3, 5), (7, 4, 0, 2, 9, 6, 8), (9, 4, 3, 5, 7, 6, 8),
   (1, 3, 6, 0, 5, 8, 2), (3, 1, 6, 0, 5, 9, 4), (5, 1, 8, 2, 3, 9, 4),
   (1, 6, 3, 0, 8, 5, 2), (6, 1, 3, 0, 8, 9, 7), (8, 1, 5, 2, 6, 9, 7),
   (3, 6, 1, 0, 9, 5, 4), (6, 3, 1, 0, 9, 8, 7), (9, 3, 5, 4, 6, 8, 7),
   (5, 8, 1, 2, 9, 3, 4), (8, 5, 1, 2, 9, 6, 7), (9, 5, 3, 4, 8, 6, 7),
   (2, 4, 7, 0, 5, 8, 1), (4, 2, 7, 0, 5, 9, 3), (5, 2, 8, 1, 4, 9, 3),
   (2, 7, 4, 0, 8, 5, 1), (7, 2, 4, 0, 8, 9, 6), (8, 2, 5, 1, 7, 9, 6),
   (4, 7, 2, 0, 9, 5, 3), (7, 4, 2, 0, 9, 8, 6), (9, 4, 5, 3, 7, 8, 6),
   (5, 8, 2, 1, 9, 4, 3), (8, 5, 2, 1, 9, 7, 6), (9, 5, 4, 3, 8, 7, 6)]

private lemma tuples5HalfBits_eq :
    tuples5HalfBits = tuples5Half.map (fun t ↦
      let x := t.1
      let y := t.2.1
      let z := t.2.2.1
      let u := t.2.2.2.1
      let v := t.2.2.2.2
      ((tripleIdx x y z).val, (tripleIdx x y u).val, (tripleIdx x z u).val,
       (tripleIdx y z u).val, (tripleIdx x y v).val, (tripleIdx x z v).val,
       (tripleIdx y z v).val)) := by rfl

private def vecA1Nat : Bool × Bool × Bool → Nat
  | (false, false, false) => 4
  | (true, false, false) => 0
  | (false, true, false) => 1
  | (true, true, false) => 1
  | (false, false, true) => 8
  | (true, false, true) => 7
  | (false, true, true) => 6
  | (true, true, true) => 4

private def vecA2Nat : Bool × Bool × Bool → Nat
  | (false, false, false) => 4
  | (true, false, false) => 0
  | (false, true, false) => 9
  | (true, true, false) => 4
  | (false, false, true) => 4
  | (true, false, true) => 1
  | (false, true, true) => 7
  | (true, true, true) => 4

private def vecB1Nat : Bool × Bool × Bool → Nat
  | (false, false, false) => 2
  | (true, false, false) => 6
  | (false, true, false) => 6
  | (true, true, false) => 1
  | (false, false, true) => 5
  | (true, false, true) => 1
  | (false, true, true) => 0
  | (true, true, true) => 12

private def pairNat : Bool → Bool → Nat
  | false, false => 6
  | true, true => 3
  | _, _ => 0

private def coreNat (e : Bool) (pu pv : Bool × Bool × Bool) : Nat :=
  if e then
    let a1 := vecA1Nat pu
    let v1 := vecA1Nat pv
    let a2 := vecA2Nat pu
    let v2 := vecA2Nat pv
    Nat.sub (Nat.add 131 (Nat.add (Nat.mul a1 v1) (Nat.mul a2 v2)))
      (Nat.mul 4 (Nat.add (Nat.add a1 v1) (Nat.add a2 v2)))
  else
    let b1 := vecB1Nat pu
    let w1 := vecB1Nat pv
    Nat.sub (Nat.add 60 (Nat.mul b1 w1)) (Nat.mul 5 (Nat.add b1 w1))

private lemma coreNat_cast (e : Bool) (pu pv : Bool × Bool × Bool) :
    (coreNat e pu pv : ℤ) =
      (if e then 64 + vecA1 pu * vecA1 pv + vecA2 pu * vecA2 pv
       else vecB1 pu * vecB1 pv) + 35 := by
  revert e pu pv; decide

private lemma pairNat_cast (b1 b2 : Bool) :
    (pairNat b1 b2 : ℤ) = vecD1 b1 * vecD1 b2 + 2 := by
  cases b1 <;> cases b2 <;> decide

private def bitLookup10 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) (i : Nat) : Bool :=
  match i with
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | 4 => b4
  | 5 => b5
  | 6 => b6
  | 7 => b7
  | 8 => b8
  | _ => b9

private lemma bitLookup10_testBit (m : Nat) (i : Fin 10) :
    bitLookup10 (m.testBit 0) (m.testBit 1) (m.testBit 2) (m.testBit 3) (m.testBit 4)
      (m.testBit 5) (m.testBit 6) (m.testBit 7) (m.testBit 8) (m.testBit 9) i.val =
      m.testBit i.val := by
  fin_cases i <;> rfl

private def sumTermsNat (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) :
    List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) → Nat
  | [] => 0
  | b :: bs =>
    let b_xyu := bitLookup10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b.2.1
    let b_xyv := bitLookup10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b.2.2.2.2.1
    let pu := (b_xyu, bitLookup10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b.2.2.1,
      bitLookup10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b.2.2.2.1)
    let pv := (b_xyv, bitLookup10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b.2.2.2.2.2.1,
      bitLookup10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b.2.2.2.2.2.2)
    let t := Nat.add (coreNat (bitLookup10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b.1) pu pv)
      (pairNat b_xyu b_xyv)
    Nat.add t (sumTermsNat b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 bs)

private def fastPerm5HalfSumNat (m : Nat) : Nat :=
  match m.testBit 0, m.testBit 1, m.testBit 2, m.testBit 3, m.testBit 4,
        m.testBit 5, m.testBit 6, m.testBit 7, m.testBit 8, m.testBit 9 with
  | b0, b1, b2, b3, b4, b5, b6, b7, b8, b9 =>
    sumTermsNat b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 tuples5HalfBits

private def perm5HalfSum (m : Nat) : ℤ :=
  (tuples5Half.map fun t ↦ term5Mask m t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).sum

private lemma sumTermsNat_map_cast (m : Nat) :
    ∀ ts : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5),
      (sumTermsNat (m.testBit 0) (m.testBit 1) (m.testBit 2) (m.testBit 3) (m.testBit 4)
        (m.testBit 5) (m.testBit 6) (m.testBit 7) (m.testBit 8) (m.testBit 9)
        (ts.map fun t ↦
          ((tripleIdx t.1 t.2.1 t.2.2.1).val, (tripleIdx t.1 t.2.1 t.2.2.2.1).val,
           (tripleIdx t.1 t.2.2.1 t.2.2.2.1).val, (tripleIdx t.2.1 t.2.2.1 t.2.2.2.1).val,
           (tripleIdx t.1 t.2.1 t.2.2.2.2).val, (tripleIdx t.1 t.2.2.1 t.2.2.2.2).val,
           (tripleIdx t.2.1 t.2.2.1 t.2.2.2.2).val)) : ℤ) =
      (ts.map fun t ↦ term5Mask m t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).sum +
        37 * (ts.length : ℤ)
  | [] => by simp [sumTermsNat]
  | t :: ts => by
    simp only [List.map_cons, sumTermsNat, bitLookup10_testBit, Nat.add_eq, Nat.cast_add,
      coreNat_cast, pairNat_cast, sumTermsNat_map_cast m ts, List.sum_cons, List.length_cons,
      Nat.cast_succ]
    dsimp only [term5Mask, patBit, hasBit]
    by_cases hbit : m.testBit (tripleIdx t.1 t.2.1 t.2.2.1).val = true <;>
      simp [hbit] <;> ring

private lemma fastPerm5HalfSumNat_cast (m : Nat) :
    (fastPerm5HalfSumNat m : ℤ) = perm5HalfSum m + 2220 := by
  dsimp only [fastPerm5HalfSumNat, perm5HalfSum]
  rw [tuples5HalfBits_eq, sumTermsNat_map_cast, length_tuples5Half]
  ring

private def checkLeaf (b7 b8 b9 b0 b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  !isK4FreeBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 ||
    Nat.ble (sumTermsNat b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 tuples5HalfBits) 4524

private def forAllBool (f : Bool → Bool) : Bool :=
  f false && f true

private lemma forAllBool_eq_true {f : Bool → Bool} (h : forAllBool f = true) (b : Bool) :
    f b = true := by
  rw [forAllBool, Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

private def forAllBool7 (P : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  forAllBool fun b0 ↦ forAllBool fun b1 ↦ forAllBool fun b2 ↦
  forAllBool fun b3 ↦ forAllBool fun b4 ↦ forAllBool fun b5 ↦
  forAllBool fun b6 ↦ P b0 b1 b2 b3 b4 b5 b6

private lemma forAllBool7_eq_true {P : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool}
    (h : forAllBool7 P = true) (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    P b0 b1 b2 b3 b4 b5 b6 = true :=
  forAllBool_eq_true (forAllBool_eq_true (forAllBool_eq_true (forAllBool_eq_true
    (forAllBool_eq_true (forAllBool_eq_true (forAllBool_eq_true h b0) b1) b2) b3) b4) b5) b6

private lemma check_block_0 : forAllBool7 (checkLeaf false false false) = true := by decide
private lemma check_block_1 : forAllBool7 (checkLeaf false false true) = true := by decide
private lemma check_block_2 : forAllBool7 (checkLeaf false true false) = true := by decide
private lemma check_block_3 : forAllBool7 (checkLeaf false true true) = true := by decide
private lemma check_block_4 : forAllBool7 (checkLeaf true false false) = true := by decide
private lemma check_block_5 : forAllBool7 (checkLeaf true false true) = true := by decide
private lemma check_block_6 : forAllBool7 (checkLeaf true true false) = true := by decide
private lemma check_block_7 : forAllBool7 (checkLeaf true true true) = true := by decide

private lemma perm5HalfSum_le {m : Nat} (hfree : isK4FreeMask m = true) :
    perm5HalfSum m ≤ 2304 := by
  have hleaf : checkLeaf (m.testBit 7) (m.testBit 8) (m.testBit 9)
      (m.testBit 0) (m.testBit 1) (m.testBit 2) (m.testBit 3)
      (m.testBit 4) (m.testBit 5) (m.testBit 6) = true := by
    cases h7 : m.testBit 7 <;> cases h8 : m.testBit 8 <;> cases h9 : m.testBit 9
    · exact forAllBool7_eq_true check_block_0 _ _ _ _ _ _ _
    · exact forAllBool7_eq_true check_block_1 _ _ _ _ _ _ _
    · exact forAllBool7_eq_true check_block_2 _ _ _ _ _ _ _
    · exact forAllBool7_eq_true check_block_3 _ _ _ _ _ _ _
    · exact forAllBool7_eq_true check_block_4 _ _ _ _ _ _ _
    · exact forAllBool7_eq_true check_block_5 _ _ _ _ _ _ _
    · exact forAllBool7_eq_true check_block_6 _ _ _ _ _ _ _
    · exact forAllBool7_eq_true check_block_7 _ _ _ _ _ _ _
  dsimp only [checkLeaf] at hleaf
  change (!isK4FreeMask m || Nat.ble (fastPerm5HalfSumNat m) 4524) = true at hleaf
  rw [hfree] at hleaf
  simp only [Bool.not_true, Bool.false_or, Nat.ble_eq] at hleaf
  have hcast : (fastPerm5HalfSumNat m : ℤ) ≤ 4524 := by exact_mod_cast hleaf
  have heq := fastPerm5HalfSumNat_cast m
  omega

private lemma testBit_sum_fin : ∀ (n : ℕ) (P : Fin n → Bool) (j : Fin n),
    (∑ i : Fin n, if P i then 2 ^ i.val else 0).testBit j.val = P j
  | 0, _, j => Fin.elim0 j
  | n + 1, P, j => by
    rw [Fin.sum_univ_succ]
    have htail : (∑ i : Fin n, if P i.succ then 2 ^ i.succ.val else 0) =
        2 * ∑ i : Fin n, if P i.succ then 2 ^ i.val else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp [pow_succ, mul_comm]
    rw [htail]
    cases h0 : P 0 <;> refine Fin.cases ?_ ?_ j
    · simp [h0, Nat.testBit_zero]
    · intro k
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Fin.val_succ,
        Nat.testBit_succ, Nat.mul_div_right _ (m := 2) (by omega)]
      exact testBit_sum_fin n (fun i ↦ P i.succ) k
    · simp [h0, Nat.testBit_zero]
    · intro k
      simp only [↓reduceIte, Fin.val_zero, pow_zero, Fin.val_succ]
      rw [add_comm, Nat.testBit_succ, Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by omega), add_zero]
      exact testBit_sum_fin n (fun i ↦ P i.succ) k

private def maskOf {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (f : Fin 5 ↪ V) : Nat :=
  ∑ i : Fin 10, if (tripleSet i).map f ∈ H.edges then 2 ^ i.val else 0

private lemma hasBit_maskOf {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (f : Fin 5 ↪ V) {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    hasBit (maskOf H f) a b c = decide (({f a, f b, f c} : Finset V) ∈ H.edges) := by
  unfold hasBit maskOf
  have hite : ∀ i : Fin 10,
      (if (tripleSet i).map f ∈ H.edges then 2 ^ i.val else 0) =
      (if decide ((tripleSet i).map f ∈ H.edges) = true then 2 ^ i.val else 0) := by
    intro i; simp
  simp_rw [hite]
  rw [testBit_sum_fin 10 (fun i ↦ decide ((tripleSet i).map f ∈ H.edges)) (tripleIdx a b c)]
  have himg : (tripleSet (tripleIdx a b c)).map f = {f a, f b, f c} := by
    rw [tripleSet_tripleIdx a b c hab hac hbc]
    ext x; simp only [Finset.mem_map, mem_insert, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, rfl | rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨a, Or.inl rfl, rfl⟩
      · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩
  rw [himg]

private lemma term5Mask_maskOf_eq_term5H {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (f : Fin 5 ↪ V) :
    term5Mask (maskOf H f) 0 1 2 3 4 = term5H H f := by
  have h012 := hasBit_maskOf H f (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h013 := hasBit_maskOf H f (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h023 := hasBit_maskOf H f (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  have h123 := hasBit_maskOf H f (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  have h014 := hasBit_maskOf H f (a := 0) (b := 1) (c := 4) (by decide) (by decide) (by decide)
  have h024 := hasBit_maskOf H f (a := 0) (b := 2) (c := 4) (by decide) (by decide) (by decide)
  have h124 := hasBit_maskOf H f (a := 1) (b := 2) (c := 4) (by decide) (by decide) (by decide)
  have hpat3 : patBit (maskOf H f) 0 1 2 3 = linkPattern H (f 0) (f 1) (f 2) (f 3) := by
    dsimp only [patBit, linkPattern]
    rw [h013, h023, h123]
  have hpat4 : patBit (maskOf H f) 0 1 2 4 = linkPattern H (f 0) (f 1) (f 2) (f 4) := by
    dsimp only [patBit, linkPattern]
    rw [h014, h024, h124]
  dsimp only [term5Mask, term5H]
  rw [h012, h013, h014, hpat3, hpat4]
  by_cases he : ({f 0, f 1, f 2} : Finset V) ∈ H.edges <;> simp [he, add_assoc]

private lemma embeds_complete_four_of_bits {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (f : Fin 5 ↪ V) {v₀ v₁ v₂ v₃ : Fin 5}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (b012 : (maskOf H f).testBit (tripleIdx v₀ v₁ v₂).val = true)
    (b013 : (maskOf H f).testBit (tripleIdx v₀ v₁ v₃).val = true)
    (b023 : (maskOf H f).testBit (tripleIdx v₀ v₂ v₃).val = true)
    (b123 : (maskOf H f).testBit (tripleIdx v₁ v₂ v₃).val = true) :
    (complete 3 (Fin 4)).Embeds H := by
  let w : Fin 4 → Fin 5 := ![v₀, v₁, v₂, v₃]
  have hwinj : Function.Injective w := by
    intro i j hEq
    fin_cases i <;> fin_cases j <;> simp_all [w]
  refine embeds_iff.mpr ⟨fun i ↦ f (w i), isEmbed_iff.mpr ⟨f.injective.comp hwinj,
    isHom_iff.mpr fun e he ↦ ?_⟩⟩
  have he3 : e.card = 3 := mem_edges_complete.mp he
  clear he
  have hcases : e = {0, 1, 2} ∨ e = {0, 1, 3} ∨ e = {0, 2, 3} ∨ e = {1, 2, 3} := by
    revert e he3; decide
  have hedge : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      (maskOf H f).testBit (tripleIdx a b c).val = true →
      ({f a, f b, f c} : Finset V) ∈ H.edges := fun a b c hab hac hbc hb ↦ by
    have h1 := hasBit_maskOf H f hab hac hbc
    unfold hasBit at h1
    rw [hb] at h1
    exact of_decide_eq_true h1.symm
  rcases hcases with rfl | rfl | rfl | rfl
  · have himg : ({0, 1, 2} : Finset (Fin 4)).image (fun i ↦ f (w i)) = {f v₀, f v₁, f v₂} := by
      ext x; simp only [mem_image, mem_insert, mem_singleton, w]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, rfl | rfl | rfl, rfl⟩ <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨1, by simp, rfl⟩
        · exact ⟨2, by simp, rfl⟩
    rw [himg]; exact hedge v₀ v₁ v₂ h01 h02 h12 b012
  · have himg : ({0, 1, 3} : Finset (Fin 4)).image (fun i ↦ f (w i)) = {f v₀, f v₁, f v₃} := by
      ext x; simp only [mem_image, mem_insert, mem_singleton, w]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, rfl | rfl | rfl, rfl⟩ <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨1, by simp, rfl⟩
        · exact ⟨3, by simp, rfl⟩
    rw [himg]; exact hedge v₀ v₁ v₃ h01 h03 h13 b013
  · have himg : ({0, 2, 3} : Finset (Fin 4)).image (fun i ↦ f (w i)) = {f v₀, f v₂, f v₃} := by
      ext x; simp only [mem_image, mem_insert, mem_singleton, w]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, rfl | rfl | rfl, rfl⟩ <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨2, by simp, rfl⟩
        · exact ⟨3, by simp, rfl⟩
    rw [himg]; exact hedge v₀ v₂ v₃ h02 h03 h23 b023
  · have himg : ({1, 2, 3} : Finset (Fin 4)).image (fun i ↦ f (w i)) = {f v₁, f v₂, f v₃} := by
      ext x; simp only [mem_image, mem_insert, mem_singleton, w]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, rfl | rfl | rfl, rfl⟩ <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨1, by simp, rfl⟩
        · exact ⟨2, by simp, rfl⟩
        · exact ⟨3, by simp, rfl⟩
    rw [himg]; exact hedge v₁ v₂ v₃ h12 h13 h23 b123

private lemma and4_eq_false {a b c d : Bool}
    (h : ¬ (a = true ∧ b = true ∧ c = true ∧ d = true)) :
    (a && b && c && d) = false := by
  revert a b c d h
  decide

private lemma isK4FreeMask_maskOf {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ (complete 3 (Fin 4)).Embeds H)
    (f : Fin 5 ↪ V) : isK4FreeMask (maskOf H f) = true := by
  by_cases c0 : (maskOf H f).testBit 0 = true ∧ (maskOf H f).testBit 1 = true ∧
      (maskOf H f).testBit 3 = true ∧ (maskOf H f).testBit 6 = true
  · exact absurd (embeds_complete_four_of_bits f (v₀ := 0) (v₁ := 1) (v₂ := 2) (v₃ := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      c0.1 c0.2.1 c0.2.2.1 c0.2.2.2) hfree
  by_cases c1 : (maskOf H f).testBit 0 = true ∧ (maskOf H f).testBit 2 = true ∧
      (maskOf H f).testBit 4 = true ∧ (maskOf H f).testBit 7 = true
  · exact absurd (embeds_complete_four_of_bits f (v₀ := 0) (v₁ := 1) (v₂ := 2) (v₃ := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      c1.1 c1.2.1 c1.2.2.1 c1.2.2.2) hfree
  by_cases c2 : (maskOf H f).testBit 1 = true ∧ (maskOf H f).testBit 2 = true ∧
      (maskOf H f).testBit 5 = true ∧ (maskOf H f).testBit 8 = true
  · exact absurd (embeds_complete_four_of_bits f (v₀ := 0) (v₁ := 1) (v₂ := 3) (v₃ := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      c2.1 c2.2.1 c2.2.2.1 c2.2.2.2) hfree
  by_cases c3 : (maskOf H f).testBit 3 = true ∧ (maskOf H f).testBit 4 = true ∧
      (maskOf H f).testBit 5 = true ∧ (maskOf H f).testBit 9 = true
  · exact absurd (embeds_complete_four_of_bits f (v₀ := 0) (v₁ := 2) (v₂ := 3) (v₃ := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      c3.1 c3.2.1 c3.2.2.1 c3.2.2.2) hfree
  by_cases c4 : (maskOf H f).testBit 6 = true ∧ (maskOf H f).testBit 7 = true ∧
      (maskOf H f).testBit 8 = true ∧ (maskOf H f).testBit 9 = true
  · exact absurd (embeds_complete_four_of_bits f (v₀ := 1) (v₁ := 2) (v₂ := 3) (v₃ := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      c4.1 c4.2.1 c4.2.2.1 c4.2.2.2) hfree
  rw [isK4FreeMask, isK4FreeBits]
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨⟨⟨⟨and4_eq_false c0, and4_eq_false c1⟩, and4_eq_false c2⟩,
    and4_eq_false c3⟩, and4_eq_false c4⟩

/-- **Five-vertex flag-certificate upper bound**: in every finite `K_4^{(3)}`-free `3`-uniform
hypergraph `H` on vertex type `V`, summing `term5H H` over all injective `5`-tuples `f : Fin 5 ↪ V`
satisfies `60 * ∑ f, term5H H f ≤ 2304 * |Fin 5 ↪ V|`. -/
theorem sum_term5Mask_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ (complete 3 (Fin 4)).Embeds H) :
    60 * ∑ f : Fin 5 ↪ V, term5H H f ≤ 2304 * (Fintype.card (Fin 5 ↪ V) : ℤ) := by
  simp_rw [← term5Mask_maskOf_eq_term5H]
  have hperm : ∀ t ∈ tuples5Half,
      (∑ f : Fin 5 ↪ V, term5Mask (maskOf H f) t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) =
      ∑ f : Fin 5 ↪ V, term5Mask (maskOf H f) 0 1 2 3 4 := by
    rintro ⟨a, b, c, d, e⟩ ht
    rcases distinct_of_mem_tuples5Half ht with
      ⟨hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩
    let w : Fin 5 → Fin 5
      | 0 => a
      | 1 => b
      | 2 => c
      | 3 => d
      | 4 => e
    have hwinj : Function.Injective w := by
      intro i j hEq
      fin_cases i <;> fin_cases j <;> simp_all [w]
    let σ : Fin 5 ≃ Fin 5 :=
      Equiv.ofBijective w ((Fintype.bijective_iff_injective_and_card w).mpr ⟨hwinj, rfl⟩)
    let Φ : (Fin 5 ↪ V) ≃ (Fin 5 ↪ V) :=
      { toFun := fun f ↦ σ.toEmbedding.trans f
        invFun := fun f ↦ σ.symm.toEmbedding.trans f
        left_inv := fun f ↦ by ext i; simp
        right_inv := fun f ↦ by ext i; simp }
    refine Fintype.sum_equiv Φ _ _ fun f ↦ ?_
    have hbit : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
        hasBit (maskOf H f) (w i) (w j) (w k) = hasBit (maskOf H (Φ f)) i j k := by
      intro i j k hij hik hjk
      rw [hasBit_maskOf H f (hwinj.ne hij) (hwinj.ne hik) (hwinj.ne hjk),
        hasBit_maskOf H (Φ f) hij hik hjk]
      rfl
    have h012 := hbit 0 1 2 (by decide) (by decide) (by decide)
    have h013 := hbit 0 1 3 (by decide) (by decide) (by decide)
    have h023 := hbit 0 2 3 (by decide) (by decide) (by decide)
    have h123 := hbit 1 2 3 (by decide) (by decide) (by decide)
    have h014 := hbit 0 1 4 (by decide) (by decide) (by decide)
    have h024 := hbit 0 2 4 (by decide) (by decide) (by decide)
    have h124 := hbit 1 2 4 (by decide) (by decide) (by decide)
    have hpat3 : patBit (maskOf H f) a b c d = patBit (maskOf H (Φ f)) 0 1 2 3 := by
      dsimp only [patBit]; rw [← h013, ← h023, ← h123]
    have hpat4 : patBit (maskOf H f) a b c e = patBit (maskOf H (Φ f)) 0 1 2 4 := by
      dsimp only [patBit]; rw [← h014, ← h024, ← h124]
    dsimp only [term5Mask]
    rw [← h012, ← h013, ← h014, ← hpat3, ← hpat4]
  have hsum_list :
      (tuples5Half.map fun t ↦
        ∑ f : Fin 5 ↪ V, term5Mask (maskOf H f) t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).sum =
      60 * ∑ f : Fin 5 ↪ V, term5Mask (maskOf H f) 0 1 2 3 4 := by
    have hmap : (tuples5Half.map fun t ↦
        ∑ f : Fin 5 ↪ V, term5Mask (maskOf H f) t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) =
        List.replicate 60 (∑ f : Fin 5 ↪ V, term5Mask (maskOf H f) 0 1 2 3 4) := by
      refine List.ext_getElem (by simp [length_tuples5Half]) fun n h1 h2 ↦ ?_
      have hn : n < tuples5Half.length := by simpa using h1
      simp only [List.getElem_map, List.getElem_replicate]
      exact hperm tuples5Half[n] (List.getElem_mem hn)
    rw [hmap, List.sum_replicate, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← hsum_list]
  have hcomm :
      (tuples5Half.map fun t ↦
        ∑ f : Fin 5 ↪ V, term5Mask (maskOf H f) t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).sum =
      ∑ f : Fin 5 ↪ V, perm5HalfSum (maskOf H f) := by
    simp only [perm5HalfSum]
    induction tuples5Half with
    | nil => simp
    | cons hd tl ih => simp [List.map_cons, List.sum_cons, sum_add_distrib, ih]
  rw [hcomm]
  calc ∑ f : Fin 5 ↪ V, perm5HalfSum (maskOf H f)
      ≤ ∑ _f : Fin 5 ↪ V, (2304 : ℤ) := sum_le_sum fun f _ ↦
        perm5HalfSum_le (isK4FreeMask_maskOf hfree f)
    _ = 2304 * (Fintype.card (Fin 5 ↪ V) : ℤ) := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

end FlagCertificateK4

end Papers.arxiv_2410_08921
