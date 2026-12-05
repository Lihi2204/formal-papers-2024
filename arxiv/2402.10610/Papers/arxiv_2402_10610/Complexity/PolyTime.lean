module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Eisenhofer, Michael Rawson, Laura
   Kovács, "Spanning Matrices via Satisfiability Solving", arXiv:2402.10610,
   https://arxiv.org/abs/2402.10610. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10610.Complexity.DagUnif
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

/-!
# Binary Encoding and Polynomial-Time $\Sigma_2^P$ Verifier for $\mathcal{E}_M$

This module defines the polynomial-size binary encoding `encMatrixInstance` of flat first-order
matrix-encoding instances `(p, d)` (with `d` in unary), the decision language
`MatrixEncodingLanguage`, and the deterministic polynomial-time alternating verifier
`matrixSigma2Verifier` proved `ComputableInPolyTime` in `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2402_10610.encFlatNode`, `encFlatLiteral`, `encFlatProblem`,
  `encMatrixInstance`: canonical binary encodings of flat problems and depth bounds.
* `Papers.arxiv_2402_10610.MatrixEncodingLanguage`: decision language of well-formed flat
  first-order problems admitting a model of $\mathcal{E}_M$ at depth `d`.
* `Papers.arxiv_2402_10610.sigma2Poly1`, `sigma2Poly2`: polynomial certificate length bounds.
* `Papers.arxiv_2402_10610.checkExistentialPart`, `isValidPathBits`, `isClosedPathBits`,
  `matrixSigma2Verifier`: deterministic verifier for `MatrixEncodingLanguage`.

## Main results

* `Papers.arxiv_2402_10610.input_size_bounds`: linear bounds on problem dimensions by bit length.
* `Papers.arxiv_2402_10610.computableInPolyTime_matrixSigma2Verifier`: deterministic
  polynomial-time computability of `matrixSigma2Verifier` in `CslibFrontier`.
-/

public section

namespace Papers.arxiv_2402_10610

open FirstOrder Language Turing.MultiTapeTM

/-! ### Binary encoding and decision language -/

/-- Binary encoding of a `FlatNode`: `(isFunc, (sym, childIndices))`, with child indices in
unary. -/
def encFlatNode : FlatNode ↪ List Bool :=
  encPair encBool (encPair encNat (encList encUnary))

/-- Binary encoding of a `FlatLiteral`: `(pos, (relSym, argIndices))`, with argument indices in
unary. -/
def encFlatLiteral : FlatLiteral ↪ List Bool :=
  encPair encBool (encPair encNat (encList encUnary))

/-- Binary encoding of a `FlatFOProblem`. -/
def encFlatProblem : FlatFOProblem ↪ List Bool :=
  encPair (encList encFlatNode) (encPair (encList (encList encFlatLiteral)) (encList encBool))

/-- Binary encoding of an instance `(p, d)` of $\mathcal{E}_M$, with the matrix-size bound `d`
encoded in unary (`encUnary`) so complexity is measured in both input size and proof size
(`main.tex:425`). -/
def encMatrixInstance : FlatFOProblem × ℕ ↪ List Bool :=
  encPair encFlatProblem encUnary

/-- Decision problem for solving the matrix encoding $\mathcal{E}_M$: pairs `(p, d)` where `p` is
a well-formed flat first-order problem admitting a propositional model of $\mathcal{E}_M$ at
depth `d`. -/
def MatrixEncodingLanguage : Set (FlatFOProblem × ℕ) :=
  { x | x.1.WellFormed ∧ ∃ val : MatrixVar (ofFlat x.1) x.2 → Bool,
      IsMatrixEncodingModel (ofFlat x.1) x.2 val }

/-- Membership characterization of `MatrixEncodingLanguage`. -/
theorem mem_matrixEncodingLanguage_iff (x : FlatFOProblem × ℕ) :
    x ∈ MatrixEncodingLanguage ↔
      x.1.WellFormed ∧ ∃ val : MatrixVar (ofFlat x.1) x.2 → Bool,
        IsMatrixEncodingModel (ofFlat x.1) x.2 val :=
  Iff.rfl

/-- Polynomial bound `4 X^6 + 1` for the existential certificate `w₁` (selectors, connections,
and DAG unification matrices `R`, `O`). -/
noncomputable def sigma2Poly1 : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X ^ 6 + 1

/-- Evaluation formula for `sigma2Poly1`. -/
theorem sigma2Poly1_eval (n : ℕ) : Polynomial.eval n sigma2Poly1 = 4 * n ^ 6 + 1 := by
  simp [sigma2Poly1]

/-- Polynomial bound `X^3 + 1` for the universal certificate `w₂` (candidate open path). -/
noncomputable def sigma2Poly2 : Polynomial ℕ :=
  Polynomial.X ^ 3 + 1

/-- Evaluation formula for `sigma2Poly2`. -/
theorem sigma2Poly2_eval (n : ℕ) : Polynomial.eval n sigma2Poly2 = n ^ 3 + 1 := by
  simp [sigma2Poly2]

private theorem length_le_length_encList {α : Type*} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem length_flatten_le_encList {α : Type*} (e : α ↪ List Bool) (ls : List (List α)) :
    ls.flatten.length ≤ (encList (encList e) ls).length := by
  induction ls with
  | nil => simp [encList]
  | cons cl rest ih =>
    simp only [List.flatten_cons, List.length_append]
    rw [length_encList, List.map_cons, List.sum_cons]
    have hcl := length_le_length_encList e cl
    have hrest : rest.flatten.length ≤ (encList (encList e) rest).length := ih
    rw [length_encList] at hrest
    omega

/-- Linear size bounds relating node count, clause count, literal count, and unary depth `d` to
the bit length of `encMatrixInstance x`. -/
theorem input_size_bounds (x : FlatFOProblem × ℕ) :
    let L := (encMatrixInstance x).length
    x.1.1.length ≤ L ∧ x.1.2.1.length ≤ L ∧ x.1.2.1.flatten.length ≤ L ∧ x.2 ≤ L := by
  have hpL : (encFlatProblem x.1).length ≤ (encMatrixInstance x).length :=
    length_le_encPair_left _ _ x
  have hdL : x.2 ≤ (encMatrixInstance x).length := by
    have h := length_le_encPair_right encFlatProblem encUnary x
    rw [encUnary_apply, List.length_replicate] at h
    exact h
  have hnodes : x.1.1.length ≤ (encFlatProblem x.1).length :=
    le_trans (length_le_length_encList _ _) (length_le_encPair_left _ _ x.1)
  have hr : (encPair (encList (encList encFlatLiteral)) (encList encBool) x.1.2).length ≤
      (encFlatProblem x.1).length :=
    length_le_encPair_right _ _ x.1
  have hclsEnc : (encList (encList encFlatLiteral) x.1.2.1).length ≤
      (encFlatProblem x.1).length :=
    le_trans (length_le_encPair_left _ _ x.1.2) hr
  exact ⟨le_trans hnodes hpL,
    le_trans (length_le_length_encList _ _) (le_trans hclsEnc hpL),
    le_trans (length_flatten_le_encList _ _) (le_trans hclsEnc hpL),
    hdL⟩

/-! ### Deterministic $\Sigma_2^P$ verifier definition -/

/-- Helper checking the existential certificate `w₁` (well-formedness, start clause `(6)`,
depth bound `≤ d`, full connectivity `(7)`, and DAG unification `(R, O)`). -/
def checkExistentialPart (x : FlatFOProblem × ℕ) (w₁ : List Bool) : Bool :=
  let p := x.1
  let d := x.2
  let nodes := p.1
  let clauses := p.2.1
  let starts := p.2.2
  let c := clauses.length
  let m := nodes.length
  let l := clauses.flatten.length
  let nSel := c * d
  let strideOcc := c * d * l
  let nConn := strideOcc * strideOcc
  let nNodes := c * d * m
  let nMat := nNodes * nNodes
  let offConn := nSel
  let offR := offConn + nConn
  let offO := offR + nMat
  let selBit (cIdx k : ℕ) : Bool := w₁.getD (cIdx * d + k) false
  let connBit (c₁ k₁ pos₁ c₂ k₂ pos₂ : ℕ) : Bool :=
    let u := (c₁ * d + k₁) * l + pos₁
    let v := (c₂ * d + k₂) * l + pos₂
    w₁.getD (offConn + u * strideOcc + v) false
  let rBit (a b : ℕ) : Bool := w₁.getD (offR + a * nNodes + b) false
  let oBit (a b : ℕ) : Bool := w₁.getD (offO + a * nNodes + b) false
  checkWellFormed p &&
  -- Start clause `(6)`
  decide (0 < d) &&
  ((List.range c).any fun cIdx ↦ starts.getD cIdx false && selBit cIdx 0) &&
  -- Depth bound `≤ d`
  decide (((List.range nSel).countP fun idx ↦ w₁.getD idx false) ≤ d) &&
  -- Full connectivity `(7)`
  ((List.range c).all fun c₁ ↦
    (List.range d).all fun k₁ ↦
      !selBit c₁ k₁ ||
      (List.range (clauses.getD c₁ []).length).all fun pos₁ ↦
        (List.range c).any fun c₂ ↦
          (List.range d).any fun k₂ ↦
            (!(c₂ == c₁ && k₂ == k₁)) && selBit c₂ k₂ &&
            (List.range (clauses.getD c₂ []).length).any fun pos₂ ↦
              connBit c₁ k₁ pos₁ c₂ k₂ pos₂ || connBit c₂ k₂ pos₂ c₁ k₁ pos₁) &&
  -- DAG unification (5a): R is an equivalence relation on `0 .. nNodes - 1`
  ((List.range nNodes).all fun a ↦ rBit a a) &&
  ((List.range nNodes).all fun a ↦
    (List.range nNodes).all fun b ↦ !rBit a b || rBit b a) &&
  ((List.range nNodes).all fun a ↦
    (List.range nNodes).all fun b ↦
      (List.range nNodes).all fun z ↦ !(rBit a b && rBit b z) || rBit a z) &&
  -- DAG unification (5b): variable identity within each clause copy
  ((List.range c).all fun cIdx ↦
    (List.range d).all fun k ↦
      (List.range m).all fun i₁ ↦
        (List.range m).all fun i₂ ↦
          let n₁ := nodes.getD i₁ (false, 0, [])
          let n₂ := nodes.getD i₂ (false, 0, [])
          !(!n₁.1 && !n₂.1 && (n₁.2.1 == n₂.2.1)) ||
            rBit ((cIdx * d + k) * m + i₁) ((cIdx * d + k) * m + i₂)) &&
  -- DAG unification (5c): no-clash & decomposition
  ((List.range c).all fun c₁ ↦
    (List.range d).all fun k₁ ↦
      (List.range m).all fun i₁ ↦
        (List.range c).all fun c₂ ↦
          (List.range d).all fun k₂ ↦
            (List.range m).all fun i₂ ↦
              let n₁ := nodes.getD i₁ (false, 0, [])
              let n₂ := nodes.getD i₂ (false, 0, [])
              !(rBit ((c₁ * d + k₁) * m + i₁) ((c₂ * d + k₂) * m + i₂) && n₁.1 && n₂.1) ||
                ((n₁.2.1 == n₂.2.1) && (n₁.2.2.length == n₂.2.2.length) &&
                  (List.range n₁.2.2.length).all fun t ↦
                    rBit ((c₁ * d + k₁) * m + n₁.2.2.getD t 0)
                         ((c₂ * d + k₂) * m + n₂.2.2.getD t 0))) &&
  -- DAG unification (5d): O is a strict partial order containing parent-child edges modulo R
  ((List.range nNodes).all fun a ↦ !oBit a a) &&
  ((List.range nNodes).all fun a ↦
    (List.range nNodes).all fun b ↦
      (List.range nNodes).all fun z ↦ !(oBit a b && oBit b z) || oBit a z) &&
  ((List.range nNodes).all fun a ↦
    (List.range c).all fun c₂ ↦
      (List.range d).all fun k₂ ↦
        (List.range m).all fun i₂ ↦
          let n₂ := nodes.getD i₂ (false, 0, [])
          !(rBit a ((c₂ * d + k₂) * m + i₂) && n₂.1) ||
            n₂.2.2.all fun j ↦ oBit a ((c₂ * d + k₂) * m + j)) &&
  -- DAG unification (5e): connection compatibility with R
  ((List.range c).all fun c₁ ↦
    (List.range d).all fun k₁ ↦
      (List.range (clauses.getD c₁ []).length).all fun pos₁ ↦
        (List.range c).all fun c₂ ↦
          (List.range d).all fun k₂ ↦
            (List.range (clauses.getD c₂ []).length).all fun pos₂ ↦
              !connBit c₁ k₁ pos₁ c₂ k₂ pos₂ ||
                let l₁ := (clauses.getD c₁ []).getD pos₁ (false, 0, [])
                let l₂ := (clauses.getD c₂ []).getD pos₂ (false, 0, [])
                (l₁.1 == !l₂.1) && (l₁.2.1 == l₂.2.1) && (l₁.2.2.length == l₂.2.2.length) &&
                (List.range l₁.2.2.length).all fun t ↦
                  rBit ((c₁ * d + k₁) * m + l₁.2.2.getD t 0)
                       ((c₂ * d + k₂) * m + l₂.2.2.getD t 0))

/-- Helper checking that a universal certificate `w₂` encodes a valid path through the selected
matrix `M(w₁)`. -/
def isValidPathBits (x : FlatFOProblem × ℕ) (w₁ w₂ : List Bool) : Bool :=
  let clauses := x.1.2.1
  let d := x.2
  let c := clauses.length
  let l := clauses.flatten.length
  (List.range c).all fun cIdx ↦
    (List.range d).all fun k ↦
      !w₁.getD (cIdx * d + k) false ||
      ((List.range (clauses.getD cIdx []).length).countP fun pos ↦
        w₂.getD ((cIdx * d + k) * l + pos) false) == 1

/-- Helper checking that the path encoded by `w₂` contains two literals from distinct selected
clauses connected in `w₁`. -/
def isClosedPathBits (x : FlatFOProblem × ℕ) (w₁ w₂ : List Bool) : Bool :=
  let clauses := x.1.2.1
  let d := x.2
  let c := clauses.length
  let l := clauses.flatten.length
  let nSel := c * d
  let strideOcc := c * d * l
  (List.range c).any fun c₁ ↦
    (List.range d).any fun k₁ ↦
      w₁.getD (c₁ * d + k₁) false &&
      (List.range (clauses.getD c₁ []).length).any fun pos₁ ↦
        w₂.getD ((c₁ * d + k₁) * l + pos₁) false &&
        (List.range c).any fun c₂ ↦
          (List.range d).any fun k₂ ↦
            (!(c₁ == c₂ && k₁ == k₂)) && w₁.getD (c₂ * d + k₂) false &&
            (List.range (clauses.getD c₂ []).length).any fun pos₂ ↦
              w₂.getD ((c₂ * d + k₂) * l + pos₂) false &&
              (w₁.getD (nSel + ((c₁ * d + k₁) * l + pos₁) * strideOcc +
                ((c₂ * d + k₂) * l + pos₂)) false ||
               w₁.getD (nSel + ((c₂ * d + k₂) * l + pos₂) * strideOcc +
                ((c₁ * d + k₁) * l + pos₁)) false)

/-- Deterministic polynomial-time alternating verifier for `MatrixEncodingLanguage` in
`Cslib.Complexity.SigmaP 2`: splits `w` into `w₁` (of length `sigma2Poly1.eval |enc x|`) and
`w₂`, checks `checkExistentialPart x w₁`, and verifies every valid path `w₂` is closed. -/
noncomputable def matrixSigma2Verifier (arg : (FlatFOProblem × ℕ) × List Bool) : Bool :=
  let len1 := sigma2Poly1.eval (encMatrixInstance arg.1).length
  let w₁ := arg.2.take len1
  let w₂ := arg.2.drop len1
  checkExistentialPart arg.1 w₁ &&
    (!isValidPathBits arg.1 w₁ w₂ || isClosedPathBits arg.1 w₁ w₂)

/-- Evaluation of `matrixSigma2Verifier` on a split certificate `w₁ ++ w₂` whose existential prefix
`w₁` has length `sigma2Poly1.eval (encMatrixInstance x).length`. -/
theorem matrixSigma2Verifier_append (x : FlatFOProblem × ℕ) (w₁ w₂ : List Bool)
    (hw₁ : w₁.length = sigma2Poly1.eval (encMatrixInstance x).length) :
    matrixSigma2Verifier (x, w₁ ++ w₂) =
      (checkExistentialPart x w₁ &&
        (!isValidPathBits x w₁ w₂ || isClosedPathBits x w₁ w₂)) := by
  simp only [matrixSigma2Verifier, List.take_left' hw₁, List.drop_left' hw₁]

/-- Semantic characterization of `isValidPathBits x w₁ w₂ = true`. -/
theorem isValidPathBits_eq_true_iff (x : FlatFOProblem × ℕ) (w₁ w₂ : List Bool) :
    isValidPathBits x w₁ w₂ = true ↔
      ∀ cIdx < x.1.2.1.length, ∀ k < x.2,
        w₁.getD (cIdx * x.2 + k) false = false ∨
        ((List.range (x.1.2.1.getD cIdx []).length).countP fun pos ↦
          w₂.getD ((cIdx * x.2 + k) * x.1.2.1.flatten.length + pos) false) = 1 := by
  simp only [isValidPathBits, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq]

/-- Semantic characterization of `isClosedPathBits x w₁ w₂ = true`. -/
theorem isClosedPathBits_eq_true_iff (x : FlatFOProblem × ℕ) (w₁ w₂ : List Bool) :
    isClosedPathBits x w₁ w₂ = true ↔
      ∃ c₁ < x.1.2.1.length, ∃ k₁ < x.2,
        w₁.getD (c₁ * x.2 + k₁) false = true ∧
        ∃ pos₁ < (x.1.2.1.getD c₁ []).length,
          w₂.getD ((c₁ * x.2 + k₁) * x.1.2.1.flatten.length + pos₁) false = true ∧
          ∃ c₂ < x.1.2.1.length, ∃ k₂ < x.2,
            (((c₁ == c₂) && (k₁ == k₂)) = false ∧ w₁.getD (c₂ * x.2 + k₂) false = true) ∧
            ∃ pos₂ < (x.1.2.1.getD c₂ []).length,
              w₂.getD ((c₂ * x.2 + k₂) * x.1.2.1.flatten.length + pos₂) false = true ∧
              (w₁.getD (x.1.2.1.length * x.2 +
                  ((c₁ * x.2 + k₁) * x.1.2.1.flatten.length + pos₁) *
                    (x.1.2.1.length * x.2 * x.1.2.1.flatten.length) +
                  ((c₂ * x.2 + k₂) * x.1.2.1.flatten.length + pos₂)) false = true ∨
               w₁.getD (x.1.2.1.length * x.2 +
                  ((c₂ * x.2 + k₂) * x.1.2.1.flatten.length + pos₂) *
                    (x.1.2.1.length * x.2 * x.1.2.1.flatten.length) +
                  ((c₁ * x.2 + k₁) * x.1.2.1.flatten.length + pos₁)) false = true) := by
  simp only [isClosedPathBits, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true', Bool.or_eq_true]

/-- Semantic characterization of `checkExistentialPart x w₁ = true`. -/
theorem checkExistentialPart_eq_true_iff (x : FlatFOProblem × ℕ) (w₁ : List Bool) :
    let p := x.1
    let d := x.2
    let nodes := p.1
    let clauses := p.2.1
    let starts := p.2.2
    let c := clauses.length
    let m := nodes.length
    let l := clauses.flatten.length
    let nSel := c * d
    let strideOcc := c * d * l
    let nConn := strideOcc * strideOcc
    let nNodes := c * d * m
    let nMat := nNodes * nNodes
    let offConn := nSel
    let offR := offConn + nConn
    let offO := offR + nMat
    let selBit (cIdx k : ℕ) : Bool := w₁.getD (cIdx * d + k) false
    let connBit (c₁ k₁ pos₁ c₂ k₂ pos₂ : ℕ) : Bool :=
      let u := (c₁ * d + k₁) * l + pos₁
      let v := (c₂ * d + k₂) * l + pos₂
      w₁.getD (offConn + u * strideOcc + v) false
    let rBit (a b : ℕ) : Bool := w₁.getD (offR + a * nNodes + b) false
    let oBit (a b : ℕ) : Bool := w₁.getD (offO + a * nNodes + b) false
    checkExistentialPart x w₁ = true ↔
      (((((((((((((checkWellFormed p = true ∧ 0 < d) ∧
        (∃ cIdx < c, starts.getD cIdx false = true ∧ selBit cIdx 0 = true)) ∧
        ((List.range nSel).countP fun idx ↦ w₁.getD idx false) ≤ d) ∧
        (∀ c₁ < c, ∀ k₁ < d, selBit c₁ k₁ = false ∨
          ∀ pos₁ < (clauses.getD c₁ []).length,
            ∃ c₂ < c, ∃ k₂ < d,
              (((c₂ == c₁) && (k₂ == k₁)) = false ∧ selBit c₂ k₂ = true) ∧
              ∃ pos₂ < (clauses.getD c₂ []).length,
                connBit c₁ k₁ pos₁ c₂ k₂ pos₂ = true ∨
                connBit c₂ k₂ pos₂ c₁ k₁ pos₁ = true)) ∧
        (∀ a < nNodes, rBit a a = true)) ∧
        (∀ a < nNodes, ∀ b < nNodes, rBit a b = false ∨ rBit b a = true)) ∧
        (∀ a < nNodes, ∀ b < nNodes, ∀ z < nNodes,
          (rBit a b && rBit b z) = false ∨ rBit a z = true)) ∧
        (∀ cIdx < c, ∀ k < d, ∀ i₁ < m, ∀ i₂ < m,
          let n₁ := nodes.getD i₁ (false, 0, [])
          let n₂ := nodes.getD i₂ (false, 0, [])
          (!n₁.1 && !n₂.1 && (n₁.2.1 == n₂.2.1)) = false ∨
            rBit ((cIdx * d + k) * m + i₁) ((cIdx * d + k) * m + i₂) = true)) ∧
        (∀ c₁ < c, ∀ k₁ < d, ∀ i₁ < m, ∀ c₂ < c, ∀ k₂ < d, ∀ i₂ < m,
          let n₁ := nodes.getD i₁ (false, 0, [])
          let n₂ := nodes.getD i₂ (false, 0, [])
          (rBit ((c₁ * d + k₁) * m + i₁) ((c₂ * d + k₂) * m + i₂) && n₁.1 && n₂.1) = false ∨
            ((n₁.2.1 = n₂.2.1 ∧ n₁.2.2.length = n₂.2.2.length) ∧
              ∀ t < n₁.2.2.length,
                rBit ((c₁ * d + k₁) * m + n₁.2.2.getD t 0)
                     ((c₂ * d + k₂) * m + n₂.2.2.getD t 0) = true))) ∧
        (∀ a < nNodes, oBit a a = false)) ∧
        (∀ a < nNodes, ∀ b < nNodes, ∀ z < nNodes,
          (oBit a b && oBit b z) = false ∨ oBit a z = true)) ∧
        (∀ a < nNodes, ∀ c₂ < c, ∀ k₂ < d, ∀ i₂ < m,
          let n₂ := nodes.getD i₂ (false, 0, [])
          (rBit a ((c₂ * d + k₂) * m + i₂) && n₂.1) = false ∨
            ∀ j ∈ n₂.2.2, oBit a ((c₂ * d + k₂) * m + j) = true)) ∧
        (∀ c₁ < c, ∀ k₁ < d, ∀ pos₁ < (clauses.getD c₁ []).length,
          ∀ c₂ < c, ∀ k₂ < d, ∀ pos₂ < (clauses.getD c₂ []).length,
            connBit c₁ k₁ pos₁ c₂ k₂ pos₂ = false ∨
              let l₁ := (clauses.getD c₁ []).getD pos₁ (false, 0, [])
              let l₂ := (clauses.getD c₂ []).getD pos₂ (false, 0, [])
              ((l₁.1 = !l₂.1 ∧ l₁.2.1 = l₂.2.1) ∧ l₁.2.2.length = l₂.2.2.length) ∧
              ∀ t < l₁.2.2.length,
                rBit ((c₁ * d + k₁) * m + l₁.2.2.getD t 0)
                     ((c₂ * d + k₂) * m + l₂.2.2.getD t 0) = true)) := by
  simp only [checkExistentialPart, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]

/-! ### Polynomial-time computability of `matrixSigma2Verifier` -/

private theorem pt_allWithInput {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {list : γ → List α} {test : γ → α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime (fun p : γ × α ↦ test p.1 p.2) (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x ↦ (list x).all (test x)) encIn encBool :=
  ComputableInPolyTime.allWith htest ComputableInPolyTime.id' hlist

private theorem pt_bool_and {γ : Type} {e : γ ↪ List Bool} {f g : γ → Bool}
    (hf : ComputableInPolyTime f e encBool) (hg : ComputableInPolyTime g e encBool) :
    ComputableInPolyTime (fun x ↦ f x && g x) e encBool :=
  ComputableInPolyTime.bool_and.comp (hf.prod hg)

private theorem pt_bool_or {γ : Type} {e : γ ↪ List Bool} {f g : γ → Bool}
    (hf : ComputableInPolyTime f e encBool) (hg : ComputableInPolyTime g e encBool) :
    ComputableInPolyTime (fun x ↦ f x || g x) e encBool :=
  ComputableInPolyTime.bool_or.comp (hf.prod hg)

private theorem pt_bool_not {γ : Type} {e : γ ↪ List Bool} {f : γ → Bool}
    (hf : ComputableInPolyTime f e encBool) :
    ComputableInPolyTime (fun x ↦ !f x) e encBool :=
  ComputableInPolyTime.bool_not.comp hf

private theorem pt_uadd {γ : Type} {e : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f e encUnary) (hg : ComputableInPolyTime g e encUnary) :
    ComputableInPolyTime (fun x ↦ f x + g x) e encUnary :=
  ComputableInPolyTime.unary_add.comp (hf.prod hg)

private theorem pt_umul {γ : Type} {e : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f e encUnary) (hg : ComputableInPolyTime g e encUnary) :
    ComputableInPolyTime (fun x ↦ f x * g x) e encUnary :=
  ComputableInPolyTime.unary_mul.comp (hf.prod hg)

private theorem pt_all_range {γ : Type} {e : γ ↪ List Bool} {n : γ → ℕ}
    {test : γ → ℕ → Bool}
    (hn : ComputableInPolyTime n e encUnary)
    (htest : ComputableInPolyTime (fun q : γ × ℕ ↦ test q.1 q.2) (encPair e encUnary) encBool) :
    ComputableInPolyTime (fun x ↦ (List.range (n x)).all (test x)) e encBool :=
  pt_allWithInput (ComputableInPolyTime.range.comp hn) htest

private theorem pt_any_range {γ : Type} {e : γ ↪ List Bool} {n : γ → ℕ}
    {test : γ → ℕ → Bool}
    (hn : ComputableInPolyTime n e encUnary)
    (htest : ComputableInPolyTime (fun q : γ × ℕ ↦ test q.1 q.2) (encPair e encUnary) encBool) :
    ComputableInPolyTime (fun x ↦ (List.range (n x)).any (test x)) e encBool :=
  ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp hn) htest

private theorem computableInPolyTime_checkWellFormed :
    ComputableInPolyTime checkWellFormed encFlatProblem encBool := by
  have hnodes : ComputableInPolyTime (fun p : FlatFOProblem ↦ p.1)
      encFlatProblem (encList encFlatNode) := ComputableInPolyTime.fst' ComputableInPolyTime.id'
  have hclauses : ComputableInPolyTime (fun p : FlatFOProblem ↦ p.2.1)
      encFlatProblem (encList (encList encFlatLiteral)) :=
    ComputableInPolyTime.fst' (ComputableInPolyTime.snd' ComputableInPolyTime.id')
  have hstarts : ComputableInPolyTime (fun p : FlatFOProblem ↦ p.2.2)
      encFlatProblem (encList encBool) :=
    ComputableInPolyTime.snd' (ComputableInPolyTime.snd' ComputableInPolyTime.id')
  have hlenEq : ComputableInPolyTime (fun p : FlatFOProblem ↦ p.2.2.length == p.2.1.length)
      encFlatProblem encBool :=
    ComputableInPolyTime.unary_beq'
      ((ComputableInPolyTime.length_list encBool).comp hstarts)
      ((ComputableInPolyTime.length_list (encList encFlatLiteral)).comp hclauses)
  have hnodesCheck : ComputableInPolyTime
      (fun p : FlatFOProblem ↦ (List.range p.1.length).all fun i ↦
        let nd := p.1.getD i (false, 0, [])
        !nd.1 || nd.2.2.all fun j ↦ decide (j < i)) encFlatProblem encBool := by
    apply pt_all_range ((ComputableInPolyTime.length_list encFlatNode).comp hnodes)
    have hp : ComputableInPolyTime (fun q : FlatFOProblem × ℕ ↦ q.1)
        (encPair encFlatProblem encUnary) encFlatProblem :=
      ComputableInPolyTime.fst' ComputableInPolyTime.id'
    have hi : ComputableInPolyTime (fun q : FlatFOProblem × ℕ ↦ q.2)
        (encPair encFlatProblem encUnary) encUnary :=
      ComputableInPolyTime.snd' ComputableInPolyTime.id'
    have hnd : ComputableInPolyTime
        (fun q : FlatFOProblem × ℕ ↦ q.1.1.getD q.2 (false, 0, []))
        (encPair encFlatProblem encUnary) encFlatNode :=
      ComputableInPolyTime.listGetDWithInput (hnodes.comp hp) hi (false, 0, [])
    have hb : ComputableInPolyTime
        (fun q : FlatFOProblem × ℕ ↦ !(q.1.1.getD q.2 (false, 0, [])).1)
        (encPair encFlatProblem encUnary) encBool :=
      pt_bool_not (ComputableInPolyTime.fst' hnd)
    have hall : ComputableInPolyTime
        (fun q : FlatFOProblem × ℕ ↦
          (q.1.1.getD q.2 (false, 0, [])).2.2.all fun j ↦ decide (j < q.2))
        (encPair encFlatProblem encUnary) encBool := by
      apply pt_allWithInput (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hnd))
      exact ComputableInPolyTime.unary_lt.comp
        ((ComputableInPolyTime.snd' ComputableInPolyTime.id').prod
          (hi.comp (ComputableInPolyTime.fst' ComputableInPolyTime.id')))
    exact pt_bool_or hb hall
  have hclCheck : ComputableInPolyTime
      (fun p : FlatFOProblem ↦ p.2.1.all fun cl ↦
        cl.all fun lit ↦ lit.2.2.all fun j ↦ decide (j < p.1.length))
      encFlatProblem encBool := by
    apply pt_allWithInput hclauses
    apply pt_allWithInput (ComputableInPolyTime.snd' ComputableInPolyTime.id')
    apply pt_allWithInput (ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
      (ComputableInPolyTime.snd' ComputableInPolyTime.id')))
    exact ComputableInPolyTime.unary_lt.comp
      ((ComputableInPolyTime.snd' ComputableInPolyTime.id').prod
        ((ComputableInPolyTime.length_list encFlatNode).comp (hnodes.comp
          (ComputableInPolyTime.fst' (ComputableInPolyTime.fst'
            (ComputableInPolyTime.fst' ComputableInPolyTime.id'))))))
  have hcomb := pt_bool_and (pt_bool_and hlenEq hnodesCheck) hclCheck
  convert hcomb using 1
  funext p
  exact checkWellFormed_eq p

private abbrev BaseArg : Type := (FlatFOProblem × ℕ) × List Bool
private abbrev encBaseArg : BaseArg ↪ List Bool := encPair encMatrixInstance encBits

private theorem pt_base_c {γ : Type} {e : γ ↪ List Bool} {g : γ → BaseArg}
    (hg : ComputableInPolyTime g e encBaseArg) :
    ComputableInPolyTime (fun x ↦ (g x).1.1.2.1.length) e encUnary :=
  (ComputableInPolyTime.length_list (encList encFlatLiteral)).comp
    (ComputableInPolyTime.fst' (ComputableInPolyTime.snd'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hg))))

private theorem pt_base_d {γ : Type} {e : γ ↪ List Bool} {g : γ → BaseArg}
    (hg : ComputableInPolyTime g e encBaseArg) :
    ComputableInPolyTime (fun x ↦ (g x).1.2) e encUnary :=
  ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hg)

private theorem pt_base_m {γ : Type} {e : γ ↪ List Bool} {g : γ → BaseArg}
    (hg : ComputableInPolyTime g e encBaseArg) :
    ComputableInPolyTime (fun x ↦ (g x).1.1.1.length) e encUnary :=
  (ComputableInPolyTime.length_list encFlatNode).comp
    (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hg)))

private theorem pt_base_l {γ : Type} {e : γ ↪ List Bool} {g : γ → BaseArg}
    (hg : ComputableInPolyTime g e encBaseArg) :
    ComputableInPolyTime (fun x ↦ (g x).1.1.2.1.flatten.length) e encUnary :=
  (ComputableInPolyTime.length_list encFlatLiteral).comp
    ((ComputableInPolyTime.flatten encFlatLiteral).comp
      (ComputableInPolyTime.fst' (ComputableInPolyTime.snd'
        (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hg)))))

private theorem pt_base_nodes {γ : Type} {e : γ ↪ List Bool} {g : γ → BaseArg}
    (hg : ComputableInPolyTime g e encBaseArg) :
    ComputableInPolyTime (fun x ↦ (g x).1.1.1) e (encList encFlatNode) :=
  ComputableInPolyTime.fst' (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hg))

private theorem pt_base_clauses {γ : Type} {e : γ ↪ List Bool} {g : γ → BaseArg}
    (hg : ComputableInPolyTime g e encBaseArg) :
    ComputableInPolyTime (fun x ↦ (g x).1.1.2.1) e (encList (encList encFlatLiteral)) :=
  ComputableInPolyTime.fst' (ComputableInPolyTime.snd'
    (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hg)))

private theorem pt_base_w {γ : Type} {e : γ ↪ List Bool} {g : γ → BaseArg}
    (hg : ComputableInPolyTime g e encBaseArg) :
    ComputableInPolyTime (fun x ↦ (g x).2) e encBits :=
  ComputableInPolyTime.snd' hg

private theorem pt_base_selBit {γ : Type} {e : γ ↪ List Bool} {g : γ → BaseArg}
    {cIdx k : γ → ℕ}
    (hg : ComputableInPolyTime g e encBaseArg)
    (hc : ComputableInPolyTime cIdx e encUnary) (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x ↦ (g x).2.getD (cIdx x * (g x).1.2 + k x) false) e encBool :=
  ComputableInPolyTime.bitsGetDWithInput (pt_base_w hg)
    (pt_uadd (pt_umul hc (pt_base_d hg)) hk) false

private theorem pt_base_connBit {γ : Type} {e : γ ↪ List Bool} {g : γ → BaseArg}
    {c₁ k₁ p₁ c₂ k₂ p₂ : γ → ℕ}
    (hg : ComputableInPolyTime g e encBaseArg)
    (hc₁ : ComputableInPolyTime c₁ e encUnary) (hk₁ : ComputableInPolyTime k₁ e encUnary)
    (hp₁ : ComputableInPolyTime p₁ e encUnary) (hc₂ : ComputableInPolyTime c₂ e encUnary)
    (hk₂ : ComputableInPolyTime k₂ e encUnary) (hp₂ : ComputableInPolyTime p₂ e encUnary) :
    ComputableInPolyTime (fun x ↦
      let c := (g x).1.1.2.1.length
      let d := (g x).1.2
      let l := (g x).1.1.2.1.flatten.length
      let stride := c * d * l
      let u := (c₁ x * d + k₁ x) * l + p₁ x
      let v := (c₂ x * d + k₂ x) * l + p₂ x
      (g x).2.getD (c * d + u * stride + v) false) e encBool := by
  have hc := pt_base_c hg
  have hd := pt_base_d hg
  have hl := pt_base_l hg
  have hstride := pt_umul (pt_umul hc hd) hl
  have hu := pt_uadd (pt_umul (pt_uadd (pt_umul hc₁ hd) hk₁) hl) hp₁
  have hv := pt_uadd (pt_umul (pt_uadd (pt_umul hc₂ hd) hk₂) hl) hp₂
  exact ComputableInPolyTime.bitsGetDWithInput (pt_base_w hg)
    (pt_uadd (pt_uadd (pt_umul hc hd) (pt_umul hu hstride)) hv) false

private theorem pt_base_rBit {γ : Type} {e : γ ↪ List Bool} {g : γ → BaseArg}
    {a b : γ → ℕ}
    (hg : ComputableInPolyTime g e encBaseArg)
    (ha : ComputableInPolyTime a e encUnary) (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun x ↦
      let c := (g x).1.1.2.1.length
      let d := (g x).1.2
      let m := (g x).1.1.1.length
      let l := (g x).1.1.2.1.flatten.length
      let stride := c * d * l
      let nNodes := c * d * m
      (g x).2.getD ((c * d + stride * stride) + a x * nNodes + b x) false) e encBool := by
  have hc := pt_base_c hg
  have hd := pt_base_d hg
  have hm := pt_base_m hg
  have hl := pt_base_l hg
  have hstride := pt_umul (pt_umul hc hd) hl
  have hnNodes := pt_umul (pt_umul hc hd) hm
  have hoffR := pt_uadd (pt_umul hc hd) (pt_umul hstride hstride)
  exact ComputableInPolyTime.bitsGetDWithInput (pt_base_w hg)
    (pt_uadd (pt_uadd hoffR (pt_umul ha hnNodes)) hb) false

private theorem pt_base_oBit {γ : Type} {e : γ ↪ List Bool} {g : γ → BaseArg}
    {a b : γ → ℕ}
    (hg : ComputableInPolyTime g e encBaseArg)
    (ha : ComputableInPolyTime a e encUnary) (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun x ↦
      let c := (g x).1.1.2.1.length
      let d := (g x).1.2
      let m := (g x).1.1.1.length
      let l := (g x).1.1.2.1.flatten.length
      let stride := c * d * l
      let nNodes := c * d * m
      (g x).2.getD ((c * d + stride * stride + nNodes * nNodes) + a x * nNodes + b x) false)
      e encBool := by
  have hc := pt_base_c hg
  have hd := pt_base_d hg
  have hm := pt_base_m hg
  have hl := pt_base_l hg
  have hstride := pt_umul (pt_umul hc hd) hl
  have hnNodes := pt_umul (pt_umul hc hd) hm
  have hoffO := pt_uadd (pt_uadd (pt_umul hc hd) (pt_umul hstride hstride))
    (pt_umul hnNodes hnNodes)
  exact ComputableInPolyTime.bitsGetDWithInput (pt_base_w hg)
    (pt_uadd (pt_uadd hoffO (pt_umul ha hnNodes)) hb) false

private theorem computableInPolyTime_checkExistentialPart :
    ComputableInPolyTime (fun q : BaseArg ↦ checkExistentialPart q.1 q.2) encBaseArg encBool := by
  have hId : ComputableInPolyTime (id : BaseArg → BaseArg) encBaseArg encBaseArg :=
    ComputableInPolyTime.id'
  have hwf : ComputableInPolyTime (fun q : BaseArg ↦ checkWellFormed q.1.1) encBaseArg encBool :=
    computableInPolyTime_checkWellFormed.comp
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId))
  have hdPos : ComputableInPolyTime (fun q : BaseArg ↦ decide (0 < q.1.2)) encBaseArg encBool :=
    ComputableInPolyTime.unary_lt.comp
      ((ComputableInPolyTime.const 0).prod (pt_base_d hId))
  have hstart : ComputableInPolyTime (fun q : BaseArg ↦
      (List.range q.1.1.2.1.length).any fun cIdx ↦
        q.1.1.2.2.getD cIdx false && q.2.getD (cIdx * q.1.2 + 0) false) encBaseArg encBool := by
    apply pt_any_range (pt_base_c hId)
    have hq : ComputableInPolyTime Prod.fst (encPair encBaseArg encUnary) encBaseArg :=
      ComputableInPolyTime.fst' ComputableInPolyTime.id'
    have hcIdx : ComputableInPolyTime Prod.snd (encPair encBaseArg encUnary) encUnary :=
      ComputableInPolyTime.snd' ComputableInPolyTime.id'
    have hst : ComputableInPolyTime (fun r : BaseArg × ℕ ↦ r.1.1.1.2.2.getD r.2 false)
        (encPair encBaseArg encUnary) encBool :=
      ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
          (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hq)))) hcIdx false
    exact pt_bool_and hst (pt_base_selBit hq hcIdx (ComputableInPolyTime.const 0))
  have hdepth : ComputableInPolyTime (fun q : BaseArg ↦
      decide (((List.range (q.1.1.2.1.length * q.1.2)).countP fun idx ↦
        q.2.getD idx false) ≤ q.1.2)) encBaseArg encBool := by
    have hcnt : ComputableInPolyTime (fun q : BaseArg ↦
        (List.range (q.1.1.2.1.length * q.1.2)).countP fun idx ↦ q.2.getD idx false)
        encBaseArg encUnary := by
      apply ComputableInPolyTime.countPWithInput
        (ComputableInPolyTime.range.comp (pt_umul (pt_base_c hId) (pt_base_d hId)))
      exact ComputableInPolyTime.bitsGetDWithInput
        (pt_base_w (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
        (ComputableInPolyTime.snd' ComputableInPolyTime.id') false
    exact ComputableInPolyTime.unary_le.comp (hcnt.prod (pt_base_d hId))
  let encB1 := encPair encBaseArg encUnary
  let encB2 := encPair encB1 encUnary
  let encB3 := encPair encB2 encUnary
  let encB4 := encPair encB3 encUnary
  let encB5 := encPair encB4 encUnary
  let encB6 := encPair encB5 encUnary
  let encB7 := encPair encB6 encUnary
  have hId2 := ComputableInPolyTime.id' (encIn := encB2)
  have hId3 := ComputableInPolyTime.id' (encIn := encB3)
  have hId4 := ComputableInPolyTime.id' (encIn := encB4)
  have hId5 := ComputableInPolyTime.id' (encIn := encB5)
  have hId6 := ComputableInPolyTime.id' (encIn := encB6)
  have hId7 := ComputableInPolyTime.id' (encIn := encB7)
  have hconn : ComputableInPolyTime (fun q : BaseArg ↦
      (List.range q.1.1.2.1.length).all fun c₁ ↦
        (List.range q.1.2).all fun k₁ ↦
          !q.2.getD (c₁ * q.1.2 + k₁) false ||
          (List.range (q.1.1.2.1.getD c₁ []).length).all fun pos₁ ↦
            (List.range q.1.1.2.1.length).any fun c₂ ↦
              (List.range q.1.2).any fun k₂ ↦
                (!(c₂ == c₁ && k₂ == k₁)) && q.2.getD (c₂ * q.1.2 + k₂) false &&
                (List.range (q.1.1.2.1.getD c₂ []).length).any fun pos₂ ↦
                  let c := q.1.1.2.1.length
                  let d := q.1.2
                  let l := q.1.1.2.1.flatten.length
                  let stride := c * d * l
                  q.2.getD (c * d + ((c₁ * d + k₁) * l + pos₁) * stride +
                    ((c₂ * d + k₂) * l + pos₂)) false ||
                  q.2.getD (c * d + ((c₂ * d + k₂) * l + pos₂) * stride +
                    ((c₁ * d + k₁) * l + pos₁)) false) encBaseArg encBool := by
    apply pt_all_range (pt_base_c hId)
    apply pt_all_range (pt_base_d (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
    have hq2 := ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId2)
    have hc1_2 := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hId2)
    have hk1_2 := ComputableInPolyTime.snd' hId2
    apply pt_bool_or (pt_bool_not (pt_base_selBit hq2 hc1_2 hk1_2))
    apply pt_all_range ((ComputableInPolyTime.length_list encFlatLiteral).comp
      (ComputableInPolyTime.listGetDWithInput (pt_base_clauses hq2) hc1_2 []))
    apply pt_any_range (pt_base_c (hq2.comp (ComputableInPolyTime.fst' hId3)))
    apply pt_any_range (pt_base_d (hq2.comp
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId4))))
    have hq5 := hq2.comp (ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId5)))
    have hc1_5 := hc1_2.comp (ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId5)))
    have hk1_5 := hk1_2.comp (ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId5)))
    have hp1_5 := ComputableInPolyTime.snd'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId5))
    have hc2_5 := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hId5)
    have hk2_5 := ComputableInPolyTime.snd' hId5
    have hne := pt_bool_not (pt_bool_and
      (ComputableInPolyTime.unary_beq' hc2_5 hc1_5)
      (ComputableInPolyTime.unary_beq' hk2_5 hk1_5))
    apply pt_bool_and (pt_bool_and hne (pt_base_selBit hq5 hc2_5 hk2_5))
    apply pt_any_range ((ComputableInPolyTime.length_list encFlatLiteral).comp
      (ComputableInPolyTime.listGetDWithInput (pt_base_clauses hq5) hc2_5 []))
    have hfst := ComputableInPolyTime.fst' hId6
    exact pt_bool_or
      (pt_base_connBit (hq5.comp hfst) (hc1_5.comp hfst) (hk1_5.comp hfst) (hp1_5.comp hfst)
        (hc2_5.comp hfst) (hk2_5.comp hfst) (ComputableInPolyTime.snd' hId6))
      (pt_base_connBit (hq5.comp hfst) (hc2_5.comp hfst) (hk2_5.comp hfst)
        (ComputableInPolyTime.snd' hId6)
        (hc1_5.comp hfst) (hk1_5.comp hfst) (hp1_5.comp hfst))
  have hnNodes := pt_umul (pt_umul (pt_base_c hId) (pt_base_d hId)) (pt_base_m hId)
  have hRrefl : ComputableInPolyTime (fun q : BaseArg ↦
      (List.range (q.1.1.2.1.length * q.1.2 * q.1.1.1.length)).all fun a ↦
        let c := q.1.1.2.1.length; let d := q.1.2; let m := q.1.1.1.length
        let l := q.1.1.2.1.flatten.length; let s := c * d * l; let N := c * d * m
        q.2.getD ((c * d + s * s) + a * N + a) false) encBaseArg encBool := by
    apply pt_all_range hnNodes
    exact pt_base_rBit (ComputableInPolyTime.fst' ComputableInPolyTime.id')
      (ComputableInPolyTime.snd' ComputableInPolyTime.id')
      (ComputableInPolyTime.snd' ComputableInPolyTime.id')
  have hRsymm : ComputableInPolyTime (fun q : BaseArg ↦
      (List.range (q.1.1.2.1.length * q.1.2 * q.1.1.1.length)).all fun a ↦
        (List.range (q.1.1.2.1.length * q.1.2 * q.1.1.1.length)).all fun b ↦
          let c := q.1.1.2.1.length; let d := q.1.2; let m := q.1.1.1.length
          let l := q.1.1.2.1.flatten.length; let s := c * d * l; let N := c * d * m
          !q.2.getD ((c * d + s * s) + a * N + b) false ||
            q.2.getD ((c * d + s * s) + b * N + a) false) encBaseArg encBool := by
    apply pt_all_range hnNodes
    apply pt_all_range (hnNodes.comp (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
    have hq := ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId2)
    have ha := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hId2)
    have hb := ComputableInPolyTime.snd' hId2
    exact pt_bool_or (pt_bool_not (pt_base_rBit hq ha hb)) (pt_base_rBit hq hb ha)
  have hRtrans : ComputableInPolyTime (fun q : BaseArg ↦
      (List.range (q.1.1.2.1.length * q.1.2 * q.1.1.1.length)).all fun a ↦
        (List.range (q.1.1.2.1.length * q.1.2 * q.1.1.1.length)).all fun b ↦
          (List.range (q.1.1.2.1.length * q.1.2 * q.1.1.1.length)).all fun z ↦
            let c := q.1.1.2.1.length; let d := q.1.2; let m := q.1.1.1.length
            let l := q.1.1.2.1.flatten.length; let s := c * d * l; let N := c * d * m
            !(q.2.getD ((c * d + s * s) + a * N + b) false &&
              q.2.getD ((c * d + s * s) + b * N + z) false) ||
              q.2.getD ((c * d + s * s) + a * N + z) false) encBaseArg encBool := by
    apply pt_all_range hnNodes
    apply pt_all_range (hnNodes.comp (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
    apply pt_all_range (hnNodes.comp
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId2)))
    have hq := ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId3))
    have ha := ComputableInPolyTime.snd'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId3))
    have hb := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hId3)
    have hz := ComputableInPolyTime.snd' hId3
    exact pt_bool_or (pt_bool_not (pt_bool_and (pt_base_rBit hq ha hb) (pt_base_rBit hq hb hz)))
      (pt_base_rBit hq ha hz)
  have hVarEq : ComputableInPolyTime (fun q : BaseArg ↦
      (List.range q.1.1.2.1.length).all fun cIdx ↦
        (List.range q.1.2).all fun k ↦
          (List.range q.1.1.1.length).all fun i₁ ↦
            (List.range q.1.1.1.length).all fun i₂ ↦
              let n₁ := q.1.1.1.getD i₁ (false, 0, [])
              let n₂ := q.1.1.1.getD i₂ (false, 0, [])
              let c := q.1.1.2.1.length; let d := q.1.2; let m := q.1.1.1.length
              let l := q.1.1.2.1.flatten.length; let s := c * d * l; let N := c * d * m
              !(!n₁.1 && !n₂.1 && (n₁.2.1 == n₂.2.1)) ||
                q.2.getD ((c * d + s * s) + ((cIdx * d + k) * m + i₁) * N +
                  ((cIdx * d + k) * m + i₂)) false) encBaseArg encBool := by
    apply pt_all_range (pt_base_c hId)
    apply pt_all_range (pt_base_d (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
    apply pt_all_range (pt_base_m
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId2)))
    apply pt_all_range (pt_base_m (ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId3))))
    have hq := ComputableInPolyTime.fst' (ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId4)))
    have hcIdx := ComputableInPolyTime.snd' (ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId4)))
    have hk := ComputableInPolyTime.snd'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId4))
    have hi₁ := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hId4)
    have hi₂ := ComputableInPolyTime.snd' hId4
    have hn₁ := ComputableInPolyTime.listGetDWithInput (pt_base_nodes hq) hi₁ (false, 0, [])
    have hn₂ := ComputableInPolyTime.listGetDWithInput (pt_base_nodes hq) hi₂ (false, 0, [])
    have hcond := pt_bool_not (pt_bool_and
      (pt_bool_and (pt_bool_not (ComputableInPolyTime.fst' hn₁))
        (pt_bool_not (ComputableInPolyTime.fst' hn₂)))
      (ComputableInPolyTime.beq
        (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hn₁))
        (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hn₂))))
    have ha := pt_uadd (pt_umul (pt_uadd (pt_umul hcIdx (pt_base_d hq)) hk) (pt_base_m hq)) hi₁
    have hb := pt_uadd (pt_umul (pt_uadd (pt_umul hcIdx (pt_base_d hq)) hk) (pt_base_m hq)) hi₂
    exact pt_bool_or hcond (pt_base_rBit hq ha hb)
  have hDecomp : ComputableInPolyTime (fun q : BaseArg ↦
      (List.range q.1.1.2.1.length).all fun c₁ ↦
        (List.range q.1.2).all fun k₁ ↦
          (List.range q.1.1.1.length).all fun i₁ ↦
            (List.range q.1.1.2.1.length).all fun c₂ ↦
              (List.range q.1.2).all fun k₂ ↦
                (List.range q.1.1.1.length).all fun i₂ ↦
                  let n₁ := q.1.1.1.getD i₁ (false, 0, [])
                  let n₂ := q.1.1.1.getD i₂ (false, 0, [])
                  let c := q.1.1.2.1.length; let d := q.1.2; let m := q.1.1.1.length
                  let l := q.1.1.2.1.flatten.length; let s := c * d * l; let N := c * d * m
                  !(q.2.getD ((c * d + s * s) + ((c₁ * d + k₁) * m + i₁) * N +
                      ((c₂ * d + k₂) * m + i₂)) false && n₁.1 && n₂.1) ||
                    ((n₁.2.1 == n₂.2.1) && (n₁.2.2.length == n₂.2.2.length) &&
                      (List.range n₁.2.2.length).all fun t ↦
                        q.2.getD ((c * d + s * s) +
                          ((c₁ * d + k₁) * m + n₁.2.2.getD t 0) * N +
                          ((c₂ * d + k₂) * m + n₂.2.2.getD t 0)) false))
      encBaseArg encBool := by
    apply pt_all_range (pt_base_c hId)
    apply pt_all_range (pt_base_d (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
    apply pt_all_range (pt_base_m
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId2)))
    have hq3 := ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId3))
    apply pt_all_range (pt_base_c hq3)
    apply pt_all_range (pt_base_d (hq3.comp (ComputableInPolyTime.fst' hId4)))
    apply pt_all_range (pt_base_m (hq3.comp
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId5))))
    have h3 := ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId6))
    have hq := hq3.comp h3
    have hc₁ := (ComputableInPolyTime.snd'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId3))).comp h3
    have hk₁ := (ComputableInPolyTime.snd'
      (ComputableInPolyTime.fst' hId3)).comp h3
    have hi₁ := (ComputableInPolyTime.snd' hId3).comp h3
    have hc₂ := ComputableInPolyTime.snd'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId6))
    have hk₂ := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hId6)
    have hi₂ := ComputableInPolyTime.snd' hId6
    have hn₁ := ComputableInPolyTime.listGetDWithInput (pt_base_nodes hq) hi₁ (false, 0, [])
    have hn₂ := ComputableInPolyTime.listGetDWithInput (pt_base_nodes hq) hi₂ (false, 0, [])
    have ha := pt_uadd (pt_umul (pt_uadd (pt_umul hc₁ (pt_base_d hq)) hk₁) (pt_base_m hq)) hi₁
    have hb := pt_uadd (pt_umul (pt_uadd (pt_umul hc₂ (pt_base_d hq)) hk₂) (pt_base_m hq)) hi₂
    have hguard := pt_bool_not (pt_bool_and
      (pt_bool_and (pt_base_rBit hq ha hb) (ComputableInPolyTime.fst' hn₁))
      (ComputableInPolyTime.fst' hn₂))
    have hhead := pt_bool_and
      (ComputableInPolyTime.beq
        (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hn₁))
        (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hn₂)))
      (ComputableInPolyTime.unary_beq'
        ((ComputableInPolyTime.length_list encUnary).comp
          (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hn₁)))
        ((ComputableInPolyTime.length_list encUnary).comp
          (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hn₂))))
    apply pt_bool_or hguard
    apply pt_bool_and hhead
    apply pt_all_range ((ComputableInPolyTime.length_list encUnary).comp
      (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hn₁)))
    have hfst := ComputableInPolyTime.fst' hId7
    have ht := ComputableInPolyTime.snd' hId7
    have ha' := pt_uadd
      (pt_umul (pt_uadd (pt_umul (hc₁.comp hfst) (pt_base_d (hq.comp hfst))) (hk₁.comp hfst))
        (pt_base_m (hq.comp hfst)))
      (ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' (hn₁.comp hfst))) ht 0)
    have hb' := pt_uadd
      (pt_umul (pt_uadd (pt_umul (hc₂.comp hfst) (pt_base_d (hq.comp hfst))) (hk₂.comp hfst))
        (pt_base_m (hq.comp hfst)))
      (ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' (hn₂.comp hfst))) ht 0)
    exact pt_base_rBit (hq.comp hfst) ha' hb'
  have hOirrefl : ComputableInPolyTime (fun q : BaseArg ↦
      (List.range (q.1.1.2.1.length * q.1.2 * q.1.1.1.length)).all fun a ↦
        let c := q.1.1.2.1.length; let d := q.1.2; let m := q.1.1.1.length
        let l := q.1.1.2.1.flatten.length; let s := c * d * l; let N := c * d * m
        !q.2.getD ((c * d + s * s + N * N) + a * N + a) false) encBaseArg encBool := by
    apply pt_all_range hnNodes
    exact pt_bool_not (pt_base_oBit (ComputableInPolyTime.fst' ComputableInPolyTime.id')
      (ComputableInPolyTime.snd' ComputableInPolyTime.id')
      (ComputableInPolyTime.snd' ComputableInPolyTime.id'))
  have hOtrans : ComputableInPolyTime (fun q : BaseArg ↦
      (List.range (q.1.1.2.1.length * q.1.2 * q.1.1.1.length)).all fun a ↦
        (List.range (q.1.1.2.1.length * q.1.2 * q.1.1.1.length)).all fun b ↦
          (List.range (q.1.1.2.1.length * q.1.2 * q.1.1.1.length)).all fun z ↦
            let c := q.1.1.2.1.length; let d := q.1.2; let m := q.1.1.1.length
            let l := q.1.1.2.1.flatten.length; let s := c * d * l; let N := c * d * m
            !(q.2.getD ((c * d + s * s + N * N) + a * N + b) false &&
              q.2.getD ((c * d + s * s + N * N) + b * N + z) false) ||
              q.2.getD ((c * d + s * s + N * N) + a * N + z) false) encBaseArg encBool := by
    apply pt_all_range hnNodes
    apply pt_all_range (hnNodes.comp (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
    apply pt_all_range (hnNodes.comp
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId2)))
    have hq := ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId3))
    have ha := ComputableInPolyTime.snd'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId3))
    have hb := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hId3)
    have hz := ComputableInPolyTime.snd' hId3
    exact pt_bool_or (pt_bool_not (pt_bool_and (pt_base_oBit hq ha hb) (pt_base_oBit hq hb hz)))
      (pt_base_oBit hq ha hz)
  have hChild : ComputableInPolyTime (fun q : BaseArg ↦
      (List.range (q.1.1.2.1.length * q.1.2 * q.1.1.1.length)).all fun a ↦
        (List.range q.1.1.2.1.length).all fun c₂ ↦
          (List.range q.1.2).all fun k₂ ↦
            (List.range q.1.1.1.length).all fun i₂ ↦
              let n₂ := q.1.1.1.getD i₂ (false, 0, [])
              let c := q.1.1.2.1.length; let d := q.1.2; let m := q.1.1.1.length
              let l := q.1.1.2.1.flatten.length; let s := c * d * l; let N := c * d * m
              !(q.2.getD ((c * d + s * s) + a * N + ((c₂ * d + k₂) * m + i₂)) false && n₂.1) ||
                n₂.2.2.all fun j ↦
                  q.2.getD ((c * d + s * s + N * N) + a * N + ((c₂ * d + k₂) * m + j)) false)
      encBaseArg encBool := by
    apply pt_all_range hnNodes
    apply pt_all_range (pt_base_c (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
    apply pt_all_range (pt_base_d
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId2)))
    apply pt_all_range (pt_base_m (ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId3))))
    have hq := ComputableInPolyTime.fst' (ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId4)))
    have ha := ComputableInPolyTime.snd' (ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId4)))
    have hc₂ := ComputableInPolyTime.snd'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId4))
    have hk₂ := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hId4)
    have hi₂ := ComputableInPolyTime.snd' hId4
    have hn₂ := ComputableInPolyTime.listGetDWithInput (pt_base_nodes hq) hi₂ (false, 0, [])
    have hb := pt_uadd (pt_umul (pt_uadd (pt_umul hc₂ (pt_base_d hq)) hk₂) (pt_base_m hq)) hi₂
    apply pt_bool_or (pt_bool_not (pt_bool_and (pt_base_rBit hq ha hb)
      (ComputableInPolyTime.fst' hn₂)))
    apply pt_allWithInput (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hn₂))
    have hfst := ComputableInPolyTime.fst' hId5
    have hj := ComputableInPolyTime.snd' hId5
    have hchild := pt_uadd
      (pt_umul (pt_uadd (pt_umul (hc₂.comp hfst) (pt_base_d (hq.comp hfst))) (hk₂.comp hfst))
        (pt_base_m (hq.comp hfst))) hj
    exact pt_base_oBit (hq.comp hfst) (ha.comp hfst) hchild
  have hCompat : ComputableInPolyTime (fun q : BaseArg ↦
      (List.range q.1.1.2.1.length).all fun c₁ ↦
        (List.range q.1.2).all fun k₁ ↦
          (List.range (q.1.1.2.1.getD c₁ []).length).all fun pos₁ ↦
            (List.range q.1.1.2.1.length).all fun c₂ ↦
              (List.range q.1.2).all fun k₂ ↦
                (List.range (q.1.1.2.1.getD c₂ []).length).all fun pos₂ ↦
                  let c := q.1.1.2.1.length; let d := q.1.2; let m := q.1.1.1.length
                  let l := q.1.1.2.1.flatten.length; let s := c * d * l; let N := c * d * m
                  !q.2.getD (c * d + ((c₁ * d + k₁) * l + pos₁) * s +
                      ((c₂ * d + k₂) * l + pos₂)) false ||
                    let l₁ := (q.1.1.2.1.getD c₁ []).getD pos₁ (false, 0, [])
                    let l₂ := (q.1.1.2.1.getD c₂ []).getD pos₂ (false, 0, [])
                    (l₁.1 == !l₂.1) && (l₁.2.1 == l₂.2.1) && (l₁.2.2.length == l₂.2.2.length) &&
                    (List.range l₁.2.2.length).all fun t ↦
                      q.2.getD ((c * d + s * s) +
                        ((c₁ * d + k₁) * m + l₁.2.2.getD t 0) * N +
                        ((c₂ * d + k₂) * m + l₂.2.2.getD t 0)) false)
      encBaseArg encBool := by
    apply pt_all_range (pt_base_c hId)
    apply pt_all_range (pt_base_d (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
    have hq2 := ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId2)
    have hc1_2 := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hId2)
    apply pt_all_range ((ComputableInPolyTime.length_list encFlatLiteral).comp
      (ComputableInPolyTime.listGetDWithInput (pt_base_clauses hq2) hc1_2 []))
    have hq3 := hq2.comp (ComputableInPolyTime.fst' hId3)
    apply pt_all_range (pt_base_c hq3)
    apply pt_all_range (pt_base_d (hq3.comp (ComputableInPolyTime.fst' hId4)))
    have hq5 := hq3.comp (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId5))
    have hc2_5 := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hId5)
    apply pt_all_range ((ComputableInPolyTime.length_list encFlatLiteral).comp
      (ComputableInPolyTime.listGetDWithInput (pt_base_clauses hq5) hc2_5 []))
    have h3 := ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId6))
    have hq := hq3.comp h3
    have hc₁ := (hc1_2.comp (ComputableInPolyTime.fst' hId3)).comp h3
    have hk₁ := (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hId3)).comp h3
    have hp₁ := (ComputableInPolyTime.snd' hId3).comp h3
    have hc₂ := ComputableInPolyTime.snd'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hId6))
    have hk₂ := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hId6)
    have hp₂ := ComputableInPolyTime.snd' hId6
    have hl₁ := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput (pt_base_clauses hq) hc₁ []) hp₁ (false, 0, [])
    have hl₂ := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput (pt_base_clauses hq) hc₂ []) hp₂ (false, 0, [])
    apply pt_bool_or (pt_bool_not (pt_base_connBit hq hc₁ hk₁ hp₁ hc₂ hk₂ hp₂))
    have hhead := pt_bool_and
      (pt_bool_and
        (ComputableInPolyTime.beq (ComputableInPolyTime.fst' hl₁)
          (pt_bool_not (ComputableInPolyTime.fst' hl₂)))
        (ComputableInPolyTime.beq
          (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hl₁))
          (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hl₂))))
      (ComputableInPolyTime.unary_beq'
        ((ComputableInPolyTime.length_list encUnary).comp
          (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hl₁)))
        ((ComputableInPolyTime.length_list encUnary).comp
          (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hl₂))))
    apply pt_bool_and hhead
    apply pt_all_range ((ComputableInPolyTime.length_list encUnary).comp
      (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hl₁)))
    have hfst := ComputableInPolyTime.fst' hId7
    have ht := ComputableInPolyTime.snd' hId7
    have ha' := pt_uadd
      (pt_umul (pt_uadd (pt_umul (hc₁.comp hfst) (pt_base_d (hq.comp hfst))) (hk₁.comp hfst))
        (pt_base_m (hq.comp hfst)))
      (ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' (hl₁.comp hfst))) ht 0)
    have hb' := pt_uadd
      (pt_umul (pt_uadd (pt_umul (hc₂.comp hfst) (pt_base_d (hq.comp hfst))) (hk₂.comp hfst))
        (pt_base_m (hq.comp hfst)))
      (ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' (hl₂.comp hfst))) ht 0)
    exact pt_base_rBit (hq.comp hfst) ha' hb'
  exact pt_bool_and
    (pt_bool_and
      (pt_bool_and
        (pt_bool_and
          (pt_bool_and
            (pt_bool_and
              (pt_bool_and
                (pt_bool_and
                  (pt_bool_and
                    (pt_bool_and
                      (pt_bool_and
                        (pt_bool_and (pt_bool_and hwf hdPos) hstart)
                        hdepth)
                      hconn)
                    hRrefl)
                  hRsymm)
                hRtrans)
              hVarEq)
            hDecomp)
          hOirrefl)
        hOtrans)
      hChild)
    hCompat

private abbrev FullArg : Type := BaseArg × List Bool
private abbrev encFullArg : FullArg ↪ List Bool := encPair encBaseArg encBits

private theorem computableInPolyTime_isValidPathBits :
    ComputableInPolyTime (fun r : FullArg ↦ isValidPathBits r.1.1 r.1.2 r.2)
      encFullArg encBool := by
  let encF1 := encPair encFullArg encUnary
  let encF2 := encPair encF1 encUnary
  let encF3 := encPair encF2 encUnary
  have hIdF2 := ComputableInPolyTime.id' (encIn := encF2)
  have hIdF3 := ComputableInPolyTime.id' (encIn := encF3)
  have hb0 := ComputableInPolyTime.fst' (ComputableInPolyTime.id' (encIn := encFullArg))
  have hw2_0 := ComputableInPolyTime.snd' (ComputableInPolyTime.id' (encIn := encFullArg))
  apply pt_all_range (pt_base_c hb0)
  apply pt_all_range (pt_base_d (hb0.comp (ComputableInPolyTime.fst' ComputableInPolyTime.id')))
  have h2 := ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hIdF2)
  have hb := hb0.comp h2
  have hw2 := hw2_0.comp h2
  have hcIdx := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hIdF2)
  have hk := ComputableInPolyTime.snd' hIdF2
  apply pt_bool_or (pt_bool_not (pt_base_selBit hb hcIdx hk))
  have hcnt : ComputableInPolyTime (fun z : (FullArg × ℕ) × ℕ ↦
      (List.range (z.1.1.1.1.1.2.1.getD z.1.2 []).length).countP fun pos ↦
        z.1.1.2.getD ((z.1.2 * z.1.1.1.1.2 + z.2) * z.1.1.1.1.1.2.1.flatten.length + pos) false)
      encF2 encUnary := by
    apply ComputableInPolyTime.countPWithInput
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encFlatLiteral).comp
        (ComputableInPolyTime.listGetDWithInput (pt_base_clauses hb) hcIdx [])))
    have hfst := ComputableInPolyTime.fst' hIdF3
    have hpos := ComputableInPolyTime.snd' hIdF3
    exact ComputableInPolyTime.bitsGetDWithInput (hw2.comp hfst)
      (pt_uadd (pt_umul (pt_uadd (pt_umul (hcIdx.comp hfst) (pt_base_d (hb.comp hfst)))
        (hk.comp hfst)) (pt_base_l (hb.comp hfst))) hpos) false
  exact ComputableInPolyTime.unary_beq' hcnt (ComputableInPolyTime.const 1)

private theorem computableInPolyTime_isClosedPathBits :
    ComputableInPolyTime (fun r : FullArg ↦ isClosedPathBits r.1.1 r.1.2 r.2)
      encFullArg encBool := by
  let encF1 := encPair encFullArg encUnary
  let encF2 := encPair encF1 encUnary
  let encF3 := encPair encF2 encUnary
  let encF4 := encPair encF3 encUnary
  let encF5 := encPair encF4 encUnary
  let encF6 := encPair encF5 encUnary
  have hIdF2 := ComputableInPolyTime.id' (encIn := encF2)
  have hIdF3 := ComputableInPolyTime.id' (encIn := encF3)
  have hIdF4 := ComputableInPolyTime.id' (encIn := encF4)
  have hIdF5 := ComputableInPolyTime.id' (encIn := encF5)
  have hIdF6 := ComputableInPolyTime.id' (encIn := encF6)
  have hb0 := ComputableInPolyTime.fst' (ComputableInPolyTime.id' (encIn := encFullArg))
  have hw2_0 := ComputableInPolyTime.snd' (ComputableInPolyTime.id' (encIn := encFullArg))
  apply pt_any_range (pt_base_c hb0)
  apply pt_any_range (pt_base_d (hb0.comp (ComputableInPolyTime.fst' ComputableInPolyTime.id')))
  have h2 := ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hIdF2)
  have hb2 := hb0.comp h2
  have hc1_2 := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hIdF2)
  have hk1_2 := ComputableInPolyTime.snd' hIdF2
  apply pt_bool_and (pt_base_selBit hb2 hc1_2 hk1_2)
  apply pt_any_range ((ComputableInPolyTime.length_list encFlatLiteral).comp
    (ComputableInPolyTime.listGetDWithInput (pt_base_clauses hb2) hc1_2 []))
  have h3 := h2.comp (ComputableInPolyTime.fst' hIdF3)
  have hb3 := hb0.comp h3
  have hw2_3 := hw2_0.comp h3
  have hc1_3 := hc1_2.comp (ComputableInPolyTime.fst' hIdF3)
  have hk1_3 := hk1_2.comp (ComputableInPolyTime.fst' hIdF3)
  have hp1_3 := ComputableInPolyTime.snd' hIdF3
  have hbit1 := ComputableInPolyTime.bitsGetDWithInput hw2_3
    (pt_uadd (pt_umul (pt_uadd (pt_umul hc1_3 (pt_base_d hb3)) hk1_3) (pt_base_l hb3)) hp1_3) false
  apply pt_bool_and hbit1
  apply pt_any_range (pt_base_c hb3)
  apply pt_any_range (pt_base_d (hb3.comp (ComputableInPolyTime.fst' hIdF4)))
  have h5 := ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hIdF5)
  have hb5 := hb3.comp h5
  have hw2_5 := hw2_3.comp h5
  have hc1_5 := hc1_3.comp h5
  have hk1_5 := hk1_3.comp h5
  have hp1_5 := hp1_3.comp h5
  have hc2_5 := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hIdF5)
  have hk2_5 := ComputableInPolyTime.snd' hIdF5
  have hne := pt_bool_not (pt_bool_and
    (ComputableInPolyTime.unary_beq' hc1_5 hc2_5)
    (ComputableInPolyTime.unary_beq' hk1_5 hk2_5))
  apply pt_bool_and (pt_bool_and hne (pt_base_selBit hb5 hc2_5 hk2_5))
  apply pt_any_range ((ComputableInPolyTime.length_list encFlatLiteral).comp
    (ComputableInPolyTime.listGetDWithInput (pt_base_clauses hb5) hc2_5 []))
  have hfst := ComputableInPolyTime.fst' hIdF6
  have hp2 := ComputableInPolyTime.snd' hIdF6
  have hbit2 := ComputableInPolyTime.bitsGetDWithInput (hw2_5.comp hfst)
    (pt_uadd (pt_umul (pt_uadd (pt_umul (hc2_5.comp hfst) (pt_base_d (hb5.comp hfst)))
      (hk2_5.comp hfst)) (pt_base_l (hb5.comp hfst))) hp2) false
  exact pt_bool_and hbit2 (pt_bool_or
    (pt_base_connBit (hb5.comp hfst) (hc1_5.comp hfst) (hk1_5.comp hfst) (hp1_5.comp hfst)
      (hc2_5.comp hfst) (hk2_5.comp hfst) hp2)
    (pt_base_connBit (hb5.comp hfst) (hc2_5.comp hfst) (hk2_5.comp hfst) hp2
      (hc1_5.comp hfst) (hk1_5.comp hfst) (hp1_5.comp hfst)))

/-- Deterministic polynomial-time computability of `matrixSigma2Verifier`. -/
theorem computableInPolyTime_matrixSigma2Verifier :
    ComputableInPolyTime matrixSigma2Verifier (encPair encMatrixInstance encBits) encBool := by
  have hx : ComputableInPolyTime Prod.fst (encPair encMatrixInstance encBits) encMatrixInstance :=
    ComputableInPolyTime.fst' ComputableInPolyTime.id'
  have hw : ComputableInPolyTime Prod.snd (encPair encMatrixInstance encBits) encBits :=
    ComputableInPolyTime.snd' ComputableInPolyTime.id'
  have hlenX : ComputableInPolyTime (fun arg : (FlatFOProblem × ℕ) × List Bool ↦
      (encMatrixInstance arg.1).length) (encPair encMatrixInstance encBits) encUnary :=
    (ComputableInPolyTime.encoding_length encMatrixInstance).comp hx
  have hlen1 : ComputableInPolyTime (fun arg : (FlatFOProblem × ℕ) × List Bool ↦
      sigma2Poly1.eval (encMatrixInstance arg.1).length)
      (encPair encMatrixInstance encBits) encUnary :=
    (ComputableInPolyTime.unary_eval sigma2Poly1).comp hlenX
  have hw1 : ComputableInPolyTime (fun arg : (FlatFOProblem × ℕ) × List Bool ↦
      arg.2.take (sigma2Poly1.eval (encMatrixInstance arg.1).length))
      (encPair encMatrixInstance encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput hw hlen1
  have hw2 : ComputableInPolyTime (fun arg : (FlatFOProblem × ℕ) × List Bool ↦
      arg.2.drop (sigma2Poly1.eval (encMatrixInstance arg.1).length))
      (encPair encMatrixInstance encBits) encBits :=
    ComputableInPolyTime.bitsDropWithInput hw hlen1
  have hbase : ComputableInPolyTime (fun arg : (FlatFOProblem × ℕ) × List Bool ↦
      (arg.1, arg.2.take (sigma2Poly1.eval (encMatrixInstance arg.1).length)))
      (encPair encMatrixInstance encBits) encBaseArg := hx.prod hw1
  have hfull : ComputableInPolyTime (fun arg : (FlatFOProblem × ℕ) × List Bool ↦
      ((arg.1, arg.2.take (sigma2Poly1.eval (encMatrixInstance arg.1).length)),
        arg.2.drop (sigma2Poly1.eval (encMatrixInstance arg.1).length)))
      (encPair encMatrixInstance encBits) encFullArg := hbase.prod hw2
  exact pt_bool_and
    (computableInPolyTime_checkExistentialPart.comp hbase)
    (pt_bool_or (pt_bool_not (computableInPolyTime_isValidPathBits.comp hfull))
      (computableInPolyTime_isClosedPathBits.comp hfull))

end Papers.arxiv_2402_10610
