module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Aditi Sethia, "Envy-Free
   and Efficient Allocations for Graphical Valuations", arXiv:2410.14272,
   https://arxiv.org/abs/2410.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14272.LenstraEllipsoidProof
public import Papers.arxiv_2410_14272.LenstraLatticePoly
public import Papers.arxiv_2410_14272.LenstraLatticeProof
public import CslibFrontier.Computability.GenericRAM.Native.StackRecursion
public import CslibFrontier.Computability.Complexity.Parameterized
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.DotProduct

/-!
# Lenstra's Fixed-Dimension ILP Solver: Recursion Scheme and Polynomial-Time Steps

Defines the explicit-stack recursion scheme `lenstraScheme` for Lenstra's algorithm (Theorem 7,
`thm:lenstra`, `main.tex:286-289`) over `Cslib.Complexity.IntegerProgram` and proves
`ComputableInPolyTime` for the root preprocessing, fuel bound, leaf solvers (`dim ≤ 1`), and all
five scheme operations (`lenstraScheme.PolyTime`). Soundness, completeness, and FPT time complexity
are proved in `Papers.arxiv_2410_14272.LenstraFPT`.
-/

public section

namespace Papers.arxiv_2410_14272

open Cslib Cslib.Complexity Cslib.Algorithms.StackRecursion Mathlib.Tactic.Matrix
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Root preprocessing and box-constraint augmentation -/

/-- Sum of binary bit-lengths of a list of integers (encoded in unary). -/
@[expose] def intListBitSum (l : List ℤ) : ℕ :=
  l.foldl (fun acc z => acc + z.natAbs.size) 0

/-- Unary bit-length upper bound `1 + ∑ |entry|.size` for all coefficients and right-hand sides
of an integer program `P`. -/
@[expose] def progBitSum (P : IntegerProgram) : ℕ :=
  1 + P.constraints.foldl (fun acc c => acc + c.rhs.natAbs.size + intListBitSum c.coeffs) 0

/-- Root box-radius exponent `E₀` (in unary) derived from `Matrix.nonnegIntSolutionBits`. -/
@[expose] def rootBoxExp (P : IntegerProgram) : ℕ :=
  let m := P.constraints.length
  let p := P.numVars
  let B := progBitSum P
  Matrix.nonnegIntSolutionBits m (2 * p + m) (B + 2) + 2

/-- Coordinate box inequalities `±x_r ≤ 2^E₀` for `0 ≤ r < p`. -/
@[expose] def boxInequalities (p E0 : ℕ) : List IntegerProgram.Inequality :=
  let M : ℤ := ((2 ^ E0 : ℕ) : ℤ)
  ((List.range p).map fun r =>
    IntegerProgram.Inequality.mk ((List.range p).map fun j => if j = r then (1 : ℤ) else 0) M) ++
  ((List.range p).map fun r =>
    IntegerProgram.Inequality.mk ((List.range p).map fun j => if j = r then (-1 : ℤ) else 0) M)

/-! ### Affine-subspace recursion node and accumulator -/

/-- A node in Lenstra's dimension-reduction search tree, representing the `dim`-dimensional affine
sublattice `{x0 + B *ᵥ y | y ∈ ℤ^dim} ⊆ ℤ^origDim` with integer left inverse `L_B * B = I_dim`
and unary entry-magnitude exponent bound `nodeExp`. -/
structure LenstraNode where
  /-- Ambient root variable count `p₀`. -/
  origDim : ℕ
  /-- Current sublattice dimension `d ≤ p₀`. -/
  dim : ℕ
  /-- Root constraints augmented with coordinate box inequalities `±x_r ≤ 2^boxExp`. -/
  origConstraints : List IntegerProgram.Inequality
  /-- Unary bit-length bound on original constraints (`progBitSum P`). -/
  origBitExp : ℕ
  /-- Unary box-radius exponent (`rootBoxExp P`). -/
  boxExp : ℕ
  /-- Affine base point `x0 ∈ ℤ^{p₀}`. -/
  x0 : List ℤ
  /-- Basis matrix `B` (`p₀ × d`, row-major). -/
  basisB : List (List ℤ)
  /-- Integer left-inverse matrix `L_B` (`d × p₀`, row-major) with `L_B * B = I_d`. -/
  leftInvLB : List (List ℤ)
  /-- Unary entry-magnitude exponent bound `E_k` on `x0`, `basisB`, and `leftInvLB`. -/
  nodeExp : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `LenstraNode`. -/
enc_structure encLenstraNode : LenstraNode where
  origDim : encUnary,
  dim : encUnary,
  origConstraints : (encList IntegerProgram.encInequality),
  origBitExp : encUnary,
  boxExp : encUnary,
  x0 : (encList encIntBin),
  basisB : encIntTable,
  leftInvLB : encIntTable,
  nodeExp : encUnary

/-- Accumulator for an internal Lenstra node (`dim ≥ 2`), iterating `cur` across `[kLo, kHi]`. -/
structure LenstraAcc where
  /-- Whether iteration has terminated (either solved or exhausted). -/
  done : Bool
  /-- Witness in `ℤ^{origDim}` if already found. -/
  result : Option (List ℤ)
  /-- Next hyperplane index `k` to branch on. -/
  cur : ℤ
  /-- Upper hyperplane bound `kHi`. -/
  kHi : ℤ
  /-- LLL-reduced unimodular `dim × dim` basis `U`. -/
  basisU : List (List ℤ)
  /-- Dual unimodular `dim × dim` matrix `V` (`U * Vᵀ = I`). -/
  dualV : List (List ℤ)
  /-- Unary entry-magnitude exponent bound for all children of this node. -/
  childExp : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `LenstraAcc`. -/
enc_structure encLenstraAcc : LenstraAcc where
  done : encBool,
  result : (encOption (encList encIntBin)),
  cur : encIntBin,
  kHi : encIntBin,
  basisU : encIntTable,
  dualV : encIntTable,
  childExp : encUnary

/-! ### Sublattice linear algebra, leaf solvers, and recursion scheme -/

/-- Lift a sublattice coordinate vector `y ∈ ℤ^dim` to `x0 + B *ᵥ y ∈ ℤ^{origDim}`. -/
@[expose] def liftVec (nd : LenstraNode) (y : List ℤ) : List ℤ :=
  (List.range nd.origDim).map fun r =>
    nd.x0.getD r 0 + ListMatrix.dotProduct nd.dim (nd.basisB.getD r []) y

/-- Check whether `x ∈ ℤ^{origDim}` satisfies all augmented root constraints
`nd.origConstraints`. -/
@[expose] def checkOrig (nd : LenstraNode) (x : List ℤ) : Bool :=
  IntegerProgram.check ({ numVars := nd.origDim, constraints := nd.origConstraints }, x)

/-- Substitute `x = x0 + B *ᵥ y` into `nd.origConstraints` to obtain reduced `dim`-variable
inequalities `(Bᵀ a) · y ≤ b - a · x0`. -/
@[expose] def reduceConstraints (nd : LenstraNode) : List IntegerProgram.Inequality :=
  nd.origConstraints.map fun c =>
    let coeffs' := (List.range nd.dim).map fun j =>
      ListMatrix.dotProduct nd.origDim c.coeffs
        ((List.range nd.origDim).map fun r => rowEntry nd.basisB r j)
    let rhs' := c.rhs - ListMatrix.dotProduct nd.origDim c.coeffs nd.x0
    IntegerProgram.Inequality.mk coeffs' rhs'

/-- Exact `0`-dimensional ILP leaf solver: test whether `x0` satisfies `nd.origConstraints`. -/
@[expose] def solveILP0 (nd : LenstraNode) : Option (List ℤ) :=
  if checkOrig nd nd.x0 then some nd.x0 else none

/-- Single constraint update for `1`-dimensional ILP feasibility over a bounded interval
`[st.1.2, st.2]`, preserving `-R₁ ≤ st.1.2 ≤ st.2 ≤ R₁` at every step. -/
@[expose] def solveILP1Step (st : (Bool × ℤ) × ℤ) (c : IntegerProgram.Inequality) :
    (Bool × ℤ) × ℤ :=
  if !st.1.1 then st
  else
    let a := c.coeffs.getD 0 0
    let b := c.rhs
    if a = 0 then
      if decide (0 ≤ b) then st else ((false, st.1.2), st.2)
    else if decide (0 < a) then
      let q := intDivPos b a.natAbs
      if decide (q < st.1.2) then ((false, st.1.2), st.2)
      else if decide (q < st.2) then ((true, st.1.2), q)
      else st
    else
      let q := -intDivPos b a.natAbs
      if decide (st.2 < q) then ((false, st.1.2), st.2)
      else if decide (st.1.2 < q) then ((true, q), st.2)
      else st

/-- Outer radius exponent for `1`-dimensional integer solutions. -/
@[expose] def expR1 (nd : LenstraNode) : ℕ :=
  nd.origDim + 2 * nd.nodeExp + nd.boxExp + 4

/-- Exact `1`-dimensional ILP leaf solver over the reduced constraints of `nd`. -/
@[expose] def solveILP1 (nd : LenstraNode) : Option (List ℤ) :=
  let R1 : ℤ := ((2 ^ expR1 nd : ℕ) : ℤ)
  let init : (Bool × ℤ) × ℤ := ((true, -R1), R1)
  let final := (reduceConstraints nd).foldl solveILP1Step init
  if final.1.1 then some (liftVec nd [final.1.2]) else none

/-- Construct the `EllipsoidInput` for an internal Lenstra node (`dim ≥ 2`). -/
@[expose] def ellipsoidInputOfNode (nd : LenstraNode) : EllipsoidInput :=
  { dim := nd.dim
    constraints := reduceConstraints nd
    expR := 2 * nd.origDim + 2 * nd.nodeExp + nd.boxExp + 4
    expMin := 2 * nd.origDim + nd.nodeExp + nd.origBitExp + 2 }

/-- Construct the `(dim - 1)`-dimensional child node corresponding to hyperplane
`v_{dim-1} · y = acc.cur`. -/
@[expose] def makeChild (nd : LenstraNode) (acc : LenstraAcc) : LenstraNode :=
  let d := nd.dim
  let d' := d - 1
  let shiftY : List ℤ := (List.range d).map fun c => acc.cur * rowEntry acc.basisU d' c
  let x0' := liftVec nd shiftY
  let B' := tabulateTable nd.origDim d' fun r j =>
    ListMatrix.dotProduct d (nd.basisB.getD r []) (acc.basisU.getD j [])
  let LB' := tabulateTable d' nd.origDim fun j r =>
    ListMatrix.dotProduct d (acc.dualV.getD j [])
      ((List.range d).map fun c => rowEntry nd.leftInvLB c r)
  { origDim := nd.origDim
    dim := d'
    origConstraints := nd.origConstraints
    origBitExp := nd.origBitExp
    boxExp := nd.boxExp
    x0 := x0'
    basisB := B'
    leftInvLB := LB'
    nodeExp := acc.childExp }

/-- Explicit-stack recursion scheme for Lenstra's fixed-dimension ILP algorithm. -/
@[expose] def lenstraScheme : Scheme LenstraNode LenstraAcc (Option (List ℤ)) where
  isLeaf nd := decide (nd.dim ≤ 1)
  leaf nd := if nd.dim = 0 then solveILP0 nd else solveILP1 nd
  start nd :=
    let inp := ellipsoidInputOfNode nd
    match shallowCutEllipsoid inp with
    | none => LenstraAcc.mk true none 1 0 [] [] 0
    | some Qc =>
      let S := 2 ^ ellipsoidPrec inp
      let out := latticeReduceAndRound (LatticeInput.mk nd.dim S Qc.1 Qc.2)
      let xCand := liftVec nd out.candidate
      if checkOrig nd xCand then
        LenstraAcc.mk true (some xCand) 1 0 [] [] 0
      else
        let B_Q := ellipsoidBoundExp inp
        let cExp := nd.nodeExp + 2 * latticeEntryExp nd.dim B_Q B_Q + nd.dim + 2
        LenstraAcc.mk false none out.kLo out.kHi out.basisU out.dualV cExp
  next nd acc :=
    if acc.done || decide (acc.kHi < acc.cur) then none
    else some (makeChild nd acc)
  absorb _ acc y :=
    match y with
    | some x => { acc with done := true, result := some x }
    | none => { acc with cur := acc.cur + 1 }
  finish _ acc := acc.result

/-- Single step computing the recursion-tree node count upper bound `lenstraTreeBound`. -/
@[expose] def lenstraTreeBoundStep (st : ℕ × ℕ) : ℕ × ℕ :=
  let d := st.1 + 1
  if decide (d ≤ 1) then (d, 1)
  else (d, 1 + (4 * d * 2 ^ d + 2) * st.2)

/-- Upper bound on the number of nodes in Lenstra's recursion tree in dimension `p`. -/
@[expose] def lenstraTreeBound (p : ℕ) : ℕ :=
  (lenstraTreeBoundStep^[p] (0, 1)).2

/-- Root `LenstraNode` for an `IntegerProgram` `P`. -/
@[expose] def lenstraRoot (P : IntegerProgram) : LenstraNode :=
  let p := P.numVars
  let B := progBitSum P
  let E0 := rootBoxExp P
  let cs := P.constraints ++ boxInequalities p E0
  let idM := identityIntTable p
  { origDim := p
    dim := p
    origConstraints := cs
    origBitExp := B
    boxExp := E0
    x0 := List.replicate p 0
    basisB := idM
    leftInvLB := idM
    nodeExp := 1 }

/-- Step-count fuel `2 * lenstraTreeBound P.numVars` for the stack machine on `P`. -/
@[expose] def lenstraFuel (P : IntegerProgram) : ℕ :=
  2 * lenstraTreeBound P.numVars

/-- Constructive FPT integer linear programming solver (Lenstra 1983). -/
@[expose] def lenstraSolve (P : IntegerProgram) : Option (List ℤ) :=
  (lenstraScheme.run lenstraFuel lenstraRoot P).join

/-! ### Structure constructor and projection polynomial-time helpers -/

private theorem poly_ip_numVars :
    ComputableInPolyTime IntegerProgram.numVars IntegerProgram.enc encUnary :=
  (fst encUnary (encList IntegerProgram.encInequality)).comp
    (ComputableInPolyTime.of_eq (f := fun P : IntegerProgram => (P.numVars, P.constraints))
      fun P => (IntegerProgram.enc_apply P).symm)

private theorem poly_ip_constraints :
    ComputableInPolyTime IntegerProgram.constraints IntegerProgram.enc
      (encList IntegerProgram.encInequality) :=
  (snd encUnary (encList IntegerProgram.encInequality)).comp
    (ComputableInPolyTime.of_eq (f := fun P : IntegerProgram => (P.numVars, P.constraints))
      fun P => (IntegerProgram.enc_apply P).symm)

private theorem poly_ip_mk :
    ComputableInPolyTime
      (fun t : ℕ × List IntegerProgram.Inequality => IntegerProgram.mk t.1 t.2)
      (encPair encUnary (encList IntegerProgram.encInequality)) IntegerProgram.enc :=
  ComputableInPolyTime.of_eq fun t => (IntegerProgram.enc_apply (IntegerProgram.mk t.1 t.2)).symm

private theorem poly_ineq_coeffs :
    ComputableInPolyTime IntegerProgram.Inequality.coeffs IntegerProgram.encInequality
      (encList encIntBin) :=
  (fst (encList encIntBin) encIntBin).comp
    (ComputableInPolyTime.of_eq (f := fun c : IntegerProgram.Inequality => (c.coeffs, c.rhs))
      fun c => (IntegerProgram.encInequality_apply c).symm)

private theorem poly_ineq_rhs :
    ComputableInPolyTime IntegerProgram.Inequality.rhs IntegerProgram.encInequality encIntBin :=
  (snd (encList encIntBin) encIntBin).comp
    (ComputableInPolyTime.of_eq (f := fun c : IntegerProgram.Inequality => (c.coeffs, c.rhs))
      fun c => (IntegerProgram.encInequality_apply c).symm)

private theorem poly_ineq_mk :
    ComputableInPolyTime (fun t : List ℤ × ℤ => IntegerProgram.Inequality.mk t.1 t.2)
      (encPair (encList encIntBin) encIntBin) IntegerProgram.encInequality :=
  ComputableInPolyTime.of_eq fun t =>
    (IntegerProgram.encInequality_apply (IntegerProgram.Inequality.mk t.1 t.2)).symm

private theorem poly_ellipInp_mk :
    ComputableInPolyTime
      (fun t : (ℕ × List IntegerProgram.Inequality) × (ℕ × ℕ) =>
        EllipsoidInput.mk t.1.1 t.1.2 t.2.1 t.2.2)
      (encPair (encPair encUnary (encList IntegerProgram.encInequality))
        (encPair encUnary encUnary))
      encEllipsoidInput := by fun_prop

private theorem poly_latInp_mk :
    ComputableInPolyTime
      (fun t : (ℕ × ℕ) × (List (List ℤ) × List ℤ) => LatticeInput.mk t.1.1 t.1.2 t.2.1 t.2.2)
      (encPair (encPair encUnary encNat) (encPair encIntTable (encList encIntBin)))
      encLatticeInput := by fun_prop

private theorem poly_latOut_cand :
    ComputableInPolyTime LatticeOutput.candidate encLatticeOutput (encList encIntBin) := by
  fun_prop
private theorem poly_latOut_basisU :
    ComputableInPolyTime LatticeOutput.basisU encLatticeOutput encIntTable := by fun_prop
private theorem poly_latOut_dualV :
    ComputableInPolyTime LatticeOutput.dualV encLatticeOutput encIntTable := by fun_prop
private theorem poly_latOut_kLo :
    ComputableInPolyTime LatticeOutput.kLo encLatticeOutput encIntBin := by fun_prop
private theorem poly_latOut_kHi :
    ComputableInPolyTime LatticeOutput.kHi encLatticeOutput encIntBin := by fun_prop

private theorem poly_node_origDim :
    ComputableInPolyTime LenstraNode.origDim encLenstraNode encUnary := by fun_prop
private theorem poly_node_dim :
    ComputableInPolyTime LenstraNode.dim encLenstraNode encUnary := by fun_prop
private theorem poly_node_origConstraints :
    ComputableInPolyTime LenstraNode.origConstraints encLenstraNode
      (encList IntegerProgram.encInequality) := by fun_prop
private theorem poly_node_origBitExp :
    ComputableInPolyTime LenstraNode.origBitExp encLenstraNode encUnary := by fun_prop
private theorem poly_node_boxExp :
    ComputableInPolyTime LenstraNode.boxExp encLenstraNode encUnary := by fun_prop
private theorem poly_node_x0 :
    ComputableInPolyTime LenstraNode.x0 encLenstraNode (encList encIntBin) := by fun_prop
private theorem poly_node_basisB :
    ComputableInPolyTime LenstraNode.basisB encLenstraNode encIntTable := by fun_prop
private theorem poly_node_leftInvLB :
    ComputableInPolyTime LenstraNode.leftInvLB encLenstraNode encIntTable := by fun_prop
private theorem poly_node_nodeExp :
    ComputableInPolyTime LenstraNode.nodeExp encLenstraNode encUnary := by fun_prop

private theorem poly_node_mk :
    ComputableInPolyTime
      (fun t : ((ℕ × ℕ) × (List IntegerProgram.Inequality × (ℕ × ℕ))) ×
          ((List ℤ × List (List ℤ)) × (List (List ℤ) × ℕ)) =>
        LenstraNode.mk t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2.1 t.1.2.2.2
          t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2)
      (encPair
        (encPair (encPair encUnary encUnary)
          (encPair (encList IntegerProgram.encInequality) (encPair encUnary encUnary)))
        (encPair (encPair (encList encIntBin) encIntTable) (encPair encIntTable encUnary)))
      encLenstraNode := by fun_prop

private theorem poly_acc_done :
    ComputableInPolyTime LenstraAcc.done encLenstraAcc encBool := by fun_prop
private theorem poly_acc_result :
    ComputableInPolyTime LenstraAcc.result encLenstraAcc (encOption (encList encIntBin)) := by
  fun_prop
private theorem poly_acc_cur :
    ComputableInPolyTime LenstraAcc.cur encLenstraAcc encIntBin := by fun_prop
private theorem poly_acc_kHi :
    ComputableInPolyTime LenstraAcc.kHi encLenstraAcc encIntBin := by fun_prop
private theorem poly_acc_basisU :
    ComputableInPolyTime LenstraAcc.basisU encLenstraAcc encIntTable := by fun_prop
private theorem poly_acc_dualV :
    ComputableInPolyTime LenstraAcc.dualV encLenstraAcc encIntTable := by fun_prop
private theorem poly_acc_childExp :
    ComputableInPolyTime LenstraAcc.childExp encLenstraAcc encUnary := by fun_prop

private theorem poly_acc_mk :
    ComputableInPolyTime
      (fun t : ((Bool × Option (List ℤ)) × (ℤ × ℤ)) ×
          ((List (List ℤ) × List (List ℤ)) × ℕ) =>
        LenstraAcc.mk t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 t.2.1.1 t.2.1.2 t.2.2)
      (encPair
        (encPair (encPair encBool (encOption (encList encIntBin))) (encPair encIntBin encIntBin))
        (encPair (encPair encIntTable encIntTable) encUnary))
      encLenstraAcc := by fun_prop

/-! ### Polynomial-time certificates for preprocessing, fuel, leaves, and scheme steps -/

section PolyTimeLenstra

attribute [local irreducible] encNat encIntBin encUnary encBool
  IntegerProgram.enc IntegerProgram.encInequality encEllipsoidInput
  encLatticeInput encLatticeOutput encLenstraNode encLenstraAcc
  shallowCutEllipsoid latticeReduceAndRound

theorem computableInPolyTime_intListBitSum :
    ComputableInPolyTime intListBitSum (encList encIntBin) encUnary := by
  unfold intListBitSum
  have hstep : ComputableInPolyTime (fun p : (Bool × ℕ) × ℤ => p.1.2 + p.2.natAbs.size)
      (encPair (encPair encBool encUnary) encIntBin) encUnary :=
    unary_add' ((snd encBool encUnary).comp (fst _ _))
      (binary_size.comp (intBin_natAbs.comp (snd _ _)))
  refine foldlWith_of_bounded_growth (par := fun _ => false)
    (step := fun _ a z => a + z.natAbs.size)
    (const false) id' (const 0) hstep
    (growth := fun l => (encList encIntBin l).length + 1) (by growth_poly) ?_
  intro l acc z hz
  have hlen : (encIntBin z).length ≤ (encList encIntBin l).length :=
    length_le_encList_of_mem encIntBin hz
  rw [length_encIntBin] at hlen
  simp only [encUnary_apply, List.length_replicate]
  omega

theorem computableInPolyTime_progBitSum :
    ComputableInPolyTime progBitSum IntegerProgram.enc encUnary := by
  unfold progBitSum
  have hstep : ComputableInPolyTime
      (fun p : (Bool × ℕ) × IntegerProgram.Inequality =>
        p.1.2 + p.2.rhs.natAbs.size + intListBitSum p.2.coeffs)
      (encPair (encPair encBool encUnary) IntegerProgram.encInequality) encUnary := by
    have hacc := (snd encBool encUnary).comp (fst (encPair encBool encUnary)
      IntegerProgram.encInequality)
    have hc := snd (encPair encBool encUnary) IntegerProgram.encInequality
    exact unary_add'
      (unary_add' hacc (binary_size.comp (intBin_natAbs.comp (poly_ineq_rhs.comp hc))))
      (computableInPolyTime_intListBitSum.comp (poly_ineq_coeffs.comp hc))
  have hfold : ComputableInPolyTime
      (fun P : IntegerProgram =>
        P.constraints.foldl (fun acc c => acc + c.rhs.natAbs.size + intListBitSum c.coeffs) 0)
      IntegerProgram.enc encUnary := by
    refine foldlWith_of_bounded_growth (par := fun _ => false)
      (step := fun _ a c => a + c.rhs.natAbs.size + intListBitSum c.coeffs)
      (const false) poly_ip_constraints (const 0) hstep
      (growth := fun P => (IntegerProgram.enc P).length + 1) (by growth_poly) ?_
    intro P acc c hc
    have hclen : (IntegerProgram.encInequality c).length ≤ (IntegerProgram.enc P).length :=
      (length_le_encList_of_mem IntegerProgram.encInequality hc).trans
        (IntegerProgram.enc_constraints_length_le P)
    have hrhs : c.rhs.natAbs.size ≤ (IntegerProgram.encInequality c).length := by
      have h := IntegerProgram.encInequality_rhs_length_le c
      rw [length_encIntBin] at h; omega
    have hsum : intListBitSum c.coeffs ≤ (encList encIntBin c.coeffs).length := by
      unfold intListBitSum
      suffices ∀ (a : ℕ) (xs : List ℤ),
          xs.foldl (fun acc z => acc + z.natAbs.size) a ≤ a + (encList encIntBin xs).length by
        simpa using this 0 c.coeffs
      intro a xs
      induction xs generalizing a with
      | nil => simp
      | cons z zs ih =>
        rw [List.foldl_cons, encList_cons, List.length_append, length_frame, length_encIntBin]
        have := ih (a + z.natAbs.size)
        omega
    have hcoeffs : (encList encIntBin c.coeffs).length ≤ (IntegerProgram.encInequality c).length :=
      IntegerProgram.encInequality_coeffs_length_le c
    have hsum2 : c.rhs.natAbs.size + intListBitSum c.coeffs ≤ (IntegerProgram.enc P).length := by
      have hpair : (encList encIntBin c.coeffs).length + (encIntBin c.rhs).length ≤
          (IntegerProgram.encInequality c).length := by
        rw [IntegerProgram.encInequality_apply, length_encPair]; dsimp only; omega
      rw [length_encIntBin] at hpair
      omega
    simp only [encUnary_apply, List.length_replicate]
    omega
  exact unary_add' (const 1) hfold

theorem computableInPolyTime_rootBoxExp :
    ComputableInPolyTime rootBoxExp IntegerProgram.enc encUnary := by
  unfold rootBoxExp Matrix.nonnegIntSolutionBits
  have hm : ComputableInPolyTime (fun P : IntegerProgram => P.constraints.length)
      IntegerProgram.enc encUnary :=
    (length_list IntegerProgram.encInequality).comp poly_ip_constraints
  have hp : ComputableInPolyTime IntegerProgram.numVars IntegerProgram.enc encUnary :=
    poly_ip_numVars
  have hB : ComputableInPolyTime progBitSum IntegerProgram.enc encUnary :=
    computableInPolyTime_progBitSum
  have hn := unary_add' (unary_mul' (const 2) hp) hm
  have hB2 := unary_add' hB (const 2)
  have hk := unary_add' (unary_add' (unary_mul' hn hn) (const 2))
    (unary_mul' hn (unary_add' (unary_add' hm
      (unary_mul' (const 2) (unary_add' (unary_add' hn hB2) (const 1)))) (const 3)))
  have hres := unary_add' (unary_add' (unary_add' hk (unary_mul' hn hn)) (const 2))
    (unary_mul' hn (unary_add' (unary_add' hm
      (unary_mul' (const 2) (unary_add' (unary_add' (unary_add'
        (unary_mul' (const 2) hB2) hn) hk) (const 1)))) (const 3)))
  exact unary_add' hres (const 2)

private theorem computableInPolyTime_boxInequalities :
    ComputableInPolyTime (fun t : ℕ × ℕ => boxInequalities t.1 t.2)
      (encPair encUnary encUnary) (encList IntegerProgram.encInequality) := by
  unfold boxInequalities
  set E := encPair encUnary encUnary
  have hp : ComputableInPolyTime (fun t : ℕ × ℕ => t.1) E encUnary := fst _ _
  have hE0 : ComputableInPolyTime (fun t : ℕ × ℕ => t.2) E encUnary := snd _ _
  have hM : ComputableInPolyTime (fun t : ℕ × ℕ => ((2 ^ t.2 : ℕ) : ℤ)) E encIntBin :=
    intBin_natCast.comp (binary_two_pow.comp hE0)
  have hmk : ∀ (s : ℤ), ComputableInPolyTime
      (fun t : ℕ × ℕ => (List.range t.1).map fun r =>
        IntegerProgram.Inequality.mk ((List.range t.1).map fun j => if j = r then s else 0)
          ((2 ^ t.2 : ℕ) : ℤ)) E (encList IntegerProgram.encInequality) := fun s => by
    refine mapWithInput (range.comp hp) ?_
    set E1 := encPair E encUnary
    have hcoeffs : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => (List.range q.1.1).map fun j => if j = q.2 then s else 0)
        E1 (encList encIntBin) := by
      refine mapWithInput (range.comp (hp.comp (fst E encUnary))) ?_
      have heq : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ => decide (r.2 = r.1.2))
          (encPair E1 encUnary) encBool :=
        (unary_beq (snd E1 encUnary) ((snd E encUnary).comp (fst E1 encUnary))).of_enc_eq
          fun _ => by congr 1
      exact (ite' heq (const s) (const (0 : ℤ))).of_enc_eq fun r => by
        congr 1; by_cases h : r.2 = r.1.2 <;> simp [h]
    exact poly_ineq_mk.comp (hcoeffs.prod (hM.comp (fst E encUnary)))
  exact (listAppend IntegerProgram.encInequality).comp ((hmk 1).prod (hmk (-1)))

private theorem poly_identityIntTable :
    ComputableInPolyTime identityIntTable encUnary encIntTable := by
  change ComputableInPolyTime (fun p => identityIntTable p) encUnary encIntTable
  simp_rw [identityIntTable_eq]
  refine computableInPolyTime_tabulateTable id' id' ?_
  have heq : ComputableInPolyTime (fun q : TableIndex ℕ => decide (q.row = q.col))
      (encPair (encPair encUnary encUnary) encUnary) encBool :=
    (unary_beq ((snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary))
      (snd (encPair encUnary encUnary) encUnary)).of_enc_eq fun _ => by congr 1
  exact (ite' heq (const (1 : ℤ)) (const (0 : ℤ))).of_enc_eq fun q => by
    congr 1; by_cases h : q.row = q.col <;> simp [h]

theorem computableInPolyTime_lenstraRoot :
    ComputableInPolyTime lenstraRoot IntegerProgram.enc encLenstraNode := by
  unfold lenstraRoot
  have hp := poly_ip_numVars
  have hB := computableInPolyTime_progBitSum
  have hE0 := computableInPolyTime_rootBoxExp
  have hcs := (listAppend IntegerProgram.encInequality).comp (poly_ip_constraints.prod
    (computableInPolyTime_boxInequalities.comp (hp.prod hE0)))
  have hid := poly_identityIntTable.comp hp
  have hx0 : ComputableInPolyTime (fun P : IntegerProgram => List.replicate P.numVars (0 : ℤ))
      IntegerProgram.enc (encList encIntBin) :=
    (mapWithInput (f := fun _ _ => (0 : ℤ)) (range.comp hp) (const (0 : ℤ))).of_enc_eq
      fun P => by congr 1; apply List.ext_getElem <;> simp
  exact poly_node_mk.comp (((hp.prod hp).prod (hcs.prod (hB.prod hE0))).prod
    ((hx0.prod hid).prod (hid.prod (const 1))))

theorem computableInPolyTime_lenstraTreeBound :
    ComputableInPolyTime lenstraTreeBound encUnary encNat := by
  unfold lenstraTreeBound
  have hstep : ComputableInPolyTime
      (fun q : Bool × (ℕ × ℕ) => lenstraTreeBoundStep q.2)
      (encPair encBool (encPair encUnary encNat)) (encPair encUnary encNat) := by
    unfold lenstraTreeBoundStep
    set E := encPair encBool (encPair encUnary encNat)
    have hst : ComputableInPolyTime (fun q : Bool × (ℕ × ℕ) => q.2) E (encPair encUnary encNat) :=
      snd _ _
    have hd : ComputableInPolyTime (fun q : Bool × (ℕ × ℕ) => q.2.1 + 1) E encUnary :=
      unary_add' ((fst encUnary encNat).comp hst) (const 1)
    have hv : ComputableInPolyTime (fun q : Bool × (ℕ × ℕ) => q.2.2) E encNat :=
      (snd encUnary encNat).comp hst
    have hle1 : ComputableInPolyTime (fun q : Bool × (ℕ × ℕ) => decide (q.2.1 + 1 ≤ 1)) E encBool :=
      (bool_not.comp (unary_lt' (const 1) hd)).of_enc_eq fun q => by
        congr 1; dsimp only [Function.comp_apply]
        by_cases h : q.2.1 + 1 ≤ 1 <;> simp [h] <;> omega
    have hval : ComputableInPolyTime
        (fun q : Bool × (ℕ × ℕ) => 1 + (4 * (q.2.1 + 1) * 2 ^ (q.2.1 + 1) + 2) * q.2.2) E encNat :=
      binary_add' (const 1) (binary_mul.comp
        ((binary_add' (binary_mul.comp ((binary_mul.comp ((const 4).prod
          (unary_to_binary.comp hd))).prod (binary_two_pow.comp hd))) (const 2)).prod hv))
    exact (ite' hle1 (hd.prod (const 1)) (hd.prod hval)).of_enc_eq fun _ => rfl
  have hloop := iterateWith_spec (encIn := encUnary) (encState := encPair encUnary encNat)
    (encPar := encBool) (par := fun _ => false) (count := fun p => p) (init := fun _ => (0, 1))
    (step := fun _ st => lenstraTreeBoundStep st)
    (const false) id' (const (0, 1)) hstep
    (fun _ i st => st.1 = i ∧ st.2 ≤ 2 ^ (i * (i + 6)))
    (fun _ => ⟨rfl, by simp⟩)
    (fun _ i st _ ⟨h1, h2⟩ => by
      unfold lenstraTreeBoundStep; dsimp only
      split_ifs with hd
      · exact ⟨by omega, Nat.one_le_two_pow⟩
      · refine ⟨by omega, ?_⟩
        have hfac : 4 * (st.1 + 1) * 2 ^ (st.1 + 1) + 2 ≤ 2 ^ (2 * st.1 + 6) := by
          have hd2 : st.1 + 1 ≤ 2 ^ (st.1 + 1) := Nat.lt_two_pow_self.le
          have hmul : 4 * (st.1 + 1) * 2 ^ (st.1 + 1) ≤ 4 * 2 ^ (st.1 + 1) * 2 ^ (st.1 + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hd2)
          have hpow4 : 4 * 2 ^ (st.1 + 1) * 2 ^ (st.1 + 1) = 2 ^ (2 * st.1 + 4) := by
            rw [show 4 = 2 ^ 2 by norm_num, mul_assoc, ← pow_add, ← pow_add]
            congr 1; omega
          have h46 : 2 ^ (2 * st.1 + 6) = 4 * 2 ^ (2 * st.1 + 4) := by
            rw [show 2 * st.1 + 6 = (2 * st.1 + 4) + 2 by omega, pow_add]; ring
          have hpos : 1 ≤ 2 ^ (2 * st.1 + 4) := Nat.one_le_two_pow
          omega
        have h1le : 1 ≤ 2 ^ (2 * st.1 + 6) * 2 ^ (i * (i + 6)) :=
          Nat.mul_pos Nat.one_le_two_pow Nat.one_le_two_pow
        have hmul2 : (4 * (st.1 + 1) * 2 ^ (st.1 + 1) + 2) * st.2 ≤
            2 ^ (2 * st.1 + 6) * 2 ^ (i * (i + 6)) := Nat.mul_le_mul hfac h2
        have hpow_tot : 2 * (2 ^ (2 * st.1 + 6) * 2 ^ (i * (i + 6))) ≤
            2 ^ ((i + 1) * (i + 1 + 6)) := by
          rw [← pow_add, ← pow_succ']
          apply Nat.pow_le_pow_right (by omega)
          subst h1
          have : (st.1 + 1) * (st.1 + 1 + 6) = st.1 * (st.1 + 6) + (2 * st.1 + 7) := by ring
          omega
        omega)
    (size := fun p => 2 * (p + p * (p + 6) + 2) + 4)
    (by
      have hp_p : PolyBounded (fun p : ℕ => (encUnary p).length) id := id'.polyBounded
      growth_poly)
    (fun p i st hi ⟨h1, h2⟩ => by
      have hsz : (encNat st.2).length ≤ p * (p + 6) + 1 := by
        rw [length_encNat_eq_size]
        have hmul_le : i * (i + 6) ≤ p * (p + 6) :=
          Nat.mul_le_mul hi (Nat.add_le_add_right hi 6)
        have hle := Nat.size_le_size (h2.trans (Nat.pow_le_pow_right (by omega) hmul_le))
        rw [Nat.size_pow] at hle; omega
      rw [length_encPair, encUnary_apply, List.length_replicate]
      omega)
  exact (snd encUnary encNat).comp hloop.1

theorem computableInPolyTime_lenstraFuel :
    ComputableInPolyTime lenstraFuel IntegerProgram.enc encNat := by
  unfold lenstraFuel
  exact binary_mul.comp ((const 2).prod
    (computableInPolyTime_lenstraTreeBound.comp poly_ip_numVars))

private theorem computableInPolyTime_liftVec :
    ComputableInPolyTime (fun t : LenstraNode × List ℤ => liftVec t.1 t.2)
      (encPair encLenstraNode (encList encIntBin)) (encList encIntBin) := by
  unfold liftVec
  set E := encPair encLenstraNode (encList encIntBin)
  have hnd : ComputableInPolyTime (fun t : LenstraNode × List ℤ => t.1) E encLenstraNode := fst _ _
  have hy : ComputableInPolyTime (fun t : LenstraNode × List ℤ => t.2) E (encList encIntBin) :=
    snd _ _
  refine mapWithInput (range.comp (poly_node_origDim.comp hnd)) ?_
  have hnd1 := hnd.comp (fst E encUnary)
  have hy1 := hy.comp (fst E encUnary)
  have hr1 := snd E encUnary
  have hx0r := listGetDWithInput (poly_node_x0.comp hnd1) hr1 0
  have hBr := listGetDWithInput (poly_node_basisB.comp hnd1) hr1 []
  exact intBin_add' hx0r
    (listDotProduct.comp ((poly_node_dim.comp hnd1).prod (hBr.prod hy1)))

private theorem computableInPolyTime_checkOrig :
    ComputableInPolyTime (fun t : LenstraNode × List ℤ => checkOrig t.1 t.2)
      (encPair encLenstraNode (encList encIntBin)) encBool := by
  unfold checkOrig
  have hnd : ComputableInPolyTime (fun t : LenstraNode × List ℤ => t.1)
      (encPair encLenstraNode (encList encIntBin)) encLenstraNode := fst _ _
  have hx : ComputableInPolyTime (fun t : LenstraNode × List ℤ => t.2)
      (encPair encLenstraNode (encList encIntBin)) (encList encIntBin) := snd _ _
  have hP := poly_ip_mk.comp ((poly_node_origDim.comp hnd).prod
    (poly_node_origConstraints.comp hnd))
  exact IntegerProgram.computableInPolyTime_check.comp (hP.prod hx)

private theorem computableInPolyTime_reduceConstraints :
    ComputableInPolyTime reduceConstraints encLenstraNode
      (encList IntegerProgram.encInequality) := by
  unfold reduceConstraints
  refine mapWithInput poly_node_origConstraints ?_
  set E1 := encPair encLenstraNode IntegerProgram.encInequality
  have hnd : ComputableInPolyTime (fun q : LenstraNode × IntegerProgram.Inequality => q.1)
      E1 encLenstraNode := fst _ _
  have hc : ComputableInPolyTime
      (fun q : LenstraNode × IntegerProgram.Inequality => q.2) E1 IntegerProgram.encInequality :=
    snd _ _
  have hcoeffs : ComputableInPolyTime
      (fun q : LenstraNode × IntegerProgram.Inequality =>
        (List.range q.1.dim).map fun j =>
          ListMatrix.dotProduct q.1.origDim q.2.coeffs
            ((List.range q.1.origDim).map fun r => rowEntry q.1.basisB r j))
      E1 (encList encIntBin) := by
    refine mapWithInput (range.comp (poly_node_dim.comp hnd)) ?_
    set E2 := encPair E1 encUnary
    have hnd2 := hnd.comp (fst E1 encUnary)
    have hc2 := hc.comp (fst E1 encUnary)
    have hj2 := snd E1 encUnary
    have hcol : ComputableInPolyTime
        (fun s : (LenstraNode × IntegerProgram.Inequality) × ℕ =>
          (List.range s.1.1.origDim).map fun r => rowEntry s.1.1.basisB r s.2)
        E2 (encList encIntBin) := by
      refine mapWithInput (range.comp (poly_node_origDim.comp hnd2)) ?_
      exact computableInPolyTime_rowEntry
        ((poly_node_basisB.comp hnd2).comp (fst E2 encUnary))
        (snd E2 encUnary) (hj2.comp (fst E2 encUnary))
    exact listDotProduct.comp ((poly_node_origDim.comp hnd2).prod
      ((poly_ineq_coeffs.comp hc2).prod hcol))
  have hrhs : ComputableInPolyTime
      (fun q : LenstraNode × IntegerProgram.Inequality =>
        q.2.rhs - ListMatrix.dotProduct q.1.origDim q.2.coeffs q.1.x0) E1 encIntBin :=
    intBin_sub' (poly_ineq_rhs.comp hc)
      (listDotProduct.comp ((poly_node_origDim.comp hnd).prod
        ((poly_ineq_coeffs.comp hc).prod (poly_node_x0.comp hnd))))
  exact poly_ineq_mk.comp (hcoeffs.prod hrhs)

private theorem computableInPolyTime_solveILP0 :
    ComputableInPolyTime solveILP0 encLenstraNode (encOption (encList encIntBin)) := by
  unfold solveILP0
  exact (ite' (computableInPolyTime_checkOrig.comp (id'.prod poly_node_x0))
    ((optionSome (encList encIntBin)).comp poly_node_x0) (const none)).of_enc_eq fun _ => by
      congr 1

private theorem computableInPolyTime_solveILP1Step :
    ComputableInPolyTime
      (fun p : (Bool × ((Bool × ℤ) × ℤ)) × IntegerProgram.Inequality =>
        solveILP1Step p.1.2 p.2)
      (encPair (encPair encBool (encPair (encPair encBool encIntBin) encIntBin))
        IntegerProgram.encInequality)
      (encPair (encPair encBool encIntBin) encIntBin) := by
  unfold solveILP1Step
  set ES := encPair (encPair encBool encIntBin) encIntBin
  set E := encPair (encPair encBool ES) IntegerProgram.encInequality
  let In := (Bool × ((Bool × ℤ) × ℤ)) × IntegerProgram.Inequality
  have hst : ComputableInPolyTime (fun p : In => p.1.2) E ES :=
    (snd encBool ES).comp (fst _ _)
  have hok : ComputableInPolyTime (fun p : In => p.1.2.1.1) E encBool :=
    (fst encBool encIntBin).comp ((fst _ _).comp hst)
  have hlo : ComputableInPolyTime (fun p : In => p.1.2.1.2) E encIntBin :=
    (snd encBool encIntBin).comp ((fst _ _).comp hst)
  have hhi : ComputableInPolyTime (fun p : In => p.1.2.2) E encIntBin :=
    (snd _ _).comp hst
  have hc : ComputableInPolyTime (fun p : In => p.2) E IntegerProgram.encInequality := snd _ _
  have ha : ComputableInPolyTime (fun p : In => p.2.coeffs.getD 0 0) E encIntBin :=
    listGetDWithInput (poly_ineq_coeffs.comp hc) (const 0) 0
  have hb : ComputableInPolyTime (fun p : In => p.2.rhs) E encIntBin := poly_ineq_rhs.comp hc
  have hfalse : ComputableInPolyTime (fun p : In => ((false, p.1.2.1.2), p.1.2.2)) E ES :=
    ((const false).prod hlo).prod hhi
  have hq : ComputableInPolyTime (fun p : In => intDivPos p.2.rhs (p.2.coeffs.getD 0 0).natAbs)
      E encIntBin := computableInPolyTime_intDivPos.comp (hb.prod (intBin_natAbs.comp ha))
  have hnq : ComputableInPolyTime (fun p : In => -intDivPos p.2.rhs (p.2.coeffs.getD 0 0).natAbs)
      E encIntBin := intBin_neg.comp hq
  have ha0 : ComputableInPolyTime (fun p : In => decide (p.2.coeffs.getD 0 0 = 0)) E encBool :=
    (intBin_isZero.comp ha).of_enc_eq fun _ => by congr 1
  have hb0 : ComputableInPolyTime (fun p : In => decide ((0 : ℤ) ≤ p.2.rhs)) E encBool :=
    intBin_le' (const 0) hb
  have hapos : ComputableInPolyTime (fun p : In => decide ((0 : ℤ) < p.2.coeffs.getD 0 0))
      E encBool := intBin_lt' (const 0) ha
  have hqlo : ComputableInPolyTime (fun p : In => decide (intDivPos p.2.rhs
      (p.2.coeffs.getD 0 0).natAbs < p.1.2.1.2)) E encBool := intBin_lt' hq hlo
  have hqhi : ComputableInPolyTime (fun p : In => decide (intDivPos p.2.rhs
      (p.2.coeffs.getD 0 0).natAbs < p.1.2.2)) E encBool := intBin_lt' hq hhi
  have hhinq : ComputableInPolyTime (fun p : In => decide (p.1.2.2 <
      -intDivPos p.2.rhs (p.2.coeffs.getD 0 0).natAbs)) E encBool := intBin_lt' hhi hnq
  have hlonq : ComputableInPolyTime (fun p : In => decide (p.1.2.1.2 <
      -intDivPos p.2.rhs (p.2.coeffs.getD 0 0).natAbs)) E encBool := intBin_lt' hlo hnq
  have hupdHi : ComputableInPolyTime
      (fun p : In => ((true, p.1.2.1.2), intDivPos p.2.rhs (p.2.coeffs.getD 0 0).natAbs)) E ES :=
    ((const (encOut := encBool) true).prod hlo).prod hq
  have hupdLo : ComputableInPolyTime
      (fun p : In => ((true, -intDivPos p.2.rhs (p.2.coeffs.getD 0 0).natAbs), p.1.2.2)) E ES :=
    ((const (encOut := encBool) true).prod hnq).prod hhi
  have hbrPos := ite' hqlo hfalse (ite' hqhi hupdHi hst)
  have hbrNeg := ite' hhinq hfalse (ite' hlonq hupdLo hst)
  have hbr0 := ite' hb0 hst hfalse
  exact (ite' (bool_not.comp hok) hst (ite' ha0 hbr0 (ite' hapos hbrPos hbrNeg))).of_enc_eq
    fun p => by
      congr 1; dsimp only [Function.comp_apply]
      by_cases h1 : (!p.1.2.1.1) = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        simp

private theorem computableInPolyTime_expR1 :
    ComputableInPolyTime expR1 encLenstraNode encUnary := by
  unfold expR1
  exact unary_add' (unary_add' (unary_add' poly_node_origDim
    (unary_mul' (const 2) poly_node_nodeExp)) poly_node_boxExp) (const 4)

private theorem computableInPolyTime_solveILP1 :
    ComputableInPolyTime solveILP1 encLenstraNode (encOption (encList encIntBin)) := by
  unfold solveILP1
  set ES := encPair (encPair encBool encIntBin) encIntBin
  have hR1 : ComputableInPolyTime (fun nd : LenstraNode => ((2 ^ expR1 nd : ℕ) : ℤ))
      encLenstraNode encIntBin :=
    intBin_natCast.comp (binary_two_pow.comp computableInPolyTime_expR1)
  have hinit : ComputableInPolyTime
      (fun nd : LenstraNode => ((true, -((2 ^ expR1 nd : ℕ) : ℤ)), ((2 ^ expR1 nd : ℕ) : ℤ)))
      encLenstraNode ES := ((const true).prod (intBin_neg.comp hR1)).prod hR1
  have hfold := foldlWith_spec (encIn := encLenstraNode) (encP := encBool)
    (encA := IntegerProgram.encInequality) (encB := ES)
    (par := fun _ => false) (list := reduceConstraints)
    (init := fun nd => ((true, -((2 ^ expR1 nd : ℕ) : ℤ)), ((2 ^ expR1 nd : ℕ) : ℤ)))
    (step := fun _ st c => solveILP1Step st c)
    (const false) computableInPolyTime_reduceConstraints hinit computableInPolyTime_solveILP1Step
    (fun nd _ st =>
      -((2 ^ expR1 nd : ℕ) : ℤ) ≤ st.1.2 ∧ st.1.2 ≤ st.2 ∧ st.2 ≤ ((2 ^ expR1 nd : ℕ) : ℤ))
    (fun nd => by
      dsimp only
      have hpos : (0 : ℤ) ≤ ((2 ^ expR1 nd : ℕ) : ℤ) := by positivity
      exact ⟨le_rfl, by omega, le_rfl⟩)
    (fun nd _ st c _ ⟨hlo, hle, hhi⟩ => by
      unfold solveILP1Step; dsimp only
      split_ifs <;> (try simp only [decide_eq_true_eq] at *) <;>
        refine ⟨by omega, by omega, by omega⟩)
    (size := fun nd => 2 * (2 * (2 * 1 + (expR1 nd + 2)) + (expR1 nd + 2)) + 20)
    (by
      have he : PolyBounded (fun nd : LenstraNode => (encLenstraNode nd).length) expR1 :=
        computableInPolyTime_expR1.polyBounded
      growth_poly)
    (fun nd _ st _ ⟨hlo, hle, hhi⟩ => by
      have hlo_sz : (encIntBin st.1.2).length ≤ expR1 nd + 2 := by
        rw [length_encIntBin]
        have habs : st.1.2.natAbs ≤ 2 ^ expR1 nd := by omega
        have hs := Nat.size_le_size habs
        rw [Nat.size_pow] at hs; omega
      have hhi_sz : (encIntBin st.2).length ≤ expR1 nd + 2 := by
        rw [length_encIntBin]
        have habs : st.2.natAbs ≤ 2 ^ expR1 nd := by omega
        have hs := Nat.size_le_size habs
        rw [Nat.size_pow] at hs; omega
      simp only [ES, length_encPair, encBool_apply, List.length_singleton]
      omega)
  have hok := (fst encBool encIntBin).comp ((fst _ _).comp hfold.1)
  have hlo := (snd encBool encIntBin).comp ((fst _ _).comp hfold.1)
  have hsing : ComputableInPolyTime (fun z : ℤ => [z]) encIntBin (encList encIntBin) :=
    (cons encIntBin).comp (id'.prod (const ([] : List ℤ)))
  have hlift := computableInPolyTime_liftVec.comp (id'.prod (hsing.comp hlo))
  exact (ite' hok ((optionSome (encList encIntBin)).comp hlift) (const none)).of_enc_eq
    fun _ => by congr 1

theorem computableInPolyTime_lenstraLeaf :
    ComputableInPolyTime lenstraScheme.leaf encLenstraNode (encOption (encList encIntBin)) := by
  unfold lenstraScheme
  have hd0 : ComputableInPolyTime (fun nd : LenstraNode => decide (nd.dim = 0))
      encLenstraNode encBool :=
    (unary_beq poly_node_dim (const 0)).of_enc_eq fun _ => by congr 1
  exact (ite' hd0 computableInPolyTime_solveILP0 computableInPolyTime_solveILP1).of_enc_eq
    fun nd => by congr 1; by_cases h : nd.dim = 0 <;> simp [h]

private theorem poly_node_expR :
    ComputableInPolyTime (fun nd : LenstraNode =>
        2 * nd.origDim + 2 * nd.nodeExp + nd.boxExp + 4)
      encLenstraNode encUnary :=
  unary_add' (unary_add' (unary_add'
    (unary_mul' (const 2) poly_node_origDim) (unary_mul' (const 2) poly_node_nodeExp))
    poly_node_boxExp) (const 4)

private theorem poly_node_expMin :
    ComputableInPolyTime (fun nd : LenstraNode =>
        2 * nd.origDim + nd.nodeExp + nd.origBitExp + 2)
      encLenstraNode encUnary :=
  unary_add' (unary_add' (unary_add'
    (unary_mul' (const 2) poly_node_origDim) poly_node_nodeExp) poly_node_origBitExp) (const 2)

private theorem computableInPolyTime_ellipsoidInputOfNode :
    ComputableInPolyTime ellipsoidInputOfNode encLenstraNode encEllipsoidInput := by
  unfold ellipsoidInputOfNode
  exact poly_ellipInp_mk.comp ((poly_node_dim.prod computableInPolyTime_reduceConstraints).prod
    (poly_node_expR.prod poly_node_expMin))

private theorem computableInPolyTime_makeChild :
    ComputableInPolyTime (fun p : LenstraNode × LenstraAcc => makeChild p.1 p.2)
      (encPair encLenstraNode encLenstraAcc) encLenstraNode := by
  unfold makeChild
  set E := encPair encLenstraNode encLenstraAcc
  have hnd : ComputableInPolyTime (fun p : LenstraNode × LenstraAcc => p.1) E encLenstraNode :=
    fst _ _
  have hacc : ComputableInPolyTime (fun p : LenstraNode × LenstraAcc => p.2) E encLenstraAcc :=
    snd _ _
  have hP0 := poly_node_origDim.comp hnd
  have hd := poly_node_dim.comp hnd
  have hd' := unary_sub' hd (const 1)
  have hU := poly_acc_basisU.comp hacc
  have hV := poly_acc_dualV.comp hacc
  have hB := poly_node_basisB.comp hnd
  have hLB := poly_node_leftInvLB.comp hnd
  have hshift : ComputableInPolyTime
      (fun p : LenstraNode × LenstraAcc =>
        (List.range p.1.dim).map fun c => p.2.cur * rowEntry p.2.basisU (p.1.dim - 1) c)
      E (encList encIntBin) := by
    refine mapWithInput (range.comp hd) ?_
    exact intBin_mul' ((poly_acc_cur.comp hacc).comp (fst E encUnary))
      (computableInPolyTime_rowEntry (hU.comp (fst E encUnary)) (hd'.comp (fst E encUnary))
        (snd E encUnary))
  have hx0' := computableInPolyTime_liftVec.comp (hnd.prod hshift)
  have hB' : ComputableInPolyTime
      (fun p : LenstraNode × LenstraAcc =>
        tabulateTable p.1.origDim (p.1.dim - 1) fun r j =>
          ListMatrix.dotProduct p.1.dim (p.1.basisB.getD r []) (p.2.basisU.getD j []))
      E encIntTable := by
    refine computableInPolyTime_tabulateTable hP0 hd' ?_
    set ET := encPair (encPair E encUnary) encUnary
    have hctx : ComputableInPolyTime (fun q : TableIndex (LenstraNode × LenstraAcc) => q.ctx)
        ET E := (fst E encUnary).comp (fst (encPair E encUnary) encUnary)
    have hr : ComputableInPolyTime (fun q : TableIndex (LenstraNode × LenstraAcc) => q.row)
        ET encUnary := (snd E encUnary).comp (fst (encPair E encUnary) encUnary)
    have hj : ComputableInPolyTime (fun q : TableIndex (LenstraNode × LenstraAcc) => q.col)
        ET encUnary := snd (encPair E encUnary) encUnary
    exact listDotProduct.comp ((hd.comp hctx).prod
      ((listGetDWithInput (hB.comp hctx) hr []).prod (listGetDWithInput (hU.comp hctx) hj [])))
  have hLB' : ComputableInPolyTime
      (fun p : LenstraNode × LenstraAcc =>
        tabulateTable (p.1.dim - 1) p.1.origDim fun j r =>
          ListMatrix.dotProduct p.1.dim (p.2.dualV.getD j [])
            ((List.range p.1.dim).map fun c => rowEntry p.1.leftInvLB c r))
      E encIntTable := by
    refine computableInPolyTime_tabulateTable hd' hP0 ?_
    set ET := encPair (encPair E encUnary) encUnary
    have hctx : ComputableInPolyTime (fun q : TableIndex (LenstraNode × LenstraAcc) => q.ctx)
        ET E := (fst E encUnary).comp (fst (encPair E encUnary) encUnary)
    have hj : ComputableInPolyTime (fun q : TableIndex (LenstraNode × LenstraAcc) => q.row)
        ET encUnary := (snd E encUnary).comp (fst (encPair E encUnary) encUnary)
    have hr : ComputableInPolyTime (fun q : TableIndex (LenstraNode × LenstraAcc) => q.col)
        ET encUnary := snd (encPair E encUnary) encUnary
    have hcol : ComputableInPolyTime
        (fun q : TableIndex (LenstraNode × LenstraAcc) =>
          (List.range q.ctx.1.dim).map fun c => rowEntry q.ctx.1.leftInvLB c q.col)
        ET (encList encIntBin) := by
      refine mapWithInput (range.comp (hd.comp hctx)) ?_
      exact computableInPolyTime_rowEntry ((hLB.comp hctx).comp (fst ET encUnary))
        (snd ET encUnary) (hr.comp (fst ET encUnary))
    exact listDotProduct.comp ((hd.comp hctx).prod
      ((listGetDWithInput (hV.comp hctx) hj []).prod hcol))
  exact poly_node_mk.comp
    (((hP0.prod hd').prod ((poly_node_origConstraints.comp hnd).prod
      ((poly_node_origBitExp.comp hnd).prod (poly_node_boxExp.comp hnd)))).prod
      ((hx0'.prod hB').prod (hLB'.prod (poly_acc_childExp.comp hacc))))

private theorem poly_node_ellipsoidPrec :
    ComputableInPolyTime (fun nd : LenstraNode => ellipsoidPrec (ellipsoidInputOfNode nd))
      encLenstraNode encUnary := by
  have hW := unary_add' (unary_add' poly_node_expR poly_node_expMin) (const 1)
  exact (unary_add' (unary_add' (unary_mul' (const 60) hW) (unary_mul' (const 6) poly_node_dim))
    (const 20)).of_enc_eq fun _ => rfl

private theorem poly_node_ellipsoidBoundExp :
    ComputableInPolyTime (fun nd : LenstraNode => ellipsoidBoundExp (ellipsoidInputOfNode nd))
      encLenstraNode encUnary := by
  have hW := unary_add' (unary_add' poly_node_expR poly_node_expMin) (const 1)
  exact (unary_add' (unary_add' (unary_add' poly_node_ellipsoidPrec (unary_mul' (const 98) hW))
    poly_node_dim) (const 10)).of_enc_eq fun _ => rfl

private theorem poly_latticeEntryExp :
    ComputableInPolyTime (fun t : ℕ × (ℕ × ℕ) => latticeEntryExp t.1 t.2.1 t.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  set E := encPair encUnary (encPair encUnary encUnary)
  have hp : ComputableInPolyTime (fun t : ℕ × (ℕ × ℕ) => t.1) E encUnary := fst _ _
  have hBQ : ComputableInPolyTime (fun t : ℕ × (ℕ × ℕ) => t.2.1) E encUnary :=
    (fst encUnary encUnary).comp (snd _ _)
  have hBc : ComputableInPolyTime (fun t : ℕ × (ℕ × ℕ) => t.2.2) E encUnary :=
    (snd encUnary encUnary).comp (snd _ _)
  have hp2 := unary_add' hp (const 2)
  have hp2_2 := unary_mul' hp2 hp2
  have hp2_4 := unary_mul' hp2_2 hp2_2
  have hp2_7 := unary_mul' hp2_4 (unary_mul' hp2_2 hp2)
  have h1 := unary_add' (unary_add' (unary_add'
    (unary_mul' (unary_mul' (const 5) hp2_7) (unary_add' hBQ (const 5)))
    hBc) (unary_mul' (const 2) hp)) (const 140)
  refine h1.of_enc_eq fun t => ?_
  congr 1
  rw [latticeEntryExp_eq]
  ring

private theorem poly_node_cExp :
    ComputableInPolyTime
      (fun nd : LenstraNode =>
        let B_Q := ellipsoidBoundExp (ellipsoidInputOfNode nd)
        nd.nodeExp + 2 * latticeEntryExp nd.dim B_Q B_Q + nd.dim + 2)
      encLenstraNode encUnary := by
  have hBQ := poly_node_ellipsoidBoundExp
  have hlat := poly_latticeEntryExp.comp (poly_node_dim.prod (hBQ.prod hBQ))
  exact unary_add' (unary_add' (unary_add' poly_node_nodeExp (unary_mul' (const 2) hlat))
    poly_node_dim) (const 2)

section PolyLenstraScheme

attribute [local irreducible] ellipsoidInputOfNode ellipsoidPrec ellipsoidBoundExp
  latticeEntryExp liftVec checkOrig makeChild

private theorem poly_lenstraScheme_start :
    ComputableInPolyTime lenstraScheme.start encLenstraNode encLenstraAcc := by
  unfold lenstraScheme
  have hinp := computableInPolyTime_ellipsoidInputOfNode
  have hellip := computableInPolyTime_shallowCutEllipsoid.comp hinp
  set E1 := encPair encLenstraNode (encPair encIntTable (encList encIntBin))
  have hbody : ComputableInPolyTime
      (fun p : LenstraNode × (List (List ℤ) × List ℤ) =>
        let inp := ellipsoidInputOfNode p.1
        let S := 2 ^ ellipsoidPrec inp
        let out := latticeReduceAndRound (LatticeInput.mk p.1.dim S p.2.1 p.2.2)
        let xCand := liftVec p.1 out.candidate
        if checkOrig p.1 xCand then
          LenstraAcc.mk true (some xCand) 1 0 [] [] 0
        else
          let B_Q := ellipsoidBoundExp inp
          let cExp := p.1.nodeExp + 2 * latticeEntryExp p.1.dim B_Q B_Q + p.1.dim + 2
          LenstraAcc.mk false none out.kLo out.kHi out.basisU out.dualV cExp)
      E1 encLenstraAcc := by
    have hnd : ComputableInPolyTime
        (fun p : LenstraNode × (List (List ℤ) × List ℤ) => p.1) E1 encLenstraNode := fst _ _
    have hQc : ComputableInPolyTime
        (fun p : LenstraNode × (List (List ℤ) × List ℤ) => p.2)
        E1 (encPair encIntTable (encList encIntBin)) := snd _ _
    have hd := poly_node_dim.comp hnd
    have hS := binary_two_pow.comp (poly_node_ellipsoidPrec.comp hnd)
    have hout := computableInPolyTime_latticeReduceAndRound.comp
      (poly_latInp_mk.comp ((hd.prod hS).prod hQc))
    have hxCand := computableInPolyTime_liftVec.comp (hnd.prod (poly_latOut_cand.comp hout))
    have hchk := computableInPolyTime_checkOrig.comp (hnd.prod hxCand)
    have hthen : ComputableInPolyTime
        (fun p : LenstraNode × (List (List ℤ) × List ℤ) =>
          let inp := ellipsoidInputOfNode p.1
          let out := latticeReduceAndRound (LatticeInput.mk p.1.dim (2 ^ ellipsoidPrec inp)
            p.2.1 p.2.2)
          LenstraAcc.mk true (some (liftVec p.1 out.candidate)) 1 0 [] [] 0)
        E1 encLenstraAcc :=
      poly_acc_mk.comp ((((const true).prod ((optionSome (encList encIntBin)).comp hxCand)).prod
        ((const (1 : ℤ)).prod (const (0 : ℤ)))).prod
        (((const ([] : List (List ℤ))).prod (const ([] : List (List ℤ)))).prod (const 0)))
    have hcExp := poly_node_cExp.comp hnd
    have helse := poly_acc_mk.comp ((((const false).prod (const none)).prod
      ((poly_latOut_kLo.comp hout).prod (poly_latOut_kHi.comp hout))).prod
      (((poly_latOut_basisU.comp hout).prod (poly_latOut_dualV.comp hout)).prod hcExp))
    exact (ite' hchk hthen helse).of_enc_eq fun _ => rfl
  exact (optionElimWithInput (body := fun nd Qc =>
    let inp := ellipsoidInputOfNode nd
    let S := 2 ^ ellipsoidPrec inp
    let out := latticeReduceAndRound (LatticeInput.mk nd.dim S Qc.1 Qc.2)
    let xCand := liftVec nd out.candidate
    if checkOrig nd xCand then LenstraAcc.mk true (some xCand) 1 0 [] [] 0
    else
      let B_Q := ellipsoidBoundExp inp
      let cExp := nd.nodeExp + 2 * latticeEntryExp nd.dim B_Q B_Q + nd.dim + 2
      LenstraAcc.mk false none out.kLo out.kHi out.basisU out.dualV cExp)
    hellip (const (LenstraAcc.mk true none 1 0 [] [] 0)) hbody).of_enc_eq fun nd => by
    congr 1; dsimp only [Function.comp_apply]
    cases shallowCutEllipsoid (ellipsoidInputOfNode nd) <;> rfl

private theorem poly_lenstraScheme_next :
    ComputableInPolyTime (fun p : LenstraNode × LenstraAcc => lenstraScheme.next p.1 p.2)
      (encPair encLenstraNode encLenstraAcc) (encOption encLenstraNode) := by
  unfold lenstraScheme
  set E := encPair encLenstraNode encLenstraAcc
  have hacc : ComputableInPolyTime (fun p : LenstraNode × LenstraAcc => p.2) E encLenstraAcc :=
    snd _ _
  have hstop := bool_or' (poly_acc_done.comp hacc)
    (intBin_lt' (poly_acc_kHi.comp hacc) (poly_acc_cur.comp hacc))
  exact (ite' hstop (const none)
    ((optionSome encLenstraNode).comp computableInPolyTime_makeChild)).of_enc_eq
    fun _ => rfl

private theorem poly_lenstraScheme_absorb :
    ComputableInPolyTime
      (fun p : (LenstraNode × LenstraAcc) × Option (List ℤ) =>
        lenstraScheme.absorb p.1.1 p.1.2 p.2)
      (encPair (encPair encLenstraNode encLenstraAcc) (encOption (encList encIntBin)))
      encLenstraAcc := by
  unfold lenstraScheme
  set E := encPair (encPair encLenstraNode encLenstraAcc) (encOption (encList encIntBin))
  let In := (LenstraNode × LenstraAcc) × Option (List ℤ)
  have hacc : ComputableInPolyTime (fun p : In => p.1.2) E encLenstraAcc :=
    (snd encLenstraNode encLenstraAcc).comp (fst _ _)
  have hy : ComputableInPolyTime (fun p : In => p.2) E (encOption (encList encIntBin)) :=
    snd _ _
  have hnone := poly_acc_mk.comp ((((poly_acc_done.comp hacc).prod (poly_acc_result.comp hacc)).prod
    ((intBin_add' (poly_acc_cur.comp hacc) (const (1 : ℤ))).prod (poly_acc_kHi.comp hacc))).prod
    (((poly_acc_basisU.comp hacc).prod (poly_acc_dualV.comp hacc)).prod
      (poly_acc_childExp.comp hacc)))
  have hsome : ComputableInPolyTime (fun q : In × List ℤ =>
      { q.1.1.2 with done := true, result := some q.2 })
      (encPair E (encList encIntBin)) encLenstraAcc := by
    have ha1 := hacc.comp (fst E (encList encIntBin))
    have hx1 := snd E (encList encIntBin)
    exact poly_acc_mk.comp ((((const true).prod ((optionSome (encList encIntBin)).comp hx1)).prod
      ((poly_acc_cur.comp ha1).prod (poly_acc_kHi.comp ha1))).prod
      (((poly_acc_basisU.comp ha1).prod (poly_acc_dualV.comp ha1)).prod
        (poly_acc_childExp.comp ha1)))
  exact (optionElimWithInput (body := fun p x => { p.1.2 with done := true, result := some x })
    hy hnone hsome).of_enc_eq fun p => by
    congr 1; dsimp only [Function.comp_apply]
    cases p.2 <;> rfl

end PolyLenstraScheme

/-- All five non-leaf components of `lenstraScheme` run in polynomial time. -/
theorem lenstraScheme_polyTime :
    lenstraScheme.PolyTime encLenstraNode encLenstraAcc (encOption (encList encIntBin)) where
  isLeaf := by
    unfold lenstraScheme
    exact (bool_not.comp (unary_lt' (const 1) poly_node_dim)).of_enc_eq fun nd => by
      congr 1; dsimp only [Function.comp_apply]
      by_cases h : nd.dim ≤ 1 <;> simp [h]; omega
  start := poly_lenstraScheme_start
  next := poly_lenstraScheme_next
  absorb := poly_lenstraScheme_absorb
  finish := poly_acc_result.comp (snd encLenstraNode encLenstraAcc)

end PolyTimeLenstra

/-! ### Semantic characterization and projection lemmas -/

theorem intListBitSum_eq (l : List ℤ) :
    intListBitSum l = l.foldl (fun acc z => acc + z.natAbs.size) 0 := rfl

theorem progBitSum_eq (P : IntegerProgram) :
    progBitSum P =
      1 + P.constraints.foldl (fun acc c => acc + c.rhs.natAbs.size + intListBitSum c.coeffs) 0 :=
  rfl

theorem rootBoxExp_eq (P : IntegerProgram) :
    rootBoxExp P =
      let m := P.constraints.length
      let p := P.numVars
      let B := progBitSum P
      Matrix.nonnegIntSolutionBits m (2 * p + m) (B + 2) + 2 := rfl

theorem boxInequalities_eq (p E0 : ℕ) :
    boxInequalities p E0 =
      let M : ℤ := ((2 ^ E0 : ℕ) : ℤ)
      ((List.range p).map fun r =>
        IntegerProgram.Inequality.mk
          ((List.range p).map fun j => if j = r then (1 : ℤ) else 0) M) ++
      ((List.range p).map fun r =>
        IntegerProgram.Inequality.mk
          ((List.range p).map fun j => if j = r then (-1 : ℤ) else 0) M) := rfl

theorem liftVec_eq (nd : LenstraNode) (y : List ℤ) :
    liftVec nd y =
      (List.range nd.origDim).map fun r =>
        nd.x0.getD r 0 + ListMatrix.dotProduct nd.dim (nd.basisB.getD r []) y := rfl

theorem checkOrig_eq (nd : LenstraNode) (x : List ℤ) :
    checkOrig nd x =
      IntegerProgram.check ({ numVars := nd.origDim, constraints := nd.origConstraints }, x) := rfl

theorem reduceConstraints_eq (nd : LenstraNode) :
    reduceConstraints nd =
      nd.origConstraints.map fun c =>
        let coeffs' := (List.range nd.dim).map fun j =>
          ListMatrix.dotProduct nd.origDim c.coeffs
            ((List.range nd.origDim).map fun r => rowEntry nd.basisB r j)
        let rhs' := c.rhs - ListMatrix.dotProduct nd.origDim c.coeffs nd.x0
        IntegerProgram.Inequality.mk coeffs' rhs' := rfl

theorem solveILP0_eq (nd : LenstraNode) :
    solveILP0 nd = if checkOrig nd nd.x0 then some nd.x0 else none := rfl

theorem solveILP1Step_eq (st : (Bool × ℤ) × ℤ) (c : IntegerProgram.Inequality) :
    solveILP1Step st c =
      if !st.1.1 then st
      else
        let a := c.coeffs.getD 0 0
        let b := c.rhs
        if a = 0 then
          if decide (0 ≤ b) then st else ((false, st.1.2), st.2)
        else if decide (0 < a) then
          let q := intDivPos b a.natAbs
          if decide (q < st.1.2) then ((false, st.1.2), st.2)
          else if decide (q < st.2) then ((true, st.1.2), q)
          else st
        else
          let q := -intDivPos b a.natAbs
          if decide (st.2 < q) then ((false, st.1.2), st.2)
          else if decide (st.1.2 < q) then ((true, q), st.2)
          else st := rfl

theorem expR1_eq (nd : LenstraNode) :
    expR1 nd = nd.origDim + 2 * nd.nodeExp + nd.boxExp + 4 := rfl

theorem solveILP1_eq (nd : LenstraNode) :
    solveILP1 nd =
      let R1 : ℤ := ((2 ^ expR1 nd : ℕ) : ℤ)
      let init : (Bool × ℤ) × ℤ := ((true, -R1), R1)
      let final := (reduceConstraints nd).foldl solveILP1Step init
      if final.1.1 then some (liftVec nd [final.1.2]) else none := rfl

@[simp] theorem ellipsoidInputOfNode_dim (nd : LenstraNode) :
    (ellipsoidInputOfNode nd).dim = nd.dim := rfl
@[simp] theorem ellipsoidInputOfNode_constraints (nd : LenstraNode) :
    (ellipsoidInputOfNode nd).constraints = reduceConstraints nd := rfl
@[simp] theorem ellipsoidInputOfNode_expR (nd : LenstraNode) :
    (ellipsoidInputOfNode nd).expR = 2 * nd.origDim + 2 * nd.nodeExp + nd.boxExp + 4 := rfl
@[simp] theorem ellipsoidInputOfNode_expMin (nd : LenstraNode) :
    (ellipsoidInputOfNode nd).expMin = 2 * nd.origDim + nd.nodeExp + nd.origBitExp + 2 := rfl

@[simp] theorem makeChild_origDim (nd : LenstraNode) (acc : LenstraAcc) :
    (makeChild nd acc).origDim = nd.origDim := rfl
@[simp] theorem makeChild_dim (nd : LenstraNode) (acc : LenstraAcc) :
    (makeChild nd acc).dim = nd.dim - 1 := rfl
@[simp] theorem makeChild_origConstraints (nd : LenstraNode) (acc : LenstraAcc) :
    (makeChild nd acc).origConstraints = nd.origConstraints := rfl
@[simp] theorem makeChild_origBitExp (nd : LenstraNode) (acc : LenstraAcc) :
    (makeChild nd acc).origBitExp = nd.origBitExp := rfl
@[simp] theorem makeChild_boxExp (nd : LenstraNode) (acc : LenstraAcc) :
    (makeChild nd acc).boxExp = nd.boxExp := rfl
@[simp] theorem makeChild_x0 (nd : LenstraNode) (acc : LenstraAcc) :
    (makeChild nd acc).x0 =
      liftVec nd ((List.range nd.dim).map fun c => acc.cur * rowEntry acc.basisU (nd.dim - 1) c) :=
  rfl
@[simp] theorem makeChild_basisB (nd : LenstraNode) (acc : LenstraAcc) :
    (makeChild nd acc).basisB =
      tabulateTable nd.origDim (nd.dim - 1) fun r j =>
        ListMatrix.dotProduct nd.dim (nd.basisB.getD r []) (acc.basisU.getD j []) := rfl
@[simp] theorem makeChild_leftInvLB (nd : LenstraNode) (acc : LenstraAcc) :
    (makeChild nd acc).leftInvLB =
      tabulateTable (nd.dim - 1) nd.origDim fun j r =>
        ListMatrix.dotProduct nd.dim (acc.dualV.getD j [])
          ((List.range nd.dim).map fun c => rowEntry nd.leftInvLB c r) := rfl
@[simp] theorem makeChild_nodeExp (nd : LenstraNode) (acc : LenstraAcc) :
    (makeChild nd acc).nodeExp = acc.childExp := rfl

@[simp] theorem lenstraScheme_isLeaf (nd : LenstraNode) :
    lenstraScheme.isLeaf nd = decide (nd.dim ≤ 1) := rfl
@[simp] theorem lenstraScheme_leaf (nd : LenstraNode) :
    lenstraScheme.leaf nd = if nd.dim = 0 then solveILP0 nd else solveILP1 nd := rfl
theorem lenstraScheme_start_eq (nd : LenstraNode) :
    lenstraScheme.start nd =
      let inp := ellipsoidInputOfNode nd
      match shallowCutEllipsoid inp with
      | none => LenstraAcc.mk true none 1 0 [] [] 0
      | some Qc =>
        let S := 2 ^ ellipsoidPrec inp
        let out := latticeReduceAndRound (LatticeInput.mk nd.dim S Qc.1 Qc.2)
        let xCand := liftVec nd out.candidate
        if checkOrig nd xCand then
          LenstraAcc.mk true (some xCand) 1 0 [] [] 0
        else
          let B_Q := ellipsoidBoundExp inp
          let cExp := nd.nodeExp + 2 * latticeEntryExp nd.dim B_Q B_Q + nd.dim + 2
          LenstraAcc.mk false none out.kLo out.kHi out.basisU out.dualV cExp := rfl
@[simp] theorem lenstraScheme_next (nd : LenstraNode) (acc : LenstraAcc) :
    lenstraScheme.next nd acc =
      if acc.done || decide (acc.kHi < acc.cur) then none else some (makeChild nd acc) := rfl
@[simp] theorem lenstraScheme_absorb (nd : LenstraNode) (acc : LenstraAcc) (y : Option (List ℤ)) :
    lenstraScheme.absorb nd acc y =
      match y with
      | some x => { acc with done := true, result := some x }
      | none => { acc with cur := acc.cur + 1 } := rfl
@[simp] theorem lenstraScheme_finish (nd : LenstraNode) (acc : LenstraAcc) :
    lenstraScheme.finish nd acc = acc.result := rfl

theorem lenstraTreeBoundStep_eq (st : ℕ × ℕ) :
    lenstraTreeBoundStep st =
      let d := st.1 + 1
      if decide (d ≤ 1) then (d, 1)
      else (d, 1 + (4 * d * 2 ^ d + 2) * st.2) := rfl

theorem lenstraTreeBound_eq (p : ℕ) :
    lenstraTreeBound p = (lenstraTreeBoundStep^[p] (0, 1)).2 := rfl

@[simp] theorem lenstraRoot_origDim (P : IntegerProgram) : (lenstraRoot P).origDim = P.numVars :=
  rfl
@[simp] theorem lenstraRoot_dim (P : IntegerProgram) : (lenstraRoot P).dim = P.numVars := rfl
@[simp] theorem lenstraRoot_origConstraints (P : IntegerProgram) :
    (lenstraRoot P).origConstraints = P.constraints ++ boxInequalities P.numVars (rootBoxExp P) :=
  rfl
@[simp] theorem lenstraRoot_origBitExp (P : IntegerProgram) :
    (lenstraRoot P).origBitExp = progBitSum P := rfl
@[simp] theorem lenstraRoot_boxExp (P : IntegerProgram) :
    (lenstraRoot P).boxExp = rootBoxExp P := rfl
@[simp] theorem lenstraRoot_x0 (P : IntegerProgram) :
    (lenstraRoot P).x0 = List.replicate P.numVars 0 := rfl
@[simp] theorem lenstraRoot_basisB (P : IntegerProgram) :
    (lenstraRoot P).basisB = identityIntTable P.numVars := rfl
@[simp] theorem lenstraRoot_leftInvLB (P : IntegerProgram) :
    (lenstraRoot P).leftInvLB = identityIntTable P.numVars := rfl
@[simp] theorem lenstraRoot_nodeExp (P : IntegerProgram) : (lenstraRoot P).nodeExp = 1 := rfl

theorem lenstraFuel_eq (P : IntegerProgram) :
    lenstraFuel P = 2 * lenstraTreeBound P.numVars := rfl

theorem lenstraSolve_eq (P : IntegerProgram) :
    lenstraSolve P = (lenstraScheme.run lenstraFuel lenstraRoot P).join := rfl

end Papers.arxiv_2410_14272
