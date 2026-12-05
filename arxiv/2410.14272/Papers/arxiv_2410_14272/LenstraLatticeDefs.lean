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

public import Papers.arxiv_2410_14272.LenstraEllipsoidDefs
public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.PolyTime.Int.DotProduct
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.Rat.Floor

/-!
# Exact Gram-Matrix LLL and Babai Rounding: Definitions and Core Linear Algebra

Executable polynomial-time definitions for the lattice-reduction and Babai nearest-plane rounding
stage of Lenstra's fixed-dimension integer linear programming algorithm (`thm:lenstra`,
`main.tex:286`):

1. **Exact matrix inversion via Bareiss–Jordan elimination** (`invertIntMatRat`,
   `clearRatMatDenoms`): inverts the scaled ellipsoid shape `Qint` over `ℚ` using
   `Cslib.LinearAlgebra.ratSolve`, clears denominators by `M_H = ∏ den`, and obtains an exact
   symmetric positive-definite integer Gram matrix `G0 = M_H · Qint⁻¹`.
2. **Exact rational Gram–Schmidt via `ratSolve`** (`gramSchmidtG0`): computes the `G0`-orthogonal
   basis vectors `g_j ∈ ℚᵖ` directly by solving `j × j` integer Gram systems, avoiding
   intermediate expression swell.
3. **Gram-matrix LLL with `δ = 3/4`** (`gramLLL`): runs size-reduction on row `k` before testing
   the Lovász exchange condition so every basis vector keeps squared `G0`-norm `≤ p · B₀ᵖ` at every
   round, then recovers the dual unimodular matrix `V` (`U * Vᵀ = I`) via one `ratSolve` inversion.
4. **Babai nearest-plane rounding & hyperplane bounds** (`babaiStep`, `latticeReduceAndRound`):
   computes an integer candidate `z ∈ ℤᵖ` and explicit integer bounds `kLo, kHi` on `v_{p-1} · y`
   for all `y ∈ E(Q, c)`.

Polynomial-time certificates for the LLL/Babai loops live in `LenstraLatticePoly.lean`, and
mathematical correctness and width bounds live in `LenstraLatticeProof.lean`.
-/

public section

namespace Papers.arxiv_2410_14272

open Cslib Cslib.LinearAlgebra Mathlib.Tactic.Matrix Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.LinearAlgebra.RatTable Cslib.LinearAlgebra.LinearSystemInput
  Cslib.LinearAlgebra.LinearSolveResult

/-! ### Basic list and rational arithmetic primitives -/

/-- Product of a list of natural numbers via left fold. -/
@[expose] def natListProd (l : List ℕ) : ℕ := l.foldl (· * ·) 1

/-- Sum of a list of natural numbers via left fold. -/
@[expose] def natListSum (l : List ℕ) : ℕ := l.foldl (· + ·) 0

/-- Sum of a list of rational numbers via left fold. -/
@[expose] def ratListSum (l : List ℚ) : ℚ := l.foldl (· + ·) 0

/-- Nearest-integer rounding `⌊q + 1/2⌋` for rationals. -/
@[expose] def ratRound (q : ℚ) : ℤ := (q + 1 / 2).floor

theorem natListProd_pos_of_pos {l : List ℕ} (h : ∀ x ∈ l, 0 < x) : 0 < natListProd l := by
  unfold natListProd
  suffices ∀ (a : ℕ) (xs : List ℕ), 0 < a → (∀ x ∈ xs, 0 < x) → 0 < xs.foldl (· * ·) a from
    this 1 l Nat.one_pos h
  intro a xs ha hxs
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (a * x) (Nat.mul_pos ha (hxs x List.mem_cons_self))
      fun y hy => hxs y (List.mem_cons_of_mem x hy)

theorem dvd_natListProd_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ∣ natListProd l := by
  unfold natListProd
  suffices ∀ (a : ℕ) (xs : List ℕ), (x ∣ a ∨ x ∈ xs) → x ∣ xs.foldl (· * ·) a from
    this 1 l (Or.inr hx)
  intro a xs h
  induction xs generalizing a with
  | nil =>
    rcases h with hd | hm
    · exact hd
    · cases hm
  | cons y ys ih =>
    refine ih (a * y) ?_
    rcases h with hd | hm
    · exact Or.inl (dvd_mul_of_dvd_left hd y)
    · rcases List.mem_cons.mp hm with rfl | hys
      · exact Or.inl (dvd_mul_left x a)
      · exact Or.inr hys

theorem natListSum_eq_sum (l : List ℕ) : natListSum l = l.sum := by
  unfold natListSum
  suffices ∀ (a : ℕ) (xs : List ℕ), xs.foldl (· + ·) a = a + xs.sum by simpa using this 0 l
  intro a xs
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, Nat.add_assoc]

theorem ratListSum_eq_sum (l : List ℚ) : ratListSum l = l.sum := by
  unfold ratListSum
  suffices ∀ (a : ℚ) (xs : List ℚ), xs.foldl (· + ·) a = a + xs.sum by simpa using this 0 l
  intro a xs
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, add_assoc]

theorem abs_sub_ratRound_le (q : ℚ) : |(q : ℝ) - (ratRound q : ℝ)| ≤ 1 / 2 := by
  unfold ratRound
  have h1 : (((q + 1 / 2).floor : ℤ) : ℚ) ≤ q + 1 / 2 := Rat.floor_le (q + 1 / 2)
  have h2 : q + 1 / 2 < (((q + 1 / 2).floor : ℤ) : ℚ) + 1 := by
    simpa [Int.cast_add, Int.cast_one] using Rat.lt_floor_add_one (q + 1 / 2)
  have h1R : (((q + 1 / 2).floor : ℤ) : ℝ) ≤ (q : ℝ) + 1 / 2 := by
    have := Rat.cast_le (K := ℝ).mpr h1
    push_cast at this
    exact this
  have h2R : (q : ℝ) + 1 / 2 < (((q + 1 / 2).floor : ℤ) : ℝ) + 1 := by
    have := Rat.cast_lt (K := ℝ).mpr h2
    push_cast at this
    exact this
  rw [abs_le]
  constructor <;> linarith

/-! ### Exact rational and integer linear algebra definitions -/

/-- Exact rational dot product over `p` coordinates. -/
@[expose] def ratDotProduct (p : ℕ) (u v : List ℚ) : ℚ :=
  ratListSum ((List.range p).map fun i => u.getD i 0 * v.getD i 0)

/-- Exact rational matrix-vector product `G *ᵥ x` for integer row table `G` and rational `x`. -/
@[expose] def ratMatVecInt (p : ℕ) (G : List (List ℤ)) (x : List ℚ) : List ℚ :=
  (List.range p).map fun i =>
    ratListSum ((List.range p).map fun j => (rowEntry G i j : ℚ) * x.getD j 0)

/-- Exact rational bilinear form `xᵀ G y` for integer row table `G` and rational vectors `x, y`. -/
@[expose] def ratQuadFormInt (p : ℕ) (G : List (List ℤ)) (x y : List ℚ) : ℚ :=
  ratDotProduct p x (ratMatVecInt p G y)

/-- Integer bilinear form `uᵀ G v` for integer row table `G` and integer vectors `u, v`. -/
@[expose] def intQuadFormBilin (p : ℕ) (G : List (List ℤ)) (u v : List ℤ) : ℤ :=
  ListMatrix.dotProduct p u (intMatVec p G v)

/-- Convert a `p × p` integer row table to a `Cslib.LinearAlgebra.RatTable`. -/
@[expose] def intMatToRatTable (p : ℕ) (M : List (List ℤ)) : RatTable where
  numRows := p
  numCols := p
  rows := (List.range p).map fun i => (List.range p).map fun j => (rowEntry M i j : ℚ)

/-- Compute `M⁻¹` over `ℚ` by solving `M *ᵥ col_j = e_j` for each `j < p` via `ratSolve`. -/
@[expose] def invertIntMatRat (p : ℕ) (M : List (List ℤ)) : List (List ℚ) :=
  let tbl := intMatToRatTable p M
  let cols := (List.range p).map fun j =>
    let rhs := (List.range p).map fun i => if i = j then (1 : ℚ) else 0
    (ratSolve { matrix := tbl, rhs := rhs }).solution.getD []
  (List.range p).map fun i => (List.range p).map fun j => (cols.getD j []).getD i 0

/-- Clear all denominators of a `p × p` rational table `R` by the single multiplier
`M_H = ∏_{i, j < p} R_{i,j}.den`, returning `(M_H, M_H • R)`. -/
@[expose] def clearRatMatDenoms (p : ℕ) (R : List (List ℚ)) : ℕ × List (List ℤ) :=
  let M_H := natListProd ((List.range p).map fun i =>
    natListProd ((List.range p).map fun j => ((R.getD i []).getD j 0).den))
  let G0 := tabulateTable p p fun i j =>
    let q := (R.getD i []).getD j 0
    q.num * ((M_H / q.den : ℕ) : ℤ)
  (M_H, G0)

/-- Exact rational Gram–Schmidt vectors `g_0, ..., g_{p-1} ∈ ℚᵖ` of integer row basis `U` with
respect to integer Gram matrix `G0`, computed by solving `j × j` Gram systems via `ratSolve`. -/
@[expose] def gramSchmidtG0 (p : ℕ) (G0 U : List (List ℤ)) : List (List ℚ) :=
  (List.range p).map fun j =>
    if j = 0 then
      (List.range p).map fun c => (rowEntry U 0 c : ℚ)
    else
      let Mj : RatTable := {
        numRows := j
        numCols := j
        rows := (List.range j).map fun m => (List.range j).map fun l =>
          (intQuadFormBilin p G0 (U.getD m []) (U.getD l []) : ℚ)
      }
      let rhs : List ℚ := (List.range j).map fun m =>
        (intQuadFormBilin p G0 (U.getD m []) (U.getD j []) : ℚ)
      let cs := (ratSolve { matrix := Mj, rhs := rhs }).solution.getD []
      (List.range p).map fun coord =>
        (rowEntry U j coord : ℚ) -
          ratListSum ((List.range j).map fun l => cs.getD l 0 * (rowEntry U l coord : ℚ))

/-! ### Gram-matrix LLL and Babai rounding structures and definitions -/

/-- Replace row `i` of a `p × p` integer table `U` with `row_i - r • row_j`. -/
@[expose] def subIntRow (p : ℕ) (U : List (List ℤ)) (i j : ℕ) (r : ℤ) : List (List ℤ) :=
  tabulateTable p p fun a b =>
    if a = i then rowEntry U i b - r * rowEntry U j b else rowEntry U a b

/-- Swap rows `i` and `j` of a `p × p` integer table `U`. -/
@[expose] def swapIntRows (p : ℕ) (U : List (List ℤ)) (i j : ℕ) : List (List ℤ) :=
  tabulateTable p p fun a b =>
    if a = i then rowEntry U j b else if a = j then rowEntry U i b else rowEntry U a b

/-- Check whether every entry in integer table `U` has `natAbs ≤ maxEntry`. -/
@[expose] def tableEntriesBounded (maxEntry : ℕ) (U : List (List ℤ)) : Bool :=
  U.all fun row => row.all fun z => decide (z.natAbs ≤ maxEntry)

/-- Parameters for a single row-reduction pass `reduceRowG0`. -/
structure ReduceRowParams where
  /-- Lattice dimension `p`. -/
  dim : ℕ
  /-- Scaled integer Gram matrix `G₀`. -/
  gram : List (List ℤ)
  /-- Rational Gram-Schmidt orthogonalized basis rows. -/
  gs : List (List ℚ)
  /-- Entry-magnitude cap enforced during row reduction. -/
  maxEntry : ℕ
  /-- Target row index `k` being size-reduced. -/
  rowIdx : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `ReduceRowParams`. -/
enc_structure encReduceRowParams : ReduceRowParams where
  dim : encUnary,
  gram : encIntTable,
  gs : (encList (encList encRat)),
  maxEntry : encNat,
  rowIdx : encUnary

/-- State of the `k`-step row-reduction pass: `(remainingCount, ok, currentBasis)`. -/
structure ReduceRowState where
  /-- Number of predecessor rows still to reduce against. -/
  rem : ℕ
  /-- Guard flag indicating no zero denominator or entry-bound overflow occurred. -/
  ok : Bool
  /-- Current unimodular integer basis table. -/
  basis : List (List ℤ)
  deriving DecidableEq, Repr

/-- Binary encoding of `ReduceRowState`. -/
enc_structure encReduceRowState : ReduceRowState where
  rem : encUnary,
  ok : encBool,
  basis : encIntTable

/-- One step of size-reducing row `par.rowIdx` against row `st.rem - 1`. -/
@[expose] def reduceRowG0Step (par : ReduceRowParams) (st : ReduceRowState) : ReduceRowState :=
  if !st.ok || decide (st.rem = 0) then st
  else
    let j := st.rem - 1
    let gj := par.gs.getD j []
    let den := ratQuadFormInt par.dim par.gram gj gj
    if den = 0 then { st with ok := false }
    else
      let uiQ := (List.range par.dim).map fun c => (rowEntry st.basis par.rowIdx c : ℚ)
      let num := ratQuadFormInt par.dim par.gram uiQ gj
      let r := ratRound (num / den)
      let Unew := subIntRow par.dim st.basis par.rowIdx j r
      if tableEntriesBounded par.maxEntry Unew then
        { rem := j, ok := true, basis := Unew }
      else
        { st with ok := false }

/-- Size-reduce row `k` of `U` against rows `k - 1, ..., 0`. Returns `(ok, U')`. -/
@[expose] def reduceRowG0 (p : ℕ) (G0 : List (List ℤ)) (G : List (List ℚ)) (maxEntry k : ℕ)
    (U : List (List ℤ)) : Bool × List (List ℤ) :=
  let par : ReduceRowParams := { dim := p, gram := G0, gs := G, maxEntry := maxEntry, rowIdx := k }
  let final := (reduceRowG0Step par)^[k] { rem := k, ok := true, basis := U }
  (final.ok, final.basis)

/-- Parameters for the Gram-matrix LLL loop. -/
structure LLLParams where
  /-- Lattice dimension `p`. -/
  dim : ℕ
  /-- Scaled integer Gram matrix `G₀`. -/
  gram : List (List ℤ)
  /-- Entry-magnitude cap enforced on intermediate bases. -/
  maxEntry : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `LLLParams`. -/
enc_structure encLLLParams : LLLParams where
  dim : encUnary,
  gram : encIntTable,
  maxEntry : encNat

/-- State of the Gram-matrix LLL loop. -/
structure LLLState where
  /-- Whether the LLL loop is still running. -/
  active : Bool
  /-- Guard flag indicating all operations stayed within bounds. -/
  ok : Bool
  /-- Current LLL working row index `k`. -/
  stage : ℕ
  /-- Current integer unimodular basis table `U`. -/
  basis : List (List ℤ)
  deriving DecidableEq, Repr

/-- Binary encoding of `LLLState`. -/
enc_structure encLLLState : LLLState where
  active : encBool,
  ok : encBool,
  stage : encUnary,
  basis : encIntTable

/-- Single iteration of the Gram-matrix LLL loop (`δ = 3/4`) with pre-check full row reduction. -/
@[expose] def gramLLLStep (par : LLLParams) (st : LLLState) : LLLState :=
  if !st.active then st
  else if !decide (st.stage < par.dim) then { st with active := false }
  else if st.stage = 0 then { st with stage := 1 }
  else
    let k := st.stage
    let G := gramSchmidtG0 par.dim par.gram st.basis
    let res := reduceRowG0 par.dim par.gram G par.maxEntry k st.basis
    if !res.1 then { st with active := false, ok := false }
    else
      let U1 := res.2
      let gPrev := G.getD (k - 1) []
      let gCurr := G.getD k []
      let nPrev := ratQuadFormInt par.dim par.gram gPrev gPrev
      let nCurr := ratQuadFormInt par.dim par.gram gCurr gCurr
      if nPrev = 0 then { st with active := false, ok := false }
      else
        let ukQ := (List.range par.dim).map fun c => (rowEntry U1 k c : ℚ)
        let mu := ratQuadFormInt par.dim par.gram ukQ gPrev / nPrev
        if decide ((3 / 4 : ℚ) * nPrev ≤ nCurr + mu * mu * nPrev) then
          { active := true, ok := true, stage := k + 1, basis := U1 }
        else
          { active := true, ok := true, stage := k - 1,
            basis := swapIntRows par.dim U1 (k - 1) k }

/-- Input to the complete lattice reduction + Babai rounding stage. -/
structure LatticeInput where
  /-- Ambient dimension `p ≥ 2` (unary). -/
  dim : ℕ
  /-- Ellipsoid dyadic scale `S = 2^q > 0` (binary). -/
  scale : ℕ
  /-- Scaled symmetric positive-definite ellipsoid matrix `Qint` (`p × p`). -/
  shape : List (List ℤ)
  /-- Scaled ellipsoid center `cint` (length `p`). -/
  center : List ℤ
  deriving DecidableEq, Repr

/-- Binary encoding of `LatticeInput`. -/
enc_structure encLatticeInput : LatticeInput where
  dim : encUnary,
  scale : encNat,
  shape : encIntTable,
  center : (encList encIntBin)

/-- Output of lattice reduction and Babai nearest-plane rounding. -/
structure LatticeOutput where
  /-- Integer candidate `z ∈ ℤᵖ` from Babai nearest-plane rounding. -/
  candidate : List ℤ
  /-- LLL-reduced unimodular integer basis `U` (`p × p`, rows `u_0, ..., u_{p-1}`). -/
  basisU : List (List ℤ)
  /-- Dual unimodular integer matrix `V` (`p × p`, rows `v_0, ..., v_{p-1}`) with `U * Vᵀ = I`. -/
  dualV : List (List ℤ)
  /-- Lower bound on `v_{p-1} · y` for `y ∈ E(Q, c)`. -/
  kLo : ℤ
  /-- Upper bound on `v_{p-1} · y` for `y ∈ E(Q, c)`. -/
  kHi : ℤ
  deriving DecidableEq, Repr

/-- Binary encoding of `LatticeOutput`. -/
enc_structure encLatticeOutput : LatticeOutput where
  candidate : (encList encIntBin),
  basisU : encIntTable,
  dualV : encIntTable,
  kLo : encIntBin,
  kHi : encIntBin

/-- Identity `p × p` integer row table. -/
@[expose] def identityIntTable (p : ℕ) : List (List ℤ) :=
  tabulateTable p p fun i j => if i = j then 1 else 0

/-- Diagonal absolute sum `1 + ∑_{i < p} |M_{i,i}|` of an integer table `M`. -/
@[expose] def diagAbsSum (p : ℕ) (M : List (List ℤ)) : ℕ :=
  1 + natListSum ((List.range p).map fun i => (rowEntry M i i).natAbs)

/-- Entry-magnitude exponent bound for LLL on `G0 = M_H · Qint⁻¹`. -/
@[expose] def lllBoundExp (p : ℕ) (Qint G0 : List (List ℤ)) : ℕ :=
  (diagAbsSum p Qint).size + 5 * p + 3 * p * (diagAbsSum p G0).size + 12

/-- Round budget `p + 2 * (3 * (B₀.size + 1) * (p * p) + 1)` for `gramLLL`. -/
@[expose] def lllSteps (p : ℕ) (G0 : List (List ℤ)) : ℕ :=
  p + 2 * (3 * ((diagAbsSum p G0).size + 1) * (p * p) + 1)

/-- Run the Gram-matrix LLL algorithm on `(p, Qint, G0)`. -/
@[expose] def gramLLL (p : ℕ) (Qint G0 : List (List ℤ)) : List (List ℤ) :=
  let par : LLLParams := { dim := p, gram := G0, maxEntry := 2 ^ lllBoundExp p Qint G0 }
  let init : LLLState := { active := true, ok := true, stage := 0, basis := identityIntTable p }
  ((gramLLLStep par)^[lllSteps p G0] init).basis

/-- Parameters for Babai nearest-plane rounding. -/
structure BabaiParams where
  /-- Lattice dimension `p`. -/
  dim : ℕ
  /-- Common positive denominator `scale` of the center vector. -/
  scale : ℕ
  /-- Scaled integer Gram matrix `G₀`. -/
  gram : List (List ℤ)
  /-- LLL-reduced integer unimodular basis `U`. -/
  basisU : List (List ℤ)
  /-- Rational Gram-Schmidt basis of `U` with respect to `gram`. -/
  gs : List (List ℚ)
  /-- Numerator vector of the target ellipsoid center `c`. -/
  center : List ℤ
  /-- Entry-magnitude cap enforced during Babai rounding updates. -/
  maxEntry : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `BabaiParams`. -/
enc_structure encBabaiParams : BabaiParams where
  dim : encUnary,
  scale : encNat,
  gram : encIntTable,
  basisU : encIntTable,
  gs : (encList (encList encRat)),
  center : (encList encIntBin),
  maxEntry : encNat

/-- State of the `p`-step Babai nearest-plane rounding loop. -/
structure BabaiState where
  /-- Number of coordinates still to round from top to bottom. -/
  rem : ℕ
  /-- Guard flag indicating no zero denominator or magnitude overflow occurred. -/
  ok : Bool
  /-- Current integer candidate vector `z`. -/
  z : List ℤ
  deriving DecidableEq, Repr

/-- Binary encoding of `BabaiState`. -/
enc_structure encBabaiState : BabaiState where
  rem : encUnary,
  ok : encBool,
  z : (encList encIntBin)

/-- Single step of Babai nearest-plane rounding at coordinate `j = st.rem - 1`. -/
@[expose] def babaiStep (par : BabaiParams) (st : BabaiState) : BabaiState :=
  if !st.ok || decide (st.rem = 0) then st
  else
    let j := st.rem - 1
    let gj := par.gs.getD j []
    let den := (par.scale : ℚ) * ratQuadFormInt par.dim par.gram gj gj
    if den = 0 then { st with ok := false }
    else
      let rInt : List ℚ := (List.range par.dim).map fun i =>
        ((par.center.getD i 0 - (par.scale : ℤ) * st.z.getD i 0 : ℤ) : ℚ)
      let num := ratQuadFormInt par.dim par.gram rInt gj
      let ej := ratRound (num / den)
      let zNew : List ℤ := (List.range par.dim).map fun i =>
        st.z.getD i 0 + ej * rowEntry par.basisU j i
      if zNew.all fun val => decide (val.natAbs ≤ par.maxEntry) then
        { rem := j, ok := true, z := zNew }
      else
        { st with ok := false }

/-- Entry-magnitude exponent bound for Babai rounding on `(p, S, Qint, G0, cint)`. -/
@[expose] def babaiBoundExp (p S : ℕ) (Qint G0 : List (List ℤ)) (cint : List ℤ) : ℕ :=
  let cSum := 1 + natListSum ((List.range p).map fun i => (cint.getD i 0).natAbs)
  (diagAbsSum p Qint).size + (diagAbsSum p G0).size * (p + 2) + 2 * cSum.size + S.size + 4 * p + 20

/-- Complete lattice reduction, dual-basis inversion, Babai rounding, and hyperplane bounds. -/
@[expose] def latticeReduceAndRound (inp : LatticeInput) : LatticeOutput :=
  let p := inp.dim
  let Qinv := invertIntMatRat p inp.shape
  let (_, G0) := clearRatMatDenoms p Qinv
  let U := gramLLL p inp.shape G0
  let G := gramSchmidtG0 p G0 U
  let Uinv := invertIntMatRat p U
  let V := tabulateTable p p fun i j => ((Uinv.getD j []).getD i 0).num
  let bPar : BabaiParams := {
    dim := p
    scale := inp.scale
    gram := G0
    basisU := U
    gs := G
    center := inp.center
    maxEntry := 2 ^ babaiBoundExp p inp.scale inp.shape G0 inp.center
  }
  let bInit : BabaiState := { rem := p, ok := true, z := List.replicate p 0 }
  let z := ((babaiStep bPar)^[p] bInit).z
  let w := V.getD (p - 1) []
  let wcFloor := intDivPos (ListMatrix.dotProduct p w inp.center) inp.scale
  let rad : ℤ := ((2 * p * 2 ^ p : ℕ) : ℤ)
  { candidate := z, basisU := U, dualV := V, kLo := wcFloor - rad, kHi := wcFloor + rad + 1 }

/-! ### Polynomial-time computability of basic arithmetic and linear algebra primitives -/

private theorem computableInPolyTime_rowTable_mk :
    ComputableInPolyTime (fun t : (ℕ × ℕ) × List (List ℚ) => Cslib.RowTable.mk t.1.1 t.1.2 t.2)
      (encPair (encPair encUnary encUnary) (encList (encList encRat))) RatTable.enc := by fun_prop

private theorem computableInPolyTime_linearSystemInput_mk :
    ComputableInPolyTime (fun s : RatTable × List ℚ => LinearSystemInput.mk s.1 s.2)
      (encPair RatTable.enc (encList encRat)) LinearSystemInput.enc := by fun_prop

private theorem computableInPolyTime_linearSolveResult_solution :
    ComputableInPolyTime LinearSolveResult.solution
      LinearSolveResult.enc (encOption (encList encRat)) := by fun_prop

section PolyTimeLinAlg

attribute [local irreducible] encNat encIntBin encUnary encBool encRat
  RatTable.enc LinearSystemInput.enc LinearSolveResult.enc

@[fun_prop]
theorem computableInPolyTime_natListProd :
    ComputableInPolyTime natListProd (encList encNat) encNat := by
  unfold natListProd
  have hstep : ComputableInPolyTime (fun p : (Bool × ℕ) × ℕ => p.1.2 * p.2)
      (encPair (encPair encBool encNat) encNat) encNat :=
    binary_mul.comp (((snd encBool encNat).comp (fst (encPair encBool encNat) encNat)).prod
      (snd (encPair encBool encNat) encNat))
  refine foldlWith_of_bounded_growth (par := fun _ => false) (step := fun _ a v => a * v)
    (const false) id' (const 1) hstep
    (growth := fun l => (encList encNat l).length + 2) (by growth_poly) ?_
  intro l acc v hv
  have hv_le : (encNat v).length ≤ (encList encNat l).length := length_le_encList_of_mem encNat hv
  simp only [length_encNat_eq_size] at hv_le ⊢
  have hmul := Nat.size_mul_le acc v
  omega

@[fun_prop]
theorem computableInPolyTime_natListSum :
    ComputableInPolyTime natListSum (encList encNat) encNat := by
  unfold natListSum
  have hstep : ComputableInPolyTime (fun p : (Bool × ℕ) × ℕ => p.1.2 + p.2)
      (encPair (encPair encBool encNat) encNat) encNat :=
    binary_add.comp (((snd encBool encNat).comp (fst (encPair encBool encNat) encNat)).prod
      (snd (encPair encBool encNat) encNat))
  refine foldlWith_of_bounded_growth (par := fun _ => false) (step := fun _ a v => a + v)
    (const false) id' (const 0) hstep
    (growth := fun l => (encList encNat l).length + 2) (by growth_poly) ?_
  intro l acc v hv
  have hv_le : (encNat v).length ≤ (encList encNat l).length := length_le_encList_of_mem encNat hv
  simp only [length_encNat_eq_size] at hv_le ⊢
  have hadd := Nat.size_add_le acc v
  omega

@[fun_prop]
theorem computableInPolyTime_ratListSum :
    ComputableInPolyTime ratListSum (encList encRat) encRat := by
  unfold ratListSum
  have hstep : ComputableInPolyTime (fun p : (Bool × ℚ) × ℚ => p.1.2 + p.2)
      (encPair (encPair encBool encRat) encRat) encRat :=
    rat_add.comp (((snd encBool encRat).comp (fst (encPair encBool encRat) encRat)).prod
      (snd (encPair encBool encRat) encRat))
  refine (foldlWith_spec (par := fun _ => false) (step := fun _ a q => a + q)
    (const false) id' (const (0 : ℚ)) hstep
    (fun l consumed acc =>
      acc.num.natAbs ≤ consumed.length * 2 ^ (2 * (encList encRat l).length * consumed.length) ∧
      acc.den ≤ 2 ^ ((encList encRat l).length * consumed.length))
    (fun l => by simp)
    (fun l consumed acc q hpref ⟨hnum, hden⟩ => by
      have hq_mem : q ∈ l := hpref.subset (by simp)
      have hq_len : (encRat q).length ≤ (encList encRat l).length :=
        length_le_encList_of_mem encRat hq_mem
      have hqn : q.num.natAbs ≤ 2 ^ (encList encRat l).length :=
        (natAbs_num_lt_two_pow_length_encRat q).le.trans (Nat.pow_le_pow_right (by omega) hq_len)
      have hqd : q.den ≤ 2 ^ (encList encRat l).length :=
        (den_lt_two_pow_length_encRat q).le.trans (Nat.pow_le_pow_right (by omega) hq_len)
      set L := (encList encRat l).length
      set k := consumed.length
      simp only [List.length_append, List.length_singleton]
      constructor
      · have h1 := Rat.natAbs_num_add_le acc q
        have ht1 : acc.num.natAbs * q.den ≤ k * 2 ^ (2 * L * (k + 1)) := by
          calc acc.num.natAbs * q.den
              ≤ (k * 2 ^ (2 * L * k)) * 2 ^ L := Nat.mul_le_mul hnum hqd
            _ = k * (2 ^ (2 * L * k) * 2 ^ L) := by ring
            _ = k * 2 ^ (2 * L * k + L) := by rw [← pow_add]
            _ ≤ k * 2 ^ (2 * L * (k + 1)) :=
                Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by omega) (by nlinarith))
        have ht2 : q.num.natAbs * acc.den ≤ 2 ^ (2 * L * (k + 1)) := by
          calc q.num.natAbs * acc.den
              ≤ 2 ^ L * 2 ^ (L * k) := Nat.mul_le_mul hqn hden
            _ = 2 ^ (L + L * k) := by rw [← pow_add]
            _ ≤ 2 ^ (2 * L * (k + 1)) := Nat.pow_le_pow_right (by omega) (by nlinarith)
        calc (acc + q).num.natAbs ≤ acc.num.natAbs * q.den + q.num.natAbs * acc.den := h1
          _ ≤ k * 2 ^ (2 * L * (k + 1)) + 2 ^ (2 * L * (k + 1)) := Nat.add_le_add ht1 ht2
          _ = (k + 1) * 2 ^ (2 * L * (k + 1)) := by ring
      · calc (acc + q).den ≤ acc.den * q.den := Rat.den_add_le acc q
          _ ≤ 2 ^ (L * k) * 2 ^ L := Nat.mul_le_mul hden hqd
          _ = 2 ^ (L * k + L) := by rw [← pow_add]
          _ = 2 ^ (L * (k + 1)) := by rw [Nat.mul_succ])
    (size := fun l =>
      let L := (encList encRat l).length
      2 * (L + 2 * L * L + 2) + (L * L + 1) + 5)
    (by growth_poly)
    (fun l consumed acc hpref ⟨hnum, hden⟩ => by
      set L := (encList encRat l).length
      have hk : consumed.length ≤ L :=
        hpref.length_le.trans
          (SizedListEncoding.length_le (encA := encRat) (encL := encList encRat) l)
      have hnum_le : acc.num.natAbs ≤ 2 ^ (L + 2 * L * L) := by
        calc acc.num.natAbs
            ≤ consumed.length * 2 ^ (2 * L * consumed.length) := hnum
          _ ≤ 2 ^ L * 2 ^ (2 * L * L) :=
              Nat.mul_le_mul (hk.trans Nat.lt_two_pow_self.le)
                (Nat.pow_le_pow_right (by omega) (by nlinarith))
          _ = 2 ^ (L + 2 * L * L) := by rw [← pow_add]
      have hden_le : acc.den ≤ 2 ^ (L * L) :=
        hden.trans (Nat.pow_le_pow_right (by omega) (by nlinarith))
      have hs := length_encRat_le acc hnum_le hden_le
      rw [Nat.size_pow, Nat.size_pow] at hs
      dsimp only; omega)).1

@[fun_prop]
theorem computableInPolyTime_ratRound :
    ComputableInPolyTime ratRound encRat encIntBin := by
  unfold ratRound
  exact rat_floor' (rat_add' id' (const (1 / 2 : ℚ)))

@[fun_prop]
theorem computableInPolyTime_ratDotProduct :
    ComputableInPolyTime (fun t : ℕ × List ℚ × List ℚ => ratDotProduct t.1 t.2.1 t.2.2)
      (encPair encUnary (encPair (encList encRat) (encList encRat))) encRat := by
  unfold ratDotProduct
  set E := encPair encUnary (encPair (encList encRat) (encList encRat))
  have hp : ComputableInPolyTime (fun t : ℕ × List ℚ × List ℚ => t.1) E encUnary := fst _ _
  have hu : ComputableInPolyTime (fun t : ℕ × List ℚ × List ℚ => t.2.1) E (encList encRat) :=
    (fst _ _).comp (snd _ _)
  have hv : ComputableInPolyTime (fun t : ℕ × List ℚ × List ℚ => t.2.2) E (encList encRat) :=
    (snd _ _).comp (snd _ _)
  refine computableInPolyTime_ratListSum.comp (mapWithInput (range.comp hp) ?_)
  exact rat_mul' (listGetDWithInput (hu.comp (fst E encUnary)) (snd E encUnary) 0)
    (listGetDWithInput (hv.comp (fst E encUnary)) (snd E encUnary) 0)

@[fun_prop]
theorem computableInPolyTime_ratMatVecInt :
    ComputableInPolyTime (fun t : ℕ × List (List ℤ) × List ℚ => ratMatVecInt t.1 t.2.1 t.2.2)
      (encPair encUnary (encPair encIntTable (encList encRat))) (encList encRat) := by
  unfold ratMatVecInt
  set E := encPair encUnary (encPair encIntTable (encList encRat))
  have hp : ComputableInPolyTime (fun t : ℕ × List (List ℤ) × List ℚ => t.1) E encUnary := fst _ _
  have hG : ComputableInPolyTime (fun t : ℕ × List (List ℤ) × List ℚ => t.2.1) E encIntTable :=
    (fst _ _).comp (snd _ _)
  have hx : ComputableInPolyTime (fun t : ℕ × List (List ℤ) × List ℚ => t.2.2) E (encList encRat) :=
    (snd _ _).comp (snd _ _)
  refine mapWithInput (range.comp hp) ?_
  set E1 := encPair E encUnary
  refine computableInPolyTime_ratListSum.comp
    (mapWithInput (range.comp (hp.comp (fst E encUnary))) ?_)
  have hG2 : ComputableInPolyTime (fun q : ((ℕ × List (List ℤ) × List ℚ) × ℕ) × ℕ => q.1.1.2.1)
      (encPair E1 encUnary) encIntTable := hG.comp ((fst E encUnary).comp (fst E1 encUnary))
  have hx2 : ComputableInPolyTime (fun q : ((ℕ × List (List ℤ) × List ℚ) × ℕ) × ℕ => q.1.1.2.2)
      (encPair E1 encUnary) (encList encRat) := hx.comp ((fst E encUnary).comp (fst E1 encUnary))
  have hi2 : ComputableInPolyTime (fun q : ((ℕ × List (List ℤ) × List ℚ) × ℕ) × ℕ => q.1.2)
      (encPair E1 encUnary) encUnary := (snd E encUnary).comp (fst E1 encUnary)
  have hj2 : ComputableInPolyTime (fun q : ((ℕ × List (List ℤ) × List ℚ) × ℕ) × ℕ => q.2)
      (encPair E1 encUnary) encUnary := snd E1 encUnary
  exact rat_mul' (rat_intCast.comp (computableInPolyTime_rowEntry hG2 hi2 hj2))
    (listGetDWithInput hx2 hj2 0)

@[fun_prop]
theorem computableInPolyTime_ratQuadFormInt :
    ComputableInPolyTime
      (fun t : (ℕ × List (List ℤ)) × (List ℚ × List ℚ) => ratQuadFormInt t.1.1 t.1.2 t.2.1 t.2.2)
      (encPair (encPair encUnary encIntTable) (encPair (encList encRat) (encList encRat)))
      encRat := by
  unfold ratQuadFormInt
  set E := encPair (encPair encUnary encIntTable) (encPair (encList encRat) (encList encRat))
  have hp : ComputableInPolyTime (fun t : (ℕ × List (List ℤ)) × (List ℚ × List ℚ) => t.1.1)
      E encUnary := (fst _ _).comp (fst _ _)
  have hG : ComputableInPolyTime (fun t : (ℕ × List (List ℤ)) × (List ℚ × List ℚ) => t.1.2)
      E encIntTable := (snd _ _).comp (fst _ _)
  have hx : ComputableInPolyTime (fun t : (ℕ × List (List ℤ)) × (List ℚ × List ℚ) => t.2.1)
      E (encList encRat) := (fst _ _).comp (snd _ _)
  have hy : ComputableInPolyTime (fun t : (ℕ × List (List ℤ)) × (List ℚ × List ℚ) => t.2.2)
      E (encList encRat) := (snd _ _).comp (snd _ _)
  have hGy := computableInPolyTime_ratMatVecInt.comp (hp.prod (hG.prod hy))
  exact computableInPolyTime_ratDotProduct.comp (hp.prod (hx.prod hGy))

@[fun_prop]
theorem computableInPolyTime_intQuadFormBilin :
    ComputableInPolyTime
      (fun t : (ℕ × List (List ℤ)) × (List ℤ × List ℤ) => intQuadFormBilin t.1.1 t.1.2 t.2.1 t.2.2)
      (encPair (encPair encUnary encIntTable) (encPair (encList encIntBin) (encList encIntBin)))
      encIntBin := by
  unfold intQuadFormBilin
  set E := encPair (encPair encUnary encIntTable) (encPair (encList encIntBin) (encList encIntBin))
  have hp : ComputableInPolyTime (fun t : (ℕ × List (List ℤ)) × (List ℤ × List ℤ) => t.1.1)
      E encUnary := (fst _ _).comp (fst _ _)
  have hG : ComputableInPolyTime (fun t : (ℕ × List (List ℤ)) × (List ℤ × List ℤ) => t.1.2)
      E encIntTable := (snd _ _).comp (fst _ _)
  have hu : ComputableInPolyTime (fun t : (ℕ × List (List ℤ)) × (List ℤ × List ℤ) => t.2.1)
      E (encList encIntBin) := (fst _ _).comp (snd _ _)
  have hv : ComputableInPolyTime (fun t : (ℕ × List (List ℤ)) × (List ℤ × List ℤ) => t.2.2)
      E (encList encIntBin) := (snd _ _).comp (snd _ _)
  have hGv : ComputableInPolyTime
      (fun t : (ℕ × List (List ℤ)) × (List ℤ × List ℤ) => intMatVec t.1.1 t.1.2 t.2.2)
      E (encList encIntBin) := by
    simp_rw [intMatVec_eq]
    refine mapWithInput (range.comp hp) ?_
    have hrow := listGetDWithInput (hG.comp (fst E encUnary)) (snd E encUnary) []
    exact listDotProduct.comp
      ((hp.comp (fst E encUnary)).prod (hrow.prod (hv.comp (fst E encUnary))))
  exact listDotProduct.comp (hp.prod (hu.prod hGv))

@[fun_prop]
theorem computableInPolyTime_intMatToRatTable :
    ComputableInPolyTime (fun t : ℕ × List (List ℤ) => intMatToRatTable t.1 t.2)
      (encPair encUnary encIntTable) RatTable.enc := by
  unfold intMatToRatTable
  set E := encPair encUnary encIntTable
  have hp : ComputableInPolyTime (fun t : ℕ × List (List ℤ) => t.1) E encUnary := fst _ _
  have hM : ComputableInPolyTime (fun t : ℕ × List (List ℤ) => t.2) E encIntTable := snd _ _
  have hrows : ComputableInPolyTime
      (fun t : ℕ × List (List ℤ) =>
        (List.range t.1).map fun i => (List.range t.1).map fun j => (rowEntry t.2 i j : ℚ))
      E (encList (encList encRat)) := by
    refine mapWithInput (range.comp hp) ?_
    set E1 := encPair E encUnary
    refine mapWithInput (range.comp (hp.comp (fst E encUnary))) ?_
    exact rat_intCast.comp (computableInPolyTime_rowEntry
      (hM.comp ((fst E encUnary).comp (fst E1 encUnary)))
      ((snd E encUnary).comp (fst E1 encUnary)) (snd E1 encUnary))
  exact computableInPolyTime_rowTable_mk.comp ((hp.prod hp).prod hrows)

@[fun_prop]
theorem computableInPolyTime_invertIntMatRat :
    ComputableInPolyTime (fun t : ℕ × List (List ℤ) => invertIntMatRat t.1 t.2)
      (encPair encUnary encIntTable) (encList (encList encRat)) := by
  unfold invertIntMatRat
  set E := encPair encUnary encIntTable
  have hp : ComputableInPolyTime (fun t : ℕ × List (List ℤ) => t.1) E encUnary := fst _ _
  have htbl : ComputableInPolyTime (fun t : ℕ × List (List ℤ) => intMatToRatTable t.1 t.2)
      E RatTable.enc := computableInPolyTime_intMatToRatTable
  have hcols : ComputableInPolyTime
      (fun t : ℕ × List (List ℤ) =>
        (List.range t.1).map fun j =>
          (ratSolve {
            matrix := intMatToRatTable t.1 t.2
            rhs := (List.range t.1).map fun i => if i = j then (1 : ℚ) else 0
          }).solution.getD [])
      E (encList (encList encRat)) := by
    refine mapWithInput (range.comp hp) ?_
    set E1 := encPair E encUnary
    have hrhs : ComputableInPolyTime
        (fun q : (ℕ × List (List ℤ)) × ℕ =>
          (List.range q.1.1).map fun i => if i = q.2 then (1 : ℚ) else 0)
        E1 (encList encRat) := by
      refine mapWithInput (range.comp (hp.comp (fst E encUnary))) ?_
      have heq : ComputableInPolyTime
          (fun r : ((ℕ × List (List ℤ)) × ℕ) × ℕ => decide (r.2 = r.1.2))
          (encPair E1 encUnary) encBool :=
        (unary_beq (snd E1 encUnary) ((snd E encUnary).comp (fst E1 encUnary))).of_enc_eq
          fun _ => by congr 1
      exact (ite' heq (const (1 : ℚ)) (const (0 : ℚ))).of_enc_eq fun r => by
        congr 1; by_cases h : r.2 = r.1.2 <;> simp [h]
    have hsys : ComputableInPolyTime
        (fun q : (ℕ × List (List ℤ)) × ℕ =>
          LinearSystemInput.mk (intMatToRatTable q.1.1 q.1.2)
            ((List.range q.1.1).map fun i => if i = q.2 then (1 : ℚ) else 0))
        E1 LinearSystemInput.enc :=
      computableInPolyTime_linearSystemInput_mk.comp ((htbl.comp (fst E encUnary)).prod hrhs)
    have hsol : ComputableInPolyTime
        (fun q : (ℕ × List (List ℤ)) × ℕ =>
          (ratSolve (LinearSystemInput.mk (intMatToRatTable q.1.1 q.1.2)
            ((List.range q.1.1).map fun i => if i = q.2 then (1 : ℚ) else 0))).solution)
        E1 (encOption (encList encRat)) :=
      computableInPolyTime_linearSolveResult_solution.comp (ratSolve_computableInPolyTime.comp hsys)
    exact (optionElimWithInput (body := fun _ x => x) hsol (const ([] : List ℚ))
      (snd E1 (encList encRat))).of_enc_eq fun q => by
      congr 1
      cases (ratSolve (LinearSystemInput.mk (intMatToRatTable q.1.1 q.1.2)
        ((List.range q.1.1).map fun i => if i = q.2 then (1 : ℚ) else 0))).solution <;> rfl
  refine mapWithInput (range.comp hp) ?_
  set E1 := encPair E encUnary
  refine mapWithInput (range.comp (hp.comp (fst E encUnary))) ?_
  have hcolj := listGetDWithInput (hcols.comp ((fst E encUnary).comp (fst E1 encUnary)))
    (snd E1 encUnary) []
  exact listGetDWithInput hcolj ((snd E encUnary).comp (fst E1 encUnary)) 0

@[fun_prop]
theorem computableInPolyTime_clearRatMatDenoms :
    ComputableInPolyTime (fun t : ℕ × List (List ℚ) => clearRatMatDenoms t.1 t.2)
      (encPair encUnary (encList (encList encRat))) (encPair encNat encIntTable) := by
  unfold clearRatMatDenoms
  set E := encPair encUnary (encList (encList encRat))
  have hp : ComputableInPolyTime (fun t : ℕ × List (List ℚ) => t.1) E encUnary := fst _ _
  have hR : ComputableInPolyTime (fun t : ℕ × List (List ℚ) => t.2) E (encList (encList encRat)) :=
    snd _ _
  have hMH : ComputableInPolyTime
      (fun t : ℕ × List (List ℚ) =>
        natListProd ((List.range t.1).map fun i =>
          natListProd ((List.range t.1).map fun j => ((t.2.getD i []).getD j 0).den)))
      E encNat := by
    refine computableInPolyTime_natListProd.comp (mapWithInput (range.comp hp) ?_)
    set E1 := encPair E encUnary
    refine computableInPolyTime_natListProd.comp
      (mapWithInput (range.comp (hp.comp (fst E encUnary))) ?_)
    have hrow := listGetDWithInput (hR.comp ((fst E encUnary).comp (fst E1 encUnary)))
      ((snd E encUnary).comp (fst E1 encUnary)) []
    exact rat_den.comp (listGetDWithInput hrow (snd E1 encUnary) 0)
  have hG0 : ComputableInPolyTime
      (fun t : ℕ × List (List ℚ) =>
        let M_H := natListProd ((List.range t.1).map fun i =>
          natListProd ((List.range t.1).map fun j => ((t.2.getD i []).getD j 0).den))
        tabulateTable t.1 t.1 fun i j =>
          let q := (t.2.getD i []).getD j 0
          q.num * ((M_H / q.den : ℕ) : ℤ))
      E encIntTable := by
    refine computableInPolyTime_tabulateTable hp hp ?_
    set ET := encPair (encPair E encUnary) encUnary
    have hctx : ComputableInPolyTime (fun q : TableIndex (ℕ × List (List ℚ)) => q.ctx) ET E :=
      (fst E encUnary).comp (fst (encPair E encUnary) encUnary)
    have hi : ComputableInPolyTime (fun q : TableIndex (ℕ × List (List ℚ)) => q.row) ET encUnary :=
      (snd E encUnary).comp (fst (encPair E encUnary) encUnary)
    have hj : ComputableInPolyTime (fun q : TableIndex (ℕ × List (List ℚ)) => q.col) ET encUnary :=
      snd (encPair E encUnary) encUnary
    have hq := listGetDWithInput (listGetDWithInput (hR.comp hctx) hi []) hj 0
    have hdiv := binary_div.comp ((hMH.comp hctx).prod (rat_den.comp hq))
    exact intBin_mul' (rat_num.comp hq) (intBin_natCast.comp hdiv)
  exact hMH.prod hG0

@[fun_prop]
theorem computableInPolyTime_gramSchmidtG0 :
    ComputableInPolyTime
      (fun t : ℕ × List (List ℤ) × List (List ℤ) => gramSchmidtG0 t.1 t.2.1 t.2.2)
      (encPair encUnary (encPair encIntTable encIntTable)) (encList (encList encRat)) := by
  unfold gramSchmidtG0
  set E := encPair encUnary (encPair encIntTable encIntTable)
  have hp : ComputableInPolyTime (fun t : ℕ × List (List ℤ) × List (List ℤ) => t.1) E encUnary :=
    fst _ _
  have hG : ComputableInPolyTime (fun t : ℕ × List (List ℤ) × List (List ℤ) => t.2.1)
      E encIntTable := (fst _ _).comp (snd _ _)
  have hU : ComputableInPolyTime (fun t : ℕ × List (List ℤ) × List (List ℤ) => t.2.2)
      E encIntTable := (snd _ _).comp (snd _ _)
  refine mapWithInput (range.comp hp) ?_
  set E1 := encPair E encUnary
  have hp1 : ComputableInPolyTime (fun q : (ℕ × List (List ℤ) × List (List ℤ)) × ℕ => q.1.1)
      E1 encUnary := hp.comp (fst E encUnary)
  have hG1 : ComputableInPolyTime (fun q : (ℕ × List (List ℤ) × List (List ℤ)) × ℕ => q.1.2.1)
      E1 encIntTable := hG.comp (fst E encUnary)
  have hU1 : ComputableInPolyTime (fun q : (ℕ × List (List ℤ) × List (List ℤ)) × ℕ => q.1.2.2)
      E1 encIntTable := hU.comp (fst E encUnary)
  have hj1 : ComputableInPolyTime (fun q : (ℕ × List (List ℤ) × List (List ℤ)) × ℕ => q.2)
      E1 encUnary := snd E encUnary
  have hj0 : ComputableInPolyTime (fun q : (ℕ × List (List ℤ) × List (List ℤ)) × ℕ =>
      decide (q.2 = 0)) E1 encBool :=
    (unary_beq hj1 (const 0)).of_enc_eq fun _ => by congr 1
  have hthen : ComputableInPolyTime
      (fun q : (ℕ × List (List ℤ) × List (List ℤ)) × ℕ =>
        (List.range q.1.1).map fun c => (rowEntry q.1.2.2 0 c : ℚ))
      E1 (encList encRat) := by
    refine mapWithInput (range.comp hp1) ?_
    exact rat_intCast.comp
      (computableInPolyTime_rowEntry (hU1.comp (fst E1 encUnary)) (const 0) (snd E1 encUnary))
  have helse : ComputableInPolyTime
      (fun q : (ℕ × List (List ℤ) × List (List ℤ)) × ℕ =>
        let Mj : RatTable := {
          numRows := q.2
          numCols := q.2
          rows := (List.range q.2).map fun m => (List.range q.2).map fun l =>
            (intQuadFormBilin q.1.1 q.1.2.1 (q.1.2.2.getD m []) (q.1.2.2.getD l []) : ℚ)
        }
        let rhs : List ℚ := (List.range q.2).map fun m =>
          (intQuadFormBilin q.1.1 q.1.2.1 (q.1.2.2.getD m []) (q.1.2.2.getD q.2 []) : ℚ)
        let cs := (ratSolve { matrix := Mj, rhs := rhs }).solution.getD []
        (List.range q.1.1).map fun coord =>
          (rowEntry q.1.2.2 q.2 coord : ℚ) -
            ratListSum ((List.range q.2).map fun l => cs.getD l 0 * (rowEntry q.1.2.2 l coord : ℚ)))
      E1 (encList encRat) := by
    have hMrows : ComputableInPolyTime
        (fun q : (ℕ × List (List ℤ) × List (List ℤ)) × ℕ =>
          (List.range q.2).map fun m => (List.range q.2).map fun l =>
            (intQuadFormBilin q.1.1 q.1.2.1 (q.1.2.2.getD m []) (q.1.2.2.getD l []) : ℚ))
        E1 (encList (encList encRat)) := by
      refine mapWithInput (range.comp hj1) ?_
      set E2 := encPair E1 encUnary
      refine mapWithInput (range.comp (hj1.comp (fst E1 encUnary))) ?_
      have hp3 := hp1.comp ((fst E1 encUnary).comp (fst E2 encUnary))
      have hG3 := hG1.comp ((fst E1 encUnary).comp (fst E2 encUnary))
      have hU3 := hU1.comp ((fst E1 encUnary).comp (fst E2 encUnary))
      have hum := listGetDWithInput hU3 ((snd E1 encUnary).comp (fst E2 encUnary)) []
      have hul := listGetDWithInput hU3 (snd E2 encUnary) []
      exact rat_intCast.comp
        (computableInPolyTime_intQuadFormBilin.comp ((hp3.prod hG3).prod (hum.prod hul)))
    have hMj : ComputableInPolyTime
        (fun q : (ℕ × List (List ℤ) × List (List ℤ)) × ℕ =>
          Cslib.RowTable.mk q.2 q.2 ((List.range q.2).map fun m => (List.range q.2).map fun l =>
            (intQuadFormBilin q.1.1 q.1.2.1 (q.1.2.2.getD m []) (q.1.2.2.getD l []) : ℚ)))
        E1 RatTable.enc :=
      computableInPolyTime_rowTable_mk.comp ((hj1.prod hj1).prod hMrows)
    have hrhs : ComputableInPolyTime
        (fun q : (ℕ × List (List ℤ) × List (List ℤ)) × ℕ =>
          (List.range q.2).map fun m =>
            (intQuadFormBilin q.1.1 q.1.2.1 (q.1.2.2.getD m []) (q.1.2.2.getD q.2 []) : ℚ))
        E1 (encList encRat) := by
      refine mapWithInput (range.comp hj1) ?_
      have hp2 := hp1.comp (fst E1 encUnary)
      have hG2 := hG1.comp (fst E1 encUnary)
      have hU2 := hU1.comp (fst E1 encUnary)
      have hum := listGetDWithInput hU2 (snd E1 encUnary) []
      have huj := listGetDWithInput hU2 (hj1.comp (fst E1 encUnary)) []
      exact rat_intCast.comp
        (computableInPolyTime_intQuadFormBilin.comp ((hp2.prod hG2).prod (hum.prod huj)))
    have hcs : ComputableInPolyTime
        (fun q : (ℕ × List (List ℤ) × List (List ℤ)) × ℕ =>
          (ratSolve {
            matrix := Cslib.RowTable.mk q.2 q.2
              ((List.range q.2).map fun m => (List.range q.2).map fun l =>
                (intQuadFormBilin q.1.1 q.1.2.1 (q.1.2.2.getD m []) (q.1.2.2.getD l []) : ℚ))
            rhs := (List.range q.2).map fun m =>
              (intQuadFormBilin q.1.1 q.1.2.1 (q.1.2.2.getD m []) (q.1.2.2.getD q.2 []) : ℚ)
          }).solution.getD [])
        E1 (encList encRat) := by
      have hsol := computableInPolyTime_linearSolveResult_solution.comp
        (ratSolve_computableInPolyTime.comp
          (computableInPolyTime_linearSystemInput_mk.comp (hMj.prod hrhs)))
      exact (optionElimWithInput (body := fun _ x => x) hsol (const ([] : List ℚ))
        (snd E1 (encList encRat))).of_enc_eq fun q => by
        congr 1; dsimp only [Function.comp_apply]
        cases (ratSolve {
          matrix := Cslib.RowTable.mk q.2 q.2
            ((List.range q.2).map fun m => (List.range q.2).map fun l =>
              (intQuadFormBilin q.1.1 q.1.2.1 (q.1.2.2.getD m []) (q.1.2.2.getD l []) : ℚ))
          rhs := (List.range q.2).map fun m =>
            (intQuadFormBilin q.1.1 q.1.2.1 (q.1.2.2.getD m []) (q.1.2.2.getD q.2 []) : ℚ)
        }).solution <;> rfl
    refine mapWithInput (range.comp hp1) ?_
    set E2 := encPair E1 encUnary
    have hUjc := rat_intCast.comp
      (computableInPolyTime_rowEntry (hU1.comp (fst E1 encUnary)) (hj1.comp (fst E1 encUnary))
        (snd E1 encUnary))
    have hsum : ComputableInPolyTime
        (fun r : ((ℕ × List (List ℤ) × List (List ℤ)) × ℕ) × ℕ =>
          ratListSum ((List.range r.1.2).map fun l =>
            ((ratSolve {
              matrix := Cslib.RowTable.mk r.1.2 r.1.2
                ((List.range r.1.2).map fun m => (List.range r.1.2).map fun l' =>
                  (intQuadFormBilin r.1.1.1 r.1.1.2.1 (r.1.1.2.2.getD m [])
                    (r.1.1.2.2.getD l' []) : ℚ))
              rhs := (List.range r.1.2).map fun m =>
                (intQuadFormBilin r.1.1.1 r.1.1.2.1 (r.1.1.2.2.getD m [])
                  (r.1.1.2.2.getD r.1.2 []) : ℚ)
            }).solution.getD []).getD l 0 * (rowEntry r.1.1.2.2 l r.2 : ℚ)))
        E2 encRat := by
      refine computableInPolyTime_ratListSum.comp
        (mapWithInput (range.comp (hj1.comp (fst E1 encUnary))) ?_)
      have hcl := listGetDWithInput (hcs.comp ((fst E1 encUnary).comp (fst E2 encUnary)))
        (snd E2 encUnary) 0
      have hUlc := rat_intCast.comp
        (computableInPolyTime_rowEntry (hU1.comp ((fst E1 encUnary).comp (fst E2 encUnary)))
          (snd E2 encUnary) ((snd E1 encUnary).comp (fst E2 encUnary)))
      exact rat_mul' hcl hUlc
    exact rat_sub' hUjc hsum
  exact (ite' hj0 hthen helse).of_enc_eq fun q => by
    congr 1; by_cases h : q.2 = 0 <;> simp [h]

end PolyTimeLinAlg

/-! ### Semantic characterization lemmas -/

theorem natListProd_eq (l : List ℕ) : natListProd l = l.foldl (· * ·) 1 := rfl

theorem ratDotProduct_eq_sum (p : ℕ) (u v : List ℚ) :
    ratDotProduct p u v =
      ratListSum ((List.range p).map fun i => u.getD i 0 * v.getD i 0) := rfl

theorem ratMatVecInt_eq (p : ℕ) (G : List (List ℤ)) (x : List ℚ) :
    ratMatVecInt p G x =
      (List.range p).map fun i =>
        ratListSum ((List.range p).map fun j => (rowEntry G i j : ℚ) * x.getD j 0) := rfl

theorem ratQuadFormInt_eq_dot (p : ℕ) (G : List (List ℤ)) (x y : List ℚ) :
    ratQuadFormInt p G x y = ratDotProduct p x (ratMatVecInt p G y) := rfl

theorem intQuadFormBilin_eq_dot (p : ℕ) (G : List (List ℤ)) (u v : List ℤ) :
    intQuadFormBilin p G u v = ListMatrix.dotProduct p u (intMatVec p G v) := rfl

@[simp] theorem intMatToRatTable_numRows (p : ℕ) (M : List (List ℤ)) :
    (intMatToRatTable p M).numRows = p := rfl
@[simp] theorem intMatToRatTable_numCols (p : ℕ) (M : List (List ℤ)) :
    (intMatToRatTable p M).numCols = p := rfl
@[simp] theorem intMatToRatTable_rows (p : ℕ) (M : List (List ℤ)) :
    (intMatToRatTable p M).rows =
      (List.range p).map fun i => (List.range p).map fun j => (rowEntry M i j : ℚ) := rfl

theorem invertIntMatRat_eq (p : ℕ) (M : List (List ℤ)) :
    invertIntMatRat p M =
      let tbl := intMatToRatTable p M
      let cols := (List.range p).map fun j =>
        let rhs := (List.range p).map fun i => if i = j then (1 : ℚ) else 0
        (ratSolve { matrix := tbl, rhs := rhs }).solution.getD []
      (List.range p).map fun i => (List.range p).map fun j => (cols.getD j []).getD i 0 := rfl

theorem clearRatMatDenoms_eq (p : ℕ) (R : List (List ℚ)) :
    clearRatMatDenoms p R =
      let M_H := natListProd ((List.range p).map fun i =>
        natListProd ((List.range p).map fun j => ((R.getD i []).getD j 0).den))
      let G0 := tabulateTable p p fun i j =>
        let q := (R.getD i []).getD j 0
        q.num * ((M_H / q.den : ℕ) : ℤ)
      (M_H, G0) := rfl

theorem gramSchmidtG0_eq (p : ℕ) (G0 U : List (List ℤ)) :
    gramSchmidtG0 p G0 U =
      (List.range p).map fun j =>
        if j = 0 then
          (List.range p).map fun c => (rowEntry U 0 c : ℚ)
        else
          let Mj : RatTable := {
            numRows := j
            numCols := j
            rows := (List.range j).map fun m => (List.range j).map fun l =>
              (intQuadFormBilin p G0 (U.getD m []) (U.getD l []) : ℚ)
          }
          let rhs : List ℚ := (List.range j).map fun m =>
            (intQuadFormBilin p G0 (U.getD m []) (U.getD j []) : ℚ)
          let cs := (ratSolve { matrix := Mj, rhs := rhs }).solution.getD []
          (List.range p).map fun coord =>
            (rowEntry U j coord : ℚ) -
              ratListSum ((List.range j).map fun l =>
                cs.getD l 0 * (rowEntry U l coord : ℚ)) := rfl

theorem subIntRow_eq (p : ℕ) (U : List (List ℤ)) (i j : ℕ) (r : ℤ) :
    subIntRow p U i j r =
      tabulateTable p p fun a b =>
        if a = i then rowEntry U i b - r * rowEntry U j b else rowEntry U a b := rfl

theorem swapIntRows_eq (p : ℕ) (U : List (List ℤ)) (i j : ℕ) :
    swapIntRows p U i j =
      tabulateTable p p fun a b =>
        if a = i then rowEntry U j b else if a = j then rowEntry U i b else rowEntry U a b := rfl

theorem tableEntriesBounded_eq (maxEntry : ℕ) (U : List (List ℤ)) :
    tableEntriesBounded maxEntry U =
      U.all fun row => row.all fun z => decide (z.natAbs ≤ maxEntry) := rfl

theorem reduceRowG0Step_eq (par : ReduceRowParams) (st : ReduceRowState) :
    reduceRowG0Step par st =
      if !st.ok || decide (st.rem = 0) then st
      else
        let j := st.rem - 1
        let gj := par.gs.getD j []
        let den := ratQuadFormInt par.dim par.gram gj gj
        if den = 0 then { st with ok := false }
        else
          let uiQ := (List.range par.dim).map fun c => (rowEntry st.basis par.rowIdx c : ℚ)
          let num := ratQuadFormInt par.dim par.gram uiQ gj
          let r := ratRound (num / den)
          let Unew := subIntRow par.dim st.basis par.rowIdx j r
          if tableEntriesBounded par.maxEntry Unew then
            { rem := j, ok := true, basis := Unew }
          else
            { st with ok := false } := rfl

theorem reduceRowG0_eq (p : ℕ) (G0 : List (List ℤ)) (G : List (List ℚ)) (maxEntry k : ℕ)
    (U : List (List ℤ)) :
    reduceRowG0 p G0 G maxEntry k U =
      let par : ReduceRowParams :=
        { dim := p, gram := G0, gs := G, maxEntry := maxEntry, rowIdx := k }
      let final := (reduceRowG0Step par)^[k] { rem := k, ok := true, basis := U }
      (final.ok, final.basis) := rfl

theorem gramLLLStep_eq (par : LLLParams) (st : LLLState) :
    gramLLLStep par st =
      if !st.active then st
      else if !decide (st.stage < par.dim) then { st with active := false }
      else if st.stage = 0 then { st with stage := 1 }
      else
        let k := st.stage
        let G := gramSchmidtG0 par.dim par.gram st.basis
        let res := reduceRowG0 par.dim par.gram G par.maxEntry k st.basis
        if !res.1 then { st with active := false, ok := false }
        else
          let U1 := res.2
          let gPrev := G.getD (k - 1) []
          let gCurr := G.getD k []
          let nPrev := ratQuadFormInt par.dim par.gram gPrev gPrev
          let nCurr := ratQuadFormInt par.dim par.gram gCurr gCurr
          if nPrev = 0 then { st with active := false, ok := false }
          else
            let ukQ := (List.range par.dim).map fun c => (rowEntry U1 k c : ℚ)
            let mu := ratQuadFormInt par.dim par.gram ukQ gPrev / nPrev
            if decide ((3 / 4 : ℚ) * nPrev ≤ nCurr + mu * mu * nPrev) then
              { active := true, ok := true, stage := k + 1, basis := U1 }
            else
              { active := true, ok := true, stage := k - 1,
                basis := swapIntRows par.dim U1 (k - 1) k } := rfl

theorem identityIntTable_eq (p : ℕ) :
    identityIntTable p = tabulateTable p p fun i j => if i = j then 1 else 0 := rfl

theorem diagAbsSum_eq (p : ℕ) (M : List (List ℤ)) :
    diagAbsSum p M = 1 + natListSum ((List.range p).map fun i => (rowEntry M i i).natAbs) := rfl

theorem lllBoundExp_eq (p : ℕ) (Qint G0 : List (List ℤ)) :
    lllBoundExp p Qint G0 =
      (diagAbsSum p Qint).size + 5 * p + 3 * p * (diagAbsSum p G0).size + 12 := rfl

theorem lllSteps_eq (p : ℕ) (G0 : List (List ℤ)) :
    lllSteps p G0 = p + 2 * (3 * ((diagAbsSum p G0).size + 1) * (p * p) + 1) := rfl

theorem babaiStep_eq (par : BabaiParams) (st : BabaiState) :
    babaiStep par st =
      if !st.ok || decide (st.rem = 0) then st
      else
        let j := st.rem - 1
        let gj := par.gs.getD j []
        let den := (par.scale : ℚ) * ratQuadFormInt par.dim par.gram gj gj
        if den = 0 then { st with ok := false }
        else
          let rInt : List ℚ := (List.range par.dim).map fun i =>
            ((par.center.getD i 0 - (par.scale : ℤ) * st.z.getD i 0 : ℤ) : ℚ)
          let num := ratQuadFormInt par.dim par.gram rInt gj
          let ej := ratRound (num / den)
          let zNew : List ℤ := (List.range par.dim).map fun i =>
            st.z.getD i 0 + ej * rowEntry par.basisU j i
          if zNew.all fun val => decide (val.natAbs ≤ par.maxEntry) then
            { rem := j, ok := true, z := zNew }
          else
            { st with ok := false } := rfl

theorem babaiBoundExp_eq (p S : ℕ) (Qint G0 : List (List ℤ)) (cint : List ℤ) :
    babaiBoundExp p S Qint G0 cint =
      let cSum := 1 + natListSum ((List.range p).map fun i => (cint.getD i 0).natAbs)
      (diagAbsSum p Qint).size + (diagAbsSum p G0).size * (p + 2) + 2 * cSum.size + S.size +
        4 * p + 20 := rfl

theorem latticeReduceAndRound_eq (inp : LatticeInput) :
    latticeReduceAndRound inp =
      let p := inp.dim
      let Qinv := invertIntMatRat p inp.shape
      let (_, G0) := clearRatMatDenoms p Qinv
      let U := gramLLL p inp.shape G0
      let G := gramSchmidtG0 p G0 U
      let Uinv := invertIntMatRat p U
      let V := tabulateTable p p fun i j => ((Uinv.getD j []).getD i 0).num
      let bPar : BabaiParams := {
        dim := p
        scale := inp.scale
        gram := G0
        basisU := U
        gs := G
        center := inp.center
        maxEntry := 2 ^ babaiBoundExp p inp.scale inp.shape G0 inp.center
      }
      let bInit : BabaiState := { rem := p, ok := true, z := List.replicate p 0 }
      let z := ((babaiStep bPar)^[p] bInit).z
      let w := V.getD (p - 1) []
      let wcFloor := intDivPos (ListMatrix.dotProduct p w inp.center) inp.scale
      let rad : ℤ := ((2 * p * 2 ^ p : ℕ) : ℤ)
      { candidate := z, basisU := U, dualV := V, kLo := wcFloor - rad,
        kHi := wcFloor + rad + 1 } := rfl

end Papers.arxiv_2410_14272
