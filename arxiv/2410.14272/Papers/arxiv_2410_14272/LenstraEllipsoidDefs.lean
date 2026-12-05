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

public import CslibFrontier.Computability.Complexity.Problems.GeneralIntegerProgramming
public import CslibFrontier.Computability.PolyTime.Int.Table
public import Papers.arxiv_2410_14272.LenstraEllipsoidMath
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Shallow-Cut Ellipsoid Algorithm: Definitions and Polynomial-Time Complexity

This module defines the exact-integer fixed-denominator dyadic shallow-cut ellipsoid rounding
procedure `shallowCutEllipsoid` together with its supporting polynomial-time integer arithmetic
(`intDivPos`, `natSqrtFloor`) and proves `ComputableInPolyTime` on multi-tape Turing machines.
Soundness and completeness are proved in `Papers.arxiv_2410_14272.LenstraEllipsoidProof`.

## Main definitions

* `Papers.arxiv_2410_14272.intDivPos`, `natSqrtFloor`: exact floor division and integer square
  root.
* `Papers.arxiv_2410_14272.EllipsoidInput`, `encEllipsoidInput`, `EllipsoidParams`,
  `EllipsoidState`, `ellipsoidInit`, `ellipsoidStep`, `shallowCutEllipsoid`.
* `Papers.arxiv_2410_14272.fattenedPolytope`, `toRealVec`, `toRealMat`: real geometric
  interpretations.

## Main results

* `Papers.arxiv_2410_14272.intDivPos_spec`, `intDivPos_real_bounds`,
  `computableInPolyTime_intDivPos`.
* `Papers.arxiv_2410_14272.natSqrtFloor_spec`, `computableInPolyTime_natSqrtFloor`.
* `Papers.arxiv_2410_14272.computableInPolyTime_shallowCutEllipsoid`.
-/

public section

namespace Papers.arxiv_2410_14272

open Cslib Cslib.Complexity Matrix Mathlib.Tactic.Matrix Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.Complexity.IntegerProgram

/-! ### Polynomial-time integer floor division and square root -/

/-- Exact floor division `⌊z / d⌋` of an integer `z` by a positive natural number `d`. -/
def intDivPos (z : ℤ) (d : ℕ) : ℤ :=
  if z < 0 then -((((-z).toNat + d - 1) / d : ℕ) : ℤ) else ((z.toNat / d : ℕ) : ℤ)

/-- Floor division specification: `d * intDivPos z d ≤ z < d * (intDivPos z d + 1)`. -/
theorem intDivPos_spec (z : ℤ) {d : ℕ} (hd : 0 < d) :
    (d : ℤ) * intDivPos z d ≤ z ∧ z < (d : ℤ) * (intDivPos z d + 1) := by
  unfold intDivPos
  split_ifs with hz
  · have hpos : 0 < -z := by omega
    set m : ℕ := (-z).toNat
    have hm : (m : ℤ) = -z := Int.toNat_of_nonneg hpos.le
    have hm_pos : 1 ≤ m := by omega
    set q : ℕ := (m + d - 1) / d
    have hq1 : q * d ≤ m + d - 1 := Nat.div_mul_le_self (m + d - 1) d
    have hq2 : m + d - 1 < q * d + d := Nat.lt_div_mul_add (a := m + d - 1) hd
    have h1 : m ≤ q * d := by omega
    have h2 : q * d < m + d := by omega
    have h1Z : (m : ℤ) ≤ (q : ℤ) * (d : ℤ) := by exact_mod_cast h1
    have h2Z : (q : ℤ) * (d : ℤ) < (m : ℤ) + (d : ℤ) := by exact_mod_cast h2
    constructor <;> nlinarith
  · set m : ℕ := z.toNat
    have hm : (m : ℤ) = z := Int.toNat_of_nonneg (by omega)
    set q : ℕ := m / d
    have hq1 : q * d ≤ m := Nat.div_mul_le_self m d
    have hq2 : m < q * d + d := Nat.lt_div_mul_add (a := m) hd
    have h1Z : (q : ℤ) * (d : ℤ) ≤ (m : ℤ) := by exact_mod_cast hq1
    have h2Z : (m : ℤ) < (q : ℤ) * (d : ℤ) + (d : ℤ) := by exact_mod_cast hq2
    constructor <;> nlinarith

/-- Real error bound for `intDivPos`: `z / d - 1 < intDivPos z d ≤ z / d`. -/
theorem intDivPos_real_bounds (z : ℤ) {d : ℕ} (hd : 0 < d) :
    (z : ℝ) / (d : ℝ) - 1 < (intDivPos z d : ℝ) ∧ (intDivPos z d : ℝ) ≤ (z : ℝ) / (d : ℝ) := by
  have ⟨h1, h2⟩ := intDivPos_spec z hd
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1R : (d : ℝ) * (intDivPos z d : ℝ) ≤ (z : ℝ) := by exact_mod_cast h1
  have h2R : (z : ℝ) < (d : ℝ) * ((intDivPos z d : ℝ) + 1) := by exact_mod_cast h2
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hdR]; linarith
  · rw [le_div_iff₀ hdR]; linarith

/-- `intDivPos` is computable in polynomial time on binary encodings. -/
@[fun_prop]
theorem computableInPolyTime_intDivPos :
    ComputableInPolyTime (fun p : ℤ × ℕ => intDivPos p.1 p.2)
      (encPair encIntBin encNat) encIntBin := by
  unfold intDivPos
  have hcond : ComputableInPolyTime (fun p : ℤ × ℕ => decide (p.1 < 0))
      (encPair encIntBin encNat) encBool :=
    intBin_isNeg.comp (fst encIntBin encNat)
  have hneg : ComputableInPolyTime
      (fun p : ℤ × ℕ => -((((-p.1).toNat + p.2 - 1) / p.2 : ℕ) : ℤ))
      (encPair encIntBin encNat) encIntBin := by
    have h1 : ComputableInPolyTime (fun p : ℤ × ℕ => (-p.1).toNat)
        (encPair encIntBin encNat) encNat :=
      intBin_toNat.comp (intBin_neg.comp (fst encIntBin encNat))
    have h2 : ComputableInPolyTime (fun p : ℤ × ℕ => ((-p.1).toNat + p.2 - 1) / p.2)
        (encPair encIntBin encNat) encNat :=
      binary_div' (binary_sub' (binary_add' h1 (snd encIntBin encNat)) (const 1))
        (snd encIntBin encNat)
    exact intBin_neg.comp (intBin_natCast.comp h2)
  have hpos : ComputableInPolyTime (fun p : ℤ × ℕ => ((p.1.toNat / p.2 : ℕ) : ℤ))
      (encPair encIntBin encNat) encIntBin :=
    intBin_natCast.comp
      (binary_div' (intBin_toNat.comp (fst encIntBin encNat)) (snd encIntBin encNat))
  exact (ite' hcond hneg hpos).of_enc_eq fun p => by
    congr 1; simp

/-- One bit-refinement step for integer square root. -/
def natSqrtStep (n : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let b := st.1 - 1
  let cand := st.2 + 2 ^ b
  if cand * cand ≤ n then (b, cand) else (b, st.2)

/-- Exact integer square root `⌊√n⌋` via bit-by-bit binary search over `n.size` bits. -/
def natSqrtFloor (n : ℕ) : ℕ :=
  ((natSqrtStep n)^[n.size] (n.size, 0)).2

private theorem natSqrtStep_iter_spec (n : ℕ) :
    ∀ k ≤ n.size,
      let st := (natSqrtStep n)^[k] (n.size, 0)
      st.1 + k = n.size ∧ st.2 * st.2 ≤ n ∧ n < (st.2 + 2 ^ st.1) * (st.2 + 2 ^ st.1) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp, by simp, ?_⟩
    have hlt : n < 2 ^ n.size := Nat.lt_size_self n
    have hsq : 2 ^ n.size ≤ 2 ^ n.size * 2 ^ n.size :=
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n.size)
    simpa using hlt.trans_le hsq
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3⟩ := ih (Nat.le_of_succ_le hk)
    rw [Function.iterate_succ_apply']
    set st := (natSqrtStep n)^[k] (n.size, 0)
    have hb_pos : 1 ≤ st.1 := by omega
    have hpow : 2 ^ st.1 = 2 ^ (st.1 - 1) + 2 ^ (st.1 - 1) := by
      have : st.1 = (st.1 - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      omega
    unfold natSqrtStep
    dsimp only
    split_ifs with hcand
    · refine ⟨by omega, hcand, ?_⟩
      have heq : st.2 + 2 ^ (st.1 - 1) + 2 ^ (st.1 - 1) = st.2 + 2 ^ st.1 := by omega
      rwa [heq]
    · exact ⟨by omega, h2, Nat.lt_of_not_ge hcand⟩

/-- Specification of `natSqrtFloor`: `s^2 ≤ n < (s + 1)^2`. -/
theorem natSqrtFloor_spec (n : ℕ) :
    natSqrtFloor n * natSqrtFloor n ≤ n ∧ n < (natSqrtFloor n + 1) * (natSqrtFloor n + 1) := by
  have ⟨h1, h2, h3⟩ := natSqrtStep_iter_spec n n.size le_rfl
  have h0 : ((natSqrtStep n)^[n.size] (n.size, 0)).1 = 0 := by omega
  rw [h0, pow_zero] at h3
  exact ⟨h2, h3⟩

/-- `natSqrtFloor` is computable in polynomial time on binary natural numbers. -/
@[fun_prop]
theorem computableInPolyTime_natSqrtFloor :
    ComputableInPolyTime natSqrtFloor encNat encNat := by
  have hstep : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => natSqrtStep p.1 p.2)
      (encPair encNat (encPair encUnary encNat)) (encPair encUnary encNat) := by
    unfold natSqrtStep
    have hb : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.1 - 1)
        (encPair encNat (encPair encUnary encNat)) encUnary :=
      unary_sub' ((fst encUnary encNat).comp (snd encNat (encPair encUnary encNat))) (const 1)
    have hpow : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => 2 ^ (p.2.1 - 1))
        (encPair encNat (encPair encUnary encNat)) encNat :=
      binary_two_pow.comp hb
    have hcand : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.2 + 2 ^ (p.2.1 - 1))
        (encPair encNat (encPair encUnary encNat)) encNat :=
      binary_add' ((snd encUnary encNat).comp (snd encNat (encPair encUnary encNat))) hpow
    have hsq : ComputableInPolyTime
        (fun p : ℕ × (ℕ × ℕ) => (p.2.2 + 2 ^ (p.2.1 - 1)) * (p.2.2 + 2 ^ (p.2.1 - 1)))
        (encPair encNat (encPair encUnary encNat)) encNat :=
      binary_mul.comp (hcand.prod hcand)
    have hcond : ComputableInPolyTime
        (fun p : ℕ × (ℕ × ℕ) =>
          decide ((p.2.2 + 2 ^ (p.2.1 - 1)) * (p.2.2 + 2 ^ (p.2.1 - 1)) ≤ p.1))
        (encPair encNat (encPair encUnary encNat)) encBool := by
      have hgt := binary_lt' (fst encNat (encPair encUnary encNat)) hsq
      exact (bool_not.comp hgt).of_enc_eq fun p => by
        congr 1; dsimp only [Function.comp_apply]; rw [← decide_not]; congr 1
        exact propext not_lt.symm
    have hthen := hb.prod hcand
    have helse := hb.prod ((snd encUnary encNat).comp (snd encNat (encPair encUnary encNat)))
    exact (ite' hcond hthen helse).of_enc_eq fun p => by congr 1; simp
  have hloop := iterateWith_spec (encIn := encNat) (encState := encPair encUnary encNat)
    (encPar := encNat) (par := id) (count := Nat.size)
    (init := fun n => (n.size, 0)) (step := natSqrtStep)
    id' binary_size (binary_size.prod (const 0)) hstep
    (fun n i st => st.1 + i = n.size ∧ st.2 * st.2 ≤ n)
    (fun n => ⟨by simp, by simp⟩)
    (fun n i st _ ⟨h1, h2⟩ => by
      unfold natSqrtStep; dsimp only
      split_ifs with hcand
      · exact ⟨by omega, hcand⟩
      · exact ⟨by omega, h2⟩)
    (size := fun n => 3 * (encNat n).length + 4)
    (by growth_poly)
    (fun n i st _ ⟨h1, h2⟩ => by
      have hle : st.2 ≤ n := by
        rcases Nat.eq_zero_or_pos st.2 with h0 | hpos
        · omega
        · exact (Nat.le_mul_of_pos_right st.2 hpos).trans h2
      have hsz : (encNat st.2).length ≤ (encNat n).length := length_encNat_mono hle
      have hsz1 : st.1 ≤ (encNat n).length := by
        rw [length_encNat_eq_size]; omega
      have hu : (encUnary st.1).length = st.1 := List.length_replicate
      rw [length_encPair, hu]
      omega)
  exact (snd encUnary encNat).comp hloop.1

/-! ### Dyadic shallow-cut ellipsoid input, state, and step -/

/-- Input to the finite-precision dyadic shallow-cut ellipsoid algorithm: dimension `dim ≥ 2`,
integer linear inequalities `A x ≤ b` (defining the fattened polytope `A x ≤ b + 1/2`), outer
radius exponent `expR` (`R = 2^expR`), and inner ball radius exponent `expMin`
(`r₀ = 2^(-expMin)`). -/
structure EllipsoidInput where
  /-- Ambient dimension `p` (encoded in unary). -/
  dim : ℕ
  /-- Integer inequality constraints `A x ≤ b`. -/
  constraints : List IntegerProgram.Inequality
  /-- Outer Euclidean ball radius exponent (`R = 2^expR`, unary). -/
  expR : ℕ
  /-- Inner Euclidean ball radius exponent (`r₀ = 2^(-expMin)`, unary). -/
  expMin : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `EllipsoidInput`. -/
enc_structure encEllipsoidInput : EllipsoidInput where
  dim : encUnary,
  constraints : (encList IntegerProgram.encInequality),
  expR : encUnary,
  expMin : encUnary

/-- Combined bit-range parameter `W = expR + expMin + 1 ≥ 1`. -/
@[expose] def ellipsoidW (inp : EllipsoidInput) : ℕ := inp.expR + inp.expMin + 1

/-- Dyadic precision exponent `q = 60 W + 6 p + 20`. -/
@[expose] def ellipsoidPrec (inp : EllipsoidInput) : ℕ :=
  60 * ellipsoidW inp + 6 * inp.dim + 20

/-- Maximum iteration count `N = 32 p² W + 1`. -/
@[expose] def ellipsoidSteps (inp : EllipsoidInput) : ℕ :=
  32 * inp.dim * inp.dim * ellipsoidW inp + 1

/-- Per-entry magnitude exponent guard `q + 98 W + p + 10`. -/
@[expose] def ellipsoidBoundExp (inp : EllipsoidInput) : ℕ :=
  ellipsoidPrec inp + 98 * ellipsoidW inp + inp.dim + 10

/-- Real fattened polytope `K_{1/2} = {x ∈ ℝᵖ | ∀ c ∈ cs, c.coeffs · x ≤ c.rhs + 1/2}`. -/
@[expose] def fattenedPolytope (p : ℕ) (cs : List IntegerProgram.Inequality) : Set (Fin p → ℝ) :=
  {x | ∀ c ∈ cs, (∑ j : Fin p, (c.coeffs.getD j.val 0 : ℝ) * x j) ≤ (c.rhs : ℝ) + 1 / 2}

/-- Scaled real vector interpretation `cint / S` of an integer coordinate list. -/
@[expose] noncomputable def toRealVec (p S : ℕ) (c : List ℤ) : Fin p → ℝ :=
  fun i => (c.getD i.val 0 : ℝ) / (S : ℝ)

/-- Scaled real matrix interpretation `Qint / S` of an integer row table. -/
@[expose] noncomputable def toRealMat (p S : ℕ) (Q : List (List ℤ)) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => (rowEntry Q i.val j.val : ℝ) / (S : ℝ)

/-- Integer matrix-vector product `(Q *ᵥ a)` on row-table representations. -/
@[expose] def intMatVec (p : ℕ) (Q : List (List ℤ)) (a : List ℤ) : List ℤ :=
  (List.range p).map fun i => ListMatrix.dotProduct p (Q.getD i []) a

/-- Integer quadratic form `aᵀ Q a` on row-table representations. -/
@[expose] def intQuadForm (p : ℕ) (Q : List (List ℤ)) (a : List ℤ) : ℤ :=
  ListMatrix.dotProduct p a (intMatVec p Q a)

theorem intMatVec_getD (p : ℕ) (Q : List (List ℤ)) (a : List ℤ) {i : ℕ} (hi : i < p) :
    (intMatVec p Q a).getD i 0 = ∑ j : Fin p, rowEntry Q i j.val * a.getD j.val 0 := by
  unfold intMatVec
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some, ListMatrix.dotProduct_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [rowEntry, ofList_apply]

theorem intQuadForm_eq_real (p S : ℕ) (hS : 0 < S) (Q : List (List ℤ)) (a : List ℤ) :
    let aR : Fin p → ℝ := fun j => (a.getD j.val 0 : ℝ)
    (intQuadForm p Q a : ℝ) / (S : ℝ) = aR ⬝ᵥ (toRealMat p S Q *ᵥ aR) := by
  intro aR
  have hS0 : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  unfold intQuadForm
  rw [ListMatrix.dotProduct_eq]
  simp only [dotProduct, mulVec, toRealMat, aR, ofList_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intMatVec_getD p Q a i.isLt]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp [hS0]

/-- Exact integer test for whether `ineq` violates `(1 / (4 p)) E(Q, c) ⊆ {a · x ≤ b + 1/2}`. -/
@[expose] def constraintViolated (p S : ℕ) (Q : List (List ℤ)) (c : List ℤ)
    (ineq : IntegerProgram.Inequality) : Bool :=
  let ac := ListMatrix.dotProduct p ineq.coeffs c
  let slack := (2 * ineq.rhs + 1) * (S : ℤ) - 2 * ac
  let qa := intQuadForm p Q ineq.coeffs
  decide (slack < 0) || decide ((4 * (p * p : ℕ) : ℤ) * (slack * slack) < (S : ℤ) * qa)

/-- Internal state of the dyadic shallow-cut ellipsoid loop. -/
structure EllipsoidState where
  /-- Whether the loop is still iterating. -/
  active : Bool
  /-- Whether a valid rounding ellipsoid `(1/(4p)) E(Q, c) ⊆ K_{1/2}` has been found. -/
  found : Bool
  /-- Integer scaled shape matrix `Qint` (`p × p`, symmetric). -/
  shape : List (List ℤ)
  /-- Integer scaled center vector `cint` (length `p`). -/
  center : List ℤ
  deriving DecidableEq, Repr

/-- Binary encoding of `EllipsoidState`. -/
enc_structure encEllipsoidState : EllipsoidState where
  active : encBool,
  found : encBool,
  shape : encIntTable,
  center : (encList encIntBin)

/-- Precomputed integer constants passed into each shallow-cut ellipsoid iteration. -/
structure EllipsoidParams where
  /-- Ambient dimension `p` (unary). -/
  dim : ℕ
  /-- Inequalities `A x ≤ b`. -/
  constraints : List IntegerProgram.Inequality
  /-- Fixed dyadic scale `S = 2^q` (binary). -/
  scale : ℕ
  /-- Minimum quadratic-form threshold `S * r₀² = 2^(q - 2 * expMin)` (binary). -/
  minQuad : ℕ
  /-- Per-entry magnitude bound `2^ellipsoidBoundExp` (binary). -/
  maxEntry : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `EllipsoidParams`. -/
enc_structure encEllipsoidParams : EllipsoidParams where
  dim : encUnary,
  constraints : (encList IntegerProgram.encInequality),
  scale : encNat,
  minQuad : encNat,
  maxEntry : encNat

/-- Compute `EllipsoidParams` from `EllipsoidInput`. -/
@[expose] def mkEllipsoidParams (inp : EllipsoidInput) : EllipsoidParams where
  dim := inp.dim
  constraints := inp.constraints
  scale := 2 ^ ellipsoidPrec inp
  minQuad := 2 ^ (ellipsoidPrec inp - 2 * inp.expMin)
  maxEntry := 2 ^ ellipsoidBoundExp inp

/-- Initial ellipsoid state `E(R² I, 0)` scaled by `S = 2^q`. -/
@[expose] def ellipsoidInit (inp : EllipsoidInput) : EllipsoidState where
  active := decide (2 ≤ inp.dim)
  found := false
  shape := tabulateTable inp.dim inp.dim fun i j =>
    if i = j then ((2 ^ (ellipsoidPrec inp + 2 * inp.expR) : ℕ) : ℤ) else 0
  center := List.replicate inp.dim 0

/-- Single iteration of the finite-precision dyadic shallow-cut ellipsoid loop. -/
@[expose] def ellipsoidStep (par : EllipsoidParams) (st : EllipsoidState) : EllipsoidState :=
  if !st.active then st
  else
    let p := par.dim
    let S := par.scale
    match par.constraints.find? (constraintViolated p S st.shape st.center) with
    | none => { st with active := false, found := true }
    | some ineq =>
      let a := ineq.coeffs
      let v := intMatVec p st.shape a
      let Da := ListMatrix.dotProduct p a v
      if decide (2 ≤ p) && decide ((par.minQuad : ℤ) ≤ Da) && decide (0 < Da) then
        let s : ℕ := natSqrtFloor (Da.toNat * S) + 1
        let cNew : List ℤ := (List.range p).map fun i =>
          st.center.getD i 0 - intDivPos (3 * (S : ℤ) * v.getD i 0) (4 * (p + 1) * s)
        let p2 : ℕ := p * p
        let κNum : ℕ := 32 * p2 + 1
        let κDen : ℕ := 32 * p2
        let τNum : ℕ := 16 * p2 - 1
        let τDen : ℕ := 16 * (p2 - 1)
        let σDen : ℕ := (p + 1) * (4 * p - 1)
        let qDen : ℕ := κDen * τDen * σDen * Da.toNat
        let QNew : List (List ℤ) := tabulateTable p p fun i j =>
          let i' := min i j
          let j' := max i j
          let rawNum : ℤ := ((κNum * τNum : ℕ) : ℤ) *
            (((σDen : ℤ) * Da) * rowEntry st.shape i' j' -
              ((6 * p : ℕ) : ℤ) * (v.getD i' 0 * v.getD j' 0))
          intDivPos rawNum qDen + if i = j then ((2 * p : ℕ) : ℤ) else 0
        let okQ := QNew.all fun row => row.all fun z => decide (z.natAbs ≤ par.maxEntry)
        let okC := cNew.all fun z => decide (z.natAbs ≤ par.maxEntry)
        if okQ && okC then
          { active := true, found := false, shape := QNew, center := cNew }
        else
          { st with active := false, found := false }
      else
        { st with active := false, found := false }

/-- Run the dyadic shallow-cut ellipsoid algorithm for `ellipsoidSteps inp` steps. -/
@[expose] def shallowCutEllipsoid (inp : EllipsoidInput) : Option (List (List ℤ) × List ℤ) :=
  let final := (ellipsoidStep (mkEllipsoidParams inp))^[ellipsoidSteps inp] (ellipsoidInit inp)
  if final.found then some (final.shape, final.center) else none

/-! ### Polynomial-time computability of `shallowCutEllipsoid` -/

@[fun_prop]
private theorem computableInPolyTime_intMatVec :
    ComputableInPolyTime (fun p : ℕ × List (List ℤ) × List ℤ => intMatVec p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encIntTable (encList encIntBin))) (encList encIntBin) := by
  unfold intMatVec
  refine mapWithInput (range.comp (fst _ _)) ?_
  have hrow : ComputableInPolyTime
      (fun x : (ℕ × List (List ℤ) × List ℤ) × ℕ => x.1.2.1.getD x.2 [])
      (encPair (encPair encUnary (encPair encIntTable (encList encIntBin))) encUnary)
      (encList encIntBin) :=
    listGetDWithInput ((fst _ _).comp ((snd _ _).comp (fst _ _))) (snd _ _) []
  exact listDotProduct.comp
    (((fst _ _).comp (fst _ _)).prod (hrow.prod ((snd _ _).comp ((snd _ _).comp (fst _ _)))))

@[fun_prop]
private theorem computableInPolyTime_intQuadForm :
    ComputableInPolyTime (fun p : ℕ × List (List ℤ) × List ℤ => intQuadForm p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encIntTable (encList encIntBin))) encIntBin := by
  unfold intQuadForm
  exact listDotProduct.comp
    ((fst _ _).prod (((snd _ _).comp (snd _ _)).prod computableInPolyTime_intMatVec))

private theorem computableInPolyTime_constraintViolated :
    ComputableInPolyTime
      (fun x : (EllipsoidParams × EllipsoidState) × IntegerProgram.Inequality =>
        constraintViolated x.1.1.dim x.1.1.scale x.1.2.shape x.1.2.center x.2)
      (encPair (encPair encEllipsoidParams encEllipsoidState) IntegerProgram.encInequality)
      encBool := by
  unfold constraintViolated
  set E := encPair (encPair encEllipsoidParams encEllipsoidState) IntegerProgram.encInequality
  have hdim : ComputableInPolyTime (fun x : (EllipsoidParams × EllipsoidState) ×
      IntegerProgram.Inequality => x.1.1.dim) E encUnary := by fun_prop
  have hscale : ComputableInPolyTime (fun x : (EllipsoidParams × EllipsoidState) ×
      IntegerProgram.Inequality => x.1.1.scale) E encNat := by fun_prop
  have hshape : ComputableInPolyTime (fun x : (EllipsoidParams × EllipsoidState) ×
      IntegerProgram.Inequality => x.1.2.shape) E encIntTable := by fun_prop
  have hcenter : ComputableInPolyTime (fun x : (EllipsoidParams × EllipsoidState) ×
      IntegerProgram.Inequality => x.1.2.center) E (encList encIntBin) := by fun_prop
  have hcoeffs : ComputableInPolyTime (fun x : (EllipsoidParams × EllipsoidState) ×
      IntegerProgram.Inequality => x.2.coeffs) E (encList encIntBin) := by fun_prop
  have hrhs : ComputableInPolyTime (fun x : (EllipsoidParams × EllipsoidState) ×
      IntegerProgram.Inequality => x.2.rhs) E encIntBin := by fun_prop
  have hac : ComputableInPolyTime (fun x : (EllipsoidParams × EllipsoidState) ×
      IntegerProgram.Inequality => ListMatrix.dotProduct x.1.1.dim x.2.coeffs x.1.2.center)
      E encIntBin :=
    listDotProduct.comp (hdim.prod (hcoeffs.prod hcenter))
  have hscaleZ := intBin_natCast.comp hscale
  have hslack : ComputableInPolyTime (fun x : (EllipsoidParams × EllipsoidState) ×
      IntegerProgram.Inequality =>
        (2 * x.2.rhs + 1) * (x.1.1.scale : ℤ) -
          2 * ListMatrix.dotProduct x.1.1.dim x.2.coeffs x.1.2.center) E encIntBin :=
    intBin_sub'
      (intBin_mul' (intBin_add' (intBin_mul' (const 2) hrhs) (const 1)) hscaleZ)
      (intBin_mul' (const 2) hac)
  have hqa : ComputableInPolyTime (fun x : (EllipsoidParams × EllipsoidState) ×
      IntegerProgram.Inequality => intQuadForm x.1.1.dim x.1.2.shape x.2.coeffs) E encIntBin :=
    computableInPolyTime_intQuadForm.comp (hdim.prod (hshape.prod hcoeffs))
  have hpZ : ComputableInPolyTime (fun x : (EllipsoidParams × EllipsoidState) ×
      IntegerProgram.Inequality => (4 * (x.1.1.dim * x.1.1.dim : ℕ) : ℤ)) E encIntBin :=
    intBin_natCast.comp (binary_mul.comp ((const 4).prod
      (binary_mul.comp ((unary_to_binary.comp hdim).prod (unary_to_binary.comp hdim)))))
  have hb1 := intBin_isNeg.comp hslack
  have hb2 := intBin_lt.comp ((intBin_mul' hpZ (intBin_mul' hslack hslack)).prod
    (intBin_mul' hscaleZ hqa))
  exact bool_or.comp (hb1.prod hb2)

section EllipsoidStepPolyTime

attribute [local irreducible] encNat encIntBin encUnary encBool encEllipsoidParams encEllipsoidState

private theorem computableInPolyTime_ellipsoidStep :
    ComputableInPolyTime (fun p : EllipsoidParams × EllipsoidState => ellipsoidStep p.1 p.2)
      (encPair encEllipsoidParams encEllipsoidState) encEllipsoidState := by
  unfold ellipsoidStep
  set E := encPair encEllipsoidParams encEllipsoidState
  have hdim : ComputableInPolyTime (fun x : EllipsoidParams × EllipsoidState => x.1.dim)
      E encUnary := by fun_prop
  have hcs : ComputableInPolyTime (fun x : EllipsoidParams × EllipsoidState => x.1.constraints)
      E (encList IntegerProgram.encInequality) := by fun_prop
  have hscale : ComputableInPolyTime (fun x : EllipsoidParams × EllipsoidState => x.1.scale)
      E encNat := by fun_prop
  have hminQ : ComputableInPolyTime (fun x : EllipsoidParams × EllipsoidState => x.1.minQuad)
      E encNat := by fun_prop
  have hmaxE : ComputableInPolyTime (fun x : EllipsoidParams × EllipsoidState => x.1.maxEntry)
      E encNat := by fun_prop
  have hact : ComputableInPolyTime (fun x : EllipsoidParams × EllipsoidState => x.2.active)
      E encBool := by fun_prop
  have hshape : ComputableInPolyTime (fun x : EllipsoidParams × EllipsoidState => x.2.shape)
      E encIntTable := by fun_prop
  have hcenter : ComputableInPolyTime (fun x : EllipsoidParams × EllipsoidState => x.2.center)
      E (encList encIntBin) := by fun_prop
  have hfind : ComputableInPolyTime
      (fun x : EllipsoidParams × EllipsoidState =>
        x.1.constraints.find? (constraintViolated x.1.dim x.1.scale x.2.shape x.2.center))
      E (encOption IntegerProgram.encInequality) :=
    findWithInput hcs computableInPolyTime_constraintViolated
  have hnone : ComputableInPolyTime
      (fun x : EllipsoidParams × EllipsoidState => { x.2 with active := false, found := true })
      E encEllipsoidState := by fun_prop
  have hsome : ComputableInPolyTime
      (fun y : (EllipsoidParams × EllipsoidState) × IntegerProgram.Inequality =>
        let par := y.1.1; let st := y.1.2; let ineq := y.2
        let p := par.dim; let S := par.scale
        let a := ineq.coeffs; let v := intMatVec p st.shape a; let Da := ListMatrix.dotProduct p a v
        if decide (2 ≤ p) && decide ((par.minQuad : ℤ) ≤ Da) && decide (0 < Da) then
          let s : ℕ := natSqrtFloor (Da.toNat * S) + 1
          let cNew : List ℤ := (List.range p).map fun i =>
            st.center.getD i 0 - intDivPos (3 * (S : ℤ) * v.getD i 0) (4 * (p + 1) * s)
          let p2 : ℕ := p * p
          let κNum : ℕ := 32 * p2 + 1; let κDen : ℕ := 32 * p2
          let τNum : ℕ := 16 * p2 - 1; let τDen : ℕ := 16 * (p2 - 1)
          let σDen : ℕ := (p + 1) * (4 * p - 1)
          let qDen : ℕ := κDen * τDen * σDen * Da.toNat
          let QNew : List (List ℤ) := tabulateTable p p fun i j =>
            let i' := min i j; let j' := max i j
            let rawNum : ℤ := ((κNum * τNum : ℕ) : ℤ) *
              (((σDen : ℤ) * Da) * rowEntry st.shape i' j' -
                ((6 * p : ℕ) : ℤ) * (v.getD i' 0 * v.getD j' 0))
            intDivPos rawNum qDen + if i = j then ((2 * p : ℕ) : ℤ) else 0
          let okQ := QNew.all fun row => row.all fun z => decide (z.natAbs ≤ par.maxEntry)
          let okC := cNew.all fun z => decide (z.natAbs ≤ par.maxEntry)
          if okQ && okC then
            { active := true, found := false, shape := QNew, center := cNew }
          else
            { st with active := false, found := false }
        else
          { st with active := false, found := false })
      (encPair E IntegerProgram.encInequality) encEllipsoidState := by
    set E2 := encPair E IntegerProgram.encInequality
    have hd2 : ComputableInPolyTime (fun y : (EllipsoidParams × EllipsoidState) ×
        IntegerProgram.Inequality => y.1.1.dim) E2 encUnary := by fun_prop
    have hd2B : ComputableInPolyTime (fun y : (EllipsoidParams × EllipsoidState) ×
        IntegerProgram.Inequality => y.1.1.dim) E2 encNat := unary_to_binary.comp hd2
    have hS2 : ComputableInPolyTime (fun y : (EllipsoidParams × EllipsoidState) ×
        IntegerProgram.Inequality => y.1.1.scale) E2 encNat := by fun_prop
    have hmin2 : ComputableInPolyTime (fun y : (EllipsoidParams × EllipsoidState) ×
        IntegerProgram.Inequality => y.1.1.minQuad) E2 encNat := by fun_prop
    have hmax2 : ComputableInPolyTime (fun y : (EllipsoidParams × EllipsoidState) ×
        IntegerProgram.Inequality => y.1.1.maxEntry) E2 encNat := by fun_prop
    have hsh2 : ComputableInPolyTime (fun y : (EllipsoidParams × EllipsoidState) ×
        IntegerProgram.Inequality => y.1.2.shape) E2 encIntTable := by fun_prop
    have hc2 : ComputableInPolyTime (fun y : (EllipsoidParams × EllipsoidState) ×
        IntegerProgram.Inequality => y.1.2.center) E2 (encList encIntBin) := by fun_prop
    have ha2 : ComputableInPolyTime (fun y : (EllipsoidParams × EllipsoidState) ×
        IntegerProgram.Inequality => y.2.coeffs) E2 (encList encIntBin) := by fun_prop
    have hv2 : ComputableInPolyTime (fun y : (EllipsoidParams × EllipsoidState) ×
        IntegerProgram.Inequality => intMatVec y.1.1.dim y.1.2.shape y.2.coeffs)
        E2 (encList encIntBin) :=
      computableInPolyTime_intMatVec.comp (hd2.prod (hsh2.prod ha2))
    have hDa2 : ComputableInPolyTime (fun y : (EllipsoidParams × EllipsoidState) ×
        IntegerProgram.Inequality =>
          ListMatrix.dotProduct y.1.1.dim y.2.coeffs (intMatVec y.1.1.dim y.1.2.shape y.2.coeffs))
        E2 encIntBin :=
      listDotProduct.comp (hd2.prod (ha2.prod hv2))
    have hguard2 : ComputableInPolyTime (fun y : (EllipsoidParams × EllipsoidState) ×
        IntegerProgram.Inequality =>
          decide (2 ≤ y.1.1.dim) &&
          decide ((y.1.1.minQuad : ℤ) ≤
            ListMatrix.dotProduct y.1.1.dim y.2.coeffs
              (intMatVec y.1.1.dim y.1.2.shape y.2.coeffs)) &&
          decide (0 < ListMatrix.dotProduct y.1.1.dim y.2.coeffs
            (intMatVec y.1.1.dim y.1.2.shape y.2.coeffs))) E2 encBool := by
      have hg1 : ComputableInPolyTime (fun y : (EllipsoidParams × EllipsoidState) ×
          IntegerProgram.Inequality => decide (2 ≤ y.1.1.dim)) E2 encBool :=
        (bool_not.comp (binary_lt' hd2B (const 2))).of_enc_eq fun y => by
          congr 1; dsimp only [Function.comp_apply]; rw [← decide_not]; congr 1
          exact propext not_lt.symm
      have hg2 := intBin_le.comp ((intBin_natCast.comp hmin2).prod hDa2)
      have hg3 := intBin_isPos.comp hDa2
      exact bool_and.comp ((bool_and.comp (hg1.prod hg2)).prod hg3)
    have hDaNat := intBin_toNat.comp hDa2
    have hs2 : ComputableInPolyTime (fun y : (EllipsoidParams × EllipsoidState) ×
        IntegerProgram.Inequality =>
          natSqrtFloor ((ListMatrix.dotProduct y.1.1.dim y.2.coeffs
            (intMatVec y.1.1.dim y.1.2.shape y.2.coeffs)).toNat * y.1.1.scale) + 1) E2 encNat :=
      binary_add' (computableInPolyTime_natSqrtFloor.comp (binary_mul.comp (hDaNat.prod hS2)))
        (const 1)
    have hcNew : ComputableInPolyTime (fun y : (EllipsoidParams × EllipsoidState) ×
        IntegerProgram.Inequality =>
          (List.range y.1.1.dim).map fun i =>
            y.1.2.center.getD i 0 -
              intDivPos (3 * (y.1.1.scale : ℤ) *
                (intMatVec y.1.1.dim y.1.2.shape y.2.coeffs).getD i 0)
                (4 * (y.1.1.dim + 1) *
                  (natSqrtFloor ((ListMatrix.dotProduct y.1.1.dim y.2.coeffs
                    (intMatVec y.1.1.dim y.1.2.shape y.2.coeffs)).toNat * y.1.1.scale) + 1)))
        E2 (encList encIntBin) := by
      refine mapWithInput (range.comp hd2) ?_
      have hci : ComputableInPolyTime
          (fun x : ((EllipsoidParams × EllipsoidState) × IntegerProgram.Inequality) × ℕ =>
            x.1.1.2.center.getD x.2 0) (encPair E2 encUnary) encIntBin :=
        listGetDWithInput (hc2.comp (fst E2 encUnary)) (snd E2 encUnary) 0
      have hvi : ComputableInPolyTime
          (fun x : ((EllipsoidParams × EllipsoidState) × IntegerProgram.Inequality) × ℕ =>
            (intMatVec x.1.1.1.dim x.1.1.2.shape x.1.2.coeffs).getD x.2 0)
          (encPair E2 encUnary) encIntBin :=
        listGetDWithInput (hv2.comp (fst E2 encUnary)) (snd E2 encUnary) 0
      have hnum : ComputableInPolyTime
          (fun x : ((EllipsoidParams × EllipsoidState) × IntegerProgram.Inequality) × ℕ =>
            3 * (x.1.1.1.scale : ℤ) *
              (intMatVec x.1.1.1.dim x.1.1.2.shape x.1.2.coeffs).getD x.2 0)
          (encPair E2 encUnary) encIntBin :=
        intBin_mul' (intBin_mul' (const 3) (intBin_natCast.comp (hS2.comp (fst E2 encUnary)))) hvi
      have hden : ComputableInPolyTime
          (fun x : ((EllipsoidParams × EllipsoidState) × IntegerProgram.Inequality) × ℕ =>
            4 * (x.1.1.1.dim + 1) *
              (natSqrtFloor ((ListMatrix.dotProduct x.1.1.1.dim x.1.2.coeffs
                (intMatVec x.1.1.1.dim x.1.1.2.shape x.1.2.coeffs)).toNat * x.1.1.1.scale) + 1))
          (encPair E2 encUnary) encNat :=
        binary_mul.comp ((binary_mul.comp ((const 4).prod
          (binary_add' (hd2B.comp (fst E2 encUnary)) (const 1)))).prod
          (hs2.comp (fst E2 encUnary)))
      exact intBin_sub' hci (computableInPolyTime_intDivPos.comp (hnum.prod hden))
    have hQNew : ComputableInPolyTime (fun y : (EllipsoidParams × EllipsoidState) ×
        IntegerProgram.Inequality =>
          let par := y.1.1; let st := y.1.2; let ineq := y.2
          let p := par.dim; let a := ineq.coeffs
          let v := intMatVec p st.shape a; let Da := ListMatrix.dotProduct p a v
          let p2 := p * p
          let κNum := 32 * p2 + 1; let κDen := 32 * p2
          let τNum := 16 * p2 - 1; let τDen := 16 * (p2 - 1)
          let σDen := (p + 1) * (4 * p - 1)
          let qDen := κDen * τDen * σDen * Da.toNat
          tabulateTable p p fun i j =>
            let i' := min i j; let j' := max i j
            let rawNum : ℤ := ((κNum * τNum : ℕ) : ℤ) *
              (((σDen : ℤ) * Da) * rowEntry st.shape i' j' -
                ((6 * p : ℕ) : ℤ) * (v.getD i' 0 * v.getD j' 0))
            intDivPos rawNum qDen + if i = j then ((2 * p : ℕ) : ℤ) else 0)
        E2 encIntTable := by
      refine computableInPolyTime_tabulateTable hd2 hd2 ?_
      set ET := encPair (encPair E2 encUnary) encUnary
      let TI2 := TableIndex ((EllipsoidParams × EllipsoidState) × IntegerProgram.Inequality)
      have hctx : ComputableInPolyTime (fun q : TI2 => q.ctx) ET E2 := (fst _ _).comp (fst _ _)
      have hi : ComputableInPolyTime (fun q : TI2 => q.row) ET encUnary := (snd _ _).comp (fst _ _)
      have hj : ComputableInPolyTime (fun q : TI2 => q.col) ET encUnary := snd _ _
      have hi' : ComputableInPolyTime (fun q : TI2 => min q.row q.col) ET encUnary :=
        unary_min.comp (hi.prod hj)
      have hj' : ComputableInPolyTime (fun q : TI2 => max q.row q.col) ET encUnary :=
        unary_max.comp (hi.prod hj)
      have hpB : ComputableInPolyTime (fun q : TI2 => q.ctx.1.1.dim) ET encNat := hd2B.comp hctx
      have hp2 : ComputableInPolyTime (fun q : TI2 => q.ctx.1.1.dim * q.ctx.1.1.dim) ET encNat :=
        binary_mul.comp (hpB.prod hpB)
      have hκN : ComputableInPolyTime
          (fun q : TI2 => 32 * (q.ctx.1.1.dim * q.ctx.1.1.dim) + 1) ET encNat :=
        binary_add' (binary_mul.comp ((const 32).prod hp2)) (const 1)
      have hκD : ComputableInPolyTime
          (fun q : TI2 => 32 * (q.ctx.1.1.dim * q.ctx.1.1.dim)) ET encNat :=
        binary_mul.comp ((const 32).prod hp2)
      have hτN : ComputableInPolyTime
          (fun q : TI2 => 16 * (q.ctx.1.1.dim * q.ctx.1.1.dim) - 1) ET encNat :=
        binary_sub' (binary_mul.comp ((const 16).prod hp2)) (const 1)
      have hτD : ComputableInPolyTime
          (fun q : TI2 => 16 * (q.ctx.1.1.dim * q.ctx.1.1.dim - 1)) ET encNat :=
        binary_mul.comp ((const 16).prod (binary_sub' hp2 (const 1)))
      have hσD : ComputableInPolyTime
          (fun q : TI2 => (q.ctx.1.1.dim + 1) * (4 * q.ctx.1.1.dim - 1)) ET encNat :=
        binary_mul.comp ((binary_add' hpB (const 1)).prod
          (binary_sub' (binary_mul.comp ((const 4).prod hpB)) (const 1)))
      have hqDen : ComputableInPolyTime (fun q : TI2 =>
          32 * (q.ctx.1.1.dim * q.ctx.1.1.dim) * (16 * (q.ctx.1.1.dim * q.ctx.1.1.dim - 1)) *
            ((q.ctx.1.1.dim + 1) * (4 * q.ctx.1.1.dim - 1)) *
            (ListMatrix.dotProduct q.ctx.1.1.dim q.ctx.2.coeffs
              (intMatVec q.ctx.1.1.dim q.ctx.1.2.shape q.ctx.2.coeffs)).toNat) ET encNat :=
        binary_mul.comp ((binary_mul.comp ((binary_mul.comp (hκD.prod hτD)).prod
          hσD)).prod (hDaNat.comp hctx))
      have hQij : ComputableInPolyTime
          (fun q : TI2 => rowEntry q.ctx.1.2.shape (min q.row q.col) (max q.row q.col))
          ET encIntBin :=
        computableInPolyTime_rowEntry (hsh2.comp hctx) hi' hj'
      have hvi' : ComputableInPolyTime
          (fun q : TI2 =>
            (intMatVec q.ctx.1.1.dim q.ctx.1.2.shape q.ctx.2.coeffs).getD (min q.row q.col) 0)
          ET encIntBin :=
        listGetDWithInput (hv2.comp hctx) hi' 0
      have hvj' : ComputableInPolyTime
          (fun q : TI2 =>
            (intMatVec q.ctx.1.1.dim q.ctx.1.2.shape q.ctx.2.coeffs).getD (max q.row q.col) 0)
          ET encIntBin :=
        listGetDWithInput (hv2.comp hctx) hj' 0
      have hraw : ComputableInPolyTime (fun q : TI2 =>
          (((32 * (q.ctx.1.1.dim * q.ctx.1.1.dim) + 1) *
              (16 * (q.ctx.1.1.dim * q.ctx.1.1.dim) - 1) : ℕ) : ℤ) *
            ((((q.ctx.1.1.dim + 1) * (4 * q.ctx.1.1.dim - 1) : ℕ) : ℤ) *
              ListMatrix.dotProduct q.ctx.1.1.dim q.ctx.2.coeffs
                (intMatVec q.ctx.1.1.dim q.ctx.1.2.shape q.ctx.2.coeffs) *
              rowEntry q.ctx.1.2.shape (min q.row q.col) (max q.row q.col) -
              ((6 * q.ctx.1.1.dim : ℕ) : ℤ) *
                ((intMatVec q.ctx.1.1.dim q.ctx.1.2.shape q.ctx.2.coeffs).getD (min q.row q.col) 0 *
                  (intMatVec q.ctx.1.1.dim q.ctx.1.2.shape q.ctx.2.coeffs).getD
                    (max q.row q.col) 0))) ET encIntBin :=
        intBin_mul' (intBin_natCast.comp (binary_mul.comp (hκN.prod hτN)))
          (intBin_sub'
            (intBin_mul' (intBin_mul' (intBin_natCast.comp hσD) (hDa2.comp hctx)) hQij)
            (intBin_mul' (intBin_natCast.comp (binary_mul.comp ((const 6).prod hpB)))
              (intBin_mul' hvi' hvj')))
      have heq_ij : ComputableInPolyTime (fun q : TI2 => decide (q.row = q.col)) ET encBool :=
        (unary_beq hi hj).of_enc_eq fun q => by congr 1
      have hdiag : ComputableInPolyTime
          (fun q : TI2 => if decide (q.row = q.col) then ((2 * q.ctx.1.1.dim : ℕ) : ℤ) else 0)
          ET encIntBin :=
        ite' heq_ij (intBin_natCast.comp (binary_mul.comp ((const 2).prod hpB))) (const 0)
      exact (intBin_add' (computableInPolyTime_intDivPos.comp (hraw.prod hqDen)) hdiag).of_enc_eq
        fun q => by
          congr 1; dsimp only [Function.comp_apply]; congr 1
          by_cases h : q.row = q.col <;> simp [h]
    have hokZ : ComputableInPolyTime (fun p : ℕ × ℤ => decide (p.2.natAbs ≤ p.1))
        (encPair encNat encIntBin) encBool :=
      (bool_not.comp (binary_lt' (fst encNat encIntBin)
        (intBin_natAbs.comp (snd encNat encIntBin)))).of_enc_eq fun p => by
        congr 1; dsimp only [Function.comp_apply]; rw [← decide_not]; congr 1
        exact propext not_lt.symm
    have hokRow : ComputableInPolyTime
        (fun p : ℕ × List ℤ => p.2.all fun z => decide (z.natAbs ≤ p.1))
        (encPair encNat (encList encIntBin)) encBool :=
      allWith hokZ (fst encNat (encList encIntBin)) (snd encNat (encList encIntBin))
    have hokQ : ComputableInPolyTime (fun y : (EllipsoidParams × EllipsoidState) ×
        IntegerProgram.Inequality => _) E2 encBool :=
      allWith hokRow hmax2 hQNew
    have hokC : ComputableInPolyTime (fun y : (EllipsoidParams × EllipsoidState) ×
        IntegerProgram.Inequality => _) E2 encBool :=
      allWith hokZ hmax2 hcNew
    have hfail : ComputableInPolyTime (fun y : (EllipsoidParams × EllipsoidState) ×
        IntegerProgram.Inequality => { y.1.2 with active := false, found := false })
        E2 encEllipsoidState := by fun_prop
    have hmk : ComputableInPolyTime (fun t : (Bool × Bool) × (List (List ℤ) × List ℤ) =>
        EllipsoidState.mk t.1.1 t.1.2 t.2.1 t.2.2)
        (encPair (encPair encBool encBool) (encPair encIntTable (encList encIntBin)))
        encEllipsoidState := by fun_prop
    have hsucc := hmk.comp (((const true).prod (const false)).prod (hQNew.prod hcNew))
    exact ite' hguard2 (ite' (bool_and.comp (hokQ.prod hokC)) hsucc hfail) hfail
  let fSome : (EllipsoidParams × EllipsoidState) → IntegerProgram.Inequality → EllipsoidState :=
    fun p ineq =>
      let par := p.1; let st := p.2
      let dim := par.dim; let S := par.scale
      let a := ineq.coeffs; let v := intMatVec dim st.shape a
      let Da := ListMatrix.dotProduct dim a v
      if decide (2 ≤ dim) && decide ((par.minQuad : ℤ) ≤ Da) && decide (0 < Da) then
        let s : ℕ := natSqrtFloor (Da.toNat * S) + 1
        let cNew : List ℤ := (List.range dim).map fun i =>
          st.center.getD i 0 - intDivPos (3 * (S : ℤ) * v.getD i 0) (4 * (dim + 1) * s)
        let p2 : ℕ := dim * dim
        let κNum : ℕ := 32 * p2 + 1; let κDen : ℕ := 32 * p2
        let τNum : ℕ := 16 * p2 - 1; let τDen : ℕ := 16 * (p2 - 1)
        let σDen : ℕ := (dim + 1) * (4 * dim - 1)
        let qDen : ℕ := κDen * τDen * σDen * Da.toNat
        let QNew : List (List ℤ) := tabulateTable dim dim fun i j =>
          let i' := min i j; let j' := max i j
          let rawNum : ℤ := ((κNum * τNum : ℕ) : ℤ) *
            (((σDen : ℤ) * Da) * rowEntry st.shape i' j' -
              ((6 * dim : ℕ) : ℤ) * (v.getD i' 0 * v.getD j' 0))
          intDivPos rawNum qDen + if i = j then ((2 * dim : ℕ) : ℤ) else 0
        let okQ := QNew.all fun row => row.all fun z => decide (z.natAbs ≤ par.maxEntry)
        let okC := cNew.all fun z => decide (z.natAbs ≤ par.maxEntry)
        if okQ && okC then
          { active := true, found := false, shape := QNew, center := cNew }
        else
          { st with active := false, found := false }
      else
        { st with active := false, found := false }
  have hmatch := optionElimWithInput (body := fSome) hfind hnone hsome
  exact (ite' (bool_not.comp hact) (snd _ _) hmatch).of_enc_eq fun x => by
    congr 1
    cases hx : x.2.active
    · simp [hx]
    · simp only [hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
      cases x.1.constraints.find? (constraintViolated x.1.dim x.1.scale x.2.shape x.2.center) <;>
        rfl

end EllipsoidStepPolyTime

/-- `shallowCutEllipsoid` is computable in polynomial time in `encEllipsoidInput`. -/
@[fun_prop]
theorem computableInPolyTime_shallowCutEllipsoid :
    ComputableInPolyTime shallowCutEllipsoid encEllipsoidInput
      (encOption (encPair encIntTable (encList encIntBin))) := by
  have hdim : ComputableInPolyTime EllipsoidInput.dim encEllipsoidInput encUnary := by fun_prop
  have hcs : ComputableInPolyTime EllipsoidInput.constraints encEllipsoidInput
      (encList IntegerProgram.encInequality) := by fun_prop
  have hexpR : ComputableInPolyTime EllipsoidInput.expR encEllipsoidInput encUnary := by fun_prop
  have hexpMin : ComputableInPolyTime EllipsoidInput.expMin encEllipsoidInput encUnary := by
    fun_prop
  have hW : ComputableInPolyTime ellipsoidW encEllipsoidInput encUnary := by
    unfold ellipsoidW; exact unary_add' (unary_add' hexpR hexpMin) (const 1)
  have hprec : ComputableInPolyTime ellipsoidPrec encEllipsoidInput encUnary := by
    unfold ellipsoidPrec
    exact unary_add' (unary_add' (unary_mul' (const 60) hW) (unary_mul' (const 6) hdim)) (const 20)
  have hsteps : ComputableInPolyTime ellipsoidSteps encEllipsoidInput encUnary := by
    unfold ellipsoidSteps
    exact unary_add' (unary_mul' (unary_mul' (unary_mul' (const 32) hdim) hdim) hW) (const 1)
  have hbdExp : ComputableInPolyTime ellipsoidBoundExp encEllipsoidInput encUnary := by
    unfold ellipsoidBoundExp
    exact unary_add' (unary_add' (unary_add' hprec (unary_mul' (const 98) hW)) hdim) (const 10)
  have hpar : ComputableInPolyTime mkEllipsoidParams encEllipsoidInput encEllipsoidParams := by
    unfold mkEllipsoidParams
    have hminExp : ComputableInPolyTime (fun inp => ellipsoidPrec inp - 2 * inp.expMin)
        encEllipsoidInput encUnary :=
      unary_sub' hprec (unary_mul' (const 2) hexpMin)
    have hmk : ComputableInPolyTime
        (fun t : (ℕ × List IntegerProgram.Inequality) × (ℕ × (ℕ × ℕ)) =>
          EllipsoidParams.mk t.1.1 t.1.2 t.2.1 t.2.2.1 t.2.2.2)
        (encPair (encPair encUnary (encList IntegerProgram.encInequality))
          (encPair encNat (encPair encNat encNat)))
        encEllipsoidParams := by fun_prop
    exact hmk.comp ((hdim.prod hcs).prod ((binary_two_pow.comp hprec).prod
      ((binary_two_pow.comp hminExp).prod (binary_two_pow.comp hbdExp))))
  have hinit : ComputableInPolyTime ellipsoidInit encEllipsoidInput encEllipsoidState := by
    unfold ellipsoidInit
    have hact : ComputableInPolyTime (fun inp => decide (2 ≤ inp.dim)) encEllipsoidInput encBool :=
      (bool_not.comp (binary_lt' (unary_to_binary.comp hdim) (const 2))).of_enc_eq fun inp => by
        congr 1; dsimp only [Function.comp_apply]; rw [← decide_not]; congr 1
        exact propext not_lt.symm
    have hQ0 : ComputableInPolyTime (fun inp => tabulateTable inp.dim inp.dim fun i j =>
        if i = j then ((2 ^ (ellipsoidPrec inp + 2 * inp.expR) : ℕ) : ℤ) else 0)
        encEllipsoidInput encIntTable := by
      refine computableInPolyTime_tabulateTable hdim hdim ?_
      set ET := encPair (encPair encEllipsoidInput encUnary) encUnary
      have hctx : ComputableInPolyTime (fun q : TableIndex EllipsoidInput => q.ctx)
          ET encEllipsoidInput := (fst _ _).comp (fst _ _)
      have hi : ComputableInPolyTime (fun q : TableIndex EllipsoidInput => q.row) ET encUnary :=
        (snd _ _).comp (fst _ _)
      have hj : ComputableInPolyTime (fun q : TableIndex EllipsoidInput => q.col) ET encUnary :=
        snd _ _
      have heq : ComputableInPolyTime (fun q : TableIndex EllipsoidInput => decide (q.row = q.col))
          ET encBool :=
        (unary_beq hi hj).of_enc_eq fun q => by congr 1
      have hexp := unary_add' (hprec.comp hctx) (unary_mul' (const 2) (hexpR.comp hctx))
      exact (ite' heq (intBin_natCast.comp (binary_two_pow.comp hexp)) (const 0)).of_enc_eq
        fun q => by congr 1; simp
    have hc0 : ComputableInPolyTime (fun inp => List.replicate inp.dim (0 : ℤ))
        encEllipsoidInput (encList encIntBin) := by
      have hmap : ComputableInPolyTime (fun inp => (List.range inp.dim).map fun _ => (0 : ℤ))
          encEllipsoidInput (encList encIntBin) :=
        mapWithInput (range.comp hdim) (const 0)
      exact hmap.of_enc_eq fun inp => by congr 1; simp [List.map_const']
    have hmk : ComputableInPolyTime (fun t : (Bool × Bool) × (List (List ℤ) × List ℤ) =>
        EllipsoidState.mk t.1.1 t.1.2 t.2.1 t.2.2)
        (encPair (encPair encBool encBool) (encPair encIntTable (encList encIntBin)))
        encEllipsoidState := by fun_prop
    exact hmk.comp ((hact.prod (const false)).prod (hQ0.prod hc0))
  have hloop := iterateWith_spec (encIn := encEllipsoidInput) (encState := encEllipsoidState)
    (encPar := encEllipsoidParams) (par := mkEllipsoidParams) (count := ellipsoidSteps)
    (init := ellipsoidInit) (step := ellipsoidStep)
    hpar hsteps hinit computableInPolyTime_ellipsoidStep
    (fun inp _ st =>
      IsTableShape inp.dim inp.dim st.shape ∧
      st.center.length = inp.dim ∧
      (∀ row ∈ st.shape, ∀ z ∈ row, z.natAbs ≤ 2 ^ ellipsoidBoundExp inp) ∧
      (∀ z ∈ st.center, z.natAbs ≤ 2 ^ ellipsoidBoundExp inp))
    (fun inp => by
      dsimp only [ellipsoidInit]
      refine ⟨isTableShape_tabulateTable _ _ _, by simp, ?_, ?_⟩
      · intro row hrow z hz
        obtain ⟨i, j, hi, hj, rfl⟩ := exists_rowEntry_eq_of_mem hrow hz
        rw [length_tabulateTable] at hi; rw [length_of_mem_tabulateTable hrow] at hj
        rw [rowEntry_tabulateTable_of_lt _ hi hj]
        split_ifs
        · rw [Int.natAbs_natCast]
          exact Nat.pow_le_pow_right (by omega)
            (by dsimp only [ellipsoidBoundExp, ellipsoidW]; omega)
        · simp
      · intro z hz; obtain ⟨rfl⟩ := (List.mem_replicate.mp hz).2; simp)
    (fun inp _ st _ ⟨hsh, hlen, hbdQ, hbdC⟩ => by
      unfold ellipsoidStep
      cases hact : st.active
      · simp only [Bool.not_false, ↓reduceIte]
        exact ⟨hsh, hlen, hbdQ, hbdC⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases (mkEllipsoidParams inp).constraints.find? _ with
        | none => exact ⟨hsh, hlen, hbdQ, hbdC⟩
        | some ineq =>
          dsimp only
          split_ifs with hg hok
          · simp only [Bool.and_eq_true] at hok
            refine ⟨isTableShape_tabulateTable _ _ _,
              by rw [List.length_map, List.length_range]; rfl, ?_, ?_⟩
            · intro row hrow z hz
              exact decide_eq_true_eq.mp (List.all_eq_true.mp
                (List.all_eq_true.mp hok.1 row hrow) z hz)
            · intro z hz
              exact decide_eq_true_eq.mp (List.all_eq_true.mp hok.2 z hz)
          · exact ⟨hsh, hlen, hbdQ, hbdC⟩
          · exact ⟨hsh, hlen, hbdQ, hbdC⟩)
    (size := fun inp =>
      let p := inp.dim
      let E := ellipsoidBoundExp inp + 2
      let rowLen := p * (2 * E + 1)
      let matLen := p * (2 * rowLen + 1)
      2 * (2 * 1 + 2 * (2 * 1 + 2 * matLen + rowLen + 2) + 2) + 20)
    (by
      have hdim_p : PolyBounded (fun inp => (encEllipsoidInput inp).length) EllipsoidInput.dim :=
        hdim.polyBounded
      have hbd_p : PolyBounded (fun inp => (encEllipsoidInput inp).length) ellipsoidBoundExp :=
        hbdExp.polyBounded
      growth_poly)
    (fun inp _ st _ ⟨hsh, hlen, hbdQ, hbdC⟩ => by
      have hE : ∀ z : ℤ, z.natAbs ≤ 2 ^ ellipsoidBoundExp inp →
          (encIntBin z).length ≤ ellipsoidBoundExp inp + 2 := fun z hz => by
        rw [length_encIntBin]
        have h1 : z.natAbs.size ≤ (2 ^ ellipsoidBoundExp inp).size := Nat.size_le_size hz
        rw [Nat.size_pow] at h1
        omega
      have hcLen : (encList encIntBin st.center).length ≤
          inp.dim * (2 * (ellipsoidBoundExp inp + 2) + 1) := by
        rw [← hlen]
        exact length_encList_le encIntBin st.center fun z hz => hE z (hbdC z hz)
      have hQLen : (encIntTable st.shape).length ≤
          inp.dim * (2 * (inp.dim * (2 * (ellipsoidBoundExp inp + 2) + 1)) + 1) := by
        have hrowB : ∀ row ∈ st.shape, (encList encIntBin row).length ≤
            inp.dim * (2 * (ellipsoidBoundExp inp + 2) + 1) := fun row hrow => by
          have hrl : row.length = inp.dim := hsh.2 row hrow
          rw [← hrl]
          exact length_encList_le encIntBin row fun z hz => hE z (hbdQ row hrow z hz)
        calc (encIntTable st.shape).length
            ≤ st.shape.length *
                (2 * (inp.dim * (2 * (ellipsoidBoundExp inp + 2) + 1)) + 1) :=
              length_encList_le (encList encIntBin) st.shape hrowB
          _ = inp.dim * (2 * (inp.dim * (2 * (ellipsoidBoundExp inp + 2) + 1)) + 1) := by
              rw [hsh.1]
      rw [encEllipsoidState_apply]
      simp only [length_encPair, encBool_apply, List.length_singleton]
      omega)
  unfold shallowCutEllipsoid
  have hret : ComputableInPolyTime
      (fun st : EllipsoidState => if st.found then some (st.shape, st.center) else none)
      encEllipsoidState (encOption (encPair encIntTable (encList encIntBin))) := by
    fun_prop
  exact hret.comp hloop.1

/-! ### Semantic characterization and projection lemmas -/

theorem ellipsoidW_eq (inp : EllipsoidInput) : ellipsoidW inp = inp.expR + inp.expMin + 1 := rfl

theorem ellipsoidPrec_eq (inp : EllipsoidInput) :
    ellipsoidPrec inp = 60 * ellipsoidW inp + 6 * inp.dim + 20 := rfl

theorem ellipsoidSteps_eq (inp : EllipsoidInput) :
    ellipsoidSteps inp = 32 * inp.dim * inp.dim * ellipsoidW inp + 1 := rfl

theorem ellipsoidBoundExp_eq (inp : EllipsoidInput) :
    ellipsoidBoundExp inp = ellipsoidPrec inp + 98 * ellipsoidW inp + inp.dim + 10 := rfl

theorem mem_fattenedPolytope_iff {p : ℕ} {cs : List IntegerProgram.Inequality} {x : Fin p → ℝ} :
    x ∈ fattenedPolytope p cs ↔
      ∀ c ∈ cs, (∑ j : Fin p, (c.coeffs.getD j.val 0 : ℝ) * x j) ≤ (c.rhs : ℝ) + 1 / 2 := Iff.rfl

theorem toRealVec_apply (p S : ℕ) (c : List ℤ) (i : Fin p) :
    toRealVec p S c i = (c.getD i.val 0 : ℝ) / (S : ℝ) := rfl

theorem toRealMat_apply (p S : ℕ) (Q : List (List ℤ)) (i j : Fin p) :
    toRealMat p S Q i j = (rowEntry Q i.val j.val : ℝ) / (S : ℝ) := rfl

theorem intMatVec_eq (p : ℕ) (Q : List (List ℤ)) (a : List ℤ) :
    intMatVec p Q a = (List.range p).map fun i => ListMatrix.dotProduct p (Q.getD i []) a := rfl

theorem constraintViolated_eq (p S : ℕ) (Q : List (List ℤ)) (c : List ℤ)
    (ineq : IntegerProgram.Inequality) :
    constraintViolated p S Q c ineq =
      let ac := ListMatrix.dotProduct p ineq.coeffs c
      let slack := (2 * ineq.rhs + 1) * (S : ℤ) - 2 * ac
      let qa := intQuadForm p Q ineq.coeffs
      decide (slack < 0) || decide ((4 * (p * p : ℕ) : ℤ) * (slack * slack) < (S : ℤ) * qa) := rfl

@[simp] theorem mkEllipsoidParams_dim (inp : EllipsoidInput) :
    (mkEllipsoidParams inp).dim = inp.dim := rfl
@[simp] theorem mkEllipsoidParams_constraints (inp : EllipsoidInput) :
    (mkEllipsoidParams inp).constraints = inp.constraints := rfl
@[simp] theorem mkEllipsoidParams_scale (inp : EllipsoidInput) :
    (mkEllipsoidParams inp).scale = 2 ^ ellipsoidPrec inp := rfl
@[simp] theorem mkEllipsoidParams_minQuad (inp : EllipsoidInput) :
    (mkEllipsoidParams inp).minQuad = 2 ^ (ellipsoidPrec inp - 2 * inp.expMin) := rfl
@[simp] theorem mkEllipsoidParams_maxEntry (inp : EllipsoidInput) :
    (mkEllipsoidParams inp).maxEntry = 2 ^ ellipsoidBoundExp inp := rfl

@[simp] theorem ellipsoidInit_active (inp : EllipsoidInput) :
    (ellipsoidInit inp).active = decide (2 ≤ inp.dim) := rfl
@[simp] theorem ellipsoidInit_found (inp : EllipsoidInput) :
    (ellipsoidInit inp).found = false := rfl
@[simp] theorem ellipsoidInit_shape (inp : EllipsoidInput) :
    (ellipsoidInit inp).shape = tabulateTable inp.dim inp.dim fun i j =>
      if i = j then ((2 ^ (ellipsoidPrec inp + 2 * inp.expR) : ℕ) : ℤ) else 0 := rfl
@[simp] theorem ellipsoidInit_center (inp : EllipsoidInput) :
    (ellipsoidInit inp).center = List.replicate inp.dim 0 := rfl

theorem ellipsoidStep_eq (par : EllipsoidParams) (st : EllipsoidState) :
    ellipsoidStep par st =
      if !st.active then st
      else
        let p := par.dim
        let S := par.scale
        match par.constraints.find? (constraintViolated p S st.shape st.center) with
        | none => { st with active := false, found := true }
        | some ineq =>
          let a := ineq.coeffs
          let v := intMatVec p st.shape a
          let Da := ListMatrix.dotProduct p a v
          if decide (2 ≤ p) && decide ((par.minQuad : ℤ) ≤ Da) && decide (0 < Da) then
            let s : ℕ := natSqrtFloor (Da.toNat * S) + 1
            let cNew : List ℤ := (List.range p).map fun i =>
              st.center.getD i 0 - intDivPos (3 * (S : ℤ) * v.getD i 0) (4 * (p + 1) * s)
            let p2 : ℕ := p * p
            let κNum : ℕ := 32 * p2 + 1
            let κDen : ℕ := 32 * p2
            let τNum : ℕ := 16 * p2 - 1
            let τDen : ℕ := 16 * (p2 - 1)
            let σDen : ℕ := (p + 1) * (4 * p - 1)
            let qDen : ℕ := κDen * τDen * σDen * Da.toNat
            let QNew : List (List ℤ) := tabulateTable p p fun i j =>
              let i' := min i j
              let j' := max i j
              let rawNum : ℤ := ((κNum * τNum : ℕ) : ℤ) *
                (((σDen : ℤ) * Da) * rowEntry st.shape i' j' -
                  ((6 * p : ℕ) : ℤ) * (v.getD i' 0 * v.getD j' 0))
              intDivPos rawNum qDen + if i = j then ((2 * p : ℕ) : ℤ) else 0
            let okQ := QNew.all fun row => row.all fun z => decide (z.natAbs ≤ par.maxEntry)
            let okC := cNew.all fun z => decide (z.natAbs ≤ par.maxEntry)
            if okQ && okC then
              { active := true, found := false, shape := QNew, center := cNew }
            else
              { st with active := false, found := false }
          else
            { st with active := false, found := false } := rfl

theorem shallowCutEllipsoid_eq (inp : EllipsoidInput) :
    shallowCutEllipsoid inp =
      let final := (ellipsoidStep (mkEllipsoidParams inp))^[ellipsoidSteps inp] (ellipsoidInit inp)
      if final.found then some (final.shape, final.center) else none := rfl

end Papers.arxiv_2410_14272
