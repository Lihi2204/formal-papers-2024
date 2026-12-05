module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjie Wang, Denis Deratani Mauá, Guy Van
   den Broeck, YooJung Choi, "A Compositional Atlas for Algebraic Circuits", arXiv:2412.05481,
   https://arxiv.org/abs/2412.05481. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.SharpP.Metric
public import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT
public import CslibFrontier.Computability.Complexity.Problems.Partition
public import Mathlib.Algebra.Order.Ring.Rat
public import Papers.arxiv_2412_05481.BasicOps
public import Papers.arxiv_2412_05481.BoolCircuitDAG

import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
import CslibFrontier.Computability.Complexity.Problems.SharpThreeSAT
import CslibFrontier.Computability.Complexity.Problems.SubsetSum.Digits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# `MaxTropRat`, `X`-Deterministic 2AMC Carrier, and `#NumberPartition` Hardness (Theorem 10)

This module formalizes **Theorem 10 (`main.tex:1483-1496`)** of *"A Compositional Atlas for
Algebraic Circuits"* (`arXiv:2412.05481`):

> **Theorem 10 (`twoAMC_xDet_sharpPMetricHard`)**: 2AMC is `#P`-hard (under polynomial-time
> metric reductions, `Cslib.Complexity.SharpPMetricHard`), even when restricted to univariate
> Boolean circuits that are reachable, smooth, decomposable, deterministic, node-deterministic,
> and `X`-deterministic, paired with the fixed constant-time elementwise transformation
> `xDetEqOneMap (s ↦ ⟦s = 1⟧)` from the rational max-tropical semiring `MaxTropRat` to `ℕ` (and
> to `ℝ≥0`).

The proof follows `main.tex:1487-1496` end-to-end unconditionally under standard Lean axioms:
1. `#PositiveOneInExactThreeSATThree ≤_p #SubsetSum` (`oneInThreeToSubsetSum`): parsimonious
   base-4 digit encoding producing strictly positive binary numbers, transferring `#P`-hardness
   from `CslibFrontier`'s `SharpThreeSAT_sharpPComplete` and
   `parsimoniousReducible_SharpThreeSAT_SharpPositiveOneInExactThreeSATThree`.
2. `#SubsetSum ≤_m #PosNumberPartition` (`sharpNumberPartition_toPartition`,
   `sharpPosNumberPartition_sharpPMetricHard`): Karp's `SubsetSum.toPartition` appends
   `[xs.sum + 1, 2 * t + 1]`, yielding strictly positive integers with
   `sharpNumberPartition (SubsetSum.toPartition x) = 2 * sharpSubsetSum x`.
3. `#PosNumberPartition ≤_p 2AMC` (`partToValidTwoAMCXDet`, `partToValidTwoAMCXDet_eval`):
   constructs the exact circuit `φ_n = ⋀_{i=1}^n ((X_i ∧ Y_i) ∨ (¬X_i ∧ ¬Y_i))` with
   `MaxTropRat` inner weights `ω'(Y_i) = k_i / c`, `ω'(¬Y_i) = 0` (multiplicative identity `1`
   in `MaxTropRat`), outer weights `ω ≡ 1`, and transformation `τ(s) = ⟦s = 1⟧`.

## Main definitions

* `MaxTropRat`: rational max-tropical commutative semiring `(ℚ ∪ {-∞}, max, +, -∞, 0)`.
* `xDetEqOneMap`: constant-time transformation `s ↦ if s = some 1 then 1 else 0`.
* `TwoAMCXDetInstance`, `TwoAMCXDetInstance.Valid`, `ValidTwoAMCXDetInstance`,
  `ValidTwoAMCXDetInstance.eval`: concrete binary-encoded 2AMC problem restricted to valid
  reachable, smooth, decomposable, univariate, deterministic, node-deterministic,
  `X`-deterministic circuits.
* `sharpSubsetSum`, `sharpNumberPartition`, `PosNumberPartition`: counting versions of
  Subset Sum and positive Number Partition.
* `partToTwoAMCXDet`, `partToValidTwoAMCXDet`: polynomial-time reduction of `main.tex:1488-1495`.

## Main results

* `sharpPosNumberPartition_sharpPMetricHard`: counting positive Number Partition is `#P`-hard
  under polynomial-time metric reductions.
* `partToTwoAMCXDet_valid`, `partToValidTwoAMCXDet_eval`, `partToTwoAMCXDet_eval_eq_nnreal`:
  validity, parsimonious correctness, and `ℝ≥0` probability-semiring bridge.
* `twoAMC_xDet_sharpPMetricHard`: **Theorem 10** (`main.tex:1483-1496`).
* `witness_twoAMC_xDet_valid`: concrete non-vacuity witness on `ks = [1, 2, 3]` (`eval = 2`).
-/

public section

namespace Papers.arxiv_2412_05481

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Rational Max-Tropical Semiring `MaxTropRat` -/

/-- The rational max-tropical commutative semiring `(ℚ ∪ {-∞}, max, +, -∞, 0)` used as the
inner semiring in Theorem 10 (`main.tex:1493`). Here `none` denotes `-∞` (additive zero) and
`some q` denotes `q : ℚ`, with multiplicative identity `1 = some 0`. -/
@[ext]
structure MaxTropRat : Type where
  /-- Underlying value in `ℚ ∪ {-∞}` (`none` is `-∞`). -/
  val : Option ℚ
  deriving DecidableEq, Repr

/-- Embedding a rational number `q : ℚ` into `MaxTropRat`. -/
@[expose] def MaxTropRat.ofRat (q : ℚ) : MaxTropRat := ⟨some q⟩

/-- Additive identity `-∞` of `MaxTropRat`. -/
instance : Zero MaxTropRat := ⟨⟨none⟩⟩

/-- Multiplicative identity `0 : ℚ` of `MaxTropRat`. -/
instance : One MaxTropRat := ⟨⟨some 0⟩⟩

/-- Semiring addition (`max`) in `MaxTropRat`. -/
instance : Add MaxTropRat :=
  ⟨fun a b ↦ match a.val, b.val with
    | none, _ => b
    | _, none => a
    | some x, some y => ⟨some (max x y)⟩⟩

/-- Semiring multiplication (`+` in `ℚ`, with `-∞` absorbing) in `MaxTropRat`. -/
instance : Mul MaxTropRat :=
  ⟨fun a b ↦ match a.val, b.val with
    | none, _ => ⟨none⟩
    | _, none => ⟨none⟩
    | some x, some y => ⟨some (x + y)⟩⟩

/-- `MaxTropRat` is a commutative semiring. -/
instance : CommSemiring MaxTropRat where
  add_assoc a b c := by
    rcases a with ⟨va⟩; rcases b with ⟨vb⟩; rcases c with ⟨vc⟩
    cases va <;> cases vb <;> cases vc <;>
      first | rfl | exact congrArg (MaxTropRat.mk ∘ some) (max_assoc _ _ _)
  zero_add a := by rcases a with ⟨va⟩; cases va <;> rfl
  add_zero a := by rcases a with ⟨va⟩; cases va <;> rfl
  add_comm a b := by
    rcases a with ⟨va⟩; rcases b with ⟨vb⟩
    cases va <;> cases vb <;>
      first | rfl | exact congrArg (MaxTropRat.mk ∘ some) (max_comm _ _)
  nsmul := nsmulRec
  mul_assoc a b c := by
    rcases a with ⟨va⟩; rcases b with ⟨vb⟩; rcases c with ⟨vc⟩
    cases va <;> cases vb <;> cases vc <;>
      first | rfl | exact congrArg (MaxTropRat.mk ∘ some) (add_assoc _ _ _)
  one_mul a := by
    rcases a with ⟨va⟩
    cases va with
    | none => rfl
    | some x => exact congrArg (MaxTropRat.mk ∘ some) (zero_add x)
  mul_one a := by
    rcases a with ⟨va⟩
    cases va with
    | none => rfl
    | some x => exact congrArg (MaxTropRat.mk ∘ some) (add_zero x)
  mul_comm a b := by
    rcases a with ⟨va⟩; rcases b with ⟨vb⟩
    cases va <;> cases vb <;>
      first | rfl | exact congrArg (MaxTropRat.mk ∘ some) (add_comm _ _)
  zero_mul a := by rcases a with ⟨va⟩; cases va <;> rfl
  mul_zero a := by rcases a with ⟨va⟩; cases va <;> rfl
  left_distrib a b c := by
    rcases a with ⟨va⟩; rcases b with ⟨vb⟩; rcases c with ⟨vc⟩
    cases va <;> cases vb <;> cases vc <;>
      first | rfl | exact congrArg (MaxTropRat.mk ∘ some) (add_max _ _ _)
  right_distrib a b c := by
    rcases a with ⟨va⟩; rcases b with ⟨vb⟩; rcases c with ⟨vc⟩
    cases va <;> cases vb <;> cases vc <;>
      first | rfl | exact congrArg (MaxTropRat.mk ∘ some) (max_add _ _ _)

/-- Multiplication in `MaxTropRat` corresponds to rational addition. -/
theorem MaxTropRat.ofRat_mul (q₁ q₂ : ℚ) :
    MaxTropRat.ofRat q₁ * MaxTropRat.ofRat q₂ = MaxTropRat.ofRat (q₁ + q₂) := rfl

/-- The multiplicative identity `1` in `MaxTropRat` is `ofRat 0`. -/
theorem MaxTropRat.ofRat_zero : MaxTropRat.ofRat 0 = 1 := rfl

/-- Finite products in `MaxTropRat` correspond to finite sums in `ℚ`. -/
theorem MaxTropRat.finset_prod_ofRat {α : Type*} (s : Finset α) (f : α → ℚ) :
    ∏ i ∈ s, MaxTropRat.ofRat (f i) = MaxTropRat.ofRat (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ofRat_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ofRat_mul]

/-- Fixed constant-time elementwise transformation `τ(s) = 1` if `s = 1` (i.e., `some 1`) and `0`
otherwise (`main.tex:1494`). -/
@[expose] def xDetEqOneMap (s : MaxTropRat) : ℕ :=
  if s.val = some 1 then 1 else 0

/-- `xDetEqOneMap` preserves `0` (`-∞ ↦ 0`). -/
theorem xDetEqOneMap_zero : xDetEqOneMap 0 = 0 := by decide

/-- Evaluating `xDetEqOneMap` on `MaxTropRat.ofRat q` tests whether `q = 1`. -/
theorem xDetEqOneMap_ofRat (q : ℚ) :
    xDetEqOneMap (MaxTropRat.ofRat q) = if q = 1 then 1 else 0 := by
  unfold xDetEqOneMap MaxTropRat.ofRat
  simp only [Option.some.injEq]

/-! ### 2. Restricted 2AMC Problem Carrier for `X`-Deterministic Circuits -/

/-- Concrete 2AMC instance over a univariate Boolean circuit DAG with variable partition
`X = {0, ..., numX - 1}` and `Y = {numX, ..., numX + numY - 1}`, outer counting weights in `ℕ`,
and inner `MaxTropRat` rational weights `(p / q)` encoded as pairs `(p, q) : ℕ × ℕ`, using the
fixed transformation `xDetEqOneMap`. -/
@[ext]
structure TwoAMCXDetInstance : Type where
  /-- Number of outer (`X`) Boolean variables. -/
  numX : ℕ
  /-- Number of inner (`Y`) Boolean variables. -/
  numY : ℕ
  /-- Topologically ordered univariate Boolean circuit gates. -/
  gates : List BoolGate
  /-- Outer literal weights `(ωX(X_i, false), ωX(X_i, true))` for `0 ≤ i < numX`. -/
  weightsX : List (ℕ × ℕ)
  /-- Inner literal rational weights `((p₀, q₀), (p₁, q₁))` representing
  `(MaxTropRat.ofRat (p₀ / q₀), MaxTropRat.ofRat (p₁ / q₁))` for `0 ≤ i < numY`. -/
  weightsY : List ((ℕ × ℕ) × (ℕ × ℕ))
  deriving DecidableEq, Repr

/-- Outer variable set `X = {0, ..., numX - 1}` of a `TwoAMCXDetInstance`. -/
@[expose] def TwoAMCXDetInstance.xVars (inst : TwoAMCXDetInstance) :
    Finset (Fin (inst.numX + inst.numY)) :=
  Finset.univ.filter fun v ↦ v.1 < inst.numX

/-- Inner variable set `Y = {numX, ..., numX + numY - 1}` of a `TwoAMCXDetInstance`. -/
@[expose] def TwoAMCXDetInstance.yVars (inst : TwoAMCXDetInstance) :
    Finset (Fin (inst.numX + inst.numY)) :=
  Finset.univ.filter fun v ↦ inst.numX ≤ v.1

/-- Membership characterization for `TwoAMCXDetInstance.xVars`. -/
theorem TwoAMCXDetInstance.mem_xVars_iff (inst : TwoAMCXDetInstance)
    (v : Fin (inst.numX + inst.numY)) : v ∈ inst.xVars ↔ v.1 < inst.numX := by
  simp [xVars]

/-- Membership characterization for `TwoAMCXDetInstance.yVars`. -/
theorem TwoAMCXDetInstance.mem_yVars_iff (inst : TwoAMCXDetInstance)
    (v : Fin (inst.numX + inst.numY)) : v ∈ inst.yVars ↔ inst.numX ≤ v.1 := by
  simp [yVars]

/-- `X` and `Y` are disjoint in every `TwoAMCXDetInstance`. -/
theorem TwoAMCXDetInstance.disjoint_xVars_yVars (inst : TwoAMCXDetInstance) :
    Disjoint inst.xVars inst.yVars := by
  rw [Finset.disjoint_left]
  intro v hx hy
  simp only [xVars, yVars, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  omega

/-- `X ∪ Y = univ` in every `TwoAMCXDetInstance`. -/
theorem TwoAMCXDetInstance.xVars_union_yVars (inst : TwoAMCXDetInstance) :
    inst.xVars ∪ inst.yVars = Finset.univ := by
  ext v
  simp only [xVars, yVars, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  omega

/-- Structural validity predicate for Theorem 10: the circuit DAG is well-formed and its semantic
`AlgCircuit` is reachable, smooth, decomposable, univariate, deterministic, node-deterministic,
and `X`-deterministic over `xVars`, spanning `Finset.univ`. -/
structure TwoAMCXDetInstance.Valid (inst : TwoAMCXDetInstance) : Prop where
  /-- Well-formed topological circuit DAG. -/
  wf : BoolCircuitDAG.IsWellFormed (inst.numX + inst.numY) inst.gates
  /-- One weight pair per `X`-variable. -/
  weightsX_len : inst.weightsX.length = inst.numX
  /-- One weight pair per `Y`-variable. -/
  weightsY_len : inst.weightsY.length = inst.numY
  /-- Every node is reachable from the root. -/
  reachable : (BoolCircuitDAG.toAlgCircuit _ _ wf).IsReachable
  /-- The circuit is smooth. -/
  smooth : (BoolCircuitDAG.toAlgCircuit _ _ wf).IsSmooth
  /-- The circuit is decomposable. -/
  decomposable : (BoolCircuitDAG.toAlgCircuit _ _ wf).IsDecomposable
  /-- The circuit is univariate. -/
  univariate : (BoolCircuitDAG.toAlgCircuit _ _ wf).IsUnivariate
  /-- The circuit is deterministic. -/
  deterministic : (BoolCircuitDAG.toAlgCircuit _ _ wf).IsDeterministic
  /-- The circuit is node-deterministic. -/
  nodeDeterministic : (BoolCircuitDAG.toAlgCircuit _ _ wf).IsNodeDeterministic
  /-- The circuit is `X`-deterministic with respect to `xVars`. -/
  xDeterministic : (BoolCircuitDAG.toAlgCircuit _ _ wf).IsXDeterministic inst.xVars
  /-- The circuit spans all `numX + numY` variables. -/
  vars_eq : (BoolCircuitDAG.toAlgCircuit _ _ wf).vars = Finset.univ

/-- Restricted instance type containing ONLY valid reachable, smooth, decomposable, univariate,
deterministic, node-deterministic, `X`-deterministic 2AMC instances. -/
abbrev ValidTwoAMCXDetInstance : Type :=
  { inst : TwoAMCXDetInstance // inst.Valid }

/-- Tuple representation of `TwoAMCXDetInstance` for standard binary encoding. -/
@[expose] def TwoAMCXDetInstance.toTuple (inst : TwoAMCXDetInstance) :
    (ℕ × ℕ) × (List BoolGate × (List (ℕ × ℕ) × List ((ℕ × ℕ) × (ℕ × ℕ)))) :=
  ((inst.numX, inst.numY), (inst.gates, (inst.weightsX, inst.weightsY)))

/-- Tuple representation of a `TwoAMCXDetInstance.mk` constructor. -/
theorem TwoAMCXDetInstance.toTuple_mk (numX numY : ℕ) (gates : List BoolGate)
    (weightsX : List (ℕ × ℕ)) (weightsY : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    (TwoAMCXDetInstance.mk numX numY gates weightsX weightsY).toTuple =
      ((numX, numY), (gates, (weightsX, weightsY))) := rfl

/-- Standard binary encoding of `TwoAMCXDetInstance`. -/
@[expose] def encTwoAMCXDetInstance : TwoAMCXDetInstance ↪ List Bool :=
  let encT := encPair (encPair encNat encNat)
    (encPair (encList encBoolGate)
      (encPair (encList (encPair encNat encNat))
        (encList (encPair (encPair encNat encNat) (encPair encNat encNat)))))
  ⟨fun inst ↦ encT inst.toTuple, fun a b h ↦ by
    have h' := encT.injective h
    cases a; cases b
    simp only [TwoAMCXDetInstance.toTuple, Prod.mk.injEq] at h'
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩ := h'
    rfl⟩

/-- Standard binary encoding of `ValidTwoAMCXDetInstance`. -/
@[expose] def encValidTwoAMCXDetInstance : ValidTwoAMCXDetInstance ↪ List Bool :=
  ⟨fun inst ↦ encTwoAMCXDetInstance inst.1,
    fun _ _ h ↦ Subtype.ext (encTwoAMCXDetInstance.injective h)⟩

/-- Exact `X`-literal weight function read from a `TwoAMCXDetInstance`. -/
@[expose] def TwoAMCXDetInstance.omegaX (inst : TwoAMCXDetInstance)
    (i : Fin (inst.numX + inst.numY)) (b : Bool) : ℕ :=
  let p := inst.weightsX.getD i.1 (1, 1)
  if b then p.2 else p.1

/-- `omegaX` at an in-bounds `X`-variable index reads directly from `weightsX[i]`. -/
theorem TwoAMCXDetInstance.omegaX_of_lt (inst : TwoAMCXDetInstance)
    {i : Fin (inst.numX + inst.numY)} (hi : i.1 < inst.weightsX.length) (b : Bool) :
    inst.omegaX i b = if b then inst.weightsX[i.1].2 else inst.weightsX[i.1].1 := by
  unfold omegaX
  rw [List.getD_eq_getElem _ _ hi]

/-- Exact `Y`-literal weight function in `MaxTropRat` read from a `TwoAMCXDetInstance`. -/
@[expose] def TwoAMCXDetInstance.omegaY (inst : TwoAMCXDetInstance)
    (i : Fin (inst.numX + inst.numY)) (b : Bool) : MaxTropRat :=
  let p := inst.weightsY.getD (i.1 - inst.numX) ((0, 1), (0, 1))
  let q := if b then p.2 else p.1
  MaxTropRat.ofRat ((q.1 : ℚ) / (q.2 : ℚ))

/-- `omegaY` at an in-bounds `Y`-variable index reads directly from `weightsY[i - numX]`. -/
theorem TwoAMCXDetInstance.omegaY_of_lt (inst : TwoAMCXDetInstance)
    {i : Fin (inst.numX + inst.numY)} (hi : i.1 - inst.numX < inst.weightsY.length) (b : Bool) :
    inst.omegaY i b =
      let q := if b then inst.weightsY[i.1 - inst.numX].2 else inst.weightsY[i.1 - inst.numX].1
      MaxTropRat.ofRat ((q.1 : ℚ) / (q.2 : ℚ)) := by
  unfold omegaY
  rw [List.getD_eq_getElem _ _ hi]

/-- Exact 2AMC value of a valid `X`-deterministic circuit instance, defined directly via
`twoAMCValue` on its semantic `AlgCircuit` with inner semiring `MaxTropRat`, outer semiring `ℕ`,
and fixed transformation `xDetEqOneMap`. -/
@[expose] noncomputable def ValidTwoAMCXDetInstance.eval (inst : ValidTwoAMCXDetInstance) : ℕ :=
  let C := BoolCircuitDAG.toAlgCircuit (inst.1.numX + inst.1.numY) inst.1.gates inst.2.wf
  twoAMCValue inst.1.xVars inst.1.yVars C.evalRoot inst.1.omegaY inst.1.omegaX xDetEqOneMap
    (fun _ ↦ false)

/-- Explicit sum expansion of `ValidTwoAMCXDetInstance.eval`. -/
theorem ValidTwoAMCXDetInstance.eval_eq_sum (inst : ValidTwoAMCXDetInstance) :
    inst.eval =
      let C := BoolCircuitDAG.toAlgCircuit (inst.1.numX + inst.1.numY) inst.1.gates inst.2.wf
      ∑ wX : Assign (fun _ : Fin (inst.1.numX + inst.1.numY) ↦ Bool) inst.1.xVars,
        xDetEqOneMap (∑ wY : Assign (fun _ : Fin (inst.1.numX + inst.1.numY) ↦ Bool) inst.1.yVars,
          supportMap (S := BoolSemiring) (S' := MaxTropRat)
            (C.evalRoot (override (override (fun _ ↦ false) wX) wY)) *
            ∏ j ∈ inst.1.yVars, inst.1.omegaY j (override (override (fun _ ↦ false) wX) wY j)) *
        ∏ i ∈ inst.1.xVars, inst.1.omegaX i (override (fun _ ↦ false) wX i) := by
  unfold eval
  exact twoAMCValue_eq_sum ..

/-! ### 3. Stage A & B: `#P`-Hardness of Counting Positive Number Partition -/

/-- Counting version of Subset Sum (`#SubsetSum`): number of index subsets
`S ⊆ Fin inst.numbers.length` whose elements sum to `inst.target`. -/
@[expose] def sharpSubsetSum (inst : SubsetSumInstance) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin inst.numbers.length) ↦
    ∑ i ∈ S, inst.numbers.get i = inst.target).card

/-- Counting version of Number Partition (`#NumberPartition`): number of index subsets
`S ⊆ Fin ks.length` such that `2 * ∑ i ∈ S, ks[i] = ks.sum`. -/
@[expose] def sharpNumberPartition (ks : List ℕ) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin ks.length) ↦
    2 * (∑ i ∈ S, ks.get i) = ks.sum).card

/-- The empty list has exactly one balanced partition (the empty subset). -/
theorem sharpNumberPartition_nil : sharpNumberPartition [] = 1 := by
  unfold sharpNumberPartition
  have huniq : Unique (Finset (Fin ([] : List ℕ).length)) :=
    ⟨⟨∅⟩, fun S ↦ by ext x; exact Fin.elim0 x⟩
  rw [Finset.filter_true_of_mem (fun S _ ↦ by rw [huniq.uniq S]; simp), Finset.card_univ,
    Fintype.card_unique]

/-- A list with odd sum has zero balanced partitions. -/
theorem sharpNumberPartition_eq_zero_of_odd {ks : List ℕ}
    (hodd : 2 * (ks.sum >>> 1) ≠ ks.sum) : sharpNumberPartition ks = 0 := by
  unfold sharpNumberPartition
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S _ heq
  apply hodd
  rw [Nat.shiftRight_eq_div_pow, pow_one]
  omega

/-- Indicator-sum expansion of `sharpNumberPartition`. -/
theorem sharpNumberPartition_eq_sum (ks : List ℕ) :
    sharpNumberPartition ks =
      ∑ S : Finset (Fin ks.length), if 2 * (∑ i ∈ S, ks.get i) = ks.sum then 1 else 0 := by
  unfold sharpNumberPartition
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- Subtype of lists of strictly positive integers (`main.tex:1488`). -/
abbrev PosNumberPartition : Type :=
  { ks : List ℕ // ∀ k ∈ ks, 0 < k }

/-- Standard binary encoding of `PosNumberPartition`. -/
@[expose] def encPosNumberPartition : PosNumberPartition ↪ List Bool :=
  ⟨fun ks ↦ encList encNat ks.1,
    fun _ _ h ↦ Subtype.ext ((encList encNat).injective h)⟩

/-- Parsimonious base-4 digit reduction from `#PositiveOneInExactThreeSATThree` to `#SubsetSum`:
each occurring variable `i` gets the positive integer `∑_{j : v_i ∈ clause j} 4^j`, and the
target is `∑_{j < m} 4^j`. -/
@[expose] def oneInThreeToSubsetSum (φ : CNF ℕ) : SubsetSumInstance :=
  if PositiveOneInExactThreeSATThree.syntaxCheck φ then
    { numbers := (List.range φ.distinctVars.length).map fun i ↦
        (((List.range φ.length).filter (ThreeSAT.covers φ i true)).map (4 ^ ·)).sum
      target := ((List.range φ.length).map (4 ^ ·)).sum }
  else ⟨[], 1⟩

private theorem oneInThreeToSubsetSum_pos (φ : CNF ℕ) :
    ∀ a ∈ (oneInThreeToSubsetSum φ).numbers, 0 < a := by
  unfold oneInThreeToSubsetSum
  by_cases hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true
  · simp only [hs, ↓reduceIte, List.mem_map, List.mem_range]
    rintro a ⟨i, hi, rfl⟩
    have hsyn := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hs
    have hpos := (OneSAT.positiveCheck_iff φ).mp hsyn.2.1
    have hmem_v : φ.distinctVars[i] ∈ φ.vars := by
      have h1 : φ.distinctVars[i] ∈ φ.distinctVars := List.getElem_mem hi
      exact CNF.mem_distinctVars.mp h1
    obtain ⟨c, hc, b, hlit⟩ := CNF.mem_vars.mp hmem_v
    have hb : b = true := hpos c hc (φ.distinctVars[i], b) hlit
    subst hb
    obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc
    have hcov : ThreeSAT.covers φ i true j = true := by
      rw [ThreeSAT.covers_eq_true_iff]
      refine ⟨(φ.distinctVars[i], true), ?_, ?_, rfl⟩
      · rw [List.getD_eq_getElem _ _ hj, hcj]; exact hlit
      · exact (CNF.nodup_distinctVars φ).idxOf_getElem i hi
    have h4mem : 4 ^ j ∈ ((List.range φ.length).filter (ThreeSAT.covers φ i true)).map (4 ^ ·) :=
      List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj, hcov⟩, rfl⟩
    have hle := List.le_sum_of_mem h4mem
    have h4pos : 0 < 4 ^ j := Nat.pos_of_ne_zero (by positivity)
    omega
  · have hsf : PositiveOneInExactThreeSATThree.syntaxCheck φ = false := Bool.eq_false_iff.mpr hs
    simp [hsf]

private theorem list_sum_map_filter_range (m : ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) :
    (((List.range m).filter p).map f).sum =
      ∑ j ∈ (Finset.range m).filter (fun j ↦ p j = true), f j := by
  have hnd : ((List.range m).filter p).Nodup := List.nodup_range.filter p
  rw [← List.sum_toFinset _ hnd]
  congr 1
  ext j
  simp [List.mem_toFinset]

private theorem sharpSubsetSum_oneInThreeToSubsetSum (φ : CNF ℕ) :
    sharpSubsetSum (oneInThreeToSubsetSum φ) = SharpPositiveOneInExactThreeSATThree φ := by
  classical
  unfold oneInThreeToSubsetSum SharpPositiveOneInExactThreeSATThree
  by_cases hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true
  · simp only [hs, ↓reduceIte]
    have hsyn := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hs
    have hcl := hsyn.1
    have hpos := (OneSAT.positiveCheck_iff φ).mp hsyn.2.1
    set vs := φ.distinctVars
    set n := vs.length
    set m := φ.length
    set nums : List ℕ := (List.range n).map fun i ↦
      (((List.range m).filter (ThreeSAT.covers φ i true)).map (4 ^ ·)).sum
    set T : ℕ := ((List.range m).map (4 ^ ·)).sum
    have hlen : nums.length = n := by simp [nums]
    have hT_eq : T = ∑ j ∈ Finset.range m, 1 * 4 ^ j := by
      simp only [T, one_mul]
      rw [← List.sum_toFinset _ List.nodup_range]
      congr 1; ext j; simp [List.mem_toFinset]
    have hsum_eq : ∀ S : Finset (Fin n),
        (∑ i ∈ S, nums[i.1]'(by omega)) =
          ∑ j ∈ Finset.range m,
            (S.filter fun i ↦ ThreeSAT.covers φ i.1 true j = true).card * 4 ^ j := by
      intro S
      have hterm : ∀ i : Fin n,
          nums[i.1]'(by omega) =
            ∑ j ∈ (Finset.range m).filter (fun j ↦ ThreeSAT.covers φ i.1 true j = true), 4 ^ j := by
        intro i
        simp only [nums, List.getElem_map, List.getElem_range]
        exact list_sum_map_filter_range m (ThreeSAT.covers φ i.1 true) (4 ^ ·)
      calc
        ∑ i ∈ S, nums[i.1]'(by omega)
            = ∑ i ∈ S, ∑ j ∈ Finset.range m,
                if ThreeSAT.covers φ i.1 true j = true then 4 ^ j else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hterm i, Finset.sum_filter]
        _ = ∑ j ∈ Finset.range m, ∑ i ∈ S,
              if ThreeSAT.covers φ i.1 true j = true then 4 ^ j else 0 := Finset.sum_comm
        _ = ∑ j ∈ Finset.range m,
              (S.filter fun i ↦ ThreeSAT.covers φ i.1 true j = true).card * 4 ^ j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hlt4 : ∀ (S : Finset (Fin n)) (j : ℕ), j < m →
        (S.filter fun i ↦ ThreeSAT.covers φ i.1 true j = true).card < 4 := by
      intro S j hj
      have hsub : (S.filter fun i ↦ ThreeSAT.covers φ i.1 true j = true).image (fun i ↦ vs[i.1]) ⊆
          (φ[j].map Prod.fst).toFinset := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        have hcov := (Finset.mem_filter.mp hi).2
        obtain ⟨l, hl, hidx, _⟩ := ThreeSAT.covers_eq_true_iff.mp hcov
        rw [List.getD_eq_getElem _ _ hj] at hl
        have hv_eq : vs[i.1] = l.1 := by
          have hl_mem : l.1 ∈ vs :=
            CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨φ[j], List.getElem_mem hj, l.2, hl⟩)
          have hlt := List.idxOf_lt_length_of_mem hl_mem
          have hget : vs[vs.idxOf l.1]'hlt = l.1 := List.getElem_idxOf hlt
          have hidx' : vs.idxOf l.1 = i.1 := hidx
          simpa only [hidx'] using hget
        rw [hv_eq, List.mem_toFinset]
        exact List.mem_map.mpr ⟨l, hl, rfl⟩
      have hinj : Set.InjOn (fun i : Fin n ↦ vs[i.1])
          ↑(S.filter fun i ↦ ThreeSAT.covers φ i.1 true j = true) := by
        intro a _ b _ hab
        exact Fin.ext (((CNF.nodup_distinctVars φ).getElem_inj_iff).mp hab)
      have hcard_eq := Finset.card_image_of_injOn hinj
      have hcard_le : ((S.filter fun i ↦ ThreeSAT.covers φ i.1 true j = true).image
          (fun i ↦ vs[i.1])).card ≤ (φ[j].map Prod.fst).toFinset.card := Finset.card_le_card hsub
      have hle3 : (φ[j].map Prod.fst).toFinset.card ≤ 3 := by
        calc (φ[j].map Prod.fst).toFinset.card
            ≤ (φ[j].map Prod.fst).length := List.toFinset_card_le _
          _ = φ[j].length := List.length_map _
          _ = 3 := (hcl φ[j] (List.getElem_mem hj)).1
      omega
    have hcount_iff : ∀ (σ : ℕ → Bool),
        let S : Finset (Fin n) := Finset.univ.filter fun i ↦ σ vs[i.1] = true
        (∑ i ∈ S, nums[i.1]'(by omega) = T) ↔ φ.evalOne σ = true := by
      intro σ
      dsimp only
      set S : Finset (Fin n) := Finset.univ.filter fun i ↦ σ vs[i.1] = true
      have hcard_eq : ∀ j (hj : j < m),
          (φ[j]).countP (Literal.eval σ) =
            (S.filter fun i ↦ ThreeSAT.covers φ i.1 true j = true).card := by
        intro j hj
        have hc_eq : (φ[j]).countP (Literal.eval σ) =
            (Finset.univ.filter fun k : Fin φ[j].length ↦
              Literal.eval σ (φ[j].get k) = true).card := by
          rw [List.countP_eq_length_filter]
          have h1 : ∀ (ls : List (Literal ℕ)) (p : Literal ℕ → Bool),
              (ls.filter p).length =
                (Finset.univ.filter fun k : Fin ls.length ↦ p (ls.get k) = true).card := by
            intro ls p
            induction ls with
            | nil => simp
            | cons a t ih =>
              rw [List.filter_cons]
              have hsplit :
                  (Finset.univ.filter fun k : Fin (a :: t).length ↦
                    p ((a :: t).get k) = true).card =
                  (if p a = true then 1 else 0) +
                  (Finset.univ.filter fun k : Fin t.length ↦ p (t.get k) = true).card := by
                have h2 : (Finset.univ.filter fun k : Fin (t.length + 1) ↦
                    p ((a :: t)[k.1]) = true).card =
                    (if p a = true then 1 else 0) +
                    (Finset.univ.filter fun k : Fin t.length ↦ p (t[k.1]) = true).card := by
                  rw [Fin.card_filter_univ_succ]
                  simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
                    List.getElem_cons_succ]
                  split_ifs <;> omega
                simpa only [List.length_cons, List.get_eq_getElem] using h2
              rw [hsplit, ← ih]
              cases hpa : p a <;> simp [Nat.add_comm]
          exact h1 φ[j] (Literal.eval σ)
        rw [hc_eq]
        refine Finset.card_bij (fun k _ ↦ ⟨vs.idxOf (φ[j].get k).1, by
            exact List.idxOf_lt_length_of_mem (CNF.mem_distinctVars.mpr
              (CNF.mem_vars.mpr ⟨φ[j], List.getElem_mem hj, (φ[j].get k).2, List.get_mem _ _⟩))⟩)
          ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hk ⊢
          have hkb : (φ[j].get k).2 = true := hpos φ[j] (List.getElem_mem hj) _ (List.get_mem _ _)
          have hmemv : (φ[j].get k).1 ∈ vs := CNF.mem_distinctVars.mpr
            (CNF.mem_vars.mpr ⟨φ[j], List.getElem_mem hj, (φ[j].get k).2, List.get_mem _ _⟩)
          have hidx_eq : vs[vs.idxOf (φ[j].get k).1]'(List.idxOf_lt_length_of_mem hmemv) =
              (φ[j].get k).1 := List.getElem_idxOf _
          refine ⟨?_, ?_⟩
          · rw [hidx_eq]
            rw [Literal.eval, hkb, beq_true] at hk
            exact hk
          · rw [ThreeSAT.covers_eq_true_iff]
            exact ⟨φ[j].get k, by rw [List.getD_eq_getElem _ _ hj]; exact List.get_mem _ _,
              rfl, hkb⟩
        · intro k₁ _ k₂ _ heq
          simp only [Fin.mk.injEq] at heq
          have hm1 : (φ[j].get k₁).1 ∈ vs := CNF.mem_distinctVars.mpr
            (CNF.mem_vars.mpr ⟨φ[j], List.getElem_mem hj, (φ[j].get k₁).2, List.get_mem _ _⟩)
          have hv12 : (φ[j].get k₁).1 = (φ[j].get k₂).1 := (List.idxOf_inj hm1).mp heq
          have hnd := (hcl φ[j] (List.getElem_mem hj)).2
          have : (φ[j].map Prod.fst)[k₁.1]'(by simp) =
              (φ[j].map Prod.fst)[k₂.1]'(by simp) := by
            simpa [List.get_eq_getElem] using hv12
          exact Fin.ext ((hnd.getElem_inj_iff).mp this)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi
          obtain ⟨l, hl, hidx, hlb⟩ := ThreeSAT.covers_eq_true_iff.mp hi.2
          rw [List.getD_eq_getElem _ _ hj] at hl
          obtain ⟨k, hkl⟩ := List.mem_iff_get.mp hl
          refine ⟨k, ?_, Fin.ext (by dsimp only; rw [hkl, hidx])⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hmemv : l.1 ∈ vs := CNF.mem_distinctVars.mpr
            (CNF.mem_vars.mpr ⟨φ[j], List.getElem_mem hj, l.2, hl⟩)
          have hv_eq : vs[i.1] = l.1 := by
            have hlt := List.idxOf_lt_length_of_mem hmemv
            have hget : vs[vs.idxOf l.1]'hlt = l.1 := List.getElem_idxOf hlt
            have hidx' : vs.idxOf l.1 = i.1 := hidx
            simpa only [hidx'] using hget
          rw [hkl, Literal.eval, hlb, ← hv_eq]
          simpa using hi.1
      rw [hsum_eq S, hT_eq, Nat.sum_range_mul_pow_inj (hlt4 S) (fun _ _ ↦ by omega),
        CNF.evalOne_eq_true_iff]
      constructor
      · intro h c hc
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
        rw [Clause.evalOne_eq_true_iff, hcard_eq j hj]
        exact h j hj
      · intro h j hj
        have hcl_j := (Clause.evalOne_eq_true_iff σ φ[j]).mp (h φ[j] (List.getElem_mem hj))
        rw [← hcard_eq j hj]
        exact hcl_j
    change sharpSubsetSum ⟨nums, T⟩ = φ.oneModelCount
    rw [CNF.oneModelCount_eq_card_filter
      (f := fun σ : ℕ → Bool ↦ Finset.univ.filter fun i : Fin n ↦ σ vs[i.1] = true)
      (P := fun S : Finset (Fin n) ↦ ∑ i ∈ S, nums[i.1]'(by omega) = T)]
    · unfold sharpSubsetSum
      let e : Finset (Fin nums.length) ≃ Finset (Fin n) := Equiv.finsetCongr (finCongr hlen)
      refine Finset.card_equiv e fun S ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.finsetCongr_apply,
        Finset.sum_map, Equiv.coe_toEmbedding, finCongr_apply, List.get_eq_getElem]
      rfl
    · intro σ τ _ _
      constructor
      · intro h v hv
        have hmem : v ∈ vs := CNF.mem_distinctVars.mpr hv
        have hlt : vs.idxOf v < n := List.idxOf_lt_length_of_mem hmem
        have hv_eq : vs[vs.idxOf v]'hlt = v := List.getElem_idxOf hlt
        have hiff := Finset.ext_iff.mp h ⟨vs.idxOf v, hlt⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv_eq] at hiff
        exact Bool.eq_iff_iff.mpr hiff
      · intro h
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hv : vs[i.1] ∈ φ.vars := CNF.mem_distinctVars.mp (List.getElem_mem i.2)
        rw [h vs[i.1] hv]
    · intro S
      constructor
      · intro hS
        let σ : ℕ → Bool := fun v ↦ decide (∃ i : Fin n, vs[i.1] = v ∧ i ∈ S)
        have hfS : (Finset.univ.filter fun i : Fin n ↦ σ vs[i.1] = true) = S := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ, decide_eq_true_eq]
          constructor
          · rintro ⟨i', hi', hmem⟩
            have heq : i' = i := Fin.ext (((CNF.nodup_distinctVars φ).getElem_inj_iff).mp hi')
            rwa [← heq]
          · intro hmem; exact ⟨i, rfl, hmem⟩
        refine ⟨σ, ?_, hfS⟩
        exact (hcount_iff σ).mp (by rwa [hfS])
      · rintro ⟨σ, hσ, rfl⟩
        exact (hcount_iff σ).mpr hσ
  · have hsf : PositiveOneInExactThreeSATThree.syntaxCheck φ = false := Bool.eq_false_iff.mpr hs
    have hinst_eq : (if PositiveOneInExactThreeSATThree.syntaxCheck φ = true then
        { numbers := (List.range φ.distinctVars.length).map fun i ↦
            (((List.range φ.length).filter (ThreeSAT.covers φ i true)).map (4 ^ ·)).sum
          target := ((List.range φ.length).map (4 ^ ·)).sum }
        else (⟨[], 1⟩ : SubsetSumInstance)) = ⟨[], 1⟩ := by simp [hsf]
    rw [hinst_eq]
    simp only [hsf, Bool.false_eq_true, ↓reduceIte, sharpSubsetSum]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _
    have hS : S = ∅ := by ext x; exact Fin.elim0 x
    subst hS; simp

private theorem computableInPolyTime_four_pow :
    ComputableInPolyTime (fun p : ℕ ↦ 4 ^ p) encUnary encNat := by
  exact ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 4)
    ComputableInPolyTime.id'

attribute [local fun_prop] computableInPolyTime_four_pow

private theorem computableInPolyTime_oneInThreeToSubsetSum :
    ComputableInPolyTime oneInThreeToSubsetSum encCNF encSubsetSum := by
  have hnums : ComputableInPolyTime (fun φ : CNF ℕ ↦
      (List.range φ.distinctVars.length).map fun i ↦
        (((List.range φ.length).filter (ThreeSAT.covers φ i true)).map (4 ^ ·)).sum)
      encCNF (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    have hfilt : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦
        (List.range p.1.length).filter (ThreeSAT.covers p.1 p.2 true))
        (encPair encCNF encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
      have h1 : ComputableInPolyTime
          (fun q : (CNF ℕ × ℕ) × ℕ ↦ ((q.1.1, q.1.2), true, q.2))
          (encPair (encPair encCNF encUnary) encUnary)
          (encPair (encPair encCNF encUnary) (encPair encBool encUnary)) := by fun_prop
      have h2 : ComputableInPolyTime
          (fun q : (CNF ℕ × ℕ) × ℕ ↦ (((q.1.1, q.1.2), true), q.2))
          (encPair (encPair encCNF encUnary) encUnary)
          (encPair (encPair (encPair encCNF encUnary) encBool) encUnary) := by fun_prop
      exact ThreeSAT.computableInPolyTime_covers.comp h2
    have hmap : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦
        ((List.range p.1.length).filter (ThreeSAT.covers p.1 p.2 true)).map (4 ^ ·))
        (encPair encCNF encUnary) (encList encNat) :=
      (ComputableInPolyTime.map computableInPolyTime_four_pow).comp hfilt
    exact ComputableInPolyTime.binary_sum.comp hmap
  have htarg : ComputableInPolyTime (fun φ : CNF ℕ ↦ ((List.range φ.length).map (4 ^ ·)).sum)
      encCNF encNat :=
    ComputableInPolyTime.binary_sum.comp
      ((ComputableInPolyTime.map computableInPolyTime_four_pow).comp (by fun_prop))
  have hgood : ComputableInPolyTime (fun φ : CNF ℕ ↦
      (⟨(List.range φ.distinctVars.length).map fun i ↦
          (((List.range φ.length).filter (ThreeSAT.covers φ i true)).map (4 ^ ·)).sum,
        ((List.range φ.length).map (4 ^ ·)).sum⟩ : SubsetSumInstance))
      encCNF encSubsetSum := by
    refine (hnums.prod htarg).of_enc_eq fun φ ↦ ?_
    rfl
  exact (PositiveOneInExactThreeSATThree.computableInPolyTime_syntaxCheck.ite'
    hgood (ComputableInPolyTime.const ⟨[], 1⟩)).of_enc_eq fun φ ↦ by
    unfold oneInThreeToSubsetSum; split_ifs <;> rfl

/-- Karp's `SubsetSum.toPartition` reduction is **exact 2-to-1** on solution counts:
`sharpNumberPartition (SubsetSum.toPartition x) = 2 * sharpSubsetSum x`. -/
theorem sharpNumberPartition_toPartition (x : SubsetSumInstance) :
    sharpNumberPartition (SubsetSum.toPartition x) = 2 * sharpSubsetSum x := by
  classical
  rcases x with ⟨xs, t⟩
  set n := xs.length
  set M := xs.sum
  set ys := SubsetSum.toPartition ⟨xs, t⟩
  have hylen : ys.length = n + 2 := by simp [ys, SubsetSum.toPartition, n]
  have hysum : ys.sum = 2 * (M + t + 1) := by
    simp only [ys, SubsetSum.toPartition, List.sum_append, List.sum_cons, List.sum_nil, M]
    omega
  have hy_lt : ∀ i : Fin n, ys[i.1]'(by omega) = xs[i.1] := fun i ↦ by
    simp only [ys, SubsetSum.toPartition]
    rw [List.getElem_append_left i.2]
  have hy_n : ys[n]'(by omega) = M + 1 := by
    simp only [ys, SubsetSum.toPartition]
    rw [List.getElem_append_right (le_refl _)]
    simp [M]
  have hy_n1 : ys[n + 1]'(by omega) = 2 * t + 1 := by
    simp only [ys, SubsetSum.toPartition]
    rw [List.getElem_append_right (by omega : n ≤ n + 1)]
    simp [n]
  let idxL : Fin ys.length := ⟨n, by omega⟩
  let idxR : Fin ys.length := ⟨n + 1, by omega⟩
  let emb : Fin n ↪ Fin ys.length :=
    ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let f : Finset (Fin n) × Bool → Finset (Fin ys.length) := fun p ↦
    if p.2 then insert idxR (p.1ᶜ.map emb) else insert idxL (p.1.map emb)
  have hsum_emb : ∀ R : Finset (Fin n),
      (∑ j ∈ R.map emb, ys.get j) = ∑ i ∈ R, xs.get i := fun R ↦ by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [List.get_eq_getElem, emb]
    exact hy_lt i
  have hsum_univ_xs : (∑ i : Fin n, xs.get i) = M := by
    simp [M, n]
  have hsum_compl : ∀ R : Finset (Fin n),
      (∑ i ∈ Rᶜ, xs.get i) + (∑ i ∈ R, xs.get i) = M := fun R ↦ by
    rw [← Finset.sum_union disjoint_compl_left,
      show Rᶜ ∪ R = Finset.univ by ext x; simp, hsum_univ_xs]
  have hnotL : ∀ R : Finset (Fin n), idxL ∉ R.map emb := fun R h ↦ by
    rcases Finset.mem_map.mp h with ⟨i, _, hi⟩
    have hval : i.1 = n := congrArg Fin.val hi
    have hi2 := i.2
    omega
  have hnotR : ∀ R : Finset (Fin n), idxR ∉ R.map emb := fun R h ↦ by
    rcases Finset.mem_map.mp h with ⟨i, _, hi⟩
    have hval : i.1 = n + 1 := congrArg Fin.val hi
    have hi2 := i.2
    omega
  have hcard :
      (Finset.univ.filter fun S : Finset (Fin ys.length) ↦
        2 * (∑ j ∈ S, ys.get j) = ys.sum).card =
      ((Finset.univ.filter fun R : Finset (Fin n) ↦ ∑ i ∈ R, xs.get i = t) ×ˢ
        (Finset.univ : Finset Bool)).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ f p) ?_ ?_ ?_
    · rintro ⟨R, b⟩ hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hysum, f]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_insert (hnotL R), hsum_emb, hp]
        have : ys.get idxL = M + 1 := by rw [List.get_eq_getElem]; exact hy_n
        rw [this]; omega
      · simp only [↓reduceIte, Finset.sum_insert (hnotR Rᶜ), hsum_emb]
        have hcomp := hsum_compl R
        have : ys.get idxR = 2 * t + 1 := by rw [List.get_eq_getElem]; exact hy_n1
        rw [this]; omega
    · rintro ⟨R₁, b₁⟩ _ ⟨R₂, b₂⟩ _ heq
      cases b₁ <;> cases b₂
      · simp only [f, Bool.false_eq_true, ↓reduceIte] at heq
        have hR : R₁.map emb = R₂.map emb := by
          ext j
          have hmem := Finset.ext_iff.mp heq j
          simp only [Finset.mem_insert] at hmem
          by_cases hj : j = idxL
          · subst hj; simp [hnotL]
          · simpa [hj] using hmem
        exact Prod.ext ((Finset.map_injective emb) hR) rfl
      · exfalso
        simp only [f, Bool.false_eq_true, ↓reduceIte] at heq
        have hmem : idxL ∈ insert idxR (R₂ᶜ.map emb) := by
          rw [← heq]; exact Finset.mem_insert_self idxL _
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · have := congrArg Fin.val h1; dsimp [idxL, idxR] at this; omega
        · exact hnotL R₂ᶜ h2
      · exfalso
        simp only [f, Bool.false_eq_true, ↓reduceIte] at heq
        have hmem : idxL ∈ insert idxR (R₁ᶜ.map emb) := by
          rw [heq]; exact Finset.mem_insert_self idxL _
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · have := congrArg Fin.val h1; dsimp [idxL, idxR] at this; omega
        · exact hnotL R₁ᶜ h2
      · simp only [f, ↓reduceIte] at heq
        have hR : R₁ᶜ.map emb = R₂ᶜ.map emb := by
          ext j
          have hmem := Finset.ext_iff.mp heq j
          simp only [Finset.mem_insert] at hmem
          by_cases hj : j = idxR
          · subst hj; simp [hnotR]
          · simpa [hj] using hmem
        have hcomp := (Finset.map_injective emb) hR
        exact Prod.ext (compl_injective hcomp) rfl
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hysum] at hS
      let R : Finset (Fin n) := Finset.univ.filter fun i ↦ emb i ∈ S
      have hS_decomp : S = R.map emb ∪ (if idxL ∈ S then {idxL} else ∅) ∪
          (if idxR ∈ S then {idxR} else ∅) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, R]
        constructor
        · intro hj
          by_cases hjn : j.1 < n
          · left; left; exact ⟨⟨j.1, hjn⟩, by convert hj using 1, Fin.ext rfl⟩
          · by_cases hjL : j = idxL
            · subst hjL; left; right; simp [hj]
            · have hjR : j = idxR := Fin.ext (by
                have hne : j.1 ≠ n := fun h ↦ hjL (Fin.ext h)
                have hlt := j.2; dsimp only [idxR]; omega)
              subst hjR; right; simp [hj]
        · rintro ((⟨i, hi, rfl⟩ | hL) | hR)
          · exact hi
          · split_ifs at hL with h1
            · rw [Finset.mem_singleton.mp hL]; exact h1
            · cases hL
          · split_ifs at hR with h1
            · rw [Finset.mem_singleton.mp hR]; exact h1
            · cases hR
      have hR_le : ∑ i ∈ R, xs.get i ≤ M := by
        have := hsum_compl R; omega
      have hsum_S : ∑ j ∈ S, ys.get j = (∑ i ∈ R, xs.get i) +
          (if idxL ∈ S then M + 1 else 0) + (if idxR ∈ S then 2 * t + 1 else 0) := by
        have hd1 : Disjoint (R.map emb) (if idxL ∈ S then {idxL} else ∅) := by
          split_ifs <;> simp [hnotL]
        have hd2 : Disjoint (R.map emb ∪ (if idxL ∈ S then {idxL} else ∅))
            (if idxR ∈ S then {idxR} else ∅) := by
          split_ifs with hL hR
          · simp only [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_singleton,
              not_or]
            exact ⟨hnotR R, fun h ↦ by
              have := congrArg Fin.val h; dsimp [idxL, idxR] at this; omega⟩
          · simp
          · rw [Finset.union_empty, Finset.disjoint_singleton_right]; exact hnotR R
          · simp
        conv_lhs => rw [hS_decomp]
        rw [Finset.sum_union hd2, Finset.sum_union hd1, hsum_emb]
        have hLval : ys.get idxL = M + 1 := by rw [List.get_eq_getElem]; exact hy_n
        have hRval : ys.get idxR = 2 * t + 1 := by rw [List.get_eq_getElem]; exact hy_n1
        by_cases hL : idxL ∈ S <;> by_cases hR : idxR ∈ S
        · simp only [hL, hR, ↓reduceIte, Finset.sum_singleton, hLval, hRval]
        · simp only [hL, hR, ↓reduceIte, Finset.sum_singleton, Finset.sum_empty, add_zero, hLval]
        · simp only [hL, hR, ↓reduceIte, Finset.sum_singleton, Finset.sum_empty, add_zero, hRval]
        · simp only [hL, hR, ↓reduceIte, Finset.sum_empty, add_zero]
      rw [hsum_S] at hS
      by_cases hL : idxL ∈ S <;> by_cases hR : idxR ∈ S
      · simp only [hL, hR, ↓reduceIte] at hS; omega
      · simp only [hL, hR, ↓reduceIte] at hS
        refine ⟨(R, false), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          omega
        · rw [hS_decomp]; simp only [f, Bool.false_eq_true, ↓reduceIte, hL, hR, Finset.union_empty]
          ext j; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, or_comm]
      · simp only [hL, hR, ↓reduceIte] at hS
        have hcomp := hsum_compl R
        refine ⟨(Rᶜ, true), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          omega
        · rw [hS_decomp]; simp only [f, ↓reduceIte, hL, hR, Finset.union_empty, compl_compl]
          ext j; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, or_comm]
      · simp only [hL, hR, ↓reduceIte] at hS; omega
  unfold sharpNumberPartition sharpSubsetSum
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]

/-- Counting positive Number Partition is `#P`-hard under polynomial-time metric reductions. -/
theorem sharpPosNumberPartition_sharpPMetricHard :
    SharpPMetricHard encPosNumberPartition encNat (fun ks ↦ sharpNumberPartition ks.1) := by
  have h1 : SharpPHard encCNF SharpPositiveOneInExactThreeSATThree :=
    SharpThreeSAT_sharpPComplete.2.trans
      parsimoniousReducible_SharpThreeSAT_SharpPositiveOneInExactThreeSATThree
  have hred : MetricReducible encCNF encPosNumberPartition encNat encNat
      SharpPositiveOneInExactThreeSATThree (fun ks ↦ sharpNumberPartition ks.1) := by
    refine ⟨fun φ ↦ ⟨SubsetSum.toPartition (oneInThreeToSubsetSum φ), fun k hk ↦ ?_⟩,
      fun p ↦ p.2 >>> 1, ?_, ?_, ?_⟩
    · simp only [SubsetSum.toPartition, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hk
      rcases hk with h | rfl | rfl
      · exact oneInThreeToSubsetSum_pos φ k h
      · omega
      · omega
    · exact (SubsetSum.computableInPolyTime_toPartition.comp
        computableInPolyTime_oneInThreeToSubsetSum).of_enc_eq fun _ ↦ rfl
    · exact ComputableInPolyTime.binary_shiftRight'
        (ComputableInPolyTime.snd encCNF encNat) (ComputableInPolyTime.const 1)
    · intro φ
      dsimp only
      rw [sharpNumberPartition_toPartition, sharpSubsetSum_oneInThreeToSubsetSum]
      rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.mul_div_right _ (by omega)]
  exact h1.sharpPMetricHard.trans hred

end Papers.arxiv_2412_05481
