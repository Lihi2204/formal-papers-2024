module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G V Sumukha Bharadwaj, S Raja, "Randomized
   Black-Box PIT for Small Depth +-Regular Non-commutative Circuits", arXiv:2411.06569,
   https://arxiv.org/abs/2411.06569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Circuit
public import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.BigOperators.Fin

/-!
# Core definitions for `+`-regular non-commutative circuits and substitution automata

This module defines the algebraic and combinatorial structures used in the formalization of
G V Sumukha Bharadwaj and S Raja, *"Randomized Black-Box PIT for Small Depth +-Regular
Non-commutative Circuits"* (`arXiv:2411.06569`):

* Upstream recalls of non-commutative arithmetic circuits
  (`Cslib.Circuits.Circuit.noncommPolynomial`, `main.tex:154-169`), the matrix Kronecker product
  and mixed product property (`Matrix.kronecker`, `Matrix.mul_kronecker_mul`, `main.tex:366-381`),
  and the DeMillo–Lipton–Schwartz–Zippel polynomial identity lemma
  (`MvPolynomial.schwartz_zippel_totalDegree`, `main.tex:386-390`).
* Layered `+`-regular non-commutative circuits (`PlusRegularCircuit`, `PlusRegularCircuit.Rooted`,
  Definition `reg-def`, `main.tex:188-206`), together with syntactic degree homogeneity, gate-count
  measures, and Remark `top-bottom-plus` (`main.tex:216-219`).
* Nondeterministic substitution automata (`SubstitutionNFA`, Definition `trans-matrix`,
  `main.tex:342-356`) and their matrix-based polynomial evaluation.
* `s`-ordered power-sum polynomials (`IsOrderedPowerSum`, Definition `powersum-def`,
  `main.tex:418-421`) and `ξ`-patterns (`XiPattern`, Definition `e-pattern`, `main.tex:436-439`).
-/

public section

namespace Papers.arxiv_2411_06569

open FreeAlgebra

/-! ### Upstream recalls: non-commutative circuits, Kronecker product, Schwartz–Zippel -/

/-- Non-commutative arithmetic circuit over a commutative semiring `K` (`main.tex:154-169`),
recalled from `CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Circuit`. -/
abbrev NoncommArithCircuit (K : Type*) (n m : ℕ) :=
  Cslib.Circuits.Circuit (Cslib.Circuits.arithSignature K) n m

/-- The non-commutative polynomial computed at output `j` of a non-commutative arithmetic circuit
(`main.tex:162-167`). -/
noncomputable abbrev noncommCircuitPoly {K : Type*} [CommSemiring K] {n m : ℕ}
    (c : NoncommArithCircuit K n m) (j : Fin m) : FreeAlgebra K (Fin n) :=
  c.noncommPolynomial j

/-- The Kronecker product of matrices (Definition `kronecker_product-def`, `main.tex:366-376`),
recalled from `Mathlib.LinearAlgebra.Matrix.Kronecker`. -/
abbrev kroneckerProduct {l m n p α : Type*} [Mul α]
    (A : Matrix l m α) (B : Matrix n p α) : Matrix (l × n) (m × p) α :=
  Matrix.kronecker A B

/-- Mixed product property of the Kronecker product (Lemma `mixed_product_property-lem`,
`main.tex:378-381`): `(A ⊗ B) (C ⊗ D) = (A C) ⊗ (B D)`. -/
theorem mixed_product_property {R l m n l' m' n' : Type*} [CommSemiring R]
    [Fintype m] [Fintype m'] (A : Matrix l m R) (B : Matrix m n R)
    (C : Matrix l' m' R) (D : Matrix m' n' R) :
    kroneckerProduct A C * kroneckerProduct B D = kroneckerProduct (A * B) (C * D) :=
  (Matrix.mul_kronecker_mul A B C D).symm

/-- DeMillo–Lipton–Schwartz–Zippel polynomial identity lemma (Lemma `dlsz`, `main.tex:386-390`),
recalled from `Mathlib.Algebra.MvPolynomial.SchwartzZippel`. -/
theorem demillo_lipton_schwartz_zippel {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n : ℕ} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) (S : Finset R) :
    ((Fintype.piFinset fun _ : Fin n ↦ S).filter (fun f => MvPolynomial.eval f p = 0)).card /
        ((S.card : ℚ≥0) ^ n) ≤
      (p.totalDegree : ℚ≥0) / (S.card : ℚ≥0) := by
  simpa using MvPolynomial.schwartz_zippel_totalDegree hp S

/-! ### `+`-regular non-commutative circuits (Definition `reg-def`, `main.tex:188-206`) -/

/-- A fan-in-2 multiplication DAG (`Π*` subcircuit) with `inCount` inputs (each of syntactic degree
`inDeg`), `mulCount` internal multiplication gates in topological order, and `outCount` outputs all
sharing syntactic degree `outDeg`. -/
structure MulLayer (inCount inDeg : ℕ) where
  /-- Number of internal fan-in-2 multiplication gates. -/
  mulCount : ℕ
  /-- Left child of each multiplication gate (an input or an earlier multiplication gate). -/
  leftChild : (g : Fin mulCount) → Fin (inCount + g.1)
  /-- Right child of each multiplication gate (an input or an earlier multiplication gate). -/
  rightChild : (g : Fin mulCount) → Fin (inCount + g.1)
  /-- Number of output wires in the `×`-layer `L_i^×`. -/
  outCount : ℕ
  /-- Wire index of each output of the `Π*` subcircuit. -/
  outWire : Fin outCount → Fin (inCount + mulCount)
  /-- Common syntactic degree of all output gates of this `Π*` subcircuit. -/
  outDeg : ℕ
  /-- Number of input factors multiplied in each output gate. -/
  outFactors : ℕ
  /-- Syntactic degree equals `outFactors * inDeg`. -/
  outDeg_eq_mul : outDeg = outFactors * inDeg
  /-- Factor count of every wire, verified recursively below. -/
  factorCount : Fin (inCount + mulCount) → ℕ
  /-- Every input wire contributes 1 input factor. -/
  factorCount_input : ∀ i : Fin inCount,
    factorCount ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩ = 1
  /-- Each multiplication gate sums the factor counts of its left and right children. -/
  factorCount_gate : ∀ g : Fin mulCount,
    factorCount ⟨inCount + g.1, Nat.add_lt_add_left g.2 inCount⟩ =
      factorCount ⟨(leftChild g).1,
        Nat.lt_of_lt_of_le (leftChild g).2 (Nat.add_le_add_left (Nat.le_of_lt g.2) inCount)⟩ +
      factorCount ⟨(rightChild g).1,
        Nat.lt_of_lt_of_le (rightChild g).2 (Nat.add_le_add_left (Nat.le_of_lt g.2) inCount)⟩
  /-- All output wires have the same factor count `outFactors`. -/
  outWire_factorCount : ∀ j : Fin outCount, factorCount (outWire j) = outFactors

namespace MulLayer

variable {inCount inDeg : ℕ}

/-- Recursive wire evaluation on a `Π*` subcircuit by wire index `k < inCount + L.mulCount`. -/
private def evalWireAux {A : Type*} [Mul A] (L : MulLayer inCount inDeg)
    (inVals : Fin inCount → A) (k : ℕ) (hk : k < inCount + L.mulCount) : A :=
  if h : k < inCount then
    inVals ⟨k, h⟩
  else
    let g : Fin L.mulCount := ⟨k - inCount, by omega⟩
    let lc := L.leftChild g
    let rc := L.rightChild g
    have hlc : lc.1 < k := by have := lc.2; dsimp [g] at this; omega
    have hrc : rc.1 < k := by have := rc.2; dsimp [g] at this; omega
    evalWireAux L inVals lc.1 (by omega) * evalWireAux L inVals rc.1 (by omega)
termination_by k

/-- Evaluate wire `w` of a `Π*` subcircuit on a family of input elements of any type with `*`. -/
def evalWire {A : Type*} [Mul A] (L : MulLayer inCount inDeg)
    (inVals : Fin inCount → A) (w : Fin (inCount + L.mulCount)) : A :=
  evalWireAux L inVals w.1 w.2

/-- Evaluating an input wire returns the corresponding input value. -/
theorem evalWire_input {A : Type*} [Mul A] (L : MulLayer inCount inDeg)
    (inVals : Fin inCount → A) (i : Fin inCount) :
    L.evalWire inVals ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩ = inVals i := by
  unfold evalWire
  rw [evalWireAux]
  simp [i.2]

/-- Evaluating a multiplication gate multiplies its left and right children in order. -/
theorem evalWire_gate {A : Type*} [Mul A] (L : MulLayer inCount inDeg)
    (inVals : Fin inCount → A) (g : Fin L.mulCount) :
    L.evalWire inVals ⟨inCount + g.1, Nat.add_lt_add_left g.2 inCount⟩ =
      L.evalWire inVals ⟨(L.leftChild g).1,
        Nat.lt_of_lt_of_le (L.leftChild g).2
          (Nat.add_le_add_left (Nat.le_of_lt g.2) inCount)⟩ *
      L.evalWire inVals ⟨(L.rightChild g).1,
        Nat.lt_of_lt_of_le (L.rightChild g).2
          (Nat.add_le_add_left (Nat.le_of_lt g.2) inCount)⟩ := by
  unfold evalWire
  conv_lhs => rw [evalWireAux]
  have hnot : ¬ (inCount + g.1 < inCount) := by omega
  simp only [hnot, ↓reduceDIte]
  have hg : (⟨inCount + g.1 - inCount, by omega⟩ : Fin L.mulCount) = g :=
    Fin.ext (Nat.add_sub_cancel_left inCount g.1)
  have hfun : ∀ (g' : Fin L.mulCount) (_ : g' = g) h1 h2,
      evalWireAux L inVals (L.leftChild g').1 h1 *
        evalWireAux L inVals (L.rightChild g').1 h2 =
      evalWireAux L inVals (L.leftChild g).1
        (Nat.lt_of_lt_of_le (L.leftChild g).2
          (Nat.add_le_add_left (Nat.le_of_lt g.2) inCount)) *
      evalWireAux L inVals (L.rightChild g).1
        (Nat.lt_of_lt_of_le (L.rightChild g).2
          (Nat.add_le_add_left (Nat.le_of_lt g.2) inCount)) := by
    rintro _ rfl _ _; rfl
  exact hfun _ hg _ _

/-- Evaluate the `j`-th output wire of a `Π*` subcircuit. -/
def evalOut {A : Type*} [Mul A] (L : MulLayer inCount inDeg)
    (inVals : Fin inCount → A) (j : Fin L.outCount) : A :=
  L.evalWire inVals (L.outWire j)

/-- Output `j` evaluates the designated output wire `L.outWire j`. -/
theorem evalOut_apply {A : Type*} [Mul A] (L : MulLayer inCount inDeg)
    (inVals : Fin inCount → A) (j : Fin L.outCount) :
    L.evalOut inVals j = L.evalWire inVals (L.outWire j) := by
  rw [evalOut]

/-- Recursive factor list of wire `k < inCount + L.mulCount`. -/
private def wireFactorsAux (L : MulLayer inCount inDeg)
    (k : ℕ) (hk : k < inCount + L.mulCount) : List (Fin inCount) :=
  if h : k < inCount then
    [⟨k, h⟩]
  else
    let g : Fin L.mulCount := ⟨k - inCount, by omega⟩
    let lc := L.leftChild g
    let rc := L.rightChild g
    have hlc : lc.1 < k := by have := lc.2; dsimp [g] at this; omega
    have hrc : rc.1 < k := by have := rc.2; dsimp [g] at this; omega
    wireFactorsAux L lc.1 (by omega) ++ wireFactorsAux L rc.1 (by omega)
termination_by k

/-- The ordered list of input indices multiplied by wire `w` of a `Π*` subcircuit. -/
def wireFactors (L : MulLayer inCount inDeg) (w : Fin (inCount + L.mulCount)) :
    List (Fin inCount) :=
  wireFactorsAux L w.1 w.2

/-- Input wires have singleton factor lists. -/
theorem wireFactors_input (L : MulLayer inCount inDeg) (i : Fin inCount) :
    L.wireFactors ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩ = [i] := by
  unfold wireFactors
  rw [wireFactorsAux]
  simp [i.2]

/-- Multiplication gates concatenate their left and right child factor lists. -/
theorem wireFactors_gate (L : MulLayer inCount inDeg) (g : Fin L.mulCount) :
    L.wireFactors ⟨inCount + g.1, Nat.add_lt_add_left g.2 inCount⟩ =
      L.wireFactors ⟨(L.leftChild g).1,
        Nat.lt_of_lt_of_le (L.leftChild g).2
          (Nat.add_le_add_left (Nat.le_of_lt g.2) inCount)⟩ ++
      L.wireFactors ⟨(L.rightChild g).1,
        Nat.lt_of_lt_of_le (L.rightChild g).2
          (Nat.add_le_add_left (Nat.le_of_lt g.2) inCount)⟩ := by
  unfold wireFactors
  conv_lhs => rw [wireFactorsAux]
  have hnot : ¬ (inCount + g.1 < inCount) := by omega
  simp only [hnot, ↓reduceDIte]
  have hg : (⟨inCount + g.1 - inCount, by omega⟩ : Fin L.mulCount) = g :=
    Fin.ext (Nat.add_sub_cancel_left inCount g.1)
  have hfun : ∀ (g' : Fin L.mulCount) (_ : g' = g) h1 h2,
      wireFactorsAux L (L.leftChild g').1 h1 ++
        wireFactorsAux L (L.rightChild g').1 h2 =
      wireFactorsAux L (L.leftChild g).1
        (Nat.lt_of_lt_of_le (L.leftChild g).2
          (Nat.add_le_add_left (Nat.le_of_lt g.2) inCount)) ++
      wireFactorsAux L (L.rightChild g).1
        (Nat.lt_of_lt_of_le (L.rightChild g).2
          (Nat.add_le_add_left (Nat.le_of_lt g.2) inCount)) := by
    rintro _ rfl _ _; rfl
  exact hfun _ hg _ _

/-- The length of `wireFactors w` equals `L.factorCount w`. -/
theorem length_wireFactors (L : MulLayer inCount inDeg) (w : Fin (inCount + L.mulCount)) :
    (L.wireFactors w).length = L.factorCount w := by
  obtain ⟨k, hk⟩ := w
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hlt : k < inCount
    · have h1 := L.wireFactors_input ⟨k, hlt⟩
      have h2 := L.factorCount_input ⟨k, hlt⟩
      simpa using h1 ▸ h2.symm
    · let g : Fin L.mulCount := ⟨k - inCount, by omega⟩
      have hgval : g.1 = k - inCount := rfl
      have hk_eq : k = inCount + g.1 := by omega
      have hsub_eq : (⟨k, hk⟩ : Fin (inCount + L.mulCount)) =
          ⟨inCount + g.1, Nat.add_lt_add_left g.2 inCount⟩ := Fin.ext hk_eq
      rw [hsub_eq, L.wireFactors_gate g, L.factorCount_gate g, List.length_append]
      have hl : (L.leftChild g).1 < k := by have := (L.leftChild g).2; omega
      have hr : (L.rightChild g).1 < k := by have := (L.rightChild g).2; omega
      rw [ih (L.leftChild g).1 hl, ih (L.rightChild g).1 hr]

/-- Evaluating a wire in any monoid equals the ordered list product of its input factors. -/
theorem evalWire_eq_list_prod {A : Type*} [Monoid A] (L : MulLayer inCount inDeg)
    (inVals : Fin inCount → A) (w : Fin (inCount + L.mulCount)) :
    L.evalWire inVals w = ((L.wireFactors w).map inVals).prod := by
  obtain ⟨k, hk⟩ := w
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hlt : k < inCount
    · have h1 := L.evalWire_input inVals ⟨k, hlt⟩
      have h2 := L.wireFactors_input ⟨k, hlt⟩
      simpa [h2] using h1
    · let g : Fin L.mulCount := ⟨k - inCount, by omega⟩
      have hgval : g.1 = k - inCount := rfl
      have hk_eq : k = inCount + g.1 := by omega
      have hsub_eq : (⟨k, hk⟩ : Fin (inCount + L.mulCount)) =
          ⟨inCount + g.1, Nat.add_lt_add_left g.2 inCount⟩ := Fin.ext hk_eq
      rw [hsub_eq, L.evalWire_gate, L.wireFactors_gate, List.map_append, List.prod_append]
      have hl : (L.leftChild g).1 < k := by have := (L.leftChild g).2; omega
      have hr : (L.rightChild g).1 < k := by have := (L.rightChild g).2; omega
      rw [ih (L.leftChild g).1 hl, ih (L.rightChild g).1 hr]

/-- Factor count of wire `w` is bounded by `2 ^ mulCount`. -/
theorem factorCount_le_two_pow (L : MulLayer inCount inDeg) (w : Fin (inCount + L.mulCount)) :
    L.factorCount w ≤ 2 ^ L.mulCount := by
  have haux : ∀ k (hk : k < inCount + L.mulCount),
      L.factorCount ⟨k, hk⟩ ≤ 2 ^ (k + 1 - inCount) := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hlt : k < inCount
      · have h1 := L.factorCount_input ⟨k, hlt⟩
        have h0 : k + 1 - inCount = 0 := by omega
        rw [h0, pow_zero]
        exact (by simpa using h1.le : L.factorCount ⟨k, hk⟩ ≤ 1)
      · let g : Fin L.mulCount := ⟨k - inCount, by omega⟩
        have hgval : g.1 = k - inCount := rfl
        have hk_eq : k = inCount + g.1 := by omega
        have hsub : (⟨k, hk⟩ : Fin (inCount + L.mulCount)) =
            ⟨inCount + g.1, Nat.add_lt_add_left g.2 inCount⟩ := Fin.ext hk_eq
        rw [hsub, L.factorCount_gate g]
        have hlc : (L.leftChild g).1 < k := by have := (L.leftChild g).2; omega
        have hrc : (L.rightChild g).1 < k := by have := (L.rightChild g).2; omega
        have hl := ih (L.leftChild g).1 hlc (by omega)
        have hr := ih (L.rightChild g).1 hrc (by omega)
        have hl2 : (L.leftChild g).1 + 1 - inCount ≤ k - inCount := by omega
        have hr2 : (L.rightChild g).1 + 1 - inCount ≤ k - inCount := by omega
        have hsucc : k + 1 - inCount = (k - inCount) + 1 := by omega
        calc L.factorCount _ + L.factorCount _
            ≤ 2 ^ ((L.leftChild g).1 + 1 - inCount) + 2 ^ ((L.rightChild g).1 + 1 - inCount) :=
              Nat.add_le_add hl hr
          _ ≤ 2 ^ (k - inCount) + 2 ^ (k - inCount) :=
              Nat.add_le_add (Nat.pow_le_pow_right (by norm_num) hl2)
                (Nat.pow_le_pow_right (by norm_num) hr2)
          _ = 2 ^ ((k - inCount) + 1) := by rw [pow_succ, mul_two]
          _ = 2 ^ (k + 1 - inCount) := by rw [hsucc]
  exact (haux w.1 w.2).trans (Nat.pow_le_pow_right (by norm_num) (by have := w.2; omega))

/-- Homogeneity of a `Π*` subcircuit: if every input is homogeneous of degree `inDeg`, then every
output is homogeneous of degree `L.outDeg`. -/
theorem isHomogeneous_evalOut {K X : Type*} [CommSemiring K] (L : MulLayer inCount inDeg)
    (inVals : Fin inCount → FreeAlgebra K X)
    (hin : ∀ i, (inVals i).IsHomogeneous inDeg) (j : Fin L.outCount) :
    (L.evalOut inVals j).IsHomogeneous L.outDeg := by
  have hlist : ∀ l : List (Fin inCount),
      ((l.map inVals).prod).IsHomogeneous (l.length * inDeg) := by
    intro l
    induction l with
    | nil => simpa using (isHomogeneous_one (R := K) (X := X))
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_mul, one_mul]
      rw [add_comm]
      exact (hin a).mul ih
  rw [evalOut, evalWire_eq_list_prod, L.outDeg_eq_mul, ← L.outWire_factorCount j,
    ← L.length_wireFactors]
  exact hlist (L.wireFactors (L.outWire j))

/-- The ordered `L.outFactors`-tuple of inputs multiplied to form output `j`. -/
def outFactorTuple (L : MulLayer inCount inDeg) (j : Fin L.outCount) :
    Fin L.outFactors → Fin inCount :=
  fun t => (L.wireFactors (L.outWire j)).get
    ⟨t.1, by rw [L.length_wireFactors, L.outWire_factorCount]; exact t.2⟩

/-- Output `j` of `L` equals the ordered list product of its `outFactors` input factors. -/
theorem evalOut_eq_fin_prod {A : Type*} [Monoid A] (L : MulLayer inCount inDeg)
    (inVals : Fin inCount → A) (j : Fin L.outCount) :
    L.evalOut inVals j = (List.ofFn fun t => inVals (L.outFactorTuple j t)).prod := by
  rw [evalOut, evalWire_eq_list_prod]
  congr 1
  refine List.ext_get ?_ ?_
  · simp [L.length_wireFactors, L.outWire_factorCount]
  · intro i h1 h2
    simp [outFactorTuple]

end MulLayer

/-- A layered `+`-regular non-commutative circuit over `K` in `n` variables with `k + 1` addition
layers (`+`-depth `d⁺ = k + 1`, alternating depth `d = 2k + 1`), top layer width `topWidth`, and
common top-layer syntactic degree `topDeg`, following Definition `reg-def` (`main.tex:188-206`) and
Remark `top-bottom-plus` (`main.tex:216-219`).

* `k = 0` (`Σ`): a bottom layer of homogeneous linear forms (`d⁺ = 1`, syntactic degree `1`).
* `k = 1` (`ΣΠ*Σ`): depth-3 `+`-regular circuit (`d⁺ = 2`).
* `k = 2` (`ΣΠ*ΣΠ*Σ`): depth-5 `+`-regular circuit (`d⁺ = 3`). -/
inductive PlusRegularCircuit (K : Type*) (n : ℕ) : ℕ → ℕ → ℕ → Type _ where
  /-- Bottom `Σ`-layer `L_1^+` computing `width` homogeneous linear forms in `Fin n`. -/
  | base (width : ℕ) (weights : Fin width → Fin n → K) :
      PlusRegularCircuit K n 0 width 1
  /-- One `Π*` multiplication layer followed by one `Σ` addition layer with scalar edge labels. -/
  | step {k subWidth subDeg : ℕ} (sub : PlusRegularCircuit K n k subWidth subDeg)
      (mulLayer : MulLayer subWidth subDeg)
      (width : ℕ) (weights : Fin width → Fin mulLayer.outCount → K) :
      PlusRegularCircuit K n (k + 1) width mulLayer.outDeg

namespace PlusRegularCircuit

variable {K : Type*} {n : ℕ}

/-- Number of `+`-layers (`+`-depth `d⁺ = k + 1`). -/
def plusDepth {k w d : ℕ} (_c : PlusRegularCircuit K n k w d) : ℕ := k + 1

/-- Formula for `plusDepth`. -/
@[simp] theorem plusDepth_eq {k w d : ℕ} (c : PlusRegularCircuit K n k w d) :
    c.plusDepth = k + 1 := by
  rw [plusDepth]

/-- Alternating depth `d = 2 d⁺ - 1 = 2 k + 1`. -/
def altDepth {k w d : ℕ} (_c : PlusRegularCircuit K n k w d) : ℕ := 2 * k + 1

/-- Formula for `altDepth`. -/
@[simp] theorem altDepth_eq {k w d : ℕ} (c : PlusRegularCircuit K n k w d) :
    c.altDepth = 2 * k + 1 := by
  rw [altDepth]

/-- Number of internal gates (all `+` gates and all `×` gates across all layers). -/
def internalGateCount {k w d : ℕ} : PlusRegularCircuit K n k w d → ℕ
  | .base width _ => width
  | .step sub L width _ => sub.internalGateCount + L.mulCount + width

/-- Internal gate count of a base `Σ`-layer. -/
@[simp] theorem internalGateCount_base (width : ℕ) (weights : Fin width → Fin n → K) :
    (PlusRegularCircuit.base width weights).internalGateCount = width := by
  rw [internalGateCount]

/-- Internal gate count of a `step` layer. -/
@[simp] theorem internalGateCount_step {k subWidth subDeg : ℕ}
    (sub : PlusRegularCircuit K n k subWidth subDeg) (L : MulLayer subWidth subDeg)
    (width : ℕ) (weights : Fin width → Fin L.outCount → K) :
    (PlusRegularCircuit.step sub L width weights).internalGateCount =
      sub.internalGateCount + L.mulCount + width := by
  rw [internalGateCount]

/-- Total number of nodes in the circuit, including the `n` input nodes. -/
def totalNodeCount {k w d : ℕ} (c : PlusRegularCircuit K n k w d) : ℕ :=
  n + c.internalGateCount

/-- Total node count equals `n + internalGateCount`. -/
theorem totalNodeCount_eq {k w d : ℕ} (c : PlusRegularCircuit K n k w d) :
    c.totalNodeCount = n + c.internalGateCount := by
  rw [totalNodeCount]

/-- Evaluate every gate in the top `+`-layer in `FreeAlgebra K (Fin n)`. -/
noncomputable def evalLayer [CommSemiring K] {k w d : ℕ} :
    PlusRegularCircuit K n k w d → Fin w → FreeAlgebra K (Fin n)
  | .base _ weights, g => ∑ i : Fin n, weights g i • FreeAlgebra.ι K i
  | .step sub L _ weights, g =>
      ∑ j : Fin L.outCount, weights g j • L.evalOut sub.evalLayer j

/-- Evaluation of a base `Σ`-layer gate. -/
@[simp] theorem evalLayer_base [CommSemiring K] (width : ℕ) (weights : Fin width → Fin n → K)
    (g : Fin width) :
    (PlusRegularCircuit.base width weights).evalLayer g =
      ∑ i : Fin n, weights g i • FreeAlgebra.ι K i := by
  rw [evalLayer]

/-- Evaluation of a `step` layer gate. -/
@[simp] theorem evalLayer_step [CommSemiring K] {k subWidth subDeg : ℕ}
    (sub : PlusRegularCircuit K n k subWidth subDeg) (L : MulLayer subWidth subDeg)
    (width : ℕ) (weights : Fin width → Fin L.outCount → K) (g : Fin width) :
    (PlusRegularCircuit.step sub L width weights).evalLayer g =
      ∑ j : Fin L.outCount, weights g j • L.evalOut sub.evalLayer j := by
  rw [evalLayer]

/-- Every gate in the top `+`-layer computes a homogeneous polynomial of degree `d`. -/
theorem isHomogeneous_evalLayer [CommSemiring K] {k w d : ℕ}
    (c : PlusRegularCircuit K n k w d) (g : Fin w) :
    (c.evalLayer g).IsHomogeneous d := by
  induction c with
  | base width weights =>
    simp only [evalLayer]
    exact IsHomogeneous.sum Finset.univ _ fun i _ =>
      (isHomogeneous_ι (R := K) i).smul (weights g i)
  | step sub L width weights ih =>
    simp only [evalLayer]
    exact IsHomogeneous.sum Finset.univ _ fun j _ =>
      (L.isHomogeneous_evalOut sub.evalLayer ih j).smul (weights g j)

/-- A depth-`(2k+1)` `+`-regular circuit with a single designated output `+`-gate
(Definition `reg-def`, item 4, `main.tex:198`). -/
structure Rooted (K : Type*) (n k w d : ℕ) where
  /-- The underlying layered `+`-regular circuit. -/
  circuit : PlusRegularCircuit K n k w d
  /-- The designated output gate in the top `+`-layer. -/
  outputGate : Fin w

/-- The non-commutative polynomial computed by a rooted `+`-regular circuit. -/
noncomputable def Rooted.polynomial [CommSemiring K] {k w d : ℕ}
    (r : Rooted K n k w d) : FreeAlgebra K (Fin n) :=
  r.circuit.evalLayer r.outputGate

/-- Formula for `Rooted.polynomial`. -/
theorem Rooted.polynomial_eq [CommSemiring K] {k w d : ℕ} (r : Rooted K n k w d) :
    r.polynomial = r.circuit.evalLayer r.outputGate := by
  rw [Rooted.polynomial]

/-- The polynomial computed by a rooted `+`-regular circuit is homogeneous of degree `d`. -/
theorem Rooted.isHomogeneous_polynomial [CommSemiring K] {k w d : ℕ}
    (r : Rooted K n k w d) : r.polynomial.IsHomogeneous d :=
  r.circuit.isHomogeneous_evalLayer r.outputGate

/-- Adding a fan-in-1 output `+`-gate on top of a `Π*` layer preserves the computed polynomial
(Remark `top-bottom-plus`, `main.tex:216-219`). -/
noncomputable def Rooted.wrapTopPlus [CommSemiring K] {k subW subD : ℕ}
    (sub : PlusRegularCircuit K n k subW subD) (L : MulLayer subW subD)
    (j : Fin L.outCount) : Rooted K n (k + 1) 1 L.outDeg :=
  ⟨.step sub L 1 (fun _ j' => by classical exact if j' = j then 1 else 0), ⟨0, Nat.zero_lt_one⟩⟩

/-- The fan-in-1 top `+`-gate computes the exact polynomial of output `j` of the `Π*` layer. -/
theorem Rooted.polynomial_wrapTopPlus [CommSemiring K] {k subW subD : ℕ}
    (sub : PlusRegularCircuit K n k subW subD) (L : MulLayer subW subD)
    (j : Fin L.outCount) :
    (Rooted.wrapTopPlus sub L j).polynomial = L.evalOut sub.evalLayer j := by
  classical
  simp [Rooted.polynomial, Rooted.wrapTopPlus]

end PlusRegularCircuit

/-! ### Nondeterministic substitution automata (Definition `trans-matrix`, `main.tex:342-356`) -/

/-- A finite nondeterministic substitution automaton with state space `Q`, input alphabet `X`, and
transition entries in a `K`-algebra `A` (Definition `trans-matrix`, `main.tex:342-356`). -/
structure SubstitutionNFA (Q X A : Type*) where
  /-- Transition matrix `M'_x` for each input variable `x ∈ X`. -/
  mat : X → Matrix Q Q A
  /-- Designated initial state `s ∈ Q`. -/
  start : Q
  /-- Set of accepting states (singleton `{t}` in the single-entry setting, or multiple states in
  multi-entry output automata). -/
  accept : Finset Q

namespace SubstitutionNFA

variable {K Q X A : Type*} [CommSemiring K] [Fintype Q] [DecidableEq Q]
  [Semiring A] [Algebra K A]

/-- Construct the transition matrix of a substitution automaton from an explicit finite list of
nondeterministic transitions `(j, u) ∈ ψ(i, x)` (Equation `trans-matrix`, `main.tex:352-354`). -/
def ofTransitions (ψ : Q → X → List (Q × A)) (start : Q)
    (accept : Finset Q) : SubstitutionNFA Q X A where
  mat x := Matrix.of fun i j => ((ψ i x).filter fun p => p.1 == j).map Prod.snd |>.sum
  start := start
  accept := accept

/-- Evaluation of a substitution automaton on a non-commutative monomial `w : FreeMonoid X`. -/
def evalWord (𝒜 : SubstitutionNFA Q X A) (w : FreeMonoid X) : Matrix Q Q A :=
  FreeMonoid.lift 𝒜.mat w

/-- Evaluation of a substitution automaton on a non-commutative polynomial `f : FreeAlgebra K X`,
substituting `𝒜.mat x` for each variable `x`. -/
noncomputable def evalPoly (𝒜 : SubstitutionNFA Q X A) :
    FreeAlgebra K X →ₐ[K] Matrix Q Q A :=
  FreeAlgebra.lift K 𝒜.mat

/-- Output of the substitution automaton on `f`: sum of `(start, t)` entries over `t ∈ accept`. -/
noncomputable def output (𝒜 : SubstitutionNFA Q X A) (f : FreeAlgebra K X) : A :=
  ∑ t ∈ 𝒜.accept, 𝒜.evalPoly f 𝒜.start t

/-- Single-entry output `(start, t)` of the substitution automaton on `f`. -/
noncomputable def outputEntry (𝒜 : SubstitutionNFA Q X A) (t : Q) (f : FreeAlgebra K X) : A :=
  𝒜.evalPoly f 𝒜.start t

/-- Evaluating a single variable `ι K x` yields `𝒜.mat x`. -/
@[simp] theorem evalPoly_ι (𝒜 : SubstitutionNFA Q X A) (x : X) :
    𝒜.evalPoly (FreeAlgebra.ι K x) = 𝒜.mat x :=
  FreeAlgebra.lift_ι_apply 𝒜.mat x

/-- `evalWord` on the empty word is the identity matrix. -/
@[simp] theorem evalWord_one (𝒜 : SubstitutionNFA Q X A) : 𝒜.evalWord 1 = 1 := by
  rw [evalWord, map_one]

/-- `evalWord` on a single letter `of x` is the transition matrix `𝒜.mat x`. -/
@[simp] theorem evalWord_of (𝒜 : SubstitutionNFA Q X A) (x : X) :
    𝒜.evalWord (FreeMonoid.of x) = 𝒜.mat x := by
  rw [evalWord, FreeMonoid.lift_eval_of]

/-- `evalWord` is multiplicative on word concatenation. -/
theorem evalWord_mul (𝒜 : SubstitutionNFA Q X A) (u v : FreeMonoid X) :
    𝒜.evalWord (u * v) = 𝒜.evalWord u * 𝒜.evalWord v := by
  simp only [evalWord, map_mul]

/-- `output` equals the sum of `(start, t)` entries over all accepting states `t ∈ 𝒜.accept`. -/
theorem output_eq_sum (𝒜 : SubstitutionNFA Q X A) (f : FreeAlgebra K X) :
    𝒜.output f = ∑ t ∈ 𝒜.accept, 𝒜.evalPoly f 𝒜.start t := by
  rw [output]

/-- `outputEntry` equals the `(start, t)` entry of `evalPoly`. -/
theorem outputEntry_eq (𝒜 : SubstitutionNFA Q X A) (t : Q) (f : FreeAlgebra K X) :
    𝒜.outputEntry t f = 𝒜.evalPoly f 𝒜.start t := by
  rw [outputEntry]

/-- Evaluating a monomial `FreeMonoid.lift (ι K) w` equals `𝒜.evalWord w`. -/
theorem evalPoly_monomial (𝒜 : SubstitutionNFA Q X A) (w : FreeMonoid X) :
    𝒜.evalPoly (FreeMonoid.lift (FreeAlgebra.ι K) w) = 𝒜.evalWord w := by
  have h : ∀ l : List X,
      𝒜.evalPoly (FreeMonoid.lift (FreeAlgebra.ι K) (FreeMonoid.ofList l)) =
        𝒜.evalWord (FreeMonoid.ofList l) := by
    intro l
    induction l with
    | nil => simp [evalWord]
    | cons x xs ih =>
      rw [FreeMonoid.ofList_cons, map_mul, map_mul, evalWord, map_mul]
      simp only [FreeMonoid.lift_eval_of, evalPoly_ι]
      rw [← evalWord, ih]
  rw [← FreeMonoid.ofList_toList w]
  exact h w.toList

/-- Evaluating the zero polynomial always produces output `0`. -/
@[simp] theorem output_zero (𝒜 : SubstitutionNFA Q X A) : 𝒜.output (0 : FreeAlgebra K X) = 0 := by
  simp [output]

/-- `output` is additive in `f`. -/
theorem output_add (𝒜 : SubstitutionNFA Q X A) (f g : FreeAlgebra K X) :
    𝒜.output (f + g) = 𝒜.output f + 𝒜.output g := by
  simp [output, Finset.sum_add_distrib]

/-- `output` is `K`-homogeneous in `f`. -/
theorem output_smul (𝒜 : SubstitutionNFA Q X A) (c : K) (f : FreeAlgebra K X) :
    𝒜.output (c • f) = c • 𝒜.output f := by
  simp [output, Finset.smul_sum]

end SubstitutionNFA

/-! ### `s`-ordered power-sum polynomials & `ξ`-patterns (`main.tex:418-439`) -/

/-- The ordered monomial `ξ_0^{e 0} * ξ_1^{e 1} * ⋯ * ξ_{s-1}^{e (s-1)}` in `FreeMonoid (Fin s)`. -/
def orderedWord {s : ℕ} (e : Fin s → ℕ) : FreeMonoid (Fin s) :=
  (List.ofFn fun i : Fin s => (FreeMonoid.of i) ^ (e i)).prod

/-- Formula for `orderedWord` as a `List.ofFn` product. -/
theorem orderedWord_eq_prod {s : ℕ} (e : Fin s → ℕ) :
    orderedWord e = (List.ofFn fun i : Fin s => (FreeMonoid.of i) ^ (e i)).prod := by
  rw [orderedWord]

/-- The length of `orderedWord e` is the sum of exponents `∑ i, e i`. -/
theorem length_orderedWord {s : ℕ} (e : Fin s → ℕ) :
    (orderedWord e).toList.length = ∑ i : Fin s, e i := by
  have hprod : ∀ l : List (FreeMonoid (Fin s)),
      l.prod.toList.length = (l.map fun w => w.toList.length).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.prod_cons, FreeMonoid.toList_mul, List.length_append, ih,
        List.map_cons, List.sum_cons]
  rw [orderedWord, hprod, List.map_ofFn]
  have hpow : ∀ (x : Fin s) (m : ℕ), ((FreeMonoid.of x) ^ m).toList.length = m := by
    intro x m
    induction m with
    | zero => simp
    | succ m ih => simp [pow_succ, FreeMonoid.toList_mul, ih]
  simp_rw [Function.comp_def, hpow, List.sum_ofFn]

/-- A word `w : FreeMonoid (Fin s)` is *ordered* (weakly increasing in `Fin s`) if it equals
`orderedWord e` for some exponent tuple `e : Fin s → ℕ`. -/
def IsOrderedWord {s : ℕ} (w : FreeMonoid (Fin s)) : Prop :=
  ∃ e : Fin s → ℕ, w = orderedWord e

/-- Characterization of `IsOrderedWord`. -/
theorem isOrderedWord_iff {s : ℕ} (w : FreeMonoid (Fin s)) :
    IsOrderedWord w ↔ ∃ e : Fin s → ℕ, w = orderedWord e := by
  rw [IsOrderedWord]

/-- A non-commutative polynomial `g : FreeAlgebra R (Fin s)` is an *`s`-ordered power-sum
polynomial* (Definition `powersum-def`, `main.tex:418-421`, also allowing commutative-polynomial
coefficients as in Remark `k-ord-coeff-comm-polys`, `main.tex:430-433`) if every word in its
support is ordered, i.e. of the form `ξ_0^{i_0} ⋯ ξ_{s-1}^{i_{s-1}}`. -/
def IsOrderedPowerSum {R : Type*} [CommSemiring R] {s : ℕ}
    (g : FreeAlgebra R (Fin s)) : Prop :=
  ∀ w : FreeMonoid (Fin s), FreeAlgebra.coeff w g ≠ 0 → IsOrderedWord w

/-- Characterization of `IsOrderedPowerSum`. -/
theorem isOrderedPowerSum_iff {R : Type*} [CommSemiring R] {s : ℕ}
    (g : FreeAlgebra R (Fin s)) :
    IsOrderedPowerSum g ↔
      ∀ w : FreeMonoid (Fin s), FreeAlgebra.coeff w g ≠ 0 → IsOrderedWord w := by
  rw [IsOrderedPowerSum]

/-- A strict `ξ`-pattern (Definition `e-pattern`, `main.tex:436-439`, with `ℓ_k > 0` for
`k < s - 1` and `ℓ_{s-1} ≥ 0` per Remark `main.tex:422-424` and Proposition `m-rho-form`). -/
@[ext] structure XiPattern (s : ℕ) where
  /-- Exponent of each variable `ξ_0, ..., ξ_{s-1}`. -/
  exp : Fin s → ℕ
  /-- Every variable `ξ_0, ..., ξ_{s-2}` appears with strictly positive exponent. -/
  pos_init : ∀ k : Fin s, k.1 + 1 < s → 0 < exp k

namespace XiPattern

/-- Total degree (sum of exponents) of a `ξ`-pattern. -/
def totalExp {s : ℕ} (p : XiPattern s) : ℕ :=
  ∑ k : Fin s, p.exp k

/-- Formula for `XiPattern.totalExp`. -/
theorem totalExp_eq {s : ℕ} (p : XiPattern s) : p.totalExp = ∑ k : Fin s, p.exp k := by
  rw [totalExp]

/-- The underlying non-commutative word `ξ_0^{ℓ_0} ⋯ ξ_{s-1}^{ℓ_{s-1}}` of a `ξ`-pattern. -/
def toWord {s : ℕ} (p : XiPattern s) : FreeMonoid (Fin s) :=
  orderedWord p.exp

/-- Formula for `XiPattern.toWord`. -/
theorem toWord_eq {s : ℕ} (p : XiPattern s) : p.toWord = orderedWord p.exp := by
  rw [toWord]

/-- The length of `p.toWord` equals `p.totalExp`. -/
theorem length_toWord {s : ℕ} (p : XiPattern s) : p.toWord.toList.length = p.totalExp :=
  length_orderedWord p.exp

/-- A `ξ`-pattern word is an ordered word. -/
theorem isOrderedWord_toWord {s : ℕ} (p : XiPattern s) : IsOrderedWord p.toWord :=
  ⟨p.exp, rfl⟩

/-- Every `ξ`-pattern for `s ≥ 1` has total exponent at least `s - 1`. -/
theorem sub_one_le_totalExp {s : ℕ} (p : XiPattern s) : s - 1 ≤ p.totalExp := by
  cases s with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, totalExp, Fin.sum_univ_castSucc]
    calc m = ∑ _ : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, p.exp i.castSucc :=
        Finset.sum_le_sum fun i _ => p.pos_init i.castSucc (by simp)
      _ ≤ _ := Nat.le_add_right _ _

/-- Concatenation of a list of `ξ`-patterns as a word in `FreeMonoid (Fin s)`. -/
def concatWords {s : ℕ} (ps : List (XiPattern s)) : FreeMonoid (Fin s) :=
  (ps.map toWord).prod

/-- The length of a concatenation of `ξ`-patterns is the sum of their total exponents. -/
theorem length_concatWords {s : ℕ} (ps : List (XiPattern s)) :
    (concatWords ps).toList.length = (ps.map totalExp).sum := by
  induction ps with
  | nil => simp [concatWords]
  | cons p ps ih =>
    simp only [concatWords, List.map_cons, List.prod_cons, FreeMonoid.toList_mul,
      List.length_append, length_toWord, List.sum_cons]
    rw [← concatWords, ih]

end XiPattern

end Papers.arxiv_2411_06569
