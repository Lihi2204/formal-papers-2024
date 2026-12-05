module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   and Pulkit Sinha, "NP-Hardness of Testing Equivalence to Sparse Polynomials and to
   Constant-Support Polynomials", lipics-icalp-2024-16, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2024.16. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.lipics_icalp_2024_16.Preliminaries

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sparse Polynomial Representations, Problem Definitions, and 3-CNF Normalization

This module defines the computational problems studied in Baraskar, Dewan, Saha, and Sinha
(ICALP 2024, `lipics-icalp-2024-16`):

* `SparsePoly` and its evaluation `SparsePoly.toMvPoly` into `MvPolynomial (Fin p.numVars) F`
  over any field `F`, together with unary-exponent (`encSparsePolyUnary`) and binary-exponent
  (`encSparsePolyBinary`) Turing-machine encodings matching Section 1.1 and Remark 17.
* Problem 1 (`ETsparse` and its homogeneous restriction `HomETsparse`).
* Problem 7 (`GapETsparse` and its homogeneous restriction `HomGapETsparse`) as
  `Cslib.Complexity.PromiseProblem` instances, plus Corollary 11 approximation predicates
  (`ApproximatesSparseOrbitComplexity`).
* Problem 13 (`ETsupport`) and Problem 14 (`ETsupportStep`, i.e., `(σ + 1)-to-σ ETsupport`).
* Normalized 3-CNF formulas (`Normalized3CNF`) with contiguous variables `0, ..., n - 1`,
  three distinct variables per clause, `n ≥ minVars`, `m ≥ 1`, and an all-complemented first
  clause, with a polynomial-time reduction `normalize3CNF` from `Cslib.Complexity.EUThreeSAT`
  (`polyTimeReducible_ThreeSAT_EUThreeSAT`).
-/

public section

namespace Papers.lipics_icalp_2024_16

open Cslib.Complexity Cslib.Logic.PL MvPolynomial Turing.MultiTapeTM

/-! ### Sparse Polynomial Representation and Encodings -/

/-- A multivariate polynomial in sparse representation: the number of variables `numVars` and a
list of `(coefficient, exponentList)` terms, where each exponent list contains `(varIndex, exp)`
pairs. Coefficients are integers embedded into any field `F` via `Int.cast`. -/
@[ext]
structure SparsePoly where
  /-- Number of variables of the ambient polynomial ring. -/
  numVars : ℕ
  /-- List of `(coefficient, [(variableIndex, exponent), ...])` terms. -/
  terms : List (ℤ × List (ℕ × ℕ))
  deriving DecidableEq

/-- Interpret a sparse polynomial representation as a multivariate polynomial in
`MvPolynomial (Fin p.numVars) F`. -/
@[expose] noncomputable def SparsePoly.toMvPoly (F : Type*) [CommRing F] (p : SparsePoly) :
    MvPolynomial (Fin p.numVars) F :=
  (p.terms.map fun t ↦
    C (t.1 : F) * (t.2.map fun ve ↦
      if h : ve.1 < p.numVars then X ⟨ve.1, h⟩ ^ ve.2 else 1).prod).sum

/-- Defining equation for `SparsePoly.toMvPoly`. -/
theorem SparsePoly.toMvPoly_spec (F : Type*) [CommRing F] (p : SparsePoly) :
    p.toMvPoly F =
      (p.terms.map fun t ↦
        C (t.1 : F) * (t.2.map fun ve ↦
          if h : ve.1 < p.numVars then X ⟨ve.1, h⟩ ^ ve.2 else 1).prod).sum := rfl

/-- `SparsePoly` is equivalent to `ℕ × List (ℤ × List (ℕ × ℕ))`. -/
@[expose] def SparsePoly.equivProd : SparsePoly ≃ ℕ × List (ℤ × List (ℕ × ℕ)) where
  toFun p := (p.numVars, p.terms)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Defining equation for `SparsePoly.equivProd.symm`. -/
theorem SparsePoly.equivProd_symm_spec (q : ℕ × List (ℤ × List (ℕ × ℕ))) :
    SparsePoly.equivProd.symm q = ⟨q.1, q.2⟩ := rfl

/-- Sparse representation encoding with unary exponent vectors (Section 1.1, footnote 8):
`numVars` in unary, coefficients in binary (`encIntBin`), variable indices and exponents in
unary (`encUnary`). -/
@[expose] def encSparsePolyUnary : SparsePoly ↪ List Bool :=
  SparsePoly.equivProd.toEmbedding.trans
    (encPair encUnary (encList (encPair encIntBin (encList (encPair encUnary encUnary)))))

/-- Defining equation for `encSparsePolyUnary`. -/
theorem encSparsePolyUnary_spec (p : SparsePoly) :
    encSparsePolyUnary p =
      encPair encUnary (encList (encPair encIntBin (encList (encPair encUnary encUnary))))
        (p.numVars, p.terms) := rfl

/-- Sparse representation encoding with binary exponent vectors (Remark 17):
`numVars` in unary, coefficients in binary (`encIntBin`), variable indices in unary, and
exponents in binary (`encNat`). -/
@[expose] def encSparsePolyBinary : SparsePoly ↪ List Bool :=
  SparsePoly.equivProd.toEmbedding.trans
    (encPair encUnary (encList (encPair encIntBin (encList (encPair encUnary encNat)))))

/-- Defining equation for `encSparsePolyBinary`. -/
theorem encSparsePolyBinary_spec (p : SparsePoly) :
    encSparsePolyBinary p =
      encPair encUnary (encList (encPair encIntBin (encList (encPair encUnary encNat))))
        (p.numVars, p.terms) := rfl

/-- Encoding of `(f, s)` instances for `ETsparse` and `GapETsparse` (unary exponents for `f`,
binary integer `s`). -/
@[expose] def encETsparse : (SparsePoly × ℕ) ↪ List Bool :=
  encPair encSparsePolyUnary encNat

/-- Encoding of `(f, σ)` instances for `ETsupport` (binary exponents for `f`, unary `σ`). -/
@[expose] def encETsupport : (SparsePoly × ℕ) ↪ List Bool :=
  encPair encSparsePolyBinary encUnary

/-- Encoding of `(f, σ)` instances for `ETsupport` with unary exponents (characteristic `0`). -/
@[expose] def encETsupportUnary : (SparsePoly × ℕ) ↪ List Bool :=
  encPair encSparsePolyUnary encUnary

/-- Appending term lists with the same `numVars` adds the evaluated polynomials. -/
theorem SparsePoly.toMvPoly_append (F : Type*) [CommRing F] (n : ℕ)
    (t₁ t₂ : List (ℤ × List (ℕ × ℕ))) :
    (SparsePoly.mk n (t₁ ++ t₂)).toMvPoly F =
      (SparsePoly.mk n t₁).toMvPoly F + (SparsePoly.mk n t₂).toMvPoly F := by
  simp [SparsePoly.toMvPoly, List.map_append, List.sum_append]

/-- Evaluating the flatten of term lists sums the evaluated polynomials. -/
theorem SparsePoly.toMvPoly_flatten (F : Type*) [CommRing F] (n : ℕ)
    (ts : List (List (ℤ × List (ℕ × ℕ)))) :
    (SparsePoly.mk n ts.flatten).toMvPoly F =
      (ts.map fun t ↦ (SparsePoly.mk n t).toMvPoly F).sum := by
  induction ts with
  | nil => simp [SparsePoly.toMvPoly]
  | cons t ts ih =>
    rw [List.flatten_cons, SparsePoly.toMvPoly_append, ih, List.map_cons, List.sum_cons]

/-! ### Formal Problem Definitions (Problems 1, 7, 13, 14 and Corollary 11) -/

section ProblemDefs

variable (F : Type*) [Field F]

/-- The sparse-orbit complexity is always attained by some invertible linear transform and
translation vector. -/
theorem sparseOrbitComplexity_le_iff {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : MvPolynomial σ F) (s : ℕ) :
    sparseOrbitComplexity f ≤ s ↔
      ∃ (A : Matrix.GeneralLinearGroup σ F) (b : σ → F),
        sparsity (affineSubst A.1 b f) ≤ s := by
  constructor
  · intro hle
    have hne : {k : ℕ | ∃ (A : Matrix.GeneralLinearGroup σ F) (b : σ → F),
        sparsity (affineSubst A.1 b f) ≤ k}.Nonempty :=
      ⟨sparsity f, 1, 0, by rw [affineSubst_zero, Units.val_one, linearSubst_one]⟩
    obtain ⟨A, b, hAb⟩ := Nat.sInf_mem hne
    exact ⟨A, b, hAb.trans hle⟩
  · rintro ⟨A, b, hAb⟩
    exact Nat.sInf_le ⟨A, b, hAb⟩

/-- Problem 1 (`ETsparse`): given `(f, s)`, decide whether there exist `A ∈ GL(|x|, F)` and
`b ∈ F^{|x|}` such that `f(Ax + b)` is `s`-sparse. -/
@[expose] def ETsparse : Set (SparsePoly × ℕ) :=
  {x | ∃ (A : Matrix.GeneralLinearGroup (Fin x.1.numVars) F) (b : Fin x.1.numVars → F),
    sparsity (affineSubst A.1 b (x.1.toMvPoly F)) ≤ x.2}

/-- Homogeneous restriction of Problem 1 (`HomETsparse`): `f` is homogeneous and
`(f, s) ∈ ETsparse F`. -/
@[expose] def HomETsparse : Set (SparsePoly × ℕ) :=
  {x | (∃ D, (x.1.toMvPoly F).IsHomogeneous D) ∧ x ∈ ETsparse F}

/-- Problem 7 (`s^{1/3 - ε}-gap-ETsparse`): promise problem whose YES instances satisfy
`∃ A ∈ GL, b, 𝒮(f(Ax + b)) ≤ s₀` and whose NO instances have `s = 𝒮(f) ≥ 2` and
`∀ A ∈ GL, b, 𝒮(f(Ax + b)) ≥ s^{1/3 - ε} * s₀ > s₀`. -/
@[expose] noncomputable def GapETsparse (ε : ℝ) : PromiseProblem (SparsePoly × ℕ) where
  yes := {x | (sparseOrbitComplexity (x.1.toMvPoly F) : ℝ) ≤ (x.2 : ℝ)}
  no := {x |
    2 ≤ sparsity (x.1.toMvPoly F) ∧
    (x.2 : ℝ) < ((sparsity (x.1.toMvPoly F) : ℝ) ^ ((1 : ℝ) / 3 - ε)) * (x.2 : ℝ) ∧
    ((sparsity (x.1.toMvPoly F) : ℝ) ^ ((1 : ℝ) / 3 - ε)) * (x.2 : ℝ) ≤
      (sparseOrbitComplexity (x.1.toMvPoly F) : ℝ)}
  disjoint := Set.disjoint_left.mpr fun _ hyes hno ↦
    (hyes.trans_lt hno.2.1).not_ge hno.2.2

/-- Homogeneous restriction of Problem 7 (`HomGapETsparse`). -/
@[expose] noncomputable def HomGapETsparse (ε : ℝ) : PromiseProblem (SparsePoly × ℕ) :=
  (GapETsparse F ε).restrict {x | ∃ D, (x.1.toMvPoly F).IsHomogeneous D}

/-- Membership characterization for `(GapETsparse F ε).yes`. -/
theorem GapETsparse_yes_mem (ε : ℝ) (x : SparsePoly × ℕ) :
    x ∈ (GapETsparse F ε).yes ↔ (sparseOrbitComplexity (x.1.toMvPoly F) : ℝ) ≤ (x.2 : ℝ) :=
  Iff.rfl

/-- Membership characterization for `(GapETsparse F ε).no`. -/
theorem GapETsparse_no_mem (ε : ℝ) (x : SparsePoly × ℕ) :
    x ∈ (GapETsparse F ε).no ↔
      2 ≤ sparsity (x.1.toMvPoly F) ∧
      (x.2 : ℝ) < ((sparsity (x.1.toMvPoly F) : ℝ) ^ ((1 : ℝ) / 3 - ε)) * (x.2 : ℝ) ∧
      ((sparsity (x.1.toMvPoly F) : ℝ) ^ ((1 : ℝ) / 3 - ε)) * (x.2 : ℝ) ≤
        (sparseOrbitComplexity (x.1.toMvPoly F) : ℝ) :=
  Iff.rfl

/-- Membership characterization for `(HomGapETsparse F ε).yes`. -/
theorem HomGapETsparse_yes_mem (ε : ℝ) (x : SparsePoly × ℕ) :
    x ∈ (HomGapETsparse F ε).yes ↔
      (∃ D, (x.1.toMvPoly F).IsHomogeneous D) ∧ x ∈ (GapETsparse F ε).yes := by
  simp [HomGapETsparse, PromiseProblem.restrict, and_comm]

/-- Membership characterization for `(HomGapETsparse F ε).no`. -/
theorem HomGapETsparse_no_mem (ε : ℝ) (x : SparsePoly × ℕ) :
    x ∈ (HomGapETsparse F ε).no ↔
      (∃ D, (x.1.toMvPoly F).IsHomogeneous D) ∧ x ∈ (GapETsparse F ε).no := by
  simp [HomGapETsparse, PromiseProblem.restrict, and_comm]

/-- An algorithm `alg : SparsePoly → ℕ` computes an `s^{1/3 - ε}`-factor approximation of the
sparse-orbit complexity of every `s`-sparse polynomial `f` (with `s ≥ 2`) if
`sparseOrbitComplexity f ≤ alg f ≤ s^{1/3 - ε} * sparseOrbitComplexity f`. -/
@[expose] def ApproximatesSparseOrbitComplexity (ε : ℝ) (alg : SparsePoly → ℕ) : Prop :=
  ∀ p : SparsePoly, 2 ≤ sparsity (p.toMvPoly F) →
    (sparseOrbitComplexity (p.toMvPoly F) : ℝ) ≤ (alg p : ℝ) ∧
    (alg p : ℝ) ≤ ((sparsity (p.toMvPoly F) : ℝ) ^ ((1 : ℝ) / 3 - ε)) *
      (sparseOrbitComplexity (p.toMvPoly F) : ℝ)

/-- Homogeneous version of `ApproximatesSparseOrbitComplexity`. -/
@[expose] def ApproximatesHomSparseOrbitComplexity (ε : ℝ) (alg : SparsePoly → ℕ) : Prop :=
  ∀ p : SparsePoly, (∃ D, (p.toMvPoly F).IsHomogeneous D) → 2 ≤ sparsity (p.toMvPoly F) →
    (sparseOrbitComplexity (p.toMvPoly F) : ℝ) ≤ (alg p : ℝ) ∧
    (alg p : ℝ) ≤ ((sparsity (p.toMvPoly F) : ℝ) ^ ((1 : ℝ) / 3 - ε)) *
      (sparseOrbitComplexity (p.toMvPoly F) : ℝ)

/-- Problem 13 (`ETsupport`): given `(f, σ)`, decide whether there exists `A ∈ GL(|x|, F)` such
that `Supp(f(Ax)) ≤ σ`. -/
@[expose] def ETsupport : Set (SparsePoly × ℕ) :=
  {x | ∃ A : Matrix.GeneralLinearGroup (Fin x.1.numVars) F,
    polySupport (linearSubst A.1 (x.1.toMvPoly F)) ≤ x.2}

/-- Remark 15 applied to `ETsupport`: affine equivalence to a support-`σ` polynomial coincides
with linear equivalence to a support-`σ` polynomial. -/
theorem mem_ETsupport_iff_affine (x : SparsePoly × ℕ) :
    x ∈ ETsupport F ↔
      ∃ (A : Matrix.GeneralLinearGroup (Fin x.1.numVars) F) (b : Fin x.1.numVars → F),
        polySupport (affineSubst A.1 b (x.1.toMvPoly F)) ≤ x.2 := by
  constructor
  · rintro ⟨A, hA⟩
    exact ⟨A, 0, by rwa [affineSubst_zero]⟩
  · rintro ⟨A, b, hAb⟩
    refine ⟨A, ?_⟩
    have hshift : affineSubst A.1 b (x.1.toMvPoly F) =
        shift (fun j ↦ ∑ i, (A⁻¹).1 j i * b i) (linearSubst A.1 (x.1.toMvPoly F)) := by
      rw [affineSubst_spec, linearSubst, shift, ← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun L ↦ aeval L (x.1.toMvPoly F)) (funext fun i ↦ ?_)
      simp only [map_sum, map_mul, algHom_C, algebraMap_eq, aeval_X, mul_add,
        Finset.sum_add_distrib]
      congr 1
      simp only [← map_sum (C : F →+* MvPolynomial (Fin x.1.numVars) F), ← map_mul]
      refine congrArg (C : F → MvPolynomial (Fin x.1.numVars) F) (Eq.symm ?_)
      calc ∑ j, A.1 i j * ∑ k, (A⁻¹).1 j k * b k
          = ∑ k, (∑ j, A.1 i j * (A⁻¹).1 j k) * b k := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
        _ = ∑ k, (1 : Matrix (Fin x.1.numVars) (Fin x.1.numVars) F) i k * b k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hmul : (A.1 * (A⁻¹).1) i k = (1 : Matrix _ _ F) i k := by
              rw [show A.1 * (A⁻¹).1 = (A * A⁻¹).1 from rfl, mul_inv_cancel, Units.val_one]
            rw [← Matrix.mul_apply, hmul]
        _ = b i := by simp [Matrix.one_apply]
    rwa [hshift, polySupport_shift_eq] at hAb

/-- Problem 14 (`(σ + 1)-to-σ ETsupport`): polynomials `f` of support `σ + 1` that are
equivalent to a polynomial of support at most `σ`. -/
@[expose] def ETsupportStep (σ : ℕ) : Set SparsePoly :=
  {p | polySupport (p.toMvPoly F) = σ + 1 ∧ (p, σ) ∈ ETsupport F}

end ProblemDefs

/-! ### Normalized 3-CNF Formulas and Reduction from `ThreeSAT` -/

/-- A normalized 3-CNF clause consisting of three literals `(v₁, b₁), (v₂, b₂), (v₃, b₃)`. -/
@[ext]
structure Clause3 where
  /-- First literal `(varIndex, polarity)`. -/
  l1 : ℕ × Bool
  /-- Second literal `(varIndex, polarity)`. -/
  l2 : ℕ × Bool
  /-- Third literal `(varIndex, polarity)`. -/
  l3 : ℕ × Bool
  deriving DecidableEq

/-- A normalized 3-CNF formula with `numVars` contiguous variables `0, ..., numVars - 1` and a
list of 3-literal clauses. -/
@[ext]
structure Normalized3CNF where
  /-- Number of variables `n`. -/
  numVars : ℕ
  /-- List of 3-literal clauses. -/
  clauses : List Clause3
  deriving DecidableEq

/-- Evaluate a `Clause3` under an assignment `u : ℕ → Bool`. -/
@[expose] def Clause3.eval (u : ℕ → Bool) (c : Clause3) : Bool :=
  (u c.l1.1 == c.l1.2) || (u c.l2.1 == c.l2.2) || (u c.l3.1 == c.l3.2)

/-- Defining equation for `Clause3.eval`. -/
theorem Clause3.eval_spec (u : ℕ → Bool) (c : Clause3) :
    Clause3.eval u c = ((u c.l1.1 == c.l1.2) || (u c.l2.1 == c.l2.2) || (u c.l3.1 == c.l3.2)) :=
  rfl

/-- Evaluate a `Normalized3CNF` under an assignment `u : ℕ → Bool`. -/
@[expose] def Normalized3CNF.eval (u : ℕ → Bool) (ψ : Normalized3CNF) : Bool :=
  ψ.clauses.all (Clause3.eval u)

/-- Defining equation for `Normalized3CNF.eval`. -/
theorem Normalized3CNF.eval_spec (u : ℕ → Bool) (ψ : Normalized3CNF) :
    ψ.eval u = ψ.clauses.all (Clause3.eval u) := rfl

/-- Satisfiability of a `Normalized3CNF`. -/
@[expose] def Normalized3CNF.Satisfiable (ψ : Normalized3CNF) : Prop :=
  ∃ u : ℕ → Bool, ψ.eval u = true

/-- Well-formedness of a `Normalized3CNF` with at least `minVars` variables, at least one clause,
pairwise distinct in-bounds variables in every clause, and an all-complemented first clause. -/
@[expose] def Normalized3CNF.WellFormed (minVars : ℕ) (ψ : Normalized3CNF) : Prop :=
  minVars ≤ ψ.numVars ∧ 3 ≤ ψ.numVars ∧ 1 ≤ ψ.clauses.length ∧
  (∀ c ∈ ψ.clauses,
    c.l1.1 < ψ.numVars ∧ c.l2.1 < ψ.numVars ∧ c.l3.1 < ψ.numVars ∧
    c.l1.1 ≠ c.l2.1 ∧ c.l1.1 ≠ c.l3.1 ∧ c.l2.1 ≠ c.l3.1) ∧
  (∃ c₀ ∈ ψ.clauses, c₀.l1.2 = false ∧ c₀.l2.2 = false ∧ c₀.l3.2 = false)

/-- Encoding of `Clause3` using unary variable indices and polarity bits. -/
@[expose] def Clause3.equivTuple : Clause3 ≃ (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool) where
  toFun c := (c.l1, c.l2, c.l3)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Framing encoding for `Clause3`. -/
@[expose] def encClause3 : Clause3 ↪ List Bool :=
  Clause3.equivTuple.toEmbedding.trans
    (encPair (encPair encUnary encBool)
      (encPair (encPair encUnary encBool) (encPair encUnary encBool)))

/-- Equivalence between `Normalized3CNF` and `ℕ × List Clause3`. -/
@[expose] def Normalized3CNF.equivProd : Normalized3CNF ≃ ℕ × List Clause3 where
  toFun ψ := (ψ.numVars, ψ.clauses)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Framing encoding for `Normalized3CNF` with unary `numVars`. -/
@[expose] def encNormalized3CNF : Normalized3CNF ↪ List Bool :=
  Normalized3CNF.equivProd.toEmbedding.trans (encPair encUnary (encList encClause3))

/-- Fixed unsatisfiable normalized 3-CNF with `max 3 minVars` variables (all 8 polarity
combinations on variables `0, 1, 2`), used for rejecting ill-formed inputs. -/
def unsatNormalized3CNF (minVars : ℕ) : Normalized3CNF where
  numVars := max 3 minVars
  clauses :=
    [ ⟨(0, false), (1, false), (2, false)⟩,
      ⟨(0, false), (1, false), (2, true)⟩,
      ⟨(0, false), (1, true), (2, false)⟩,
      ⟨(0, false), (1, true), (2, true)⟩,
      ⟨(0, true), (1, false), (2, false)⟩,
      ⟨(0, true), (1, false), (2, true)⟩,
      ⟨(0, true), (1, true), (2, false)⟩,
      ⟨(0, true), (1, true), (2, true)⟩ ]

/-- `unsatNormalized3CNF minVars` is well-formed and unsatisfiable. -/
theorem unsatNormalized3CNF_spec (minVars : ℕ) :
    (unsatNormalized3CNF minVars).WellFormed minVars ∧
      ¬ (unsatNormalized3CNF minVars).Satisfiable := by
  refine ⟨⟨le_max_right _ _, le_max_left _ _, by simp [unsatNormalized3CNF], ?_, ?_⟩, ?_⟩
  · intro c hc
    have h3 : 3 ≤ max 3 minVars := le_max_left 3 minVars
    simp only [unsatNormalized3CNF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by dsimp [unsatNormalized3CNF]; omega, by dsimp [unsatNormalized3CNF]; omega,
        by dsimp [unsatNormalized3CNF]; omega, by decide, by decide, by decide⟩
  · exact ⟨⟨(0, false), (1, false), (2, false)⟩, by simp [unsatNormalized3CNF], rfl, rfl, rfl⟩
  · rintro ⟨u, hu⟩
    simp only [Normalized3CNF.eval, unsatNormalized3CNF, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true, Clause3.eval] at hu
    cases h0 : u 0 <;> cases h1 : u 1 <;> cases h2 : u 2 <;> simp_all

/-- Normalize a `CNF ℕ` instance of `EUThreeSAT` into a `Normalized3CNF` satisfying
`WellFormed minVars`. -/
def normalize3CNF (minVars : ℕ) (φ : CNF ℕ) : Normalized3CNF :=
  if EUThreeSAT.syntaxCheck φ then
    let vs := φ.distinctVars
    let n₀ := vs.length
    let dummy : Clause3 := ⟨(n₀, false), (n₀ + 1, false), (n₀ + 2, false)⟩
    let relabelClause (c : Clause ℕ) : Clause3 :=
      let a := c.getD 0 (0, false)
      let b := c.getD 1 (0, false)
      let d := c.getD 2 (0, false)
      ⟨(vs.idxOf a.1, a.2), (vs.idxOf b.1, b.2), (vs.idxOf d.1, d.2)⟩
    ⟨max (n₀ + 3) minVars, dummy :: φ.map relabelClause⟩
  else
    unsatNormalized3CNF minVars

/-- `normalize3CNF minVars φ` is always well-formed. -/
theorem normalize3CNF_wellFormed (minVars : ℕ) (φ : CNF ℕ) :
    (normalize3CNF minVars φ).WellFormed minVars := by
  unfold normalize3CNF
  split_ifs with hsyn
  · have hwf : φ.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff φ).mp hsyn
    refine ⟨le_max_right _ _, (by omega : 3 ≤ φ.distinctVars.length + 3).trans (le_max_left _ _),
      by simp, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · have hle : φ.distinctVars.length + 3 ≤ max (φ.distinctVars.length + 3) minVars :=
          le_max_left _ _
        dsimp
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · rcases List.mem_map.mp hc' with ⟨d, hd, rfl⟩
        obtain ⟨a, b, e, rfl, hne1, hne2, hne3⟩ := Clause.isExactThreeDistinct_iff.mp (hwf d hd)
        have ha : a.1 ∈ φ.distinctVars := by
          rw [CNF.mem_distinctVars]
          exact CNF.mem_vars.mpr ⟨[a, b, e], hd, by rcases a with ⟨_, ⟨⟩⟩ <;> simp⟩
        have hb : b.1 ∈ φ.distinctVars := by
          rw [CNF.mem_distinctVars]
          exact CNF.mem_vars.mpr ⟨[a, b, e], hd, by rcases b with ⟨_, ⟨⟩⟩ <;> simp⟩
        have he : e.1 ∈ φ.distinctVars := by
          rw [CNF.mem_distinctVars]
          exact CNF.mem_vars.mpr ⟨[a, b, e], hd, by rcases e with ⟨_, ⟨⟩⟩ <;> simp⟩
        have hia := List.idxOf_lt_length_iff.mpr ha
        have hib := List.idxOf_lt_length_iff.mpr hb
        have hie := List.idxOf_lt_length_iff.mpr he
        have hle : φ.distinctVars.length + 3 ≤ max (φ.distinctVars.length + 3) minVars :=
          le_max_left _ _
        have hinj : ∀ {x y : ℕ}, x ∈ φ.distinctVars → y ∈ φ.distinctVars →
            φ.distinctVars.idxOf x = φ.distinctVars.idxOf y → x = y := by
          intro x y hx hy heq
          have gx := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx)
          have gy := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hy)
          rw [← gx, ← gy]
          simp [heq]
        refine ⟨by simp; omega, by simp; omega, by simp; omega,
          fun h ↦ hne1 (hinj ha hb h),
          fun h ↦ hne2 (hinj ha he h),
          fun h ↦ hne3 (hinj hb he h)⟩
    · exact ⟨⟨(φ.distinctVars.length, false), (φ.distinctVars.length + 1, false),
        (φ.distinctVars.length + 2, false)⟩, List.mem_cons_self, rfl, rfl, rfl⟩
  · exact (unsatNormalized3CNF_spec minVars).1

/-- `normalize3CNF minVars φ` is satisfiable iff `φ ∈ EUThreeSAT`. -/
theorem normalize3CNF_satisfiable_iff (minVars : ℕ) (φ : CNF ℕ) :
    (normalize3CNF minVars φ).Satisfiable ↔ φ ∈ EUThreeSAT := by
  unfold normalize3CNF
  split_ifs with hsyn
  · have hwf : φ.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff φ).mp hsyn
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨hwf, fun v ↦ u (φ.distinctVars.idxOf v), ?_⟩
      rw [CNF.eval_eq_true_iff]
      intro d hd
      obtain ⟨a, b, e, rfl, _, _, _⟩ := Clause.isExactThreeDistinct_iff.mp (hwf d hd)
      simp only [Normalized3CNF.eval, List.all_cons, List.all_map, Bool.and_eq_true,
        List.all_eq_true, Function.comp_def] at hu
      have hcd := hu.2 [a, b, e] hd
      simp only [Clause3.eval, List.getD_cons_zero, List.getD_cons_succ, Bool.or_eq_true,
        beq_iff_eq] at hcd
      rw [Clause.eval_eq_true_iff]
      rcases hcd with (h1 | h2) | h3
      · exact ⟨a, by simp, h1⟩
      · exact ⟨b, by simp, h2⟩
      · exact ⟨e, by simp, h3⟩
    · rintro ⟨_, σ, hσ⟩
      refine ⟨fun i ↦ if h : i < φ.distinctVars.length then σ (φ.distinctVars[i]) else false, ?_⟩
      simp only [Normalized3CNF.eval, List.all_cons, List.all_map, Bool.and_eq_true,
        List.all_eq_true, Function.comp_def]
      refine ⟨by simp [Clause3.eval], fun d hd ↦ ?_⟩
      obtain ⟨a, b, e, rfl, _, _, _⟩ := Clause.isExactThreeDistinct_iff.mp (hwf d hd)
      have hd_sat := (CNF.eval_eq_true_iff σ φ).mp hσ [a, b, e] hd
      rw [Clause.eval_eq_true_iff] at hd_sat
      have hget : ∀ x ∈ ([a, b, e] : Clause ℕ),
          (if h : φ.distinctVars.idxOf x.1 < φ.distinctVars.length then
            σ (φ.distinctVars[φ.distinctVars.idxOf x.1]) else false) = σ x.1 := by
        intro x hx
        have hmem : x.1 ∈ φ.distinctVars := by
          rw [CNF.mem_distinctVars]
          exact CNF.mem_vars.mpr ⟨[a, b, e], hd, by rcases x with ⟨_, ⟨⟩⟩ <;> simp_all⟩
        have hlt := List.idxOf_lt_length_iff.mpr hmem
        simp [hlt, List.getElem_idxOf hlt]
      simp only [Clause3.eval, List.getD_cons_zero, List.getD_cons_succ,
        hget a (by simp), hget b (by simp), hget e (by simp), Bool.or_eq_true, beq_iff_eq]
      rcases hd_sat with ⟨l, hl, hlv⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact Or.inl (Or.inl hlv)
      · exact Or.inl (Or.inr hlv)
      · exact Or.inr hlv
  · refine iff_of_false (unsatNormalized3CNF_spec minVars).2 fun h ↦ ?_
    exact hsyn ((EUThreeSAT.syntaxCheck_iff φ).mpr h.1)

/-- `normalize3CNF minVars` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_normalize3CNF (minVars : ℕ) :
    ComputableInPolyTime (normalize3CNF minVars) encCNF encNormalized3CNF := by
  have hcheck : ComputableInPolyTime EUThreeSAT.syntaxCheck encCNF encBool := by fun_prop
  have hvs : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars) encCNF (encList encNat) := by
    fun_prop
  have hn0 : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encUnary := by
    fun_prop
  have hmax : ComputableInPolyTime (fun φ : CNF ℕ ↦ max (φ.distinctVars.length + 3) minVars)
      encCNF encUnary := by
    have hif : ComputableInPolyTime
        (fun φ : CNF ℕ ↦ if decide (φ.distinctVars.length + 3 ≤ minVars)
          then minVars else φ.distinctVars.length + 3)
        encCNF encUnary := by fun_prop
    refine hif.of_enc_eq fun φ ↦ congrArg encUnary ?_
    split_ifs with h
    · exact (max_eq_right (by simpa using h))
    · exact (max_eq_left (by simp at h; omega))
  have hlitAt (k : ℕ) :
      ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ ↦ p.2.getD k (0, false))
        (encPair encCNF (encList (encPair encNat encBool))) (encPair encNat encBool) :=
    (EUThreeSAT.computableInPolyTime_literalAt k).comp
      (ComputableInPolyTime.snd encCNF (encList (encPair encNat encBool)))
  have hidxAt (k : ℕ) :
      ComputableInPolyTime
        (fun p : CNF ℕ × Clause ℕ ↦ (p.1.distinctVars.idxOf (p.2.getD k (0, false)).1,
          (p.2.getD k (0, false)).2))
        (encPair encCNF (encList (encPair encNat encBool))) (encPair encUnary encBool) := by
    have hvs' : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ ↦ p.1.distinctVars)
        (encPair encCNF (encList (encPair encNat encBool))) (encList encNat) := by fun_prop
    have hf1 : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ ↦ (p.2.getD k (0, false)).1)
        (encPair encCNF (encList (encPair encNat encBool))) encNat :=
      (ComputableInPolyTime.fst encNat encBool).comp (hlitAt k)
    have hf2 : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ ↦ (p.2.getD k (0, false)).2)
        (encPair encCNF (encList (encPair encNat encBool))) encBool :=
      (ComputableInPolyTime.snd encNat encBool).comp (hlitAt k)
    exact (ComputableInPolyTime.idxOfWithInput hvs' hf1).prod hf2
  have hrelClause : ComputableInPolyTime
      (fun p : CNF ℕ × Clause ℕ ↦
        Clause3.mk
          (p.1.distinctVars.idxOf (p.2.getD 0 (0, false)).1, (p.2.getD 0 (0, false)).2)
          (p.1.distinctVars.idxOf (p.2.getD 1 (0, false)).1, (p.2.getD 1 (0, false)).2)
          (p.1.distinctVars.idxOf (p.2.getD 2 (0, false)).1, (p.2.getD 2 (0, false)).2))
      (encPair encCNF (encList (encPair encNat encBool))) encClause3 := by
    have htup := (hidxAt 0).prod ((hidxAt 1).prod (hidxAt 2))
    exact htup.of_enc_eq fun _ ↦ rfl
  have hclauses : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        Clause3.mk (φ.distinctVars.length, false) (φ.distinctVars.length + 1, false)
          (φ.distinctVars.length + 2, false) ::
          φ.map fun c ↦
            Clause3.mk
              (φ.distinctVars.idxOf (c.getD 0 (0, false)).1, (c.getD 0 (0, false)).2)
              (φ.distinctVars.idxOf (c.getD 1 (0, false)).1, (c.getD 1 (0, false)).2)
              (φ.distinctVars.idxOf (c.getD 2 (0, false)).1, (c.getD 2 (0, false)).2))
      encCNF (encList encClause3) := by
    have hdummy : ComputableInPolyTime
        (fun φ : CNF ℕ ↦
          Clause3.mk (φ.distinctVars.length, false) (φ.distinctVars.length + 1, false)
            (φ.distinctVars.length + 2, false))
        encCNF encClause3 := by
      have ht : ComputableInPolyTime
          (fun φ : CNF ℕ ↦ ((φ.distinctVars.length, false),
            (φ.distinctVars.length + 1, false), (φ.distinctVars.length + 2, false)))
          encCNF (encPair (encPair encUnary encBool)
            (encPair (encPair encUnary encBool) (encPair encUnary encBool))) := by fun_prop
      exact ht.of_enc_eq fun _ ↦ rfl
    have hmap : ComputableInPolyTime
        (fun φ : CNF ℕ ↦ φ.map fun c ↦
          Clause3.mk
            (φ.distinctVars.idxOf (c.getD 0 (0, false)).1, (c.getD 0 (0, false)).2)
            (φ.distinctVars.idxOf (c.getD 1 (0, false)).1, (c.getD 1 (0, false)).2)
            (φ.distinctVars.idxOf (c.getD 2 (0, false)).1, (c.getD 2 (0, false)).2))
        encCNF (encList encClause3) :=
      ComputableInPolyTime.mapWithInput (ComputableInPolyTime.id' (encIn := encCNF)) hrelClause
    exact ComputableInPolyTime.cons' hdummy hmap
  have hthen : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        Normalized3CNF.mk (max (φ.distinctVars.length + 3) minVars)
          (Clause3.mk (φ.distinctVars.length, false) (φ.distinctVars.length + 1, false)
            (φ.distinctVars.length + 2, false) ::
            φ.map fun c ↦
              Clause3.mk
                (φ.distinctVars.idxOf (c.getD 0 (0, false)).1, (c.getD 0 (0, false)).2)
                (φ.distinctVars.idxOf (c.getD 1 (0, false)).1, (c.getD 1 (0, false)).2)
                (φ.distinctVars.idxOf (c.getD 2 (0, false)).1, (c.getD 2 (0, false)).2)))
      encCNF encNormalized3CNF :=
    (hmax.prod hclauses).of_enc_eq fun _ ↦ rfl
  have helse : ComputableInPolyTime (fun _ : CNF ℕ ↦ unsatNormalized3CNF minVars)
      encCNF encNormalized3CNF := ComputableInPolyTime.const _
  exact (ComputableInPolyTime.ite' hcheck hthen helse).of_enc_eq fun φ ↦ by
    unfold normalize3CNF
    rfl

/-- `ThreeSAT` reduces in polynomial time to `EUThreeSAT`. -/
theorem polyTimeReducible_ThreeSAT_EUThreeSAT :
    PolyTimeReducible encCNF encCNF ThreeSAT EUThreeSAT :=
  EUThreeSAT_npHard encCNF ThreeSAT ThreeSAT.mem_NP

/-- `ThreeSAT` reduces in polynomial time to satisfiability of normalized 3-CNF formulas
satisfying `WellFormed minVars`. -/
theorem polyTimeReducible_ThreeSAT_normalized3CNF (minVars : ℕ) :
    PolyTimeReducible encCNF encNormalized3CNF ThreeSAT
      {ψ : Normalized3CNF | ψ.WellFormed minVars ∧ ψ.Satisfiable} := by
  refine polyTimeReducible_ThreeSAT_EUThreeSAT.trans ⟨normalize3CNF minVars,
    computableInPolyTime_normalize3CNF minVars, fun φ ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, normalize3CNF_wellFormed, true_and,
    normalize3CNF_satisfiable_iff]

end Papers.lipics_icalp_2024_16
