module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Bagno, David Garber, "Type-B analogue
   of Bell numbers using Rota's Umbral calculus approach", arXiv:2406.16393 (arXiv:2406.16393v1),
   https://arxiv.org/abs/2406.16393, DOI: https://doi.org/10.4204/EPTCS.403.12. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16393.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Type-$B$ Analogue of Rota's Umbral Calculus Result

This module formalizes Section 3 of Eli Bagno and David Garber, *"Type-B analogue of Bell numbers
using Rota's Umbral calculus approach"* (`arXiv:2406.16393v1`), under standard Lean axioms.

## Main declarations

* `rotaFunctionalB`, `rotaFunctionalB_def`, `rotaFunctionalB_descPochhammerB`,
  `rotaFunctionalB_unique`: Rota's type-$B$ umbral linear functional $L : \mathbb{R}[X] \to
  \mathbb{R}$ uniquely determined on the type-$B$ falling-factorial basis $\{(X)^B_k\}_{k \in
  \mathbb{N}}$ by $L((X)^B_k) = u^k$.
* `rotaFunctionalB_X_sub_one_mul_comp_sub_two`: umbral shift identity
  $L((X - 1)\, p(X - 2)) = u \cdot L(p(X))$ proved by finite expansion in the type-$B$
  falling-factorial basis of $\mathbb{R}_n[X]$.
* `X_pow_eq_sum_partitions_descPochhammerB`, `rotaFunctionalB_X_pow_eq_sum_partitions`,
  `bellBPoly_eq_rotaFunctionalB_X_pow`: partition-sum expansion
  $X^n = \sum_{P \in \Pi_n^B} (X)^B_{N(P)}$ and umbral moment representation
  $B_n^B(u) = L(X^n) = \sum_{P \in \Pi_n^B} u^{N(P)}$.
* `bellBPoly_succ`, `theorem_rota_typeB`: umbral binomial recurrence
  $B_{n+1}^B(u) = B_n^B(u) + u \sum_{j=0}^n 2^{n-j} \binom{n}{j} B_j^B(u)$ proved algebraically
  via $L((X - 1) X^n) = u \cdot L((X + 2)^n)$, together with the combined statement.
* `bellB_succ_combinatorial`, `bellB_succ_combinatorial_symm`: purely combinatorial counting
  proof of $B_{n+1}^B = B_n^B + \sum_{k=0}^n \binom{n}{k} 2^{n-k} B_k^B$ at $u = 1$ by
  partitioning `TypeBPartition (n + 1)` according to whether $n + 1$ lies in the zero block or in
  a non-zero block sharing its block pair with $n - k$ signed elements of $[n]$.
* `bellBPoly_two_eval`, `bellB_four`: concrete evaluations $B_2^B(u) = 1 + 4u + u^2$ and
  $B_4^B = 116$.

## Source correspondence

Source file: `rota-gascom24.tex`, Section 3, lines 235–295:

* Definition of $L : V \to \mathbb{R}$ by $L((x)^B_k) = u^k$ (lines 237–240): `rotaFunctionalB`,
  `rotaFunctionalB_def`, `rotaFunctionalB_descPochhammerB`, `rotaFunctionalB_unique`.
* Lemma 3.1 (`\label{property of L}`, lines 246–265):
  `rotaFunctionalB_X_sub_one_mul_comp_sub_two`.
* Theorem 3.2 (`\label{L(x^n)}`, lines 269–285):
  - Part (1) (lines 271, 276): `X_pow_eq_sum_partitions_descPochhammerB`,
    `rotaFunctionalB_X_pow_eq_sum_partitions`, `bellBPoly_eq_rotaFunctionalB_X_pow`.
  - Part (2), algebraic umbral proof (lines 272, 280–285): `bellBPoly_succ`,
    `theorem_rota_typeB`.
  - Part (2), combinatorial proof for $u = 1$ (lines 286–293): `bellB_succ_combinatorial`,
    `bellB_succ_combinatorial_symm`.
-/

public section

namespace Papers.arxiv_2406_16393

open scoped Finset
open Combinatorics Combinatorics.TypeBPartition Polynomial

/-! ### Rota's type-$B$ umbral linear functional and shift lemma -/

/-- Rota's type-$B$ umbral linear functional `L : ℝ[X] →ₗ[ℝ] ℝ`, uniquely determined on the
type-$B$ falling-factorial basis `(X)^B_k = descPochhammerB ℝ k` by `L((X)^B_k) = u ^ k` for
every `k : ℕ`. -/
noncomputable def rotaFunctionalB (u : ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  (descPochhammerBBasis ℝ).constr ℝ (fun k : ℕ ↦ u ^ k)

/-- Unfolded definition of Rota's type-$B$ umbral linear functional `rotaFunctionalB` on the
type-$B$ falling-factorial basis. -/
theorem rotaFunctionalB_def (u : ℝ) :
    rotaFunctionalB u = (descPochhammerBBasis ℝ).constr ℝ (fun k : ℕ ↦ u ^ k) := by
  rfl

/-- Evaluation of Rota's type-$B$ umbral functional `rotaFunctionalB u` on the `k`-th type-$B$
falling factorial `descPochhammerB ℝ k`. -/
@[simp]
theorem rotaFunctionalB_descPochhammerB (u : ℝ) (k : ℕ) :
    rotaFunctionalB u (descPochhammerB ℝ k) = u ^ k := by
  have h := (descPochhammerBBasis ℝ).constr_basis ℝ (fun j : ℕ ↦ u ^ j) k
  simpa [rotaFunctionalB] using h

/-- Uniqueness of Rota's type-$B$ umbral linear functional: any `ℝ`-linear functional sending
every type-$B$ falling factorial `descPochhammerB ℝ k` to `u ^ k` equals `rotaFunctionalB u`. -/
theorem rotaFunctionalB_unique (u : ℝ) (f : ℝ[X] →ₗ[ℝ] ℝ)
    (hf : ∀ k : ℕ, f (descPochhammerB ℝ k) = u ^ k) :
    f = rotaFunctionalB u := by
  apply (descPochhammerBBasis ℝ).ext
  intro k
  simp [hf k]

/-- Umbral shift identity for Rota's type-$B$ linear functional:
`L((X - 1) * p(X - 2)) = u * L(p(X))` for every real polynomial `p ∈ ℝ[X]`. -/
theorem rotaFunctionalB_X_sub_one_mul_comp_sub_two (u : ℝ) (p : ℝ[X]) :
    rotaFunctionalB u ((X - 1) * p.comp (X - 2)) = u * rotaFunctionalB u p := by
  set n := p.natDegree
  set a : ℕ → ℝ := fun k ↦ (descPochhammerBBasis ℝ).repr p k
  have hp_rhs : p = ∑ k ∈ Finset.range (n + 1), a k • descPochhammerB ℝ k := by
    have hrepr :=
      basisOfMonicNatDegree_sum_range_repr (descPochhammerB ℝ)
        (monic_descPochhammerB ℝ) (natDegree_descPochhammerB ℝ) (le_rfl : p.natDegree ≤ n)
    simpa [a, ← descPochhammerBBasis_def ℝ] using hrepr
  have htwo : (2 : ℝ[X]) = C (2 : ℝ) := (map_ofNat C 2).symm
  have hp_comp :
      p.comp (X - 2) =
        ∑ k ∈ Finset.range (n + 1), a k • (descPochhammerB ℝ k).comp (X - C (2 : ℝ)) := by
    conv_lhs => rw [hp_rhs, htwo]
    rw [sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_C_mul, mul_comp, C_comp, ← smul_eq_C_mul]
  have hp_lhs :
      (X - 1) * p.comp (X - 2) =
        ∑ k ∈ Finset.range (n + 1), a k • descPochhammerB ℝ (k + 1) := by
    rw [hp_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm, X_sub_one_mul_descPochhammerB_comp_X_sub_two ℝ k]
  have hL_rhs :
      rotaFunctionalB u p = ∑ k ∈ Finset.range (n + 1), a k * u ^ k := by
    conv_lhs => rw [hp_rhs]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, rotaFunctionalB_descPochhammerB, smul_eq_mul]
  rw [hp_lhs, map_sum, hL_rhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, rotaFunctionalB_descPochhammerB, smul_eq_mul, pow_succ]
  ring

/-! ### Umbral moment identity and recurrence for type-$B$ Bell polynomials -/

/-- Partition-sum expansion of `X ^ n` in the type-$B$ falling-factorial polynomials:
`X ^ n = ∑_{P : TypeBPartition n} (X)^B_{N(P)}`. -/
theorem X_pow_eq_sum_partitions_descPochhammerB (R : Type*) [CommRing R] (n : ℕ) :
    (X : R[X]) ^ n = ∑ P : TypeBPartition n, descPochhammerB R P.numNonZeroBlocks := by
  have hmaps : ∀ P ∈ (Finset.univ : Finset (TypeBPartition n)),
      P.numNonZeroBlocks ∈ Finset.range (n + 1) :=
    fun P _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le P.numNonZeroBlocks_le)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, X_pow_eq_sum_stirlingB_descPochhammerB R n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst :
      ∑ P ∈ Finset.univ.filter (fun P : TypeBPartition n ↦ P.numNonZeroBlocks = k),
        descPochhammerB R P.numNonZeroBlocks =
      ∑ _P ∈ Finset.univ.filter (fun P : TypeBPartition n ↦ P.numNonZeroBlocks = k),
        descPochhammerB R k := by
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    rw [(Finset.mem_filter.mp hP).2]
  rw [hconst, Finset.sum_const, ← stirlingB_def, nsmul_eq_mul]

/-- Umbral partition-sum formula for moments of `rotaFunctionalB u`:
`L(X ^ n) = ∑_{P : TypeBPartition n} u ^ P.numNonZeroBlocks`. -/
theorem rotaFunctionalB_X_pow_eq_sum_partitions (u : ℝ) (n : ℕ) :
    rotaFunctionalB u (X ^ n) = ∑ P : TypeBPartition n, u ^ P.numNonZeroBlocks := by
  rw [X_pow_eq_sum_partitions_descPochhammerB ℝ n, map_sum]
  refine Finset.sum_congr rfl fun P _ ↦ rotaFunctionalB_descPochhammerB u P.numNonZeroBlocks

/-- Rota's type-$B$ umbral representation of the type-$B$ Bell polynomials:
`B_n^B(u) = L(X ^ n)` for every `u : ℝ` and `n : ℕ`. -/
theorem bellBPoly_eq_rotaFunctionalB_X_pow (u : ℝ) (n : ℕ) :
    bellBPoly n u = rotaFunctionalB u (X ^ n) := by
  rw [rotaFunctionalB_X_pow_eq_sum_partitions u n, sum_pow_numNonZeroBlocks_eq_bellBPoly n u]

/-- Umbral binomial recurrence for the type-$B$ Bell polynomials:
`B_{n+1}^B(u) = B_n^B(u) + u * ∑_{j=0}^n 2^{n-j} * n.choose j * B_j^B(u)`. -/
theorem bellBPoly_succ (u : ℝ) (n : ℕ) :
    bellBPoly (n + 1) u =
      bellBPoly n u +
        u * ∑ j ∈ Finset.range (n + 1), (2 : ℝ) ^ (n - j) * (n.choose j : ℝ) * bellBPoly j u := by
  have hcomp :
      (X - 1 : ℝ[X]) * X ^ n = (X - 1) * (((X + 2 : ℝ[X]) ^ n).comp (X - 2)) := by
    rw [pow_comp]
    have hX : (X + 2 : ℝ[X]).comp (X - 2) = X := by
      have htwo : (2 : ℝ[X]) = C (2 : ℝ) := (map_ofNat C 2).symm
      rw [htwo, add_comp, X_comp, C_comp]
      ring
    rw [hX]
  have hdiff :
      bellBPoly (n + 1) u - bellBPoly n u =
        u * ∑ j ∈ Finset.range (n + 1),
          (2 : ℝ) ^ (n - j) * (n.choose j : ℝ) * bellBPoly j u := by
    calc
      bellBPoly (n + 1) u - bellBPoly n u
          = rotaFunctionalB u (X ^ (n + 1)) - rotaFunctionalB u (X ^ n) := by
              rw [bellBPoly_eq_rotaFunctionalB_X_pow, bellBPoly_eq_rotaFunctionalB_X_pow]
      _ = rotaFunctionalB u ((X - 1) * X ^ n) := by
            rw [← map_sub]
            congr 1
            ring
      _ = rotaFunctionalB u ((X - 1) * (((X + 2 : ℝ[X]) ^ n).comp (X - 2))) := by
            rw [hcomp]
      _ = u * rotaFunctionalB u ((X + 2 : ℝ[X]) ^ n) :=
            rotaFunctionalB_X_sub_one_mul_comp_sub_two u ((X + 2 : ℝ[X]) ^ n)
      _ = u * rotaFunctionalB u
            (∑ j ∈ Finset.range (n + 1),
              (X : ℝ[X]) ^ j * (2 : ℝ[X]) ^ (n - j) * (n.choose j : ℝ[X])) := by
            rw [add_pow]
      _ = u * ∑ j ∈ Finset.range (n + 1),
            (2 : ℝ) ^ (n - j) * (n.choose j : ℝ) * rotaFunctionalB u (X ^ j) := by
            rw [map_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hterm :
                (X : ℝ[X]) ^ j * (2 : ℝ[X]) ^ (n - j) * (n.choose j : ℝ[X]) =
                  ((2 : ℝ) ^ (n - j) * (n.choose j : ℝ)) • (X : ℝ[X]) ^ j := by
              rw [Algebra.smul_def, algebraMap_eq, map_mul, map_pow, map_ofNat, C_eq_natCast]
              ring
            rw [hterm, map_smul, smul_eq_mul, mul_assoc]
      _ = u * ∑ j ∈ Finset.range (n + 1),
            (2 : ℝ) ^ (n - j) * (n.choose j : ℝ) * bellBPoly j u := by
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [bellBPoly_eq_rotaFunctionalB_X_pow]
  linarith

/-- Combined statement of the type-$B$ analogue of Rota's theorem:
1. `B_n^B(u) = L(X ^ n)`, and
2. `B_{n+1}^B(u) = B_n^B(u) + u * ∑_{j=0}^n 2^{n-j} * n.choose j * B_j^B(u)`. -/
theorem theorem_rota_typeB (u : ℝ) (n : ℕ) :
    bellBPoly n u = rotaFunctionalB u (X ^ n) ∧
      bellBPoly (n + 1) u =
        bellBPoly n u +
          u * ∑ j ∈ Finset.range (n + 1), (2 : ℝ) ^ (n - j) * (n.choose j : ℝ) * bellBPoly j u :=
  ⟨bellBPoly_eq_rotaFunctionalB_X_pow u n, bellBPoly_succ u n⟩

/-! ### Combinatorial bijection proof of the type-$B$ Bell recurrence at $u = 1$ -/

private lemma succ_mem_signedRange (n : ℕ) : ((n : ℤ) + 1) ∈ signedRange (n + 1) := by
  rw [mem_signedRange_iff]
  omega

private lemma succ_mem_zeroBlock_iff_extractChoice_eq_toZero {n : ℕ}
    (P : TypeBPartition (n + 1)) :
    ((n : ℤ) + 1) ∈ P.zeroBlock ↔ extractChoice P = .toZero := by
  rw [extractChoice_eq_toZero_iff]
  have hsr := succ_mem_signedRange n
  set B := P.partition.part ((n : ℤ) + 1)
  have hBmem : B ∈ P.partition.parts := P.partition.part_mem.mpr hsr
  have hnB : ((n : ℤ) + 1) ∈ B := P.partition.mem_part hsr
  constructor
  · intro hzero
    rw [zeroBlock_def, Finset.mem_biUnion] at hzero
    obtain ⟨C, hC, hnC⟩ := hzero
    rw [mem_zeroBlockSet_iff] at hC
    have hBC : B = C := P.partition.eq_of_mem_parts hBmem hC.1 hnB hnC
    rw [hBC]
    exact hC.2
  · intro hneg
    have hBz : B ∈ P.zeroBlockSet := (mem_zeroBlockSet_iff P B).mpr ⟨hBmem, hneg⟩
    rw [P.zeroBlock_eq_of_mem_zeroBlockSet hBz]
    exact hnB

private lemma succ_mem_zeroBlock_extendChoice_toZero {n : ℕ} (Q : TypeBPartition n) :
    ((n : ℤ) + 1) ∈ (extendChoice Q .toZero).zeroBlock := by
  rw [succ_mem_zeroBlock_iff_extractChoice_eq_toZero, extractChoice_eq_toZero_iff,
    part_succ_extendChoice_toZero]
  rw [negBlock_insert, negBlock_insert, neg_neg, Q.negBlock_zeroBlock, Finset.insert_comm]

/-- Bijection between type-$B$ partitions of `[n + 1]` in which `n + 1` lies in the zero block
and all type-$B$ partitions of `[n]`. -/
private def zeroBlockCaseEquiv (n : ℕ) :
    {P : TypeBPartition (n + 1) // ((n : ℤ) + 1) ∈ P.zeroBlock} ≃ TypeBPartition n where
  toFun P := restrictPred P.1
  invFun Q := ⟨extendChoice Q .toZero, succ_mem_zeroBlock_extendChoice_toZero Q⟩
  left_inv := by
    rintro ⟨P, hP⟩
    ext1
    have hc : extractChoice P = .toZero :=
      (succ_mem_zeroBlock_iff_extractChoice_eq_toZero P).mp hP
    calc
      extendChoice (restrictPred P) .toZero
          = extendChoice (restrictPred P) (extractChoice P) := by rw [hc]
      _ = P := extendChoice_extractChoice P
  right_inv Q := restrictPred_extendChoice Q .toZero

private lemma card_zeroBlockCase (n : ℕ) :
    #(Finset.univ.filter fun P : TypeBPartition (n + 1) ↦ ((n : ℤ) + 1) ∈ P.zeroBlock) =
      bellB n := by
  rw [← Fintype.card_subtype, Fintype.card_congr (zeroBlockCaseEquiv n),
    card_typeBPartition_eq_bellB]

/-- Signed integer in `signedRange n` attached to `i : Fin n` and sign `b : Bool`
(`false ↦ +(i + 1)`, `true ↦ -(i + 1)`). -/
private def signedFin {n : ℕ} (i : Fin n) (b : Bool) : ℤ :=
  if b then -((i.val : ℤ) + 1) else ((i.val : ℤ) + 1)

private lemma natAbs_signedFin {n : ℕ} (i : Fin n) (b : Bool) :
    (signedFin i b).natAbs = i.val + 1 := by
  cases b <;> simp [signedFin] <;> omega

/-- The subset of `Fin n` consisting of elements `i` such that neither `+(i + 1)` nor `-(i + 1)`
shares the block of `P` containing `n + 1`. -/
private def restSet {n : ℕ} (P : TypeBPartition (n + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦
    ((i.val : ℤ) + 1) ∉ P.partition.part ((n : ℤ) + 1) ∧
      -((i.val : ℤ) + 1) ∉ P.partition.part ((n : ℤ) + 1)

/-- The negation-invariant subset `⋃_{i ∈ S} {i + 1, -(i + 1)}` of `signedRange (n + 1)`
determined by `S : Finset (Fin n)`. -/
private def signedSubset {n : ℕ} (S : Finset (Fin n)) : Finset ℤ :=
  S.biUnion fun i : Fin n ↦ ({((i.val : ℤ) + 1), -((i.val : ℤ) + 1)} : Finset ℤ)

private lemma mem_signedSubset_iff {n : ℕ} {S : Finset (Fin n)} {y : ℤ} :
    y ∈ signedSubset S ↔
      ∃ i ∈ S, y = ((i.val : ℤ) + 1) ∨ y = -((i.val : ℤ) + 1) := by
  simp [signedSubset]

private lemma signedSubset_subset_signedRange_succ {n : ℕ} (S : Finset (Fin n)) :
    signedSubset S ⊆ signedRange (n + 1) := by
  intro y hy
  obtain ⟨i, _, rfl | rfl⟩ := mem_signedSubset_iff.mp hy <;>
    (rw [mem_signedRange_iff]; omega)

/-- Odd order-preserving injection sending `signedRange #S` onto `signedSubset S` via
`S.orderIsoOfFin rfl`. -/
private def liftSigned {n : ℕ} (S : Finset (Fin n)) (x : ℤ) : ℤ :=
  if 0 < x then
    if hx : x.natAbs - 1 < #S then
      (((S.orderIsoOfFin rfl ⟨x.natAbs - 1, hx⟩).1.val : ℕ) : ℤ) + 1
    else 0
  else if x < 0 then
    if hx : x.natAbs - 1 < #S then
      -((((S.orderIsoOfFin rfl ⟨x.natAbs - 1, hx⟩).1.val : ℕ) : ℤ) + 1)
    else 0
  else 0

/-- Odd retraction sending `signedSubset S` back onto `signedRange #S` via
`(S.orderIsoOfFin rfl).symm`. -/
private def projSigned {n : ℕ} (S : Finset (Fin n)) (y : ℤ) : ℤ :=
  if 0 < y then
    if hy : y.natAbs - 1 < n then
      if hmem : (⟨y.natAbs - 1, hy⟩ : Fin n) ∈ S then
        ((((S.orderIsoOfFin rfl).symm ⟨⟨y.natAbs - 1, hy⟩, hmem⟩).val : ℕ) : ℤ) + 1
      else 0
    else 0
  else if y < 0 then
    if hy : y.natAbs - 1 < n then
      if hmem : (⟨y.natAbs - 1, hy⟩ : Fin n) ∈ S then
        -(((((S.orderIsoOfFin rfl).symm ⟨⟨y.natAbs - 1, hy⟩, hmem⟩).val : ℕ) : ℤ) + 1)
      else 0
    else 0
  else 0

private lemma liftSigned_neg {n : ℕ} (S : Finset (Fin n)) (x : ℤ) :
    liftSigned S (-x) = -liftSigned S x := by
  unfold liftSigned
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hpos' : 0 < -x := by omega
    have hnpos : ¬ 0 < x := by omega
    simp only [hpos', ↓reduceIte, hnpos, hneg, Int.natAbs_neg]
    split_ifs <;> ring
  · simp
  · have hneg' : -x < 0 := by omega
    have hnpos' : ¬ 0 < -x := by omega
    simp only [hnpos', ↓reduceIte, hneg', hpos, Int.natAbs_neg]
    split_ifs <;> ring

private lemma projSigned_neg {n : ℕ} (S : Finset (Fin n)) (y : ℤ) :
    projSigned S (-y) = -projSigned S y := by
  unfold projSigned
  rcases lt_trichotomy y 0 with hneg | rfl | hpos
  · have hpos' : 0 < -y := by omega
    have hnpos : ¬ 0 < y := by omega
    simp only [hpos', ↓reduceIte, hnpos, hneg, Int.natAbs_neg]
    split_ifs <;> ring
  · simp
  · have hneg' : -y < 0 := by omega
    have hnpos' : ¬ 0 < -y := by omega
    simp only [hnpos', ↓reduceIte, hneg', hpos, Int.natAbs_neg]
    split_ifs <;> ring

private lemma negBlock_image_of_odd {f : ℤ → ℤ} (hf : ∀ x, f (-x) = -f x) (C : Finset ℤ) :
    negBlock (C.image f) = (negBlock C).image f := by
  ext y
  simp only [mem_negBlock_iff, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, hfx⟩
    exact ⟨-x, by simpa using hx, by rw [hf x, hfx, neg_neg]⟩
  · rintro ⟨x, hx, hfx⟩
    exact ⟨-x, hx, by rw [hf x, hfx]⟩

private lemma liftSigned_mem_signedSubset {n : ℕ} (S : Finset (Fin n)) {x : ℤ}
    (hx : x ∈ signedRange #S) :
    liftSigned S x ∈ signedSubset S := by
  rw [mem_signedRange_iff] at hx
  have hlt : x.natAbs - 1 < #S := by omega
  rcases lt_or_gt_of_ne hx.1 with hneg | hpos
  · have hnpos : ¬ 0 < x := by omega
    unfold liftSigned
    simp only [hnpos, ↓reduceIte, hneg, hlt, ↓reduceDIte, mem_signedSubset_iff]
    exact ⟨(S.orderIsoOfFin rfl ⟨x.natAbs - 1, hlt⟩).1,
      (S.orderIsoOfFin rfl ⟨x.natAbs - 1, hlt⟩).2, Or.inr rfl⟩
  · unfold liftSigned
    simp only [hpos, ↓reduceIte, hlt, ↓reduceDIte, mem_signedSubset_iff]
    exact ⟨(S.orderIsoOfFin rfl ⟨x.natAbs - 1, hlt⟩).1,
      (S.orderIsoOfFin rfl ⟨x.natAbs - 1, hlt⟩).2, Or.inl rfl⟩

private lemma projSigned_liftSigned {n : ℕ} (S : Finset (Fin n)) {x : ℤ}
    (hx : x ∈ signedRange #S) :
    projSigned S (liftSigned S x) = x := by
  rw [mem_signedRange_iff] at hx
  have hlt : x.natAbs - 1 < #S := by omega
  set u := S.orderIsoOfFin rfl ⟨x.natAbs - 1, hlt⟩
  rcases lt_or_gt_of_ne hx.1 with hneg | hpos
  · have hnpos : ¬ 0 < x := by omega
    have hlift : liftSigned S x = -(((u.1.val : ℕ) : ℤ) + 1) := by
      unfold liftSigned
      simp [hnpos, hneg, hlt, u]
    rw [hlift]
    have hyneg : -(((u.1.val : ℕ) : ℤ) + 1) < 0 := by omega
    have hynpos : ¬ 0 < -(((u.1.val : ℕ) : ℤ) + 1) := by omega
    have hnat : (-(((u.1.val : ℕ) : ℤ) + 1)).natAbs - 1 = u.1.val := by omega
    unfold projSigned
    simp only [hynpos, ↓reduceIte, hyneg, hnat, u.1.isLt, ↓reduceDIte, Fin.eta, u.2, Subtype.eta]
    have hsymm : (S.orderIsoOfFin rfl).symm u = ⟨x.natAbs - 1, hlt⟩ :=
      (S.orderIsoOfFin rfl).symm_apply_apply ⟨x.natAbs - 1, hlt⟩
    rw [hsymm]
    dsimp only
    omega
  · have hlift : liftSigned S x = (((u.1.val : ℕ) : ℤ) + 1) := by
      unfold liftSigned
      simp [hpos, hlt, u]
    rw [hlift]
    have hypos : 0 < (((u.1.val : ℕ) : ℤ) + 1) := by omega
    have hnat : ((((u.1.val : ℕ) : ℤ) + 1)).natAbs - 1 = u.1.val := by omega
    unfold projSigned
    simp only [hypos, ↓reduceIte, hnat, u.1.isLt, ↓reduceDIte, Fin.eta, u.2, Subtype.eta]
    have hsymm : (S.orderIsoOfFin rfl).symm u = ⟨x.natAbs - 1, hlt⟩ :=
      (S.orderIsoOfFin rfl).symm_apply_apply ⟨x.natAbs - 1, hlt⟩
    rw [hsymm]
    dsimp only
    omega

private lemma projSigned_mem_signedRange {n : ℕ} (S : Finset (Fin n)) {y : ℤ}
    (hy : y ∈ signedSubset S) :
    projSigned S y ∈ signedRange #S := by
  obtain ⟨i, hiS, rfl | rfl⟩ := mem_signedSubset_iff.mp hy
  · have hypos : 0 < ((i.val : ℤ) + 1) := by omega
    have hnat : (((i.val : ℤ) + 1)).natAbs - 1 = i.val := by omega
    unfold projSigned
    simp only [hypos, ↓reduceIte, hnat, i.isLt, ↓reduceDIte, Fin.eta, hiS, mem_signedRange_iff]
    set j := (S.orderIsoOfFin rfl).symm ⟨i, hiS⟩
    have hj : j.val < #S := j.isLt
    omega
  · have hyneg : -((i.val : ℤ) + 1) < 0 := by omega
    have hynpos : ¬ 0 < -((i.val : ℤ) + 1) := by omega
    have hnat : (-((i.val : ℤ) + 1)).natAbs - 1 = i.val := by omega
    unfold projSigned
    simp only [hynpos, ↓reduceIte, hyneg, hnat, i.isLt, ↓reduceDIte, Fin.eta, hiS,
      mem_signedRange_iff]
    set j := (S.orderIsoOfFin rfl).symm ⟨i, hiS⟩
    have hj : j.val < #S := j.isLt
    omega

private lemma liftSigned_projSigned {n : ℕ} (S : Finset (Fin n)) {y : ℤ}
    (hy : y ∈ signedSubset S) :
    liftSigned S (projSigned S y) = y := by
  have hpos_case : ∀ {i : Fin n} (hiS : i ∈ S),
      liftSigned S (projSigned S ((i.val : ℤ) + 1)) = ((i.val : ℤ) + 1) := by
    intro i hiS
    have hypos : 0 < ((i.val : ℤ) + 1) := by omega
    have hnat : (((i.val : ℤ) + 1)).natAbs - 1 = i.val := by omega
    set j := (S.orderIsoOfFin rfl).symm ⟨i, hiS⟩
    have hproj : projSigned S ((i.val : ℤ) + 1) = ((j.val : ℕ) : ℤ) + 1 := by
      unfold projSigned
      simp [hypos, hnat, i.isLt, hiS, j]
    rw [hproj]
    have hjpos : 0 < ((j.val : ℕ) : ℤ) + 1 := by omega
    have hjnat : (((j.val : ℕ) : ℤ) + 1).natAbs - 1 = j.val := by omega
    unfold liftSigned
    simp only [hjpos, ↓reduceIte, hjnat, j.isLt, ↓reduceDIte, Fin.eta]
    have happ : S.orderIsoOfFin rfl j = ⟨i, hiS⟩ :=
      (S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hiS⟩
    rw [happ]
  obtain ⟨i, hiS, rfl | rfl⟩ := mem_signedSubset_iff.mp hy
  · exact hpos_case hiS
  · rw [projSigned_neg, liftSigned_neg, neg_inj]
    exact hpos_case hiS

private lemma image_projSigned_image_liftSigned {n : ℕ} (S : Finset (Fin n)) {C : Finset ℤ}
    (hC : C ⊆ signedRange #S) :
    (C.image (liftSigned S)).image (projSigned S) = C := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨x', hx', rfl⟩, rfl⟩
    rwa [projSigned_liftSigned S (hC hx')]
  · intro hx
    exact ⟨liftSigned S x, ⟨x, hx, rfl⟩, projSigned_liftSigned S (hC hx)⟩

private lemma image_liftSigned_image_projSigned {n : ℕ} (S : Finset (Fin n)) {D : Finset ℤ}
    (hD : D ⊆ signedSubset S) :
    (D.image (projSigned S)).image (liftSigned S) = D := by
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
    rwa [liftSigned_projSigned S (hD hy')]
  · intro hy
    exact ⟨projSigned S y, ⟨y, hy, rfl⟩, liftSigned_projSigned S (hD hy)⟩

/-- Construct the non-zero block containing `n + 1` from a subset `S : Finset (Fin n)` of
elements outside its block pair and a sign assignment `ε : ↥(Sᶜ) → Bool` on the complement. -/
private def buildTopBlock {n : ℕ} (S : Finset (Fin n)) (ε : ↥(Sᶜ) → Bool) : Finset ℤ :=
  insert ((n : ℤ) + 1) (Finset.univ.image fun u : ↥(Sᶜ) ↦ signedFin u.1 (ε u))

private lemma succ_mem_buildTopBlock {n : ℕ} (S : Finset (Fin n)) (ε : ↥(Sᶜ) → Bool) :
    ((n : ℤ) + 1) ∈ buildTopBlock S ε :=
  Finset.mem_insert_self _ _

private lemma neg_succ_notMem_buildTopBlock {n : ℕ} (S : Finset (Fin n)) (ε : ↥(Sᶜ) → Bool) :
    -((n : ℤ) + 1) ∉ buildTopBlock S ε := by
  simp only [buildTopBlock, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    not_or, not_exists]
  refine ⟨by omega, fun u h ↦ ?_⟩
  have h1 := congrArg Int.natAbs h
  rw [natAbs_signedFin] at h1
  have hu := u.1.isLt
  omega

private lemma negBlock_buildTopBlock_ne_self {n : ℕ} (S : Finset (Fin n)) (ε : ↥(Sᶜ) → Bool) :
    negBlock (buildTopBlock S ε) ≠ buildTopBlock S ε := by
  intro h
  have hmem : -((n : ℤ) + 1) ∈ buildTopBlock S ε := by
    rw [← h, mem_negBlock_iff, neg_neg]
    exact succ_mem_buildTopBlock S ε
  exact neg_succ_notMem_buildTopBlock S ε hmem

private lemma disjoint_buildTopBlock_negBlock {n : ℕ} (S : Finset (Fin n)) (ε : ↥(Sᶜ) → Bool) :
    Disjoint (buildTopBlock S ε) (negBlock (buildTopBlock S ε)) := by
  rw [Finset.disjoint_left]
  intro x hx hxneg
  rw [mem_negBlock_iff] at hxneg
  simp only [buildTopBlock, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
    true_and] at hx hxneg
  rcases hx with rfl | ⟨u₁, rfl⟩
  · rcases hxneg with h1 | ⟨u₂, hu₂⟩
    · omega
    · have h1 := congrArg Int.natAbs hu₂
      rw [natAbs_signedFin] at h1
      have hu := u₂.1.isLt
      omega
  · rcases hxneg with h1 | ⟨u₂, hu₂⟩
    · have h2 := congrArg Int.natAbs h1
      rw [Int.natAbs_neg, natAbs_signedFin] at h2
      have hu := u₁.1.isLt
      omega
    · have hnat : u₁.1.val + 1 = u₂.1.val + 1 := by
        have h2 := congrArg Int.natAbs hu₂
        rw [Int.natAbs_neg, natAbs_signedFin, natAbs_signedFin] at h2
        exact h2.symm
      have hueq : u₁ = u₂ := Subtype.ext (Fin.ext (by omega))
      rw [← hueq] at hu₂
      have hzero : signedFin u₁.1 (ε u₁) = 0 := by omega
      have habs := natAbs_signedFin u₁.1 (ε u₁)
      rw [hzero] at habs
      omega

private lemma buildTopBlock_union_negBlock {n : ℕ} (S : Finset (Fin n)) (ε : ↥(Sᶜ) → Bool) :
    buildTopBlock S ε ∪ negBlock (buildTopBlock S ε) =
      insert ((n : ℤ) + 1) (insert (-((n : ℤ) + 1)) (signedSubset (Sᶜ))) := by
  ext x
  simp only [buildTopBlock, negBlock_insert, Finset.mem_union, Finset.mem_insert,
    mem_negBlock_iff, Finset.mem_image, Finset.mem_univ, true_and, mem_signedSubset_iff]
  constructor
  · rintro ((rfl | ⟨u, rfl⟩) | (rfl | ⟨u, hu⟩))
    · exact Or.inl rfl
    · refine Or.inr (Or.inr ⟨u.1, u.2, ?_⟩)
      cases ε u <;> simp [signedFin]
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr ⟨u.1, u.2, ?_⟩)
      cases hε : ε u <;> simp [signedFin, hε] at hu <;> omega
  · rintro (rfl | rfl | ⟨i, hi, rfl | rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · let u : ↥(Sᶜ) := ⟨i, hi⟩
      cases hε : ε u
      · exact Or.inl (Or.inr ⟨u, by simp [signedFin, hε, u]⟩)
      · exact Or.inr (Or.inr ⟨u, by simp [signedFin, hε, u]⟩)
    · let u : ↥(Sᶜ) := ⟨i, hi⟩
      cases hε : ε u
      · exact Or.inr (Or.inr ⟨u, by simp [signedFin, hε, u]⟩)
      · exact Or.inl (Or.inr ⟨u, by simp [signedFin, hε, u]⟩)

private lemma disjoint_buildTopBlock_union_signedSubset {n : ℕ} (S : Finset (Fin n))
    (ε : ↥(Sᶜ) → Bool) :
    Disjoint (buildTopBlock S ε ∪ negBlock (buildTopBlock S ε)) (signedSubset S) := by
  rw [buildTopBlock_union_negBlock, Finset.disjoint_left]
  intro x hx hxs
  obtain ⟨i, hiS, rfl | rfl⟩ := mem_signedSubset_iff.mp hxs
  · simp only [Finset.mem_insert, mem_signedSubset_iff] at hx
    rcases hx with h1 | h2 | ⟨j, hjc, hj1 | hj2⟩
    · have hi := i.isLt; omega
    · omega
    · have hij : j = i := Fin.ext (by omega)
      exact Finset.mem_compl.mp hjc (hij ▸ hiS)
    · omega
  · simp only [Finset.mem_insert, mem_signedSubset_iff] at hx
    rcases hx with h1 | h2 | ⟨j, hjc, hj1 | hj2⟩
    · omega
    · have hi := i.isLt; omega
    · omega
    · have hij : j = i := Fin.ext (by omega)
      exact Finset.mem_compl.mp hjc (hij ▸ hiS)

private lemma buildTopBlock_union_signedSubset_eq_signedRange_succ {n : ℕ} (S : Finset (Fin n))
    (ε : ↥(Sᶜ) → Bool) :
    (buildTopBlock S ε ∪ negBlock (buildTopBlock S ε)) ∪ signedSubset S =
      signedRange (n + 1) := by
  rw [buildTopBlock_union_negBlock]
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, mem_signedSubset_iff, mem_signedRange_iff]
  constructor
  · rintro ((rfl | rfl | ⟨i, _, rfl | rfl⟩) | ⟨i, _, rfl | rfl⟩) <;>
      (try have hi := i.isLt) <;> omega
  · rintro ⟨hx0, hlo, hhi⟩
    by_cases htop : x.natAbs = n + 1
    · rcases lt_or_gt_of_ne hx0 with hneg | hpos
      · exact Or.inl (Or.inr (Or.inl (by omega)))
      · exact Or.inl (Or.inl (by omega))
    · have hlt : x.natAbs - 1 < n := by omega
      let i : Fin n := ⟨x.natAbs - 1, hlt⟩
      have hx_or : x = ((i.val : ℤ) + 1) ∨ x = -((i.val : ℤ) + 1) := by
        dsimp [i]; omega
      by_cases hiS : i ∈ S
      · exact Or.inr ⟨i, hiS, hx_or⟩
      · exact Or.inl (Or.inr (Or.inr ⟨i, Finset.mem_compl.mpr hiS, hx_or⟩))

/-- Assemble a type-$B$ partition of `[n + 1]` from `S : Finset (Fin n)`, a sign choice
`ε : ↥(Sᶜ) → Bool` on the elements sharing the block pair of `n + 1`, and a type-$B$ partition
`Q : TypeBPartition #S` of the remaining `#S` signed pairs. -/
private def buildCase2 {n : ℕ} (S : Finset (Fin n)) (ε : ↥(Sᶜ) → Bool)
    (Q : TypeBPartition #S) : TypeBPartition (n + 1) where
  partition :=
    { parts := insert (buildTopBlock S ε)
        (insert (negBlock (buildTopBlock S ε))
          (Q.partition.parts.image fun C ↦ C.image (liftSigned S)))
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA B hB hAB
        change Disjoint A B
        have hdisj_top := disjoint_buildTopBlock_negBlock S ε
        have hdisj_sub := disjoint_buildTopBlock_union_signedSubset S ε
        have hlifted_sub : ∀ C ∈ Q.partition.parts, C.image (liftSigned S) ⊆ signedSubset S := by
          intro C hC y hy
          obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hy
          exact liftSigned_mem_signedSubset S (Q.partition.le hC hxC)
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hA hB
        rcases hA with rfl | rfl | ⟨C₁, hC₁, rfl⟩ <;>
          rcases hB with rfl | rfl | ⟨C₂, hC₂, rfl⟩
        · exact absurd rfl hAB
        · exact hdisj_top
        · exact hdisj_sub.mono Finset.subset_union_left (hlifted_sub C₂ hC₂)
        · exact hdisj_top.symm
        · exact absurd rfl hAB
        · exact hdisj_sub.mono Finset.subset_union_right (hlifted_sub C₂ hC₂)
        · exact (hdisj_sub.mono Finset.subset_union_left (hlifted_sub C₁ hC₁)).symm
        · exact (hdisj_sub.mono Finset.subset_union_right (hlifted_sub C₁ hC₁)).symm
        · have hCne : C₁ ≠ C₂ := fun h ↦ hAB (congrArg _ h)
          have hdisjC := Q.partition.disjoint hC₁ hC₂ hCne
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy1
          obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp hy2
          have hx12 : x₁ = x₂ := by
            have h' := congrArg (projSigned S) heq
            rw [projSigned_liftSigned S (Q.partition.le hC₂ hx₂),
              projSigned_liftSigned S (Q.partition.le hC₁ hx₁)] at h'
            exact h'.symm
          exact Finset.disjoint_left.mp hdisjC hx₁ (hx12 ▸ hx₂)
      sup_parts := by
        rw [Finset.sup_insert, Finset.sup_insert, id_eq, id_eq]
        have hlifted_sup :
            (Q.partition.parts.image fun C ↦ C.image (liftSigned S)).sup id =
              signedSubset S := by
          rw [Finset.sup_image]
          ext y
          simp only [Finset.mem_sup, Function.comp_apply, id_eq, Finset.mem_image]
          constructor
          · rintro ⟨C, hC, x, hxC, rfl⟩
            exact liftSigned_mem_signedSubset S (Q.partition.le hC hxC)
          · intro hy
            have hx := projSigned_mem_signedRange S hy
            have hsup : projSigned S y ∈ Q.partition.parts.sup id := by
              rwa [Q.partition.sup_parts]
            rw [Finset.mem_sup] at hsup
            obtain ⟨C, hC, hxC⟩ := hsup
            exact ⟨C, hC, projSigned S y, hxC, liftSigned_projSigned S hy⟩
        rw [hlifted_sup]
        change buildTopBlock S ε ∪ (negBlock (buildTopBlock S ε) ∪ signedSubset S) =
          signedRange (n + 1)
        rw [← Finset.union_assoc, buildTopBlock_union_signedSubset_eq_signedRange_succ]
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_image, not_or, not_exists,
          not_and]
        have hne1 : buildTopBlock S ε ≠ ∅ :=
          Finset.nonempty_iff_ne_empty.mp ⟨_, succ_mem_buildTopBlock S ε⟩
        have hne2 : negBlock (buildTopBlock S ε) ≠ ∅ :=
          Finset.nonempty_iff_ne_empty.mp
            ⟨-((n : ℤ) + 1),
              (mem_negBlock_iff (B := buildTopBlock S ε)).mpr
                (by simpa using succ_mem_buildTopBlock S ε)⟩
        refine ⟨hne1.symm, hne2.symm, fun C hC ↦ ?_⟩
        exact Finset.nonempty_iff_ne_empty.mp ((Q.nonempty_of_mem_parts hC).image _) }
  neg_mem := by
    intro B hB
    simp only [Finset.mem_insert, Finset.mem_image] at hB ⊢
    rcases hB with rfl | rfl | ⟨C, hC, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · rw [negBlock_negBlock]
      exact Or.inl rfl
    · rw [negBlock_image_of_odd (liftSigned_neg S)]
      exact Or.inr (Or.inr ⟨negBlock C, Q.neg_mem hC, rfl⟩)
  zero_unique := by
    intro B₁ B₂ hB₁ hB₂ hneg₁ hneg₂
    have hnot_top : ∀ B, (B = buildTopBlock S ε ∨ B = negBlock (buildTopBlock S ε)) →
        negBlock B ≠ B := by
      rintro B (rfl | rfl)
      · exact negBlock_buildTopBlock_ne_self S ε
      · rw [negBlock_negBlock]
        exact (negBlock_buildTopBlock_ne_self S ε).symm
    simp only [Finset.mem_insert, Finset.mem_image] at hB₁ hB₂
    rcases hB₁ with rfl | rfl | ⟨C₁, hC₁, rfl⟩
    · exact absurd hneg₁ (hnot_top _ (Or.inl rfl))
    · exact absurd hneg₁ (hnot_top _ (Or.inr rfl))
    · rcases hB₂ with rfl | rfl | ⟨C₂, hC₂, rfl⟩
      · exact absurd hneg₂ (hnot_top _ (Or.inl rfl))
      · exact absurd hneg₂ (hnot_top _ (Or.inr rfl))
      · have hC₁neg : negBlock C₁ = C₁ := by
          have h1 := congrArg (fun D : Finset ℤ ↦ D.image (projSigned S)) hneg₁
          rwa [← negBlock_image_of_odd (projSigned_neg S),
            image_projSigned_image_liftSigned S (Q.partition.le hC₁)] at h1
        have hC₂neg : negBlock C₂ = C₂ := by
          have h2 := congrArg (fun D : Finset ℤ ↦ D.image (projSigned S)) hneg₂
          rwa [← negBlock_image_of_odd (projSigned_neg S),
            image_projSigned_image_liftSigned S (Q.partition.le hC₂)] at h2
        rw [Q.zero_unique hC₁ hC₂ hC₁neg hC₂neg]

private lemma part_succ_buildCase2 {n : ℕ} (S : Finset (Fin n)) (ε : ↥(Sᶜ) → Bool)
    (Q : TypeBPartition #S) :
    (buildCase2 S ε Q).partition.part ((n : ℤ) + 1) = buildTopBlock S ε := by
  have hsr := succ_mem_signedRange n
  have hmem_parts : buildTopBlock S ε ∈ (buildCase2 S ε Q).partition.parts :=
    Finset.mem_insert_self _ _
  exact (buildCase2 S ε Q).partition.eq_of_mem_parts
    ((buildCase2 S ε Q).partition.part_mem.mpr hsr)
    hmem_parts
    ((buildCase2 S ε Q).partition.mem_part hsr)
    (succ_mem_buildTopBlock S ε)

private lemma succ_notMem_zeroBlock_buildCase2 {n : ℕ} (S : Finset (Fin n)) (ε : ↥(Sᶜ) → Bool)
    (Q : TypeBPartition #S) :
    ((n : ℤ) + 1) ∉ (buildCase2 S ε Q).zeroBlock := by
  rw [succ_mem_zeroBlock_iff_extractChoice_eq_toZero, extractChoice_eq_toZero_iff,
    part_succ_buildCase2]
  exact negBlock_buildTopBlock_ne_self S ε

private lemma restSet_buildCase2 {n : ℕ} (S : Finset (Fin n)) (ε : ↥(Sᶜ) → Bool)
    (Q : TypeBPartition #S) :
    restSet (buildCase2 S ε Q) = S := by
  ext i
  simp only [restSet, Finset.mem_filter, Finset.mem_univ, true_and, part_succ_buildCase2]
  have hiff :
      (((i.val : ℤ) + 1) ∈ buildTopBlock S ε ∨ -((i.val : ℤ) + 1) ∈ buildTopBlock S ε) ↔
        i ∈ Sᶜ := by
    constructor
    · rintro (hpos | hneg)
      · simp only [buildTopBlock, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
          true_and] at hpos
        rcases hpos with h1 | ⟨u, hu⟩
        · have hi := i.isLt; omega
        · have hnat := congrArg Int.natAbs hu
          rw [natAbs_signedFin] at hnat
          have hueq : u.1 = i := Fin.ext (by omega)
          exact hueq ▸ u.2
      · simp only [buildTopBlock, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
          true_and] at hneg
        rcases hneg with h1 | ⟨u, hu⟩
        · omega
        · have hnat := congrArg Int.natAbs hu
          rw [natAbs_signedFin] at hnat
          have hueq : u.1 = i := Fin.ext (by omega)
          exact hueq ▸ u.2
    · intro hic
      let u : ↥(Sᶜ) := ⟨i, hic⟩
      cases hε : ε u
      · left
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, by simp [signedFin, hε, u]⟩)
      · right
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, by simp [signedFin, hε, u]⟩)
  rw [← not_or, hiff, Finset.mem_compl, Classical.not_not]

/-- Extract the sign assignment on `Sᶜ` recording whether `-(i + 1)` lies in the block of `P`
containing `n + 1`. -/
private def extractSigns {n : ℕ} (S : Finset (Fin n)) (P : TypeBPartition (n + 1)) :
    ↥(Sᶜ) → Bool :=
  fun u ↦ decide (-((u.1.val : ℤ) + 1) ∈ P.partition.part ((n : ℤ) + 1))

private lemma part_succ_eq_buildTopBlock_extractSigns {n : ℕ} {S : Finset (Fin n)}
    (P : TypeBPartition (n + 1)) (hzero : ((n : ℤ) + 1) ∉ P.zeroBlock)
    (hS : restSet P = S) :
    P.partition.part ((n : ℤ) + 1) = buildTopBlock S (extractSigns S P) := by
  have hsr := succ_mem_signedRange n
  set B := P.partition.part ((n : ℤ) + 1)
  have hBmem : B ∈ P.partition.parts := P.partition.part_mem.mpr hsr
  have hnB : ((n : ℤ) + 1) ∈ B := P.partition.mem_part hsr
  have hneg_ne : negBlock B ≠ B := by
    intro hneg
    apply hzero
    rw [succ_mem_zeroBlock_iff_extractChoice_eq_toZero, extractChoice_eq_toZero_iff]
    exact hneg
  have hBnz : B ∈ P.nonZeroBlocks := (mem_nonZeroBlocks_iff P B).mpr ⟨hBmem, hneg_ne⟩
  have hdisj : Disjoint B (negBlock B) := P.disjoint_negBlock_of_mem_nonZeroBlocks hBnz
  have hnneg_notB : -((n : ℤ) + 1) ∉ B := fun h ↦
    Finset.disjoint_left.mp hdisj hnB (mem_negBlock_iff.mpr (by simpa using h))
  ext x
  simp only [buildTopBlock, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hxB
    have hxsr := mem_signedRange_iff.mp (P.partition.le hBmem hxB)
    by_cases htop : x.natAbs = n + 1
    · rcases lt_or_gt_of_ne hxsr.1 with hneg | hpos
      · exfalso; apply hnneg_notB; convert hxB; omega
      · exact Or.inl (by omega)
    · have hlt : x.natAbs - 1 < n := by omega
      let i : Fin n := ⟨x.natAbs - 1, hlt⟩
      have hx_or : x = ((i.val : ℤ) + 1) ∨ x = -((i.val : ℤ) + 1) := by
        dsimp [i]; omega
      have hi_notS : i ∉ S := by
        rw [← hS]
        simp only [restSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
          Classical.not_not]
        rcases hx_or with hx1 | hx2
        · left; rwa [← hx1]
        · right; rwa [← hx2]
      let u : ↥(Sᶜ) := ⟨i, Finset.mem_compl.mpr hi_notS⟩
      refine Or.inr ⟨u, ?_⟩
      rcases hx_or with hx1 | hx2
      · have hposB : ((i.val : ℤ) + 1) ∈ B := hx1 ▸ hxB
        have hnotneg : -((i.val : ℤ) + 1) ∉ B := fun h ↦
          Finset.disjoint_left.mp hdisj hposB (mem_negBlock_iff.mpr (by simpa using h))
        rw [hx1]
        change signedFin i (decide (-((i.val : ℤ) + 1) ∈ B)) = ((i.val : ℤ) + 1)
        simp only [signedFin, hnotneg, decide_false, Bool.false_eq_true, ↓reduceIte]
      · have hnegB : -((i.val : ℤ) + 1) ∈ B := hx2 ▸ hxB
        rw [hx2]
        change signedFin i (decide (-((i.val : ℤ) + 1) ∈ B)) = -((i.val : ℤ) + 1)
        simp only [signedFin, hnegB, decide_true, ↓reduceIte]
  · rintro (rfl | ⟨u, rfl⟩)
    · exact hnB
    · have hu_notS : u.1 ∉ S := Finset.mem_compl.mp u.2
      have hu_not_rest : u.1 ∉ restSet P := by rwa [hS]
      simp only [restSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
        Classical.not_not] at hu_not_rest
      change signedFin u.1 (decide (-((u.1.val : ℤ) + 1) ∈ B)) ∈ B
      by_cases hneg_in : -((u.1.val : ℤ) + 1) ∈ B
      · simp only [signedFin, hneg_in, decide_true, ↓reduceIte]
      · have hpos_in : ((u.1.val : ℤ) + 1) ∈ B := hu_not_rest.resolve_right hneg_in
        simp only [signedFin, hneg_in, decide_false, Bool.false_eq_true, ↓reduceIte, hpos_in]

private lemma rem_subset_signedSubset {n : ℕ} {S : Finset (Fin n)}
    (P : TypeBPartition (n + 1)) (hzero : ((n : ℤ) + 1) ∉ P.zeroBlock)
    (hS : restSet P = S) {D : Finset ℤ}
    (hD : D ∈ (P.partition.parts.erase (P.partition.part ((n : ℤ) + 1))).erase
      (negBlock (P.partition.part ((n : ℤ) + 1)))) :
    D ⊆ signedSubset S := by
  intro y hyD
  set B := P.partition.part ((n : ℤ) + 1)
  have hsr := succ_mem_signedRange n
  have hBmem : B ∈ P.partition.parts := P.partition.part_mem.mpr hsr
  have hnegBmem : negBlock B ∈ P.partition.parts := P.neg_mem hBmem
  have hBeq : B = buildTopBlock S (extractSigns S P) :=
    part_succ_eq_buildTopBlock_extractSigns P hzero hS
  have hD_ne_negB : D ≠ negBlock B := (Finset.mem_erase.mp hD).1
  have hD_ne_B : D ≠ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hD).2).1
  have hDmem : D ∈ P.partition.parts := (Finset.mem_erase.mp (Finset.mem_erase.mp hD).2).2
  have hysr : y ∈ signedRange (n + 1) := P.partition.le hDmem hyD
  rw [← buildTopBlock_union_signedSubset_eq_signedRange_succ S (extractSigns S P),
    ← hBeq, Finset.mem_union, Finset.mem_union] at hysr
  rcases hysr with (hyB | hynegB) | hyS
  · exact absurd (P.partition.eq_of_mem_parts hDmem hBmem hyD hyB) hD_ne_B
  · exact absurd (P.partition.eq_of_mem_parts hDmem hnegBmem hyD hynegB) hD_ne_negB
  · exact hyS

/-- Extract the induced `TypeBPartition #S` on the `#S` signed pairs outside the block pair of
`n + 1`. -/
private def extractRest {n : ℕ} {S : Finset (Fin n)} (P : TypeBPartition (n + 1))
    (hzero : ((n : ℤ) + 1) ∉ P.zeroBlock) (hS : restSet P = S) : TypeBPartition #S := by
  let B := P.partition.part ((n : ℤ) + 1)
  have hBeq : B = buildTopBlock S (extractSigns S P) :=
    part_succ_eq_buildTopBlock_extractSigns P hzero hS
  let rem := (P.partition.parts.erase B).erase (negBlock B)
  have hrem_sub : ∀ D ∈ rem, D ⊆ signedSubset S :=
    fun _ hD ↦ rem_subset_signedSubset P hzero hS hD
  have hrem_sup : rem.sup id = signedSubset S := by
    ext y
    rw [Finset.mem_sup]
    constructor
    · rintro ⟨D, hD, hyD⟩
      exact hrem_sub D hD hyD
    · intro hyS
      have hysr : y ∈ P.partition.parts.sup id := by
        rw [P.partition.sup_parts]
        exact signedSubset_subset_signedRange_succ S hyS
      rw [Finset.mem_sup] at hysr
      obtain ⟨D, hDmem, hyD⟩ := hysr
      have hdisj := disjoint_buildTopBlock_union_signedSubset S (extractSigns S P)
      rw [← hBeq] at hdisj
      have hy_not_B : y ∉ B := fun h ↦
        Finset.disjoint_left.mp hdisj (Finset.mem_union_left _ h) hyS
      have hy_not_negB : y ∉ negBlock B := fun h ↦
        Finset.disjoint_left.mp hdisj (Finset.mem_union_right _ h) hyS
      have hD_ne_B : D ≠ B := fun h ↦ hy_not_B (h ▸ hyD)
      have hD_ne_negB : D ≠ negBlock B := fun h ↦ hy_not_negB (h ▸ hyD)
      exact ⟨D, Finset.mem_erase.mpr ⟨hD_ne_negB, Finset.mem_erase.mpr ⟨hD_ne_B, hDmem⟩⟩, hyD⟩
  refine
    { partition :=
        { parts := rem.image fun D ↦ D.image (projSigned S)
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            intro A₁ hA₁ A₂ hA₂ hne
            change Disjoint A₁ A₂
            simp only [Finset.mem_coe, Finset.mem_image] at hA₁ hA₂
            obtain ⟨D₁, hD₁, rfl⟩ := hA₁
            obtain ⟨D₂, hD₂, rfl⟩ := hA₂
            have hDne : D₁ ≠ D₂ := fun h ↦ hne (congrArg _ h)
            have hD₁mem := (Finset.mem_erase.mp (Finset.mem_erase.mp hD₁).2).2
            have hD₂mem := (Finset.mem_erase.mp (Finset.mem_erase.mp hD₂).2).2
            have hdisjD := P.partition.disjoint hD₁mem hD₂mem hDne
            rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx₁
            obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_image.mp hx₂
            have hy12 : y₁ = y₂ := by
              have h' := congrArg (liftSigned S) heq
              rw [liftSigned_projSigned S (hrem_sub D₂ hD₂ hy₂),
                liftSigned_projSigned S (hrem_sub D₁ hD₁ hy₁)] at h'
              exact h'.symm
            exact Finset.disjoint_left.mp hdisjD hy₁ (hy12 ▸ hy₂)
          sup_parts := by
            rw [Finset.sup_image]
            ext x
            simp only [Finset.mem_sup, Function.comp_apply, id_eq, Finset.mem_image]
            constructor
            · rintro ⟨D, hD, y, hyD, rfl⟩
              exact projSigned_mem_signedRange S (hrem_sub D hD hyD)
            · intro hx
              have hyS : liftSigned S x ∈ rem.sup id := by
                rw [hrem_sup]
                exact liftSigned_mem_signedSubset S hx
              rw [Finset.mem_sup] at hyS
              obtain ⟨D, hD, hyD⟩ := hyS
              exact ⟨D, hD, liftSigned S x, hyD, projSigned_liftSigned S hx⟩
          bot_notMem := by
            simp only [Finset.bot_eq_empty, Finset.mem_image, not_exists, not_and]
            intro D hD
            have hDmem := (Finset.mem_erase.mp (Finset.mem_erase.mp hD).2).2
            exact Finset.nonempty_iff_ne_empty.mp ((P.nonempty_of_mem_parts hDmem).image _) }
      neg_mem := by
        intro A hA
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hA
        rw [negBlock_image_of_odd (projSigned_neg S), Finset.mem_image]
        have hD_ne_negB : D ≠ negBlock B := (Finset.mem_erase.mp hD).1
        have hD_ne_B : D ≠ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hD).2).1
        have hDmem : D ∈ P.partition.parts := (Finset.mem_erase.mp (Finset.mem_erase.mp hD).2).2
        have hnegD_ne_negB : negBlock D ≠ negBlock B := fun h ↦ hD_ne_B (negBlock_injective h)
        have hnegD_ne_B : negBlock D ≠ B := fun h ↦ by
          apply hD_ne_negB
          rw [← h, negBlock_negBlock]
        exact ⟨negBlock D,
          Finset.mem_erase.mpr
            ⟨hnegD_ne_negB, Finset.mem_erase.mpr ⟨hnegD_ne_B, P.neg_mem hDmem⟩⟩, rfl⟩
      zero_unique := by
        intro A₁ A₂ hA₁ hA₂ hneg₁ hneg₂
        obtain ⟨D₁, hD₁, rfl⟩ := Finset.mem_image.mp hA₁
        obtain ⟨D₂, hD₂, rfl⟩ := Finset.mem_image.mp hA₂
        have hD₁neg : negBlock D₁ = D₁ := by
          have h1 := congrArg (fun C : Finset ℤ ↦ C.image (liftSigned S)) hneg₁
          rwa [← negBlock_image_of_odd (liftSigned_neg S),
            image_liftSigned_image_projSigned S (hrem_sub D₁ hD₁)] at h1
        have hD₂neg : negBlock D₂ = D₂ := by
          have h2 := congrArg (fun C : Finset ℤ ↦ C.image (liftSigned S)) hneg₂
          rwa [← negBlock_image_of_odd (liftSigned_neg S),
            image_liftSigned_image_projSigned S (hrem_sub D₂ hD₂)] at h2
        have hD₁mem := (Finset.mem_erase.mp (Finset.mem_erase.mp hD₁).2).2
        have hD₂mem := (Finset.mem_erase.mp (Finset.mem_erase.mp hD₂).2).2
        rw [P.zero_unique hD₁mem hD₂mem hD₁neg hD₂neg] }

private lemma extractSigns_buildCase2 {n : ℕ} (S : Finset (Fin n)) (ε : ↥(Sᶜ) → Bool)
    (Q : TypeBPartition #S) :
    extractSigns S (buildCase2 S ε Q) = ε := by
  ext u
  simp only [extractSigns, part_succ_buildCase2]
  have hiff : -((u.1.val : ℤ) + 1) ∈ buildTopBlock S ε ↔ ε u = true := by
    simp only [buildTopBlock, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (h1 | ⟨v, hv⟩)
      · omega
      · have hnat := congrArg Int.natAbs hv
        rw [natAbs_signedFin] at hnat
        have hvu : v = u := Subtype.ext (Fin.ext (by omega))
        rw [hvu] at hv
        cases hε : ε u
        · simp [signedFin, hε] at hv; omega
        · rfl
    · intro hε
      exact Or.inr ⟨u, by simp [signedFin, hε]⟩
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact hiff

private lemma extractRest_buildCase2 {n : ℕ} (S : Finset (Fin n)) (ε : ↥(Sᶜ) → Bool)
    (Q : TypeBPartition #S) :
    extractRest (buildCase2 S ε Q) (succ_notMem_zeroBlock_buildCase2 S ε Q)
      (restSet_buildCase2 S ε Q) = Q := by
  ext : 1
  apply Finpartition.ext
  change (((buildCase2 S ε Q).partition.parts.erase
      ((buildCase2 S ε Q).partition.part ((n : ℤ) + 1))).erase
        (negBlock ((buildCase2 S ε Q).partition.part ((n : ℤ) + 1)))).image
          (fun D ↦ D.image (projSigned S)) = Q.partition.parts
  rw [part_succ_buildCase2]
  set B_top := buildTopBlock S ε
  set L := Q.partition.parts.image fun C ↦ C.image (liftSigned S)
  have hdisj_sub := disjoint_buildTopBlock_union_signedSubset S ε
  have hB_not_L : B_top ∉ L := by
    rintro hmem
    obtain ⟨C, hC, hCB⟩ := Finset.mem_image.mp hmem
    have hn_in : ((n : ℤ) + 1) ∈ signedSubset S := by
      have hnC : ((n : ℤ) + 1) ∈ C.image (liftSigned S) := hCB ▸ succ_mem_buildTopBlock S ε
      obtain ⟨x, hxC, heq⟩ := Finset.mem_image.mp hnC
      exact heq ▸ liftSigned_mem_signedSubset S (Q.partition.le hC hxC)
    exact Finset.disjoint_left.mp hdisj_sub
      (Finset.mem_union_left _ (succ_mem_buildTopBlock S ε)) hn_in
  have hnegB_not_L : negBlock B_top ∉ L := by
    rintro hmem
    obtain ⟨C, hC, hCB⟩ := Finset.mem_image.mp hmem
    have hn_neg : -((n : ℤ) + 1) ∈ negBlock B_top :=
      mem_negBlock_iff.mpr (by simpa using succ_mem_buildTopBlock S ε)
    have hn_in : -((n : ℤ) + 1) ∈ signedSubset S := by
      have hnC : -((n : ℤ) + 1) ∈ C.image (liftSigned S) := hCB ▸ hn_neg
      obtain ⟨x, hxC, heq⟩ := Finset.mem_image.mp hnC
      exact heq ▸ liftSigned_mem_signedSubset S (Q.partition.le hC hxC)
    exact Finset.disjoint_left.mp hdisj_sub (Finset.mem_union_right _ hn_neg) hn_in
  have hB_not_ins : B_top ∉ insert (negBlock B_top) L := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨(negBlock_buildTopBlock_ne_self S ε).symm, hB_not_L⟩
  change (((insert B_top (insert (negBlock B_top) L)).erase B_top).erase
      (negBlock B_top)).image (fun D ↦ D.image (projSigned S)) = Q.partition.parts
  rw [Finset.erase_insert hB_not_ins, Finset.erase_insert hnegB_not_L]
  ext C
  simp only [L, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨C', hC', rfl⟩, rfl⟩
    rwa [image_projSigned_image_liftSigned S (Q.partition.le hC')]
  · intro hC
    exact ⟨C.image (liftSigned S), ⟨C, hC, rfl⟩,
      image_projSigned_image_liftSigned S (Q.partition.le hC)⟩

private lemma buildCase2_extract {n : ℕ} {S : Finset (Fin n)} (P : TypeBPartition (n + 1))
    (hzero : ((n : ℤ) + 1) ∉ P.zeroBlock) (hS : restSet P = S) :
    buildCase2 S (extractSigns S P) (extractRest P hzero hS) = P := by
  ext : 1
  apply Finpartition.ext
  set B := P.partition.part ((n : ℤ) + 1)
  have hsr := succ_mem_signedRange n
  have hBmem : B ∈ P.partition.parts := P.partition.part_mem.mpr hsr
  have hnegBmem : negBlock B ∈ P.partition.parts := P.neg_mem hBmem
  have hBeq : B = buildTopBlock S (extractSigns S P) :=
    part_succ_eq_buildTopBlock_extractSigns P hzero hS
  have hneg_ne : negBlock B ≠ B := by
    rw [hBeq]
    exact negBlock_buildTopBlock_ne_self S (extractSigns S P)
  set rem := (P.partition.parts.erase B).erase (negBlock B)
  have himg_rem :
      ((rem.image fun D ↦ D.image (projSigned S)).image fun C ↦ C.image (liftSigned S)) =
        rem := by
    ext D
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨D', hD', rfl⟩, rfl⟩
      rwa [image_liftSigned_image_projSigned S (rem_subset_signedSubset P hzero hS hD')]
    · intro hD
      exact ⟨D.image (projSigned S), ⟨D, hD, rfl⟩,
        image_liftSigned_image_projSigned S (rem_subset_signedSubset P hzero hS hD)⟩
  change insert (buildTopBlock S (extractSigns S P))
      (insert (negBlock (buildTopBlock S (extractSigns S P)))
        ((rem.image fun D ↦ D.image (projSigned S)).image fun C ↦ C.image (liftSigned S))) =
    P.partition.parts
  rw [← hBeq, himg_rem]
  have hnegB_mem_erase : negBlock B ∈ P.partition.parts.erase B :=
    Finset.mem_erase.mpr ⟨hneg_ne, hnegBmem⟩
  rw [Finset.insert_erase hnegB_mem_erase, Finset.insert_erase hBmem]

/-- Bijection between the fiber of non-zero-block placements of `n + 1` with `restSet P = S`
and `(↥(Sᶜ) → Bool) × TypeBPartition #S`. -/
private def case2FiberEquiv {n : ℕ} (S : Finset (Fin n)) :
    {P : TypeBPartition (n + 1) // ((n : ℤ) + 1) ∉ P.zeroBlock ∧ restSet P = S} ≃
      (↥(Sᶜ) → Bool) × TypeBPartition #S where
  toFun P := (extractSigns S P.1, extractRest P.1 P.2.1 P.2.2)
  invFun p := ⟨buildCase2 S p.1 p.2,
    ⟨succ_notMem_zeroBlock_buildCase2 S p.1 p.2, restSet_buildCase2 S p.1 p.2⟩⟩
  left_inv P := Subtype.ext (buildCase2_extract P.1 P.2.1 P.2.2)
  right_inv p := Prod.ext (extractSigns_buildCase2 S p.1 p.2) (extractRest_buildCase2 S p.1 p.2)

private lemma card_case2Fiber {n : ℕ} (S : Finset (Fin n)) :
    #(Finset.univ.filter fun P : TypeBPartition (n + 1) ↦
        ((n : ℤ) + 1) ∉ P.zeroBlock ∧ restSet P = S) =
      2 ^ (n - #S) * bellB #S := by
  rw [← Fintype.card_subtype, Fintype.card_congr (case2FiberEquiv S), Fintype.card_prod,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_compl, Fintype.card_fin,
    card_typeBPartition_eq_bellB]

/-- Purely combinatorial counting recurrence for the type-$B$ Bell numbers `B_n^B` (at `u = 1`),
established directly by partitioning `TypeBPartition (n + 1)` according to whether `n + 1` lies
in the zero block or in a non-zero block sharing its block pair with `n - k` elements of `[n]`:
`B_{n+1}^B = B_n^B + ∑_{k=0}^n n.choose k * 2^{n-k} * B_k^B`. -/
theorem bellB_succ_combinatorial (n : ℕ) :
    bellB (n + 1) =
      bellB n + ∑ k ∈ Finset.range (n + 1), n.choose k * 2 ^ (n - k) * bellB k := by
  rw [← card_typeBPartition_eq_bellB (n + 1), ← Finset.card_univ]
  have hsplit :=
    Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (TypeBPartition (n + 1))))
      (fun P : TypeBPartition (n + 1) ↦ ((n : ℤ) + 1) ∈ P.zeroBlock)
  rw [← hsplit, card_zeroBlockCase n]
  congr 1
  set nzSet :=
    Finset.univ.filter (fun P : TypeBPartition (n + 1) ↦ ((n : ℤ) + 1) ∉ P.zeroBlock)
  have hmaps_S : ∀ P ∈ nzSet, restSet P ∈ (Finset.univ : Finset (Finset (Fin n))) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [Finset.card_eq_sum_card_fiberwise hmaps_S]
  have hfiber_eq :
      ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
        #(nzSet.filter fun P ↦ restSet P = S) = 2 ^ (n - #S) * bellB #S := by
    intro S _
    have hflt :
        nzSet.filter (fun P ↦ restSet P = S) =
          Finset.univ.filter (fun P : TypeBPartition (n + 1) ↦
            ((n : ℤ) + 1) ∉ P.zeroBlock ∧ restSet P = S) := by
      ext P
      simp [nzSet]
    rw [hflt, card_case2Fiber S]
  rw [Finset.sum_congr rfl hfiber_eq]
  have hmaps_k : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
      #S ∈ Finset.range (n + 1) := by
    intro S _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpowerset :
      Finset.univ.filter (fun S : Finset (Fin n) ↦ #S = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    ext S
    simp [Finset.mem_powersetCard]
  have hconst :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ #S = k), 2 ^ (n - #S) * bellB #S =
        ∑ _S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          2 ^ (n - k) * bellB k := by
    rw [← hpowerset]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(Finset.mem_filter.mp hS).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul,
    mul_assoc]

/-- Combinatorial recurrence for the type-$B$ Bell numbers written with the factor ordering
`2^{n-j} * n.choose j * B_j^B`:
`B_{n+1}^B = B_n^B + ∑_{j=0}^n 2^{n-j} * n.choose j * B_j^B`. -/
theorem bellB_succ_combinatorial_symm (n : ℕ) :
    bellB (n + 1) =
      bellB n + ∑ j ∈ Finset.range (n + 1), 2 ^ (n - j) * n.choose j * bellB j := by
  rw [bellB_succ_combinatorial n]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (n.choose j) (2 ^ (n - j))]

/-! ### Concrete sanity witnesses -/

/-- Explicit polynomial evaluation `B_2^B(u) = 1 + 4 * u + u ^ 2` for every `u : ℝ`. -/
theorem bellBPoly_two_eval (u : ℝ) : bellBPoly 2 u = 1 + 4 * u + u ^ 2 := by
  rw [bellBPoly_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, stirlingB_zero_right,
    stirlingB_two_one, stirlingB_self, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Concrete evaluation `B_4^B = 116` derived from the combinatorial type-$B$ Bell recurrence. -/
theorem bellB_four : bellB 4 = 116 := by
  rw [bellB_succ_combinatorial 3]
  simp [Finset.sum_range_succ, bellB_zero, bellB_one, bellB_two, bellB_three]

end Papers.arxiv_2406_16393
