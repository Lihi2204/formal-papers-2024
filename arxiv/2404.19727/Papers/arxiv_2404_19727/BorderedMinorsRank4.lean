module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Ramirez, Elaine Wong, Caio Alves,
   Sarah Chehade, Ryan Bennink, "Expressiveness of Commutative Quantum Circuits: A Probabilistic
   Approach", arXiv:2404.19727v2, https://arxiv.org/abs/2404.19727, DOI:
   https://doi.org/10.1109/TQE.2024.3488518. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19727.BorderedMinors

import Papers.arxiv_2404_19727.BorderedMinorsExt
import Papers.arxiv_2404_19727.BorderedMinorsJacobi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Low-Rank / Low-Qubit Exact Equality (`r ≤ 4`, `n ≤ 4`) for Lemma 1 (`lem_minor`)

Resolves Lemma 1 (`lem_minor`, `main.tex:615-631`) with unconditional exact equality
`V_U = 2^N * |det((U A)_{mod 2}^*)| = |det(Ω'')|` and `ℤ`-generation of `lat(W/2)` for all
Pauli-`Z` circuits with `P.rowSpaceRank ≤ 4`
(`PauliZCircuit.exists_bordered_hadamard_minor_eq_of_rank_le_four`),
and hence for all circuits on at most `4` qubits
(`PauliZCircuit.exists_bordered_hadamard_minor_eq_of_qubits_le_four`, covering `exampleCircuit45`).

Combining codimension `≤ 3` (`N ≤ 7` at `r = 4`) and `2^r - 5 ≤ N` (`N ≥ 11` at `r = 4`) leaves
only `N ∈ {8, 9, 10}` at `r = 4`, which reduces via basis normalization and `S₄` coordinate
permutations to `31` canonical orbits with certified `ℤ`-generation matrices.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2404_19727

open scoped BigOperators Matrix

namespace PauliZCircuit

variable {n N : ℕ}

/-! ### 1. Certified `S₄`-Orbit Table and Bitmask Arithmetic -/

private abbrev Perm4 := Fin 4 × Fin 4 × Fin 4 × Fin 4

private def perm4Fun (p : Perm4) (i : Fin 4) : Fin 4 :=
  match i with
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | 3 => p.2.2.2

private def s4Perms : List Perm4 := [
  (0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1),
  (0, 3, 1, 2), (0, 3, 2, 1), (1, 0, 2, 3), (1, 0, 3, 2),
  (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0),
  (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0),
  (2, 3, 0, 1), (2, 3, 1, 0), (3, 0, 1, 2), (3, 0, 2, 1),
  (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0)]

private def perm4IsInj (p : Perm4) : Bool :=
  p.1 != p.2.1 && p.1 != p.2.2.1 && p.1 != p.2.2.2 &&
  p.2.1 != p.2.2.1 && p.2.1 != p.2.2.2 && p.2.2.1 != p.2.2.2

private lemma s4Perms_isInj : s4Perms.all perm4IsInj = true := by decide

private lemma perm4Fun_injective_of_isInj {p : Perm4} (hp : perm4IsInj p = true) :
    Function.Injective (perm4Fun p) := by
  intro i j hij
  simp only [perm4IsInj, Bool.and_eq_true, bne_iff_ne] at hp
  fin_cases i <;> fin_cases j <;> simp_all [perm4Fun]

private lemma s4Perms_injective : ∀ p ∈ s4Perms, Function.Injective (perm4Fun p) :=
  fun p hp ↦ perm4Fun_injective_of_isInj (List.all_eq_true.mp s4Perms_isInj p hp)

private def bitDot4 (x y : ℕ) : ℕ :=
  let z := x &&& y
  ((z &&& 1) + ((z >>> 1) &&& 1) + ((z >>> 2) &&& 1) + ((z >>> 3) &&& 1)) % 2

private def popcount16 (m : ℕ) : ℕ :=
  (List.range 16).foldl (fun acc i ↦ if (m &&& (1 <<< i)) ≠ 0 then acc + 1 else acc) 0

private def permBit (p : Perm4) (x : ℕ) : ℕ :=
  (if (x &&& 1) ≠ 0 then 1 <<< (perm4Fun p 0).1 else 0) +
  (if (x &&& 2) ≠ 0 then 1 <<< (perm4Fun p 1).1 else 0) +
  (if (x &&& 4) ≠ 0 then 1 <<< (perm4Fun p 2).1 else 0) +
  (if (x &&& 8) ≠ 0 then 1 <<< (perm4Fun p 3).1 else 0)

private def permMask (p : Perm4) (m : ℕ) : ℕ :=
  (List.range 16).foldl
    (fun acc x ↦ if (m &&& (1 <<< x)) != 0 then acc ||| (1 <<< permBit p x) else acc) 0

private def extraBits3 : List ℕ := [3, 5, 6, 7]

private def extraBits4 : List ℕ := [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15]

private def maskFromBits (base : ℕ) (bits : List ℕ) (k : ℕ) : ℕ :=
  (bits.zip (List.range bits.length)).foldl
    (fun acc x ↦ if (k &&& (1 <<< x.2)) != 0 then acc ||| (1 <<< x.1) else acc) base

private def rank4Certs : List (ℕ × List ℕ × List (List ℤ)) := [
  (62, [1, 2, 3, 4, 6], [
    [0, 1, 0, -1, 0, 0, 0, 0, 0, 1], [1, 1, -1, 0, -1, 0, 0, 1, 0, 1],
    [1, 0, 0, 0, 0, -1, 0, 1, 0, 0], [1, 1, -1, 0, 0, 0, -1, 1, 0, 1],
    [0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]),
  (158, [1, 2, 3, 4, 7], [
    [0, 1, 0, -1, 0, 0, 0, 0, 1, 0], [1, 0, 0, 0, -1, 0, 0, 1, 0, 0],
    [1, 1, -1, 0, 0, -1, 0, 1, 1, 0], [1, 1, -1, 0, 0, 0, -1, 1, 1, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, -1]]),
  (286, [1, 2, 3, 4, 9], [
    [-2, -1, -1, 2, 1, 1, 1, -1, 0, 0], [1, 0, 1, -1, -1, 0, 0, 1, 0, 1],
    [1, 1, 0, -1, 0, -1, 0, 1, 1, 0], [1, 1, 1, -2, 0, 0, -1, 1, 1, 1],
    [2, 2, 2, -3, -1, -1, -1, 1, 1, 1]]),
  (406, [1, 2, 3, 4, 7], [
    [0, 1, 0, -1, 0, 0, 0, 0, 1, 0], [1, 0, 0, 0, -1, 0, 0, 1, 0, 0],
    [-1, -1, 0, 1, 1, 0, 1, 0, 0, 1], [-1, -1, 0, 1, 1, 1, 0, 0, 0, 1],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, -1]]),
  (33046, [1, 2, 3, 4, 8], [
    [0, 1, -1, 0, 1, -1, 1, -1, 0, 0], [1, 0, -1, 1, 0, -1, 1, 0, -1, 0],
    [-1, -1, 2, -1, -1, 2, -1, 2, 2, 1], [-1, -1, 1, 0, 0, 2, -1, 1, 1, 1],
    [0, 0, 2, -1, -1, 1, -1, 1, 1, 1]]),
  (126, [1, 2, 3, 4, 5, 6], [
    [1, 0, -1, 0, 0, 0, 0, 0, 1], [1, 0, 0, -1, 0, 0, 0, 0, 1],
    [0, 1, 0, 0, -1, 0, 0, 0, 0], [1, 0, 0, 0, 0, -1, 0, 0, 1],
    [0, 1, 0, 0, 0, 0, -1, 0, 0], [0, 1, 0, 0, 0, 0, 0, -1, 0]]),
  (190, [1, 2, 3, 4, 6, 7], [
    [0, 1, -1, 0, 0, 0, 0, 0, 0], [1, 0, 0, -1, 0, 0, 1, 0, 0],
    [1, 0, 0, 0, -1, 0, 1, 0, 0], [1, 0, 0, 0, 0, -1, 1, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, -1, 0], [0, 1, 0, 0, 0, 0, 0, 0, -1]]),
  (318, [1, 2, 3, 4, 6, 8], [
    [0, 1, -1, 0, 0, 0, 0, 0, 1], [-1, -1, 1, 0, 1, 1, 0, 1, 0],
    [1, 0, 0, 0, -1, 0, 1, 0, 0], [-1, -1, 1, 1, 1, 0, 0, 1, 0],
    [2, 2, -1, -1, -1, -1, 1, -2, 1], [2, 2, -1, -1, -1, -1, 1, -1, 1]]),
  (414, [1, 2, 3, 4, 7, 8], [
    [0, 1, -1, 0, 0, 0, 0, 1, 0], [1, 0, 0, -1, 0, 0, 1, 0, 0],
    [-1, -1, 1, 1, 0, 1, 0, 0, 1], [-1, -1, 1, 1, 1, 0, 0, 0, 1],
    [2, 2, -1, -1, -1, -1, 1, 1, -2], [2, 2, -1, -1, -1, -1, 1, 1, -1]]),
  (4382, [1, 2, 3, 4, 5, 8], [
    [1, 1, 0, 1, 1, -1, -1, 0, 0], [-1, 0, 0, -1, 0, 1, 1, 0, 1],
    [0, -1, 0, 0, -1, 1, 1, 1, 0], [0, 0, 1, 1, 1, -1, 0, 0, 0],
    [-1, -1, -1, -1, -1, 2, 1, 1, 1], [0, 0, -1, -1, -1, 1, 1, 1, 1]]),
  (8478, [1, 2, 3, 4, 5, 8], [
    [-1, 1, 0, -1, 1, 1, -1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 1],
    [1, -1, 0, 1, -1, 0, 1, 1, 0], [-1, 0, 1, 0, 1, 0, 0, 0, 0],
    [2, -1, -1, 2, -1, -1, 1, 1, 1], [2, 0, -1, 1, -1, -1, 1, 1, 1]]),
  (33054, [1, 2, 3, 4, 5, 8], [
    [1, -1, 0, 1, -1, 1, -1, 0, 0], [-1, 1, 0, -1, 1, 0, 1, 0, 1],
    [0, 0, 0, 0, 0, 0, 1, 1, 0], [0, -1, 1, 1, 0, 0, 0, 0, 0],
    [-1, 2, -1, -1, 2, -1, 1, 1, 1], [0, 2, -1, -1, 1, -1, 1, 1, 1]]),
  (2454, [1, 2, 3, 4, 5, 7], [
    [1, 0, -1, 0, 0, 0, 0, 1, 0], [-1, 0, 1, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 1],
    [-1, 0, 1, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, -1]]),
  (33174, [1, 2, 3, 4, 7, 8], [
    [0, 1, -1, 0, 0, 0, 0, 1, 0], [1, 0, 0, -1, 0, 0, 1, 0, 0],
    [-1, -1, 1, 1, 0, 1, 0, 0, 1], [-1, -1, 1, 1, 1, 0, 0, 0, 1],
    [0, 0, 1, 1, -1, 1, -1, -1, 0], [0, 0, 1, 1, -1, 1, -1, -1, 1]]),
  (254, [1, 2, 3, 4, 5, 6, 7], [
    [1, -1, 0, 0, 0, 0, 0, 0], [1, 0, -1, 0, 0, 0, 0, 0],
    [1, 0, 0, -1, 0, 0, 0, 0], [1, 0, 0, 0, -1, 0, 0, 0],
    [1, 0, 0, 0, 0, -1, 0, 0], [1, 0, 0, 0, 0, 0, -1, 0],
    [1, 0, 0, 0, 0, 0, 0, -1]]),
  (382, [1, 2, 3, 4, 5, 6, 8], [
    [1, -1, 0, 0, 0, 0, 0, 1], [1, 0, -1, 0, 0, 0, 0, 1],
    [-2, 1, 1, 0, 1, 1, 1, -1], [1, 0, 0, 0, -1, 0, 0, 1],
    [-2, 1, 1, 1, 1, 0, 1, -1], [-2, 1, 1, 1, 1, 1, 0, -1],
    [-2, 1, 1, 1, 1, 1, 1, -1]]),
  (446, [1, 2, 3, 4, 6, 7, 8], [
    [-2, 0, 1, 1, 1, -1, 1, 1], [1, 0, -1, 0, 0, 1, 0, 0],
    [1, 0, 0, -1, 0, 1, 0, 0], [1, 0, 0, 0, -1, 1, 0, 0],
    [-2, 1, 1, 1, 1, -1, 0, 1], [-2, 1, 1, 1, 1, -1, 1, 0],
    [-2, 1, 1, 1, 1, -1, 1, 1]]),
  (830, [1, 2, 3, 4, 5, 6, 8], [
    [1, -1, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 1, 0],
    [-1, 1, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0, 1, 0],
    [-1, 1, 0, 1, 0, 0, 0, 0], [0, 1, -1, 1, -1, 1, -2, 1],
    [0, 1, -1, 1, -1, 1, -1, 1]]),
  (1342, [1, 2, 3, 4, 5, 6, 8], [
    [1, -1, 0, 0, 0, 0, 0, 1], [0, 1, -1, 0, 1, 1, 0, 0],
    [-1, 0, 1, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 1, 0, 0],
    [-1, 0, 1, 1, 0, -1, 1, 0], [0, -1, 1, 1, -1, -1, 0, 1],
    [0, -1, 1, 1, -1, -1, 1, 1]]),
  (2366, [1, 2, 3, 4, 5, 6, 8], [
    [1, -1, 0, 0, 0, 0, 0, 1], [0, 0, -1, 1, 1, 0, 0, 1],
    [-1, 1, 1, -1, 0, 1, 1, -1], [0, 0, 0, 1, 0, 0, 0, 1],
    [-1, 1, 1, 0, 0, 0, 1, -1], [0, 1, 1, -1, -1, 1, 0, -1],
    [0, 1, 1, -1, -1, 1, 1, -1]]),
  (16702, [1, 2, 3, 4, 6, 7, 8], [
    [0, 0, 0, 0, 0, 0, 1, 1], [-1, 0, 0, 1, 1, 0, 0, 0],
    [1, 0, 0, -1, 0, 1, 0, 0], [-1, 0, 1, 1, 0, 0, 0, 0],
    [2, 1, -1, -1, -1, 1, 0, 1], [0, 1, 0, 0, 0, 0, 1, 0],
    [2, 1, -1, -1, -1, 1, 1, 1]]),
  (33086, [1, 2, 3, 4, 5, 6, 8], [
    [1, -1, 0, 0, 0, 0, 0, 1], [-1, 1, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 1, 0], [-1, 1, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 1, 0], [2, -1, -1, 1, -1, 1, 0, 1],
    [2, -1, -1, 1, -1, 1, 1, 1]]),
  (2462, [1, 2, 3, 4, 5, 7, 8], [
    [1, -1, 0, 0, 0, 0, 1, 0], [-1, 1, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0, 1],
    [-1, 1, 1, 0, 0, 0, 0, 0], [0, 1, 1, -1, -1, 1, 1, -2],
    [0, 1, 1, -1, -1, 1, 1, -1]]),
  (4510, [1, 2, 3, 4, 5, 7, 8], [
    [1, -1, 0, 0, 0, 0, 1, 0], [-1, 0, -1, 0, 1, 1, 0, 1],
    [0, 1, 1, 0, 0, 0, 0, 0], [0, 1, 1, 1, -1, 0, 0, 0],
    [-1, 0, 0, 0, 1, 0, 0, 1], [0, -1, -1, -1, 1, 1, 1, 0],
    [0, -1, -1, -1, 1, 1, 1, 1]]),
  (8606, [1, 2, 3, 4, 5, 7, 8], [
    [1, -1, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 1],
    [-1, 1, 0, 0, 1, 0, 0, 0], [-1, 1, 0, 1, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 1], [2, -1, 1, -1, -1, 1, 1, 0],
    [2, -1, 1, -1, -1, 1, 1, 1]]),
  (33182, [1, 2, 3, 4, 5, 7, 8], [
    [1, -1, 0, 0, 0, 0, 1, 0], [-1, 1, 0, 0, 1, 0, -1, 1],
    [0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 1, -1, 1, 1, 0],
    [-1, 1, 1, 0, 1, -1, -1, 1], [0, 1, 1, -1, 1, -1, -1, 0],
    [0, 1, 1, -1, 1, -1, -1, 1]]),
  (37150, [1, 2, 3, 4, 5, 7, 8], [
    [1, 0, 1, 0, 0, -1, 0, 0], [-1, 0, -1, 0, 1, 1, 0, 1],
    [0, 0, 0, 0, 0, 1, 1, 0], [0, 1, 1, 1, -1, 0, 0, 0],
    [-1, -1, -1, 0, 1, 1, 1, 1], [0, 0, 0, -1, 1, 0, 0, 0],
    [0, -1, -1, -1, 1, 1, 1, 1]]),
  (24862, [1, 2, 3, 4, 5, 6, 8], [
    [0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 1, 0, 1],
    [0, 0, 0, 0, 1, 0, 0, -1], [-1, 1, 1, 0, -1, 1, 1, 1],
    [1, -1, 0, 1, 1, -1, -1, -1], [1, 0, -1, 1, 1, -1, -1, -1],
    [2, -1, -1, 1, 1, -1, -1, -1]]),
  (41246, [1, 2, 3, 4, 5, 6, 8], [
    [0, 0, 0, 0, 1, -1, 0, 0], [0, 0, 0, 0, 0, 1, 0, 1],
    [0, 0, 0, 0, 0, 1, 1, 0], [-1, 1, 1, 0, 0, 0, 0, 0],
    [1, -1, 0, 1, -1, 1, 1, 1], [1, 0, -1, 1, 0, 0, 0, 0],
    [2, -1, -1, 1, -1, 1, 1, 1]]),
  (10646, [1, 2, 3, 4, 5, 6, 7], [
    [0, 0, 0, 0, 0, 0, 1, -1], [0, 0, 0, 0, 0, 1, 0, 1],
    [0, 0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0, 1],
    [0, 0, 1, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, -1],
    [1, 0, 0, 0, 0, 0, 0, -1]]),
  (35222, [1, 2, 3, 4, 5, 7, 8], [
    [1, -1, 0, 0, 0, 0, 1, 0], [-1, 1, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0, 1],
    [-1, 1, 1, 0, 0, 0, 0, 0], [0, 1, 1, -1, 1, -1, -1, 0],
    [0, 1, 1, -1, 1, -1, -1, 1]])]

private def certU (jList : List ℕ) : List ℕ :=
  ((List.range 15).map (· + 1)).filter (fun x ↦ !jList.contains x)

private def certCols (dmask : ℕ) : List ℕ :=
  ((List.range 15).map (· + 1)).filter (fun x ↦ (dmask &&& (1 <<< x)) == 0)

private def checkCert (c : ℕ × List ℕ × List (List ℤ)) : Bool :=
  let (dmask, jList, cMat) := c
  let uList := certU jList
  let cols := certCols dmask
  jList.all (fun j ↦ 1 ≤ j ∧ j ≤ 15) &&
  jList.Nodup &&
  (uList.length == cols.length) &&
  (cMat.length == jList.length) &&
  ((jList.zip cMat).all fun (j, row) ↦
    (row.length == uList.length) &&
    cols.all fun col ↦
      ((uList.zip row).foldl (fun acc (u, coeff) ↦
        acc + coeff * (bitDot4 u col : ℤ)) 0 == (bitDot4 j col : ℤ)))

private lemma all_certs_valid : rank4Certs.all checkCert = true := by
  decide

private lemma masks3_cover :
    (List.range 16).all (fun k ↦
      let m := maskFromBits 22 extraBits3 k
      let pc := popcount16 m
      (!(pc == 5 || pc == 6 || pc == 7)) ||
        s4Perms.any (fun p ↦ rank4Certs.any (fun c ↦ permMask p m == c.1))) = true := by
  decide

private def witnessChunks4 : List ℕ := [
  0x197000930cc6a000920c8690448709c620011034188040480200303d0731d8201c4200800,
  0x13400000001f2000b20bd270000000253000573cdaa001d2346470484939da2,
  0x780000000077000b30c0680000000198000580580c0011434d8a04c4a0a023,
  0x130000000000000000001b80000000273001b73c1a8,
  0x17400000002320008f1c96700000002930015305e0a0011164a871494702602,
  0x131000000000000000002b4000000024f002126caa7, 0x1730000000000000000021b0000000294001540de2a,
  0x2b3, 0xb800000000b7000901cca800000001d8000560604c00113351ca14c8802883,
  0x133000000000000000001bb0000000254000973d1ea, 0x760000000000000000001d000000019b000980e06c,
  0x1f8, 0x1700000000000000000021800000002d30015085e08, 0x2f3, 0x238, 0x0,
  0x7b0000000257000940d12a0000000196001183618c001d364e480510a32a43,
  0x1f3000000000000000002780000000250002776ce68, 0x138000000000000000000dd00000002580005b3e1ac,
  0x1b6, 0x233000000000000000002d8000000029000213b5ec8, 0x2b0, 0x2f8, 0x0,
  0x1780000000000000000011d00000002980015806e0c, 0x2b8, 0x13d, 0x0, 0x216, 0x0, 0x0, 0x0,
  0x7c000000007a000950d46b0000000199000590640d001153558b0544b02c04,
  0x135000000000000000001bc00000002550005a3d5ab, 0x790000000000000000001e000000019c0005c0e42d,
  0x1b9, 0x1750000000000000000021c00000002950015506a0b, 0x2b5, 0x23c, 0x0,
  0xb90000000000000000005e00000001dc000990708d, 0x1fc, 0x7e, 0x0, 0x219, 0x0, 0x0, 0x0,
  0x13c0000000000000000019e00000002590011c3724d, 0x279, 0x1be, 0x0, 0x2d9, 0x0, 0x0, 0x0,
  0x21e, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def checkChunk4 (k w : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 =>
    let m := maskFromBits 278 extraBits4 k
    let pc := popcount16 m
    let ok := if !(pc == 5 || pc == 6 || pc == 7) then true
      else
        let code := w &&& 1023
        match s4Perms[code / 32]?, rank4Certs[code % 32]? with
        | some p, some c => permMask p m == c.1
        | _, _ => false
    ok && checkChunk4 (k + 1) (w >>> 10) i

private def checkChunks4 (k : ℕ) : List ℕ → Bool
  | [] => true
  | w :: ws => checkChunk4 k w 32 && checkChunks4 (k + 32) ws

private lemma checkChunk4_sound (k w i : ℕ) (h : checkChunk4 k w i = true) :
    ∀ k', k ≤ k' → k' < k + i →
      let m := maskFromBits 278 extraBits4 k'
      let pc := popcount16 m
      ((!(pc == 5 || pc == 6 || pc == 7)) ||
        s4Perms.any (fun p ↦ rank4Certs.any (fun c ↦ permMask p m == c.1))) = true := by
  induction i generalizing k w with
  | zero => intro k' hk1 hk2; omega
  | succ i ih =>
    simp only [checkChunk4, Bool.and_eq_true] at h
    rcases h with ⟨hok, hrest⟩
    intro k' hk1 hk2
    by_cases hk' : k' = k
    · subst hk'
      dsimp only
      by_cases hpc : (!(popcount16 (maskFromBits 278 extraBits4 k') == 5 ||
          popcount16 (maskFromBits 278 extraBits4 k') == 6 ||
          popcount16 (maskFromBits 278 extraBits4 k') == 7)) = true
      · simp [hpc]
      · have hpc_f : (!(popcount16 (maskFromBits 278 extraBits4 k') == 5 ||
            popcount16 (maskFromBits 278 extraBits4 k') == 6 ||
            popcount16 (maskFromBits 278 extraBits4 k') == 7)) = false :=
          Bool.eq_false_iff.mpr hpc
        rw [hpc_f, Bool.false_or]
        simp only [hpc_f, Bool.false_eq_true, ↓reduceIte] at hok
        cases hp : s4Perms[(w &&& 1023) / 32]? with
        | none => simp [hp] at hok
        | some p =>
          cases hc : rank4Certs[(w &&& 1023) % 32]? with
          | none => simp [hp, hc] at hok
          | some c =>
            simp only [hp, hc] at hok
            obtain ⟨hpi, hp_eq⟩ := List.getElem?_eq_some_iff.mp hp
            obtain ⟨hci, hc_eq⟩ := List.getElem?_eq_some_iff.mp hc
            have hp_mem : p ∈ s4Perms := hp_eq ▸ List.getElem_mem hpi
            have hc_mem : c ∈ rank4Certs := hc_eq ▸ List.getElem_mem hci
            rw [List.any_eq_true]
            exact ⟨p, hp_mem, List.any_eq_true.mpr ⟨c, hc_mem, hok⟩⟩
    · exact ih (k + 1) (w >>> 10) hrest k' (by omega) (by omega)

private lemma checkChunks4_sound (k : ℕ) (ws : List ℕ) (h : checkChunks4 k ws = true) :
    ∀ k', k ≤ k' → k' < k + 32 * ws.length →
      let m := maskFromBits 278 extraBits4 k'
      let pc := popcount16 m
      ((!(pc == 5 || pc == 6 || pc == 7)) ||
        s4Perms.any (fun p ↦ rank4Certs.any (fun c ↦ permMask p m == c.1))) = true := by
  induction ws generalizing k with
  | nil => intro k' hk1 hk2; simp at hk2; omega
  | cons w ws ih =>
    simp only [checkChunks4, Bool.and_eq_true, List.length_cons] at h ⊢
    rcases h with ⟨hw, hws⟩
    intro k' hk1 hk2
    by_cases hk' : k' < k + 32
    · exact checkChunk4_sound k w 32 hw k' hk1 hk'
    · exact ih (k + 32) hws k' (by omega) (by omega)

private lemma witnessChunks4_len : witnessChunks4.length = 64 := rfl

private lemma masks4_cover : ∀ k < 2048,
    let m := maskFromBits 278 extraBits4 k
    let pc := popcount16 m
    ((!(pc == 5 || pc == 6 || pc == 7)) ||
      s4Perms.any (fun p ↦ rank4Certs.any (fun c ↦ permMask p m == c.1))) = true := by
  have h : checkChunks4 0 witnessChunks4 = true := by decide
  intro k hk
  exact checkChunks4_sound 0 witnessChunks4 h k (Nat.zero_le k)
    (by rw [witnessChunks4_len]; omega)

/-! ### 2. Bit-Packing Bridge to `Fin 4 → ZMod 2` and `S₄`-Orbit Reduction -/

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma exists_qubitBasis_subBinary_row (P : PauliZCircuit n N) {v : Fin N → ZMod 2}
    (hv : v ∈ P.rowSpace) :
    ∃ x : QubitBasis n,
      (fun j : Fin N ↦ ((((binaryTupleMatrix n * P.archMatrix) x j).val : ℕ) : ℤ)) =
        zmod2Lift v := by
  obtain ⟨u, hu⟩ := (P.mem_rowSpace_iff v).mp hv
  let x : QubitBasis n := fun m ↦ decide (u m = 1)
  refine ⟨x, ?_⟩
  funext j
  rw [← hu, zmod2Lift_apply]
  congr 2
  simp only [Matrix.mul_apply, binaryTupleMatrix_apply, Matrix.vecMul, dotProduct, x]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hdec : ∀ z : ZMod 2, (if decide (z = 1) = true then (1 : ZMod 2) else 0) = z := by decide
  rw [hdec (u m)]

private lemma exists_rows_of_rowSpace (P : PauliZCircuit n N) {w : Fin N → Fin N → ZMod 2}
    (hw : ∀ i, w i ∈ P.rowSpace) :
    ∃ rows : Fin N → QubitBasis n, ∀ i, P.subBinary rows i = zmod2Lift (w i) := by
  choose f hf using fun i ↦ P.exists_qubitBasis_subBinary_row (hw i)
  refine ⟨f, fun i ↦ ?_⟩
  funext j
  rw [subBinary_apply]
  exact congrFun (hf i) j

private lemma exists_col_encoding (P : PauliZCircuit n N) :
    ∃ (eV : (Fin P.rowSpaceRank → ZMod 2) ≃ₗ[ZMod 2] P.rowSpace)
      (col : Fin N → (Fin P.rowSpaceRank → ZMod 2)),
      (∀ j : Fin N, col j ≠ 0) ∧
      Function.Injective col ∧
      (∀ x : Fin P.rowSpaceRank → ZMod 2, ∀ j : Fin N, (eV x).1 j = dotProduct x (col j)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let r := P.rowSpaceRank
  have hfin : Module.finrank (ZMod 2) P.rowSpace = r := P.rowSpaceRank_eq_finrank.symm
  let b0 := Module.finBasis (ZMod 2) P.rowSpace
  let er : Fin r ≃ Fin (Module.finrank (ZMod 2) P.rowSpace) := (Fin.castOrderIso hfin.symm).toEquiv
  let b : Module.Basis (Fin r) (ZMod 2) P.rowSpace := b0.reindex er.symm
  let eV : (Fin r → ZMod 2) ≃ₗ[ZMod 2] P.rowSpace :=
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Fin r)).symm.trans b.repr.symm
  let col : Fin N → (Fin r → ZMod 2) := fun j i ↦ (b i).1 j
  have heV_eval : ∀ x j, (eV x).1 j = dotProduct x (col j) := by
    intro x j
    have hx : eV x = ∑ i : Fin r, x i • b i := by
      simp [eV, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_fintype, Finsupp.linearEquivFunOnFinite]
    rw [hx]
    simp [col, dotProduct]
  have hrow_in_span : ∀ m : Fin n, ∃ x : Fin r → ZMod 2, (eV x).1 = P.archMatrix.row m := by
    intro m
    have hm : P.archMatrix.row m ∈ P.rowSpace := by
      rw [P.rowSpace_eq_span_rows]
      exact Submodule.subset_span ⟨m, rfl⟩
    refine ⟨eV.symm ⟨P.archMatrix.row m, hm⟩, ?_⟩
    simp
  have hcol_ne : ∀ j : Fin N, col j ≠ 0 := by
    intro j h0
    obtain ⟨m, hm⟩ := P.nonempty j
    obtain ⟨x, hx⟩ := hrow_in_span m
    have hj := congrFun hx j
    rw [heV_eval, h0, dotProduct_zero] at hj
    simp [Matrix.row_apply, P.archMatrix_apply, hm] at hj
  have hcol_inj : Function.Injective col := by
    intro j₁ j₂ h12
    have hq : P.qubits j₁ = P.qubits j₂ := by
      ext m
      obtain ⟨x, hx⟩ := hrow_in_span m
      have h1 := congrFun hx j₁
      have h2 := congrFun hx j₂
      rw [heV_eval, h12] at h1
      rw [heV_eval] at h2
      have heq : P.archMatrix.row m j₁ = P.archMatrix.row m j₂ := h1.symm.trans h2
      simp only [Matrix.row_apply, P.archMatrix_apply] at heq
      by_cases hm1 : m ∈ P.qubits j₁ <;> by_cases hm2 : m ∈ P.qubits j₂
      · exact iff_of_true hm1 hm2
      · simp [hm1, hm2] at heq
      · simp [hm1, hm2] at heq
      · exact iff_of_false hm1 hm2
    exact P.injective hq
  exact ⟨eV, col, hcol_ne, hcol_inj, heV_eval⟩

private def encode4 (v : Fin 4 → ZMod 2) : ℕ :=
  (v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val

private def decode4 (x : ℕ) : Fin 4 → ZMod 2 :=
  fun i ↦ (((x >>> i.1) % 2 : ℕ) : ZMod 2)

private lemma encode4_lt (v : Fin 4 → ZMod 2) : encode4 v < 16 := by
  have h0 : (v 0).val < 2 := ZMod.val_lt _
  have h1 : (v 1).val < 2 := ZMod.val_lt _
  have h2 : (v 2).val < 2 := ZMod.val_lt _
  have h3 : (v 3).val < 2 := ZMod.val_lt _
  unfold encode4; omega

private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := by decide

private lemma encode4_eq_zero_iff (v : Fin 4 → ZMod 2) : encode4 v = 0 ↔ v = 0 := by
  have h0 : (v 0).val < 2 := ZMod.val_lt _
  have h1 : (v 1).val < 2 := ZMod.val_lt _
  have h2 : (v 2).val < 2 := ZMod.val_lt _
  have h3 : (v 3).val < 2 := ZMod.val_lt _
  have hzv : ∀ z : ZMod 2, z.val = 0 → z = 0 := by decide
  constructor
  · intro h
    unfold encode4 at h
    have hv0 : (v 0).val = 0 := by omega
    have hv1 : (v 1).val = 0 := by omega
    have hv2 : (v 2).val = 0 := by omega
    have hv3 : (v 3).val = 0 := by omega
    ext i
    fin_cases i
    · exact hzv _ hv0
    · exact hzv _ hv1
    · exact hzv _ hv2
    · exact hzv _ hv3
  · rintro rfl
    decide

private lemma decode4_encode4 (v : Fin 4 → ZMod 2) : decode4 (encode4 v) = v := by
  have hbase : ∀ a b c d : ZMod 2,
      decode4 (a.val + 2 * b.val + 4 * c.val + 8 * d.val) = ![a, b, c, d] := by
    intro a b c d
    rcases zmod2_cases a with rfl | rfl <;>
      rcases zmod2_cases b with rfl | rfl <;>
      rcases zmod2_cases c with rfl | rfl <;>
      rcases zmod2_cases d with rfl | rfl <;>
      decide
  have hv : v = ![v 0, v 1, v 2, v 3] := by
    ext j; fin_cases j <;> rfl
  conv_rhs => rw [hv]
  exact hbase (v 0) (v 1) (v 2) (v 3)

private lemma encode4_injective : Function.Injective encode4 := fun v₁ v₂ h ↦ by
  have := congrArg decode4 h
  simpa only [decode4_encode4] using this

private lemma encode4_decode4 (x : Fin 16) : encode4 (decode4 x.1) = x.1 := by
  fin_cases x <;> decide

private lemma bitDot4_eq_dotProduct_val (x y : Fin 16) :
    (bitDot4 x.1 y.1 : ℤ) = ((dotProduct (decode4 x.1) (decode4 y.1)).val : ℤ) := by
  fin_cases x <;> fin_cases y <;> decide

private lemma permBit_eq_encode4 (p : Perm4) (hp : Function.Injective (perm4Fun p))
    (v : Fin 4 → ZMod 2) :
    let pe : Equiv.Perm (Fin 4) := Equiv.ofBijective (perm4Fun p)
      ((Fintype.bijective_iff_injective_and_card (perm4Fun p)).mpr ⟨hp, rfl⟩)
    permBit p (encode4 v) = encode4 (fun j ↦ v (pe.symm j)) := by
  intro pe
  let L : (Fin 4 → ZMod 2) → ℕ := fun w ↦
    (w 0).val * (1 <<< (perm4Fun p 0).1) + (w 1).val * (1 <<< (perm4Fun p 1).1) +
    (w 2).val * (1 <<< (perm4Fun p 2).1) + (w 3).val * (1 <<< (perm4Fun p 3).1)
  have ht0 : ∀ a b c d : ZMod 2,
      ((a.val + 2 * b.val + 4 * c.val + 8 * d.val) &&& 1 ≠ 0) ↔ a = 1 := by decide
  have ht1 : ∀ a b c d : ZMod 2,
      ((a.val + 2 * b.val + 4 * c.val + 8 * d.val) &&& 2 ≠ 0) ↔ b = 1 := by decide
  have ht2 : ∀ a b c d : ZMod 2,
      ((a.val + 2 * b.val + 4 * c.val + 8 * d.val) &&& 4 ≠ 0) ↔ c = 1 := by decide
  have ht3 : ∀ a b c d : ZMod 2,
      ((a.val + 2 * b.val + 4 * c.val + 8 * d.val) &&& 8 ≠ 0) ↔ d = 1 := by decide
  have h1 : permBit p (encode4 v) = L v := by
    unfold permBit encode4
    rw [if_congr (ht0 (v 0) (v 1) (v 2) (v 3)) rfl rfl,
        if_congr (ht1 (v 0) (v 1) (v 2) (v 3)) rfl rfl,
        if_congr (ht2 (v 0) (v 1) (v 2) (v 3)) rfl rfl,
        if_congr (ht3 (v 0) (v 1) (v 2) (v 3)) rfl rfl]
    dsimp only [L]
    rcases zmod2_cases (v 0) with h0 | h0 <;>
      rcases zmod2_cases (v 1) with h1' | h1' <;>
      rcases zmod2_cases (v 2) with h2 | h2 <;>
      rcases zmod2_cases (v 3) with h3 | h3 <;>
      simp [h0, h1', h2, h3, zmod2_val_one]
  have h2 : encode4 (fun j ↦ v (pe.symm j)) =
      ∑ j : Fin 4, (v (pe.symm j)).val * (1 <<< j.1) := by
    simp [encode4, Fin.sum_univ_four, mul_comm]
  have h3 : (∑ j : Fin 4, (v (pe.symm j)).val * (1 <<< j.1)) =
      ∑ i : Fin 4, (v i).val * (1 <<< (pe i).1) := by
    refine Fintype.sum_equiv pe.symm
      (fun j ↦ (v (pe.symm j)).val * (1 <<< j.1))
      (fun i ↦ (v i).val * (1 <<< (pe i).1)) fun j ↦ ?_
    simp [Equiv.apply_symm_apply]
  have h4 : (∑ i : Fin 4, (v i).val * (1 <<< (pe i).1)) = L v := by
    simp [L, Fin.sum_univ_four, pe]
  rw [h1, h2, h3, h4]

private lemma testBit_foldl_or {α : Type*} (L : List α) (f : α → Bool) (g : α → ℕ)
    (init k : ℕ) :
    (L.foldl (fun acc x ↦ if f x then acc ||| (1 <<< g x) else acc) init).testBit k =
      (init.testBit k || L.any (fun x ↦ f x && (g x == k))) := by
  induction L generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.any_cons]
    by_cases ha : f a = true
    · simp only [ha, ↓reduceIte, Bool.true_and]
      rw [ih (init ||| (1 <<< g a)), Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow]
      have hdec : decide (g a = k) = (g a == k) := by
        by_cases h : g a = k <;> simp [h]
      rw [hdec, Bool.or_assoc]
    · have hf : f a = false := Bool.eq_false_iff.mpr ha
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or]
      exact ih init

private noncomputable def maskOfSet (S : Finset (Fin 16)) : ℕ :=
  (List.finRange 16).foldl (fun acc x ↦ if decide (x ∈ S) then acc ||| (1 <<< x.1) else acc) 0

private lemma testBit_maskOfSet (S : Finset (Fin 16)) (k : ℕ) :
    (maskOfSet S).testBit k =
      ((List.finRange 16).any (fun x ↦ decide (x ∈ S) && (x.1 == k))) := by
  unfold maskOfSet
  rw [testBit_foldl_or (List.finRange 16) (fun x ↦ decide (x ∈ S)) Fin.val 0 k,
    Nat.zero_testBit, Bool.false_or]

private lemma testBit_maskOfSet_lt (S : Finset (Fin 16)) (b : Fin 16) :
    (maskOfSet S).testBit b.1 = decide (b ∈ S) := by
  rw [testBit_maskOfSet]
  by_cases hb : b ∈ S
  · rw [decide_eq_true hb, List.any_eq_true]
    exact ⟨b, List.mem_finRange b, by simp [hb]⟩
  · simp only [hb, decide_false, Bool.eq_false_iff, ne_eq]
    rw [List.any_eq_true]
    rintro ⟨x, _, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact hb (Fin.ext h.2 ▸ h.1)

private lemma testBit_maskOfSet_ge (S : Finset (Fin 16)) {k : ℕ} (hk : 16 ≤ k) :
    (maskOfSet S).testBit k = false := by
  rw [testBit_maskOfSet, Bool.eq_false_iff, ne_eq, List.any_eq_true]
  rintro ⟨x, _, h⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  omega

private lemma permMask_testBit (p : Perm4) (m k : ℕ) :
    (permMask p m).testBit k =
      (List.range 16).any (fun x ↦ ((m &&& (1 <<< x)) != 0) && (permBit p x == k)) := by
  unfold permMask
  rw [testBit_foldl_or (List.range 16) (fun x ↦ (m &&& (1 <<< x)) != 0) (permBit p) 0 k,
    Nat.zero_testBit, Bool.false_or]

private lemma testBit_and_one_shiftLeft (m x : ℕ) :
    ((m &&& (1 <<< x)) != 0) = m.testBit x := by
  by_cases h : m.testBit x = true
  · simp only [h, bne_iff_ne, ne_eq]
    intro h0
    have ht := congrArg (fun n ↦ n.testBit x) h0
    rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self, h] at ht
    simp at ht
  · have hf : m.testBit x = false := Bool.eq_false_iff.mpr h
    rw [hf, Bool.eq_false_iff, ne_eq, bne_iff_ne, not_not]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.zero_testBit, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases hj : x = j
    · subst hj; simp [hf]
    · simp [hj]

private lemma permBit_lt_16 (p : Perm4) (hp : Function.Injective (perm4Fun p))
    {x : ℕ} (hx : x < 16) : permBit p x < 16 := by
  have hx' : encode4 (decode4 x) = x := encode4_decode4 ⟨x, hx⟩
  have hpe := permBit_eq_encode4 p hp (decode4 x)
  rw [hx'] at hpe
  rw [hpe]
  exact encode4_lt _

private lemma permMask_maskOfSet (p : Perm4) (hp : Function.Injective (perm4Fun p))
    (S : Finset (Fin 16)) :
    permMask p (maskOfSet S) =
      maskOfSet (S.image fun x ↦ ⟨permBit p x.1, permBit_lt_16 p hp x.2⟩) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [permMask_testBit]
  by_cases hk : k < 16
  · let bk : Fin 16 := ⟨k, hk⟩
    change _ = (maskOfSet _).testBit bk.1
    rw [testBit_maskOfSet_lt]
    refine Bool.eq_iff_iff.mpr ?_
    rw [List.any_eq_true]
    simp only [List.mem_range, Bool.and_eq_true, beq_iff_eq, testBit_and_one_shiftLeft,
      decide_eq_true_eq, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, hm, hpx⟩
      let bx : Fin 16 := ⟨x, hx⟩
      have hbx : bx ∈ S := by
        have := testBit_maskOfSet_lt S bx
        rw [hm] at this
        simpa using this.symm
      exact ⟨bx, hbx, Fin.ext hpx⟩
    · rintro ⟨bx, hbx, hpx⟩
      refine ⟨bx.1, bx.2, ?_, congrArg Fin.val hpx⟩
      rw [testBit_maskOfSet_lt S bx]
      simp [hbx]
  · have hge : 16 ≤ k := by omega
    rw [testBit_maskOfSet_ge _ hge, Bool.eq_false_iff, ne_eq, List.any_eq_true]
    rintro ⟨x, hx, h⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hlt := permBit_lt_16 p hp (List.mem_range.mp hx)
    omega

private lemma popcount16_maskOfSet (S : Finset (Fin 16)) :
    popcount16 (maskOfSet S) = S.card := by
  have hgen : ∀ (L : List ℕ) (hnd : L.Nodup) (init : ℕ),
      L.foldl (fun acc i ↦ if (maskOfSet S &&& (1 <<< i)) ≠ 0 then acc + 1 else acc) init =
        init + (L.filter fun i ↦ decide ((maskOfSet S &&& (1 <<< i)) ≠ 0)).length := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      intro hnd init
      simp only [List.foldl_cons, List.filter_cons]
      have hnd' := (List.nodup_cons.mp hnd).2
      split_ifs with h1
      · rw [List.length_cons, ih hnd' (init + 1)]; omega
      · have hd := decide_eq_true h1; contradiction
      · have hd := of_decide_eq_true (by assumption); contradiction
      · exact ih hnd' init
  unfold popcount16
  rw [hgen (List.range 16) List.nodup_range 0, Nat.zero_add]
  have hfin : List.range 16 = (List.finRange 16).map Fin.val := by decide
  have hsub : (fun x : Fin 16 ↦ decide ((maskOfSet S &&& (1 <<< x.1)) ≠ 0)) =
      (fun x : Fin 16 ↦ decide (x ∈ S)) := by
    funext x
    have h1 : decide ((maskOfSet S &&& (1 <<< x.1)) ≠ 0) =
        ((maskOfSet S &&& (1 <<< x.1)) != 0) := rfl
    rw [h1, testBit_and_one_shiftLeft, testBit_maskOfSet_lt]
  have hfilt : (List.range 16).filter (fun i ↦ decide ((maskOfSet S &&& (1 <<< i)) ≠ 0)) =
      ((List.finRange 16).filter (fun x ↦ decide (x ∈ S))).map Fin.val := by
    rw [hfin, List.filter_map]
    congr 1
    simp only [Function.comp_def, hsub]
  have hcard : S.card = ((List.finRange 16).filter (fun x ↦ decide (x ∈ S))).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 16).filter _)]
    congr 1
    ext x
    simp
  rw [hfilt, List.length_map, ← hcard]

private lemma foldl_or_lt_two_pow {m : ℕ} (L : List (Fin 16 × Fin m)) (S : Finset (Fin 16))
    (init : ℕ) (hinit : init < 2 ^ m) :
    L.foldl (fun acc x ↦ if decide (x.1 ∈ S) then acc ||| (1 <<< x.2.1) else acc) init < 2 ^ m := by
  induction L generalizing init with
  | nil => exact hinit
  | cons a t ih =>
    simp only [List.foldl_cons]
    split_ifs
    · refine ih _ (Nat.or_lt_two_pow hinit ?_)
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by norm_num) a.2.2
    · exact ih init hinit

private lemma any_zip_lt_16 {L : List ℕ} (hL : ∀ x ∈ L, x < 16) (k j : ℕ) (hj : 16 ≤ j) :
    (L.zip (List.range L.length)).any
      (fun x ↦ ((k &&& (1 <<< x.2)) != 0) && (x.1 == j)) = false := by
  rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
  rintro ⟨⟨b, i⟩, hmem, hb⟩
  have hbL : b ∈ L := (List.of_mem_zip hmem).1
  have hbj : b = j := by simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact hb.2
  have hlt := hL b hbL
  omega

private lemma testBit_22 (b : Fin 16) :
    (22 : ℕ).testBit b.1 = (b == 1 || b == 2 || b == 4) := by
  fin_cases b <;> rfl

private lemma testBit_278 (b : Fin 16) :
    (278 : ℕ).testBit b.1 = (b == 1 || b == 2 || b == 4 || b == 8) := by
  fin_cases b <;> rfl

private lemma maskOfSet_eq_maskFromBits3 (S : Finset (Fin 16))
    (h1 : (1 : Fin 16) ∈ S) (h2 : (2 : Fin 16) ∈ S) (h4 : (4 : Fin 16) ∈ S)
    (hsub : S ⊆ {1, 2, 3, 4, 5, 6, 7}) :
    ∃ k < 16, maskOfSet S = maskFromBits 22 extraBits3 k := by
  let pairs3 : List (Fin 16 × Fin 4) := [(3, 0), (5, 1), (6, 2), (7, 3)]
  let k : ℕ :=
    pairs3.foldl (fun acc x ↦ if decide (x.1 ∈ S) then acc ||| (1 <<< x.2.1) else acc) 0
  have hk_lt : k < 16 := foldl_or_lt_two_pow pairs3 S 0 (by decide)
  have hk_tb : ∀ j : ℕ, k.testBit j =
      pairs3.any (fun x ↦ decide (x.1 ∈ S) && (x.2.1 == j)) := fun j ↦ by
    unfold k
    rw [testBit_foldl_or pairs3 (fun x ↦ decide (x.1 ∈ S)) (fun x ↦ x.2.1) 0 j,
      Nat.zero_testBit, Bool.false_or]
  have hzip : extraBits3.zip (List.range extraBits3.length) =
      [(3, 0), (5, 1), (6, 2), (7, 3)] := by decide
  refine ⟨k, hk_lt, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 16
  · have hb_eq : ∀ b : Fin 16,
        decide (b ∈ S) =
          ((22 : ℕ).testBit b.1 ||
            pairs3.any fun x ↦ k.testBit x.2.1 && (x.1 == b.1)) := by
      have hnot : ∀ x : Fin 16, x ∉ ({1, 2, 3, 4, 5, 6, 7} : Finset (Fin 16)) → x ∉ S :=
        fun x hx hxS ↦ hx (hsub hxS)
      intro b
      rw [testBit_22 b]
      simp only [hk_tb, pairs3]
      fin_cases b <;>
        first
          | (simp; done)
          | (simp [h1]; done)
          | (simp [h2]; done)
          | (simp [h4]; done)
          | (rw [decide_eq_false (hnot _ (by
                simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; norm_num))];
              simp)
    change (maskOfSet S).testBit (⟨j, hj⟩ : Fin 16).1 =
      (maskFromBits 22 extraBits3 k).testBit (⟨j, hj⟩ : Fin 16).1
    rw [testBit_maskOfSet_lt]
    unfold maskFromBits
    rw [testBit_foldl_or _ _ _ 22, hzip]
    simp only [testBit_and_one_shiftLeft]
    exact hb_eq ⟨j, hj⟩
  · have hge : 16 ≤ j := by omega
    rw [testBit_maskOfSet_ge S hge]
    unfold maskFromBits
    rw [testBit_foldl_or _ _ _ 22 j]
    have h22 : (22 : ℕ).testBit j = false := by
      have hlt : 22 < 2 ^ 16 := by decide
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hge))
    rw [h22, Bool.false_or]
    exact (any_zip_lt_16 (by decide) k j hge).symm

private lemma maskOfSet_eq_maskFromBits4 (S : Finset (Fin 16))
    (h0 : (0 : Fin 16) ∉ S) (h1 : (1 : Fin 16) ∈ S) (h2 : (2 : Fin 16) ∈ S)
    (h4 : (4 : Fin 16) ∈ S) (h8 : (8 : Fin 16) ∈ S) :
    ∃ k < 2048, maskOfSet S = maskFromBits 278 extraBits4 k := by
  let pairs : List (Fin 16 × Fin 11) :=
    [(3, 0), (5, 1), (6, 2), (7, 3), (9, 4), (10, 5),
     (11, 6), (12, 7), (13, 8), (14, 9), (15, 10)]
  let k : ℕ := pairs.foldl (fun acc x ↦ if decide (x.1 ∈ S) then acc ||| (1 <<< x.2.1) else acc) 0
  have hk_lt : k < 2048 := foldl_or_lt_two_pow pairs S 0 (by decide)
  have hk_tb : ∀ j : ℕ, k.testBit j =
      pairs.any (fun x ↦ decide (x.1 ∈ S) && (x.2.1 == j)) := fun j ↦ by
    unfold k
    rw [testBit_foldl_or pairs (fun x ↦ decide (x.1 ∈ S)) (fun x ↦ x.2.1) 0 j,
      Nat.zero_testBit, Bool.false_or]
  have hzip : extraBits4.zip (List.range extraBits4.length) =
      [(3, 0), (5, 1), (6, 2), (7, 3), (9, 4), (10, 5),
       (11, 6), (12, 7), (13, 8), (14, 9), (15, 10)] := by decide
  refine ⟨k, hk_lt, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 16
  · have hb_eq : ∀ b : Fin 16,
        decide (b ∈ S) =
          ((278 : ℕ).testBit b.1 ||
            pairs.any fun x ↦ k.testBit x.2.1 && (x.1 == b.1)) := by
      intro b
      rw [testBit_278 b]
      simp only [hk_tb, pairs]
      fin_cases b <;>
        first
          | (simp; done)
          | (simp [h0]; done)
          | (simp [h1]; done)
          | (simp [h2]; done)
          | (simp [h4]; done)
          | simp [h8]
    change (maskOfSet S).testBit (⟨j, hj⟩ : Fin 16).1 =
      (maskFromBits 278 extraBits4 k).testBit (⟨j, hj⟩ : Fin 16).1
    rw [testBit_maskOfSet_lt]
    unfold maskFromBits
    rw [testBit_foldl_or _ _ _ 278, hzip]
    simp only [testBit_and_one_shiftLeft]
    exact hb_eq ⟨j, hj⟩
  · have hge : 16 ≤ j := by omega
    rw [testBit_maskOfSet_ge S hge]
    unfold maskFromBits
    rw [testBit_foldl_or _ _ _ 278 j]
    have h278 : (278 : ℕ).testBit j = false := by
      have hlt : 278 < 2 ^ 16 := by decide
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hge))
    rw [h278, Bool.false_or]
    exact (any_zip_lt_16 (by decide) k j hge).symm

private lemma exists_norm_iso_of_D (D : Finset (Fin 4 → ZMod 2))
    (h0 : (0 : Fin 4 → ZMod 2) ∉ D) (hcard : 5 ≤ D.card ∧ D.card ≤ 7) :
    ∃ (Φ : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2))
      (c : ℕ × List ℕ × List (List ℤ)),
      c ∈ rank4Certs ∧
      ∀ v : Fin 4 → ZMod 2, v ∈ D ↔ c.1.testBit (encode4 (Φ v)) = true := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent (ZMod 2) (D : Set (Fin 4 → ZMod 2))
  have : Finite s := Set.Finite.to_subtype (Set.finite_univ.subset (Set.subset_univ _))
  have : Fintype s := Fintype.ofFinite s
  let sFin : Finset (Fin 4 → ZMod 2) := s.toFinset
  have hs_le4 : sFin.card ≤ 4 := by
    have hle := hs_li.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_fin] at hle
    simpa [sFin] using hle
  have hs_ge3 : 3 ≤ sFin.card := by
    by_contra hlt
    have hle2 : sFin.card ≤ 2 := by omega
    let sp : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) s
    have : Fintype sp := Fintype.ofFinite sp
    have hsp_eq : sp = Submodule.span (ZMod 2) (sFin : Set (Fin 4 → ZMod 2)) := by
      simp [sp, sFin]
    have hfinrank : Module.finrank (ZMod 2) sp ≤ 2 := by
      have h := finrank_span_finset_le_card (R := ZMod 2) sFin
      change Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (sFin : Set (Fin 4 → ZMod 2))) ≤ sFin.card at h
      rw [← hsp_eq] at h
      exact h.trans hle2
    have hcard_sp : Fintype.card sp ≤ 4 := by
      have hcard_eq : Fintype.card sp = 2 ^ Module.finrank (ZMod 2) sp := by
        simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := sp)
      rw [hcard_eq]
      exact Nat.pow_le_pow_right (by norm_num) hfinrank
    have hD_sub : ∀ v ∈ D, v ∈ sp ∧ v ≠ 0 := fun v hv ↦ by
      refine ⟨?_, fun hv0 ↦ h0 (hv0 ▸ hv)⟩
      dsimp only [sp]
      rw [hs_span]
      exact Submodule.subset_span hv
    have : Fintype {x : sp // x.1 ≠ 0} := Fintype.ofFinite _
    have : Fintype {x : sp // x.1 = 0} := Fintype.ofFinite _
    let inj : D → {x : sp // x.1 ≠ 0} := fun v ↦ ⟨⟨v.1, (hD_sub v.1 v.2).1⟩, (hD_sub v.1 v.2).2⟩
    have hinj : Function.Injective inj := fun a b h ↦ by
      exact Subtype.ext (congrArg (fun z : {x : sp // x.1 ≠ 0} ↦ z.1.1) h)
    have hcle := Fintype.card_le_of_injective inj hinj
    have hcard_nz : Fintype.card {x : sp // x.1 ≠ 0} ≤ Fintype.card sp - 1 := by
      have hc := Fintype.card_subtype_compl (fun x : sp ↦ x.1 = 0)
      change Fintype.card {x : sp // x.1 ≠ 0} = Fintype.card sp - Fintype.card {x : sp // x.1 = 0}
        at hc
      have hzero : 1 ≤ Fintype.card {x : sp // x.1 = 0} :=
        Fintype.card_pos_iff.mpr ⟨⟨(0 : sp), rfl⟩⟩
      omega
    have hDc : Fintype.card D = D.card := by convert Fintype.card_coe D
    rw [hDc] at hcle
    omega
  have hs_on : LinearIndepOn (ZMod 2) id s := hs_li.linearIndepOn_id' (by simp)
  let t : Set (Fin 4 → ZMod 2) := hs_on.extend (Set.subset_univ s)
  let bt : Module.Basis t (ZMod 2) (Fin 4 → ZMod 2) := Module.Basis.extend hs_on
  have : Finite t := bt.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 _ _)
  have : Fintype t := Fintype.ofFinite t
  let tFin : Finset (Fin 4 → ZMod 2) := t.toFinset
  have ht_card : tFin.card = 4 := by
    have h := Module.finrank_eq_card_basis bt
    rw [Module.finrank_pi, Fintype.card_fin] at h
    simpa [tFin] using h.symm
  have hst : sFin ⊆ tFin := by
    intro x hx
    simp only [sFin, tFin, Set.mem_toFinset] at hx ⊢
    exact hs_on.subset_extend (Set.subset_univ s) hx
  let d := sFin.card
  have hsdiff_card : (tFin \ sFin).card = 4 - d := by
    rw [Finset.card_sdiff_of_subset hst, ht_card]
  let es : Fin d ≃ sFin := (Fintype.equivFinOfCardEq (by simp [d])).symm
  let erem : Fin (4 - d) ≃ (tFin \ sFin : Finset (Fin 4 → ZMod 2)) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hsdiff_card])).symm
  let g4 : Fin 4 → t := fun i ↦
    if hi : i.1 < d then ⟨(es ⟨i.1, hi⟩).1, by
      have hxt : (es ⟨i.1, hi⟩).1 ∈ tFin := hst (es ⟨i.1, hi⟩).2
      simpa [tFin] using hxt⟩
    else ⟨(erem ⟨i.1 - d, by omega⟩).1, by
      have hx := Finset.mem_sdiff.mp (erem ⟨i.1 - d, by omega⟩).2
      simpa [tFin] using hx.1⟩
  have hg4_inj : Function.Injective g4 := by
    intro i j hij
    by_cases hi : i.1 < d <;> by_cases hj : j.1 < d
    · simp only [g4, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
      have heq := es.injective (Subtype.ext hij)
      exact Fin.ext (congrArg (Fin.val : Fin d → ℕ) heq)
    · exfalso
      simp only [g4, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
      have hmem1 : (es ⟨i.1, hi⟩).1 ∈ sFin := (es ⟨i.1, hi⟩).2
      have hmem2 : (erem ⟨j.1 - d, by omega⟩).1 ∈ tFin \ sFin :=
        (erem ⟨j.1 - d, by omega⟩).2
      exact (Finset.mem_sdiff.mp hmem2).2 (hij ▸ hmem1)
    · exfalso
      simp only [g4, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
      have hmem1 : (erem ⟨i.1 - d, by omega⟩).1 ∈ tFin \ sFin :=
        (erem ⟨i.1 - d, by omega⟩).2
      have hmem2 : (es ⟨j.1, hj⟩).1 ∈ sFin := (es ⟨j.1, hj⟩).2
      exact (Finset.mem_sdiff.mp hmem1).2 (hij.symm ▸ hmem2)
    · simp only [g4, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
      have heq := erem.injective (Subtype.ext hij)
      have hv := congrArg (Fin.val : Fin (4 - d) → ℕ) heq
      dsimp only at hv
      exact Fin.ext (by omega)
  let e4 : Fin 4 ≃ t := Equiv.ofBijective g4
    ((Fintype.bijective_iff_injective_and_card g4).mpr ⟨hg4_inj, by
      have hct : Fintype.card t = tFin.card := by simp [tFin]
      rw [hct, ht_card, Fintype.card_fin]⟩)
  let b : Module.Basis (Fin 4) (ZMod 2) (Fin 4 → ZMod 2) := bt.reindex e4.symm
  let Ψ : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) := b.equivFun
  have hb_val : ∀ i : Fin 4, b i = (g4 i).1 := fun i ↦ by
    simp only [b, Module.Basis.reindex_apply, Equiv.symm_symm]
    rw [Module.Basis.extend_apply_self hs_on (e4 i)]
    rfl
  have hb_mem_D : ∀ i : Fin 4, i.1 < d → b i ∈ D := fun i hi ↦ by
    rw [hb_val]
    simp only [g4, hi, ↓reduceDIte]
    have hmem : (es ⟨i.1, hi⟩).1 ∈ sFin := (es ⟨i.1, hi⟩).2
    rw [Set.mem_toFinset] at hmem
    exact hs_sub hmem
  have hΨ_b : ∀ i : Fin 4, Ψ (b i) = Pi.single i 1 := fun i ↦ by
    ext j
    simp only [Ψ, Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  let encFun : (Fin 4 → ZMod 2) → Fin 16 := fun v ↦ ⟨encode4 (Ψ v), encode4_lt _⟩
  have henc_inj : Function.Injective encFun := fun v₁ v₂ h ↦ by
    exact Ψ.injective (encode4_injective (congrArg Fin.val h))
  let S : Finset (Fin 16) := D.image encFun
  have hS_card : S.card = D.card := Finset.card_image_of_injective D henc_inj
  have h0S : (0 : Fin 16) ∉ S := by
    intro hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨v, hvD, hv0⟩ := hmem
    have he0 : encode4 (Ψ v) = 0 := congrArg Fin.val hv0
    have hΨ0 : Ψ v = 0 := (encode4_eq_zero_iff _).mp he0
    have hvz : v = 0 := Ψ.injective (hΨ0.trans (map_zero Ψ).symm)
    exact h0 (hvz ▸ hvD)
  have h1S : (1 : Fin 16) ∈ S := Finset.mem_image.mpr ⟨b 0, hb_mem_D 0 (by omega), by
    apply Fin.ext; simp [encFun, hΨ_b 0, encode4, zmod2_val_one]⟩
  have h2S : (2 : Fin 16) ∈ S := Finset.mem_image.mpr ⟨b 1, hb_mem_D 1 (by omega), by
    apply Fin.ext; simp [encFun, hΨ_b 1, encode4, zmod2_val_one]⟩
  have h4S : (4 : Fin 16) ∈ S := Finset.mem_image.mpr ⟨b 2, hb_mem_D 2 (by omega), by
    apply Fin.ext; simp [encFun, hΨ_b 2, encode4, zmod2_val_one]⟩
  have hex_pc : ∃ p ∈ s4Perms, ∃ c ∈ rank4Certs, permMask p (maskOfSet S) = c.1 := by
    have hpc : popcount16 (maskOfSet S) = D.card := by
      rw [popcount16_maskOfSet, hS_card]
    have h5 : (!(5 == 5 || 5 == 6 || 5 == 7)) = false := by decide
    have h6 : (!(6 == 5 || 6 == 6 || 6 == 7)) = false := by decide
    have h7 : (!(7 == 5 || 7 == 6 || 7 == 7)) = false := by decide
    by_cases hd3 : d = 3
    · have hS_sub : S ⊆ {1, 2, 3, 4, 5, 6, 7} := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨v, hvD, rfl⟩ := hx
        have hv_sp : v ∈ Submodule.span (ZMod 2) s := by
          rw [hs_span]
          exact Submodule.subset_span hvD
        have hcoord3 : ∀ y ∈ Submodule.span (ZMod 2) s, (Ψ y) 3 = 0 := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem z hz =>
            have hzFin : z ∈ sFin := by simpa [sFin] using hz
            let idx := es.symm ⟨z, hzFin⟩
            have hidx3 : idx.1 < 4 := by omega
            let i4 : Fin 4 := ⟨idx.1, hidx3⟩
            have hbi : b i4 = z := by
              have hi4d : i4.1 < d := idx.2
              rw [hb_val]
              simp only [g4, hi4d, ↓reduceDIte]
              have heq : (⟨i4.1, hi4d⟩ : Fin d) = idx := Fin.ext rfl
              rw [heq]
              exact congrArg Subtype.val (es.apply_symm_apply ⟨z, hzFin⟩)
            rw [← hbi, hΨ_b i4]
            have hne3 : (3 : Fin 4) ≠ i4 := by
              intro h
              have : 3 = idx.1 := congrArg Fin.val h
              omega
            simp [hne3]
          | zero => simp
          | add a b _ _ iha ihb => simp [iha, ihb]
          | smul r a _ iha => simp [iha]
        have h3_0 : (Ψ v) 3 = 0 := hcoord3 v hv_sp
        have hne0 : encode4 (Ψ v) ≠ 0 := fun h ↦ by
          have hv0 : Ψ v = 0 := (encode4_eq_zero_iff _).mp h
          exact h0 ((Ψ.injective (hv0.trans (map_zero Ψ).symm)) ▸ hvD)
        have hlt8 : encode4 (Ψ v) < 8 := by
          unfold encode4
          have hv0 : (Ψ v 0).val < 2 := ZMod.val_lt _
          have hv1 : (Ψ v 1).val < 2 := ZMod.val_lt _
          have hv2 : (Ψ v 2).val < 2 := ZMod.val_lt _
          have hv3 : (Ψ v 3).val = 0 := by rw [h3_0]; rfl
          omega
        have hval : encode4 (Ψ v) = 1 ∨ encode4 (Ψ v) = 2 ∨ encode4 (Ψ v) = 3 ∨
            encode4 (Ψ v) = 4 ∨ encode4 (Ψ v) = 5 ∨ encode4 (Ψ v) = 6 ∨
            encode4 (Ψ v) = 7 := by omega
        rcases hval with h | h | h | h | h | h | h <;> simp [encFun, Fin.ext_iff, h]
      obtain ⟨k, hk, hmask⟩ := maskOfSet_eq_maskFromBits3 S h1S h2S h4S hS_sub
      have hcov := List.all_eq_true.mp masks3_cover k (List.mem_range.mpr hk)
      dsimp only at hcov
      rw [← hmask, hpc] at hcov
      have hcard_cases : D.card = 5 ∨ D.card = 6 ∨ D.card = 7 := by omega
      have h_any : s4Perms.any
          (fun p ↦ rank4Certs.any (fun c ↦ permMask p (maskOfSet S) == c.1)) = true := by
        rcases hcard_cases with h | h | h
        · rw [h, h5, Bool.false_or] at hcov; exact hcov
        · rw [h, h6, Bool.false_or] at hcov; exact hcov
        · rw [h, h7, Bool.false_or] at hcov; exact hcov
      rw [List.any_eq_true] at h_any
      obtain ⟨p, hp, hcert⟩ := h_any
      rw [List.any_eq_true] at hcert
      obtain ⟨c, hc, hcm⟩ := hcert
      exact ⟨p, hp, c, hc, beq_iff_eq.mp hcm⟩
    · have hd4 : d = 4 := by omega
      have h8S : (8 : Fin 16) ∈ S := Finset.mem_image.mpr ⟨b 3, hb_mem_D 3 (by omega), by
        apply Fin.ext; simp [encFun, hΨ_b 3, encode4, zmod2_val_one]⟩
      obtain ⟨k, hk, hmask⟩ := maskOfSet_eq_maskFromBits4 S h0S h1S h2S h4S h8S
      have hcov := masks4_cover k hk
      dsimp only at hcov
      rw [← hmask, hpc] at hcov
      have hcard_cases : D.card = 5 ∨ D.card = 6 ∨ D.card = 7 := by omega
      have h_any : s4Perms.any
          (fun p ↦ rank4Certs.any (fun c ↦ permMask p (maskOfSet S) == c.1)) = true := by
        rcases hcard_cases with h | h | h
        · rw [h, h5, Bool.false_or] at hcov; exact hcov
        · rw [h, h6, Bool.false_or] at hcov; exact hcov
        · rw [h, h7, Bool.false_or] at hcov; exact hcov
      rw [List.any_eq_true] at h_any
      obtain ⟨p, hp, hcert⟩ := h_any
      rw [List.any_eq_true] at hcert
      obtain ⟨c, hc, hcm⟩ := hcert
      exact ⟨p, hp, c, hc, beq_iff_eq.mp hcm⟩
  obtain ⟨p, hp_mem, c, hc_mem, hc_eq⟩ := hex_pc
  have hp_inj : Function.Injective (perm4Fun p) := s4Perms_injective p hp_mem
  let pe : Equiv.Perm (Fin 4) := Equiv.ofBijective (perm4Fun p)
    ((Fintype.bijective_iff_injective_and_card (perm4Fun p)).mpr ⟨hp_inj, rfl⟩)
  let Pperm : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := fun w j ↦ w (pe.symm j)
      invFun := fun w i ↦ w (pe i)
      left_inv := fun w ↦ by funext i; simp
      right_inv := fun w ↦ by funext j; simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let Φ : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) := Ψ.trans Pperm
  refine ⟨Φ, c, hc_mem, fun v ↦ ?_⟩
  have hperm := permMask_maskOfSet p hp_inj S
  rw [hc_eq] at hperm
  let encP : Fin 16 := ⟨encode4 (Φ v), encode4_lt _⟩
  change v ∈ D ↔ c.1.testBit encP.1 = true
  rw [hperm, testBit_maskOfSet_lt]
  simp only [Finset.mem_image, S, decide_eq_true_eq]
  constructor
  · intro hvD
    refine ⟨encFun v, ⟨v, hvD, rfl⟩, Fin.ext (permBit_eq_encode4 p hp_inj (Ψ v))⟩
  · rintro ⟨x, ⟨w, hwD, rfl⟩, hwx⟩
    have hv_eq : encode4 (Φ v) = encode4 (Φ w) := by
      have h1 := congrArg Fin.val hwx
      have h2 := permBit_eq_encode4 p hp_inj (Ψ w)
      exact h1.symm.trans h2
    have hvw : v = w := Φ.injective (encode4_injective hv_eq)
    exact hvw ▸ hwD

/-! ### 3. Duality Pullback and Exact Equality for `r ≤ 4` and `n ≤ 4` -/

private lemma foldl_add_mul_eq_sum {N : ℕ} (us : List ℕ) (cs : List ℤ)
    (hus : us.length = N) (hcs : cs.length = N) (f : ℕ → ℤ) (init : ℤ) :
    (us.zip cs).foldl (fun acc (u, coeff) ↦ acc + coeff * f u) init =
      init + ∑ i : Fin N, cs[i.1] * f us[i.1] := by
  induction N generalizing us cs init with
  | zero =>
    rcases us with _ | ⟨_, _⟩
    · rcases cs with _ | ⟨_, _⟩ <;> simp at hcs ⊢
    · simp at hus
  | succ N ih =>
    rcases us with _ | ⟨u, us⟩; · simp at hus
    rcases cs with _ | ⟨c, cs⟩; · simp at hcs
    simp only [List.zip_cons_cons, List.foldl_cons, Fin.sum_univ_succ,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [ih us cs (by simpa using hus) (by simpa using hcs) (init + c * f u)]
    ring

/-- **Lemma 1 (`lem_minor`, exact equality for `rowSpaceRank ≤ 4`)**:
every Pauli-`Z` circuit with `P.rowSpaceRank ≤ 4` unconditionally admits `N` rows of
`(U A)_{mod 2}` generating `P.halfLattice` over `ℤ`, giving
`V_U = 2^N * |det((U A)_{mod 2}^*)| = |det(Ω'')|`. -/
theorem exists_bordered_hadamard_minor_eq_of_rank_le_four (P : PauliZCircuit n N)
    (hr : P.rowSpaceRank ≤ 4) :
    ∃ rows : Fin N → QubitBasis n,
      AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary rows i) = P.halfLattice ∧
      P.toCommCircuit.latticeVolume = 2 ^ N * (P.subBinary rows).det.natAbs ∧
      P.toCommCircuit.latticeVolume = (P.borderedHadamardSubmatrix rows).det.natAbs := by
  by_cases hr3 : P.rowSpaceRank ≤ 3
  · exact P.exists_bordered_hadamard_minor_eq_of_rank_le_three hr3
  · have hr4 : P.rowSpaceRank = 4 := by omega
    by_cases hN6 : N ≤ 6
    · exact P.exists_bordered_hadamard_minor_eq_of_le_six hN6
    · by_cases hN7 : N = 7
      · exact P.exists_bordered_hadamard_minor_eq_of_codim_le_three (by omega)
      · by_cases hN11 : 11 ≤ N
        · exact P.exists_bordered_hadamard_minor_eq_of_compl_le_four (by rw [hr4]; omega)
        · have hN_mid : 8 ≤ N ∧ N ≤ 10 := by omega
          obtain ⟨eV, col, hcol_ne, hcol_inj, heV_eval⟩ := P.exists_col_encoding
          let he_r : Fin P.rowSpaceRank ≃ Fin 4 := finCongr hr4
          let col4 : Fin N → (Fin 4 → ZMod 2) := fun j i ↦ col j (he_r.symm i)
          let reindex4 : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin P.rowSpaceRank → ZMod 2) :=
            { toFun := fun x k ↦ x (he_r k)
              invFun := fun y i ↦ y (he_r.symm i)
              left_inv := fun x ↦ by funext i; simp
              right_inv := fun y ↦ by funext k; simp
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          let eV4 : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] P.rowSpace := reindex4.trans eV
          have heV4_eval : ∀ x : Fin 4 → ZMod 2, ∀ j : Fin N,
              (eV4 x).1 j = dotProduct x (col4 j) := by
            intro x j
            change (eV (fun k ↦ x (he_r k))).1 j = dotProduct x (col4 j)
            rw [heV_eval]
            exact Fintype.sum_equiv he_r (fun k ↦ x (he_r k) * col j k)
              (fun i ↦ x i * col4 j i) (fun k ↦ by simp [col4])
          have hcol4_ne : ∀ j, col4 j ≠ 0 := fun j h0 ↦ hcol_ne j (by
            funext k; have := congrFun h0 (he_r k); simpa [col4] using this)
          have hcol4_inj : Function.Injective col4 := fun j₁ j₂ h ↦ hcol_inj (by
            funext k; have := congrFun h (he_r k); simpa [col4] using this)
          let used : Finset (Fin 4 → ZMod 2) := insert 0 (Finset.univ.image col4)
          have hused_card : used.card = N + 1 := by
            rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
              intro j h0
              exact hcol4_ne j h0),
              Finset.card_image_of_injective _ hcol4_inj, Finset.card_univ, Fintype.card_fin]
          let D : Finset (Fin 4 → ZMod 2) := usedᶜ
          have hD_0 : (0 : Fin 4 → ZMod 2) ∉ D := by simp [D, used]
          have hD_card : D.card = 15 - N := by
            rw [Finset.card_compl, Fintype.card_fun, Fintype.card_fin, ZMod.card, hused_card]
            omega
          have hD_bounds : 5 ≤ D.card ∧ D.card ≤ 7 := by omega
          obtain ⟨Φ, c, hc_mem, hc_iff⟩ := exists_norm_iso_of_D D hD_0 hD_bounds
          let dmask := c.1
          let jList := c.2.1
          let cMat := c.2.2
          let uList := certU jList
          let cols := certCols dmask
          have hcert_ok : checkCert c = true := List.all_eq_true.mp all_certs_valid c hc_mem
          simp only [checkCert, Bool.and_eq_true, beq_iff_eq] at hcert_ok
          rcases hcert_ok with ⟨⟨⟨⟨hj_bounds, hj_nodup⟩, hlen_eq⟩, hcmat_len⟩, hrows_ok⟩
          let phiCol : Fin N → ℕ := fun j ↦ encode4 (Φ (col4 j))
          have hphiCol_inj : Function.Injective phiCol := fun j₁ j₂ h ↦
            hcol4_inj (Φ.injective (encode4_injective h))
          have hphiCol_mem : ∀ j : Fin N, phiCol j ∈ cols := fun j ↦ by
            have hne0 : phiCol j ≠ 0 := fun h0 ↦ by
              have hz : Φ (col4 j) = 0 := (encode4_eq_zero_iff _).mp h0
              exact hcol4_ne j (Φ.injective (hz.trans (map_zero Φ).symm))
            have hlt16 : phiCol j < 16 := encode4_lt _
            have hmem_range : phiCol j ∈ (List.range 15).map (· + 1) := by
              rw [List.mem_map]
              refine ⟨phiCol j - 1, List.mem_range.mpr (by omega), by omega⟩
            have hnotD : col4 j ∉ D := by simp [D, used]
            have htb_false : dmask.testBit (phiCol j) = false := by
              by_contra ht
              have ht' : dmask.testBit (phiCol j) = true := Bool.eq_true_of_not_eq_false ht
              exact hnotD ((hc_iff (col4 j)).mpr ht')
            have hmask0 : (dmask &&& (1 <<< phiCol j)) == 0 := by
              rw [beq_iff_eq, ← not_ne_iff]
              have htb := testBit_and_one_shiftLeft dmask (phiCol j)
              rw [htb_false] at htb
              simpa [bne_iff_ne] using htb
            exact List.mem_filter.mpr ⟨hmem_range, hmask0⟩
          have hcols_sub : ∀ x ∈ cols, x ∈ Finset.univ.image phiCol := fun x hx ↦ by
            have hx' := List.mem_filter.mp hx
            obtain ⟨hx_rng, hx_mask⟩ := hx'
            obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx_rng
            have hm15 : m < 15 := List.mem_range.mp hm
            have htb_false : dmask.testBit (m + 1) = false := by
              have htb := testBit_and_one_shiftLeft dmask (m + 1)
              have h0 : (dmask &&& (1 <<< (m + 1)) != 0) = false := by
                simpa [bne_iff_ne] using beq_iff_eq.mp hx_mask
              rw [h0] at htb
              exact htb.symm
            let v : Fin 4 → ZMod 2 := Φ.symm (decode4 (m + 1))
            have hv_enc : encode4 (Φ v) = m + 1 := by
              have hd : Φ v = decode4 (m + 1) := Φ.apply_symm_apply _
              rw [hd]
              exact encode4_decode4 ⟨m + 1, by omega⟩
            have hv_notD : v ∉ D := by
              intro hvD
              have htb := (hc_iff v).mp hvD
              rw [hv_enc, htb_false] at htb
              contradiction
            have hv_ne0 : v ≠ 0 := fun h0 ↦ by
              have hz : encode4 (Φ v) = 0 := by rw [h0, map_zero, encode4_eq_zero_iff]
              omega
            have hv_used : v ∈ used := by
              simpa [D] using hv_notD
            rcases Finset.mem_insert.mp hv_used with h0 | himg
            · exact absurd h0 hv_ne0
            · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp himg
              exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j,
                by dsimp only [phiCol]; rw [hj, hv_enc]⟩
          have hcols_nodup : cols.Nodup :=
            List.Nodup.filter _ (List.Nodup.map (fun a b h ↦ by omega) List.nodup_range)
          have hcols_toFinset : cols.toFinset = Finset.univ.image phiCol := by
            ext x
            rw [List.mem_toFinset]
            constructor
            · exact hcols_sub x
            · intro hx
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
              exact hphiCol_mem j
          have hcols_len : cols.length = N := by
            rw [← List.toFinset_card_of_nodup hcols_nodup, hcols_toFinset,
              Finset.card_image_of_injective _ hphiCol_inj, Finset.card_univ, Fintype.card_fin]
          have hu_len : uList.length = N := hlen_eq.trans hcols_len
          let adjΦ : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) :=
            fun u j ↦ dotProduct u (Φ (Pi.single j 1))
          have hadjΦ : ∀ u y : Fin 4 → ZMod 2, dotProduct (adjΦ u) y = dotProduct u (Φ y) := by
            intro u y
            have hy : y = ∑ j : Fin 4, y j • Pi.single j (1 : ZMod 2) := by
              ext k; simp [Pi.single_apply]
            calc dotProduct (adjΦ u) y
                = ∑ j : Fin 4, dotProduct u (Φ (Pi.single j 1)) * y j := rfl
              _ = ∑ j : Fin 4, dotProduct u (y j • Φ (Pi.single j 1)) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun k _ ↦ by ring
              _ = dotProduct u (∑ j : Fin 4, y j • Φ (Pi.single j 1)) := by
                  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
                  exact Finset.sum_comm
              _ = dotProduct u (Φ (∑ j : Fin 4, y j • Pi.single j 1)) := by
                  rw [map_sum]; simp_rw [map_smul]
              _ = dotProduct u (Φ y) := by rw [← hy]
          let invAdjΦ : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) :=
            fun x i ↦ dotProduct x (Φ.symm (Pi.single i 1))
          have hinvAdjΦ : ∀ x y : Fin 4 → ZMod 2,
              dotProduct (invAdjΦ x) (Φ y) = dotProduct x y := by
            intro x y
            have hfy : Φ y = ∑ i : Fin 4, (Φ y) i • Pi.single i (1 : ZMod 2) := by
              ext k; simp [Pi.single_apply]
            have hy : y = ∑ i : Fin 4, (Φ y) i • Φ.symm (Pi.single i 1) := by
              calc y = Φ.symm (Φ y) := (Φ.symm_apply_apply y).symm
                _ = Φ.symm (∑ i : Fin 4, (Φ y) i • Pi.single i 1) := by nth_rw 1 [hfy]
                _ = ∑ i : Fin 4, (Φ y) i • Φ.symm (Pi.single i 1) := by
                    rw [map_sum]; simp_rw [map_smul]
            calc dotProduct (invAdjΦ x) (Φ y)
                = ∑ i : Fin 4, dotProduct x (Φ.symm (Pi.single i 1)) * (Φ y) i := rfl
              _ = ∑ i : Fin 4, dotProduct x ((Φ y) i • Φ.symm (Pi.single i 1)) := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun k _ ↦ by ring
              _ = dotProduct x (∑ i : Fin 4, (Φ y) i • Φ.symm (Pi.single i 1)) := by
                  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
                  exact Finset.sum_comm
              _ = dotProduct x y := by rw [← hy]
          let u : Fin N → (Fin 4 → ZMod 2) :=
            fun i ↦ adjΦ (decode4 uList[i.1])
          let w : Fin N → (Fin N → ZMod 2) := fun i ↦ (eV4 (u i)).1
          have hw_mem : ∀ i, w i ∈ P.rowSpace := fun i ↦ (eV4 (u i)).2
          obtain ⟨rows, hrows⟩ := P.exists_rows_of_rowSpace hw_mem
          have hsub_bitDot : ∀ i j : Fin N,
              P.subBinary rows i j = (bitDot4 uList[i.1] (phiCol j) : ℤ) := by
            intro i j
            rw [hrows i, zmod2Lift_apply]; dsimp only [w]; rw [heV4_eval]
            have hu_dot : dotProduct (u i) (col4 j) =
                dotProduct (decode4 uList[i.1]) (decode4 (phiCol j)) := by
              calc dotProduct (u i) (col4 j)
                  = dotProduct (decode4 uList[i.1]) (Φ (col4 j)) := hadjΦ _ _
                _ = dotProduct (decode4 uList[i.1]) (decode4 (phiCol j)) := by
                    dsimp only [phiCol]; rw [decode4_encode4]
            have hu_lt : uList[i.1] < 16 := by
              have hmem := List.getElem_mem (by omega : i.1 < uList.length)
              obtain ⟨m, hm, hm_eq⟩ := List.mem_map.mp (List.mem_filter.mp hmem).1
              have := List.mem_range.mp hm
              omega
            have hphi_lt : phiCol j < 16 := encode4_lt _
            rw [hu_dot]
            exact (bitDot4_eq_dotProduct_val ⟨uList[i.1], hu_lt⟩ ⟨phiCol j, hphi_lt⟩).symm
          let L : AddSubgroup (Fin N → ℤ) :=
            AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary rows i)
          have hL_le : L ≤ P.halfLattice := by
            rw [AddSubgroup.closure_le]
            rintro _ ⟨i, rfl⟩
            exact P.subBinary_row_mem_halfLattice rows i
          have hP_le : P.halfLattice ≤ L := by
            rw [P.halfLattice_eq_closure, AddSubgroup.closure_le]
            rintro _ ⟨v, hv, rfl⟩
            let x : Fin 4 → ZMod 2 := eV4.symm ⟨v, hv⟩
            have hv_eq : v = (eV4 x).1 := by
              change v = (eV4 (eV4.symm ⟨v, hv⟩)).1
              rw [eV4.apply_symm_apply]
            let z : Fin 4 → ZMod 2 := invAdjΦ x
            let k : ℕ := encode4 z
            have hk_lt : k < 16 := encode4_lt z
            have hv_dot : ∀ j : Fin N,
                zmod2Lift v j = (bitDot4 k (phiCol j) : ℤ) := fun j ↦ by
              rw [hv_eq, zmod2Lift_apply, heV4_eval]
              have hz_dot :
                  dotProduct x (col4 j) = dotProduct (decode4 k) (decode4 (phiCol j)) := by
                calc dotProduct x (col4 j)
                    = dotProduct z (Φ (col4 j)) := (hinvAdjΦ x (col4 j)).symm
                  _ = dotProduct (decode4 k) (decode4 (phiCol j)) := by
                      dsimp only [k, phiCol]; simp only [decode4_encode4]
              rw [hz_dot]
              exact (bitDot4_eq_dotProduct_val ⟨k, hk_lt⟩ ⟨phiCol j, encode4_lt _⟩).symm
            by_cases hk0 : k = 0
            · have hz0 : zmod2Lift v = 0 := by
                funext j
                rw [hv_dot j, hk0]
                have hbit0 : ∀ y : ℕ, bitDot4 0 y = 0 := fun y ↦ by simp [bitDot4]
                simp [hbit0]
              rw [hz0]
              exact AddSubgroup.zero_mem L
            · have hk_rng : k ∈ (List.range 15).map (· + 1) := by
                rw [List.mem_map]
                exact ⟨k - 1, List.mem_range.mpr (by omega), by omega⟩
              by_cases hku : k ∈ uList
              · obtain ⟨i, hi, hik⟩ := List.mem_iff_getElem.mp hku
                have hiN : i < N := by omega
                have hrow_eq : zmod2Lift v = P.subBinary rows ⟨i, hiN⟩ := by
                  funext j
                  rw [hv_dot j, ← hik, hsub_bitDot ⟨i, hiN⟩ j]
                rw [hrow_eq]
                exact AddSubgroup.subset_closure ⟨⟨i, hiN⟩, rfl⟩
              · have hkj : k ∈ jList := by
                  by_contra hnotj
                  apply hku
                  refine List.mem_filter.mpr ⟨hk_rng, ?_⟩
                  simp [hnotj]
                obtain ⟨a, ha, hak⟩ := List.mem_iff_getElem.mp hkj
                have ha_c : a < cMat.length := hcmat_len ▸ ha
                have hpair_mem : (jList[a], cMat[a]) ∈ jList.zip cMat := by
                  rw [List.mem_iff_getElem]
                  refine ⟨a, by simp [ha, ha_c], by simp⟩
                have hrow_a := List.all_eq_true.mp hrows_ok (jList[a], cMat[a]) hpair_mem
                simp only [Bool.and_eq_true, beq_iff_eq] at hrow_a
                obtain ⟨hrow_len, hrow_cols⟩ := hrow_a
                have hrow_lenN : cMat[a].length = N := hrow_len.trans hu_len
                have hcomb : zmod2Lift v =
                    ∑ i : Fin N, cMat[a][i.1] • P.subBinary rows i := by
                  funext j
                  have hc_eval := beq_iff_eq.mp
                    (List.all_eq_true.mp hrow_cols (phiCol j) (hphiCol_mem j))
                  have hfold := foldl_add_mul_eq_sum uList cMat[a] hu_len hrow_lenN
                    (fun u0 ↦ (bitDot4 u0 (phiCol j) : ℤ)) 0
                  rw [hfold, zero_add] at hc_eval
                  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                  rw [hv_dot j, ← hak, ← hc_eval]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [hsub_bitDot i j]
                rw [hcomb]
                exact AddSubgroup.sum_mem L fun i _ ↦
                  AddSubgroup.zsmul_mem L (AddSubgroup.subset_closure ⟨i, rfl⟩) _
          have hspan : L = P.halfLattice := le_antisymm hL_le hP_le
          obtain ⟨hV1, hV2⟩ := P.latticeVolume_eq_bordered_hadamard_minor_of_span rows hspan
          exact ⟨rows, hspan, hV1, hV2⟩

/-- **Lemma 1 (`lem_minor`, exact equality for `n ≤ 4` qubits)**:
every Pauli-`Z` circuit on at most `4` qubits unconditionally admits `N` rows of
`(U A)_{mod 2}` generating `P.halfLattice` over `ℤ`, giving
`V_U = 2^N * |det((U A)_{mod 2}^*)| = |det(Ω'')|`. -/
theorem exists_bordered_hadamard_minor_eq_of_qubits_le_four (P : PauliZCircuit n N)
    (hn : n ≤ 4) :
    ∃ rows : Fin N → QubitBasis n,
      AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary rows i) = P.halfLattice ∧
      P.toCommCircuit.latticeVolume = 2 ^ N * (P.subBinary rows).det.natAbs ∧
      P.toCommCircuit.latticeVolume = (P.borderedHadamardSubmatrix rows).det.natAbs :=
  P.exists_bordered_hadamard_minor_eq_of_rank_le_four (P.rowSpaceRank_le_qubits.trans hn)

end PauliZCircuit

end Papers.arxiv_2404_19727

