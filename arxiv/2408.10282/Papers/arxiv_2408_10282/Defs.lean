module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doron Zeilberger, "A combinatorial proof of
   Cramer's Rule", arXiv:2408.10282, https://arxiv.org/abs/2408.10282. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Mahonian.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import TauCeti.GroupTheory.Perm.Inversion

/-!
# Combinatorial Proof of Cramer's Rule: Core Definitions, Weights, and Partition

This module formalizes the foundational definitions, signed permutation weights, weight sums,
marked permutation space, good/bad guy partition, and determinant/Cramer bridges for Doron
Zeilberger's combinatorial proof of Cramer's Rule (`arXiv:2408.10282`).

## Main declarations

* **Permutation weights**:
  `Papers.arxiv_2408_10282.weightZero`, `Papers.arxiv_2408_10282.weightCol`,
  `Papers.arxiv_2408_10282.weight`, `Papers.arxiv_2408_10282.weightZero_def`,
  `Papers.arxiv_2408_10282.weightCol_def`, `Papers.arxiv_2408_10282.weight_zero`,
  `Papers.arxiv_2408_10282.weight_succ`,
  `Papers.arxiv_2408_10282.weightCol_eq_weightZero_updateCol`: the signed permutation weights
  $w_0(\pi)$ and $w_j(\pi)$ over any commutative ring $R$, unified via `Fin.cases` on
  `Fin (n + 1)` and identified with `weightZero` on column-updated matrices.
* **Weight sums and Cramer solution**:
  `Papers.arxiv_2408_10282.detWeightSum`, `Papers.arxiv_2408_10282.colWeightSum`,
  `Papers.arxiv_2408_10282.weightSum`, `Papers.arxiv_2408_10282.cramerSol`,
  `Papers.arxiv_2408_10282.detWeightSum_def`, `Papers.arxiv_2408_10282.colWeightSum_def`,
  `Papers.arxiv_2408_10282.weightSum_def`, `Papers.arxiv_2408_10282.weightSum_zero`,
  `Papers.arxiv_2408_10282.weightSum_succ`, `Papers.arxiv_2408_10282.cramerSol_def`,
  `Papers.arxiv_2408_10282.detWeightSum_eq_det`,
  `Papers.arxiv_2408_10282.colWeightSum_eq_cramer`: the permutation weight sums $X_j = w_j(S_n)$,
  the Cramer ratio $x_j = X_j / X_0$, and exact bridges to `Matrix.det` and `Matrix.cramer`.
* **Marked permutations and good/bad guy partition**:
  `Papers.arxiv_2408_10282.card_markedPerm`, `Papers.arxiv_2408_10282.pairWeight`,
  `Papers.arxiv_2408_10282.pairWeight_def`, `Papers.arxiv_2408_10282.sum_pairWeight_univ`,
  `Papers.arxiv_2408_10282.goodGuys`, `Papers.arxiv_2408_10282.badGuys`,
  `Papers.arxiv_2408_10282.mem_goodGuys`, `Papers.arxiv_2408_10282.mem_badGuys`,
  `Papers.arxiv_2408_10282.disjoint_goodGuys_badGuys`,
  `Papers.arxiv_2408_10282.goodGuys_union_badGuys`, `Papers.arxiv_2408_10282.card_goodGuys`,
  `Papers.arxiv_2408_10282.card_badGuys`,
  `Papers.arxiv_2408_10282.sum_pairWeight_eq_goodGuys_add_badGuys`: the marked permutation space
  $F_n = \mathrm{Fin}\ n \times S_n$ of cardinality $n \cdot n!$, the row-weighted functional
  $W_i([j, \pi]) = a_{i, j} w_j(\pi)$ summing to $\sum_j a_{i, j} X_j$, and the disjoint
  partition $F_n = G_{n, i} \sqcup B_{n, i}$ into $n!$ $i$-good guys and $n \cdot n! - n!$
  $i$-bad guys.

## Source correspondence

* `main.tex` (`arXiv:2408.10282`, Doron Zeilberger, *A combinatorial
  proof of Cramer's Rule*):
  * **Definitions**: permutation weights $w_0(\pi)$ and $w_j(\pi)$ correspond to `weightZero`,
    `weightCol`, and `weight`.
  * **Statement of Cramer's Rule**: total weight sums $X_j = w_j(S_n)$ and solution ratios
    $x_j = X_j / X_0$ correspond to `detWeightSum`, `colWeightSum`, `weightSum`, and `cramerSol`,
    bridged to Mathlib's `Matrix.det` and `Matrix.cramer` via `detWeightSum_eq_det` and
    `colWeightSum_eq_cramer`.
  * **Combinatorial Proof setup**: the marked permutation space $F_n$ (`card_markedPerm`), the
    weight $W_i([j, \pi])$ (`pairWeight`, `sum_pairWeight_univ`), and the partition
    $F_n = G_{n, i} \cup B_{n, i}$ (`goodGuys`, `badGuys`, `disjoint_goodGuys_badGuys`,
    `goodGuys_union_badGuys`, `card_goodGuys`, `card_badGuys`,
    `sum_pairWeight_eq_goodGuys_add_badGuys`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_10282

open PaperLib.Equiv.Perm (invCount)

/-! ### Permutation weights -/

section Weights

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The determinant weight $w_0(\pi) = (-1)^{\mathrm{inv}(\pi)} \prod_{k} A_{\pi(k), k}$ of a
permutation $\pi \in S_n$ with respect to an $n \times n$ matrix $A$. -/
def weightZero (A : Matrix (Fin n) (Fin n) R) (π : Equiv.Perm (Fin n)) : R :=
  (-1 : R) ^ invCount π * ∏ k : Fin n, A (π k) k

/-- Definitional expansion of `weightZero`. -/
theorem weightZero_def (A : Matrix (Fin n) (Fin n) R) (π : Equiv.Perm (Fin n)) :
    weightZero A π = (-1 : R) ^ invCount π * ∏ k : Fin n, A (π k) k := rfl

/-- The column-replaced permutation weight
$w_j(\pi) = (-1)^{\mathrm{inv}(\pi)} b_{\pi(j)} \prod_{k \neq j} A_{\pi(k), k}$ of
$\pi \in S_n$ at column index $j \in \mathrm{Fin}\ n$. -/
def weightCol (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (j : Fin n)
    (π : Equiv.Perm (Fin n)) : R :=
  (-1 : R) ^ invCount π * b (π j) * ∏ k ∈ Finset.univ.erase j, A (π k) k

/-- Definitional expansion of `weightCol`. -/
theorem weightCol_def (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (j : Fin n)
    (π : Equiv.Perm (Fin n)) :
    weightCol A b j π =
      (-1 : R) ^ invCount π * b (π j) * ∏ k ∈ Finset.univ.erase j, A (π k) k := rfl

/-- The unified family of permutation weights $w_j : S_n \to R$ indexed by
$j \in \mathrm{Fin}\ (n + 1)$, dispatching `0` to `weightZero A` and `j.succ` to
`weightCol A b j`. -/
def weight (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) :
    Fin (n + 1) → Equiv.Perm (Fin n) → R :=
  Fin.cases (weightZero A) (weightCol A b)

/-- Evaluating `weight` at index `0` recovers `weightZero`. -/
@[simp, grind =]
theorem weight_zero (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (π : Equiv.Perm (Fin n)) :
    weight A b 0 π = weightZero A π := rfl

/-- Evaluating `weight` at index `j.succ` recovers `weightCol A b j`. -/
@[simp, grind =]
theorem weight_succ (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (j : Fin n)
    (π : Equiv.Perm (Fin n)) :
    weight A b j.succ π = weightCol A b j π := rfl

/-- Replacing column `j` of `A` with `b` turns `weightZero` into `weightCol A b j`. -/
theorem weightCol_eq_weightZero_updateCol (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R)
    (j : Fin n) (π : Equiv.Perm (Fin n)) :
    weightCol A b j π = weightZero (A.updateCol j b) π := by
  rw [weightCol_def, weightZero_def, mul_assoc]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ (A.updateCol j b) (π k) k) (Finset.mem_univ j),
    Matrix.updateCol_self]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  exact (Matrix.updateCol_ne (Finset.mem_erase.mp hk).1).symm

end Weights

/-! ### Weight sums and Cramer solution -/

section WeightSums

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The determinant weight sum $X_0 = \sum_{\pi \in S_n} w_0(\pi)$. -/
def detWeightSum (A : Matrix (Fin n) (Fin n) R) : R :=
  ∑ π : Equiv.Perm (Fin n), weightZero A π

/-- Definitional expansion of `detWeightSum`. -/
theorem detWeightSum_def (A : Matrix (Fin n) (Fin n) R) :
    detWeightSum A = ∑ π : Equiv.Perm (Fin n), weightZero A π := rfl

/-- The $j$-th column-replaced weight sum $X_j = \sum_{\pi \in S_n} w_j(\pi)$ for
$j \in \mathrm{Fin}\ n$. -/
def colWeightSum (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (j : Fin n) : R :=
  ∑ π : Equiv.Perm (Fin n), weightCol A b j π

/-- Definitional expansion of `colWeightSum`. -/
theorem colWeightSum_def (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (j : Fin n) :
    colWeightSum A b j = ∑ π : Equiv.Perm (Fin n), weightCol A b j π := rfl

/-- The unified weight sum $X_j = \sum_{\pi \in S_n} w_j(\pi)$ indexed by
$j \in \mathrm{Fin}\ (n + 1)$. -/
def weightSum (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (j : Fin (n + 1)) : R :=
  ∑ π : Equiv.Perm (Fin n), weight A b j π

/-- Definitional expansion of `weightSum`. -/
theorem weightSum_def (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (j : Fin (n + 1)) :
    weightSum A b j = ∑ π : Equiv.Perm (Fin n), weight A b j π := rfl

/-- Evaluating `weightSum` at `0` yields `detWeightSum A`. -/
@[simp, grind =]
theorem weightSum_zero (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) :
    weightSum A b 0 = detWeightSum A := by
  simp [weightSum_def, detWeightSum_def]

/-- Evaluating `weightSum` at `j.succ` yields `colWeightSum A b j`. -/
@[simp, grind =]
theorem weightSum_succ (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (j : Fin n) :
    weightSum A b j.succ = colWeightSum A b j := by
  simp [weightSum_def, colWeightSum_def]

/-- The Cramer solution candidate $x_j = X_j / X_0$ over a field $F$. -/
def cramerSol {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F)
    (j : Fin n) : F :=
  colWeightSum A b j / detWeightSum A

/-- Definitional expansion of `cramerSol`. -/
theorem cramerSol_def {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F)
    (j : Fin n) :
    cramerSol A b j = colWeightSum A b j / detWeightSum A := rfl

/-- The determinant weight sum `detWeightSum A` equals `A.det`. -/
theorem detWeightSum_eq_det (A : Matrix (Fin n) (Fin n) R) :
    detWeightSum A = A.det := by
  rw [detWeightSum_def, Matrix.det_apply']
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [weightZero_def, TauCeti.sign_eq_neg_one_pow_card_inversion,
    ← PaperLib.Equiv.Perm.invCount_def]
  simp

/-- The column-replaced weight sum `colWeightSum A b j` equals `Matrix.cramer A b j`. -/
theorem colWeightSum_eq_cramer (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (j : Fin n) :
    colWeightSum A b j = Matrix.cramer A b j := by
  rw [Matrix.cramer_apply, ← detWeightSum_eq_det, colWeightSum_def, detWeightSum_def]
  exact Finset.sum_congr rfl fun π _ ↦ weightCol_eq_weightZero_updateCol A b j π

end WeightSums

/-! ### Marked permutations and good/bad guy partition -/

section MarkedPermutations

/-- The marked permutation space $\mathrm{Fin}\ n \times S_n$ has cardinality $n \cdot n!$. -/
theorem card_markedPerm (n : ℕ) :
    Fintype.card (Fin n × Equiv.Perm (Fin n)) = n * n.factorial := by
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The row-weighted functional $W_i([j, \pi]) = A_{i, j} w_j(\pi)$ on marked permutations
$[j, \pi] \in \mathrm{Fin}\ n \times S_n$. -/
def pairWeight (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (i : Fin n)
    (p : Fin n × Equiv.Perm (Fin n)) : R :=
  A i p.1 * weightCol A b p.1 p.2

/-- Definitional expansion of `pairWeight`. -/
theorem pairWeight_def (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (i : Fin n)
    (p : Fin n × Equiv.Perm (Fin n)) :
    pairWeight A b i p = A i p.1 * weightCol A b p.1 p.2 := rfl

/-- Summing `pairWeight A b i` over all marked permutations equals
$\sum_{j} A_{i, j} X_j$. -/
theorem sum_pairWeight_univ (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (i : Fin n) :
    ∑ p : Fin n × Equiv.Perm (Fin n), pairWeight A b i p =
      ∑ j : Fin n, A i j * colWeightSum A b j := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [pairWeight_def, colWeightSum_def, Finset.mul_sum]

/-- The finset $G_{n, i}$ of $i$-good guys, consisting of marked permutations $(j, \pi)$ such that
$\pi(j) = i$. -/
def goodGuys (n : ℕ) (i : Fin n) : Finset (Fin n × Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun p ↦ p.2 p.1 = i

/-- The finset $B_{n, i}$ of $i$-bad guys, consisting of marked permutations $(j, \pi)$ such that
$\pi(j) \neq i$. -/
def badGuys (n : ℕ) (i : Fin n) : Finset (Fin n × Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun p ↦ p.2 p.1 ≠ i

/-- Membership characterization for `goodGuys`. -/
@[simp, grind =]
theorem mem_goodGuys {i : Fin n} {p : Fin n × Equiv.Perm (Fin n)} :
    p ∈ goodGuys n i ↔ p.2 p.1 = i := by
  simp [goodGuys]

/-- Membership characterization for `badGuys`. -/
@[simp, grind =]
theorem mem_badGuys {i : Fin n} {p : Fin n × Equiv.Perm (Fin n)} :
    p ∈ badGuys n i ↔ p.2 p.1 ≠ i := by
  simp [badGuys]

/-- The finsets `goodGuys n i` and `badGuys n i` are disjoint. -/
theorem disjoint_goodGuys_badGuys (i : Fin n) :
    Disjoint (goodGuys n i) (badGuys n i) := by
  rw [Finset.disjoint_left]
  intro p hg hb
  exact mem_badGuys.mp hb (mem_goodGuys.mp hg)

/-- The union of `goodGuys n i` and `badGuys n i` is the entire marked permutation space
`Finset.univ`. -/
theorem goodGuys_union_badGuys (i : Fin n) :
    goodGuys n i ∪ badGuys n i = Finset.univ := by
  ext p
  simp only [Finset.mem_union, mem_goodGuys, mem_badGuys, Finset.mem_univ, iff_true]
  exact eq_or_ne (p.2 p.1) i

/-- There are exactly $n!$ $i$-good guys in $\mathrm{Fin}\ n \times S_n$. -/
theorem card_goodGuys (i : Fin n) :
    (goodGuys n i).card = n.factorial := by
  have hbij : (goodGuys n i).card = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    refine (Finset.card_bij (fun π _ ↦ (π⁻¹ i, π)) ?_ ?_ ?_).symm
    · intro π _
      exact mem_goodGuys.mpr (π.apply_symm_apply i)
    · intro _ _ _ _ h
      exact (Prod.ext_iff.mp h).2
    · intro p hp
      refine ⟨p.2, Finset.mem_univ _, Prod.ext ?_ rfl⟩
      rw [← mem_goodGuys.mp hp]
      exact p.2.symm_apply_apply p.1
  rw [hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- There are exactly $n \cdot n! - n!$ $i$-bad guys in $\mathrm{Fin}\ n \times S_n$. -/
theorem card_badGuys (i : Fin n) :
    (badGuys n i).card = n * n.factorial - n.factorial := by
  have hunion := Finset.card_union_of_disjoint (disjoint_goodGuys_badGuys i)
  rw [goodGuys_union_badGuys i, Finset.card_univ, card_markedPerm, card_goodGuys i] at hunion
  omega

/-- The total weight $W_i(F_n)$ splits into the sum over $i$-good guys and the sum over
$i$-bad guys. -/
theorem sum_pairWeight_eq_goodGuys_add_badGuys (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R)
    (i : Fin n) :
    ∑ p : Fin n × Equiv.Perm (Fin n), pairWeight A b i p =
      (∑ p ∈ goodGuys n i, pairWeight A b i p) + ∑ p ∈ badGuys n i, pairWeight A b i p := by
  rw [← Finset.sum_union (disjoint_goodGuys_badGuys i), goodGuys_union_badGuys i]

end MarkedPermutations

end Papers.arxiv_2408_10282
