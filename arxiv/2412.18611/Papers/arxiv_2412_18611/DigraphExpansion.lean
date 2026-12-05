module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Pratihar, K. C. Sivakumar, "Graph
   theoretic proofs for some results on banded inverses of $M$-matrices", arXiv:2412.18611 (v1),
   https://arxiv.org/abs/2412.18611. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.18611/README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.Minor

import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
import Mathlib.GroupTheory.Perm.List

/-!
# Digraph of a Matrix and Path Expansion of the Inverse

Formalization of Section 2 (Definition 2.1, Notation 1, and Theorem 2.2) of
S. Pratihar and K. C. Sivakumar, *Graph theoretic proofs for some results on banded inverses of
$M$-matrices* (`arXiv:2412.18611v1`).

## Main declarations

* `Papers.«arxiv-2412.18611».matrixDigraph`: the directed graph $\mathcal{D}(A)$ associated with a
  square matrix $A$, having arcs $(i, j)$ for $i \neq j$ with $A_{ij} \neq 0$.
* `Papers.«arxiv-2412.18611».pathLength`, `Papers.«arxiv-2412.18611».pathWeight`,
  `Papers.«arxiv-2412.18611».pathCompl`, `Papers.«arxiv-2412.18611».nodupPathsFinset`,
  `Papers.«arxiv-2412.18611».directedPathsFinset`: path length $l(p)$, edge-weight product $A[p]$,
  complement vertex set $V(p)$, and finite sets of simple paths from $i$ to $j$.
* `Papers.«arxiv-2412.18611».adjugate_diag_eq_principalMinor_compl`,
  `Papers.«arxiv-2412.18611».inv_diag_eq_principalMinor_compl_div_det`,
  `Papers.«arxiv-2412.18611».adjugate_offDiag_eq_sum_directedPaths`,
  `Papers.«arxiv-2412.18611».inv_offDiag_eq_sum_directedPaths`,
  `Papers.«arxiv-2412.18611».inv_offDiag_eq_zero_of_not_exists_path`: the Maybee–Olesky–van den
  Driessche–Wiener digraph cofactor/inverse expansion.

## Source correspondence

* `main.tex`:
  - Definition 2.1 (`\label{digraph}`): `matrixDigraph`.
  - Notation 1: `pathLength`, `pathWeight`, `pathCompl`, `directedPathsFinset`.
  - Theorem 2.2 (`\label{entries of $A^{-1}$}`, `\label{inverse entry}`):
    `adjugate_diag_eq_principalMinor_compl`, `inv_diag_eq_principalMinor_compl_div_det`,
    `adjugate_offDiag_eq_sum_directedPaths`, `inv_offDiag_eq_sum_directedPaths`,
    `inv_offDiag_eq_zero_of_not_exists_path`.
-/

public section

namespace Papers.arxiv_2412_18611

open Equiv Finset Matrix

/-! ### Section 1: Digraph of a Matrix and Path Notation -/

section DigraphAndPath

/-- The directed graph $\mathcal{D}(A)$ associated with a square matrix `A : Matrix ι ι R`, with
directed arcs `(i, j)` whenever `i ≠ j` and `A i j ≠ 0`. -/
def matrixDigraph {ι R : Type*} [Zero R] (A : Matrix ι ι R) : Digraph ι where
  Adj i j := i ≠ j ∧ A i j ≠ 0

/-- Definitional unfolding of `matrixDigraph`. -/
lemma matrixDigraph_def {ι R : Type*} [Zero R] (A : Matrix ι ι R) :
    matrixDigraph A = ⟨fun i j ↦ i ≠ j ∧ A i j ≠ 0⟩ := by rfl

/-- Characterization of adjacency in `matrixDigraph A`. -/
@[simp, grind =]
theorem matrixDigraph_adj {ι R : Type*} [Zero R] (A : Matrix ι ι R) (i j : ι) :
    (matrixDigraph A).Adj i j ↔ i ≠ j ∧ A i j ≠ 0 := by rfl

/-- The digraph `matrixDigraph A` has no self-loops. -/
theorem matrixDigraph_isLoopless {ι R : Type*} [Zero R] (A : Matrix ι ι R) :
    (matrixDigraph A).IsLoopless := fun _ h ↦ h.1 rfl

/-- The digraph of `Aᵀ` is the converse of the digraph of `A`. -/
@[simp, grind =]
theorem matrixDigraph_transpose {ι R : Type*} [Zero R] (A : Matrix ι ι R) :
    matrixDigraph Aᵀ = (matrixDigraph A).reverse := by
  ext i j; simp [Digraph.reverse_adj, ne_comm]

/-- The edge length $l(p)$ of a vertex list `p`, equal to `p.length - 1`. -/
def pathLength {ι : Type*} (p : List ι) : ℕ := p.length - 1

/-- Definitional unfolding of `pathLength`. -/
lemma pathLength_def {ι : Type*} (p : List ι) : pathLength p = p.length - 1 := by rfl

/-- A singleton path has length `0`. -/
@[simp]
theorem pathLength_singleton {ι : Type*} (v : ι) : pathLength [v] = 0 := by rfl

/-- A path with at least two vertices `u :: v :: xs` has length `(v :: xs).length`. -/
@[simp]
theorem pathLength_cons_cons {ι : Type*} (u v : ι) (xs : List ι) :
    pathLength (u :: v :: xs) = (v :: xs).length := by rfl

/-- The path weight product $A[p]$ along a vertex list `p`, returning `1` when `p` has at most
one vertex and $\prod_{r=1}^{k-1} A_{p_r, p_{r+1}}$ when `p` has $k \ge 2$ vertices. -/
def pathWeight {ι R : Type*} [One R] [Mul R] (A : Matrix ι ι R) : List ι → R
  | [] => 1
  | [_] => 1
  | u :: v :: xs => A u v * pathWeight A (v :: xs)

/-- Path weight of the empty list. -/
@[simp]
theorem pathWeight_nil {ι R : Type*} [One R] [Mul R] (A : Matrix ι ι R) :
    pathWeight A [] = 1 := by rfl

/-- Path weight of a single-vertex path. -/
@[simp]
theorem pathWeight_singleton {ι R : Type*} [One R] [Mul R] (A : Matrix ι ι R) (v : ι) :
    pathWeight A [v] = 1 := by rfl

/-- Path weight of a two-vertex path `[u, v]`. -/
theorem pathWeight_pair {ι R : Type*} [MonoidWithZero R] (A : Matrix ι ι R) (u v : ι) :
    pathWeight A [u, v] = A u v := by
  simp [pathWeight]

/-- Recursive equation for `pathWeight` on paths with at least two vertices. -/
@[simp]
theorem pathWeight_cons_cons {ι R : Type*} [One R] [Mul R] (A : Matrix ι ι R)
    (u v : ι) (xs : List ι) :
    pathWeight A (u :: v :: xs) = A u v * pathWeight A (v :: xs) := by rfl

/-- Indexing product formula for `pathWeight`: `∏ r : Fin (p.length - 1), A p[r.1] p[r.1 + 1]`. -/
theorem pathWeight_eq_prod_getElem {ι R : Type*} [CommMonoid R] (A : Matrix ι ι R) :
    ∀ p : List ι,
      pathWeight A p =
        ∏ r : Fin (p.length - 1),
          A (p[r.1]'(by omega)) (p[r.1 + 1]'(by omega))
  | [] => by simp
  | [_] => by simp
  | u :: v :: xs => by
    rw [pathWeight_cons_cons, pathWeight_eq_prod_getElem A (v :: xs)]
    simp only [List.length_cons, Nat.add_one_sub_one]
    rw [Fin.prod_univ_succ]
    congr 1

/-- Over a domain, every directed path in `matrixDigraph A` has nonzero `pathWeight`. -/
theorem pathWeight_ne_zero_of_isDirectedPath {ι R : Type*} [MonoidWithZero R] [NoZeroDivisors R]
    [Nontrivial R] {A : Matrix ι ι R} {p : List ι}
    (hp : (matrixDigraph A).IsDirectedPath p) : pathWeight A p ≠ 0 := by
  obtain ⟨hne, hnd, hchain⟩ := hp
  induction p with
  | nil => exact (hne rfl).elim
  | cons u xs ih =>
    cases xs with
    | nil => simp
    | cons v ys =>
      rw [pathWeight_cons_cons]
      have hch := List.isChain_cons_cons.mp hchain
      exact mul_ne_zero hch.1.2 (ih (List.cons_ne_nil v ys) hnd.of_cons hch.2)

/-- If a duplicate-free nonempty list `p` fails to be a directed chain in `matrixDigraph A`, then
`pathWeight A p = 0`. -/
theorem pathWeight_eq_zero_of_not_isChain {ι R : Type*} [MonoidWithZero R] {A : Matrix ι ι R} :
    ∀ {p : List ι}, p.Nodup → ¬ p.IsChain (matrixDigraph A).Adj → pathWeight A p = 0
  | [], _, h => (h .nil).elim
  | [v], _, h => (h (List.isChain_singleton v)).elim
  | u :: v :: xs, hnd, hnot => by
    rw [pathWeight_cons_cons]
    by_cases huv : A u v = 0
    · rw [huv, zero_mul]
    · have hne : u ≠ v := fun heq ↦ (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self ..)
      have hadj : (matrixDigraph A).Adj u v := ⟨hne, huv⟩
      have hnot_tail : ¬ (v :: xs).IsChain (matrixDigraph A).Adj := fun htail ↦
        hnot (List.isChain_cons_cons.mpr ⟨hadj, htail⟩)
      rw [pathWeight_eq_zero_of_not_isChain hnd.of_cons hnot_tail, mul_zero]

/-- If every consecutive pair along a path `p` satisfies `A u v ≤ 0`, then
`0 ≤ (-1) ^ pathLength p * pathWeight A p`. -/
theorem neg_one_pow_mul_pathWeight_nonneg {ι R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {A : Matrix ι ι R} :
    ∀ {p : List ι}, p.IsChain (fun u v ↦ A u v ≤ 0) →
      0 ≤ (-1 : R) ^ pathLength p * pathWeight A p
  | [] => fun _ ↦ by simp [pathLength]
  | [_] => fun _ ↦ by simp
  | u :: v :: xs => fun hchain ↦ by
    have hch := List.isChain_cons_cons.mp hchain
    have ih := neg_one_pow_mul_pathWeight_nonneg hch.2
    have hpow : (-1 : R) ^ pathLength (u :: v :: xs) =
        -((-1 : R) ^ pathLength (v :: xs)) := by
      cases xs with
      | nil => simp [pathLength]
      | cons w ws => simp [pathLength, pow_succ]
    rw [pathWeight_cons_cons, hpow]
    have hcalc : -((-1 : R) ^ pathLength (v :: xs)) * (A u v * pathWeight A (v :: xs)) =
        (-A u v) * ((-1 : R) ^ pathLength (v :: xs) * pathWeight A (v :: xs)) := by ring
    rw [hcalc]
    exact mul_nonneg (neg_nonneg.mpr hch.1) ih

/-- If every edge in `matrixDigraph A` has nonpositive entry in `A`, then any directed path `p` in
`matrixDigraph A` satisfies `0 < (-1) ^ pathLength p * pathWeight A p`. -/
theorem neg_one_pow_mul_pathWeight_pos_of_isDirectedPath {ι R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {A : Matrix ι ι R}
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) {p : List ι}
    (hp : (matrixDigraph A).IsDirectedPath p) :
    0 < (-1 : R) ^ pathLength p * pathWeight A p := by
  have hle : 0 ≤ (-1 : R) ^ pathLength p * pathWeight A p :=
    neg_one_pow_mul_pathWeight_nonneg
      (hp.isChain.imp fun u v hadj ↦ hoff u v hadj.1)
  have hne : (-1 : R) ^ pathLength p * pathWeight A p ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pathWeight_ne_zero_of_isDirectedPath hp)
  exact lt_of_le_of_ne hle hne.symm

/-- The complement vertex set $V(p)$ of a path `p` in `ι`. -/
def pathCompl {ι : Type*} [Fintype ι] [DecidableEq ι] (p : List ι) : Finset ι :=
  p.toFinsetᶜ

/-- Definitional unfolding of `pathCompl`. -/
lemma pathCompl_def {ι : Type*} [Fintype ι] [DecidableEq ι] (p : List ι) :
    pathCompl p = p.toFinsetᶜ := by rfl

/-- Membership characterization for `pathCompl p`. -/
@[simp, grind =]
theorem mem_pathCompl_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (p : List ι) (v : ι) :
    v ∈ pathCompl p ↔ v ∉ p := by
  simp [pathCompl]

/-- The finite set of all duplicate-free vertex lists from `i` to `j`. -/
def nodupPathsFinset {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) : Finset (List ι) :=
  ((Finset.range (Fintype.card ι + 1)).biUnion fun m ↦
    (Fintype.piFinset fun (_ : Fin m) ↦ Finset.univ).image List.ofFn).filter
    fun p ↦ p.Nodup ∧ p.head? = some i ∧ p.getLast? = some j

/-- Membership characterization for `nodupPathsFinset`. -/
@[simp, grind =]
theorem mem_nodupPathsFinset_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}
    {p : List ι} :
    p ∈ nodupPathsFinset i j ↔ p.Nodup ∧ p.head? = some i ∧ p.getLast? = some j := by
  simp only [nodupPathsFinset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_image, Fintype.mem_piFinset, Finset.mem_univ, implies_true, true_and,
    and_iff_right_iff_imp]
  rintro ⟨hnd, _, _⟩
  refine ⟨p.length, Nat.lt_succ_of_le hnd.length_le_card, fun k ↦ p[k.1], ?_⟩
  exact List.ofFn_getElem

/-- The finite set of all simple directed paths in `matrixDigraph A` from `i` to `j`. -/
noncomputable def directedPathsFinset {ι R : Type*} [Fintype ι] [DecidableEq ι] [Zero R]
    (A : Matrix ι ι R) (i j : ι) : Finset (List ι) := by
  classical
  exact (nodupPathsFinset i j).filter fun p ↦ (matrixDigraph A).IsDirectedPathFromTo p i j

/-- Membership characterization for `directedPathsFinset`. -/
@[simp, grind =]
theorem mem_directedPathsFinset_iff {ι R : Type*} [Fintype ι] [DecidableEq ι] [Zero R]
    {A : Matrix ι ι R} {i j : ι} {p : List ι} :
    p ∈ directedPathsFinset A i j ↔ (matrixDigraph A).IsDirectedPathFromTo p i j := by
  classical
  simp only [directedPathsFinset, Finset.mem_filter, mem_nodupPathsFinset_iff,
    Digraph.isDirectedPathFromTo_iff, Digraph.isDirectedPath_iff]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨⟨hne, hnd, hch⟩, hhead, hlast⟩ ↦
    ⟨⟨hnd, hhead, hlast⟩, ⟨⟨hne, hnd, hch⟩, hhead, hlast⟩⟩⟩

/-- Nonemptiness of `directedPathsFinset A i j` characterizes path existence in `matrixDigraph A`.
-/
theorem directedPathsFinset_nonempty_iff {ι R : Type*} [Fintype ι] [DecidableEq ι] [Zero R]
    (A : Matrix ι ι R) (i j : ι) :
    (directedPathsFinset A i j).Nonempty ↔
      ∃ p : List ι, (matrixDigraph A).IsDirectedPathFromTo p i j := by
  simp [Finset.Nonempty]

end DigraphAndPath

/-! ### Section 2: Diagonal and Off-Diagonal Digraph Expansion of the Inverse -/

section AdjugateAndInverseExpansion

private def complSumUnitEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    ↥({i₀}ᶜ : Finset ι) ⊕ Unit ≃ ι where
  toFun
    | Sum.inl x => x.1
    | Sum.inr () => i₀
  invFun x := if hx : x = i₀ then Sum.inr () else Sum.inl ⟨x, by simp [hx]⟩
  left_inv
    | Sum.inl x => by simp [Finset.notMem_singleton.mp (Finset.mem_compl.mp x.2)]
    | Sum.inr () => by simp
  right_inv x := by by_cases hx : x = i₀ <;> simp [hx]

private lemma det_updateCol_single_eq_principalMinor_compl {ι R : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing R] (A : Matrix ι ι R) (i₀ : ι) :
    (A.updateCol i₀ (Pi.single i₀ 1)).det = A.principalMinor ({i₀}ᶜ) := by
  let e : ↥({i₀}ᶜ : Finset ι) ⊕ Unit ≃ ι := complSumUnitEquiv i₀
  rw [← det_submatrix_equiv_self e]
  have hblocks :
      (A.updateCol i₀ (Pi.single i₀ 1)).submatrix e e =
        fromBlocks (A.submatrix (Subtype.val : ↥({i₀}ᶜ : Finset ι) → ι) Subtype.val) 0
          (of fun (_ : Unit) (c : ({i₀}ᶜ : Finset ι)) ↦ A i₀ c.1) 1 := by
    ext (r | ⟨⟩) (c | ⟨⟩)
    · exact updateCol_ne (Finset.notMem_singleton.mp (Finset.mem_compl.mp c.2))
    · change (A.updateCol i₀ (Pi.single i₀ 1)) r.1 i₀ = 0
      rw [updateCol_self, Pi.single_eq_of_ne (Finset.notMem_singleton.mp (Finset.mem_compl.mp r.2))]
    · exact updateCol_ne (Finset.notMem_singleton.mp (Finset.mem_compl.mp c.2))
    · change (A.updateCol i₀ (Pi.single i₀ 1)) i₀ i₀ = 1
      rw [updateCol_self, Pi.single_eq_same]
  rw [hblocks, det_fromBlocks_zero₁₂, det_one, mul_one, ← principalMinor_def]

/-- **Theorem 2.2 (diagonal cofactor formula)**: for any square matrix `A` over a commutative ring,
`A.adjugate i i = A.principalMinor ({i}ᶜ)`. -/
theorem adjugate_diag_eq_principalMinor_compl {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (A : Matrix ι ι R) (i : ι) :
    A.adjugate i i = A.principalMinor ({i}ᶜ) := by
  have htr : (A.updateRow i (Pi.single i 1))ᵀ = Aᵀ.updateCol i (Pi.single i 1) := by
    ext r c; simp [updateRow_apply, updateCol_apply, Pi.single_apply, eq_comm]
  rw [adjugate_apply, ← det_transpose, htr,
    det_updateCol_single_eq_principalMinor_compl, principalMinor_transpose]

/-- **Theorem 2.2 (diagonal inverse entry)**: for a square matrix `A` over a field `K`,
`A⁻¹ i i = A.principalMinor ({i}ᶜ) / A.det`. -/
theorem inv_diag_eq_principalMinor_compl_div_det {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] (A : Matrix ι ι K) (i : ι) :
    A⁻¹ i i = A.principalMinor ({i}ᶜ) / A.det := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    adjugate_diag_eq_principalMinor_compl, div_eq_inv_mul]

private lemma sign_formPerm_of_nodup {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {p : List ι}, p.Nodup → p ≠ [] →
      ((p.formPerm.sign : ℤ) : ℤ) = (-1 : ℤ) ^ (p.length - 1)
  | [], _, hne => (hne rfl).elim
  | [_], _, _ => by simp
  | u :: v :: xs, hnd, _ => by
    have huv : u ≠ v := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
    have ih := sign_formPerm_of_nodup hnd.of_cons (List.cons_ne_nil v xs)
    rw [List.formPerm_cons_cons, map_mul, Equiv.Perm.sign_swap huv, Units.val_mul, ih]
    simp [pow_succ']

private lemma formPerm_apply_last_of_nodup {ι : Type*} [DecidableEq ι] {p : List ι}
    {i j : ι} (hhead : p.head? = some i) (hlast : p.getLast? = some j) :
    p.formPerm j = i := by
  cases p with
  | nil => simp at hhead
  | cons x xs =>
    have hx : x = i := by simpa using hhead
    subst hx
    have hj : (x :: xs).getLast (List.cons_ne_nil x xs) = j := by
      simpa [List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)] using hlast
    rw [← hj]
    exact List.formPerm_apply_getLast x xs

private lemma cycleList_head_eq {ι : Type*} (τ : Equiv.Perm ι) (i : ι)
    [Finite ι] : (Digraph.permCycleList τ i).head? = some i := by
  rw [Digraph.permCycleList_def]
  have hp : 0 < Function.minimalPeriod τ i := by
    refine Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf τ, orderOf_pos τ, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
  cases hm : Function.minimalPeriod τ i with
  | zero => omega
  | succ k => simp [List.range_succ_eq_map]

private lemma cycleList_getLast_eq {ι : Type*} [Finite ι] {τ : Equiv.Perm ι} {i j : ι}
    (hτ : τ j = i) : (Digraph.permCycleList τ i).getLast? = some j := by
  set p := Digraph.permCycleList τ i
  have hp_pos : 0 < Function.minimalPeriod τ i := by
    refine Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf τ, orderOf_pos τ, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
  have hne : p ≠ [] := List.ne_nil_of_length_pos (by simp [p, hp_pos])
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
  congr 1
  simp only [p, Digraph.permCycleList_def, List.getElem_map, List.getElem_range, List.length_map,
    List.length_range]
  apply τ.injective
  have hsub : (Function.minimalPeriod τ i - 1).succ = Function.minimalPeriod τ i :=
    Nat.succ_pred_eq_of_pos hp_pos
  rw [← Function.iterate_succ_apply' τ (Function.minimalPeriod τ i - 1) i, hsub,
    Function.iterate_minimalPeriod, hτ]

private lemma formPerm_eq_perm_on_cycleList {ι : Type*} [DecidableEq ι]
    (τ : Equiv.Perm ι) (i : ι) {x : ι} (hx : x ∈ Digraph.permCycleList τ i) :
    (Digraph.permCycleList τ i).formPerm x = τ x := by
  set p := Digraph.permCycleList τ i
  have hnd : p.Nodup := Digraph.permCycleList_nodup τ i
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  rw [List.formPerm_apply_getElem p hnd k hk]
  simp only [p, Digraph.permCycleList_def, List.getElem_map, List.getElem_range, List.length_map,
    List.length_range] at hk ⊢
  rw [← Function.iterate_succ_apply' τ k i, Function.iterate_mod_minimalPeriod_eq]

private lemma minimalPeriod_formPerm_mul_ofSubtype {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : List ι} (hnd : p.Nodup) {i : ι} (hhead : p.head? = some i)
    (τ' : Equiv.Perm (pathCompl p)) :
    Function.minimalPeriod (p.formPerm * Equiv.Perm.ofSubtype τ') i = p.length := by
  let σ := p.formPerm * Equiv.Perm.ofSubtype τ'
  have hlen : 0 < p.length := by cases p with | nil => simp at hhead | cons _ _ => simp
  have hiter : ∀ k ≤ p.length,
      (σ^[k]) i = p[k % p.length]'(Nat.mod_lt k hlen) := by
    intro k hk
    induction k with
    | zero =>
      cases p with
      | nil => simp at hhead
      | cons x xs =>
        have hx : x = i := by simpa using hhead
        simpa [Nat.zero_mod] using hx.symm
    | succ k ih =>
      have hk_lt : k < p.length := by omega
      rw [Function.iterate_succ_apply', ih hk_lt.le]
      simp only [Nat.mod_eq_of_lt hk_lt]
      have hmem : p[k] ∈ p := List.getElem_mem hk_lt
      have hnot : p[k] ∉ pathCompl p := by simp [hmem]
      change p.formPerm (Equiv.Perm.ofSubtype τ' p[k]) =
        p[(k + 1) % p.length]'(Nat.mod_lt _ hlen)
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ' hnot, List.formPerm_apply_getElem p hnd k hk_lt]
  have hper : (σ^[p.length]) i = i := by
    rw [hiter p.length le_rfl]
    simp only [Nat.mod_self]
    cases p with
    | nil => simp at hhead
    | cons x xs =>
      have hx : x = i := by simpa using hhead
      simpa using hx
  refine Nat.le_antisymm (Nat.le_of_dvd hlen (Function.IsPeriodicPt.minimalPeriod_dvd hper)) ?_
  by_contra hlt_not
  have hm_pos : 0 < Function.minimalPeriod σ i :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨p.length, hlen, hper⟩
  have hm_le : Function.minimalPeriod σ i ≤ p.length :=
    Nat.le_of_dvd hlen (Function.IsPeriodicPt.minimalPeriod_dvd hper)
  have hm_lt : Function.minimalPeriod σ i < p.length :=
    lt_of_le_of_ne hm_le (fun h ↦ hlt_not (h ▸ le_rfl))
  have hm_fix :
      p[Function.minimalPeriod σ i % p.length]'(Nat.mod_lt _ hlen) = p[0]'hlen := by
    rw [← hiter (Function.minimalPeriod σ i) hm_le, Function.iterate_minimalPeriod]
    cases p with
    | nil => simp at hhead
    | cons x xs =>
      have hx : x = i := by simpa using hhead
      simpa using hx.symm
  simp only [Nat.mod_eq_of_lt hm_lt] at hm_fix
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have heq : (⟨Function.minimalPeriod σ i, hm_lt⟩ : Fin p.length) = ⟨0, hlen⟩ := hinj hm_fix
  exact hm_pos.ne' (Fin.mk.inj heq)

private lemma cycleList_formPerm_mul_ofSubtype {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : List ι} (hnd : p.Nodup) {i : ι} (hhead : p.head? = some i)
    (τ' : Equiv.Perm (pathCompl p)) :
    Digraph.permCycleList (p.formPerm * Equiv.Perm.ofSubtype τ') i = p := by
  let σ := p.formPerm * Equiv.Perm.ofSubtype τ'
  have hlen : 0 < p.length := by cases p with | nil => simp at hhead | cons _ _ => simp
  have hper : Function.minimalPeriod σ i = p.length :=
    minimalPeriod_formPerm_mul_ofSubtype hnd hhead τ'
  have hiter : ∀ k (hk : k < p.length), (σ^[k]) i = p[k] := by
    intro k hk
    induction k with
    | zero =>
      cases p with
      | nil => simp at hhead
      | cons x xs => simpa using (by simpa using hhead : x = i).symm
    | succ k ih =>
      have hk_lt : k < p.length := by omega
      rw [Function.iterate_succ_apply', ih hk_lt]
      have hnot : p[k] ∉ pathCompl p := by simp [List.getElem_mem hk_lt]
      change p.formPerm (Equiv.Perm.ofSubtype τ' p[k]) = p[k + 1]
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ' hnot, List.formPerm_apply_lt_getElem p hnd k hk]
  refine List.ext_getElem ?_ fun k hk1 hk2 ↦ ?_
  · rw [Digraph.permCycleList_length]; exact hper
  · simp only [Digraph.permCycleList_def, List.getElem_map, List.getElem_range]
    exact hiter k hk2

private lemma sigma_path_perm_ext {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}
    {a b : Σ p : {p : List ι // p ∈ nodupPathsFinset i j}, Equiv.Perm (pathCompl p.1)}
    (hp : a.1.1 = b.1.1)
    (hτ : ∀ x : ι, Equiv.Perm.ofSubtype a.2 x = Equiv.Perm.ofSubtype b.2 x) :
    a = b := by
  rcases a with ⟨⟨p, hp_mem⟩, τ₁⟩
  rcases b with ⟨⟨q, hq_mem⟩, τ₂⟩
  dsimp only at hp
  subst hp
  congr 1
  ext x
  simpa [Equiv.Perm.ofSubtype_apply_of_mem] using hτ x.1

private lemma perm_cycle_decomp_bij {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} :
    ∃ e : {τ : Equiv.Perm ι // τ j = i} ≃
        Σ p : {p : List ι // p ∈ nodupPathsFinset i j}, Equiv.Perm (pathCompl p.1),
      ∀ τ : {τ : Equiv.Perm ι // τ j = i},
        τ.1 = (e τ).1.1.formPerm * Equiv.Perm.ofSubtype (e τ).2 := by
  have hinv_mem : ∀ (τ : Equiv.Perm ι) (x : ι),
      x ∈ pathCompl (Digraph.permCycleList τ i) ↔
        ((Digraph.permCycleList τ i).formPerm⁻¹ * τ) x ∈ pathCompl (Digraph.permCycleList τ i) := by
    intro τ x
    simp only [mem_pathCompl_iff, Digraph.mem_permCycleList_iff_sameCycle,
      Equiv.Perm.mul_apply]
    have hnot : ∀ y : ι, ¬ τ.SameCycle i y →
        ((Digraph.permCycleList τ i).formPerm⁻¹) y = y := fun y hy ↦ by
      rw [Equiv.Perm.inv_eq_iff_eq]
      exact (List.formPerm_apply_of_notMem (by
        simpa [Digraph.mem_permCycleList_iff_sameCycle] using hy)).symm
    constructor
    · intro hx hsc
      have hsc_inv : τ.SameCycle i (τ x) := by
        by_contra hnot_sc
        have heq_y := hnot (τ x) hnot_sc
        have hsc' : τ.SameCycle i (τ x) := by rwa [heq_y] at hsc
        exact hnot_sc hsc'
      exact hx (hsc_inv.trans ⟨-1, by simp⟩)
    · intro hnot_sc hsc
      have hsc_τ : τ.SameCycle i (τ x) := hsc.trans ⟨1, by simp⟩
      have hx_mem : τ x ∈ Digraph.permCycleList τ i :=
        (Digraph.mem_permCycleList_iff_sameCycle τ i (τ x)).mpr hsc_τ
      have hmem_inv : (Digraph.permCycleList τ i).formPerm⁻¹ (τ x) ∈
          Digraph.permCycleList τ i := by
        have hmem_eq : ((Digraph.permCycleList τ i).formPerm⁻¹) (τ x) ∈
            Digraph.permCycleList τ i ↔
            ((Digraph.permCycleList τ i).formPerm * (Digraph.permCycleList τ i).formPerm⁻¹)
              (τ x) ∈ Digraph.permCycleList τ i := by
          rw [Equiv.Perm.mul_apply]
          exact List.formPerm_mem_iff_mem.symm
        rw [hmem_eq, mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
        exact hx_mem
      exact hnot_sc ((Digraph.mem_permCycleList_iff_sameCycle _ _ _).mp hmem_inv)
  have hsub_eq : ∀ τ : Equiv.Perm ι,
      Equiv.Perm.ofSubtype (((Digraph.permCycleList τ i).formPerm⁻¹ * τ).subtypePerm
        (fun x ↦ (hinv_mem τ x).symm)) =
        (Digraph.permCycleList τ i).formPerm⁻¹ * τ := by
    intro τ
    refine Equiv.Perm.ofSubtype_subtypePerm (fun x ↦ (hinv_mem τ x).symm) fun x hx ↦ ?_
    rw [mem_pathCompl_iff]
    intro hmem
    apply hx
    change ((Digraph.permCycleList τ i).formPerm⁻¹) (τ x) = x
    rw [Equiv.Perm.inv_eq_iff_eq, formPerm_eq_perm_on_cycleList τ i hmem]
  let toFun : {τ : Equiv.Perm ι // τ j = i} →
      Σ p : {p : List ι // p ∈ nodupPathsFinset i j}, Equiv.Perm (pathCompl p.1) := fun τ ↦
    let p : List ι := Digraph.permCycleList τ.1 i
    let hp : p ∈ nodupPathsFinset i j := mem_nodupPathsFinset_iff.mpr
      ⟨Digraph.permCycleList_nodup τ.1 i, cycleList_head_eq τ.1 i, cycleList_getLast_eq τ.2⟩
    let τ' : Equiv.Perm (pathCompl p) :=
      (p.formPerm⁻¹ * τ.1).subtypePerm fun x ↦ (hinv_mem τ.1 x).symm
    ⟨⟨p, hp⟩, τ'⟩
  let invFun : (Σ p : {p : List ι // p ∈ nodupPathsFinset i j}, Equiv.Perm (pathCompl p.1)) →
      {τ : Equiv.Perm ι // τ j = i} := fun ⟨⟨p, hp⟩, τ'⟩ ↦
    let hp' := mem_nodupPathsFinset_iff.mp hp
    have hj_mem : j ∈ p := List.mem_of_getLast? hp'.2.2
    have hτj : (p.formPerm * Equiv.Perm.ofSubtype τ') j = i := by
      change p.formPerm (Equiv.Perm.ofSubtype τ' j) = i
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ' (by simp [hj_mem]),
        formPerm_apply_last_of_nodup hp'.2.1 hp'.2.2]
    ⟨p.formPerm * Equiv.Perm.ofSubtype τ', hτj⟩
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, fun τ ↦ ?_⟩
  · intro τ
    ext x
    change ((Digraph.permCycleList τ.1 i).formPerm *
      Equiv.Perm.ofSubtype (((Digraph.permCycleList τ.1 i).formPerm⁻¹ * τ.1).subtypePerm
        (fun y ↦ (hinv_mem τ.1 y).symm))) x = τ.1 x
    rw [hsub_eq τ.1, mul_inv_cancel_left]
  · rintro ⟨⟨p, hp⟩, τ'⟩
    have hp' := mem_nodupPathsFinset_iff.mp hp
    have hcyc : Digraph.permCycleList (p.formPerm * Equiv.Perm.ofSubtype τ') i = p :=
      cycleList_formPerm_mul_ofSubtype hp'.1 hp'.2.1 τ'
    refine sigma_path_perm_ext hcyc fun x ↦ ?_
    change Equiv.Perm.ofSubtype
      (((Digraph.permCycleList (p.formPerm * Equiv.Perm.ofSubtype τ') i).formPerm⁻¹ *
        (p.formPerm * Equiv.Perm.ofSubtype τ')).subtypePerm
        (fun y ↦ (hinv_mem (p.formPerm * Equiv.Perm.ofSubtype τ') y).symm)) x =
      Equiv.Perm.ofSubtype τ' x
    rw [hsub_eq (p.formPerm * Equiv.Perm.ofSubtype τ'), hcyc]
    change ((p.formPerm⁻¹ * p.formPerm) (Equiv.Perm.ofSubtype τ' x)) = Equiv.Perm.ofSubtype τ' x
    rw [inv_mul_cancel, Equiv.Perm.coe_one, id_eq]
  · change τ.1 = (Digraph.permCycleList τ.1 i).formPerm *
      Equiv.Perm.ofSubtype (((Digraph.permCycleList τ.1 i).formPerm⁻¹ * τ.1).subtypePerm
        (fun y ↦ (hinv_mem τ.1 y).symm))
    rw [hsub_eq τ.1, mul_inv_cancel_left]

private lemma prod_updateRow_single_of_decomp {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (A : Matrix ι ι R) {i j : ι}
    {p : List ι} (hp : p ∈ nodupPathsFinset i j) (τ' : Equiv.Perm (pathCompl p)) :
    (∏ r : ι, (A.updateRow j (Pi.single i 1)) r
        ((p.formPerm * Equiv.Perm.ofSubtype τ') r)) =
      pathWeight A p * ∏ r : pathCompl p, A r.1 (τ' r).1 := by
  have hp' := mem_nodupPathsFinset_iff.mp hp
  set σ := p.formPerm * Equiv.Perm.ofSubtype τ'
  have hsplit : (∏ r : ι, (A.updateRow j (Pi.single i 1)) r (σ r)) =
      (∏ r ∈ p.toFinset, (A.updateRow j (Pi.single i 1)) r (σ r)) *
      (∏ r ∈ pathCompl p, (A.updateRow j (Pi.single i 1)) r (σ r)) := by
    rw [pathCompl_def, Finset.prod_mul_prod_compl]
  rw [hsplit]
  have hj_mem : j ∈ p := List.mem_of_getLast? hp'.2.2
  have hcompl_eq : (∏ r ∈ pathCompl p, (A.updateRow j (Pi.single i 1)) r (σ r)) =
      ∏ r : pathCompl p, A r.1 (τ' r).1 := by
    rw [← Finset.prod_coe_sort (pathCompl p)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hrj : r.1 ≠ j := fun h ↦ (mem_pathCompl_iff p r.1).mp r.2 (h ▸ hj_mem)
    rw [updateRow_ne hrj]
    have hτr_compl : (τ' r).1 ∉ p := (mem_pathCompl_iff p (τ' r).1).mp (τ' r).2
    change (A r.1 (p.formPerm (Equiv.Perm.ofSubtype τ' r.1))) = A r.1 (τ' r).1
    rw [Equiv.Perm.ofSubtype_apply_of_mem τ' r.2, List.formPerm_apply_of_notMem hτr_compl]
  rw [hcompl_eq]
  congr 1
  have hp_eq : (∏ r ∈ p.toFinset, (A.updateRow j (Pi.single i 1)) r (σ r)) =
      (p.map fun r ↦ (A.updateRow j (Pi.single i 1)) r (σ r)).prod :=
    List.prod_toFinset _ hp'.1
  rw [hp_eq]
  have hhead_p := hp'.2.1
  have hlen : 0 < p.length := List.length_pos_iff.mpr (by intro h; simp [h] at hhead_p)
  have hdrop : p.dropLast ++ [j] = p := by
    have hj_last : p.getLast (List.length_pos_iff.mp hlen) = j := by
      simpa [List.getLast?_eq_some_getLast (List.length_pos_iff.mp hlen)] using hp'.2.2
    rw [← hj_last]
    exact List.dropLast_append_getLast _
  have hj_prod : (A.updateRow j (Pi.single i 1)) j (σ j) = 1 := by
    have hσj : σ j = i := by
      change p.formPerm (Equiv.Perm.ofSubtype τ' j) = i
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ' (by simp [hj_mem]),
        formPerm_apply_last_of_nodup hp'.2.1 hp'.2.2]
    rw [updateRow_self, hσj, Pi.single_eq_same]
  have hstep1 : (p.map fun r ↦ (A.updateRow j (Pi.single i 1)) r (σ r)).prod =
      (p.dropLast.map fun r ↦ A r (p.formPerm r)).prod := by
    nth_rw 1 [← hdrop]
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      hj_prod, mul_one]
    congr 1
    refine List.map_congr_left fun r hr ↦ ?_
    have hr_mem : r ∈ p := List.mem_of_mem_dropLast hr
    have hr_ne_j : r ≠ j := fun h ↦ by
      have hnd_app : (p.dropLast ++ [j]).Nodup := by rw [hdrop]; exact hp'.1
      exact (List.nodup_append.mp hnd_app).2.2 r hr j (List.mem_singleton_self j) h
    rw [updateRow_ne hr_ne_j]
    change A r (p.formPerm (Equiv.Perm.ofSubtype τ' r)) = A r (p.formPerm r)
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ' (by simp [hr_mem])]
  rw [hstep1]
  rw [pathWeight_eq_prod_getElem]
  have hdrop_len : p.dropLast.length = p.length - 1 := List.length_dropLast
  have hmap_prod : (p.dropLast.map fun r ↦ A r (p.formPerm r)).prod =
      ∏ k : Fin (p.length - 1),
        A (p.dropLast[k.1]'(by omega)) (p.formPerm (p.dropLast[k.1]'(by omega))) := by
    rw [← List.prod_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ by simp
  rw [hmap_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk_lt : k.1 < p.length - 1 := k.2
  have hk_p : k.1 < p.length := by omega
  have hget_drop : p.dropLast[k.1]'(by omega) = p[k.1]'hk_p :=
    List.getElem_dropLast (by omega)
  rw [hget_drop, List.formPerm_apply_lt_getElem p hp'.1 k.1 (by omega)]

/-- **Simple-path cofactor expansion**: over a commutative ring `R`, `A.adjugate i j` expands over
all duplicate-free vertex lists from `i` to `j`. -/
theorem adjugate_offDiag_eq_sum_nodupPaths {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (A : Matrix ι ι R) (i j : ι) :
    A.adjugate i j =
      ∑ p ∈ nodupPathsFinset i j,
        (-1 : R) ^ pathLength p * pathWeight A p * A.principalMinor (pathCompl p) := by
  classical
  rw [adjugate_apply, ← det_transpose, det_apply]
  have hfilt :
      (∑ τ : Equiv.Perm ι,
        Equiv.Perm.sign τ • ∏ r : ι, (A.updateRow j (Pi.single i 1))ᵀ (τ r) r) =
      ∑ τ : {τ : Equiv.Perm ι // τ j = i},
        Equiv.Perm.sign τ.1 • ∏ r : ι, (A.updateRow j (Pi.single i 1)) r (τ.1 r) := by
    rw [← Finset.sum_filter_of_ne (p := fun τ : Equiv.Perm ι ↦ τ j = i) (fun τ _ hne0 ↦ by
      by_contra hne
      apply hne0
      have hprod0 : (∏ r : ι, (A.updateRow j (Pi.single i 1))ᵀ (τ r) r) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [transpose_apply, Pi.single_eq_of_ne hne])
      rw [hprod0, smul_zero])]
    exact Finset.sum_subtype (Finset.univ.filter fun τ : Equiv.Perm ι ↦ τ j = i)
      (p := fun τ : Equiv.Perm ι ↦ τ j = i) (fun _ ↦ by simp)
      (fun τ ↦ Equiv.Perm.sign τ • ∏ r : ι, (A.updateRow j (Pi.single i 1)) r (τ r))
  rw [hfilt]
  obtain ⟨e, he⟩ := @perm_cycle_decomp_bij ι _ _ i j
  have he_sum :
      (∑ τ : {τ : Equiv.Perm ι // τ j = i},
        Equiv.Perm.sign τ.1 • ∏ r : ι, (A.updateRow j (Pi.single i 1)) r (τ.1 r)) =
      ∑ s : Σ p : {p : List ι // p ∈ nodupPathsFinset i j}, Equiv.Perm (pathCompl p.1),
        Equiv.Perm.sign (s.1.1.formPerm * Equiv.Perm.ofSubtype s.2) •
          ∏ r : ι, (A.updateRow j (Pi.single i 1)) r
            ((s.1.1.formPerm * Equiv.Perm.ofSubtype s.2) r) := by
    refine Fintype.sum_equiv e _ _ fun τ ↦ ?_
    rw [← he τ]
  rw [he_sum, Fintype.sum_sigma]
  have hp_sum :
      (∑ p : {p : List ι // p ∈ nodupPathsFinset i j},
        ∑ τ' : Equiv.Perm (pathCompl p.1),
          Equiv.Perm.sign (p.1.formPerm * Equiv.Perm.ofSubtype τ') •
            ∏ r : ι, (A.updateRow j (Pi.single i 1)) r
              ((p.1.formPerm * Equiv.Perm.ofSubtype τ') r)) =
      ∑ p : {p : List ι // p ∈ nodupPathsFinset i j},
        (-1 : R) ^ pathLength p.1 * pathWeight A p.1 * A.principalMinor (pathCompl p.1) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hp' := mem_nodupPathsFinset_iff.mp p.2
    have hhead_p := hp'.2.1
    have hne_p : p.1 ≠ [] := by intro h; simp [h] at hhead_p
    have hsign_p : ((p.1.formPerm.sign : ℤ) : R) = (-1 : R) ^ pathLength p.1 := by
      have hz := sign_formPerm_of_nodup hp'.1 hne_p
      have hcast := congrArg (Int.cast : ℤ → R) hz
      simpa [pathLength_def] using hcast
    have hterm : ∀ τ' : Equiv.Perm (pathCompl p.1),
        Equiv.Perm.sign (p.1.formPerm * Equiv.Perm.ofSubtype τ') •
          ∏ r : ι, (A.updateRow j (Pi.single i 1)) r
            ((p.1.formPerm * Equiv.Perm.ofSubtype τ') r) =
        ((-1 : R) ^ pathLength p.1 * pathWeight A p.1) *
          (Equiv.Perm.sign τ' • ∏ r : pathCompl p.1, A r.1 (τ' r).1) := fun τ' ↦ by
      rw [prod_updateRow_single_of_decomp A p.2 τ', map_mul, Equiv.Perm.sign_ofSubtype]
      simp only [Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.cast_mul]
      rw [hsign_p]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [principalMinor_def, det_apply]
    have hsub : ∀ σ : Equiv.Perm (pathCompl p.1),
        (∏ r : pathCompl p.1, A.submatrix Subtype.val Subtype.val (σ r) r) =
          ∏ r : pathCompl p.1, A r.1 (σ⁻¹ r).1 := fun σ ↦ by
      refine Fintype.prod_equiv σ _ (fun r ↦ A r.1 (σ⁻¹ r).1) fun r ↦ ?_
      simp [submatrix_apply]
    simp_rw [hsub]
    symm
    exact Fintype.sum_equiv (Equiv.inv _) _ _ fun σ ↦ by
      simp [Units.smul_def, Equiv.Perm.sign_inv]
  rw [hp_sum]
  exact Finset.sum_coe_sort (nodupPathsFinset i j) fun p ↦
    (-1 : R) ^ pathLength p * pathWeight A p * A.principalMinor (pathCompl p)

/-- **Theorem 2.2 (off-diagonal cofactor expansion)**: over a commutative ring `R`, `A.adjugate i j`
equals the sum over all simple directed paths `p` in `matrixDigraph A` from `i` to `j` of
`(-1) ^ pathLength p * pathWeight A p * A.principalMinor (pathCompl p)`. -/
theorem adjugate_offDiag_eq_sum_directedPaths {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (A : Matrix ι ι R) (i j : ι) :
    A.adjugate i j =
      ∑ p ∈ directedPathsFinset A i j,
        (-1 : R) ^ pathLength p * pathWeight A p * A.principalMinor (pathCompl p) := by
  rw [adjugate_offDiag_eq_sum_nodupPaths A i j]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro p hp
    rw [mem_directedPathsFinset_iff] at hp
    exact mem_nodupPathsFinset_iff.mpr ⟨hp.isDirectedPath.nodup, hp.head?_eq, hp.getLast?_eq⟩
  · intro p hp hpnot
    have hp' := mem_nodupPathsFinset_iff.mp hp
    have hhead_p := hp'.2.1
    have hne : p ≠ [] := by intro h; simp [h] at hhead_p
    have hnot_chain : ¬ p.IsChain (matrixDigraph A).Adj := by
      intro hch
      exact hpnot (mem_directedPathsFinset_iff.mpr ⟨⟨hne, hp'.1, hch⟩, hp'.2.1, hp'.2.2⟩)
    rw [pathWeight_eq_zero_of_not_isChain hp'.1 hnot_chain, mul_zero, zero_mul]

/-- **Theorem 2.2 (off-diagonal inverse entry, Maybee et al. 1989 Corollary 9.1)**: over a field
`K`, `A⁻¹ i j = (∑ p ∈ directedPathsFinset A i j, (-1) ^ l(p) * A[p] * det A[V(p)]) / det A`. -/
theorem inv_offDiag_eq_sum_directedPaths {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] (A : Matrix ι ι K) (i j : ι) :
    A⁻¹ i j =
      (∑ p ∈ directedPathsFinset A i j,
        (-1 : K) ^ pathLength p * pathWeight A p * A.principalMinor (pathCompl p)) / A.det := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    adjugate_offDiag_eq_sum_directedPaths A i j, div_eq_inv_mul]

/-- If there is no directed path from `i` to `j` in `matrixDigraph A`, then `A.adjugate i j = 0`. -/
theorem adjugate_offDiag_eq_zero_of_not_exists_path {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (A : Matrix ι ι R) {i j : ι}
    (hno : ¬ ∃ p : List ι, (matrixDigraph A).IsDirectedPathFromTo p i j) :
    A.adjugate i j = 0 := by
  rw [adjugate_offDiag_eq_sum_directedPaths A i j]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  exact (hno ⟨p, mem_directedPathsFinset_iff.mp hp⟩).elim

/-- If there is no directed path from `i` to `j` in `matrixDigraph A`, then `A⁻¹ i j = 0`. -/
theorem inv_offDiag_eq_zero_of_not_exists_path {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] (A : Matrix ι ι K) {i j : ι}
    (hno : ¬ ∃ p : List ι, (matrixDigraph A).IsDirectedPathFromTo p i j) :
    A⁻¹ i j = 0 := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    adjugate_offDiag_eq_zero_of_not_exists_path A hno, mul_zero]

end AdjugateAndInverseExpansion

end Papers.arxiv_2412_18611
