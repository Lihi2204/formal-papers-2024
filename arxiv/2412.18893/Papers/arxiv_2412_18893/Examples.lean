/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Ma, Jianfeng Wang, Guang Li, Sandi
   Klavžar, "On $\ell$-distance-balancedness of cubic Cayley graphs of dihedral groups",
   arXiv:2412.18893v1, https://arxiv.org/abs/2412.18893v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18893.DihedralBasic
public import PaperLib.Combinatorics.SimpleGraph.HighlyDistanceBalanced
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Figure 1 and Section 3 Concrete Cayley Graph Examples

This module formalizes the concrete Cayley graph examples from `arXiv:2412.18893`:

1. **Figure 1 cubic Cayley graphs on dihedral groups**:
   `fig1D6Graph` (`Cay(D_6; {a, a^5, ba^2})`) and `fig1D7Graph` (`Cay(D_7; {a^3, a^4, ba^5})`),
   verifying connectedness, $3$-regularity, and all cycle and cross-edge adjacencies depicted in
   Figure 1.
2. **Section 3 finite metric and $\ell$-distance-balance examples**:
   - The $5$-regular Cayley graph `mulCayley sec3D9GenSet` on $D_9$ (`18` vertices, diameter `3`),
     which is $1$-distance-balanced (`IsDistanceBalanced`) but neither $2$-distance-balanced nor
     $3$-distance-balanced.
   - The cubic Cayley graph `mulCayley sec3A4GenSet` on $A_4$ (`12` vertices, diameter `3`), which
     is $1$- and $3$-distance-balanced, but not $2$-distance-balanced.
   - The cubic Cayley graph `mulCayley sec3S4GenSet` on $S_4$ (`24` vertices, diameter `4`), which
     is $1$- and $2$-distance-balanced, but neither $3$- nor $4$-distance-balanced.

## Main declarations

* `Papers.«arxiv-2412.18893».fig1D6Graph`, `Papers.«arxiv-2412.18893».connected_fig1D6Graph`,
  `Papers.«arxiv-2412.18893».isRegularOfDegree_three_fig1D6Graph`,
  `Papers.«arxiv-2412.18893».fig1D6Graph_rot_cycle_edges`,
  `Papers.«arxiv-2412.18893».fig1D6Graph_refl_cycle_edges`,
  `Papers.«arxiv-2412.18893».fig1D6Graph_cross_edges`.
* `Papers.«arxiv-2412.18893».fig1D7Graph`, `Papers.«arxiv-2412.18893».connected_fig1D7Graph`,
  `Papers.«arxiv-2412.18893».isRegularOfDegree_three_fig1D7Graph`,
  `Papers.«arxiv-2412.18893».fig1D7Graph_rot_cycle_edges`,
  `Papers.«arxiv-2412.18893».fig1D7Graph_refl_cycle_edges`,
  `Papers.«arxiv-2412.18893».fig1D7Graph_cross_edges`.
* `Papers.«arxiv-2412.18893».sec3D9GenSet`, `Papers.«arxiv-2412.18893».connected_sec3D9`,
  `Papers.«arxiv-2412.18893».isRegularOfDegree_five_sec3D9`,
  `Papers.«arxiv-2412.18893».diam_sec3D9`, `Papers.«arxiv-2412.18893».isDistanceBalanced_sec3D9`,
  `Papers.«arxiv-2412.18893».not_isLDistanceBalanced_two_sec3D9`,
  `Papers.«arxiv-2412.18893».not_isLDistanceBalanced_three_sec3D9`.
* `Papers.«arxiv-2412.18893».sec3A4GenSet`, `Papers.«arxiv-2412.18893».connected_sec3A4`,
  `Papers.«arxiv-2412.18893».isRegularOfDegree_three_sec3A4`,
  `Papers.«arxiv-2412.18893».diam_sec3A4`, `Papers.«arxiv-2412.18893».isDistanceBalanced_sec3A4`,
  `Papers.«arxiv-2412.18893».not_isLDistanceBalanced_two_sec3A4`,
  `Papers.«arxiv-2412.18893».isLDistanceBalanced_three_sec3A4`.
* `Papers.«arxiv-2412.18893».sec3S4GenSet`, `Papers.«arxiv-2412.18893».connected_sec3S4`,
  `Papers.«arxiv-2412.18893».isRegularOfDegree_three_sec3S4`,
  `Papers.«arxiv-2412.18893».diam_sec3S4`, `Papers.«arxiv-2412.18893».isDistanceBalanced_sec3S4`,
  `Papers.«arxiv-2412.18893».isLDistanceBalanced_two_sec3S4`,
  `Papers.«arxiv-2412.18893».not_isLDistanceBalanced_three_sec3S4`,
  `Papers.«arxiv-2412.18893».not_isLDistanceBalanced_four_sec3S4`.

## Source correspondence

`main.tex` (`arXiv:2412.18893`):
* Figure `\ref{F:Cay-n6-152}` (`main.tex:118, 121-224`): `fig1D6Graph`, `fig1D7Graph` and
  associated connectedness, $3$-regularity, cycle-edge, and cross-edge lemmas.
* Section 3 (`main.tex:519`): `sec3D9GenSet`, `connected_sec3D9`,
  `isRegularOfDegree_five_sec3D9`, `diam_sec3D9`, `isDistanceBalanced_sec3D9`,
  `not_isLDistanceBalanced_two_sec3D9`, `not_isLDistanceBalanced_three_sec3D9`.
* Section 3 (`main.tex:527`): `sec3A4GenSet`, `connected_sec3A4`,
  `isRegularOfDegree_three_sec3A4`, `diam_sec3A4`, `isDistanceBalanced_sec3A4`,
  `not_isLDistanceBalanced_two_sec3A4`, `isLDistanceBalanced_three_sec3A4`; and `sec3S4GenSet`,
  `connected_sec3S4`, `isRegularOfDegree_three_sec3S4`, `diam_sec3S4`,
  `isDistanceBalanced_sec3S4`, `isLDistanceBalanced_two_sec3S4`,
  `not_isLDistanceBalanced_three_sec3S4`, `not_isLDistanceBalanced_four_sec3S4`.

-/

public section

namespace Papers.arxiv_2412_18893

open DihedralGroup SimpleGraph
open scoped Pointwise

/-! ### 1. Figure 1 Concrete Cayley Graphs on $D_6$ and $D_7$ -/

section FigureOne

/-- The cubic Cayley graph $\mathrm{Cay}(D_6; \{a, a^5, ba^2\})$. -/
@[expose] def fig1D6Graph : SimpleGraph (DihedralGroup 6) :=
  mulCayley (typeOneGenSet 6 2)

/-- Definitional unfolding of `fig1D6Graph`. -/
theorem fig1D6Graph_def : fig1D6Graph = mulCayley (typeOneGenSet 6 2) := rfl

/-- The Cayley graph `fig1D6Graph` is connected. -/
theorem connected_fig1D6Graph : fig1D6Graph.Connected :=
  connected_cayleyTypeOne (by decide)

/-- Adjacency in `fig1D6Graph` is decidable. -/
instance instDecidableAdjFig1D6Graph : DecidableRel fig1D6Graph.Adj := fun u v ↦
  let _ : DecidablePred (· ∈ typeOneGenSet 6 2) := fun g ↦
    decidable_of_iff
      (g = DihedralGroup.r 1 ∨ g = DihedralGroup.r (-1) ∨ g = DihedralGroup.sr (2 : ZMod 6))
      (mem_typeOneGenSet_iff (by decide) g).symm
  decidable_of_iff (u ≠ v ∧ (u⁻¹ * v ∈ typeOneGenSet 6 2 ∨ v⁻¹ * u ∈ typeOneGenSet 6 2))
    (by rw [fig1D6Graph_def, mulCayley_adj])

/-- The Cayley graph `fig1D6Graph` is $3$-regular. -/
theorem isRegularOfDegree_three_fig1D6Graph [DecidableRel fig1D6Graph.Adj] :
    fig1D6Graph.IsRegularOfDegree 3 := by
  classical
  have hreg := isRegularOfDegree_three_cayleyTypeOne (n := 6) (r := 2) (by decide)
  intro x
  convert hreg x
  exact fig1D6Graph_def

/-- Rotation-coset cycle edges in `fig1D6Graph`: `a^i` is adjacent to `a^{i + 1}`. -/
theorem fig1D6Graph_adj_r_add (i : ZMod 6) :
    fig1D6Graph.Adj (DihedralGroup.r i) (DihedralGroup.r (i + 1)) :=
  cayleyTypeOne_adj_r_add (by decide) i

/-- Reflection-coset cycle edges in `fig1D6Graph`: `ba^i` is adjacent to `ba^{i + 1}`. -/
theorem fig1D6Graph_adj_sr_add (i : ZMod 6) :
    fig1D6Graph.Adj (DihedralGroup.sr i) (DihedralGroup.sr (i + 1)) :=
  cayleyTypeOne_adj_sr_add (by decide) i

/-- Cross-edges in `fig1D6Graph`: `a^i` is adjacent to `ba^{2 - i}`. -/
theorem fig1D6Graph_adj_r_sr (i : ZMod 6) :
    fig1D6Graph.Adj (DihedralGroup.r i) (DihedralGroup.sr ((2 : ZMod 6) - i)) :=
  cayleyTypeOne_adj_r_sr (by decide) i

/-- Explicit $6$-cycle edges on the rotation coset $V_1$ of `fig1D6Graph`. -/
theorem fig1D6Graph_rot_cycle_edges :
    fig1D6Graph.Adj 1 (aGen 6) ∧
      fig1D6Graph.Adj (aGen 6) (aGen 6 ^ 2) ∧
      fig1D6Graph.Adj (aGen 6 ^ 2) (aGen 6 ^ 3) ∧
      fig1D6Graph.Adj (aGen 6 ^ 3) (aGen 6 ^ 4) ∧
      fig1D6Graph.Adj (aGen 6 ^ 4) (aGen 6 ^ 5) ∧
      fig1D6Graph.Adj (aGen 6 ^ 5) 1 := by
  simp only [DihedralGroup.one_def, aGen_def, DihedralGroup.r_one_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fig1D6Graph_adj_r_add 0
  · convert fig1D6Graph_adj_r_add 1; decide
  · convert fig1D6Graph_adj_r_add 2; decide
  · convert fig1D6Graph_adj_r_add 3; decide
  · convert fig1D6Graph_adj_r_add 4; decide
  · convert fig1D6Graph_adj_r_add 5; decide

/-- Explicit $6$-cycle edges on the reflection coset $V_2$ of `fig1D6Graph`. -/
theorem fig1D6Graph_refl_cycle_edges :
    fig1D6Graph.Adj (bGen 6) (bGen 6 * aGen 6) ∧
      fig1D6Graph.Adj (bGen 6 * aGen 6) (bGen 6 * aGen 6 ^ 2) ∧
      fig1D6Graph.Adj (bGen 6 * aGen 6 ^ 2) (bGen 6 * aGen 6 ^ 3) ∧
      fig1D6Graph.Adj (bGen 6 * aGen 6 ^ 3) (bGen 6 * aGen 6 ^ 4) ∧
      fig1D6Graph.Adj (bGen 6 * aGen 6 ^ 4) (bGen 6 * aGen 6 ^ 5) ∧
      fig1D6Graph.Adj (bGen 6 * aGen 6 ^ 5) (bGen 6) := by
  simp only [bGen_def, aGen_def, DihedralGroup.r_one_pow, DihedralGroup.sr_mul_r, zero_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fig1D6Graph_adj_sr_add 0
  · convert fig1D6Graph_adj_sr_add 1; decide
  · convert fig1D6Graph_adj_sr_add 2; decide
  · convert fig1D6Graph_adj_sr_add 3; decide
  · convert fig1D6Graph_adj_sr_add 4; decide
  · convert fig1D6Graph_adj_sr_add 5; decide

/-- Explicit cross-edges between $V_1$ and $V_2$ in `fig1D6Graph`. -/
theorem fig1D6Graph_cross_edges :
    fig1D6Graph.Adj 1 (bGen 6 * aGen 6 ^ 2) ∧
      fig1D6Graph.Adj (aGen 6) (bGen 6 * aGen 6) ∧
      fig1D6Graph.Adj (aGen 6 ^ 2) (bGen 6) ∧
      fig1D6Graph.Adj (aGen 6 ^ 3) (bGen 6 * aGen 6 ^ 5) ∧
      fig1D6Graph.Adj (aGen 6 ^ 4) (bGen 6 * aGen 6 ^ 4) ∧
      fig1D6Graph.Adj (aGen 6 ^ 5) (bGen 6 * aGen 6 ^ 3) := by
  simp only [DihedralGroup.one_def, bGen_def, aGen_def, DihedralGroup.r_one_pow,
    DihedralGroup.sr_mul_r, zero_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert fig1D6Graph_adj_r_sr 0; decide
  · convert fig1D6Graph_adj_r_sr 1; decide
  · convert fig1D6Graph_adj_r_sr 2; decide
  · convert fig1D6Graph_adj_r_sr 3; decide
  · convert fig1D6Graph_adj_r_sr 4; decide
  · convert fig1D6Graph_adj_r_sr 5; decide

/-- The cubic Cayley graph $\mathrm{Cay}(D_7; \{a^3, a^4, ba^5\})$. -/
@[expose] def fig1D7Graph : SimpleGraph (DihedralGroup 7) :=
  mulCayley (typeTwoGenSet 7 3 5)

/-- Definitional unfolding of `fig1D7Graph`. -/
theorem fig1D7Graph_def : fig1D7Graph = mulCayley (typeTwoGenSet 7 3 5) := rfl

/-- The Cayley graph `fig1D7Graph` is connected. -/
theorem connected_fig1D7Graph : fig1D7Graph.Connected :=
  connected_cayleyTypeTwo (by decide) (by decide) (by decide)

/-- Adjacency in `fig1D7Graph` is decidable. -/
instance instDecidableAdjFig1D7Graph : DecidableRel fig1D7Graph.Adj := fun u v ↦
  let _ : DecidablePred (· ∈ typeTwoGenSet 7 3 5) := fun g ↦
    decidable_of_iff
      (g = DihedralGroup.r (3 : ZMod 7) ∨ g = DihedralGroup.r (-(3 : ZMod 7)) ∨
        g = DihedralGroup.sr (5 : ZMod 7))
      (mem_typeTwoGenSet_iff (by decide) g).symm
  decidable_of_iff (u ≠ v ∧ (u⁻¹ * v ∈ typeTwoGenSet 7 3 5 ∨ v⁻¹ * u ∈ typeTwoGenSet 7 3 5))
    (by rw [fig1D7Graph_def, mulCayley_adj])

/-- The Cayley graph `fig1D7Graph` is $3$-regular. -/
theorem isRegularOfDegree_three_fig1D7Graph [DecidableRel fig1D7Graph.Adj] :
    fig1D7Graph.IsRegularOfDegree 3 := by
  classical
  have hreg := isRegularOfDegree_three_cayleyTypeTwo (n := 7) (k := 3) (t := 5)
    (by decide) (by decide)
  intro x
  convert hreg x
  exact fig1D7Graph_def

private lemma fig1D7Graph_eq_mul_four :
    fig1D7Graph = mulCayley (typeTwoGenSet 7 3 (3 * 4)) := by
  rw [fig1D7Graph_def, typeTwoGenSet_congr_t (t' := 3 * 4) (by decide)]

/-- Rotation-coset cycle edges in `fig1D7Graph`: `a^{3i}` is adjacent to `a^{3(i + 1)}`. -/
theorem fig1D7Graph_adj_r_add (i : ZMod 7) :
    fig1D7Graph.Adj (DihedralGroup.r (i * 3)) (DihedralGroup.r ((i + 1) * 3)) := by
  rw [fig1D7Graph_eq_mul_four]
  simpa using cayleyTypeTwo_adj_r_add (n := 7) (k := 3) (r := 4) (by decide) (by decide) i

/-- Reflection-coset cycle edges in `fig1D7Graph`: `ba^{3i}` is adjacent to `ba^{3(i + 1)}`. -/
theorem fig1D7Graph_adj_sr_add (i : ZMod 7) :
    fig1D7Graph.Adj (DihedralGroup.sr (i * 3)) (DihedralGroup.sr ((i + 1) * 3)) := by
  rw [fig1D7Graph_eq_mul_four]
  simpa using cayleyTypeTwo_adj_sr_add (n := 7) (k := 3) (r := 4) (by decide) (by decide) i

/-- Cross-edges in `fig1D7Graph`: `a^{3i}` is adjacent to `ba^{3(4 - i)}`. -/
theorem fig1D7Graph_adj_r_sr (i : ZMod 7) :
    fig1D7Graph.Adj (DihedralGroup.r (i * 3)) (DihedralGroup.sr (((4 : ZMod 7) - i) * 3)) := by
  rw [fig1D7Graph_eq_mul_four]
  simpa using cayleyTypeTwo_adj_r_sr (n := 7) (k := 3) (r := 4) (by decide) (by decide) i

/-- Explicit $7$-cycle edges on the rotation coset $V_1$ of `fig1D7Graph`. -/
theorem fig1D7Graph_rot_cycle_edges :
    fig1D7Graph.Adj 1 (aGen 7 ^ 3) ∧
      fig1D7Graph.Adj (aGen 7 ^ 3) (aGen 7 ^ 6) ∧
      fig1D7Graph.Adj (aGen 7 ^ 6) (aGen 7 ^ 2) ∧
      fig1D7Graph.Adj (aGen 7 ^ 2) (aGen 7 ^ 5) ∧
      fig1D7Graph.Adj (aGen 7 ^ 5) (aGen 7) ∧
      fig1D7Graph.Adj (aGen 7) (aGen 7 ^ 4) ∧
      fig1D7Graph.Adj (aGen 7 ^ 4) 1 := by
  simp only [DihedralGroup.one_def, aGen_def, DihedralGroup.r_one_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert fig1D7Graph_adj_r_add 0 <;> decide
  · convert fig1D7Graph_adj_r_add 1 <;> decide
  · convert fig1D7Graph_adj_r_add 2 <;> decide
  · convert fig1D7Graph_adj_r_add 3 <;> decide
  · convert fig1D7Graph_adj_r_add 4 <;> decide
  · convert fig1D7Graph_adj_r_add 5 <;> decide
  · convert fig1D7Graph_adj_r_add 6 <;> decide

/-- Explicit $7$-cycle edges on the reflection coset $V_2$ of `fig1D7Graph`. -/
theorem fig1D7Graph_refl_cycle_edges :
    fig1D7Graph.Adj (bGen 7) (bGen 7 * aGen 7 ^ 3) ∧
      fig1D7Graph.Adj (bGen 7 * aGen 7 ^ 3) (bGen 7 * aGen 7 ^ 6) ∧
      fig1D7Graph.Adj (bGen 7 * aGen 7 ^ 6) (bGen 7 * aGen 7 ^ 2) ∧
      fig1D7Graph.Adj (bGen 7 * aGen 7 ^ 2) (bGen 7 * aGen 7 ^ 5) ∧
      fig1D7Graph.Adj (bGen 7 * aGen 7 ^ 5) (bGen 7 * aGen 7) ∧
      fig1D7Graph.Adj (bGen 7 * aGen 7) (bGen 7 * aGen 7 ^ 4) ∧
      fig1D7Graph.Adj (bGen 7 * aGen 7 ^ 4) (bGen 7) := by
  simp only [bGen_def, aGen_def, DihedralGroup.r_one_pow, DihedralGroup.sr_mul_r, zero_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert fig1D7Graph_adj_sr_add 0 <;> decide
  · convert fig1D7Graph_adj_sr_add 1 <;> decide
  · convert fig1D7Graph_adj_sr_add 2 <;> decide
  · convert fig1D7Graph_adj_sr_add 3 <;> decide
  · convert fig1D7Graph_adj_sr_add 4 <;> decide
  · convert fig1D7Graph_adj_sr_add 5 <;> decide
  · convert fig1D7Graph_adj_sr_add 6 <;> decide

/-- Explicit cross-edges between $V_1$ and $V_2$ in `fig1D7Graph`. -/
theorem fig1D7Graph_cross_edges :
    fig1D7Graph.Adj 1 (bGen 7 * aGen 7 ^ 5) ∧
      fig1D7Graph.Adj (aGen 7 ^ 3) (bGen 7 * aGen 7 ^ 2) ∧
      fig1D7Graph.Adj (aGen 7 ^ 6) (bGen 7 * aGen 7 ^ 6) ∧
      fig1D7Graph.Adj (aGen 7 ^ 2) (bGen 7 * aGen 7 ^ 3) ∧
      fig1D7Graph.Adj (aGen 7 ^ 5) (bGen 7) ∧
      fig1D7Graph.Adj (aGen 7) (bGen 7 * aGen 7 ^ 4) ∧
      fig1D7Graph.Adj (aGen 7 ^ 4) (bGen 7 * aGen 7) := by
  simp only [DihedralGroup.one_def, bGen_def, aGen_def, DihedralGroup.r_one_pow,
    DihedralGroup.sr_mul_r, zero_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert fig1D7Graph_adj_r_sr 0 <;> decide
  · convert fig1D7Graph_adj_r_sr 1 <;> decide
  · convert fig1D7Graph_adj_r_sr 2 <;> decide
  · convert fig1D7Graph_adj_r_sr 3 <;> decide
  · convert fig1D7Graph_adj_r_sr 4 <;> decide
  · convert fig1D7Graph_adj_r_sr 5 <;> decide
  · convert fig1D7Graph_adj_r_sr 6 <;> decide

end FigureOne

/-! ### 2. Finite Metric-Table Certification Helper -/

section FiniteCertification

private def dAt (d : List (List ℕ)) (i j : ℕ) : ℕ :=
  (d.getD i []).getD j 0

private def nbrsAt (nbrs : List (List ℕ)) (i : ℕ) : List ℕ :=
  nbrs.getD i []

private def checkTableDiag (N : ℕ) (d : List (List ℕ)) : Bool :=
  (List.range N).all fun i ↦ dAt d i i == 0

private def checkTableNbrLt (N : ℕ) (nbrs : List (List ℕ)) : Bool :=
  (List.range N).all fun i ↦ (nbrsAt nbrs i).all fun j ↦ j < N

private def checkTableStep (N : ℕ) (nbrs d : List (List ℕ)) : Bool :=
  (List.range N).all fun i ↦
    let rowI := d.getD i []
    (nbrsAt nbrs i).all fun j ↦
      let rowJ := d.getD j []
      (List.range N).all fun k ↦ rowI.getD k 0 ≤ rowJ.getD k 0 + 1

private def checkTableDesc (N : ℕ) (nbrs d : List (List ℕ)) : Bool :=
  (List.range N).all fun i ↦
    (List.range N).all fun j ↦
      i == j || (nbrsAt nbrs i).any fun k ↦ dAt d k j + 1 == dAt d i j

private def checkTableDiam (N D : ℕ) (d : List (List ℕ)) : Bool :=
  (List.range N).all fun i ↦
    (List.range N).all fun j ↦ dAt d i j ≤ D

private def closerCount (N : ℕ) (d : List (List ℕ)) (i j : ℕ) : ℕ :=
  (List.range N).countP fun k ↦ dAt d k i < dAt d k j

private def checkBalancedAt (N : ℕ) (d : List (List ℕ)) (i₀ ℓ : ℕ) : Bool :=
  (List.range N).all fun j ↦
    !(dAt d i₀ j == ℓ) || (closerCount N d i₀ j == closerCount N d j i₀)

private def checkCayleyAdj {M : Type*} [Mul M] [DecidableEq M] {N : ℕ}
    (f : Fin N → M) (gens : List M) (nbrs : List (List ℕ)) : Bool :=
  (List.range N).all fun i ↦
    if hi : i < N then
      let u := f ⟨i, hi⟩
      ((nbrsAt nbrs i).all fun j ↦
        if hj : j < N then gens.any fun s ↦ u * s == f ⟨j, hj⟩ else false) &&
      (gens.all fun s ↦
        (nbrsAt nbrs i).any fun j ↦
          if hj : j < N then u * s == f ⟨j, hj⟩ else false)
    else false

private lemma symm_set_of_gens {M : Type*} [Group M] {S : Set M} {gens : List M}
    (hS : ∀ g : M, g ∈ S ↔ g ∈ gens) (hinv : ∀ s ∈ gens, s⁻¹ ∈ gens) : S⁻¹ = S := by
  ext g
  rw [Set.mem_inv, hS, hS]
  exact ⟨fun hg ↦ by simpa using hinv g⁻¹ hg, fun hg ↦ hinv g hg⟩

private lemma adj_iff_mem_nbrs_of_check {M : Type*} [Group M] [DecidableEq M] {N : ℕ}
    (e : Fin N ≃ M) (f : Fin N → M) (he : ∀ i, e i = f i) {S : Set M} {gens : List M}
    (nbrs : List (List ℕ)) (hS : ∀ g : M, g ∈ S ↔ g ∈ gens) (h1 : (1 : M) ∉ gens)
    (hinv : ∀ s ∈ gens, s⁻¹ ∈ gens) (hchk : checkCayleyAdj f gens nbrs = true)
    (i j : Fin N) : (mulCayley S).Adj (e i) (e j) ↔ j.1 ∈ nbrsAt nbrs i.1 := by
  have h1S : (1 : M) ∉ S := fun h ↦ h1 ((hS 1).mp h)
  have hSinv : S⁻¹ = S := symm_set_of_gens hS hinv
  rw [mulCayley_adj_iff_mem_of_inv_eq h1S hSinv, hS]
  have hi := (List.all_eq_true.mp hchk) i.1 (List.mem_range.mpr i.2)
  dsimp only at hi
  split_ifs at hi with hi_lt
  have hi_eq : (⟨i.1, hi_lt⟩ : Fin N) = i := rfl
  simp only [hi_eq, Bool.and_eq_true] at hi
  rcases hi with ⟨hleft, hright⟩
  constructor
  · intro hmem
    have hs := (List.all_eq_true.mp hright) ((e i)⁻¹ * e j) hmem
    rw [List.any_eq_true] at hs
    obtain ⟨k, hk_mem, hk_eq⟩ := hs
    split_ifs at hk_eq with hk_lt
    simp only [beq_iff_eq, ← he i, ← he ⟨k, hk_lt⟩, mul_inv_cancel_left] at hk_eq
    have hidx : (⟨k, hk_lt⟩ : Fin N) = j := e.injective hk_eq.symm
    cases hidx
    exact hk_mem
  · intro hmem
    have hj := (List.all_eq_true.mp hleft) j.1 hmem
    split_ifs at hj with hj_lt
    have hj_eq : (⟨j.1, hj_lt⟩ : Fin N) = j := rfl
    rw [hj_eq, List.any_eq_true] at hj
    obtain ⟨s, hs_mem, hs_eq⟩ := hj
    simp only [beq_iff_eq, ← he i, ← he j] at hs_eq
    have heq : (e i)⁻¹ * e j = s := by rw [← hs_eq, inv_mul_cancel_left]
    rwa [heq]

private lemma walk_of_dAt {V : Type*} {G : SimpleGraph V} {N : ℕ} (e : Fin N ≃ V)
    (nbrs d : List (List ℕ)) (hadj : ∀ i j : Fin N, G.Adj (e i) (e j) ↔ j.1 ∈ nbrsAt nbrs i.1)
    (hdiag : checkTableDiag N d = true) (hnbr : checkTableNbrLt N nbrs = true)
    (hdesc : checkTableDesc N nbrs d = true) :
    ∀ (m : ℕ) (i j : Fin N), dAt d i.1 j.1 = m → ∃ p : G.Walk (e i) (e j), p.length = m
  | 0, i, j, hm => by
    by_cases hij : i = j
    · subst hij
      exact ⟨Walk.nil, rfl⟩
    · have hi := (List.all_eq_true.mp hdesc) i.1 (List.mem_range.mpr i.2)
      have hj := (List.all_eq_true.mp hi) j.1 (List.mem_range.mpr j.2)
      have hij_b : (i.1 == j.1) = false := beq_false_of_ne (Fin.val_ne_of_ne hij)
      rw [hij_b, Bool.false_or, List.any_eq_true] at hj
      obtain ⟨k, _, hk⟩ := hj
      simp only [beq_iff_eq] at hk
      omega
  | m + 1, i, j, hm => by
    have hij : i ≠ j := by
      rintro rfl
      have h0 := (List.all_eq_true.mp hdiag) i.1 (List.mem_range.mpr i.2)
      simp only [beq_iff_eq] at h0
      omega
    have hi := (List.all_eq_true.mp hdesc) i.1 (List.mem_range.mpr i.2)
    have hj := (List.all_eq_true.mp hi) j.1 (List.mem_range.mpr j.2)
    have hij_b : (i.1 == j.1) = false := beq_false_of_ne (Fin.val_ne_of_ne hij)
    rw [hij_b, Bool.false_or, List.any_eq_true] at hj
    obtain ⟨k, hk_mem, hk_eq⟩ := hj
    simp only [beq_iff_eq] at hk_eq
    have hk_lt : k < N := by
      have hni := (List.all_eq_true.mp hnbr) i.1 (List.mem_range.mpr i.2)
      simpa using (List.all_eq_true.mp hni) k hk_mem
    let k' : Fin N := ⟨k, hk_lt⟩
    have hadj_ik : G.Adj (e i) (e k') := (hadj i k').mpr hk_mem
    have hk_val : dAt d k'.1 j.1 = m := by change dAt d k j.1 = m; omega
    obtain ⟨q, hq⟩ := walk_of_dAt e nbrs d hadj hdiag hnbr hdesc m k' j hk_val
    exact ⟨Walk.cons hadj_ik q, by simp [hq]⟩

private lemma dAt_le_walk_length {V : Type*} {G : SimpleGraph V} {N : ℕ} (e : Fin N ≃ V)
    (nbrs d : List (List ℕ)) (hadj : ∀ i j : Fin N, G.Adj (e i) (e j) ↔ j.1 ∈ nbrsAt nbrs i.1)
    (hdiag : checkTableDiag N d = true) (hstep : checkTableStep N nbrs d = true) :
    ∀ {u v : V} (p : G.Walk u v), dAt d (e.symm u).1 (e.symm v).1 ≤ p.length
  | u, _, Walk.nil => by
    have h0 := (List.all_eq_true.mp hdiag) (e.symm u).1 (List.mem_range.mpr (e.symm u).2)
    simp only [beq_iff_eq] at h0
    omega
  | u, v, Walk.cons (v := w) hadj_uw q => by
    have ih := dAt_le_walk_length e nbrs d hadj hdiag hstep q
    have hmem : (e.symm w).1 ∈ nbrsAt nbrs (e.symm u).1 := by
      refine (hadj (e.symm u) (e.symm w)).mp ?_
      simpa using hadj_uw
    have hsi := (List.all_eq_true.mp hstep) (e.symm u).1 (List.mem_range.mpr (e.symm u).2)
    have hsj := (List.all_eq_true.mp hsi) (e.symm w).1 hmem
    have hsk := (List.all_eq_true.mp hsj) (e.symm v).1 (List.mem_range.mpr (e.symm v).2)
    simp only [decide_eq_true_eq] at hsk
    change dAt d (e.symm u).1 (e.symm v).1 ≤ dAt d (e.symm w).1 (e.symm v).1 + 1 at hsk
    rw [Walk.length_cons]
    omega

private lemma connected_of_table {V : Type*} {G : SimpleGraph V} {N : ℕ} [NeZero N]
    (e : Fin N ≃ V) (nbrs d : List (List ℕ))
    (hadj : ∀ i j : Fin N, G.Adj (e i) (e j) ↔ j.1 ∈ nbrsAt nbrs i.1)
    (hdiag : checkTableDiag N d = true) (hnbr : checkTableNbrLt N nbrs = true)
    (hdesc : checkTableDesc N nbrs d = true) : G.Connected := by
  refine connected_iff _ |>.mpr ⟨fun u v ↦ ?_, ⟨e 0⟩⟩
  obtain ⟨p, _⟩ := walk_of_dAt e nbrs d hadj hdiag hnbr hdesc (dAt d (e.symm u).1 (e.symm v).1)
    (e.symm u) (e.symm v) rfl
  exact ⟨p.copy (e.apply_symm_apply u) (e.apply_symm_apply v)⟩

private lemma edist_eq_dAt_of_table {V : Type*} {G : SimpleGraph V} {N : ℕ}
    (e : Fin N ≃ V) (nbrs d : List (List ℕ))
    (hadj : ∀ i j : Fin N, G.Adj (e i) (e j) ↔ j.1 ∈ nbrsAt nbrs i.1)
    (hdiag : checkTableDiag N d = true) (hnbr : checkTableNbrLt N nbrs = true)
    (hstep : checkTableStep N nbrs d = true) (hdesc : checkTableDesc N nbrs d = true)
    (i j : Fin N) : G.edist (e i) (e j) = (dAt d i.1 j.1 : ℕ∞) := by
  refine le_antisymm ?_ (le_iInf fun p ↦ ?_)
  · obtain ⟨p, hp⟩ := walk_of_dAt e nbrs d hadj hdiag hnbr hdesc (dAt d i.1 j.1) i j rfl
    exact (edist_le p).trans_eq (by simp [hp])
  · have hle := dAt_le_walk_length e nbrs d hadj hdiag hstep p
    simp only [e.symm_apply_apply] at hle
    exact (Nat.cast_le (α := ℕ∞)).mpr hle

private lemma dist_eq_dAt_of_table {V : Type*} {G : SimpleGraph V} {N : ℕ}
    (e : Fin N ≃ V) (nbrs d : List (List ℕ))
    (hadj : ∀ i j : Fin N, G.Adj (e i) (e j) ↔ j.1 ∈ nbrsAt nbrs i.1)
    (hdiag : checkTableDiag N d = true) (hnbr : checkTableNbrLt N nbrs = true)
    (hstep : checkTableStep N nbrs d = true) (hdesc : checkTableDesc N nbrs d = true)
    (i j : Fin N) : G.dist (e i) (e j) = dAt d i.1 j.1 := by
  rw [SimpleGraph.dist, edist_eq_dAt_of_table e nbrs d hadj hdiag hnbr hstep hdesc i j,
    ENat.toNat_natCast]

private lemma diam_eq_of_table {V : Type*} {G : SimpleGraph V} {N : ℕ} (D : ℕ)
    (e : Fin N ≃ V) (nbrs d : List (List ℕ))
    (hadj : ∀ i j : Fin N, G.Adj (e i) (e j) ↔ j.1 ∈ nbrsAt nbrs i.1)
    (hdiag : checkTableDiag N d = true) (hnbr : checkTableNbrLt N nbrs = true)
    (hstep : checkTableStep N nbrs d = true) (hdesc : checkTableDesc N nbrs d = true)
    (hdiam : checkTableDiam N D d = true) {i₀ j₀ : Fin N} (hwit : dAt d i₀.1 j₀.1 = D) :
    G.diam = D := by
  have hed_le : G.ediam ≤ D := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    have hi := (List.all_eq_true.mp hdiam) (e.symm u).1 (List.mem_range.mpr (e.symm u).2)
    have hj := (List.all_eq_true.mp hi) (e.symm v).1 (List.mem_range.mpr (e.symm v).2)
    simp only [decide_eq_true_eq] at hj
    have heq := edist_eq_dAt_of_table e nbrs d hadj hdiag hnbr hstep hdesc (e.symm u) (e.symm v)
    simp only [e.apply_symm_apply] at heq
    rw [heq]
    exact Nat.cast_le.mpr hj
  have hed_ge : (D : ℕ∞) ≤ G.ediam := by
    calc (D : ℕ∞) = (dAt d i₀.1 j₀.1 : ℕ∞) := by rw [hwit]
      _ = G.edist (e i₀) (e j₀) :=
        (edist_eq_dAt_of_table e nbrs d hadj hdiag hnbr hstep hdesc i₀ j₀).symm
      _ ≤ G.ediam := edist_le_ediam
  rw [SimpleGraph.diam, le_antisymm hed_le hed_ge, ENat.toNat_natCast]

private lemma card_filter_list_of_nodup {α : Type*} [DecidableEq α] (p : α → Bool) :
    ∀ l : List α, l.Nodup → (l.toFinset.filter fun x ↦ (p x : Prop)).card = l.countP p
  | [], _ => by simp
  | a :: l, hnod => by
    rw [List.nodup_cons] at hnod
    have ih := card_filter_list_of_nodup p l hnod.2
    rw [List.toFinset_cons, List.countP_cons]
    by_cases hpa : p a = true
    · have hnot : a ∉ l.toFinset.filter (fun x ↦ (p x : Prop)) := by
        simp [hnod.1]
      rw [Finset.filter_insert, ite_eq_left_iff.mpr (fun h ↦ (h hpa).elim),
        Finset.card_insert_of_notMem hnot, ih, hpa]
      simp
    · have hpa' : p a = false := Bool.eq_false_iff.mpr hpa
      rw [Finset.filter_insert, ite_eq_right_iff.mpr (by simp [hpa']), ih, hpa']
      simp

private lemma card_filter_fin_eq_countP (N : ℕ) (p : ℕ → Bool) :
    (Finset.univ.filter fun k : Fin N ↦ (p k.1 : Prop)).card = (List.range N).countP p := by
  have hbij : (Finset.univ.filter fun k : Fin N ↦ (p k.1 : Prop)).card =
      ((List.range N).toFinset.filter fun k ↦ (p k : Prop)).card := by
    refine Finset.card_bij (fun k _ ↦ k.1) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨List.mem_toFinset.mpr (List.mem_range.mpr k.2), hk.2⟩
    · intro k₁ _ k₂ _ heq
      exact Fin.ext heq
    · intro k hk
      rw [Finset.mem_filter, List.mem_toFinset, List.mem_range] at hk
      refine ⟨⟨k, hk.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩, rfl⟩
  exact hbij.trans (card_filter_list_of_nodup p (List.range N) List.nodup_range)

private lemma ncard_closerSet_eq_closerCount {V : Type*} {G : SimpleGraph V} {N : ℕ}
    [NeZero N] (e : Fin N ≃ V) (nbrs d : List (List ℕ))
    (hadj : ∀ i j : Fin N, G.Adj (e i) (e j) ↔ j.1 ∈ nbrsAt nbrs i.1)
    (hdiag : checkTableDiag N d = true) (hnbr : checkTableNbrLt N nbrs = true)
    (hstep : checkTableStep N nbrs d = true) (hdesc : checkTableDesc N nbrs d = true)
    (i j : Fin N) : (G.closerSet (e i) (e j)).ncard = closerCount N d i.1 j.1 := by
  have hconn : G.Connected := connected_of_table e nbrs d hadj hdiag hnbr hdesc
  let S₀ : Finset (Fin N) :=
    Finset.univ.filter fun k : Fin N ↦ (decide (dAt d k.1 i.1 < dAt d k.1 j.1) : Prop)
  have him : G.closerSet (e i) (e j) = e '' (S₀ : Set (Fin N)) := by
    ext w
    rw [hconn.mem_closerSet_iff, Set.mem_image]
    constructor
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S₀,
        decide_eq_true_eq]
      have hwi := dist_eq_dAt_of_table e nbrs d hadj hdiag hnbr hstep hdesc (e.symm w) i
      have hwj := dist_eq_dAt_of_table e nbrs d hadj hdiag hnbr hstep hdesc (e.symm w) j
      simp only [e.apply_symm_apply] at hwi hwj
      omega
    · rintro ⟨k, hk, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S₀,
        decide_eq_true_eq] at hk
      rw [dist_eq_dAt_of_table e nbrs d hadj hdiag hnbr hstep hdesc k i,
        dist_eq_dAt_of_table e nbrs d hadj hdiag hnbr hstep hdesc k j]
      exact hk
  rw [him, Set.ncard_image_of_injective _ e.injective, Set.ncard_coe_finset]
  exact card_filter_fin_eq_countP N fun k ↦ decide (dAt d k i.1 < dAt d k j.1)

private lemma isLDistanceBalanced_of_table {M : Type*} [Group M] {N : ℕ} (D ℓ : ℕ)
    [NeZero N] (e : Fin N ≃ M) {S : Set M} (nbrs d : List (List ℕ))
    (hadj : ∀ i j : Fin N, (mulCayley S).Adj (e i) (e j) ↔ j.1 ∈ nbrsAt nbrs i.1)
    (hdiag : checkTableDiag N d = true) (hnbr : checkTableNbrLt N nbrs = true)
    (hstep : checkTableStep N nbrs d = true) (hdesc : checkTableDesc N nbrs d = true)
    (hdiam : checkTableDiam N D d = true) {i_d j_d : Fin N} (hdw : dAt d i_d.1 j_d.1 = D)
    {i₀ : Fin N} (hi₀ : e i₀ = 1) (h1ℓ : 1 ≤ ℓ) (hℓD : ℓ ≤ D)
    (hbal : checkBalancedAt N d i₀.1 ℓ = true) : (mulCayley S).IsLDistanceBalanced ℓ := by
  have : Finite M := Finite.of_equiv (Fin N) e
  have hconn : (mulCayley S).Connected := connected_of_table e nbrs d hadj hdiag hnbr hdesc
  have hdiam_eq : (mulCayley S).diam = D :=
    diam_eq_of_table D e nbrs d hadj hdiag hnbr hstep hdesc hdiam hdw
  have hed : (ℓ : ℕ∞) ≤ (mulCayley S).ediam := by
    have : Nonempty M := hconn.nonempty
    rw [← natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hconn), hdiam_eq]
    exact Nat.cast_le.mpr hℓD
  refine (mulCayley.isLDistanceBalanced_iff S ℓ).mpr ⟨hconn, h1ℓ, hed, fun y hy ↦ ?_⟩
  rw [areDistanceBalanced_iff_ncard_eq]
  let j : Fin N := e.symm y
  have hdy : dAt d i₀.1 j.1 = ℓ := by
    have heq := edist_eq_dAt_of_table e nbrs d hadj hdiag hnbr hstep hdesc i₀ j
    rw [hi₀, show e j = y from e.apply_symm_apply y, hy] at heq
    exact Nat.cast_injective heq.symm
  have hchk := (List.all_eq_true.mp hbal) j.1 (List.mem_range.mpr j.2)
  rw [show (dAt d i₀.1 j.1 == ℓ) = true from beq_iff_eq.mpr hdy] at hchk
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hchk
  have hL := ncard_closerSet_eq_closerCount e nbrs d hadj hdiag hnbr hstep hdesc i₀ j
  have hR := ncard_closerSet_eq_closerCount e nbrs d hadj hdiag hnbr hstep hdesc j i₀
  rw [hi₀, show e j = y from e.apply_symm_apply y] at hL hR
  omega

private lemma not_isLDistanceBalanced_of_table {M : Type*} [Group M] {N : ℕ} (ℓ : ℕ)
    [NeZero N] (e : Fin N ≃ M) {S : Set M} (nbrs d : List (List ℕ))
    (hadj : ∀ i j : Fin N, (mulCayley S).Adj (e i) (e j) ↔ j.1 ∈ nbrsAt nbrs i.1)
    (hdiag : checkTableDiag N d = true) (hnbr : checkTableNbrLt N nbrs = true)
    (hstep : checkTableStep N nbrs d = true) (hdesc : checkTableDesc N nbrs d = true)
    {i₀ j₀ : Fin N} (hi₀ : e i₀ = 1) (hℓ : dAt d i₀.1 j₀.1 = ℓ)
    (hne : closerCount N d i₀.1 j₀.1 ≠ closerCount N d j₀.1 i₀.1) :
    ¬ (mulCayley S).IsLDistanceBalanced ℓ := by
  have : Finite M := Finite.of_equiv (Fin N) e
  have hdist : (mulCayley S).dist 1 (e j₀) = ℓ := by
    have heq := dist_eq_dAt_of_table e nbrs d hadj hdiag hnbr hstep hdesc i₀ j₀
    rw [hi₀] at heq
    exact heq.trans hℓ
  have hL := ncard_closerSet_eq_closerCount e nbrs d hadj hdiag hnbr hstep hdesc i₀ j₀
  have hR := ncard_closerSet_eq_closerCount e nbrs d hadj hdiag hnbr hstep hdesc j₀ i₀
  rw [hi₀] at hL hR
  exact not_isLDistanceBalanced_of_ncard_ne hdist (by omega)

private noncomputable def equivOfList {M : Type*} [Fintype M] {N : ℕ}
    (elems : List M) (hlen : elems.length = N) (hnodup : elems.Nodup)
    (hcard : Fintype.card M = N) : Fin N ≃ M :=
  let f : Fin N → M := fun i ↦ elems[i.1]'(by rw [hlen]; exact i.2)
  have hinj : Function.Injective f := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard]⟩
  Equiv.ofBijective f hbij

end FiniteCertification

/-! ### 3. Section 3 Concrete Examples ($D_9$, $A_4$, and $S_4$) -/

section SectionThreeD9

/-- Generating set $S = \{a^3, a^6, b, ba^2, ba^3\}$ for the $5$-regular Cayley graph on $D_9$. -/
@[expose] def sec3D9GenSet : Set (DihedralGroup 9) :=
  {aGen 9 ^ 3, aGen 9 ^ 6, bGen 9, bGen 9 * aGen 9 ^ 2, bGen 9 * aGen 9 ^ 3}

/-- Definitional unfolding of `sec3D9GenSet`. -/
theorem sec3D9GenSet_def :
    sec3D9GenSet = {aGen 9 ^ 3, aGen 9 ^ 6, bGen 9, bGen 9 * aGen 9 ^ 2, bGen 9 * aGen 9 ^ 3} :=
  rfl

private def d9Gens : List (DihedralGroup 9) :=
  [DihedralGroup.r 3, DihedralGroup.r 6, DihedralGroup.sr 0, DihedralGroup.sr 2,
    DihedralGroup.sr 3]

private lemma mem_sec3D9GenSet_iff (g : DihedralGroup 9) : g ∈ sec3D9GenSet ↔ g ∈ d9Gens := by
  simp [sec3D9GenSet_def, d9Gens, bGen_def, aGen_pow]

private def d9OfFin (i : Fin 18) : DihedralGroup 9 :=
  if i.1 < 9 then DihedralGroup.r (i.1 : ZMod 9)
  else DihedralGroup.sr ((i.1 - 9 : ℕ) : ZMod 9)

private def finOfD9 : DihedralGroup 9 → Fin 18
  | DihedralGroup.r k => ⟨ZMod.val k, Nat.lt_trans (ZMod.val_lt k) (by decide)⟩
  | DihedralGroup.sr k => ⟨9 + ZMod.val k, Nat.add_lt_add_left (ZMod.val_lt k) 9⟩

private def d9Equiv : Fin 18 ≃ DihedralGroup 9 where
  toFun := d9OfFin
  invFun := finOfD9
  left_inv i := by
    dsimp [d9OfFin, finOfD9]
    split_ifs with h
    · exact Fin.ext (ZMod.val_natCast_of_lt h)
    · have hlt : i.1 - 9 < 9 :=
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.isLt
      apply Fin.ext
      change 9 + ZMod.val ((i.1 - 9 : ℕ) : ZMod 9) = i.1
      rw [ZMod.val_natCast_of_lt hlt]
      exact Nat.add_sub_of_le (Nat.le_of_not_lt h)
  right_inv g := by
    rcases g with k | k
    · dsimp [d9OfFin, finOfD9]
      split_ifs with h
      · exact congrArg DihedralGroup.r (ZMod.natCast_zmod_val k)
      · exact (h (ZMod.val_lt k)).elim
    · dsimp [d9OfFin, finOfD9]
      split_ifs with h
      · exact (Nat.not_lt_of_ge (Nat.le_add_right 9 _) h).elim
      · rw [Nat.add_sub_cancel_left]
        exact congrArg DihedralGroup.sr (ZMod.natCast_zmod_val k)

private def d9Nbrs : List (List ℕ) :=
  [[3, 6, 9, 11, 12], [4, 7, 17, 10, 11], [5, 8, 16, 9, 10], [6, 0, 15, 17, 9],
   [7, 1, 14, 16, 17], [8, 2, 13, 15, 16], [0, 3, 12, 14, 15], [1, 4, 11, 13, 14],
   [2, 5, 10, 12, 13], [12, 15, 0, 2, 3], [13, 16, 8, 1, 2], [14, 17, 7, 0, 1],
   [15, 9, 6, 8, 0], [16, 10, 5, 7, 8], [17, 11, 4, 6, 7], [9, 12, 3, 5, 6], [10, 13, 2, 4, 5],
   [11, 14, 1, 3, 4]]

private def d9Dist : List (List ℕ) :=
  [ [0, 2, 2, 1, 3, 3, 1, 2, 2, 1, 3, 1, 1, 3, 2, 2, 3, 2],
    [2, 0, 2, 2, 1, 3, 3, 1, 2, 3, 1, 1, 3, 2, 2, 3, 2, 1],
    [2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 3, 2, 2, 3, 2, 1, 3],
    [1, 2, 2, 0, 2, 2, 1, 3, 3, 1, 3, 2, 2, 3, 2, 1, 3, 1],
    [3, 1, 2, 2, 0, 2, 2, 1, 3, 3, 2, 2, 3, 2, 1, 3, 1, 1],
    [3, 3, 1, 2, 2, 0, 2, 2, 1, 2, 2, 3, 2, 1, 3, 1, 1, 3],
    [1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 2, 1, 3, 1, 1, 3, 2],
    [2, 1, 3, 3, 1, 2, 2, 0, 2, 3, 2, 1, 3, 1, 1, 3, 2, 2],
    [2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 3],
    [1, 3, 1, 1, 3, 2, 2, 3, 2, 0, 2, 2, 1, 3, 3, 1, 2, 2],
    [3, 1, 1, 3, 2, 2, 3, 2, 1, 2, 0, 2, 2, 1, 3, 3, 1, 2],
    [1, 1, 3, 2, 2, 3, 2, 1, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1],
    [1, 3, 2, 2, 3, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 3, 3],
    [3, 2, 2, 3, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 3],
    [2, 2, 3, 2, 1, 3, 1, 1, 3, 3, 3, 1, 2, 2, 0, 2, 2, 1],
    [2, 3, 2, 1, 3, 1, 1, 3, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2],
    [3, 2, 1, 3, 1, 1, 3, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2],
    [2, 1, 3, 1, 1, 3, 2, 2, 3, 2, 2, 1, 3, 3, 1, 2, 2, 0] ]

private lemma d9_adj_iff (i j : Fin 18) :
    (mulCayley sec3D9GenSet).Adj (d9Equiv i) (d9Equiv j) ↔ j.1 ∈ nbrsAt d9Nbrs i.1 :=
  adj_iff_mem_nbrs_of_check d9Equiv d9OfFin (fun _ ↦ rfl) d9Nbrs mem_sec3D9GenSet_iff
    (by decide) (by decide) (by decide) i j

/-- The Cayley graph `mulCayley sec3D9GenSet` on $D_9$ is connected. -/
theorem connected_sec3D9 : (mulCayley sec3D9GenSet).Connected :=
  connected_of_table d9Equiv d9Nbrs d9Dist d9_adj_iff (by decide) (by decide) (by decide)

/-- Adjacency in `mulCayley sec3D9GenSet` is decidable. -/
instance instDecidableAdjSec3D9 : DecidableRel (mulCayley sec3D9GenSet).Adj := fun u v ↦
  let _ : DecidablePred (· ∈ sec3D9GenSet) := fun g ↦
    decidable_of_iff
      (g = aGen 9 ^ 3 ∨ g = aGen 9 ^ 6 ∨ g = bGen 9 ∨ g = bGen 9 * aGen 9 ^ 2 ∨
        g = bGen 9 * aGen 9 ^ 3)
      (by rw [sec3D9GenSet_def]; simp)
  decidable_of_iff (u ≠ v ∧ (u⁻¹ * v ∈ sec3D9GenSet ∨ v⁻¹ * u ∈ sec3D9GenSet))
    (mulCayley_adj sec3D9GenSet u v).symm

/-- The Cayley graph `mulCayley sec3D9GenSet` on $D_9$ is $5$-regular. -/
theorem isRegularOfDegree_five_sec3D9 [DecidableRel (mulCayley sec3D9GenSet).Adj] :
    (mulCayley sec3D9GenSet).IsRegularOfDegree 5 := by
  classical
  have h1 : (1 : DihedralGroup 9) ∉ sec3D9GenSet := by
    rw [mem_sec3D9GenSet_iff]; decide
  have hinv : sec3D9GenSet⁻¹ = sec3D9GenSet :=
    symm_set_of_gens mem_sec3D9GenSet_iff (by decide)
  have hcard : sec3D9GenSet.ncard = 5 := by
    have hset : sec3D9GenSet = (d9Gens.toFinset : Set (DihedralGroup 9)) := by
      ext g; simp [mem_sec3D9GenSet_iff]
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup (by decide)]
    decide
  have hreg := isRegularOfDegree_mulCayley_ncard h1 hinv
  rw [hcard] at hreg
  intro x
  have heq := hreg x
  convert heq

/-- The Cayley graph `mulCayley sec3D9GenSet` on $D_9$ has diameter `3`. -/
theorem diam_sec3D9 : (mulCayley sec3D9GenSet).diam = 3 :=
  diam_eq_of_table 3 d9Equiv d9Nbrs d9Dist d9_adj_iff (by decide) (by decide) (by decide)
    (by decide) (by decide) (i₀ := 0) (j₀ := 4) (by decide)

/-- The Cayley graph `mulCayley sec3D9GenSet` on $D_9$ is distance-balanced ($1$-distance-balanced).
-/
theorem isDistanceBalanced_sec3D9 : (mulCayley sec3D9GenSet).IsDistanceBalanced :=
  mulCayley_isDistanceBalanced connected_sec3D9

/-- The Cayley graph `mulCayley sec3D9GenSet` on $D_9$ is not $2$-distance-balanced (witnessed by
`(1, a)`). -/
theorem not_isLDistanceBalanced_two_sec3D9 : ¬ (mulCayley sec3D9GenSet).IsLDistanceBalanced 2 :=
  not_isLDistanceBalanced_of_table 2 d9Equiv d9Nbrs d9Dist d9_adj_iff (by decide) (by decide)
    (by decide) (by decide) (i₀ := 0) (j₀ := 1) rfl (by decide) (by decide)

/-- The Cayley graph `mulCayley sec3D9GenSet` on $D_9$ is not $3$-distance-balanced (witnessed by
`(1, a^4)`). -/
theorem not_isLDistanceBalanced_three_sec3D9 : ¬ (mulCayley sec3D9GenSet).IsLDistanceBalanced 3 :=
  not_isLDistanceBalanced_of_table 3 d9Equiv d9Nbrs d9Dist d9_adj_iff (by decide) (by decide)
    (by decide) (by decide) (i₀ := 0) (j₀ := 4) rfl (by decide) (by decide)

end SectionThreeD9

section SectionThreeA4

/-- Generating set $S = \{(0\;1\;2), (0\;2\;1), (0\;1)(2\;3)\}$ for the cubic Cayley graph on
$A_4$. -/
@[expose] def sec3A4GenSet : Set (alternatingGroup (Fin 4)) :=
  {⟨c[0, 1, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
   ⟨c[0, 2, 1], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
   ⟨c[0, 1] * c[2, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩}

/-- Definitional unfolding of `sec3A4GenSet`. -/
theorem sec3A4GenSet_def :
    sec3A4GenSet =
      {⟨c[0, 1, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
       ⟨c[0, 2, 1], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
       ⟨c[0, 1] * c[2, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩} :=
  rfl

private def a4Gens : List (alternatingGroup (Fin 4)) :=
  [⟨c[0, 1, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
   ⟨c[0, 2, 1], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
   ⟨c[0, 1] * c[2, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩]

private lemma mem_sec3A4GenSet_iff (g : alternatingGroup (Fin 4)) :
    g ∈ sec3A4GenSet ↔ g ∈ a4Gens := by
  simp [sec3A4GenSet_def, a4Gens]

private def a4Elems : List (alternatingGroup (Fin 4)) :=
  [ ⟨1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
    ⟨c[1, 2, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
    ⟨c[1, 3, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
    ⟨c[0, 1] * c[2, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
    ⟨c[0, 1, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
    ⟨c[0, 1, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
    ⟨c[0, 2, 1], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
    ⟨c[0, 2, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
    ⟨c[0, 2] * c[1, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
    ⟨c[0, 3, 1], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
    ⟨c[0, 3, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
    ⟨c[0, 3] * c[1, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩ ]

private lemma a4Elems_length : a4Elems.length = 12 := by decide

private def a4OfFin (i : Fin 12) : alternatingGroup (Fin 4) :=
  a4Elems[i.1]'(by rw [a4Elems_length]; exact i.2)

private noncomputable def a4Equiv : Fin 12 ≃ alternatingGroup (Fin 4) :=
  equivOfList a4Elems a4Elems_length (by decide) (by
    rw [card_alternatingGroup]
    decide)

private def a4Nbrs : List (List ℕ) :=
  [[4, 6, 3], [8, 9, 6], [10, 3, 9], [2, 10, 0], [6, 0, 7], [11, 7, 10], [0, 4, 1], [5, 11, 4],
   [9, 1, 11], [1, 8, 2], [3, 2, 5], [7, 5, 8]]

private def a4Dist : List (List ℕ) :=
  [ [0, 2, 2, 1, 1, 3, 1, 2, 3, 3, 2, 3],
    [2, 0, 2, 3, 2, 3, 1, 3, 1, 1, 3, 2],
    [2, 2, 0, 1, 3, 2, 3, 3, 2, 1, 1, 3],
    [1, 3, 1, 0, 2, 2, 2, 3, 3, 2, 1, 3],
    [1, 2, 3, 2, 0, 2, 1, 1, 3, 3, 3, 2],
    [3, 3, 2, 2, 2, 0, 3, 1, 2, 3, 1, 1],
    [1, 1, 3, 2, 1, 3, 0, 2, 2, 2, 3, 3],
    [2, 3, 3, 3, 1, 1, 2, 0, 2, 3, 2, 1],
    [3, 1, 2, 3, 3, 2, 2, 2, 0, 1, 3, 1],
    [3, 1, 1, 2, 3, 3, 2, 3, 1, 0, 2, 2],
    [2, 3, 1, 1, 3, 1, 3, 2, 3, 2, 0, 2],
    [3, 2, 3, 3, 2, 1, 3, 1, 1, 2, 2, 0] ]

private lemma a4_adj_iff (i j : Fin 12) :
    (mulCayley sec3A4GenSet).Adj (a4Equiv i) (a4Equiv j) ↔ j.1 ∈ nbrsAt a4Nbrs i.1 :=
  adj_iff_mem_nbrs_of_check a4Equiv a4OfFin (fun _ ↦ rfl) a4Nbrs mem_sec3A4GenSet_iff
    (by decide) (by decide) (by decide) i j

/-- The Cayley graph `mulCayley sec3A4GenSet` on $A_4$ is connected. -/
theorem connected_sec3A4 : (mulCayley sec3A4GenSet).Connected :=
  connected_of_table a4Equiv a4Nbrs a4Dist a4_adj_iff (by decide) (by decide) (by decide)

/-- Adjacency in `mulCayley sec3A4GenSet` is decidable. -/
instance instDecidableAdjSec3A4 : DecidableRel (mulCayley sec3A4GenSet).Adj := fun u v ↦
  let _ : DecidablePred (· ∈ sec3A4GenSet) := fun g ↦
    decidable_of_iff
      (g = ⟨c[0, 1, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩ ∨
        g = ⟨c[0, 2, 1], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩ ∨
        g = ⟨c[0, 1] * c[2, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩)
      (by rw [sec3A4GenSet_def]; simp)
  decidable_of_iff (u ≠ v ∧ (u⁻¹ * v ∈ sec3A4GenSet ∨ v⁻¹ * u ∈ sec3A4GenSet))
    (mulCayley_adj sec3A4GenSet u v).symm

/-- The Cayley graph `mulCayley sec3A4GenSet` on $A_4$ is $3$-regular. -/
theorem isRegularOfDegree_three_sec3A4 [DecidableRel (mulCayley sec3A4GenSet).Adj] :
    (mulCayley sec3A4GenSet).IsRegularOfDegree 3 := by
  classical
  have h1 : (1 : alternatingGroup (Fin 4)) ∉ sec3A4GenSet := by
    rw [mem_sec3A4GenSet_iff]; decide
  have hinv : sec3A4GenSet⁻¹ = sec3A4GenSet :=
    symm_set_of_gens mem_sec3A4GenSet_iff (by decide)
  have hcard : sec3A4GenSet.ncard = 3 := by
    have hset : sec3A4GenSet = (a4Gens.toFinset : Set (alternatingGroup (Fin 4))) := by
      ext g; simp [mem_sec3A4GenSet_iff]
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup (by decide)]
    decide
  have hreg := isRegularOfDegree_mulCayley_ncard h1 hinv
  rw [hcard] at hreg
  intro x
  have heq := hreg x
  convert heq

/-- The Cayley graph `mulCayley sec3A4GenSet` on $A_4$ has diameter `3`. -/
theorem diam_sec3A4 : (mulCayley sec3A4GenSet).diam = 3 :=
  diam_eq_of_table 3 a4Equiv a4Nbrs a4Dist a4_adj_iff (by decide) (by decide) (by decide)
    (by decide) (by decide) (i₀ := 0) (j₀ := 5) (by decide)

/-- The Cayley graph `mulCayley sec3A4GenSet` on $A_4$ is distance-balanced ($1$-distance-balanced).
-/
theorem isDistanceBalanced_sec3A4 : (mulCayley sec3A4GenSet).IsDistanceBalanced :=
  mulCayley_isDistanceBalanced connected_sec3A4

/-- The Cayley graph `mulCayley sec3A4GenSet` on $A_4$ is not $2$-distance-balanced (witnessed by
`(1, c[1, 2, 3])`). -/
theorem not_isLDistanceBalanced_two_sec3A4 : ¬ (mulCayley sec3A4GenSet).IsLDistanceBalanced 2 :=
  not_isLDistanceBalanced_of_table 2 a4Equiv a4Nbrs a4Dist a4_adj_iff (by decide) (by decide)
    (by decide) (by decide) (i₀ := 0) (j₀ := 1) rfl (by decide) (by decide)

/-- The Cayley graph `mulCayley sec3A4GenSet` on $A_4$ is $3$-distance-balanced. -/
theorem isLDistanceBalanced_three_sec3A4 : (mulCayley sec3A4GenSet).IsLDistanceBalanced 3 :=
  isLDistanceBalanced_of_table 3 3 a4Equiv a4Nbrs a4Dist a4_adj_iff (by decide) (by decide)
    (by decide) (by decide) (by decide) (i_d := 0) (j_d := 5) (by decide) (i₀ := 0) rfl
    (by decide) (by decide) (by decide)

end SectionThreeA4

section SectionThreeS4

/-- Generating set $S = \{(0\;1), (1\;3), (0\;1)(2\;3)\}$ for the cubic Cayley graph on $S_4$. -/
@[expose] def sec3S4GenSet : Set (Equiv.Perm (Fin 4)) :=
  {c[0, 1], c[1, 3], c[0, 1] * c[2, 3]}

/-- Definitional unfolding of `sec3S4GenSet`. -/
theorem sec3S4GenSet_def : sec3S4GenSet = {c[0, 1], c[1, 3], c[0, 1] * c[2, 3]} := rfl

private def s4Gens : List (Equiv.Perm (Fin 4)) :=
  [c[0, 1], c[1, 3], c[0, 1] * c[2, 3]]

private lemma mem_sec3S4GenSet_iff (g : Equiv.Perm (Fin 4)) : g ∈ sec3S4GenSet ↔ g ∈ s4Gens := by
  simp [sec3S4GenSet_def, s4Gens]

private def s4Elems : List (Equiv.Perm (Fin 4)) :=
  [ 1, c[2, 3], c[1, 2], c[1, 2, 3], c[1, 3, 2], c[1, 3], c[0, 1], c[0, 1] * c[2, 3], c[0, 1, 2],
    c[0, 1, 2, 3], c[0, 1, 3, 2], c[0, 1, 3], c[0, 2, 1], c[0, 2, 3, 1], c[0, 2], c[0, 2, 3],
    c[0, 2] * c[1, 3], c[0, 2, 1, 3], c[0, 3, 2, 1], c[0, 3, 1], c[0, 3, 2], c[0, 3],
    c[0, 3, 1, 2], c[0, 3] * c[1, 2] ]

private lemma s4Elems_length : s4Elems.length = 24 := by decide

private def s4OfFin (i : Fin 24) : Equiv.Perm (Fin 4) :=
  s4Elems[i.1]'(by rw [s4Elems_length]; exact i.2)

private noncomputable def s4Equiv : Fin 24 ≃ Equiv.Perm (Fin 4) :=
  equivOfList s4Elems s4Elems_length (by decide) (by rw [Fintype.card_perm]; decide)

private def s4Nbrs : List (List ℕ) :=
  [[6, 5, 7], [7, 3, 6], [12, 4, 13], [13, 1, 12], [18, 2, 19], [19, 0, 18], [0, 11, 1],
   [1, 9, 0], [14, 10, 15], [15, 7, 14], [20, 8, 21], [21, 6, 20], [2, 17, 3], [3, 15, 2],
   [8, 16, 9], [9, 13, 8], [22, 14, 23], [23, 12, 22], [4, 23, 5], [5, 21, 4], [10, 22, 11],
   [11, 19, 10], [16, 20, 17], [17, 18, 16]]

private def s4Dist : List (List ℕ) :=
  [ [0, 2, 4, 3, 3, 1, 1, 1, 4, 2, 4, 2, 4, 4, 3, 3, 4, 4, 2, 2, 3, 3, 4, 3],
    [2, 0, 3, 1, 4, 3, 1, 1, 4, 2, 4, 2, 2, 2, 3, 3, 4, 3, 4, 4, 3, 3, 4, 4],
    [4, 3, 0, 2, 1, 3, 4, 4, 3, 3, 4, 4, 1, 1, 4, 2, 4, 2, 2, 2, 4, 3, 3, 3],
    [3, 1, 2, 0, 3, 4, 2, 2, 3, 3, 4, 3, 1, 1, 4, 2, 4, 2, 4, 4, 4, 4, 3, 3],
    [3, 4, 1, 3, 0, 2, 4, 4, 4, 4, 3, 3, 2, 2, 4, 3, 3, 3, 1, 1, 4, 2, 4, 2],
    [1, 3, 3, 4, 2, 0, 2, 2, 4, 3, 3, 3, 4, 4, 4, 4, 3, 3, 1, 1, 4, 2, 4, 2],
    [1, 1, 4, 2, 4, 2, 0, 2, 4, 3, 3, 1, 3, 3, 4, 4, 4, 4, 3, 3, 2, 2, 3, 4],
    [1, 1, 4, 2, 4, 2, 2, 0, 3, 1, 4, 3, 3, 3, 2, 2, 3, 4, 3, 3, 4, 4, 4, 4],
    [4, 4, 3, 3, 4, 4, 4, 3, 0, 2, 1, 3, 4, 2, 1, 1, 2, 4, 4, 3, 2, 2, 3, 3],
    [2, 2, 3, 3, 4, 3, 3, 1, 2, 0, 3, 4, 4, 2, 1, 1, 2, 4, 4, 4, 4, 4, 3, 3],
    [4, 4, 4, 4, 3, 3, 3, 4, 1, 3, 0, 2, 4, 3, 2, 2, 3, 3, 4, 2, 1, 1, 2, 4],
    [2, 2, 4, 3, 3, 3, 1, 3, 3, 4, 2, 0, 4, 4, 4, 4, 3, 3, 4, 2, 1, 1, 2, 4],
    [4, 2, 1, 1, 2, 4, 3, 3, 4, 4, 4, 4, 0, 2, 4, 3, 3, 1, 3, 3, 3, 4, 2, 2],
    [4, 2, 1, 1, 2, 4, 3, 3, 2, 2, 3, 4, 2, 0, 3, 1, 4, 3, 3, 3, 4, 4, 4, 4],
    [3, 3, 4, 4, 4, 4, 4, 2, 1, 1, 2, 4, 4, 3, 0, 2, 1, 3, 3, 4, 3, 3, 2, 2],
    [3, 3, 2, 2, 3, 4, 4, 2, 1, 1, 2, 4, 3, 1, 2, 0, 3, 4, 4, 4, 3, 3, 4, 4],
    [4, 4, 4, 4, 3, 3, 4, 3, 2, 2, 3, 3, 3, 4, 1, 3, 0, 2, 2, 4, 2, 4, 1, 1],
    [4, 3, 2, 2, 3, 3, 4, 4, 4, 4, 3, 3, 1, 3, 3, 4, 2, 0, 2, 4, 2, 4, 1, 1],
    [2, 4, 2, 4, 1, 1, 3, 3, 4, 4, 4, 4, 3, 3, 3, 4, 2, 2, 0, 2, 4, 3, 3, 1],
    [2, 4, 2, 4, 1, 1, 3, 3, 3, 4, 2, 2, 3, 3, 4, 4, 4, 4, 2, 0, 3, 1, 4, 3],
    [3, 3, 4, 4, 4, 4, 2, 4, 2, 4, 1, 1, 3, 4, 3, 3, 2, 2, 4, 3, 0, 2, 1, 3],
    [3, 3, 3, 4, 2, 2, 2, 4, 2, 4, 1, 1, 4, 4, 3, 3, 4, 4, 3, 1, 2, 0, 3, 4],
    [4, 4, 3, 3, 4, 4, 3, 4, 3, 3, 2, 2, 2, 4, 2, 4, 1, 1, 3, 4, 1, 3, 0, 2],
    [3, 4, 3, 3, 2, 2, 4, 4, 3, 3, 4, 4, 2, 4, 2, 4, 1, 1, 1, 3, 3, 4, 2, 0] ]

private lemma s4_adj_iff (i j : Fin 24) :
    (mulCayley sec3S4GenSet).Adj (s4Equiv i) (s4Equiv j) ↔ j.1 ∈ nbrsAt s4Nbrs i.1 :=
  adj_iff_mem_nbrs_of_check s4Equiv s4OfFin (fun _ ↦ rfl) s4Nbrs mem_sec3S4GenSet_iff
    (by decide) (by decide) (by decide) i j

/-- The Cayley graph `mulCayley sec3S4GenSet` on $S_4$ is connected. -/
theorem connected_sec3S4 : (mulCayley sec3S4GenSet).Connected :=
  connected_of_table s4Equiv s4Nbrs s4Dist s4_adj_iff (by decide) (by decide) (by decide)

/-- Adjacency in `mulCayley sec3S4GenSet` is decidable. -/
instance instDecidableAdjSec3S4 : DecidableRel (mulCayley sec3S4GenSet).Adj := fun u v ↦
  let _ : DecidablePred (· ∈ sec3S4GenSet) := fun g ↦
    decidable_of_iff
      (g = c[0, 1] ∨ g = c[1, 3] ∨ g = c[0, 1] * c[2, 3])
      (by rw [sec3S4GenSet_def]; simp)
  decidable_of_iff (u ≠ v ∧ (u⁻¹ * v ∈ sec3S4GenSet ∨ v⁻¹ * u ∈ sec3S4GenSet))
    (mulCayley_adj sec3S4GenSet u v).symm

/-- The Cayley graph `mulCayley sec3S4GenSet` on $S_4$ is $3$-regular. -/
theorem isRegularOfDegree_three_sec3S4 [DecidableRel (mulCayley sec3S4GenSet).Adj] :
    (mulCayley sec3S4GenSet).IsRegularOfDegree 3 := by
  classical
  have h1 : (1 : Equiv.Perm (Fin 4)) ∉ sec3S4GenSet := by
    rw [mem_sec3S4GenSet_iff]; decide
  have hinv : sec3S4GenSet⁻¹ = sec3S4GenSet :=
    symm_set_of_gens mem_sec3S4GenSet_iff (by decide)
  have hcard : sec3S4GenSet.ncard = 3 := by
    have hset : sec3S4GenSet = (s4Gens.toFinset : Set (Equiv.Perm (Fin 4))) := by
      ext g; simp [mem_sec3S4GenSet_iff]
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup (by decide)]
    decide
  have hreg := isRegularOfDegree_mulCayley_ncard h1 hinv
  rw [hcard] at hreg
  intro x
  have heq := hreg x
  convert heq

/-- The Cayley graph `mulCayley sec3S4GenSet` on $S_4$ has diameter `4`. -/
theorem diam_sec3S4 : (mulCayley sec3S4GenSet).diam = 4 :=
  diam_eq_of_table 4 s4Equiv s4Nbrs s4Dist s4_adj_iff (by decide) (by decide) (by decide)
    (by decide) (by decide) (i₀ := 0) (j₀ := 2) (by decide)

/-- The Cayley graph `mulCayley sec3S4GenSet` on $S_4$ is distance-balanced ($1$-distance-balanced).
-/
theorem isDistanceBalanced_sec3S4 : (mulCayley sec3S4GenSet).IsDistanceBalanced :=
  mulCayley_isDistanceBalanced connected_sec3S4

/-- The Cayley graph `mulCayley sec3S4GenSet` on $S_4$ is $2$-distance-balanced. -/
theorem isLDistanceBalanced_two_sec3S4 : (mulCayley sec3S4GenSet).IsLDistanceBalanced 2 :=
  isLDistanceBalanced_of_table 4 2 s4Equiv s4Nbrs s4Dist s4_adj_iff (by decide) (by decide)
    (by decide) (by decide) (by decide) (i_d := 0) (j_d := 2) (by decide) (i₀ := 0) rfl
    (by decide) (by decide) (by decide)

/-- The Cayley graph `mulCayley sec3S4GenSet` on $S_4$ is not $3$-distance-balanced (witnessed by
`(1, c[1, 2, 3])`). -/
theorem not_isLDistanceBalanced_three_sec3S4 : ¬ (mulCayley sec3S4GenSet).IsLDistanceBalanced 3 :=
  not_isLDistanceBalanced_of_table 3 s4Equiv s4Nbrs s4Dist s4_adj_iff (by decide) (by decide)
    (by decide) (by decide) (i₀ := 0) (j₀ := 3) rfl (by decide) (by decide)

/-- The Cayley graph `mulCayley sec3S4GenSet` on $S_4$ is not $4$-distance-balanced (witnessed by
`(1, c[0, 1, 2])`). -/
theorem not_isLDistanceBalanced_four_sec3S4 : ¬ (mulCayley sec3S4GenSet).IsLDistanceBalanced 4 :=
  not_isLDistanceBalanced_of_table 4 s4Equiv s4Nbrs s4Dist s4_adj_iff (by decide) (by decide)
    (by decide) (by decide) (i₀ := 0) (j₀ := 8) rfl (by decide) (by decide)

end SectionThreeS4

end Papers.arxiv_2412_18893
