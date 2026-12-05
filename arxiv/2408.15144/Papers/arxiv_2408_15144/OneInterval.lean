module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "Unions of intervals in codes
   based on powers of sets", arXiv:2408.15144, https://arxiv.org/abs/2408.15144, DOI:
   https://doi.org/10.1016/j.ejc.2026.104350. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Papers.arxiv_2408_15144.Defs

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Linarith

/-!
# Single-Interval Set-Power Codes, Graph-Codes, and Odd-Cycle Obstructions

This module formalizes the single-interval results, the interval-clique graph-code theorem, and the
linear-dependence and odd-cycle obstruction remarks under standard Lean axioms for Thomas Karam,
*"Unions of intervals in codes based on powers of sets"* (`arXiv:2408.15144`).

## Main declarations

* **Four-square interval alternation and symmetric grid functions**: `pairVec`, `pairGridSet`,
  `setPow_Icc_two_sdiff_right`, `setPow_Icc_succ_two_sdiff_right`,
  `setIndicator_four_square_interval`, `symGridSubspace`, `symGridPairBasis`,
  `symGridSquareIntervalBasis`, `finrank_symGridSubspace`,
  `linearIndependent_setIndicator_square_subinterval`, `isBipartite_oneIntervalSquareGraph`.
* **Single-interval set-power codes**: `exists_code_no_interval_pow_symmDiff`,
  `exists_code_no_interval_pow_symmDiff_full`, `exists_code_no_Icc_pow_symmDiff`.
* **Interval-clique graph-codes**: `cliqueGraphOn`, `cliqueGraphOn_adj`, `edgeSet_cliqueGraphOn`,
  `exists_graph_code_no_interval_clique_symmDiff`,
  `exists_graph_code_no_interval_clique_symmDiff_eq_half`,
  `exists_fin_graph_code_no_interval_clique_symmDiff`.
* **Linear-dependence and odd-cycle obstructions**:
  `setIndicator_union_sub_disjoint_eq_zero`, `not_linearIndependent_setIndicator_subinterval`,
  `setIndicator_three_disjoint_squares_eq_zero`, `powerInclusionGraph`,
  `sevenCycleSet`, `sevenCycleWalk_isCycle_powerInclusionGraph`,
  `not_isBipartite_powerInclusionGraph`, `not_isBipartite_twoIntervalSquareGraph`.

## Source correspondence

* Section 2, Theorem on powers of single intervals: `exists_code_no_interval_pow_symmDiff`,
  `exists_code_no_interval_pow_symmDiff_full`, `exists_code_no_Icc_pow_symmDiff`.
* Section 2, Proof of linear independence on $\mathrm{Sym}([n]^2)$: `pairGridSet`,
  `setPow_Icc_two_sdiff_right`, `setPow_Icc_succ_two_sdiff_right`,
  `setIndicator_four_square_interval`, `symGridSubspace`, `symGridPairBasis`,
  `symGridSquareIntervalBasis`, `finrank_symGridSubspace`,
  `linearIndependent_setIndicator_square_subinterval`, `isBipartite_oneIntervalSquareGraph`.
* Section 2, Theorem on graph-codes avoiding interval cliques: `cliqueGraphOn`,
  `exists_graph_code_no_interval_clique_symmDiff`,
  `exists_graph_code_no_interval_clique_symmDiff_eq_half`,
  `exists_fin_graph_code_no_interval_clique_symmDiff`.
* Section 2, Concluding remarks on $d = 1$, three disjoint sets, and the explicit $7$-cycle in
  $[3]^2$: `setIndicator_union_sub_disjoint_eq_zero`,
  `not_linearIndependent_setIndicator_subinterval`, `setIndicator_three_disjoint_squares_eq_zero`,
  `powerInclusionGraph`, `sevenCycleSet`, `sevenCycleWalk_isCycle_powerInclusionGraph`,
  `not_isBipartite_powerInclusionGraph`, `not_isBipartite_twoIntervalSquareGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_15144

/-! ### 1. Ordered Pairs, Symmetrized Pair Sets, and Four-Square Alternation -/

/-- Ordered pair `(a, b)` as a `Fin 2 → ℕ` tuple with coordinates `a` at `0` and `b` at `1`. -/
def pairVec (a b : ℕ) : Fin 2 → ℕ := Fin.cases a fun _ ↦ b

/-- Definitional expansion of `pairVec`. -/
theorem pairVec_def (a b : ℕ) : pairVec a b = Fin.cases a fun _ ↦ b := by rfl

/-- Coordinate `0` of `pairVec a b` is `a`. -/
@[simp, grind =] theorem pairVec_zero (a b : ℕ) : pairVec a b 0 = a := by rfl

/-- Coordinate `1` of `pairVec a b` is `b`. -/
@[simp, grind =] theorem pairVec_one (a b : ℕ) : pairVec a b 1 = b := by rfl

private lemma fin2_ext_iff {x y : Fin 2 → ℕ} : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  refine ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1⟩, fun ⟨h0, h1⟩ ↦ funext fun i ↦ ?_⟩
  fin_cases i <;> assumption

/-- Any `Fin 2 → ℕ` tuple equals `pairVec (x 0) (x 1)`. -/
@[simp] theorem pairVec_eta (x : Fin 2 → ℕ) : pairVec (x 0) (x 1) = x :=
  fin2_ext_iff.mpr ⟨rfl, rfl⟩

/-- Equality of `pairVec` tuples holds iff both coordinates match. -/
@[simp] theorem pairVec_inj {a₁ b₁ a₂ b₂ : ℕ} :
    pairVec a₁ b₁ = pairVec a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  rw [fin2_ext_iff, pairVec_zero, pairVec_one, pairVec_zero, pairVec_one]

/-- Membership of `pairVec a b` in `setPow S 2` holds iff `a ∈ S` and `b ∈ S`. -/
@[grind =] theorem pairVec_mem_setPow {S : Finset ℕ} {a b : ℕ} :
    pairVec a b ∈ setPow S 2 ↔ a ∈ S ∧ b ∈ S := by
  rw [mem_setPow]
  refine ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨ha, hb⟩ i ↦ ?_⟩
  fin_cases i <;> assumption

/-- Membership of `pairVec a b` in `grid n 2` holds iff `a ∈ intervalOne n` and
`b ∈ intervalOne n`. -/
@[grind =] theorem pairVec_mem_grid {n a b : ℕ} :
    pairVec a b ∈ grid n 2 ↔ a ∈ intervalOne n ∧ b ∈ intervalOne n := by
  rw [← setPow_intervalOne, pairVec_mem_setPow]

/-- Coordinate swap `(x 0, x 1) ↦ (x 1, x 0)` on `Fin 2 → ℕ`. -/
def swapFin2 (x : Fin 2 → ℕ) : Fin 2 → ℕ := pairVec (x 1) (x 0)

/-- Definitional expansion of `swapFin2`. -/
theorem swapFin2_def (x : Fin 2 → ℕ) : swapFin2 x = pairVec (x 1) (x 0) := by rfl

/-- Coordinate `0` of `swapFin2 x` is `x 1`. -/
@[simp, grind =] theorem swapFin2_zero (x : Fin 2 → ℕ) : swapFin2 x 0 = x 1 := by rfl

/-- Coordinate `1` of `swapFin2 x` is `x 0`. -/
@[simp, grind =] theorem swapFin2_one (x : Fin 2 → ℕ) : swapFin2 x 1 = x 0 := by rfl

/-- `swapFin2` is an involution on `Fin 2 → ℕ`. -/
@[simp] theorem swapFin2_swapFin2 (x : Fin 2 → ℕ) : swapFin2 (swapFin2 x) = x :=
  fin2_ext_iff.mpr ⟨rfl, rfl⟩

/-- `swapFin2` swaps the arguments of `pairVec`. -/
@[simp] theorem swapFin2_pairVec (a b : ℕ) : swapFin2 (pairVec a b) = pairVec b a := by rfl

/-- `swapFin2 x ∈ setPow S 2` holds iff `x ∈ setPow S 2`. -/
theorem swapFin2_mem_setPow_iff {S : Finset ℕ} {x : Fin 2 → ℕ} :
    swapFin2 x ∈ setPow S 2 ↔ x ∈ setPow S 2 := by
  rw [mem_setPow, mem_setPow]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩ <;> fin_cases i
  · exact h 1
  · exact h 0
  · exact h 1
  · exact h 0

/-- `swapFin2 x ∈ grid n 2` holds iff `x ∈ grid n 2`. -/
theorem swapFin2_mem_grid_iff {n : ℕ} {x : Fin 2 → ℕ} :
    swapFin2 x ∈ grid n 2 ↔ x ∈ grid n 2 := by
  rw [← setPow_intervalOne, swapFin2_mem_setPow_iff]

/-- The symmetrized two-point subset `{(a, b), (b, a)}` in `Fin 2 → ℕ` (singleton if `a = b`). -/
def pairGridSet (a b : ℕ) : Finset (Fin 2 → ℕ) := {pairVec a b, pairVec b a}

/-- Definitional expansion of `pairGridSet`. -/
theorem pairGridSet_def (a b : ℕ) : pairGridSet a b = {pairVec a b, pairVec b a} := by rfl

/-- Membership in `pairGridSet a b` holds iff `x` has coordinates `(a, b)` or `(b, a)`. -/
@[simp, grind =] theorem mem_pairGridSet {a b : ℕ} {x : Fin 2 → ℕ} :
    x ∈ pairGridSet a b ↔ (x 0 = a ∧ x 1 = b) ∨ (x 0 = b ∧ x 1 = a) := by
  rw [pairGridSet_def, Finset.mem_insert, Finset.mem_singleton, fin2_ext_iff, fin2_ext_iff]
  simp only [pairVec_zero, pairVec_one]

/-- Symmetry of `pairGridSet` in its two arguments. -/
theorem pairGridSet_comm (a b : ℕ) : pairGridSet a b = pairGridSet b a := by
  ext x; simp only [mem_pairGridSet, or_comm]

/-- On the diagonal `a = b`, `pairGridSet a a` coincides with `setPow {a} 2`. -/
@[simp] theorem pairGridSet_self (a : ℕ) : pairGridSet a a = setPow {a} 2 := by
  ext x; rw [mem_pairGridSet, mem_setPow]
  simp only [or_self, Finset.mem_singleton]
  refine ⟨fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1⟩⟩

/-- `pairGridSet a b` is invariant under `swapFin2`. -/
theorem swapFin2_mem_pairGridSet_iff {a b : ℕ} {x : Fin 2 → ℕ} :
    swapFin2 x ∈ pairGridSet a b ↔ x ∈ pairGridSet a b := by
  simp only [mem_pairGridSet, swapFin2_zero, swapFin2_one]; tauto

/-- When `a, b ∈ intervalOne n`, `pairGridSet a b ⊆ grid n 2`. -/
theorem pairGridSet_subset_grid {n a b : ℕ} (ha : a ∈ intervalOne n) (hb : b ∈ intervalOne n) :
    pairGridSet a b ⊆ grid n 2 := by
  intro x hx; rw [mem_grid]
  rcases mem_pairGridSet.mp hx with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    (intro i; fin_cases i <;> simp [h0, h1, ha, hb])

/-- Upper-right border decomposition `[a, b]^2 \ [a, b - 1]^2` for `1 ≤ a ≤ b`. -/
theorem setPow_Icc_two_sdiff_right {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    setPow (Finset.Icc a b) 2 \ setPow (Finset.Icc a (b - 1)) 2 =
      ((Finset.Icc a b).image fun i ↦ pairVec i b) ∪
        ((Finset.Icc a b).image fun j ↦ pairVec b j) := by
  ext x
  simp only [Finset.mem_sdiff, mem_setPow, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨h_in, h_out⟩
    have h0 := h_in 0; have h1 := h_in 1
    by_cases hx1 : x 1 = b
    · exact Or.inl ⟨x 0, h0, fin2_ext_iff.mpr ⟨rfl, hx1.symm⟩⟩
    · have hx0 : x 0 = b := by
        by_contra hx0
        refine h_out fun k ↦ ?_
        fin_cases k
        · exact ⟨h0.1, by change x 0 ≤ b - 1; omega⟩
        · exact ⟨h1.1, by change x 1 ≤ b - 1; omega⟩
      exact Or.inr ⟨x 1, h1, fin2_ext_iff.mpr ⟨hx0.symm, rfl⟩⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · refine ⟨fun k ↦ by fin_cases k <;> simp [hi, hab], fun h_in ↦ ?_⟩
      have h1 := h_in 1; simp only [pairVec_one] at h1; omega
    · refine ⟨fun k ↦ by fin_cases k <;> simp [hj, hab], fun h_in ↦ ?_⟩
      have h0 := h_in 0; simp only [pairVec_zero] at h0; omega

/-- Upper-right border decomposition `[a + 1, b]^2 \ [a + 1, b - 1]^2` for `1 ≤ a`. -/
theorem setPow_Icc_succ_two_sdiff_right {a b : ℕ} (ha : 1 ≤ a) :
    setPow (Finset.Icc (a + 1) b) 2 \ setPow (Finset.Icc (a + 1) (b - 1)) 2 =
      ((Finset.Icc (a + 1) b).image fun i ↦ pairVec i b) ∪
        ((Finset.Icc (a + 1) b).image fun j ↦ pairVec b j) := by
  by_cases hab : a + 1 ≤ b
  · exact setPow_Icc_two_sdiff_right (by omega) hab
  · have hemp1 : Finset.Icc (a + 1) b = ∅ := Finset.Icc_eq_empty hab
    have hemp2 : Finset.Icc (a + 1) (b - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp1, hemp2, setPow_empty_of_pos (by decide : 1 ≤ 2)]; simp

/-- Four-square inclusion-exclusion identity for set indicators over any commutative ring `R`:
for `1 ≤ a ≤ b`, alternating the indicators of `[a, b]^2`, `[a, b - 1]^2`, `[a + 1, b]^2`, and
`[a + 1, b - 1]^2` isolates `setIndicator R (pairGridSet a b)`. -/
theorem setIndicator_four_square_interval (R : Type*) [CommRing R] {a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) :
    setIndicator R (setPow (Finset.Icc a b) 2) -
        setIndicator R (setPow (Finset.Icc a (b - 1)) 2) -
        setIndicator R (setPow (Finset.Icc (a + 1) b) 2) +
        setIndicator R (setPow (Finset.Icc (a + 1) (b - 1)) 2) =
      setIndicator R (pairGridSet a b) := by
  have hsub1 : setPow (Finset.Icc a (b - 1)) 2 ⊆ setPow (Finset.Icc a b) 2 :=
    setPow_mono (Finset.Icc_subset_Icc_right (Nat.sub_le b 1))
  have hsub2 : setPow (Finset.Icc (a + 1) (b - 1)) 2 ⊆ setPow (Finset.Icc (a + 1) b) 2 :=
    setPow_mono (Finset.Icc_subset_Icc_right (Nat.sub_le b 1))
  let D₁ := setPow (Finset.Icc a b) 2 \ setPow (Finset.Icc a (b - 1)) 2
  let D₂ := setPow (Finset.Icc (a + 1) b) 2 \ setPow (Finset.Icc (a + 1) (b - 1)) 2
  have hDsub : D₂ ⊆ D₁ := by
    intro x hx; rw [Finset.mem_sdiff] at hx ⊢
    refine ⟨setPow_mono (Finset.Icc_subset_Icc_left (Nat.le_succ a)) hx.1, fun hx_in ↦ hx.2 ?_⟩
    rw [mem_setPow] at hx_in ⊢; intro i
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (mem_setPow.mp hx.1 i)).1,
      (Finset.mem_Icc.mp (hx_in i)).2⟩
  have hsdiff : D₁ \ D₂ = pairGridSet a b := by
    ext x
    simp only [D₁, D₂, setPow_Icc_two_sdiff_right ha hab, setPow_Icc_succ_two_sdiff_right ha,
      Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, mem_pairGridSet,
      fin2_ext_iff, pairVec_zero, pairVec_one]
    constructor
    · rintro ⟨(⟨k, ⟨hka, hkb⟩, h0, h1⟩ | ⟨k, ⟨hka, hkb⟩, h0, h1⟩), hnot⟩
      · have hkeq : k = a := by
          by_contra hne; exact hnot (Or.inl ⟨k, ⟨by omega, hkb⟩, h0, h1⟩)
        exact Or.inl ⟨h0.symm.trans hkeq, h1.symm⟩
      · have hkeq : k = a := by
          by_contra hne; exact hnot (Or.inr ⟨k, ⟨by omega, hkb⟩, h0, h1⟩)
        exact Or.inr ⟨h0.symm, h1.symm.trans hkeq⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨Or.inl ⟨x 0, ⟨le_rfl, hab⟩, rfl, rfl⟩, ?_⟩
        rintro (⟨m, ⟨hm1, _⟩, rfl, _⟩ | ⟨m, ⟨hm1, _⟩, _, rfl⟩) <;> omega
      · refine ⟨Or.inr ⟨x 1, ⟨le_rfl, hab⟩, rfl, rfl⟩, ?_⟩
        rintro (⟨m, ⟨hm1, _⟩, rfl, _⟩ | ⟨m, ⟨hm1, _⟩, _, rfl⟩) <;> omega
  calc
    setIndicator R (setPow (Finset.Icc a b) 2) -
        setIndicator R (setPow (Finset.Icc a (b - 1)) 2) -
        setIndicator R (setPow (Finset.Icc (a + 1) b) 2) +
        setIndicator R (setPow (Finset.Icc (a + 1) (b - 1)) 2)
      = (setIndicator R (setPow (Finset.Icc a b) 2) -
          setIndicator R (setPow (Finset.Icc a (b - 1)) 2)) -
          (setIndicator R (setPow (Finset.Icc (a + 1) b) 2) -
          setIndicator R (setPow (Finset.Icc (a + 1) (b - 1)) 2)) := by abel
    _ = setIndicator R D₁ - setIndicator R D₂ := by
          rw [← setIndicator_sdiff R hsub1, ← setIndicator_sdiff R hsub2]
    _ = setIndicator R (D₁ \ D₂) := (setIndicator_sdiff R hDsub).symm
    _ = setIndicator R (pairGridSet a b) := by rw [hsdiff]

/-! ### 2. The Symmetric Space $\mathrm{Sym}([n]^2)$ and Square-Interval Basis -/

/-- The `R`-submodule $\mathrm{Sym}([n]^2)$ inside `(Fin 2 → ℕ) → R` of functions supported on
`grid n 2` invariant under `swapFin2`. -/
def symGridSubspace (R : Type*) [CommRing R] (n : ℕ) : Submodule R ((Fin 2 → ℕ) → R) where
  carrier := {u | (∀ x, x ∉ grid n 2 → u x = 0) ∧ ∀ x ∈ grid n 2, u (swapFin2 x) = u x}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  add_mem' {u v} hu hv :=
    ⟨fun x hx ↦ by simp [hu.1 x hx, hv.1 x hx],
     fun x hx ↦ by simp [hu.2 x hx, hv.2 x hx]⟩
  smul_mem' c {u} hu :=
    ⟨fun x hx ↦ by simp [hu.1 x hx],
     fun x hx ↦ by simp [hu.2 x hx]⟩

/-- Membership in `symGridSubspace R n`. -/
@[simp, grind =] theorem mem_symGridSubspace {R : Type*} [CommRing R] {n : ℕ}
    {u : (Fin 2 → ℕ) → R} :
    u ∈ symGridSubspace R n ↔
      (∀ x, x ∉ grid n 2 → u x = 0) ∧ ∀ x ∈ grid n 2, u (swapFin2 x) = u x := by rfl

/-- Every function in `symGridSubspace R n` satisfies `u (swapFin2 x) = u x` everywhere. -/
theorem symGridSubspace_swap {R : Type*} [CommRing R] {n : ℕ} {u : (Fin 2 → ℕ) → R}
    (hu : u ∈ symGridSubspace R n) (x : Fin 2 → ℕ) : u (swapFin2 x) = u x := by
  by_cases hx : x ∈ grid n 2
  · exact hu.2 x hx
  · have hswap : swapFin2 x ∉ grid n 2 := by rwa [swapFin2_mem_grid_iff]
    rw [hu.1 (swapFin2 x) hswap, hu.1 x hx]

/-- For `S ⊆ intervalOne n`, `setIndicator R (setPow S 2)` lies in `symGridSubspace R n`. -/
theorem setIndicator_setPow_two_mem_symGridSubspace (R : Type*) [CommRing R] {n : ℕ}
    {S : Finset ℕ} (hS : S ⊆ intervalOne n) :
    setIndicator R (setPow S 2) ∈ symGridSubspace R n := by
  rw [mem_symGridSubspace]
  refine ⟨fun x hx ↦ setIndicator_of_notMem R fun hxS ↦ hx (setPow_subset_grid hS hxS),
    fun x _ ↦ ?_⟩
  simp only [setIndicator_apply, swapFin2_mem_setPow_iff]

/-- For `a, b ∈ intervalOne n`, `setIndicator R (pairGridSet a b) ∈ symGridSubspace R n`. -/
theorem setIndicator_pairGridSet_mem_symGridSubspace (R : Type*) [CommRing R] {n a b : ℕ}
    (ha : a ∈ intervalOne n) (hb : b ∈ intervalOne n) :
    setIndicator R (pairGridSet a b) ∈ symGridSubspace R n := by
  rw [mem_symGridSubspace]
  refine ⟨fun x hx ↦ setIndicator_of_notMem R fun hxp ↦ hx (pairGridSet_subset_grid ha hb hxp),
    fun x _ ↦ ?_⟩
  simp only [setIndicator_apply, swapFin2_mem_pairGridSet_iff]

/-- Index finset `{(a, b) ∈ [n] × [n] | a ≤ b}` parameterizing unordered pairs in `[n]`. -/
def upperTriPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (intervalOne n ×ˢ intervalOne n).filter fun p ↦ p.1 ≤ p.2

/-- Definitional expansion of `upperTriPairs`. -/
theorem upperTriPairs_def (n : ℕ) :
    upperTriPairs n = (intervalOne n ×ˢ intervalOne n).filter fun p ↦ p.1 ≤ p.2 := by rfl

/-- Membership in `upperTriPairs n` holds iff `1 ≤ p.1 ≤ p.2 ≤ n`. -/
@[simp, grind =] theorem mem_upperTriPairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ upperTriPairs n ↔ 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n := by
  rw [upperTriPairs_def, Finset.mem_filter, Finset.mem_product, mem_intervalOne, mem_intervalOne]
  omega

/-- Explicit equivalence `upperTriPairs n ≃ subintervalFamily n` via `(a, b) ↦ Finset.Icc a b`. -/
def upperTriPairsEquivSubintervalFamily (n : ℕ) :
    upperTriPairs n ≃ subintervalFamily n where
  toFun p :=
    ⟨Finset.Icc p.1.1 p.1.2,
      mem_subintervalFamily.mpr
        (isSubinterval_Icc (mem_upperTriPairs.mp p.2).1
          (mem_upperTriPairs.mp p.2).2.1 (mem_upperTriPairs.mp p.2).2.2)⟩
  invFun I :=
    ⟨(I.1.min' (mem_subintervalFamily.mp I.2).nonempty,
      I.1.max' (mem_subintervalFamily.mp I.2).nonempty), by
      have hI := mem_subintervalFamily.mp I.2
      have hne := hI.nonempty
      have hmin := mem_intervalOne.mp (hI.subset_intervalOne (I.1.min'_mem hne))
      have hmax := mem_intervalOne.mp (hI.subset_intervalOne (I.1.max'_mem hne))
      exact mem_upperTriPairs.mpr ⟨hmin.1, I.1.min'_le _ (I.1.max'_mem hne), hmax.2⟩⟩
  left_inv p := by
    obtain ⟨⟨a, b⟩, hp⟩ := p
    obtain ⟨ha, hab, hbn⟩ := mem_upperTriPairs.mp hp
    ext <;> dsimp
    · exact le_antisymm (Finset.min'_le _ a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))
        (Finset.le_min' _ _ _ fun x hx ↦ (Finset.mem_Icc.mp hx).1)
    · exact le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ (Finset.mem_Icc.mp hx).2)
        (Finset.le_max' _ b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))
  right_inv I := by
    ext x
    have hI := mem_subintervalFamily.mp I.2
    obtain ⟨a, b, ha, hab, hbn, hIeq⟩ := isSubinterval_iff_exists_Icc.mp hI
    dsimp; have hne := hI.nonempty
    have hmin : I.1.min' hne = a := by
      have hmin_mem : I.1.min' hne ∈ Finset.Icc a b := hIeq ▸ I.1.min'_mem hne
      have ha_mem : a ∈ I.1 := hIeq ▸ Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
      exact le_antisymm (I.1.min'_le a ha_mem) (Finset.mem_Icc.mp hmin_mem).1
    have hmax : I.1.max' hne = b := by
      have hmax_mem : I.1.max' hne ∈ Finset.Icc a b := hIeq ▸ I.1.max'_mem hne
      have hb_mem : b ∈ I.1 := hIeq ▸ Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
      exact le_antisymm (Finset.mem_Icc.mp hmax_mem).2 (I.1.le_max' b hb_mem)
    rw [hmin, hmax, hIeq]

/-- Forward action of `upperTriPairsEquivSubintervalFamily n` on underlying finsets. -/
@[simp] theorem upperTriPairsEquivSubintervalFamily_apply_coe {n : ℕ} (p : upperTriPairs n) :
    ((upperTriPairsEquivSubintervalFamily n p : subintervalFamily n) : Finset ℕ) =
      Finset.Icc p.1.1 p.1.2 := by rfl

/-- `upperTriPairs n` has cardinality `n * (n + 1) / 2`. -/
@[simp] theorem card_upperTriPairs (n : ℕ) : (upperTriPairs n).card = n * (n + 1) / 2 := by
  rw [← Fintype.card_coe, Fintype.card_congr (upperTriPairsEquivSubintervalFamily n),
    Fintype.card_coe, card_subintervalFamily]

/-- Symmetrized-pair basis vector `setIndicator R (pairGridSet p.1.1 p.1.2)` in
`symGridSubspace R n`. -/
def symGridPairVec (R : Type*) [CommRing R] (n : ℕ) (p : upperTriPairs n) :
    symGridSubspace R n :=
  ⟨setIndicator R (pairGridSet p.1.1 p.1.2), by
    obtain ⟨ha, hab, hbn⟩ := mem_upperTriPairs.mp p.2
    exact setIndicator_pairGridSet_mem_symGridSubspace R
      (mem_intervalOne.mpr ⟨ha, hab.trans hbn⟩) (mem_intervalOne.mpr ⟨ha.trans hab, hbn⟩)⟩

/-- Coercion of `symGridPairVec R n p` to `(Fin 2 → ℕ) → R`. -/
@[simp] theorem symGridPairVec_coe (R : Type*) [CommRing R] (n : ℕ) (p : upperTriPairs n) :
    (symGridPairVec R n p : (Fin 2 → ℕ) → R) = setIndicator R (pairGridSet p.1.1 p.1.2) := by rfl

private lemma pairVec_mem_pairGridSet_upperTriPairs {n : ℕ} (p q : upperTriPairs n) :
    pairVec q.1.1 q.1.2 ∈ pairGridSet p.1.1 p.1.2 ↔ p = q := by
  obtain ⟨_, hple, _⟩ := mem_upperTriPairs.mp p.2
  obtain ⟨_, hqle, _⟩ := mem_upperTriPairs.mp q.2
  rw [mem_pairGridSet]; simp only [pairVec_zero, pairVec_one]
  refine ⟨?_, fun h ↦ by subst h; exact Or.inl ⟨rfl, rfl⟩⟩
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Subtype.ext (Prod.ext h1.symm h2.symm)
  · exact Subtype.ext (Prod.ext (by omega) (by omega))

/-- Every `u ∈ symGridSubspace R n` expands uniquely in `symGridPairVec R n`. -/
theorem eq_sum_symGridPairVec {R : Type*} [CommRing R] {n : ℕ} (u : symGridSubspace R n) :
    u = ∑ p : upperTriPairs n, u.1 (pairVec p.1.1 p.1.2) • symGridPairVec R n p := by
  ext x
  have hcoe : ((∑ p : upperTriPairs n,
      u.1 (pairVec p.1.1 p.1.2) • symGridPairVec R n p : symGridSubspace R n) :
      (Fin 2 → ℕ) → R) x =
      ∑ p : upperTriPairs n, u.1 (pairVec p.1.1 p.1.2) *
        setIndicator R (pairGridSet p.1.1 p.1.2) x := by
    simp [Finset.sum_apply]
  rw [hcoe]
  by_cases hx : x ∈ grid n 2
  · have hx0 := mem_intervalOne.mp (mem_grid.mp hx 0)
    have hx1 := mem_intervalOne.mp (mem_grid.mp hx 1)
    by_cases hle : x 0 ≤ x 1
    · let q : upperTriPairs n := ⟨(x 0, x 1), mem_upperTriPairs.mpr ⟨hx0.1, hle, hx1.2⟩⟩
      rw [Fintype.sum_eq_single q]
      · have hmem : x ∈ pairGridSet q.1.1 q.1.2 := mem_pairGridSet.mpr (Or.inl ⟨rfl, rfl⟩)
        rw [setIndicator_of_mem R hmem, mul_one]; dsimp [q]; rw [pairVec_eta]
      · intro p hpq
        have hnot : x ∉ pairGridSet p.1.1 p.1.2 := fun hxp ↦ hpq <| by
          have hqx : pairVec q.1.1 q.1.2 = x := pairVec_eta x
          rwa [← hqx, pairVec_mem_pairGridSet_upperTriPairs] at hxp
        rw [setIndicator_of_notMem R hnot, mul_zero]
    · push Not at hle
      let q : upperTriPairs n := ⟨(x 1, x 0), mem_upperTriPairs.mpr ⟨hx1.1, hle.le, hx0.2⟩⟩
      rw [Fintype.sum_eq_single q]
      · have hmem : x ∈ pairGridSet q.1.1 q.1.2 := mem_pairGridSet.mpr (Or.inr ⟨rfl, rfl⟩)
        rw [setIndicator_of_mem R hmem, mul_one]; dsimp [q]
        change u.1 x = u.1 (swapFin2 x); exact (u.2.2 x hx).symm
      · intro p hpq
        have hnot : x ∉ pairGridSet p.1.1 p.1.2 := fun hxp ↦ hpq <| by
          rw [← swapFin2_mem_pairGridSet_iff] at hxp
          have hqx : pairVec q.1.1 q.1.2 = swapFin2 x := rfl
          rwa [← hqx, pairVec_mem_pairGridSet_upperTriPairs] at hxp
        rw [setIndicator_of_notMem R hnot, mul_zero]
  · rw [u.2.1 x hx, eq_comm]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    obtain ⟨ha, hab, hbn⟩ := mem_upperTriPairs.mp p.2
    have hnot : x ∉ pairGridSet p.1.1 p.1.2 := fun hxp ↦
      hx (pairGridSet_subset_grid (mem_intervalOne.mpr ⟨ha, hab.trans hbn⟩)
        (mem_intervalOne.mpr ⟨ha.trans hab, hbn⟩) hxp)
    rw [setIndicator_of_notMem R hnot, mul_zero]

/-- Canonical `R`-basis of `symGridSubspace R n` consisting of `setIndicator R (pairGridSet a b)`
for `1 ≤ a ≤ b ≤ n`. -/
noncomputable def symGridPairBasis (R : Type*) [CommRing R] (n : ℕ) :
    Module.Basis (upperTriPairs n) R (symGridSubspace R n) :=
  Module.Basis.ofRepr
    { toFun := fun u ↦ Finsupp.equivFunOnFinite.symm fun p ↦ u.1 (pairVec p.1.1 p.1.2)
      invFun := fun f ↦ ∑ p : upperTriPairs n, f p • symGridPairVec R n p
      left_inv := fun u ↦ (eq_sum_symGridPairVec u).symm
      right_inv := fun f ↦ by
        ext q
        change (∑ p : upperTriPairs n, f p • symGridPairVec R n p).1
            (pairVec q.1.1 q.1.2) = f q
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
          symGridPairVec_coe, smul_eq_mul]
        rw [Fintype.sum_eq_single q]
        · have hmem : pairVec q.1.1 q.1.2 ∈ pairGridSet q.1.1 q.1.2 :=
            (pairVec_mem_pairGridSet_upperTriPairs q q).mpr rfl
          rw [setIndicator_of_mem R hmem, mul_one]
        · intro p hpq
          have hnot : pairVec q.1.1 q.1.2 ∉ pairGridSet p.1.1 p.1.2 := by
            rw [pairVec_mem_pairGridSet_upperTriPairs]; exact hpq
          rw [setIndicator_of_notMem R hnot, mul_zero]
      map_add' := fun u v ↦ by ext p; rfl
      map_smul' := fun c u ↦ by ext p; rfl }

/-- Action of `symGridPairBasis R n` on `p : upperTriPairs n`. -/
@[simp] theorem symGridPairBasis_apply (R : Type*) [CommRing R] (n : ℕ) (p : upperTriPairs n) :
    symGridPairBasis R n p = symGridPairVec R n p := by
  change (∑ q : upperTriPairs n, (Finsupp.single p (1 : R)) q • symGridPairVec R n q) =
    symGridPairVec R n p
  rw [Fintype.sum_eq_single p]
  · rw [Finsupp.single_eq_same, one_smul]
  · intro q hqp; rw [Finsupp.single_eq_of_ne hqp, zero_smul]

/-- Over any commutative ring `R` satisfying `[StrongRankCondition R]` (in particular any field),
`symGridSubspace R n` has rank `n * (n + 1) / 2`. -/
@[simp] theorem finrank_symGridSubspace (R : Type*) [CommRing R] [StrongRankCondition R] (n : ℕ) :
    Module.finrank R (symGridSubspace R n) = n * (n + 1) / 2 := by
  rw [Module.finrank_eq_card_basis (symGridPairBasis R n), Fintype.card_coe, card_upperTriPairs]

/-- Square-interval indicator vector `setIndicator R (setPow I.1 2)` inside
`symGridSubspace R n` for `I : subintervalFamily n`. -/
def symGridSquareIntervalVec (R : Type*) [CommRing R] (n : ℕ) (I : subintervalFamily n) :
    symGridSubspace R n :=
  ⟨setIndicator R (setPow I.1 2),
    setIndicator_setPow_two_mem_symGridSubspace R
      (mem_subintervalFamily.mp I.2).subset_intervalOne⟩

/-- Coercion of `symGridSquareIntervalVec R n I` to `(Fin 2 → ℕ) → R`. -/
@[simp] theorem symGridSquareIntervalVec_coe (R : Type*) [CommRing R] (n : ℕ)
    (I : subintervalFamily n) :
    (symGridSquareIntervalVec R n I : (Fin 2 → ℕ) → R) = setIndicator R (setPow I.1 2) := by rfl

private lemma setIndicator_Icc_two_mem_span_square_subintervals (R : Type*) [CommRing R] {n : ℕ}
    (a b : ℕ) (ha : 1 ≤ a) (hb : b ≤ n) :
    setIndicator R (setPow (Finset.Icc a b) 2) ∈
      Submodule.span R (Set.range fun I : subintervalFamily n ↦ setIndicator R (setPow I.1 2)) := by
  by_cases hab : a ≤ b
  · let I : subintervalFamily n := ⟨Finset.Icc a b, mem_subintervalFamily.mpr
      (isSubinterval_Icc ha hab hb)⟩
    exact Submodule.subset_span ⟨I, rfl⟩
  · rw [Finset.Icc_eq_empty hab, setPow_empty_of_pos (by decide : 1 ≤ 2), setIndicator_empty]
    exact Submodule.zero_mem _

/-- Every `setIndicator R (pairGridSet a b)` (`1 ≤ a ≤ b ≤ n`) lies in the `R`-span of
`{setIndicator R (setPow I 2) | I ∈ subintervalFamily n}`. -/
theorem setIndicator_pairGridSet_mem_span_square_subintervals (R : Type*) [CommRing R]
    {n a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n) :
    setIndicator R (pairGridSet a b) ∈
      Submodule.span R (Set.range fun I : subintervalFamily n ↦ setIndicator R (setPow I.1 2)) := by
  rw [← setIndicator_four_square_interval R ha hab]
  have h1 := setIndicator_Icc_two_mem_span_square_subintervals R a b ha hb
  have h2 := setIndicator_Icc_two_mem_span_square_subintervals R a (b - 1) ha
    (Nat.le_trans (Nat.sub_le b 1) hb)
  have h3 : setIndicator R (setPow (Finset.Icc (a + 1) b) 2) ∈
      Submodule.span R (Set.range fun I : subintervalFamily n ↦ setIndicator R (setPow I.1 2)) := by
    by_cases hab' : a + 1 ≤ b
    · exact setIndicator_Icc_two_mem_span_square_subintervals R (a + 1) b (by omega) hb
    · rw [Finset.Icc_eq_empty hab', setPow_empty_of_pos (by decide : 1 ≤ 2), setIndicator_empty]
      exact Submodule.zero_mem _
  have h4 : setIndicator R (setPow (Finset.Icc (a + 1) (b - 1)) 2) ∈
      Submodule.span R (Set.range fun I : subintervalFamily n ↦ setIndicator R (setPow I.1 2)) := by
    by_cases hab' : a + 1 ≤ b - 1
    · exact setIndicator_Icc_two_mem_span_square_subintervals R (a + 1) (b - 1)
        (by omega) (Nat.le_trans (Nat.sub_le b 1) hb)
    · have hemp : Finset.Icc (a + 1) (b - 1) = ∅ := Finset.Icc_eq_empty hab'
      rw [hemp, setPow_empty_of_pos (by decide : 1 ≤ 2), setIndicator_empty]
      exact Submodule.zero_mem _
  exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ h1 h2) h3) h4

/-- The `R`-span of `{setIndicator R (setPow I 2) | I ∈ subintervalFamily n}` inside
`symGridSubspace R n` is `⊤`. -/
theorem span_symGridSquareIntervalVec_eq_top (R : Type*) [CommRing R] (n : ℕ) :
    Submodule.span R (Set.range (symGridSquareIntervalVec R n)) = ⊤ := by
  rw [Submodule.eq_top_iff_forall_basis_mem (symGridPairBasis R n)]
  intro p
  rw [symGridPairBasis_apply]
  obtain ⟨ha, hab, hbn⟩ := mem_upperTriPairs.mp p.2
  have hmem := setIndicator_pairGridSet_mem_span_square_subintervals R ha hab hbn
  have himg : Set.range (fun I : subintervalFamily n ↦ setIndicator R (setPow I.1 2)) =
      (symGridSubspace R n).subtype '' Set.range (symGridSquareIntervalVec R n) := by
    ext v
    simp only [Set.mem_range, Set.mem_image, Submodule.coe_subtype, symGridSquareIntervalVec_coe,
      exists_exists_eq_and]
  rw [himg, ← Submodule.map_span] at hmem
  rcases hmem with ⟨w, hw, hw_eq⟩
  have hweq : w = symGridPairVec R n p := Subtype.ext hw_eq
  exact hweq ▸ hw

/-- The ambient `R`-span of `{setIndicator R (setPow I 2) | I ∈ subintervalFamily n}` in
`(Fin 2 → ℕ) → R` equals `symGridSubspace R n`. -/
theorem span_setIndicator_square_subinterval_eq_symGridSubspace (R : Type*) [CommRing R] (n : ℕ) :
    Submodule.span R (Set.range fun I : subintervalFamily n ↦ setIndicator R (setPow I.1 2)) =
      symGridSubspace R n := by
  have himg : Set.range (fun I : subintervalFamily n ↦ setIndicator R (setPow I.1 2)) =
      (symGridSubspace R n).subtype '' Set.range (symGridSquareIntervalVec R n) := by
    ext v
    simp only [Set.mem_range, Set.mem_image, Submodule.coe_subtype, symGridSquareIntervalVec_coe,
      exists_exists_eq_and]
  rw [himg, ← Submodule.map_span, span_symGridSquareIntervalVec_eq_top, Submodule.map_top,
    Submodule.range_subtype]

/-- Linear independence of `{𝟙_{[a, b]^2} : 1 ≤ a ≤ b ≤ n}` over any commutative ring `R`
(including `ZMod 2`, `ℤ`, and `ℝ`). -/
theorem linearIndependent_setIndicator_square_subinterval (R : Type*) [CommRing R] (n : ℕ) :
    LinearIndependent R (fun I : subintervalFamily n ↦ setIndicator R (setPow I.1 2)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnot
  push Not at hnot
  let S : Finset (subintervalFamily n) := Finset.univ.filter fun I ↦ c I ≠ 0
  obtain ⟨I₀, hI₀⟩ := hnot
  have hS_ne : S.Nonempty := ⟨I₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI₀⟩⟩
  obtain ⟨I, hIS, hmax⟩ := Finset.exists_max_image S (fun J : subintervalFamily n ↦ J.1.card) hS_ne
  have hcI : c I ≠ 0 := (Finset.mem_filter.mp hIS).2
  obtain ⟨a, b, _, hab, _, hIeq⟩ :=
    isSubinterval_iff_exists_Icc.mp (mem_subintervalFamily.mp I.2)
  have heval := congr_fun hc (pairVec a b)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  rw [Fintype.sum_eq_single I] at heval
  · have hmem : pairVec a b ∈ setPow I.1 2 := by
      rw [hIeq, pairVec_mem_setPow, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨le_rfl, hab⟩, ⟨hab, le_rfl⟩⟩
    rw [setIndicator_of_mem R hmem, mul_one] at heval
    exact hcI heval
  · intro J hJI
    by_cases hcJ : c J = 0
    · rw [hcJ, zero_mul]
    · have hnotMem : pairVec a b ∉ setPow J.1 2 := by
        intro hmem
        rw [pairVec_mem_setPow] at hmem
        have hJconv := (mem_subintervalFamily.mp J.2).isConsecutiveInterval
        have hsub : I.1 ⊆ J.1 := by
          rw [hIeq]; intro x hx; obtain ⟨hax, hxb⟩ := Finset.mem_Icc.mp hx
          exact hJconv.mem_of_le_of_le hmem.1 hmem.2 hax hxb
        have hJS : J ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcJ⟩
        exact hJI (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (hmax J hJS)).symm)
      rw [setIndicator_of_notMem R hnotMem, mul_zero]

/-- Over any commutative ring `R`,
`{setIndicator R (setPow I 2) | I ∈ subintervalFamily n}` forms a basis of `symGridSubspace R n`. -/
noncomputable def symGridSquareIntervalBasis (R : Type*) [CommRing R] (n : ℕ) :
    Module.Basis (subintervalFamily n) R (symGridSubspace R n) :=
  Module.Basis.mk
    (by
      have hli := linearIndependent_setIndicator_square_subinterval R n
      have hcomp : (fun I : subintervalFamily n ↦ setIndicator R (setPow I.1 2)) =
          (symGridSubspace R n).subtype ∘ symGridSquareIntervalVec R n := rfl
      rw [hcomp] at hli
      exact hli.of_comp _)
    (by rw [span_symGridSquareIntervalVec_eq_top])

/-- Action of `symGridSquareIntervalBasis R n` on `I : subintervalFamily n`. -/
@[simp] theorem symGridSquareIntervalBasis_apply (R : Type*) [CommRing R] (n : ℕ)
    (I : subintervalFamily n) :
    symGridSquareIntervalBasis R n I = symGridSquareIntervalVec R n I :=
  Module.Basis.mk_apply _ _ I

/-! ### 3. Single-Interval Set-Power Codes in $\mathcal{P}([n]^d)$ -/

/-- Family `{I^d | I ∈ subintervalFamily n}` of $d$-th powers of non-empty subintervals of `[n]`. -/
def subintervalPowFamily (n d : ℕ) : Finset (Finset (Fin d → ℕ)) :=
  (subintervalFamily n).image fun I ↦ setPow I d

/-- Definitional expansion of `subintervalPowFamily`. -/
theorem subintervalPowFamily_def (n d : ℕ) :
    subintervalPowFamily n d = (subintervalFamily n).image fun I ↦ setPow I d := by rfl

/-- Membership in `subintervalPowFamily n d`. -/
@[simp, grind =] theorem mem_subintervalPowFamily {n d : ℕ} {F : Finset (Fin d → ℕ)} :
    F ∈ subintervalPowFamily n d ↔ ∃ I : Finset ℕ, IsSubinterval n I ∧ setPow I d = F := by
  simp [subintervalPowFamily_def]

/-- Linear independence over `ZMod 2` of `subintervalPowFamily n 2`. -/
theorem linearIndependent_subintervalPowFamily_two (n : ℕ) :
    LinearIndependent (ZMod 2)
      (fun F : subintervalPowFamily n 2 ↦ setIndicator (ZMod 2) F.1) := by
  classical
  have hinj : Function.Injective fun S : Finset ℕ ↦ setPow S 2 :=
    setPow_injective (by decide : 1 ≤ 2)
  let e : subintervalFamily n ≃ subintervalPowFamily n 2 :=
    { toFun := fun I ↦ ⟨setPow I.1 2,
        mem_subintervalPowFamily.mpr ⟨I.1, mem_subintervalFamily.mp I.2, rfl⟩⟩
      invFun := fun F ↦ ⟨(mem_subintervalPowFamily.mp F.2).choose,
        mem_subintervalFamily.mpr (mem_subintervalPowFamily.mp F.2).choose_spec.1⟩
      left_inv := fun I ↦ by
        have hmem : setPow I.1 2 ∈ subintervalPowFamily n 2 :=
          mem_subintervalPowFamily.mpr ⟨I.1, mem_subintervalFamily.mp I.2, rfl⟩
        have hspec : setPow ((mem_subintervalPowFamily.mp hmem).choose) 2 = setPow I.1 2 :=
          (mem_subintervalPowFamily.mp hmem).choose_spec.2
        exact Subtype.ext (hinj hspec)
      right_inv := fun F ↦ Subtype.ext (mem_subintervalPowFamily.mp F.2).choose_spec.2 }
  have hli := linearIndependent_setIndicator_square_subinterval (ZMod 2) n
  have hcomp : (fun F : subintervalPowFamily n 2 ↦ setIndicator (ZMod 2) F.1) =
      (fun I : subintervalFamily n ↦ setIndicator (ZMod 2) (setPow I.1 2)) ∘ e.symm := by
    ext F x
    change setIndicator (ZMod 2) F.1 x = setIndicator (ZMod 2) (setPow (e.symm F).1 2) x
    have hval : setPow (e.symm F).1 2 = F.1 := congrArg Subtype.val (e.apply_symm_apply F)
    rw [hval]
  rw [hcomp]; exact hli.comp e.symm e.symm.injective

/-- The single-interval square symmetric-difference graph on $\mathcal{P}([n]^2)$ is bipartite. -/
theorem isBipartite_oneIntervalSquareGraph (n : ℕ) :
    (symmDiffGraph (grid n 2) (subintervalPowFamily n 2)).IsBipartite :=
  isBipartite_symmDiffGraph_of_linearIndependent (grid n 2)
    (linearIndependent_subintervalPowFamily_two n)

/-- **Single-interval set-power code theorem (multiplied cardinality and density form)**: for all
integers `n, d ≥ 2`, there exists `𝒜 ⊆ gridPowerset n d` of exact size `|𝒫([n]^d)| / 2` (and
relative density `1 / 2`) such that no pair `(A, B) ∈ 𝒜 × 𝒜` satisfies `A ∆ B = I^d` for any
non-empty subinterval `I ⊆ [n]`. -/
theorem exists_code_no_interval_pow_symmDiff_full {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ∃ 𝒜 : Finset (Finset (Fin d → ℕ)),
      𝒜 ⊆ gridPowerset n d ∧
      𝒜.card = (gridPowerset n d).card / 2 ∧
      2 * 𝒜.card = (gridPowerset n d).card ∧
      density 𝒜 (gridPowerset n d) = 1 / 2 ∧
      ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ I : Finset ℕ, IsSubinterval n I → symmDiff A B ≠ setPow I d := by
  have hn1 : 1 ≤ n := by omega
  have h1sub : IsSubinterval n {1} := isSubinterval_singleton le_rfl hn1
  have h1mem : setPow {1} 2 ∈ subintervalPowFamily n 2 :=
    mem_subintervalPowFamily.mpr ⟨{1}, h1sub, rfl⟩
  have h1grid : setPow {1} 2 ⊆ grid n 2 := setPow_subset_grid h1sub.subset_intervalOne
  obtain ⟨𝒜₂, h𝒜₂_sub, h𝒜₂_card, h𝒜₂_avoid⟩ :=
    exists_powerset_code_eq_half_of_linearIndependent (grid n 2)
      (linearIndependent_subintervalPowFamily_two n) ⟨setPow {1} 2, h1mem, h1grid⟩
  rw [← gridPowerset_def] at h𝒜₂_sub h𝒜₂_card
  let 𝒜 := liftCodeRepeatCoord n (by decide : 1 ≤ 2) hd 𝒜₂
  have h𝒜_sub : 𝒜 ⊆ gridPowerset n d := liftCodeRepeatCoord_subset n (by decide : 1 ≤ 2) hd 𝒜₂
  have h2mul : 2 * 𝒜.card = (gridPowerset n d).card :=
    (two_mul_card_liftCodeRepeatCoord_eq_iff (by decide : 1 ≤ 2) hd h𝒜₂_sub).mpr h𝒜₂_card
  have hdiv : 𝒜.card = (gridPowerset n d).card / 2 :=
    (card_eq_half_card_gridPowerset_iff hn1).mpr h2mul
  have hdens : density 𝒜 (gridPowerset n d) = 1 / 2 :=
    (density_eq_one_half_iff (gridPowerset_nonempty n d)).mpr h2mul
  have havoid_fam : ∀ A' ∈ 𝒜, ∀ B' ∈ 𝒜, ∀ I ∈ subintervalFamily n,
      symmDiff A' B' ≠ setPow I d := by
    refine avoids_setPow_liftCodeRepeatCoord (by decide : 1 ≤ 2) hd
      (fun I hI ↦ (mem_subintervalFamily.mp hI).subset_intervalOne) ?_
    intro A hA B hB I hI heq
    exact h𝒜₂_avoid A hA B hB
      (mem_subintervalPowFamily.mpr ⟨I, mem_subintervalFamily.mp hI, heq.symm⟩)
  exact ⟨𝒜, h𝒜_sub, hdiv, h2mul, hdens,
    fun A' hA' B' hB' I hI ↦ havoid_fam A' hA' B' hB' I (mem_subintervalFamily.mpr hI)⟩

/-- **Single-interval set-power code theorem**: for all integers `n, d ≥ 2`, there exists
`𝒜 ⊆ gridPowerset n d` with `|𝒜| = |𝒫([n]^d)| / 2` such that no pair `(A, B) ∈ 𝒜 × 𝒜` satisfies
`A ∆ B = I^d` for any non-empty subinterval `I ⊆ [n]`. -/
theorem exists_code_no_interval_pow_symmDiff {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ∃ 𝒜 ⊆ gridPowerset n d,
      𝒜.card = (gridPowerset n d).card / 2 ∧
      ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ I : Finset ℕ, IsSubinterval n I → symmDiff A B ≠ setPow I d := by
  obtain ⟨𝒜, hsub, hcard, _, _, havoid⟩ := exists_code_no_interval_pow_symmDiff_full hn hd
  exact ⟨𝒜, hsub, hcard, havoid⟩

/-- Explicit endpoint formulation of the single-interval set-power code theorem. -/
theorem exists_code_no_Icc_pow_symmDiff {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ∃ 𝒜 ⊆ gridPowerset n d,
      𝒜.card = (gridPowerset n d).card / 2 ∧
      ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ n →
        symmDiff A B ≠ setPow (Finset.Icc a b) d := by
  obtain ⟨𝒜, hsub, hcard, havoid⟩ := exists_code_no_interval_pow_symmDiff hn hd
  exact ⟨𝒜, hsub, hcard, fun A hA B hB a b ha hab hb ↦
    havoid A hA B hB (Finset.Icc a b) (isSubinterval_Icc ha hab hb)⟩

/-! ### 4. Interval-Clique Graph-Codes on Simple Graphs -/

/-- Clique simple graph on a vertex subset `S : Set V`. -/
def cliqueGraphOn {V : Type*} (S : Set V) : SimpleGraph V := SimpleGraph.fromEdgeSet S.sym2

/-- Definitional expansion of `cliqueGraphOn`. -/
theorem cliqueGraphOn_def {V : Type*} (S : Set V) :
    cliqueGraphOn S = SimpleGraph.fromEdgeSet S.sym2 := by rfl

/-- Two vertices are adjacent in `cliqueGraphOn S` iff they are distinct and both lie in `S`. -/
@[simp, grind =] theorem cliqueGraphOn_adj {V : Type*} {S : Set V} {u v : V} :
    (cliqueGraphOn S).Adj u v ↔ u ≠ v ∧ u ∈ S ∧ v ∈ S := by
  rw [cliqueGraphOn_def, SimpleGraph.fromEdgeSet_adj, Set.mk_mem_sym2_iff]; tauto

/-- Characterization of the edge set of `cliqueGraphOn S` in `Sym2 V`. -/
theorem edgeSet_cliqueGraphOn {V : Type*} (S : Set V) :
    (cliqueGraphOn S).edgeSet = {e : Sym2 V | ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S} := by
  rw [cliqueGraphOn_def, SimpleGraph.edgeSet_fromEdgeSet]
  ext e; refine Sym2.ind (fun u v ↦ ?_) e
  simp only [Set.mem_sdiff, Set.mk_mem_sym2_iff, Sym2.mem_diagSet, Sym2.mk_isDiag_iff,
    Set.mem_ofPred_eq, Sym2.mem_iff]
  constructor
  · rintro ⟨⟨hu, hv⟩, hne⟩
    exact ⟨hne, fun w hw ↦ hw.elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hv)⟩
  · rintro ⟨hne, hall⟩
    exact ⟨⟨hall u (Or.inl rfl), hall v (Or.inr rfl)⟩, hne⟩

/-- When `S.Subsingleton`, `cliqueGraphOn S` has empty edge set. -/
theorem edgeSet_cliqueGraphOn_of_subsingleton {V : Type*} {S : Set V} (hS : S.Subsingleton) :
    (cliqueGraphOn S).edgeSet = ∅ := by
  rw [edgeSet_cliqueGraphOn]
  ext e; refine Sym2.ind (fun u v ↦ ?_) e
  simp only [Set.mem_ofPred_eq, Sym2.mk_isDiag_iff, Sym2.mem_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro hne hall; exact hne (hS (hall u (Or.inl rfl)) (hall v (Or.inr rfl)))

/-- Equivalence between `SimpleGraph V` and subsets of `{e : Sym2 V // ¬ e.IsDiag}`. -/
noncomputable def simpleGraphEquivOffDiagPowerset (V : Type*) [Fintype V] [DecidableEq V] :
    SimpleGraph V ≃ (Finset.univ : Finset {e : Sym2 V // ¬ e.IsDiag}).powerset :=
  let dec : ∀ G : SimpleGraph V, DecidablePred fun e : {e : Sym2 V // ¬ e.IsDiag} ↦
      e.1 ∈ G.edgeSet := fun _ ↦ Classical.decPred _
  { toFun := fun G ↦
      ⟨@Finset.filter {e : Sym2 V // ¬ e.IsDiag} (fun e ↦ e.1 ∈ G.edgeSet) (dec G)
          Finset.univ, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
    invFun := fun E ↦ SimpleGraph.fromEdgeSet {e : Sym2 V | ∃ h : ¬ e.IsDiag, ⟨e, h⟩ ∈ E.1}
    left_inv := fun G ↦ by
      ext u v; simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
      have hmem : ∀ e : {e : Sym2 V // ¬ e.IsDiag},
          e ∈ @Finset.filter {e : Sym2 V // ¬ e.IsDiag} (fun e ↦ e.1 ∈ G.edgeSet)
            (dec G) Finset.univ ↔ e.1 ∈ G.edgeSet := fun e ↦ by
        rw [@Finset.mem_filter _ _ (dec G)]; exact and_iff_right (Finset.mem_univ _)
      exact ⟨fun ⟨⟨hne, he⟩, _⟩ ↦ (hmem ⟨s(u, v), hne⟩).mp he,
        fun h ↦ ⟨⟨G.ne_of_adj h, (hmem ⟨s(u, v), G.ne_of_adj h⟩).mpr h⟩, G.ne_of_adj h⟩⟩
    right_inv := fun E ↦ by
      ext ⟨e, he⟩
      let G := SimpleGraph.fromEdgeSet {e : Sym2 V | ∃ h : ¬ e.IsDiag, ⟨e, h⟩ ∈ E.1}
      rw [@Finset.mem_filter _ _ (dec G)]
      simp only [G, Finset.mem_univ, true_and, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
        Set.mem_ofPred_eq, Sym2.mem_diagSet]
      exact ⟨fun ⟨⟨_, h⟩, _⟩ ↦ h, fun h ↦ ⟨⟨he, h⟩, he⟩⟩ }

private lemma mem_symmDiff_simpleGraphEquivOffDiagPowerset {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) (e : {e : Sym2 V // ¬ e.IsDiag}) :
    e ∈ symmDiff (simpleGraphEquivOffDiagPowerset V G₁).1
        (simpleGraphEquivOffDiagPowerset V G₂).1 ↔
      e.1 ∈ symmDiff G₁.edgeSet G₂.edgeSet := by
  have hmem : ∀ G : SimpleGraph V,
      e ∈ (simpleGraphEquivOffDiagPowerset V G).1 ↔ e.1 ∈ G.edgeSet := by
    intro G
    change e ∈ @Finset.filter {e : Sym2 V // ¬ e.IsDiag} (fun x ↦ x.1 ∈ G.edgeSet)
      (Classical.decPred _) Finset.univ ↔ e.1 ∈ G.edgeSet
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    exact and_iff_right (Finset.mem_univ _)
  rw [Finset.mem_symmDiff, Set.mem_symmDiff, hmem G₁, hmem G₂]

/-- Family of non-singleton subintervals `[a, b] ⊆ [n]` (`1 ≤ a < b ≤ n`). -/
def nonSingletonSubintervalFamily (n : ℕ) : Finset (Finset ℕ) :=
  (subintervalFamily n).filter fun I ↦ 2 ≤ I.card

/-- Definitional expansion of `nonSingletonSubintervalFamily`. -/
theorem nonSingletonSubintervalFamily_def (n : ℕ) :
    nonSingletonSubintervalFamily n = (subintervalFamily n).filter fun I ↦ 2 ≤ I.card := by rfl

/-- Membership in `nonSingletonSubintervalFamily n`. -/
@[simp, grind =] theorem mem_nonSingletonSubintervalFamily {n : ℕ} {I : Finset ℕ} :
    I ∈ nonSingletonSubintervalFamily n ↔ IsSubinterval n I ∧ 2 ≤ I.card := by
  simp [nonSingletonSubintervalFamily_def]

/-- Off-diagonal edge-set finset inside `{e : Sym2 (intervalOne n) // ¬ e.IsDiag}` attached to an
interval clique on `I ⊆ [n]`. -/
def intervalCliqueOffDiagFinset (n : ℕ) (I : Finset ℕ) :
    Finset {e : Sym2 (intervalOne n) // ¬ e.IsDiag} :=
  Finset.univ.filter fun e ↦ ∀ v : intervalOne n, v ∈ e.1 → (v : ℕ) ∈ I

/-- Definitional expansion of `intervalCliqueOffDiagFinset`. -/
theorem intervalCliqueOffDiagFinset_def (n : ℕ) (I : Finset ℕ) :
    intervalCliqueOffDiagFinset n I =
      Finset.univ.filter fun e ↦ ∀ v : intervalOne n, v ∈ e.1 → (v : ℕ) ∈ I := by rfl

/-- Membership in `intervalCliqueOffDiagFinset n I`. -/
@[simp, grind =] theorem mem_intervalCliqueOffDiagFinset {n : ℕ} {I : Finset ℕ}
    {e : {e : Sym2 (intervalOne n) // ¬ e.IsDiag}} :
    e ∈ intervalCliqueOffDiagFinset n I ↔ ∀ v : intervalOne n, v ∈ e.1 → (v : ℕ) ∈ I := by
  rw [intervalCliqueOffDiagFinset_def, Finset.mem_filter]; simp

/-- On `nonSingletonSubintervalFamily n`, `I ↦ intervalCliqueOffDiagFinset n I` is injective. -/
theorem intervalCliqueOffDiagFinset_injOn (n : ℕ) :
    Set.InjOn (intervalCliqueOffDiagFinset n) (nonSingletonSubintervalFamily n) := by
  intro I₁ hI₁ I₂ hI₂ heq
  obtain ⟨hsub₁, hcard₁⟩ := mem_nonSingletonSubintervalFamily.mp hI₁
  obtain ⟨hsub₂, hcard₂⟩ := mem_nonSingletonSubintervalFamily.mp hI₂
  obtain ⟨a₁, b₁, ha₁, hab₁, hb₁n, rfl⟩ := isSubinterval_iff_exists_Icc.mp hsub₁
  obtain ⟨a₂, b₂, ha₂, hab₂, hb₂n, rfl⟩ := isSubinterval_iff_exists_Icc.mp hsub₂
  rw [Nat.card_Icc] at hcard₁ hcard₂
  have hlt₁ : a₁ < b₁ := by omega
  have hlt₂ : a₂ < b₂ := by omega
  let u₁ : intervalOne n := ⟨a₁, mem_intervalOne.mpr ⟨ha₁, by omega⟩⟩
  let v₁ : intervalOne n := ⟨b₁, mem_intervalOne.mpr ⟨by omega, hb₁n⟩⟩
  have hne₁ : ¬ (s(u₁, v₁) : Sym2 (intervalOne n)).IsDiag := by
    rw [Sym2.mk_isDiag_iff]; intro h
    have hv := congrArg Subtype.val h; dsimp [u₁, v₁] at hv; omega
  have hm₁ : (⟨s(u₁, v₁), hne₁⟩ : {e : Sym2 (intervalOne n) // ¬ e.IsDiag}) ∈
      intervalCliqueOffDiagFinset n (Finset.Icc a₁ b₁) := by
    rw [mem_intervalCliqueOffDiagFinset]; intro w hw
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact Finset.mem_Icc.mpr ⟨le_rfl, hab₁⟩
    · exact Finset.mem_Icc.mpr ⟨hab₁, le_rfl⟩
  rw [heq, mem_intervalCliqueOffDiagFinset] at hm₁
  have ha₂_le : a₂ ≤ a₁ := (Finset.mem_Icc.mp (hm₁ u₁ (Sym2.mem_mk_left _ _))).1
  have hb₁_le : b₁ ≤ b₂ := (Finset.mem_Icc.mp (hm₁ v₁ (Sym2.mem_mk_right _ _))).2
  let u₂ : intervalOne n := ⟨a₂, mem_intervalOne.mpr ⟨ha₂, by omega⟩⟩
  let v₂ : intervalOne n := ⟨b₂, mem_intervalOne.mpr ⟨by omega, hb₂n⟩⟩
  have hne₂ : ¬ (s(u₂, v₂) : Sym2 (intervalOne n)).IsDiag := by
    rw [Sym2.mk_isDiag_iff]; intro h
    have hv := congrArg Subtype.val h; dsimp [u₂, v₂] at hv; omega
  have hm₂ : (⟨s(u₂, v₂), hne₂⟩ : {e : Sym2 (intervalOne n) // ¬ e.IsDiag}) ∈
      intervalCliqueOffDiagFinset n (Finset.Icc a₂ b₂) := by
    rw [mem_intervalCliqueOffDiagFinset]; intro w hw
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact Finset.mem_Icc.mpr ⟨le_rfl, hab₂⟩
    · exact Finset.mem_Icc.mpr ⟨hab₂, le_rfl⟩
  rw [← heq, mem_intervalCliqueOffDiagFinset] at hm₂
  have ha₁_le : a₁ ≤ a₂ := (Finset.mem_Icc.mp (hm₂ u₂ (Sym2.mem_mk_left _ _))).1
  have hb₂_le : b₂ ≤ b₁ := (Finset.mem_Icc.mp (hm₂ v₂ (Sym2.mem_mk_right _ _))).2
  rw [le_antisymm ha₁_le ha₂_le, le_antisymm hb₁_le hb₂_le]

/-- Linear independence over any commutative ring `R` of the interval-clique off-diagonal
edge indicators `{𝟙_{K_I} | I ∈ nonSingletonSubintervalFamily n}`. -/
theorem linearIndependent_setIndicator_intervalClique (R : Type*) [CommRing R] (n : ℕ) :
    LinearIndependent R
      (fun I : nonSingletonSubintervalFamily n ↦
        setIndicator R (intervalCliqueOffDiagFinset n I.1)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnot
  push Not at hnot
  let S : Finset (nonSingletonSubintervalFamily n) := Finset.univ.filter fun I ↦ c I ≠ 0
  obtain ⟨I₀, hI₀⟩ := hnot
  have hS_ne : S.Nonempty := ⟨I₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI₀⟩⟩
  obtain ⟨I, hIS, hmax⟩ :=
    Finset.exists_max_image S (fun J : nonSingletonSubintervalFamily n ↦ J.1.card) hS_ne
  have hcI : c I ≠ 0 := (Finset.mem_filter.mp hIS).2
  obtain ⟨hIsub, hIcard⟩ := mem_nonSingletonSubintervalFamily.mp I.2
  obtain ⟨a, b, ha, hab, hbn, hIeq⟩ := isSubinterval_iff_exists_Icc.mp hIsub
  have hlt : a < b := by rw [hIeq, Nat.card_Icc] at hIcard; omega
  let u : intervalOne n := ⟨a, mem_intervalOne.mpr ⟨ha, by omega⟩⟩
  let v : intervalOne n := ⟨b, mem_intervalOne.mpr ⟨by omega, hbn⟩⟩
  have hne : ¬ (s(u, v) : Sym2 (intervalOne n)).IsDiag := by
    rw [Sym2.mk_isDiag_iff]; intro h
    have hv := congrArg Subtype.val h; dsimp [u, v] at hv; omega
  let e₀ : {e : Sym2 (intervalOne n) // ¬ e.IsDiag} := ⟨s(u, v), hne⟩
  have heval := congr_fun hc e₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  rw [Fintype.sum_eq_single I] at heval
  · have hmem : e₀ ∈ intervalCliqueOffDiagFinset n I.1 := by
      rw [mem_intervalCliqueOffDiagFinset, hIeq]; intro w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
      · exact Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
    rw [setIndicator_of_mem R hmem, mul_one] at heval
    exact hcI heval
  · intro J hJI
    by_cases hcJ : c J = 0
    · rw [hcJ, zero_mul]
    · have hnotMem : e₀ ∉ intervalCliqueOffDiagFinset n J.1 := by
        intro hmem; rw [mem_intervalCliqueOffDiagFinset] at hmem
        have haJ : a ∈ J.1 := hmem u (Sym2.mem_mk_left _ _)
        have hbJ : b ∈ J.1 := hmem v (Sym2.mem_mk_right _ _)
        have hJconv := (mem_nonSingletonSubintervalFamily.mp J.2).1.isConsecutiveInterval
        have hsub : I.1 ⊆ J.1 := by
          rw [hIeq]; intro x hx; obtain ⟨hax, hxb⟩ := Finset.mem_Icc.mp hx
          exact hJconv.mem_of_le_of_le haJ hbJ hax hxb
        have hJS : J ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcJ⟩
        exact hJI (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (hmax J hJS)).symm)
      rw [setIndicator_of_notMem R hnotMem, mul_zero]

/-- **Interval-clique graph-code theorem (exact half-density form)**: for every integer `n ≥ 2`,
there exists a family `𝒢` of simple graphs on `intervalOne n` of exact density `1 / 2` such that no
two distinct graphs in `𝒢` have edge sets whose symmetric difference is the edge set of an interval
clique. -/
theorem exists_graph_code_no_interval_clique_symmDiff_eq_half {n : ℕ} (hn : 2 ≤ n) :
    ∃ 𝒢 : Finset (SimpleGraph (intervalOne n)),
      2 * 𝒢.card = Fintype.card (SimpleGraph (intervalOne n)) ∧
      density 𝒢 Finset.univ = 1 / 2 ∧
      ∀ G₁ ∈ 𝒢, ∀ G₂ ∈ 𝒢, G₁ ≠ G₂ → ∀ I : Finset ℕ, IsSubinterval n I →
        symmDiff G₁.edgeSet G₂.edgeSet ≠
          (cliqueGraphOn {v : intervalOne n | (v : ℕ) ∈ I}).edgeSet := by
  classical
  let U : Finset {e : Sym2 (intervalOne n) // ¬ e.IsDiag} := Finset.univ
  let ℱ : Finset (Finset {e : Sym2 (intervalOne n) // ¬ e.IsDiag}) :=
    (nonSingletonSubintervalFamily n).image (intervalCliqueOffDiagFinset n)
  have hinj := intervalCliqueOffDiagFinset_injOn n
  let eqv : nonSingletonSubintervalFamily n ≃ ℱ :=
    { toFun := fun I ↦ ⟨intervalCliqueOffDiagFinset n I.1, Finset.mem_image_of_mem _ I.2⟩
      invFun := fun F ↦ ⟨(Finset.mem_image.mp F.2).choose, (Finset.mem_image.mp F.2).choose_spec.1⟩
      left_inv := fun I ↦ Subtype.ext <|
        hinj (Finset.mem_image.mp (Finset.mem_image_of_mem _ I.2)).choose_spec.1 I.2
          (Finset.mem_image.mp (Finset.mem_image_of_mem _ I.2)).choose_spec.2
      right_inv := fun F ↦ Subtype.ext (Finset.mem_image.mp F.2).choose_spec.2 }
  have hli : LinearIndependent (ZMod 2) (fun F : ℱ ↦ setIndicator (ZMod 2) F.1) := by
    have hli0 := linearIndependent_setIndicator_intervalClique (ZMod 2) n
    have hcomp : (fun F : ℱ ↦ setIndicator (ZMod 2) F.1) =
        (fun I : nonSingletonSubintervalFamily n ↦
          setIndicator (ZMod 2) (intervalCliqueOffDiagFinset n I.1)) ∘ eqv.symm := by
      ext F x
      change setIndicator (ZMod 2) F.1 x =
        setIndicator (ZMod 2) (intervalCliqueOffDiagFinset n (eqv.symm F).1) x
      have hval : intervalCliqueOffDiagFinset n (eqv.symm F).1 = F.1 :=
        congrArg Subtype.val (eqv.apply_symm_apply F)
      rw [hval]
    rw [hcomp]; exact hli0.comp eqv.symm eqv.symm.injective
  have hI12_mem : Finset.Icc 1 2 ∈ nonSingletonSubintervalFamily n :=
    mem_nonSingletonSubintervalFamily.mpr
      ⟨isSubinterval_Icc le_rfl (by decide) hn, by rw [Nat.card_Icc]⟩
  have hFU : ∃ F ∈ ℱ, F ⊆ U :=
    ⟨intervalCliqueOffDiagFinset n (Finset.Icc 1 2),
      Finset.mem_image_of_mem _ hI12_mem, Finset.subset_univ _⟩
  obtain ⟨𝒜, h𝒜_sub, h𝒜_card, h𝒜_avoid⟩ :=
    exists_powerset_code_eq_half_of_linearIndependent U hli hFU
  let ψ := simpleGraphEquivOffDiagPowerset (intervalOne n)
  let 𝒢 : Finset (SimpleGraph (intervalOne n)) := Finset.univ.filter fun G ↦ (ψ G).1 ∈ 𝒜
  have hbij : 𝒢.card = 𝒜.card := by
    refine Finset.card_bij (fun G _ ↦ (ψ G).1)
      (fun G hG ↦ (Finset.mem_filter.mp hG).2)
      (fun G₁ _ G₂ _ h ↦ ψ.injective (Subtype.ext h)) ?_
    intro E hE
    let E' : U.powerset := ⟨E, h𝒜_sub hE⟩
    refine ⟨ψ.symm E', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [ψ.apply_symm_apply E']; exact hE
    · rw [ψ.apply_symm_apply E']
  have hU_card : U.powerset.card = Fintype.card (SimpleGraph (intervalOne n)) := by
    rw [← Fintype.card_coe, Fintype.card_congr ψ.symm]
  have h2mul : 2 * 𝒢.card = Fintype.card (SimpleGraph (intervalOne n)) := by
    rw [hbij, h𝒜_card, hU_card]
  have huniv_ne : (Finset.univ : Finset (SimpleGraph (intervalOne n))).Nonempty :=
    ⟨⊥, Finset.mem_univ _⟩
  have hdens : density 𝒢 Finset.univ = 1 / 2 := by
    rw [density_eq_one_half_iff huniv_ne, Finset.card_univ]; exact h2mul
  refine ⟨𝒢, h2mul, hdens, fun G₁ hG₁ G₂ hG₂ hne I hI heq ↦ ?_⟩
  by_cases hcard : 2 ≤ I.card
  · have hImem : I ∈ nonSingletonSubintervalFamily n :=
      mem_nonSingletonSubintervalFamily.mpr ⟨hI, hcard⟩
    have hsymm : symmDiff (ψ G₁).1 (ψ G₂).1 = intervalCliqueOffDiagFinset n I := by
      ext e
      rw [mem_symmDiff_simpleGraphEquivOffDiagPowerset, heq, edgeSet_cliqueGraphOn,
        Set.mem_ofPred_eq, mem_intervalCliqueOffDiagFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨e.2, h⟩⟩
    exact h𝒜_avoid (ψ G₁).1 (Finset.mem_filter.mp hG₁).2 (ψ G₂).1
      (Finset.mem_filter.mp hG₂).2 (hsymm ▸ Finset.mem_image_of_mem _ hImem)
  · have hsubsing : {v : intervalOne n | (v : ℕ) ∈ I}.Subsingleton := by
      intro v₁ hv₁ v₂ hv₂
      have hcard_le : I.card ≤ 1 := by omega
      have h1 : (v₁ : ℕ) ∈ I := hv₁
      have h2 : (v₂ : ℕ) ∈ I := hv₂
      exact Subtype.ext (Finset.card_le_one.mp hcard_le (v₁ : ℕ) h1 (v₂ : ℕ) h2)
    rw [edgeSet_cliqueGraphOn_of_subsingleton hsubsing] at heq
    have hedge : G₁.edgeSet = G₂.edgeSet := symmDiff_eq_bot.mp (heq.trans Set.bot_eq_empty.symm)
    exact hne (SimpleGraph.edgeSet_inj.mp hedge)

/-- **Interval-clique graph-code theorem**: for every integer `n ≥ 2`, there exists a subset `𝒢` of
the set of simple graphs on `[n]` having density at least `1 / 2` such that no two distinct graphs
in `𝒢` have edge sets whose symmetric difference is the edge set of a clique on an interval of
`[n]`. -/
theorem exists_graph_code_no_interval_clique_symmDiff {n : ℕ} (hn : 2 ≤ n) :
    ∃ 𝒢 : Finset (SimpleGraph (intervalOne n)),
      1 / 2 ≤ density 𝒢 Finset.univ ∧
      ∀ G₁ ∈ 𝒢, ∀ G₂ ∈ 𝒢, G₁ ≠ G₂ → ∀ I : Finset ℕ, IsSubinterval n I →
        symmDiff G₁.edgeSet G₂.edgeSet ≠
          (cliqueGraphOn {v : intervalOne n | (v : ℕ) ∈ I}).edgeSet := by
  obtain ⟨𝒢, _, hdens, havoid⟩ := exists_graph_code_no_interval_clique_symmDiff_eq_half hn
  exact ⟨𝒢, hdens.ge, havoid⟩

/-- Companion `Fin n` formulation of the interval-clique graph-code theorem: for `n ≥ 2`, there
exists `𝒢 : Finset (SimpleGraph (Fin n))` of exact density `1 / 2` avoiding all closed-interval
clique symmetric differences `cliqueGraphOn (Set.Icc a b)` (`a ≤ b` in `Fin n`). -/
theorem exists_fin_graph_code_no_interval_clique_symmDiff {n : ℕ} (hn : 2 ≤ n) :
    ∃ 𝒢 : Finset (SimpleGraph (Fin n)),
      density 𝒢 Finset.univ = 1 / 2 ∧
      ∀ G₁ ∈ 𝒢, ∀ G₂ ∈ 𝒢, G₁ ≠ G₂ → ∀ a b : Fin n, a ≤ b →
        symmDiff G₁.edgeSet G₂.edgeSet ≠ (cliqueGraphOn (Set.Icc a b)).edgeSet := by
  classical
  obtain ⟨𝒢₀, h2mul₀, _, havoid₀⟩ := exists_graph_code_no_interval_clique_symmDiff_eq_half hn
  let e : Fin n ≃ intervalOne n := (finOrderIsoIntervalOne n).toEquiv
  let φ : SimpleGraph (intervalOne n) ≃ SimpleGraph (Fin n) := e.symm.simpleGraph
  let 𝒢 : Finset (SimpleGraph (Fin n)) := 𝒢₀.map φ.toEmbedding
  have h2mul : 2 * 𝒢.card = Fintype.card (SimpleGraph (Fin n)) := by
    rw [Finset.card_map, h2mul₀, Fintype.card_congr φ]
  have huniv_ne : (Finset.univ : Finset (SimpleGraph (Fin n))).Nonempty :=
    ⟨⊥, Finset.mem_univ _⟩
  have hdens : density 𝒢 Finset.univ = 1 / 2 := by
    rw [density_eq_one_half_iff huniv_ne, Finset.card_univ]; exact h2mul
  refine ⟨𝒢, hdens, fun G₁ hG₁ G₂ hG₂ hne a b hab heq ↦ ?_⟩
  obtain ⟨H₁, hH₁, rfl⟩ := Finset.mem_map.mp hG₁
  obtain ⟨H₂, hH₂, rfl⟩ := Finset.mem_map.mp hG₂
  have hHne : H₁ ≠ H₂ := fun h ↦ hne (congrArg φ h)
  let I : Finset ℕ := Finset.Icc (a.1 + 1) (b.1 + 1)
  have hI : IsSubinterval n I :=
    isSubinterval_Icc (by omega) (by have := Fin.val_fin_le.mpr hab; omega) (by omega)
  refine havoid₀ H₁ hH₁ H₂ hH₂ hHne I hI ?_
  ext p; refine Sym2.ind (fun u v ↦ ?_) p
  have hadj_map : ∀ (H : SimpleGraph (intervalOne n)) (x y : intervalOne n),
      (φ H).Adj (e.symm x) (e.symm y) ↔ H.Adj x y := fun H x y ↦ by
    change (SimpleGraph.comap e H).Adj (e.symm x) (e.symm y) ↔ H.Adj x y
    simp [SimpleGraph.comap_adj, e.apply_symm_apply]
  have hp_fin := Set.ext_iff.mp heq s(e.symm u, e.symm v)
  change (s(e.symm u, e.symm v) ∈ (φ H₁).edgeSet ∧ s(e.symm u, e.symm v) ∉ (φ H₂).edgeSet ∨
      s(e.symm u, e.symm v) ∈ (φ H₂).edgeSet ∧ s(e.symm u, e.symm v) ∉ (φ H₁).edgeSet) ↔
      s(e.symm u, e.symm v) ∈ (cliqueGraphOn (Set.Icc a b)).edgeSet at hp_fin
  simp only [SimpleGraph.mem_edgeSet, hadj_map, cliqueGraphOn_adj, e.symm.injective.ne_iff]
    at hp_fin
  have hu_iff : (e.symm u ∈ Set.Icc a b) ↔ (u : ℕ) ∈ I := by
    change (a ≤ (finOrderIsoIntervalOne n).symm u ∧ (finOrderIsoIntervalOne n).symm u ≤ b) ↔
      u.1 ∈ Finset.Icc (a.1 + 1) (b.1 + 1)
    rw [← Fin.val_fin_le, ← Fin.val_fin_le, finOrderIsoIntervalOne_symm_apply_val, Finset.mem_Icc]
    have hu_bounds := mem_intervalOne.mp u.2; omega
  have hv_iff : (e.symm v ∈ Set.Icc a b) ↔ (v : ℕ) ∈ I := by
    change (a ≤ (finOrderIsoIntervalOne n).symm v ∧ (finOrderIsoIntervalOne n).symm v ≤ b) ↔
      v.1 ∈ Finset.Icc (a.1 + 1) (b.1 + 1)
    rw [← Fin.val_fin_le, ← Fin.val_fin_le, finOrderIsoIntervalOne_symm_apply_val, Finset.mem_Icc]
    have hv_bounds := mem_intervalOne.mp v.2; omega
  rw [hu_iff, hv_iff] at hp_fin
  change (s(u, v) ∈ H₁.edgeSet ∧ s(u, v) ∉ H₂.edgeSet ∨
      s(u, v) ∈ H₂.edgeSet ∧ s(u, v) ∉ H₁.edgeSet) ↔
      s(u, v) ∈ (cliqueGraphOn {v : intervalOne n | (v : ℕ) ∈ I}).edgeSet
  simp only [SimpleGraph.mem_edgeSet, cliqueGraphOn_adj, Set.mem_ofPred_eq]; exact hp_fin

/-! ### 5. Concluding Remarks: $d = 1$ Dependence, Three Disjoint Squares, and the $7$-Cycle -/

/-- For disjoint finite sets `I₁, I₂`, `𝟙_{I₁ ∪ I₂} - 𝟙_{I₁} - 𝟙_{I₂} = 0` over any `CommRing R`. -/
theorem setIndicator_union_sub_disjoint_eq_zero (R : Type*) [CommRing R] {α : Type*}
    [DecidableEq α] {I₁ I₂ : Finset α} (h : Disjoint I₁ I₂) :
    setIndicator R (I₁ ∪ I₂) - setIndicator R I₁ - setIndicator R I₂ = 0 := by
  rw [setIndicator_disjoint_union R h]; abel

/-- In dimension `d = 1`, for every `n ≥ 2` and every nontrivial commutative ring `R`, the
interval indicators `{𝟙_I | I ∈ subintervalFamily n}` are linearly dependent, witnessed by
`{1}`, `{2}`, and `{1, 2}`. -/
theorem not_linearIndependent_setIndicator_subinterval (R : Type*) [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 2 ≤ n) :
    ¬ LinearIndependent R (fun I : subintervalFamily n ↦ setIndicator R I.1) := by
  classical
  intro hli
  let i₁ : subintervalFamily n :=
    ⟨{1}, mem_subintervalFamily.mpr (isSubinterval_singleton le_rfl (by omega))⟩
  let i₂ : subintervalFamily n :=
    ⟨{2}, mem_subintervalFamily.mpr (isSubinterval_singleton (by decide) hn)⟩
  let i₁₂ : subintervalFamily n :=
    ⟨Finset.Icc 1 2, mem_subintervalFamily.mpr (isSubinterval_Icc le_rfl (by decide) hn)⟩
  have h12_ne : i₁ ≠ i₂ := fun h ↦ by
    have hv := congrArg Subtype.val h; dsimp [i₁, i₂] at hv
    have : (1 : ℕ) ∈ ({2} : Finset ℕ) := hv ▸ Finset.mem_singleton_self 1; simp at this
  have h1_12_ne : i₁ ≠ i₁₂ := fun h ↦ by
    have hv := congrArg Subtype.val h; dsimp [i₁, i₁₂] at hv
    have : (2 : ℕ) ∈ ({1} : Finset ℕ) := hv.symm ▸ Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩
    simp at this
  have h2_12_ne : i₂ ≠ i₁₂ := fun h ↦ by
    have hv := congrArg Subtype.val h; dsimp [i₂, i₁₂] at hv
    have : (1 : ℕ) ∈ ({2} : Finset ℕ) := hv.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩
    simp at this
  let c : subintervalFamily n → R := fun I ↦
    if I = i₁₂ then 1 else if I = i₁ then -1 else if I = i₂ then -1 else 0
  have hsum : ∑ I : subintervalFamily n, c I • setIndicator R I.1 = 0 := by
    have hsupp : ∀ I : subintervalFamily n,
        I ∉ ({i₁₂, i₁, i₂} : Finset (subintervalFamily n)) →
        c I • setIndicator R I.1 = 0 := fun I hnot ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [c, hnot.1, hnot.2.1, hnot.2.2]
    rw [← Finset.sum_subset (Finset.subset_univ ({i₁₂, i₁, i₂} : Finset (subintervalFamily n)))
      (fun I _ hnot ↦ hsupp I hnot),
      Finset.sum_insert (by simp [h1_12_ne.symm, h2_12_ne.symm]),
      Finset.sum_insert (by simp [h12_ne]), Finset.sum_singleton]
    have hc12 : c i₁₂ = 1 := by simp [c]
    have hc1 : c i₁ = -1 := by simp [c, h1_12_ne]
    have hc2 : c i₂ = -1 := by simp [c, h2_12_ne, h12_ne.symm]
    rw [hc12, hc1, hc2, one_smul, neg_one_smul, neg_one_smul]
    have hunion : ({1} : Finset ℕ) ∪ {2} = Finset.Icc 1 2 := by
      ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
    dsimp [i₁₂, i₁, i₂]; rw [← hunion, setIndicator_disjoint_union R (by simp)]; abel
  have hc0 := Fintype.linearIndependent_iff.mp hli c hsum i₁₂; simp [c] at hc0

/-- Seven-term inclusion-exclusion identity among the squares of three pairwise disjoint finite sets
`I₁, I₂, I₃` over any commutative ring `R`. -/
theorem setIndicator_three_disjoint_squares_eq_zero (R : Type*) [CommRing R]
    {I₁ I₂ I₃ : Finset ℕ} (h12 : Disjoint I₁ I₂) (h13 : Disjoint I₁ I₃) (h23 : Disjoint I₂ I₃) :
    setIndicator R (setPow (I₁ ∪ I₂ ∪ I₃) 2) -
        setIndicator R (setPow (I₁ ∪ I₂) 2) -
        setIndicator R (setPow (I₁ ∪ I₃) 2) -
        setIndicator R (setPow (I₂ ∪ I₃) 2) +
        setIndicator R (setPow I₁ 2) +
        setIndicator R (setPow I₂ 2) +
        setIndicator R (setPow I₃ 2) = 0 := by
  ext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, setIndicator_apply, mem_setPow]
  have hd0_12 : ¬ (x 0 ∈ I₁ ∧ x 0 ∈ I₂) := fun ⟨a, b⟩ ↦ Finset.disjoint_left.mp h12 a b
  have hd0_13 : ¬ (x 0 ∈ I₁ ∧ x 0 ∈ I₃) := fun ⟨a, b⟩ ↦ Finset.disjoint_left.mp h13 a b
  have hd0_23 : ¬ (x 0 ∈ I₂ ∧ x 0 ∈ I₃) := fun ⟨a, b⟩ ↦ Finset.disjoint_left.mp h23 a b
  have hd1_12 : ¬ (x 1 ∈ I₁ ∧ x 1 ∈ I₂) := fun ⟨a, b⟩ ↦ Finset.disjoint_left.mp h12 a b
  have hd1_13 : ¬ (x 1 ∈ I₁ ∧ x 1 ∈ I₃) := fun ⟨a, b⟩ ↦ Finset.disjoint_left.mp h13 a b
  have hd1_23 : ¬ (x 1 ∈ I₂ ∧ x 1 ∈ I₃) := fun ⟨a, b⟩ ↦ Finset.disjoint_left.mp h23 a b
  have hiff : ∀ (S : Finset ℕ), (∀ i : Fin 2, x i ∈ S) ↔ x 0 ∈ S ∧ x 1 ∈ S := fun S ↦
    ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩
  simp only [hiff, Finset.mem_union]
  by_cases hx01 : x 0 ∈ I₁ <;> by_cases hx02 : x 0 ∈ I₂ <;> by_cases hx03 : x 0 ∈ I₃ <;>
    by_cases hx11 : x 1 ∈ I₁ <;> by_cases hx12 : x 1 ∈ I₂ <;> by_cases hx13 : x 1 ∈ I₃
  all_goals
    try exact False.elim (hd0_12 ⟨hx01, hx02⟩)
    try exact False.elim (hd0_13 ⟨hx01, hx03⟩)
    try exact False.elim (hd0_23 ⟨hx02, hx03⟩)
    try exact False.elim (hd1_12 ⟨hx11, hx12⟩)
    try exact False.elim (hd1_13 ⟨hx11, hx13⟩)
    try exact False.elim (hd1_23 ⟨hx12, hx13⟩)
  all_goals simp [hx01, hx02, hx03, hx11, hx12, hx13]

/-- Subset-inclusion set-power difference graph on `gridPowerset n d`: two subsets `A, B ⊆ [n]^d`
are adjacent iff one is strictly contained in the other and their difference is `S^d` for some
non-empty `S ⊆ [n]`. -/
def powerInclusionGraph (n d : ℕ) : SimpleGraph (gridPowerset n d) where
  Adj A B :=
    (A.1 ⊂ B.1 ∧ ∃ S : Finset ℕ, S ⊆ intervalOne n ∧ S.Nonempty ∧ B.1 \ A.1 = setPow S d) ∨
    (B.1 ⊂ A.1 ∧ ∃ S : Finset ℕ, S ⊆ intervalOne n ∧ S.Nonempty ∧ A.1 \ B.1 = setPow S d)
  symm := by constructor; intro A B h; exact h.symm
  loopless := by constructor; rintro A (⟨h, _⟩ | ⟨h, _⟩) <;> exact lt_irrefl _ h

/-- Adjacency characterization for `powerInclusionGraph n d`. -/
@[simp, grind =] theorem powerInclusionGraph_adj {n d : ℕ} {A B : gridPowerset n d} :
    (powerInclusionGraph n d).Adj A B ↔
      (A.1 ⊂ B.1 ∧ ∃ S : Finset ℕ, S ⊆ intervalOne n ∧ S.Nonempty ∧ B.1 \ A.1 = setPow S d) ∨
      (B.1 ⊂ A.1 ∧ ∃ S : Finset ℕ, S ⊆ intervalOne n ∧ S.Nonempty ∧ A.1 \ B.1 = setPow S d) := by
  rfl

/-- Explicit sequence of `7` subsets of `[3]^2` forming a simple odd cycle of length `7`. -/
def sevenCycleFinset : Fin 7 → Finset (Fin 2 → ℕ)
  | 0 => ∅
  | 1 => setPow {1, 2} 2
  | 2 => setPow {1, 2} 2 \ setPow {2} 2
  | 3 => (setPow {1, 2} 2 \ setPow {2} 2) ∪ setPow {2, 3} 2
  | 4 => ((setPow {1, 2} 2 \ setPow {2} 2) ∪ setPow {2, 3} 2) \ setPow {1} 2
  | 5 => (((setPow {1, 2} 2 \ setPow {2} 2) ∪ setPow {2, 3} 2) \ setPow {1} 2) \ setPow {3} 2
  | 6 => setPow {1, 2, 3} 2

/-- Every set `sevenCycleFinset i` lies in `grid n 2` whenever `3 ≤ n`. -/
theorem sevenCycleFinset_subset_grid {n : ℕ} (hn : 3 ≤ n) (i : Fin 7) :
    sevenCycleFinset i ⊆ grid n 2 := by
  have h123 : ({1, 2, 3} : Finset ℕ) ⊆ intervalOne n := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_intervalOne]; rcases hx with rfl | rfl | rfl <;> omega
  have h12 : ({1, 2} : Finset ℕ) ⊆ intervalOne n := fun x hx ↦ h123 (by simp at hx ⊢; tauto)
  have h23 : ({2, 3} : Finset ℕ) ⊆ intervalOne n := fun x hx ↦ h123 (by simp at hx ⊢; tauto)
  fin_cases i
  · exact Finset.empty_subset _
  · exact setPow_subset_grid h12
  · exact Finset.sdiff_subset.trans (setPow_subset_grid h12)
  · exact Finset.union_subset (Finset.sdiff_subset.trans (setPow_subset_grid h12))
      (setPow_subset_grid h23)
  · exact Finset.sdiff_subset.trans (Finset.union_subset
      (Finset.sdiff_subset.trans (setPow_subset_grid h12)) (setPow_subset_grid h23))
  · exact Finset.sdiff_subset.trans (Finset.sdiff_subset.trans (Finset.union_subset
      (Finset.sdiff_subset.trans (setPow_subset_grid h12)) (setPow_subset_grid h23)))
  · exact setPow_subset_grid h123

/-- Bundled vertex `sevenCycleSet hn i : gridPowerset n 2` for `3 ≤ n` and `i : Fin 7`. -/
def sevenCycleSet {n : ℕ} (hn : 3 ≤ n) (i : Fin 7) : gridPowerset n 2 :=
  ⟨sevenCycleFinset i, mem_gridPowerset.mpr (sevenCycleFinset_subset_grid hn i)⟩

/-- Underlying finset of `sevenCycleSet hn i`. -/
@[simp] theorem sevenCycleSet_coe {n : ℕ} (hn : 3 ≤ n) (i : Fin 7) :
    (sevenCycleSet hn i : Finset (Fin 2 → ℕ)) = sevenCycleFinset i := by rfl

private lemma disjoint_12_sdiff_2_and_23 :
    Disjoint (setPow ({1, 2} : Finset ℕ) 2 \ setPow {2} 2) (setPow {2, 3} 2) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  rw [Finset.mem_sdiff, mem_setPow, mem_setPow] at hx1; rw [mem_setPow] at hx2
  refine hx1.2 fun i ↦ ?_; have hi1 := hx1.1 i; have hi2 := hx2 i
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi1 hi2 ⊢; omega

private lemma setPow_one_subset_sevenCycle3 :
    setPow ({1} : Finset ℕ) 2 ⊆ (setPow {1, 2} 2 \ setPow {2} 2) ∪ setPow {2, 3} 2 := by
  intro x hx; rw [Finset.mem_union]; left
  rw [Finset.mem_sdiff, mem_setPow, mem_setPow]; rw [mem_setPow] at hx
  refine ⟨fun i ↦ by have hi := hx i; simp at hi ⊢; omega, fun h2 ↦ ?_⟩
  have h01 := hx 0; have h02 := h2 0; simp at h01 h02; omega

private lemma setPow_three_subset_sevenCycle4 :
    setPow ({3} : Finset ℕ) 2 ⊆
      ((setPow {1, 2} 2 \ setPow {2} 2) ∪ setPow {2, 3} 2) \ setPow {1} 2 := by
  intro x hx; rw [Finset.mem_sdiff, Finset.mem_union]; rw [mem_setPow] at hx
  refine ⟨Or.inr (mem_setPow.mpr fun i ↦ by have hi := hx i; simp at hi ⊢; omega), fun h1 ↦ ?_⟩
  have h03 := hx 0; have h01 := mem_setPow.mp h1 0; simp at h03 h01; omega

/-- Exact cardinalities `(0, 4, 3, 7, 6, 5, 9)` of the `7` sets in `sevenCycleFinset`. -/
theorem card_sevenCycleFinset :
    (sevenCycleFinset 0).card = 0 ∧ (sevenCycleFinset 1).card = 4 ∧
    (sevenCycleFinset 2).card = 3 ∧ (sevenCycleFinset 3).card = 7 ∧
    (sevenCycleFinset 4).card = 6 ∧ (sevenCycleFinset 5).card = 5 ∧
    (sevenCycleFinset 6).card = 9 := by
  have hsub2 : setPow ({2} : Finset ℕ) 2 ⊆ setPow {1, 2} 2 := setPow_mono (by decide)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (setPow {1, 2} 2).card = 4; rw [card_setPow]; decide
  · change (setPow {1, 2} 2 \ setPow {2} 2).card = 3
    rw [Finset.card_sdiff_of_subset hsub2, card_setPow, card_setPow]; decide
  · change ((setPow {1, 2} 2 \ setPow {2} 2) ∪ setPow {2, 3} 2).card = 7
    rw [Finset.card_union_of_disjoint disjoint_12_sdiff_2_and_23,
      Finset.card_sdiff_of_subset hsub2, card_setPow, card_setPow, card_setPow]; decide
  · change (((setPow {1, 2} 2 \ setPow {2} 2) ∪ setPow {2, 3} 2) \ setPow {1} 2).card = 6
    rw [Finset.card_sdiff_of_subset setPow_one_subset_sevenCycle3,
      Finset.card_union_of_disjoint disjoint_12_sdiff_2_and_23,
      Finset.card_sdiff_of_subset hsub2, card_setPow, card_setPow, card_setPow, card_setPow]; decide
  · change ((((setPow {1, 2} 2 \ setPow {2} 2) ∪ setPow {2, 3} 2) \ setPow {1} 2) \
      setPow {3} 2).card = 5
    rw [Finset.card_sdiff_of_subset setPow_three_subset_sevenCycle4,
      Finset.card_sdiff_of_subset setPow_one_subset_sevenCycle3,
      Finset.card_union_of_disjoint disjoint_12_sdiff_2_and_23,
      Finset.card_sdiff_of_subset hsub2, card_setPow, card_setPow, card_setPow, card_setPow,
      card_setPow]; decide
  · change (setPow {1, 2, 3} 2).card = 9; rw [card_setPow]; decide

/-- Injectivity of `sevenCycleFinset : Fin 7 → Finset (Fin 2 → ℕ)`. -/
theorem sevenCycleFinset_injective : Function.Injective sevenCycleFinset := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := card_sevenCycleFinset
  intro i j hij; have hc := congrArg Finset.card hij
  fin_cases i <;> fin_cases j <;> simp at hc ⊢ <;> omega

private lemma sevenCycle_step_sdiff_five_six :
    sevenCycleFinset 5 ⊂ sevenCycleFinset 6 ∧
      sevenCycleFinset 6 \ sevenCycleFinset 5 = setPow {1, 3} 2 := by
  have hsub : sevenCycleFinset 5 ⊆ sevenCycleFinset 6 := fun x hx ↦ by
    change x ∈ (((setPow {1, 2} 2 \ setPow {2} 2) ∪ setPow {2, 3} 2) \ setPow {1} 2) \
      setPow {3} 2 at hx
    change x ∈ setPow {1, 2, 3} 2
    rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_sdiff] at hx
    rcases hx with ⟨⟨⟨hx12, _⟩ | hx23, _⟩, _⟩
    · exact setPow_mono (by decide) hx12
    · exact setPow_mono (by decide) hx23
  have hsdiff : sevenCycleFinset 6 \ sevenCycleFinset 5 = setPow {1, 3} 2 := by
    ext x
    change x ∈ setPow {1, 2, 3} 2 \
      ((((setPow {1, 2} 2 \ setPow {2} 2) ∪ setPow {2, 3} 2) \ setPow {1} 2) \ setPow {3} 2) ↔
      x ∈ setPow {1, 3} 2
    simp only [Finset.mem_sdiff, Finset.mem_union, mem_setPow]
    have hiff : ∀ S : Finset ℕ, (∀ i : Fin 2, x i ∈ S) ↔ x 0 ∈ S ∧ x 1 ∈ S := fun S ↦
      ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩
    rw [hiff {1, 2, 3}, hiff {1, 2}, hiff {2}, hiff {2, 3}, hiff {1}, hiff {3}, hiff {1, 3}]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h01 : x 0 = 1 <;> by_cases h02 : x 0 = 2 <;> by_cases h03 : x 0 = 3 <;>
      by_cases h11 : x 1 = 1 <;> by_cases h12 : x 1 = 2 <;> by_cases h13 : x 1 = 3 <;>
      simp [h01, h02, h03, h11, h12, h13]
  refine ⟨lt_of_le_of_ne hsub fun heq ↦ ?_, hsdiff⟩
  have hc := congrArg Finset.card heq
  rw [card_sevenCycleFinset.2.2.2.2.2.1, card_sevenCycleFinset.2.2.2.2.2.2] at hc; omega

/-- Consecutive adjacency of `sevenCycleSet hn` in `powerInclusionGraph n 2` along all `7` steps
`0 - 1 - 2 - 3 - 4 - 5 - 6 - 0`. -/
theorem sevenCycleSet_adj_powerInclusionGraph {n : ℕ} (hn : 3 ≤ n) :
    (powerInclusionGraph n 2).Adj (sevenCycleSet hn 0) (sevenCycleSet hn 1) ∧
    (powerInclusionGraph n 2).Adj (sevenCycleSet hn 1) (sevenCycleSet hn 2) ∧
    (powerInclusionGraph n 2).Adj (sevenCycleSet hn 2) (sevenCycleSet hn 3) ∧
    (powerInclusionGraph n 2).Adj (sevenCycleSet hn 3) (sevenCycleSet hn 4) ∧
    (powerInclusionGraph n 2).Adj (sevenCycleSet hn 4) (sevenCycleSet hn 5) ∧
    (powerInclusionGraph n 2).Adj (sevenCycleSet hn 5) (sevenCycleSet hn 6) ∧
    (powerInclusionGraph n 2).Adj (sevenCycleSet hn 6) (sevenCycleSet hn 0) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := card_sevenCycleFinset
  have hsub_int : ∀ {S : Finset ℕ}, S ⊆ {1, 2, 3} → S ⊆ intervalOne n := by
    intro S hS x hx; have hx' := hS hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rw [mem_intervalOne]; rcases hx' with rfl | rfl | rfl <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [powerInclusionGraph_adj]; left
    exact ⟨lt_of_le_of_ne (Finset.empty_subset _) (fun h ↦ by
      have hc := congrArg Finset.card h; simp only [sevenCycleSet_coe] at hc; omega),
      {1, 2}, hsub_int (by decide), ⟨1, by decide⟩, Finset.sdiff_empty⟩
  · rw [powerInclusionGraph_adj]; right
    exact ⟨lt_of_le_of_ne Finset.sdiff_subset (fun h ↦ by
      have hc := congrArg Finset.card h; simp only [sevenCycleSet_coe] at hc; omega),
      {2}, hsub_int (by decide), ⟨2, by decide⟩,
      Finset.sdiff_sdiff_eq_self (setPow_mono (by decide))⟩
  · rw [powerInclusionGraph_adj]; left
    exact ⟨lt_of_le_of_ne Finset.subset_union_left (fun h ↦ by
      have hc := congrArg Finset.card h; simp only [sevenCycleSet_coe] at hc; omega),
      {2, 3}, hsub_int (by decide), ⟨2, by decide⟩,
      Finset.union_sdiff_cancel_left disjoint_12_sdiff_2_and_23⟩
  · rw [powerInclusionGraph_adj]; right
    exact ⟨lt_of_le_of_ne Finset.sdiff_subset (fun h ↦ by
      have hc := congrArg Finset.card h; simp only [sevenCycleSet_coe] at hc; omega),
      {1}, hsub_int (by decide), ⟨1, by decide⟩,
      Finset.sdiff_sdiff_eq_self setPow_one_subset_sevenCycle3⟩
  · rw [powerInclusionGraph_adj]; right
    exact ⟨lt_of_le_of_ne Finset.sdiff_subset (fun h ↦ by
      have hc := congrArg Finset.card h; simp only [sevenCycleSet_coe] at hc; omega),
      {3}, hsub_int (by decide), ⟨3, by decide⟩,
      Finset.sdiff_sdiff_eq_self setPow_three_subset_sevenCycle4⟩
  · rw [powerInclusionGraph_adj]; left
    obtain ⟨hssub, hsdiff⟩ := sevenCycle_step_sdiff_five_six
    exact ⟨hssub, {1, 3}, hsub_int (by decide), ⟨1, by decide⟩, hsdiff⟩
  · rw [powerInclusionGraph_adj]; right
    exact ⟨lt_of_le_of_ne (Finset.empty_subset _) (fun h ↦ by
      have hc := congrArg Finset.card h; simp only [sevenCycleSet_coe] at hc; omega),
      {1, 2, 3}, hsub_int (Finset.Subset.refl _), ⟨1, by decide⟩, Finset.sdiff_empty⟩

/-- Explicit closed walk of length `7` in `powerInclusionGraph n 2` (`3 ≤ n`). -/
def sevenCycleWalk {n : ℕ} (hn : 3 ≤ n) :
    (powerInclusionGraph n 2).Walk (sevenCycleSet hn 0) (sevenCycleSet hn 0) :=
  let h := sevenCycleSet_adj_powerInclusionGraph hn
  .cons h.1 (.cons h.2.1 (.cons h.2.2.1 (.cons h.2.2.2.1 (.cons h.2.2.2.2.1
    (.cons h.2.2.2.2.2.1 (.cons h.2.2.2.2.2.2 .nil))))))

/-- `sevenCycleWalk hn` has exact length `7`. -/
@[simp] theorem length_sevenCycleWalk {n : ℕ} (hn : 3 ≤ n) :
    (sevenCycleWalk hn).length = 7 := by rfl

/-- `sevenCycleWalk hn` is a simple cycle (`SimpleGraph.Walk.IsCycle`) of odd length `7` in
`powerInclusionGraph n 2`. -/
theorem sevenCycleWalk_isCycle_powerInclusionGraph {n : ℕ} (hn : 3 ≤ n) :
    (sevenCycleWalk hn).IsCycle := by
  have hinj : Function.Injective (sevenCycleSet hn) := fun i j hij ↦
    sevenCycleFinset_injective (congrArg Subtype.val hij)
  have hne : ∀ (i j : Fin 7), i ≠ j → sevenCycleSet hn i ≠ sevenCycleSet hn j :=
    fun i j hij h ↦ hij (hinj h)
  have hnodup_tail : (sevenCycleWalk hn).support.tail.Nodup := by
    change [sevenCycleSet hn 1, sevenCycleSet hn 2, sevenCycleSet hn 3,
      sevenCycleSet hn 4, sevenCycleSet hn 5, sevenCycleSet hn 6, sevenCycleSet hn 0].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true]
    exact ⟨⟨hne 1 2 (by decide), hne 1 3 (by decide), hne 1 4 (by decide), hne 1 5 (by decide),
      hne 1 6 (by decide), hne 1 0 (by decide)⟩,
      ⟨hne 2 3 (by decide), hne 2 4 (by decide), hne 2 5 (by decide), hne 2 6 (by decide),
      hne 2 0 (by decide)⟩,
      ⟨hne 3 4 (by decide), hne 3 5 (by decide), hne 3 6 (by decide), hne 3 0 (by decide)⟩,
      ⟨hne 4 5 (by decide), hne 4 6 (by decide), hne 4 0 (by decide)⟩,
      ⟨hne 5 6 (by decide), hne 5 0 (by decide)⟩, ⟨hne 6 0 (by decide), not_false⟩⟩
  have hqpath : (let h := sevenCycleSet_adj_powerInclusionGraph hn
      SimpleGraph.Walk.cons h.2.1 (.cons h.2.2.1 (.cons h.2.2.2.1 (.cons h.2.2.2.2.1
        (.cons h.2.2.2.2.2.1 (.cons h.2.2.2.2.2.2 .nil)))))).IsPath :=
    SimpleGraph.Walk.IsPath.mk' hnodup_tail
  rw [sevenCycleWalk, SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨hqpath, ?_⟩
  simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
    List.not_mem_nil, or_false, Sym2.eq_iff, not_or]
  exact ⟨⟨fun ⟨h, _⟩ ↦ hne 0 1 (by decide) h, fun ⟨h, _⟩ ↦ hne 0 2 (by decide) h⟩,
    ⟨fun ⟨h, _⟩ ↦ hne 0 2 (by decide) h, fun ⟨h, _⟩ ↦ hne 0 3 (by decide) h⟩,
    ⟨fun ⟨h, _⟩ ↦ hne 0 3 (by decide) h, fun ⟨h, _⟩ ↦ hne 0 4 (by decide) h⟩,
    ⟨fun ⟨h, _⟩ ↦ hne 0 4 (by decide) h, fun ⟨h, _⟩ ↦ hne 0 5 (by decide) h⟩,
    ⟨fun ⟨h, _⟩ ↦ hne 0 5 (by decide) h, fun ⟨h, _⟩ ↦ hne 0 6 (by decide) h⟩,
    fun ⟨h, _⟩ ↦ hne 0 6 (by decide) h, fun ⟨_, h⟩ ↦ hne 1 6 (by decide) h⟩

/-- For every `n ≥ 3`, `powerInclusionGraph n 2` contains a length-`7` odd cycle and is not
bipartite. -/
theorem not_isBipartite_powerInclusionGraph {n : ℕ} (hn : 3 ≤ n) :
    ¬ (powerInclusionGraph n 2).IsBipartite := by
  rw [SimpleGraph.isBipartite_iff_not_exists_odd_isCycle]; push Not
  exact ⟨sevenCycleSet hn 0, sevenCycleWalk hn,
    sevenCycleWalk_isCycle_powerInclusionGraph hn, ⟨3, by simp⟩⟩

/-- For `n ≥ 3`, the two-interval square symmetric-difference graph `symmDiffGraph (grid n 2)
((intervalUnionFamily n 2).image fun S ↦ setPow S 2)` contains the same length-`7` odd cycle and
is therefore not bipartite. -/
theorem not_isBipartite_twoIntervalSquareGraph {n : ℕ} (hn : 3 ≤ n) :
    ¬ (symmDiffGraph (grid n 2)
      ((intervalUnionFamily n 2).image fun S ↦ setPow S 2)).IsBipartite := by
  let G₂ := symmDiffGraph (grid n 2) ((intervalUnionFamily n 2).image fun S ↦ setPow S 2)
  let v : Fin 7 → (grid n 2).powerset := fun i ↦
    ⟨sevenCycleFinset i, Finset.mem_powerset.mpr (sevenCycleFinset_subset_grid hn i)⟩
  have h13_mem : ({1, 3} : Finset ℕ) ∈ intervalUnionFamily n 2 := by
    rw [mem_intervalUnionFamily]
    refine ⟨?_, ⟨1, by decide⟩, isUnionAtMostIntervals_of_card_le (by decide)⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_intervalOne]; rcases hx with rfl | rfl <;> omega
  have hIcc_mem : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ 3 → Finset.Icc a b ∈ intervalUnionFamily n 2 :=
    fun a b ha hab hb ↦ intervalUnionFamily_mono (by decide : 1 ≤ 2)
      (subintervalFamily_eq_intervalUnionFamily_one n ▸
        mem_subintervalFamily.mpr (isSubinterval_Icc ha hab (hb.trans hn)))
  have hadj : ∀ (i j : Fin 7) (S : Finset ℕ), S ∈ intervalUnionFamily n 2 →
      ((v i).1 ⊂ (v j).1 ∧ (v j).1 \ (v i).1 = setPow S 2 ∨
       (v j).1 ⊂ (v i).1 ∧ (v i).1 \ (v j).1 = setPow S 2) → G₂.Adj (v i) (v j) := by
    intro i j S hS hstep; rw [symmDiffGraph_adj]
    rcases hstep with ⟨hssub, hsdiff⟩ | ⟨hssub, hsdiff⟩
    · refine ⟨fun heq ↦ hssub.ne (congrArg Subtype.val heq), ?_⟩
      rw [symmDiff_of_le hssub.subset, hsdiff]; exact Finset.mem_image_of_mem _ hS
    · refine ⟨fun heq ↦ hssub.ne (congrArg Subtype.val heq).symm, ?_⟩
      rw [symmDiff_comm, symmDiff_of_le hssub.subset, hsdiff]
      exact Finset.mem_image_of_mem _ hS
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := card_sevenCycleFinset
  have h01 := hadj 0 1 {1, 2} ((by decide : ({1, 2} : Finset ℕ) = Finset.Icc 1 2) ▸
    hIcc_mem 1 2 le_rfl (by decide) (by decide)) (Or.inl ⟨lt_of_le_of_ne (Finset.empty_subset _)
      (fun h ↦ by have hc := congrArg Finset.card h; dsimp [v] at hc; omega), Finset.sdiff_empty⟩)
  have h12 := hadj 1 2 {2} ((by decide : ({2} : Finset ℕ) = Finset.Icc 2 2) ▸
    hIcc_mem 2 2 (by decide) le_rfl (by decide)) (Or.inr ⟨lt_of_le_of_ne Finset.sdiff_subset
      (fun h ↦ by have hc := congrArg Finset.card h; dsimp [v] at hc; omega),
      Finset.sdiff_sdiff_eq_self (setPow_mono (by decide))⟩)
  have h23 := hadj 2 3 {2, 3} ((by decide : ({2, 3} : Finset ℕ) = Finset.Icc 2 3) ▸
    hIcc_mem 2 3 (by decide) (by decide) le_rfl) (Or.inl ⟨lt_of_le_of_ne Finset.subset_union_left
      (fun h ↦ by have hc := congrArg Finset.card h; dsimp [v] at hc; omega),
      Finset.union_sdiff_cancel_left disjoint_12_sdiff_2_and_23⟩)
  have h34 := hadj 3 4 {1} ((by decide : ({1} : Finset ℕ) = Finset.Icc 1 1) ▸
    hIcc_mem 1 1 le_rfl le_rfl (by decide)) (Or.inr ⟨lt_of_le_of_ne Finset.sdiff_subset
      (fun h ↦ by have hc := congrArg Finset.card h; dsimp [v] at hc; omega),
      Finset.sdiff_sdiff_eq_self setPow_one_subset_sevenCycle3⟩)
  have h45 := hadj 4 5 {3} ((by decide : ({3} : Finset ℕ) = Finset.Icc 3 3) ▸
    hIcc_mem 3 3 (by decide) le_rfl le_rfl) (Or.inr ⟨lt_of_le_of_ne Finset.sdiff_subset
      (fun h ↦ by have hc := congrArg Finset.card h; dsimp [v] at hc; omega),
      Finset.sdiff_sdiff_eq_self setPow_three_subset_sevenCycle4⟩)
  have h56 := hadj 5 6 {1, 3} h13_mem (Or.inl sevenCycle_step_sdiff_five_six)
  have h60 := hadj 6 0 {1, 2, 3} ((by decide : ({1, 2, 3} : Finset ℕ) = Finset.Icc 1 3) ▸
    hIcc_mem 1 3 le_rfl (by decide) le_rfl) (Or.inr ⟨lt_of_le_of_ne (Finset.empty_subset _)
      (fun h ↦ by have hc := congrArg Finset.card h; dsimp [v] at hc; omega), Finset.sdiff_empty⟩)
  let w : G₂.Walk (v 0) (v 0) :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h56 (.cons h60 .nil))))))
  rw [SimpleGraph.isBipartite_iff_forall_walk_even]; push Not
  refine ⟨v 0, w, ?_⟩; have hwlen : w.length = 7 := rfl; rw [hwlen]; decide

end Papers.arxiv_2408_15144
