module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bespalov, Dirk Praetorius, Thomas
   Round, Andrey Savinov, "Goal-Oriented Error Estimation and Adaptivity for Stochastic
   Collocation FEM", arXiv:2406.05028, https://arxiv.org/abs/2406.05028. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05028.ProblemFormulation
public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.Approximation.Leja.RealProjection
public import PaperLib.NumericalAnalysis.Approximation.LowerGrid.Basic
public import PaperLib.NumericalAnalysis.Approximation.LowerGrid.Lebesgue
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Sparse Grid Collocation and Parametric Enrichment (Section 3.2)

This module formalizes Section 3.2 of Bespalov, Praetorius, Round, and Savinov
(`arXiv:2406.05028`, `goascfem_revised.tex`, lines 601–685) under standard Lean axioms,
covering:

* 1-based monotone (downward-closed) multi-index sets `Λ ⊆ (Fin M → ℕ)`, the unit multi-index
  `1`, the margin `K(Λ)` and reduced margin `R(Λ)`, and monotonicity preservation under
  enrichment `Λ ∪ Υ` for any `Υ ⊆ R(Λ)`.
* Strictly increasing node-count functions `κ : ℕ → ℕ` with `κ 0 = 0` and `κ 1 = 1` (including
  the Leja node count `lejaNodeCount` and Clenshaw–Curtis doubling node count `ccNodeCount`), the
  0-based lower-set box expansion `boxExpansion κ Λ`, and the sparse grid `sparseGridOnCube` on
  `ParamDomain M = Fin M → Set.Icc (-1 : ℝ) 1`.
* Concrete nested 1D collocation sequences: real-projected Leja sequences from `Leja` and the
  explicit Clenshaw–Curtis doubling sequence `ccDoubleSeq`, proved to lie in `[-1, 1]`, be
  injective, and recover the Chebyshev–Lobatto dyadic grids `cos (j * π / 2^r)`.
* Multivariate Lagrange basis polynomials and continuous basis functions (`lagrangeBasisPoly`,
  `lagrangeBasisCont`) via `LowerGrid.lowerInterpPoly` on `boxExpansion κ Λ`, with Kronecker-delta
  nodal evaluation, `MemLp` integrability for arbitrary finite Borel measures, linear independence,
  the vector-valued collocation interpolation operators `scInterpCont` and `scInterpLp`, nested-grid
  polynomial reproduction, and the exact SC-FEM degree-of-freedom dimension formula
  `dim(X_•) * #Y_•`.

## Main declarations

* `Papers.arxiv_2406_05028.unitMultiIndex`, `Papers.arxiv_2406_05028.IsOneBasedMonotone`,
  `Papers.arxiv_2406_05028.margin`, `Papers.arxiv_2406_05028.reducedMargin`, and
  `Papers.arxiv_2406_05028.isOneBasedMonotone_union_of_subset_reducedMargin`.
* `Papers.arxiv_2406_05028.IsNodeCountFun`, `Papers.arxiv_2406_05028.lejaNodeCount`,
  `Papers.arxiv_2406_05028.ccNodeCount`, `Papers.arxiv_2406_05028.boxExpansion`,
  `Papers.arxiv_2406_05028.sparseGrid`, and `Papers.arxiv_2406_05028.sparseGridOnCube`.
* `Papers.arxiv_2406_05028.ccDoubleSeq`, `Papers.arxiv_2406_05028.ccDoubleSeq_mem_Icc`,
  `Papers.arxiv_2406_05028.ccDoubleSeq_image_range_eq_chebyshevLobatto`, and
  `Papers.arxiv_2406_05028.injective_ccDoubleSeq`.
* `Papers.arxiv_2406_05028.lagrangeBasisPoly`, `Papers.arxiv_2406_05028.lagrangeBasisCont`,
  `Papers.arxiv_2406_05028.scInterpCont`, `Papers.arxiv_2406_05028.scInterpLp`,
  `Papers.arxiv_2406_05028.lagrangeBasis_reproduce_of_subset`,
  `Papers.arxiv_2406_05028.scInterpCont_eq_of_subset`,
  `Papers.arxiv_2406_05028.scFESpace`, and `Papers.arxiv_2406_05028.finrank_scFESpace`.

## Source correspondence

`goascfem_revised.tex` (`\label{sec:sparse:grids}`, lines 601–685):
* Monotone index sets, margin, reduced margin, and enrichment monotonicity:
  `IsOneBasedMonotone`, `unitMultiIndex`, `margin`, `reducedMargin`,
  `isOneBasedMonotone_union_of_subset_reducedMargin`.
* Node-count function `κ` and sparse grid `Y_Λ`: `IsNodeCountFun`, `lejaNodeCount`, `ccNodeCount`,
  `ccDoubleSeq`, `boxExpansion`, `ParamDomain`, `sparseGrid`, `sparseGridOnCube`,
  `sparseGridOnCube_mono`, `sparseGridOnCube_union`.
* SC-FEM interpolant, Lagrange basis, and DOF count:
  `lagrangeBasisPoly`, `lagrangeBasisCont`, `lagrangeBasisCont_eval_node`, `scInterpCont`,
  `scInterpLp`, `scInterpCont_eval_node`, `scInterpCont_eq_of_subset`, `scFESpace`,
  `finrank_scFESpace`.

## Formalization notes

None for Section 3.2.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2406_05028

/-! ### 1. 1-Based Monotone Index Sets, Margin, and Reduced Margin -/

/-- The all-ones multi-index `1 = (1, ..., 1)` in `Fin M → ℕ`. -/
def unitMultiIndex (M : ℕ) : Fin M → ℕ :=
  fun _ ↦ 1

/-- Definitional unfolding of `unitMultiIndex`. -/
theorem unitMultiIndex_def (M : ℕ) : unitMultiIndex M = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem unitMultiIndex_apply (M : ℕ) (m : Fin M) : unitMultiIndex M m = 1 := by rfl

/-- A finite set `Λ ⊆ Fin M → ℕ` is 1-based monotone (downward closed in `ℕ_{≥ 1}^M`) if every
multi-index `ν ∈ Λ` has entries `≥ 1` and decreasing any entry `ν m > 1` by `1` remains in `Λ`. -/
def IsOneBasedMonotone {M : ℕ} (Λ : Finset (Fin M → ℕ)) : Prop :=
  (∀ ν ∈ Λ, ∀ m, 1 ≤ ν m) ∧
    (∀ ν ∈ Λ, ∀ m, 1 < ν m → Function.update ν m (ν m - 1) ∈ Λ)

/-- Definitional unfolding of `IsOneBasedMonotone`. -/
theorem isOneBasedMonotone_def {M : ℕ} (Λ : Finset (Fin M → ℕ)) :
    IsOneBasedMonotone Λ ↔
      (∀ ν ∈ Λ, ∀ m, 1 ≤ ν m) ∧
        (∀ ν ∈ Λ, ∀ m, 1 < ν m → Function.update ν m (ν m - 1) ∈ Λ) := by rfl

/-- Characterization of `IsOneBasedMonotone`. -/
theorem isOneBasedMonotone_iff {M : ℕ} (Λ : Finset (Fin M → ℕ)) :
    IsOneBasedMonotone Λ ↔
      (∀ ν ∈ Λ, ∀ m, 1 ≤ ν m) ∧
        (∀ ν ∈ Λ, ∀ m, 1 < ν m → Function.update ν m (ν m - 1) ∈ Λ) := by rfl

/-- Every coordinate of a multi-index in a 1-based monotone set is at least `1`. -/
theorem IsOneBasedMonotone.one_le {M : ℕ} {Λ : Finset (Fin M → ℕ)} (hΛ : IsOneBasedMonotone Λ)
    {ν : Fin M → ℕ} (hν : ν ∈ Λ) (m : Fin M) : 1 ≤ ν m :=
  hΛ.1 ν hν m

/-- Decreasing any coordinate `ν m > 1` by `1` keeps a multi-index inside a 1-based monotone set.
-/
theorem IsOneBasedMonotone.update_sub_one_mem {M : ℕ} {Λ : Finset (Fin M → ℕ)}
    (hΛ : IsOneBasedMonotone Λ) {ν : Fin M → ℕ} (hν : ν ∈ Λ) {m : Fin M} (hm : 1 < ν m) :
    Function.update ν m (ν m - 1) ∈ Λ :=
  hΛ.2 ν hν m hm

/-- The singleton `{unitMultiIndex M}` is 1-based monotone. -/
theorem isOneBasedMonotone_singleton_one (M : ℕ) :
    IsOneBasedMonotone ({unitMultiIndex M} : Finset (Fin M → ℕ)) := by
  refine ⟨fun ν hν m ↦ ?_, fun ν hν m hm ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hν, unitMultiIndex_apply]
  · rw [Finset.mem_singleton.mp hν, unitMultiIndex_apply] at hm
    omega

/-- Every nonempty 1-based monotone index set contains `unitMultiIndex M`. -/
theorem IsOneBasedMonotone.unitMultiIndex_mem_of_nonempty {M : ℕ} {Λ : Finset (Fin M → ℕ)}
    (hΛ : IsOneBasedMonotone Λ) (hne : Λ.Nonempty) : unitMultiIndex M ∈ Λ := by
  have hstep : ∀ k : ℕ, ∀ ν ∈ Λ, (∑ m : Fin M, (ν m - 1)) = k → unitMultiIndex M ∈ Λ := by
    intro k
    induction k with
    | zero =>
      intro ν hν hsum
      have hall : ν = unitMultiIndex M := by
        funext m
        have hle : ν m - 1 ≤ ∑ j : Fin M, (ν j - 1) :=
          Finset.single_le_sum (f := fun j : Fin M ↦ ν j - 1)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)
        have h1 := hΛ.one_le hν m
        rw [unitMultiIndex_apply]
        omega
      rwa [← hall]
    | succ k ih =>
      intro ν hν hsum
      have hex : ∃ m : Fin M, 1 < ν m := by
        by_contra hall; push Not at hall
        have hzero : (∑ m : Fin M, (ν m - 1)) = 0 :=
          Finset.sum_eq_zero fun m _ ↦ by have := hall m; omega
        omega
      obtain ⟨m, hm⟩ := hex
      have hν' : Function.update ν m (ν m - 1) ∈ Λ := hΛ.update_sub_one_mem hν hm
      refine ih _ hν' ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)] at hsum ⊢
      have hother : ∑ j ∈ Finset.univ.erase m, (Function.update ν m (ν m - 1) j - 1) =
          ∑ j ∈ Finset.univ.erase m, (ν j - 1) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      rw [Function.update_self, hother]
      omega
  obtain ⟨ν, hν⟩ := hne
  exact hstep _ ν hν rfl

/-- Negative witness: for `M ≥ 1`, `{0}` is not 1-based monotone. -/
theorem not_isOneBasedMonotone_singleton_zero {M : ℕ} (hM : 1 ≤ M) :
    ¬ IsOneBasedMonotone ({(0 : Fin M → ℕ)} : Finset (Fin M → ℕ)) := fun h ↦ by
  have := h.one_le (Finset.mem_singleton_self 0) ⟨0, hM⟩
  simp at this

/-- Negative witness: for `M ≥ 1`, `{fun _ ↦ 2}` is not 1-based monotone. -/
theorem not_isOneBasedMonotone_singleton_two {M : ℕ} (hM : 1 ≤ M) :
    ¬ IsOneBasedMonotone ({fun _ : Fin M ↦ (2 : ℕ)} : Finset (Fin M → ℕ)) := fun h ↦ by
  let m₀ : Fin M := ⟨0, hM⟩
  have hmem := h.update_sub_one_mem (Finset.mem_singleton_self _) (m := m₀) (by decide)
  rw [Finset.mem_singleton] at hmem
  have := congr_fun hmem m₀
  simp [m₀] at this

/-- The margin `K(Λ)` of an index set `Λ`: multi-indices outside `Λ` obtained by incrementing one
coordinate of an element of `Λ` by `1`. -/
def margin {M : ℕ} (Λ : Finset (Fin M → ℕ)) : Finset (Fin M → ℕ) :=
  (Λ.biUnion fun μ ↦ Finset.univ.image fun m ↦ Function.update μ m (μ m + 1)).filter (· ∉ Λ)

/-- Definitional unfolding of `margin`. -/
theorem margin_def {M : ℕ} (Λ : Finset (Fin M → ℕ)) :
    margin Λ =
      (Λ.biUnion fun μ ↦ Finset.univ.image fun m ↦ Function.update μ m (μ m + 1)).filter
        (· ∉ Λ) := by rfl

/-- Membership characterization of `margin Λ` when every element of `Λ` has coordinates `≥ 1`. -/
theorem mem_margin_iff {M : ℕ} {Λ : Finset (Fin M → ℕ)} (hΛ : ∀ μ ∈ Λ, ∀ m, 1 ≤ μ m)
    {ν : Fin M → ℕ} :
    ν ∈ margin Λ ↔
      (∀ m, 1 ≤ ν m) ∧ ν ∉ Λ ∧ ∃ m, 1 < ν m ∧ Function.update ν m (ν m - 1) ∈ Λ := by
  rw [margin_def, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨μ, hμ, hmem⟩, hnot⟩
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hmem
    refine ⟨fun j ↦ ?_, hnot, m, ?_, ?_⟩
    · by_cases hj : j = m
      · subst hj; rw [Function.update_self]; have := hΛ μ hμ j; omega
      · rw [Function.update_of_ne hj]; exact hΛ μ hμ j
    · rw [Function.update_self]; have := hΛ μ hμ m; omega
    · rw [Function.update_self, Nat.add_sub_cancel, Function.update_idem, Function.update_eq_self]
      exact hμ
  · rintro ⟨_, hnot, m, hm, hmem⟩
    refine ⟨⟨Function.update ν m (ν m - 1), hmem, Finset.mem_image.mpr
      ⟨m, Finset.mem_univ m, ?_⟩⟩, hnot⟩
    rw [Function.update_idem, Function.update_self, Nat.sub_add_cancel (by omega),
      Function.update_eq_self]

/-- The reduced margin `R(Λ)` of `Λ`: elements `ν` of the margin `K(Λ)` all of whose downward
1-based neighbors `ν - e_m` (`ν m > 1`) already lie in `Λ`. -/
def reducedMargin {M : ℕ} (Λ : Finset (Fin M → ℕ)) : Finset (Fin M → ℕ) :=
  (margin Λ).filter fun ν ↦ ∀ m, 1 < ν m → Function.update ν m (ν m - 1) ∈ Λ

/-- Definitional unfolding of `reducedMargin`. -/
theorem reducedMargin_def {M : ℕ} (Λ : Finset (Fin M → ℕ)) :
    reducedMargin Λ =
      (margin Λ).filter fun ν ↦ ∀ m, 1 < ν m → Function.update ν m (ν m - 1) ∈ Λ := by rfl

/-- Membership characterization of `reducedMargin Λ`. -/
@[simp, grind =]
theorem mem_reducedMargin_iff {M : ℕ} {Λ : Finset (Fin M → ℕ)} {ν : Fin M → ℕ} :
    ν ∈ reducedMargin Λ ↔
      ν ∈ margin Λ ∧ ∀ m, 1 < ν m → Function.update ν m (ν m - 1) ∈ Λ := by
  simp [reducedMargin_def]

/-- Expanded membership characterization of `reducedMargin Λ` when every element of `Λ` has
coordinates `≥ 1`. -/
theorem mem_reducedMargin_iff_of_one_le {M : ℕ} {Λ : Finset (Fin M → ℕ)}
    (hΛ : ∀ μ ∈ Λ, ∀ m, 1 ≤ μ m) {ν : Fin M → ℕ} :
    ν ∈ reducedMargin Λ ↔
      (∀ m, 1 ≤ ν m) ∧ ν ∉ Λ ∧ (∃ m, 1 < ν m ∧ Function.update ν m (ν m - 1) ∈ Λ) ∧
        (∀ m, 1 < ν m → Function.update ν m (ν m - 1) ∈ Λ) := by
  rw [mem_reducedMargin_iff, mem_margin_iff hΛ]; tauto

/-- The reduced margin `R(Λ)` is a subset of the margin `K(Λ)`. -/
theorem reducedMargin_subset_margin {M : ℕ} (Λ : Finset (Fin M → ℕ)) :
    reducedMargin Λ ⊆ margin Λ :=
  Finset.filter_subset _ _

/-- Every multi-index in `reducedMargin Λ` lies outside `Λ`. -/
theorem notMem_of_mem_reducedMargin {M : ℕ} {Λ : Finset (Fin M → ℕ)} {ν : Fin M → ℕ}
    (hν : ν ∈ reducedMargin Λ) : ν ∉ Λ :=
  (Finset.mem_filter.mp (reducedMargin_subset_margin Λ hν)).2

/-- `Λ` and `reducedMargin Λ` are disjoint. -/
theorem disjoint_reducedMargin {M : ℕ} (Λ : Finset (Fin M → ℕ)) :
    Disjoint Λ (reducedMargin Λ) :=
  Finset.disjoint_right.mpr fun _ hν ↦ notMem_of_mem_reducedMargin hν

/-- If `Λ` is 1-based monotone and `Υ ⊆ reducedMargin Λ`, then `Λ ∪ Υ` is 1-based monotone. -/
theorem isOneBasedMonotone_union_of_subset_reducedMargin {M : ℕ} {Λ Υ : Finset (Fin M → ℕ)}
    (hΛ : IsOneBasedMonotone Λ) (hΥ : Υ ⊆ reducedMargin Λ) : IsOneBasedMonotone (Λ ∪ Υ) := by
  refine ⟨fun ν hν m ↦ ?_, fun ν hν m hm ↦ ?_⟩
  · rcases Finset.mem_union.mp hν with hνΛ | hνΥ
    · exact hΛ.one_le hνΛ m
    · exact ((mem_margin_iff hΛ.1).mp (reducedMargin_subset_margin Λ (hΥ hνΥ))).1 m
  · rcases Finset.mem_union.mp hν with hνΛ | hνΥ
    · exact Finset.mem_union_left Υ (hΛ.update_sub_one_mem hνΛ hm)
    · exact Finset.mem_union_left Υ ((mem_reducedMargin_iff.mp (hΥ hνΥ)).2 m hm)

/-- Enriching a 1-based monotone index set `Λ` with its entire reduced margin `R(Λ)` preserves
1-based monotonicity. -/
theorem isOneBasedMonotone_union_reducedMargin {M : ℕ} {Λ : Finset (Fin M → ℕ)}
    (hΛ : IsOneBasedMonotone Λ) : IsOneBasedMonotone (Λ ∪ reducedMargin Λ) :=
  isOneBasedMonotone_union_of_subset_reducedMargin hΛ le_rfl

/-- Adding any single multi-index from `R(Λ)` to a 1-based monotone set `Λ` preserves 1-based
monotonicity. -/
theorem isOneBasedMonotone_insert_of_mem_reducedMargin {M : ℕ} {Λ : Finset (Fin M → ℕ)}
    (hΛ : IsOneBasedMonotone Λ) {ν : Fin M → ℕ} (hν : ν ∈ reducedMargin Λ) :
    IsOneBasedMonotone (Λ ∪ {ν}) :=
  isOneBasedMonotone_union_of_subset_reducedMargin hΛ (Finset.singleton_subset_iff.mpr hν)

/-! ### 2. Node-Count Functions, Lower-Set Bridge, Sparse Grids, and 1D Nested Nodes -/

/-- A node-count function `κ : ℕ → ℕ` is strictly increasing with `κ 0 = 0` and `κ 1 = 1`. -/
def IsNodeCountFun (κ : ℕ → ℕ) : Prop :=
  StrictMono κ ∧ κ 0 = 0 ∧ κ 1 = 1

/-- Definitional unfolding of `IsNodeCountFun`. -/
theorem isNodeCountFun_def (κ : ℕ → ℕ) :
    IsNodeCountFun κ ↔ StrictMono κ ∧ κ 0 = 0 ∧ κ 1 = 1 := by rfl

/-- Characterization of `IsNodeCountFun`. -/
theorem isNodeCountFun_iff (κ : ℕ → ℕ) :
    IsNodeCountFun κ ↔ StrictMono κ ∧ κ 0 = 0 ∧ κ 1 = 1 := by rfl

/-- Every node-count function is at least `n` at index `n`. -/
theorem IsNodeCountFun.le_self {κ : ℕ → ℕ} (hκ : IsNodeCountFun κ) (n : ℕ) : n ≤ κ n :=
  hκ.1.id_le n

/-- Every node-count function maps any `n ≥ 1` to a positive value `≥ 1`. -/
theorem IsNodeCountFun.pos_of_one_le {κ : ℕ → ℕ} (hκ : IsNodeCountFun κ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ κ n :=
  hκ.2.2 ▸ hκ.1.monotone hn

/-- Linear node-count function `κ(i) = i` for nested Leja nodes. -/
def lejaNodeCount : ℕ → ℕ :=
  id

/-- Definitional unfolding of `lejaNodeCount`. -/
theorem lejaNodeCount_def (i : ℕ) : lejaNodeCount i = i := by rfl

/-- `lejaNodeCount` is a valid node-count function. -/
theorem isNodeCountFun_lejaNodeCount : IsNodeCountFun lejaNodeCount :=
  ⟨strictMono_id, rfl, rfl⟩

/-- Doubling-rule node-count function `κ(0) = 0`, `κ(1) = 1`, `κ(i) = 2^(i - 1) + 1` (`i ≥ 2`) for
nested Clenshaw–Curtis nodes. -/
def ccNodeCount (i : ℕ) : ℕ :=
  if i ≤ 1 then i else 2 ^ (i - 1) + 1

/-- Definitional unfolding of `ccNodeCount`. -/
theorem ccNodeCount_def (i : ℕ) : ccNodeCount i = if i ≤ 1 then i else 2 ^ (i - 1) + 1 := by rfl

@[simp, grind =]
theorem ccNodeCount_zero : ccNodeCount 0 = 0 := by rfl

@[simp, grind =]
theorem ccNodeCount_one : ccNodeCount 1 = 1 := by rfl

/-- Explicit formula for `ccNodeCount` when `i ≥ 2`. -/
theorem ccNodeCount_of_two_le {i : ℕ} (hi : 2 ≤ i) : ccNodeCount i = 2 ^ (i - 1) + 1 := by
  rw [ccNodeCount_def]
  split_ifs
  · omega
  · rfl

/-- `ccNodeCount` is a valid node-count function. -/
theorem isNodeCountFun_ccNodeCount : IsNodeCountFun ccNodeCount := by
  refine ⟨strictMono_nat_of_lt_succ fun n ↦ ?_, rfl, rfl⟩
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
  · decide
  · decide
  · rw [ccNodeCount_of_two_le hn, ccNodeCount_of_two_le (by omega),
      show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ']
    have := Nat.two_pow_pos (n - 1)
    omega

/-- The 0-based lower-set box expansion `⋃_{ν ∈ Λ} B(κ ∘ ν)` in `Fin M → ℕ` bridging 1-based
index sets `Λ` to `LowerGrid`. -/
def boxExpansion {M : ℕ} (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) : Finset (Fin M → ℕ) :=
  Λ.biUnion fun ν ↦ LowerGrid.boxFinset (fun m ↦ κ (ν m))

/-- Definitional unfolding of `boxExpansion`. -/
theorem boxExpansion_def {M : ℕ} (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) :
    boxExpansion κ Λ = Λ.biUnion fun ν ↦ LowerGrid.boxFinset (fun m ↦ κ (ν m)) := by rfl

/-- Membership characterization of `boxExpansion κ Λ`. -/
@[simp, grind =]
theorem mem_boxExpansion_iff {M : ℕ} {κ : ℕ → ℕ} {Λ : Finset (Fin M → ℕ)}
    {α : Fin M → ℕ} :
    α ∈ boxExpansion κ Λ ↔ ∃ ν ∈ Λ, ∀ m, α m < κ (ν m) := by
  simp [boxExpansion_def]

/-- Every box expansion `boxExpansion κ Λ` is a 0-based finite lower set. -/
theorem isLowerFinset_boxExpansion {M : ℕ} (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) :
    LowerGrid.IsLowerFinset (boxExpansion κ Λ) := by
  rw [LowerGrid.isLowerFinset_iff]
  intro ν hν μ hμ
  obtain ⟨ρ, hρ, hlt⟩ := mem_boxExpansion_iff.mp hν
  exact mem_boxExpansion_iff.mpr ⟨ρ, hρ, fun m ↦ lt_of_le_of_lt (hμ m) (hlt m)⟩

/-- `boxExpansion κ` is monotone with respect to inclusion of multi-index sets. -/
theorem boxExpansion_mono {M : ℕ} (κ : ℕ → ℕ) {Λ₁ Λ₂ : Finset (Fin M → ℕ)} (hΛ : Λ₁ ⊆ Λ₂) :
    boxExpansion κ Λ₁ ⊆ boxExpansion κ Λ₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ hΛ

/-- `boxExpansion κ` distributes over finite unions. -/
theorem boxExpansion_union {M : ℕ} (κ : ℕ → ℕ) (Λ₁ Λ₂ : Finset (Fin M → ℕ)) :
    boxExpansion κ (Λ₁ ∪ Λ₂) = boxExpansion κ Λ₁ ∪ boxExpansion κ Λ₂ := by
  ext α
  simp only [mem_boxExpansion_iff, Finset.mem_union]
  exact ⟨fun ⟨ν, h, hlt⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨ν, h1, hlt⟩) (fun h2 ↦ Or.inr ⟨ν, h2, hlt⟩),
    fun h ↦ h.elim (fun ⟨ν, h1, hlt⟩ ↦ ⟨ν, Or.inl h1, hlt⟩)
      (fun ⟨ν, h2, hlt⟩ ↦ ⟨ν, Or.inr h2, hlt⟩)⟩

/-- The box expansion of `{unitMultiIndex M}` when `κ 1 = 1` is `{0}`. -/
@[simp, grind =]
theorem boxExpansion_singleton_one {M : ℕ} {κ : ℕ → ℕ} (hκ1 : κ 1 = 1) :
    boxExpansion κ ({unitMultiIndex M} : Finset (Fin M → ℕ)) = {0} := by
  ext α
  simp only [mem_boxExpansion_iff, Finset.mem_singleton, exists_eq_left, unitMultiIndex_apply,
    hκ1]
  simp [funext_iff]

/-- The sparse grid `Y_Λ` in `Fin M → ℝ` associated with 1D node sequences `p`, node-count
function `κ`, and multi-index set `Λ`. -/
noncomputable def sparseGrid {M : ℕ} (p : Fin M → ℕ → ℝ) (κ : ℕ → ℕ)
    (Λ : Finset (Fin M → ℕ)) : Finset (Fin M → ℝ) :=
  LowerGrid.lowerGrid p (boxExpansion κ Λ)

/-- Definitional unfolding of `sparseGrid`. -/
theorem sparseGrid_def {M : ℕ} (p : Fin M → ℕ → ℝ) (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) :
    sparseGrid p κ Λ = LowerGrid.lowerGrid p (boxExpansion κ Λ) := by rfl

/-- Membership characterization of `sparseGrid p κ Λ`. -/
@[simp, grind =]
theorem mem_sparseGrid_iff {M : ℕ} {p : Fin M → ℕ → ℝ} {κ : ℕ → ℕ} {Λ : Finset (Fin M → ℕ)}
    {x : Fin M → ℝ} :
    x ∈ sparseGrid p κ Λ ↔ ∃ ν ∈ Λ, ∀ m, ∃ j < κ (ν m), p m j = x m := by
  rw [sparseGrid_def, LowerGrid.mem_lowerGrid]
  constructor
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨ν, hν, hlt⟩ := mem_boxExpansion_iff.mp hα
    exact ⟨ν, hν, fun m ↦ ⟨α m, hlt m, rfl⟩⟩
  · rintro ⟨ν, hν, hex⟩
    choose α hlt heq using hex
    exact ⟨α, mem_boxExpansion_iff.mpr ⟨ν, hν, hlt⟩, funext heq⟩

/-- Monotonicity of `sparseGrid p κ` under inclusion of multi-index sets. -/
theorem sparseGrid_mono {M : ℕ} (p : Fin M → ℕ → ℝ) (κ : ℕ → ℕ) {Λ₁ Λ₂ : Finset (Fin M → ℕ)}
    (hΛ : Λ₁ ⊆ Λ₂) : sparseGrid p κ Λ₁ ⊆ sparseGrid p κ Λ₂ := by
  intro x hx
  rw [sparseGrid_def, LowerGrid.mem_lowerGrid] at hx ⊢
  obtain ⟨α, hα, rfl⟩ := hx
  exact ⟨α, boxExpansion_mono κ hΛ hα, rfl⟩

/-- The sparse grid `Y_Λ` on the parameter cube `ParamDomain M = Fin M → Set.Icc (-1 : ℝ) 1`. -/
noncomputable def sparseGridOnCube {M : ℕ} (p : Fin M → ℕ → ℝ)
    (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (κ : ℕ → ℕ)
    (Λ : Finset (Fin M → ℕ)) : Finset (ParamDomain M) := by
  classical exact (boxExpansion κ Λ).image fun α m ↦ ⟨p m (α m), hp_mem m (α m)⟩

/-- Definitional unfolding of `sparseGridOnCube`. -/
theorem sparseGridOnCube_def {M : ℕ} (p : Fin M → ℕ → ℝ)
    (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) :
    sparseGridOnCube p hp_mem κ Λ =
      (by classical exact (boxExpansion κ Λ).image fun α m ↦ ⟨p m (α m), hp_mem m (α m)⟩) := by
  rfl

/-- Membership characterization of `sparseGridOnCube`. -/
@[simp, grind =]
theorem mem_sparseGridOnCube_iff {M : ℕ} {p : Fin M → ℕ → ℝ}
    {hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1} {κ : ℕ → ℕ} {Λ : Finset (Fin M → ℕ)}
    {y : ParamDomain M} :
    y ∈ sparseGridOnCube p hp_mem κ Λ ↔ ∃ ν ∈ Λ, ∀ m, ∃ j < κ (ν m), p m j = (y m : ℝ) := by
  classical
  rw [sparseGridOnCube_def, Finset.mem_image]
  constructor
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨ν, hν, hlt⟩ := mem_boxExpansion_iff.mp hα
    exact ⟨ν, hν, fun m ↦ ⟨α m, hlt m, rfl⟩⟩
  · rintro ⟨ν, hν, hex⟩
    choose α hlt heq using hex
    refine ⟨α, mem_boxExpansion_iff.mpr ⟨ν, hν, hlt⟩, ?_⟩
    funext m; exact Subtype.ext (heq m)

/-- A point `y : ParamDomain M` lies in `sparseGridOnCube` iff its underlying vector in
`Fin M → ℝ` lies in `sparseGrid`. -/
theorem mem_sparseGridOnCube_iff_mem_sparseGrid {M : ℕ} {p : Fin M → ℕ → ℝ}
    {hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1} {κ : ℕ → ℕ} {Λ : Finset (Fin M → ℕ)}
    {y : ParamDomain M} :
    y ∈ sparseGridOnCube p hp_mem κ Λ ↔ (fun m ↦ (y m : ℝ)) ∈ sparseGrid p κ Λ := by
  rw [mem_sparseGridOnCube_iff, mem_sparseGrid_iff]

/-- Tensor-product union formula `Y_Λ = ⋃_{ν ∈ Λ} ∏_m Y_m^{κ(ν_m)}` for `sparseGridOnCube`. -/
theorem sparseGridOnCube_eq_biUnion_prod {M : ℕ} (p : Fin M → ℕ → ℝ)
    (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) :
    sparseGridOnCube p hp_mem κ Λ =
      Λ.biUnion fun ν ↦
        Fintype.piFinset fun m ↦ (Finset.range (κ (ν m))).image fun j ↦ ⟨p m j, hp_mem m j⟩ := by
  classical
  ext y
  rw [mem_sparseGridOnCube_iff, Finset.mem_biUnion]
  refine ⟨fun ⟨ν, hν, hex⟩ ↦ ⟨ν, hν, Fintype.mem_piFinset.mpr fun m ↦ ?_⟩,
    fun ⟨ν, hν, hy⟩ ↦ ⟨ν, hν, fun m ↦ ?_⟩⟩
  · obtain ⟨j, hj, heq⟩ := hex m
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, Subtype.ext heq⟩
  · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hy m)
    exact ⟨j, Finset.mem_range.mp hj, congrArg Subtype.val heq⟩

/-- Monotonicity of `sparseGridOnCube` under inclusion of index sets. -/
theorem sparseGridOnCube_mono {M : ℕ} (p : Fin M → ℕ → ℝ)
    (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (κ : ℕ → ℕ) {Λ₁ Λ₂ : Finset (Fin M → ℕ)}
    (hΛ : Λ₁ ⊆ Λ₂) :
    sparseGridOnCube p hp_mem κ Λ₁ ⊆ sparseGridOnCube p hp_mem κ Λ₂ := by
  classical
  rw [sparseGridOnCube_def, sparseGridOnCube_def]
  exact Finset.image_subset_image (boxExpansion_mono κ hΛ)

/-- Union identity for `sparseGridOnCube`. -/
theorem sparseGridOnCube_union {M : ℕ} (p : Fin M → ℕ → ℝ)
    (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (κ : ℕ → ℕ) (Λ₁ Λ₂ : Finset (Fin M → ℕ)) :
    sparseGridOnCube p hp_mem κ (Λ₁ ∪ Λ₂) =
      sparseGridOnCube p hp_mem κ Λ₁ ∪ sparseGridOnCube p hp_mem κ Λ₂ := by
  classical
  rw [sparseGridOnCube_def, sparseGridOnCube_def, sparseGridOnCube_def, boxExpansion_union,
    Finset.image_union]

/-- Exact cardinality of `sparseGridOnCube` when each 1D node sequence is injective. -/
theorem card_sparseGridOnCube_eq {M : ℕ} {p : Fin M → ℕ → ℝ}
    (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (hp_inj : ∀ m, Function.Injective (p m))
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) :
    (sparseGridOnCube p hp_mem κ Λ).card = (boxExpansion κ Λ).card := by
  classical
  rw [sparseGridOnCube_def]
  refine Finset.card_image_of_injective _ fun α β h ↦ funext fun m ↦
    hp_inj m (congrArg Subtype.val (congr_fun h m))

/-- Non-degenerate witness: for `κ 1 = 1` and injective coordinate sequences in `[-1, 1]`, the
sparse grid on `{unitMultiIndex M}` has cardinality `1`. -/
theorem card_sparseGridOnCube_singleton_one {M : ℕ} {p : Fin M → ℕ → ℝ}
    (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (hp_inj : ∀ m, Function.Injective (p m))
    {κ : ℕ → ℕ} (hκ1 : κ 1 = 1) :
    (sparseGridOnCube p hp_mem κ ({unitMultiIndex M} : Finset (Fin M → ℕ))).card = 1 := by
  rw [card_sparseGridOnCube_eq hp_mem hp_inj, boxExpansion_singleton_one hκ1, Finset.card_singleton]

/-- Explicit nested 1D Clenshaw–Curtis sequence under the doubling rule: `0` at `k = 0`, `-1` at
`k = 1`, `1` at `k = 2`, and `cos ((2*j + 1) * π / 2^(r + 1))` on dyadic block `k = 2^r + 1 + j`
(`0 ≤ j < 2^r`, `r ≥ 1`). -/
noncomputable def ccDoubleSeq (k : ℕ) : ℝ :=
  if k = 0 then 0
  else if k = 1 then -1
  else if k = 2 then 1
  else
    let r := Nat.log 2 (k - 1)
    let j := k - (2 ^ r + 1)
    Real.cos (((2 * j + 1 : ℕ) : ℝ) * Real.pi / (2 : ℝ) ^ (r + 1))

/-- Definitional unfolding of `ccDoubleSeq`. -/
theorem ccDoubleSeq_def (k : ℕ) :
    ccDoubleSeq k =
      if k = 0 then 0
      else if k = 1 then -1
      else if k = 2 then 1
      else
        Real.cos (((2 * (k - (2 ^ Nat.log 2 (k - 1) + 1)) + 1 : ℕ) : ℝ) * Real.pi /
          (2 : ℝ) ^ (Nat.log 2 (k - 1) + 1)) := by rfl

@[simp, grind =]
theorem ccDoubleSeq_zero : ccDoubleSeq 0 = 0 := by rfl

@[simp, grind =]
theorem ccDoubleSeq_one : ccDoubleSeq 1 = -1 := by
  rw [ccDoubleSeq_def]; norm_num

@[simp, grind =]
theorem ccDoubleSeq_two : ccDoubleSeq 2 = 1 := by
  rw [ccDoubleSeq_def]; norm_num

/-- Exact block formula for `ccDoubleSeq` on dyadic block `2^r + 1 + j` (`r ≥ 1`, `j < 2^r`). -/
@[simp, grind =]
theorem ccDoubleSeq_block {r j : ℕ} (hr : 1 ≤ r) (hj : j < 2 ^ r) :
    ccDoubleSeq (2 ^ r + 1 + j) =
      Real.cos (((2 * j + 1 : ℕ) : ℝ) * Real.pi / (2 : ℝ) ^ (r + 1)) := by
  have h2r : 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hlog : Nat.log 2 (2 ^ r + 1 + j - 1) = r := by
    rw [show 2 ^ r + 1 + j - 1 = 2 ^ r + j by omega,
      Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)]
    exact ⟨Nat.le_add_right _ _, by rw [pow_succ']; omega⟩
  rw [ccDoubleSeq_def]
  split_ifs <;> try omega
  rw [hlog, show 2 ^ r + 1 + j - (2 ^ r + 1) = j by omega]

/-- Every node of `ccDoubleSeq` lies in `[-1, 1]`. -/
theorem ccDoubleSeq_mem_Icc (k : ℕ) : ccDoubleSeq k ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [ccDoubleSeq_def]
  split_ifs
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- For every `r ≥ 1`, the first `2^r + 1` points of `ccDoubleSeq` coincide with the Chebyshev–
Lobatto grid `{cos (j * π / 2^r) | 0 ≤ j ≤ 2^r}`. -/
theorem ccDoubleSeq_image_range_eq_chebyshevLobatto {r : ℕ} (hr : 1 ≤ r) :
    (Finset.range (2 ^ r + 1)).image ccDoubleSeq =
      (Finset.range (2 ^ r + 1)).image
        (fun j : ℕ ↦ Real.cos ((j : ℝ) * Real.pi / (2 : ℝ) ^ r)) := by
  induction r, hr using Nat.le_induction with
  | base =>
    rw [show (2 ^ 1 + 1 : ℕ) = 3 by decide, show Finset.range 3 = {0, 1, 2} by decide]
    ext x
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl | rfl | rfl, rfl⟩
      · exact ⟨1, Or.inr (Or.inl rfl), by simp⟩
      · exact ⟨2, Or.inr (Or.inr rfl), by simp⟩
      · exact ⟨0, Or.inl rfl, by simp⟩
    · rintro ⟨j, rfl | rfl | rfl, rfl⟩
      · exact ⟨2, Or.inr (Or.inr rfl), by simp⟩
      · exact ⟨0, Or.inl rfl, by simp⟩
      · exact ⟨1, Or.inr (Or.inl rfl), by simp⟩
  | succ r hr ih =>
    have hsplitL : Finset.range (2 ^ (r + 1) + 1) =
        Finset.range (2 ^ r + 1) ∪ (Finset.range (2 ^ r)).image (fun j ↦ 2 ^ r + 1 + j) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hk
        by_cases hlt : k < 2 ^ r + 1
        · exact Or.inl hlt
        · exact Or.inr ⟨k - (2 ^ r + 1), by rw [pow_succ'] at hk; omega, by omega⟩
      · rintro (hk | ⟨j, hj, rfl⟩) <;> rw [pow_succ'] <;> omega
    have hsplitR : Finset.range (2 ^ (r + 1) + 1) =
        (Finset.range (2 ^ r + 1)).image (fun i ↦ 2 * i) ∪
          (Finset.range (2 ^ r)).image (fun j ↦ 2 * j + 1) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      rw [pow_succ']
      constructor
      · intro hk
        rcases Nat.even_or_odd k with ⟨i, hi⟩ | ⟨j, hj⟩
        · exact Or.inl ⟨i, by omega, by omega⟩
        · exact Or.inr ⟨j, by omega, by omega⟩
      · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
    conv_lhs => rw [hsplitL, Finset.image_union, ih, Finset.image_image]
    conv_rhs => rw [hsplitR, Finset.image_union, Finset.image_image, Finset.image_image]
    congr 1
    · refine Finset.image_congr fun i _ ↦ ?_
      dsimp only [Function.comp_apply]
      congr 1
      rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ]
      ring
    · refine Finset.image_congr fun j hj ↦ ?_
      dsimp only [Function.comp_apply]
      rw [ccDoubleSeq_block hr (Finset.mem_range.mp hj)]

/-- For `i ≥ 2`, the `ccNodeCount i` prefix of `ccDoubleSeq` coincides with the Clenshaw–Curtis
nodes `Polynomial.Chebyshev.clenshawCurtisNode (2 ^ (i - 1))`. -/
theorem ccDoubleSeq_image_ccNodeCount_eq_clenshawCurtisNode {i : ℕ} (hi : 2 ≤ i) :
    (Finset.range (ccNodeCount i)).image ccDoubleSeq =
      Finset.univ.image (Polynomial.Chebyshev.clenshawCurtisNode (2 ^ (i - 1))) := by
  rw [ccNodeCount_of_two_le hi, ccDoubleSeq_image_range_eq_chebyshevLobatto (by omega)]
  ext x
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and,
    Polynomial.Chebyshev.clenshawCurtisNode_eq_cos]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, by simpa using hx⟩,
    fun ⟨j, hx⟩ ↦ ⟨j.1, j.2, by simpa using hx⟩⟩

/-- All nodes of `ccDoubleSeq` are pairwise distinct. -/
theorem injective_ccDoubleSeq : Function.Injective ccDoubleSeq := by
  intro a b hab
  let R : ℕ := max 1 (max a b + 1)
  have hR : 1 ≤ R := le_max_left _ _
  have hpow : ∀ n, n ≤ max a b → n < 2 ^ R + 1 := fun n hn ↦ by
    have h1 : n + 1 ≤ R := le_trans (Nat.succ_le_succ hn) (le_max_right _ _)
    have h2 := h1.trans (Nat.lt_two_pow_self (n := R)).le
    omega
  let S := Finset.range (2 ^ R + 1)
  let g : ℕ → ℝ := fun j ↦ Real.cos ((j : ℝ) * Real.pi / (2 : ℝ) ^ R)
  have hg_inj : Set.InjOn g S := by
    intro i hi j hj hij
    have hi' : (i : ℝ) * Real.pi / (2 : ℝ) ^ R ∈ Set.Icc (0 : ℝ) Real.pi := by
      refine ⟨by positivity, ?_⟩
      have hi_le : (i : ℝ) ≤ (2 : ℝ) ^ R := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right hi_le Real.pi_pos.le).trans_eq (mul_comm _ _)
    have hj' : (j : ℝ) * Real.pi / (2 : ℝ) ^ R ∈ Set.Icc (0 : ℝ) Real.pi := by
      refine ⟨by positivity, ?_⟩
      have hj_le : (j : ℝ) ≤ (2 : ℝ) ^ R := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right hj_le Real.pi_pos.le).trans_eq (mul_comm _ _)
    have hang := Real.strictAntiOn_cos.injOn hi' hj' hij
    have hmul := congrArg (· * (2 : ℝ) ^ R / Real.pi) hang
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have h2 : (2 : ℝ) ^ R ≠ 0 := pow_ne_zero R two_ne_zero
    field_simp [hpi, h2] at hmul
    exact_mod_cast hmul
  have hcard : (S.image ccDoubleSeq).card = S.card := by
    rw [ccDoubleSeq_image_range_eq_chebyshevLobatto hR]
    exact Finset.card_image_of_injOn hg_inj
  exact Finset.injOn_of_card_image_eq hcard
    (Finset.mem_coe.mpr (Finset.mem_range.mpr (hpow a (le_max_left _ _))))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr (hpow b (le_max_right _ _)))) hab

/-! ### 3. Multivariate Lagrange Basis Functions and SC-FEM Interpolation -/

/-- Multivariate Lagrange basis polynomial `L_{Λ, \bar{y}}` in `MvPolynomial (Fin M) ℝ` constructed
via `LowerGrid.lowerInterpPoly` on `boxExpansion κ Λ`. -/
noncomputable def lagrangeBasisPoly {M : ℕ} (p : Fin M → ℕ → ℝ) (κ : ℕ → ℕ)
    (Λ : Finset (Fin M → ℕ)) (ybar : ParamDomain M) : MvPolynomial (Fin M) ℝ :=
  LowerGrid.lowerInterpPoly p (boxExpansion κ Λ)
    (fun x ↦ if x = (fun m ↦ (ybar m : ℝ)) then 1 else 0)

/-- Definitional unfolding of `lagrangeBasisPoly`. -/
theorem lagrangeBasisPoly_def {M : ℕ} (p : Fin M → ℕ → ℝ) (κ : ℕ → ℕ)
    (Λ : Finset (Fin M → ℕ)) (ybar : ParamDomain M) :
    lagrangeBasisPoly p κ Λ ybar =
      LowerGrid.lowerInterpPoly p (boxExpansion κ Λ)
        (fun x ↦ if x = (fun m ↦ (ybar m : ℝ)) then 1 else 0) := by rfl

/-- `lagrangeBasisPoly p κ Λ ybar` belongs to `LowerGrid.polySpace (boxExpansion κ Λ)`. -/
theorem lagrangeBasisPoly_mem_polySpace {M : ℕ} (p : Fin M → ℕ → ℝ) (κ : ℕ → ℕ)
    (Λ : Finset (Fin M → ℕ)) (ybar : ParamDomain M) :
    lagrangeBasisPoly p κ Λ ybar ∈ LowerGrid.polySpace (boxExpansion κ Λ) :=
  LowerGrid.lowerInterpPoly_mem_polySpace p (isLowerFinset_boxExpansion κ Λ) _

/-- Continuous multivariate Lagrange basis function `L_{Λ, \bar{y}} ∈ C(ParamDomain M, ℝ)`. -/
noncomputable def lagrangeBasisCont {M : ℕ} (p : Fin M → ℕ → ℝ) (κ : ℕ → ℕ)
    (Λ : Finset (Fin M → ℕ)) (ybar : ParamDomain M) : C(ParamDomain M, ℝ) :=
  LowerGrid.evalOnCube (lagrangeBasisPoly p κ Λ ybar)

/-- Definitional unfolding of `lagrangeBasisCont`. -/
theorem lagrangeBasisCont_def {M : ℕ} (p : Fin M → ℕ → ℝ) (κ : ℕ → ℕ)
    (Λ : Finset (Fin M → ℕ)) (ybar : ParamDomain M) :
    lagrangeBasisCont p κ Λ ybar = LowerGrid.evalOnCube (lagrangeBasisPoly p κ Λ ybar) := by rfl

/-- Kronecker-delta nodal evaluation of `lagrangeBasisCont` at collocation points. -/
@[simp, grind =]
theorem lagrangeBasisCont_eval_node {M : ℕ} {p : Fin M → ℕ → ℝ}
    (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (hp_inj : ∀ m, Function.Injective (p m))
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (ybar : ParamDomain M)
    {ybar' : ParamDomain M} (hybar' : ybar' ∈ sparseGridOnCube p hp_mem κ Λ) :
    lagrangeBasisCont p κ Λ ybar ybar' = if ybar' = ybar then 1 else 0 := by
  classical
  rw [sparseGridOnCube_def, Finset.mem_image] at hybar'
  obtain ⟨α, hα, rfl⟩ := hybar'
  rw [lagrangeBasisCont_def, LowerGrid.evalOnCube_apply, lagrangeBasisPoly_def]
  change MvPolynomial.eval (fun m ↦ p m (α m))
    (LowerGrid.lowerInterpPoly p (boxExpansion κ Λ)
      (fun x ↦ if x = (fun m ↦ (ybar m : ℝ)) then 1 else 0)) = _
  rw [LowerGrid.lowerInterpPoly_eval_node hp_inj (isLowerFinset_boxExpansion κ Λ) _ hα]
  refine if_congr ⟨fun h ↦ funext fun m ↦ Subtype.ext (congr_fun h m),
    fun h ↦ funext fun m ↦ congrArg Subtype.val (congr_fun h m)⟩ rfl rfl

/-- `lagrangeBasisCont p κ Λ ybar` evaluates to `1` at its own node `ybar ∈ sparseGridOnCube`. -/
theorem lagrangeBasisCont_eval_self {M : ℕ} {p : Fin M → ℕ → ℝ}
    (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (hp_inj : ∀ m, Function.Injective (p m))
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) {ybar : ParamDomain M}
    (hybar : ybar ∈ sparseGridOnCube p hp_mem κ Λ) :
    lagrangeBasisCont p κ Λ ybar ybar = 1 := by
  simp [lagrangeBasisCont_eval_node hp_mem hp_inj κ Λ ybar hybar]

/-- `lagrangeBasisCont p κ Λ ybar` vanishes at every other collocation point `ybar' ≠ ybar`. -/
theorem lagrangeBasisCont_eval_of_ne {M : ℕ} {p : Fin M → ℕ → ℝ}
    (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (hp_inj : ∀ m, Function.Injective (p m))
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) {ybar ybar' : ParamDomain M}
    (hybar' : ybar' ∈ sparseGridOnCube p hp_mem κ Λ) (hne : ybar' ≠ ybar) :
    lagrangeBasisCont p κ Λ ybar ybar' = 0 := by
  simp [lagrangeBasisCont_eval_node hp_mem hp_inj κ Λ ybar hybar', hne]

/-- Every continuous function on `ParamDomain M` belongs to `MemLp` for any exponent `p_exp` and
any finite measure `π`. -/
theorem continuousMap_memLp {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace (ParamDomain M)] [OpensMeasurableSpace (ParamDomain M)]
    {π : Measure (ParamDomain M)} [IsFiniteMeasure π]
    (f : C(ParamDomain M, E)) (p_exp : ℝ≥0∞) :
    MemLp f p_exp π :=
  MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (.of_forall fun y ↦ ContinuousMap.norm_coe_le_norm f y)

/-- Every continuous Lagrange basis function belongs to `MemLp` for all exponents `p_exp : ℝ≥0∞`
and any finite Borel measure `π` on `ParamDomain M`. -/
theorem lagrangeBasisCont_memLp {M : ℕ}
    [MeasurableSpace (ParamDomain M)] [OpensMeasurableSpace (ParamDomain M)]
    {π : Measure (ParamDomain M)} [IsFiniteMeasure π]
    (p : Fin M → ℕ → ℝ) (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))
    (ybar : ParamDomain M) (p_exp : ℝ≥0∞) :
    MemLp (lagrangeBasisCont p κ Λ ybar) p_exp π :=
  continuousMap_memLp (lagrangeBasisCont p κ Λ ybar) p_exp

/-- The Lagrange basis functions `{lagrangeBasisCont p κ Λ ybar | ybar ∈ sparseGridOnCube ...}` are
linearly independent over `ℝ` in `C(ParamDomain M, ℝ)`. -/
theorem lagrangeBasisCont_linearIndependent {M : ℕ} {p : Fin M → ℕ → ℝ}
    (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (hp_inj : ∀ m, Function.Injective (p m))
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) :
    LinearIndependent ℝ
      (fun ybar : sparseGridOnCube p hp_mem κ Λ ↦ lagrangeBasisCont p κ Λ ybar.1) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c hsum ybar₀ ↦ ?_
  have heval := congrArg (fun f : C(ParamDomain M, ℝ) ↦ f ybar₀.1) hsum
  simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, ContinuousMap.zero_apply] at heval
  rw [Finset.sum_eq_single ybar₀] at heval
  · simpa [lagrangeBasisCont_eval_self hp_mem hp_inj κ Λ ybar₀.2] using heval
  · intro ybar _ hne
    rw [lagrangeBasisCont_eval_of_ne hp_mem hp_inj κ Λ ybar₀.2
      (fun h ↦ hne (Subtype.ext h.symm)), mul_zero]
  · intro h; exact absurd (Finset.mem_univ ybar₀) h

/-- When `π` is a finite open-positive measure on `ParamDomain M` and `1 ≤ p_exp`, the images of
`lagrangeBasisCont` in `Lp ℝ p_exp π` are linearly independent over `ℝ`. -/
theorem lagrangeBasisCont_toLp_linearIndependent {M : ℕ} {p : Fin M → ℕ → ℝ}
    (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (hp_inj : ∀ m, Function.Injective (p m))
    [MeasurableSpace (ParamDomain M)] [BorelSpace (ParamDomain M)]
    {π : Measure (ParamDomain M)} [IsFiniteMeasure π] [π.IsOpenPosMeasure]
    (p_exp : ℝ≥0∞) [Fact (1 ≤ p_exp)] (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) :
    LinearIndependent ℝ
      (fun ybar : sparseGridOnCube p hp_mem κ Λ ↦
        ContinuousMap.toLp p_exp π ℝ (lagrangeBasisCont p κ Λ ybar.1)) :=
  (lagrangeBasisCont_linearIndependent hp_mem hp_inj κ Λ).map'
    (ContinuousMap.toLp p_exp π ℝ : C(ParamDomain M, ℝ) →L[ℝ] Lp ℝ p_exp π).toLinearMap
    (LinearMap.ker_eq_bot.mpr (ContinuousMap.toLp_injective π))

/-- Polynomial reproduction at the `LowerGrid` level: for any `q ∈ polySpace (boxExpansion κ Λ)`,
Lagrange interpolation over `sparseGridOnCube` recovers `evalOnCube q`. -/
private theorem sum_evalOnCube_lagrangeBasisCont_eq {M : ℕ} {p : Fin M → ℕ → ℝ}
    (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (hp_inj : ∀ m, Function.Injective (p m))
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) {q : MvPolynomial (Fin M) ℝ}
    (hq : q ∈ LowerGrid.polySpace (boxExpansion κ Λ)) :
    ∑ ybar ∈ sparseGridOnCube p hp_mem κ Λ,
      (LowerGrid.evalOnCube q ybar) • lagrangeBasisCont p κ Λ ybar = LowerGrid.evalOnCube q := by
  let q_interp : MvPolynomial (Fin M) ℝ :=
    ∑ ybar ∈ sparseGridOnCube p hp_mem κ Λ,
      (LowerGrid.evalOnCube q ybar) • lagrangeBasisPoly p κ Λ ybar
  have hq_mem : q_interp ∈ LowerGrid.polySpace (boxExpansion κ Λ) :=
    Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (lagrangeBasisPoly_mem_polySpace p κ Λ _)
  have hq_eq : q_interp =
      LowerGrid.lowerInterpPoly p (boxExpansion κ Λ) (fun x ↦ MvPolynomial.eval x q) := by
    refine LowerGrid.lowerInterpPoly_unique hp_inj (isLowerFinset_boxExpansion κ Λ) hq_mem ?_
    intro α hα
    let yα : ParamDomain M := fun m ↦ ⟨p m (α m), hp_mem m (α m)⟩
    have hyα : yα ∈ sparseGridOnCube p hp_mem κ Λ := by
      classical
      rw [sparseGridOnCube_def]
      exact Finset.mem_image_of_mem _ hα
    simp only [q_interp, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    rw [Finset.sum_eq_single yα]
    · have hself := lagrangeBasisCont_eval_self hp_mem hp_inj κ Λ hyα
      rw [lagrangeBasisCont_def, LowerGrid.evalOnCube_apply] at hself
      rw [hself, mul_one, LowerGrid.evalOnCube_apply]
    · intro ybar hybar hne
      have hofne := lagrangeBasisCont_eval_of_ne hp_mem hp_inj κ Λ hyα hne.symm
      rw [lagrangeBasisCont_def, LowerGrid.evalOnCube_apply] at hofne
      dsimp only [yα] at hofne
      rw [hofne, mul_zero]
    · intro h; exact absurd hyα h
  rw [LowerGrid.lowerInterpPoly_eq_self hp_inj (isLowerFinset_boxExpansion κ Λ) hq] at hq_eq
  ext y
  have hev := congrArg (MvPolynomial.eval fun m ↦ (y m : ℝ)) hq_eq
  simpa [q_interp, MvPolynomial.smul_eq_C_mul, map_sum, map_mul, MvPolynomial.eval_C,
    lagrangeBasisCont_def] using hev

/-- Partition of unity: whenever `Λ` contains an index `ν` with `κ (ν m) ≥ 1` for all `m` (in
particular for nonempty 1-based monotone `Λ` with `IsNodeCountFun κ`), the Lagrange basis
functions sum to `1` everywhere on `ParamDomain M`. -/
theorem sum_lagrangeBasisCont_eq_one {M : ℕ} {p : Fin M → ℕ → ℝ}
    (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (hp_inj : ∀ m, Function.Injective (p m))
    {κ : ℕ → ℕ} {Λ : Finset (Fin M → ℕ)} (h0 : (0 : Fin M → ℕ) ∈ boxExpansion κ Λ) :
    ∑ ybar ∈ sparseGridOnCube p hp_mem κ Λ, lagrangeBasisCont p κ Λ ybar = 1 := by
  have h1_mem : (1 : MvPolynomial (Fin M) ℝ) ∈ LowerGrid.polySpace (boxExpansion κ Λ) := by
    rw [LowerGrid.mem_polySpace]
    intro m hm
    have hm0 : m = 0 := by
      by_contra hm0
      exact MvPolynomial.mem_support_iff.mp hm (by simp [MvPolynomial.coeff_one, Ne.symm hm0])
    subst hm0
    simpa using h0
  have hrep := sum_evalOnCube_lagrangeBasisCont_eq hp_mem hp_inj κ Λ h1_mem
  ext y
  have hev := congrArg (fun f : C(ParamDomain M, ℝ) ↦ f y) hrep
  simpa [LowerGrid.evalOnCube_apply] using hev

/-- Vector-valued sparse grid Lagrange interpolation operator
`vals ↦ ∑_{\bar{y} ∈ Y_Λ} vals(\bar{y}) L_{Λ,\bar{y}}` in `C(ParamDomain M, E)`. -/
noncomputable def scInterpCont {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (vals : ParamDomain M → E) :
    C(ParamDomain M, E) :=
  ⟨fun y ↦ ∑ ybar ∈ sparseGridOnCube p hp_mem κ Λ,
    lagrangeBasisCont p κ Λ ybar y • vals ybar, by fun_prop⟩

/-- Definitional unfolding of `scInterpCont`. -/
theorem scInterpCont_def {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (vals : ParamDomain M → E) :
    scInterpCont p hp_mem κ Λ vals =
      ⟨fun y ↦ ∑ ybar ∈ sparseGridOnCube p hp_mem κ Λ,
        lagrangeBasisCont p κ Λ ybar y • vals ybar, by fun_prop⟩ := by rfl

/-- Pointwise formula for `scInterpCont`. -/
@[simp, grind =]
theorem scInterpCont_apply {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (vals : ParamDomain M → E) (y : ParamDomain M) :
    scInterpCont p hp_mem κ Λ vals y =
      ∑ ybar ∈ sparseGridOnCube p hp_mem κ Λ,
        lagrangeBasisCont p κ Λ ybar y • vals ybar := by rfl

/-- Interpolating the zero map yields the zero continuous map. -/
@[simp]
theorem scInterpCont_zero {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) :
    scInterpCont p hp_mem κ Λ (0 : ParamDomain M → E) = 0 := by
  ext y; simp

/-- Additivity of `scInterpCont` in the sampled values. -/
theorem scInterpCont_add {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (u v : ParamDomain M → E) :
    scInterpCont p hp_mem κ Λ (u + v) =
      scInterpCont p hp_mem κ Λ u + scInterpCont p hp_mem κ Λ v := by
  ext y
  simp [smul_add, Finset.sum_add_distrib]

/-- Subtracting sampled values commutes with `scInterpCont`. -/
theorem scInterpCont_sub {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (u v : ParamDomain M → E) :
    scInterpCont p hp_mem κ Λ (u - v) =
      scInterpCont p hp_mem κ Λ u - scInterpCont p hp_mem κ Λ v := by
  ext y
  simp [smul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `scInterpCont` in the sampled values. -/
theorem scInterpCont_smul {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (c : ℝ) (u : ParamDomain M → E) :
    scInterpCont p hp_mem κ Λ (c • u) = c • scInterpCont p hp_mem κ Λ u := by
  ext y
  simp [Finset.smul_sum, smul_comm c]

/-- Applying any `ℝ`-linear map pointwise commutes with `scInterpCont`. -/
theorem map_scInterpCont {M : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →ₗ[ℝ] F)
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (vals : ParamDomain M → E) (y : ParamDomain M) :
    T (scInterpCont p hp_mem κ Λ vals y) =
      scInterpCont p hp_mem κ Λ (fun z ↦ T (vals z)) y := by
  simp [map_sum, map_smul]

/-- Post-composition with a continuous linear map commutes with `scInterpCont`. -/
theorem comp_scInterpCont {M : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F)
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (vals : ParamDomain M → E) :
    (⟨T, T.continuous⟩ : C(E, F)).comp (scInterpCont p hp_mem κ Λ vals) =
      scInterpCont p hp_mem κ Λ (fun z ↦ T (vals z)) := by
  ext y
  exact map_scInterpCont T.toLinearMap p hp_mem κ Λ vals y

/-- Every continuous SC-FEM interpolant belongs to `MemLp` for all exponents `p_exp : ℝ≥0∞` and
any finite Borel measure `π`. -/
theorem scInterpCont_memLp {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (ParamDomain M)] [OpensMeasurableSpace (ParamDomain M)]
    (π : Measure (ParamDomain M)) [IsFiniteMeasure π] (p_exp : ℝ≥0∞)
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (vals : ParamDomain M → E) :
    MemLp (scInterpCont p hp_mem κ Λ vals) p_exp π :=
  continuousMap_memLp (scInterpCont p hp_mem κ Λ vals) p_exp

/-- The `Lp E p_exp π` representative of `scInterpCont`. -/
noncomputable def scInterpLp {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (ParamDomain M)] [OpensMeasurableSpace (ParamDomain M)]
    (π : Measure (ParamDomain M)) [IsFiniteMeasure π] (p_exp : ℝ≥0∞)
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (vals : ParamDomain M → E) :
    Lp E p_exp π :=
  (scInterpCont_memLp π p_exp p hp_mem κ Λ vals).toLp (scInterpCont p hp_mem κ Λ vals)

/-- Definitional unfolding of `scInterpLp`. -/
theorem scInterpLp_def {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (ParamDomain M)] [OpensMeasurableSpace (ParamDomain M)]
    (π : Measure (ParamDomain M)) [IsFiniteMeasure π] (p_exp : ℝ≥0∞)
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (vals : ParamDomain M → E) :
    scInterpLp π p_exp p hp_mem κ Λ vals =
      (scInterpCont_memLp π p_exp p hp_mem κ Λ vals).toLp (scInterpCont p hp_mem κ Λ vals) := by
  rfl

/-- `scInterpLp` agrees `π`-almost everywhere with `scInterpCont`. -/
theorem scInterpLp_ae_eq {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (ParamDomain M)] [OpensMeasurableSpace (ParamDomain M)]
    (π : Measure (ParamDomain M)) [IsFiniteMeasure π] (p_exp : ℝ≥0∞)
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (vals : ParamDomain M → E) :
    (scInterpLp π p_exp p hp_mem κ Λ vals : ParamDomain M → E) =ᵐ[π]
      scInterpCont p hp_mem κ Λ vals :=
  MemLp.coeFn_toLp (scInterpCont_memLp π p_exp p hp_mem κ Λ vals)

/-- Under `[BorelSpace (ParamDomain M)]` and `[Fact (1 ≤ p_exp)]`, `scInterpLp` coincides with
`ContinuousMap.toLp p_exp π ℝ (scInterpCont ...)`. -/
theorem scInterpLp_eq_continuousMap_toLp {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace (ParamDomain M)] [BorelSpace (ParamDomain M)]
    (π : Measure (ParamDomain M)) [IsFiniteMeasure π] (p_exp : ℝ≥0∞) [Fact (1 ≤ p_exp)]
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (vals : ParamDomain M → E) :
    scInterpLp π p_exp p hp_mem κ Λ vals =
      ContinuousMap.toLp p_exp π ℝ (scInterpCont p hp_mem κ Λ vals) := by
  refine Lp.ext ?_
  exact (scInterpLp_ae_eq π p_exp p hp_mem κ Λ vals).trans
    (ContinuousMap.coeFn_toLp π (scInterpCont p hp_mem κ Λ vals)).symm

/-- Nodal interpolation: `scInterpCont` recovers `vals ybar'` at every collocation point
`ybar' ∈ sparseGridOnCube p hp_mem κ Λ`. -/
@[grind =]
theorem scInterpCont_eval_node {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Fin M → ℕ → ℝ} (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (hp_inj : ∀ m, Function.Injective (p m)) (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))
    (vals : ParamDomain M → E) {ybar' : ParamDomain M}
    (hybar' : ybar' ∈ sparseGridOnCube p hp_mem κ Λ) :
    scInterpCont p hp_mem κ Λ vals ybar' = vals ybar' := by
  rw [scInterpCont_apply, Finset.sum_eq_single ybar']
  · rw [lagrangeBasisCont_eval_self hp_mem hp_inj κ Λ hybar', one_smul]
  · intro ybar _ hne
    rw [lagrangeBasisCont_eval_of_ne hp_mem hp_inj κ Λ hybar' hne.symm, zero_smul]
  · intro h; exact absurd hybar' h

/-- Nested-grid Lagrange basis reproduction: for `Λ₁ ⊆ Λ₂`, every coarse Lagrange basis
function `L_{Λ₁, \bar{y}}` is exactly reproduced by interpolation on the finer grid `Y_{Λ₂}`. -/
theorem lagrangeBasis_reproduce_of_subset {M : ℕ} {p : Fin M → ℕ → ℝ}
    (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (hp_inj : ∀ m, Function.Injective (p m))
    (κ : ℕ → ℕ) {Λ₁ Λ₂ : Finset (Fin M → ℕ)} (hΛ : Λ₁ ⊆ Λ₂) (ybar : ParamDomain M) :
    ∑ ybar' ∈ sparseGridOnCube p hp_mem κ Λ₂,
      (lagrangeBasisCont p κ Λ₁ ybar ybar') • lagrangeBasisCont p κ Λ₂ ybar' =
        lagrangeBasisCont p κ Λ₁ ybar := by
  have hmem : lagrangeBasisPoly p κ Λ₁ ybar ∈ LowerGrid.polySpace (boxExpansion κ Λ₂) :=
    LowerGrid.polySpace_mono (boxExpansion_mono κ hΛ) (lagrangeBasisPoly_mem_polySpace p κ Λ₁ ybar)
  exact sum_evalOnCube_lagrangeBasisCont_eq hp_mem hp_inj κ Λ₂ hmem

/-- Nested-grid polynomial reproduction for vector-valued interpolants: for `Λ₁ ⊆ Λ₂`,
interpolating `scInterpCont ... Λ₁ vals` on `Y_{Λ₂}` leaves it unchanged. -/
theorem scInterpCont_eq_of_subset {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Fin M → ℕ → ℝ} (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (hp_inj : ∀ m, Function.Injective (p m)) (κ : ℕ → ℕ) {Λ₁ Λ₂ : Finset (Fin M → ℕ)}
    (hΛ : Λ₁ ⊆ Λ₂) (vals : ParamDomain M → E) :
    scInterpCont p hp_mem κ Λ₂ (fun y ↦ scInterpCont p hp_mem κ Λ₁ vals y) =
      scInterpCont p hp_mem κ Λ₁ vals := by
  ext z
  simp only [scInterpCont_apply]
  simp_rw [Finset.smul_sum, smul_smul, mul_comm (lagrangeBasisCont p κ Λ₂ _ z)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ybar _ ↦ ?_
  have hrep := congrArg (fun f : C(ParamDomain M, ℝ) ↦ f z)
    (lagrangeBasis_reproduce_of_subset hp_mem hp_inj κ hΛ ybar)
  simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hrep
  rw [← Finset.sum_smul, hrep]

/-- Exact hierarchical residual expansion for nested grids: when `Λ₁ ⊆ Λ₂`, the difference
between the fine and coarse SC-FEM interpolants is supported solely on `Y_{Λ₂} \ Y_{Λ₁}`. -/
theorem scInterpCont_sub_of_subset {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Fin M → ℕ → ℝ} (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (hp_inj : ∀ m, Function.Injective (p m)) (κ : ℕ → ℕ) {Λ₁ Λ₂ : Finset (Fin M → ℕ)}
    (hΛ : Λ₁ ⊆ Λ₂) (vals : ParamDomain M → E) (y : ParamDomain M) :
    scInterpCont p hp_mem κ Λ₂ vals y - scInterpCont p hp_mem κ Λ₁ vals y =
      ∑ ybar' ∈ sparseGridOnCube p hp_mem κ Λ₂ \ sparseGridOnCube p hp_mem κ Λ₁,
        lagrangeBasisCont p κ Λ₂ ybar' y •
          (vals ybar' - scInterpCont p hp_mem κ Λ₁ vals ybar') := by
  classical
  conv_lhs =>
    rw [← scInterpCont_eq_of_subset hp_mem hp_inj κ hΛ vals, ← ContinuousMap.sub_apply,
      ← scInterpCont_sub, scInterpCont_apply]
    simp only [Pi.sub_apply]
  symm
  have hsub :
      sparseGridOnCube p hp_mem κ Λ₂ \ sparseGridOnCube p hp_mem κ Λ₁ ⊆
        sparseGridOnCube p hp_mem κ Λ₂ := Finset.sdiff_subset
  apply Finset.sum_subset hsub
  intro ybar' hybar' hnot
  have hy1 : ybar' ∈ sparseGridOnCube p hp_mem κ Λ₁ := by
    by_contra h
    exact hnot (Finset.mem_sdiff.mpr ⟨hybar', h⟩)
  simp [scInterpCont_eval_node hp_mem hp_inj κ Λ₁ vals hy1]

/-- Linear embedding of nodal coefficient arrays `Y_Λ → X_•` into `C(ParamDomain M, E)`. -/
noncomputable def scInterpLinearMap {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (X_bullet : Submodule ℝ E) :
    (sparseGridOnCube p hp_mem κ Λ → X_bullet) →ₗ[ℝ] C(ParamDomain M, E) where
  toFun c :=
    scInterpCont p hp_mem κ Λ
      (fun y ↦ if hy : y ∈ sparseGridOnCube p hp_mem κ Λ then (c ⟨y, hy⟩ : E) else 0)
  map_add' c₁ c₂ := by
    ext y
    simp only [scInterpCont_apply, ContinuousMap.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ybar hybar ↦ ?_
    simp [hybar, smul_add]
  map_smul' r c := by
    ext y
    simp only [scInterpCont_apply, RingHom.id_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun ybar hybar ↦ ?_
    simp [hybar, smul_comm r]

/-- Definitional unfolding of `scInterpLinearMap`. -/
theorem scInterpLinearMap_apply {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (X_bullet : Submodule ℝ E)
    (c : sparseGridOnCube p hp_mem κ Λ → X_bullet) :
    scInterpLinearMap p hp_mem κ Λ X_bullet c =
      scInterpCont p hp_mem κ Λ
        (fun y ↦ if hy : y ∈ sparseGridOnCube p hp_mem κ Λ then (c ⟨y, hy⟩ : E) else 0) := by rfl

/-- The finite-element sparse-grid collocation approximation space
`span {v • L_{Λ,\bar{y}} | \bar{y} ∈ Y_Λ, v ∈ X_•}` inside `C(ParamDomain M, E)`. -/
noncomputable def scFESpace {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (X_bullet : Submodule ℝ E) :
    Submodule ℝ C(ParamDomain M, E) :=
  LinearMap.range (scInterpLinearMap p hp_mem κ Λ X_bullet)

/-- Definitional unfolding of `scFESpace`. -/
theorem scFESpace_def {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (X_bullet : Submodule ℝ E) :
    scFESpace p hp_mem κ Λ X_bullet =
      LinearMap.range (scInterpLinearMap p hp_mem κ Λ X_bullet) := by rfl

/-- Any SC-FEM interpolant whose collocation samples lie in `X_•` belongs to `scFESpace`. -/
theorem scInterpCont_mem_scFESpace {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) {X_bullet : Submodule ℝ E}
    {vals : ParamDomain M → E}
    (hvals : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, vals ybar ∈ X_bullet) :
    scInterpCont p hp_mem κ Λ vals ∈ scFESpace p hp_mem κ Λ X_bullet := by
  refine ⟨fun ybar ↦ ⟨vals ybar.1, hvals ybar.1 ybar.2⟩, ?_⟩
  ext y
  simp only [scInterpLinearMap_apply, scInterpCont_apply]
  refine Finset.sum_congr rfl fun ybar hybar ↦ ?_
  simp [hybar]

/-- Membership characterization of `scFESpace`. -/
theorem mem_scFESpace_iff {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (X_bullet : Submodule ℝ E)
    (v : C(ParamDomain M, E)) :
    v ∈ scFESpace p hp_mem κ Λ X_bullet ↔
      ∃ vals : ParamDomain M → E,
        (∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, vals ybar ∈ X_bullet) ∧
          v = scInterpCont p hp_mem κ Λ vals := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun y ↦ if hy : y ∈ sparseGridOnCube p hp_mem κ Λ then (c ⟨y, hy⟩ : E) else 0,
      fun ybar hybar ↦ ?_, rfl⟩
    simp [hybar]
  · rintro ⟨vals, hvals, rfl⟩
    exact scInterpCont_mem_scFESpace p hp_mem κ Λ hvals

/-- Injectivity of `scInterpLinearMap` when each 1D node sequence is injective. -/
theorem injective_scInterpLinearMap {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Fin M → ℕ → ℝ} (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (hp_inj : ∀ m, Function.Injective (p m)) (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))
    (X_bullet : Submodule ℝ E) :
    Function.Injective (scInterpLinearMap p hp_mem κ Λ X_bullet) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  funext ybar
  have hev := congrArg (fun f : C(ParamDomain M, E) ↦ f ybar.1) hc
  rw [scInterpLinearMap_apply, scInterpCont_eval_node hp_mem hp_inj κ Λ _ ybar.2,
    ContinuousMap.zero_apply] at hev
  split_ifs at hev with h
  · exact Subtype.ext hev
  · exact absurd ybar.2 h

/-- Exact degree-of-freedom dimension formula:
`dim(scFESpace p hp_mem κ Λ X_•) = dim(X_•) * #(sparseGridOnCube p hp_mem κ Λ)`. -/
theorem finrank_scFESpace {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Fin M → ℕ → ℝ} (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (hp_inj : ∀ m, Function.Injective (p m)) (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))
    (X_bullet : Submodule ℝ E) [Module.Finite ℝ X_bullet] :
    Module.finrank ℝ (scFESpace p hp_mem κ Λ X_bullet) =
      Module.finrank ℝ X_bullet * (sparseGridOnCube p hp_mem κ Λ).card := by
  let e : (sparseGridOnCube p hp_mem κ Λ → X_bullet) ≃ₗ[ℝ]
      scFESpace p hp_mem κ Λ X_bullet :=
    LinearEquiv.ofInjective (scInterpLinearMap p hp_mem κ Λ X_bullet)
      (injective_scInterpLinearMap hp_mem hp_inj κ Λ X_bullet)
  rw [← e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, smul_eq_mul, mul_comm]

/-! ### 4. Benchmark Non-Vacuity Witnesses -/

/-- The 2D level-1 enriched Smolyak cross `{1} ∪ R({1})` in `Fin 2 → ℕ`. -/
def smolyakCross2D : Finset (Fin 2 → ℕ) :=
  {unitMultiIndex 2} ∪ reducedMargin {unitMultiIndex 2}

/-- Definitional unfolding of `smolyakCross2D`. -/
theorem smolyakCross2D_def :
    smolyakCross2D = {unitMultiIndex 2} ∪ reducedMargin {unitMultiIndex 2} := by rfl

private theorem smolyakCross2D_eq :
    smolyakCross2D = {![1, 1], ![2, 1], ![1, 2]} := by
  decide

/-- `smolyakCross2D` is 1-based monotone. -/
theorem isOneBasedMonotone_smolyakCross2D : IsOneBasedMonotone smolyakCross2D :=
  isOneBasedMonotone_union_reducedMargin (isOneBasedMonotone_singleton_one 2)

/-- Explicit 5-point Clenshaw–Curtis Smolyak cross:
`(sparseGridOnCube ... smolyakCross2D).card = 5`. -/
theorem card_sparseGridOnCube_smolyakCross2D_cc :
    (sparseGridOnCube (fun _ ↦ ccDoubleSeq) (fun _ ↦ ccDoubleSeq_mem_Icc)
      ccNodeCount smolyakCross2D).card = 5 := by
  rw [card_sparseGridOnCube_eq _ (fun _ ↦ injective_ccDoubleSeq)]
  have hbox : boxExpansion ccNodeCount smolyakCross2D =
      {![0, 0], ![1, 0], ![2, 0], ![0, 1], ![0, 2]} := by
    ext α
    rw [mem_boxExpansion_iff, smolyakCross2D_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ccNodeCount_one, show ccNodeCount 2 = 3 by decide]
    have hvec : ∀ a b : ℕ, α 0 = a → α 1 = b → α = ![a, b] := fun a b ha hb ↦
      funext fun i ↦ by fin_cases i <;> simp [ha, hb]
    constructor
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩)
      · simp [hvec 0 0 (by omega) (by omega)]
      · rcases (by omega : α 0 = 0 ∨ α 0 = 1 ∨ α 0 = 2) with ha | ha | ha <;>
          simp [hvec _ 0 ha (by omega)]
      · rcases (by omega : α 1 = 0 ∨ α 1 = 1 ∨ α 1 = 2) with ha | ha | ha <;>
          simp [hvec 0 _ (by omega) ha]
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
  rw [hbox]
  decide

/-- Concrete DOF count on `smolyakCross2D` with Clenshaw–Curtis nodes and `X_• = ℝ^d`:
`dim(scFESpace ...) = d * 5`. -/
theorem finrank_scFESpace_smolyakCross2D_cc (d : ℕ) :
    Module.finrank ℝ
        (scFESpace (fun _ ↦ ccDoubleSeq) (fun _ ↦ ccDoubleSeq_mem_Icc)
          ccNodeCount smolyakCross2D (⊤ : Submodule ℝ (Fin d → ℝ))) = d * 5 := by
  rw [finrank_scFESpace _ (fun _ ↦ injective_ccDoubleSeq),
    card_sparseGridOnCube_smolyakCross2D_cc]
  simp

/-- Concrete 3-point 2D Leja sparse grid witness on `smolyakCross2D` via `Leja.exists_isRLejaSeq`.
-/
theorem exists_rLeja_sparseGridOnCube_smolyakCross2D :
    ∃ (p : ℕ → ℝ) (hp_mem : ∀ k, p k ∈ Set.Icc (-1 : ℝ) 1),
      Function.Injective p ∧
      (sparseGridOnCube (fun _ ↦ p) (fun _ ↦ hp_mem) lejaNodeCount smolyakCross2D).card = 3 := by
  obtain ⟨p, hp⟩ := Leja.exists_isRLejaSeq
  refine ⟨p, hp.mem_Icc, hp.injective, ?_⟩
  rw [card_sparseGridOnCube_eq (fun _ ↦ hp.mem_Icc) (fun _ ↦ hp.injective)]
  have hbox : boxExpansion lejaNodeCount smolyakCross2D = {![0, 0], ![1, 0], ![0, 1]} := by
    ext α
    rw [mem_boxExpansion_iff, smolyakCross2D_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      lejaNodeCount_def]
    have hvec : ∀ a b : ℕ, α 0 = a → α 1 = b → α = ![a, b] := fun a b ha hb ↦
      funext fun i ↦ by fin_cases i <;> simp [ha, hb]
    constructor
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩)
      · simp [hvec 0 0 (by omega) (by omega)]
      · rcases (by omega : α 0 = 0 ∨ α 0 = 1) with ha | ha <;>
          simp [hvec _ 0 ha (by omega)]
      · rcases (by omega : α 1 = 0 ∨ α 1 = 1) with ha | ha <;>
          simp [hvec 0 _ (by omega) ha]
    · rintro (rfl | rfl | rfl) <;> simp
  rw [hbox]
  decide

end Papers.arxiv_2406_05028

end
