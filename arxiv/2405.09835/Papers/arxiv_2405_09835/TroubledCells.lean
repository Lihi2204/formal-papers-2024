module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiajie Chen, Joseph Nakao, Jing-Mei Qiu,
   Yang Yang, "A high-order Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for
   scalar nonlinear conservation laws", arXiv:2405.09835, https://arxiv.org/abs/2405.09835.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs

/-!
# Troubled-Cell Classification and Influence Regions (`arXiv:2405.09835`)

Formalization (under standard Lean axioms) of the forward Eulerian–Lagrangian Runge–Kutta
finite-volume (EL-RK-FV)
five-way troubled-cell classification, left-to-right effective troubled-cell selection, and
four-case influence regions from Section 3 of *A high-order Eulerian-Lagrangian Runge-Kutta finite
volume (EL-RK-FV) method for scalar nonlinear conservation laws* by Jiajie Chen, Joseph Nakao,
Jing-Mei Qiu, and Yang Yang (`sec_ELRKFV_forward.tex`), built over
`ℝ`, `ℤ`, `ℕ`, `Finset`, and `List` using `cellLeftEdge` and `cellRightEdge` from
`PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs`.

## Main declarations

- **Five-way troubled-cell classification**: `IsTroubledTypeIFlux`, `IsTroubledTypeIWith`,
  `IsTroubledTypeIIWith`, `IsTroubledTypeIIIWith`, `IsTroubledTypeIVWith`, `IsTroubledTypeVWith`,
  `IsTroubledCellWith`, `IsTroubledOfClassWith`, first-order specializations `IsTroubledTypeI`–
  `IsTroubledTypeV`, `IsTroubledCell`, higher-order specializations `IsHigherOrderTroubledTypeI`–
  `IsHigherOrderTroubledTypeV`, `IsHigherOrderTroubledCell`, pairwise mutual exclusivity across all
  ten pairs for `0 ≤ θ` (`pairwise_disjoint_isTroubledOfClassWith`), negative-threshold overlap
  sharpness (`exists_isTroubledTypeIVWith_and_typeVWith_of_neg`), jump equivalence
  (`isTroubledCellWith_iff_jump`), unique `Fin 5` classification
  (`existsUnique_troubledClass_of_isTroubledCellWith`), first-to-higher-order inclusion and strict
  separation (`IsTroubledCell.isHigherOrderTroubledCell`,
  `exists_isHigherOrderTroubledCell_not_isTroubledCell`), and monotone/constant stability
  (`not_isTroubledCell_of_monotone`, `not_isHigherOrderTroubledCell_of_monotone`).
- **Effective troubled cells, Erratum 1 disproof & repair, and influence regions**:
  `effectiveTroubledCellsWith`, `effectiveTroubledCells`, `higherOrderEffectiveTroubledCells`,
  `elGlobalLambda`, range/troubledness (`mem_effectiveTroubledCellsWith`), strict two-cell
  separation (`isChain_effectiveTroubledCellsWith`), neighbor coverage
  (`mem_or_pred_mem_effectiveTroubledCellsWith`), Erratum 1 disproofs
  (`exists_effectiveTroubled_typeIV_pred_not_typeV`,
  `exists_effectiveTroubled_typeIV_pred_typeI`), sharp three-way predecessor trichotomy and
  exact `u (j - 2) < u j` equivalence (`isTroubledTypeIV_pred_trichotomy`,
  `isTroubledTypeIV_pred_typeV_iff`), `IsInfluenceCase2`, `IsInfluenceCase3`,
  `influenceLeftWith`, `influenceRightWith`, `influenceRegionWith`, `AreIsolatedEffectiveCells`,
  core `[j - 2, j + 1]` containment (`core_subset_influenceRegionWith`), and `[4, 6]` cardinality
  bounds (`card_influenceRegionWith_bounds`).

## Source correspondence

- `sec_ELRKFV_forward.tex` (`\label{sec:ELRKFV_forward}`):
  - `\label{defn: troubledcell}` & `\label{eq: troubledcell_type1}` (lines 39–56):
    `IsTroubledTypeIFlux`, `IsTroubledTypeI`–`IsTroubledTypeV`, `IsTroubledCell`,
    `isTroubledTypeI_of_downstream_intersect`, `existsUnique_troubledClass_of_isTroubledCell`.
  - `\label{defn: troubledcell_higherorder}` (lines 200–240):
    `IsHigherOrderTroubledTypeI`–`IsHigherOrderTroubledTypeV`, `IsHigherOrderTroubledCell`,
    `isHigherOrderTroubledTypeI_of_twoStep_intersect`,
    `IsTroubledCell.isHigherOrderTroubledCell`.
  - `\label{defn: influenceregion}` (lines 66–86): `effectiveTroubledCellsWith`,
    `IsInfluenceCase2`, `IsInfluenceCase3`, `influenceLeftWith`, `influenceRightWith`,
    `influenceRegionWith`, `AreIsolatedEffectiveCells`, `core_subset_influenceRegionWith`,
    `card_influenceRegionWith_bounds`.

## Formalization notes

1. **`sec_ELRKFV_forward.tex`, Definition 3.2(1) (line 80)**:
   asserts that *"If $I_j$ is a troubled cell of type IV, then $I_{j-1}$ is a troubled cell of
   type V."* Even for effective troubled cells selected left-to-right under bounded data
   $b \le u_i \le a$ and global time-stepping parameter $\lambda = 4 / (a - b)$, cell $I_{j-1}$
   need not be of type V: when $u_j \le u_{j-2} \le u_j + 2/\lambda < u_{j-1}$, cell $I_{j-1}$
   satisfies $u_{j-1} \ge u_{j-2} \ge u_j$ and is therefore of type III (refuted by
   `exists_effectiveTroubled_typeIV_pred_not_typeV`; for smaller $\lambda$, $I_{j-1}$ can also be
   of type I, shown in `exists_effectiveTroubled_typeIV_pred_typeI`). The sharp repaired statements
   are `isTroubledTypeIV_pred_trichotomy` (showing $I_{j-1}$ is of type I, III, or V) and
   `isTroubledTypeIV_pred_typeV_iff` (showing $I_{j-1}$ is of type V if and only if
   $u_{j-2} < u_j$).
-/

@[expose] public section

namespace Papers.arxiv_2405_09835

open NumericalAnalysis NumericalAnalysis.FiniteVolume

/-! ### Five-Way Troubled-Cell Classification -/

section Classification

/-- Flux-derivative Type I troubled-cell condition $f'(u_{j-1}) > f'(u_{j+1}) + 2 / \lambda$ at
cell index `j` for flux derivative `f'` and time-stepping ratio `lam`. -/
def IsTroubledTypeIFlux (f' : ℝ → ℝ) (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) : Prop :=
  f' (u (j - 1)) > f' (u (j + 1)) + 2 / lam

theorem isTroubledTypeIFlux_def (f' : ℝ → ℝ) (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsTroubledTypeIFlux f' u lam j = (f' (u (j - 1)) > f' (u (j + 1)) + 2 / lam) := rfl

@[simp, grind =]
theorem isTroubledTypeIFlux_iff (f' : ℝ → ℝ) (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsTroubledTypeIFlux f' u lam j ↔ f' (u (j - 1)) > f' (u (j + 1)) + 2 / lam := Iff.rfl

/-- Threshold-parameterized Type I troubled-cell predicate $u_{j-1} > u_{j+1} + \theta$. -/
def IsTroubledTypeIWith (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) : Prop :=
  u (j - 1) > u (j + 1) + θ

theorem isTroubledTypeIWith_def (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    IsTroubledTypeIWith u θ j = (u (j - 1) > u (j + 1) + θ) := rfl

@[simp, grind =]
theorem isTroubledTypeIWith_iff (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    IsTroubledTypeIWith u θ j ↔ u (j - 1) > u (j + 1) + θ := Iff.rfl

/-- For Burgers' equation where $f'(u) = u$, the general flux-derivative Type I condition coincides
with `IsTroubledTypeIWith u (2 / lam) j`. -/
theorem isTroubledTypeIFlux_id_iff (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsTroubledTypeIFlux id u lam j ↔ IsTroubledTypeIWith u (2 / lam) j := Iff.rfl

/-- Threshold-parameterized Type II troubled-cell predicate: not Type I, $u_{j-1} > u_j + \theta$,
and $u_{j-1} \ge u_{j+1} \ge u_j$. -/
def IsTroubledTypeIIWith (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) : Prop :=
  ¬ IsTroubledTypeIWith u θ j ∧ u (j - 1) > u j + θ ∧ u (j - 1) ≥ u (j + 1) ∧ u (j + 1) ≥ u j

theorem isTroubledTypeIIWith_def (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    IsTroubledTypeIIWith u θ j = (¬ IsTroubledTypeIWith u θ j ∧ u (j - 1) > u j + θ ∧
      u (j - 1) ≥ u (j + 1) ∧ u (j + 1) ≥ u j) := rfl

@[simp, grind =]
theorem isTroubledTypeIIWith_iff (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    IsTroubledTypeIIWith u θ j ↔ ¬ IsTroubledTypeIWith u θ j ∧ u (j - 1) > u j + θ ∧
      u (j - 1) ≥ u (j + 1) ∧ u (j + 1) ≥ u j := Iff.rfl

/-- Threshold-parameterized Type III troubled-cell predicate: not Type I,
$u_j > u_{j+1} + \theta$, and $u_j \ge u_{j-1} \ge u_{j+1}$. -/
def IsTroubledTypeIIIWith (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) : Prop :=
  ¬ IsTroubledTypeIWith u θ j ∧ u j > u (j + 1) + θ ∧ u j ≥ u (j - 1) ∧ u (j - 1) ≥ u (j + 1)

theorem isTroubledTypeIIIWith_def (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    IsTroubledTypeIIIWith u θ j = (¬ IsTroubledTypeIWith u θ j ∧ u j > u (j + 1) + θ ∧
      u j ≥ u (j - 1) ∧ u (j - 1) ≥ u (j + 1)) := rfl

@[simp, grind =]
theorem isTroubledTypeIIIWith_iff (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    IsTroubledTypeIIIWith u θ j ↔ ¬ IsTroubledTypeIWith u θ j ∧ u j > u (j + 1) + θ ∧
      u j ≥ u (j - 1) ∧ u (j - 1) ≥ u (j + 1) := Iff.rfl

/-- Threshold-parameterized Type IV troubled-cell predicate: neither Type I nor Type II, and
$u_{j-1} > u_j + \theta$. -/
def IsTroubledTypeIVWith (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) : Prop :=
  ¬ IsTroubledTypeIWith u θ j ∧ ¬ IsTroubledTypeIIWith u θ j ∧ u (j - 1) > u j + θ

theorem isTroubledTypeIVWith_def (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    IsTroubledTypeIVWith u θ j =
      (¬ IsTroubledTypeIWith u θ j ∧ ¬ IsTroubledTypeIIWith u θ j ∧ u (j - 1) > u j + θ) := rfl

@[simp, grind =]
theorem isTroubledTypeIVWith_iff (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    IsTroubledTypeIVWith u θ j ↔
      ¬ IsTroubledTypeIWith u θ j ∧ ¬ IsTroubledTypeIIWith u θ j ∧ u (j - 1) > u j + θ := Iff.rfl

/-- Threshold-parameterized Type V troubled-cell predicate: neither Type I nor Type III, and
$u_j > u_{j+1} + \theta$. -/
def IsTroubledTypeVWith (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) : Prop :=
  ¬ IsTroubledTypeIWith u θ j ∧ ¬ IsTroubledTypeIIIWith u θ j ∧ u j > u (j + 1) + θ

theorem isTroubledTypeVWith_def (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    IsTroubledTypeVWith u θ j =
      (¬ IsTroubledTypeIWith u θ j ∧ ¬ IsTroubledTypeIIIWith u θ j ∧ u j > u (j + 1) + θ) := rfl

@[simp, grind =]
theorem isTroubledTypeVWith_iff (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    IsTroubledTypeVWith u θ j ↔
      ¬ IsTroubledTypeIWith u θ j ∧ ¬ IsTroubledTypeIIIWith u θ j ∧ u j > u (j + 1) + θ := Iff.rfl

/-- Combined troubled-cell predicate at threshold `θ`, satisfied when cell `j` belongs to at least
one of Types I–V. -/
def IsTroubledCellWith (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) : Prop :=
  IsTroubledTypeIWith u θ j ∨ IsTroubledTypeIIWith u θ j ∨ IsTroubledTypeIIIWith u θ j ∨
    IsTroubledTypeIVWith u θ j ∨ IsTroubledTypeVWith u θ j

theorem isTroubledCellWith_def (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    IsTroubledCellWith u θ j = (IsTroubledTypeIWith u θ j ∨ IsTroubledTypeIIWith u θ j ∨
      IsTroubledTypeIIIWith u θ j ∨ IsTroubledTypeIVWith u θ j ∨ IsTroubledTypeVWith u θ j) := rfl

@[simp, grind =]
theorem isTroubledCellWith_iff (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    IsTroubledCellWith u θ j ↔ IsTroubledTypeIWith u θ j ∨ IsTroubledTypeIIWith u θ j ∨
      IsTroubledTypeIIIWith u θ j ∨ IsTroubledTypeIVWith u θ j ∨ IsTroubledTypeVWith u θ j :=
  Iff.rfl

/-- Indexed family on `Fin 5` enumerating the five troubled-cell classes Types I–V at `θ`. -/
def IsTroubledOfClassWith (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) : Fin 5 → Prop
  | ⟨0, _⟩ => IsTroubledTypeIWith u θ j
  | ⟨1, _⟩ => IsTroubledTypeIIWith u θ j
  | ⟨2, _⟩ => IsTroubledTypeIIIWith u θ j
  | ⟨3, _⟩ => IsTroubledTypeIVWith u θ j
  | ⟨4, _⟩ => IsTroubledTypeVWith u θ j

theorem isTroubledOfClassWith_def (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) (k : Fin 5) :
    IsTroubledOfClassWith u θ j k = match k with
      | ⟨0, _⟩ => IsTroubledTypeIWith u θ j | ⟨1, _⟩ => IsTroubledTypeIIWith u θ j
      | ⟨2, _⟩ => IsTroubledTypeIIIWith u θ j | ⟨3, _⟩ => IsTroubledTypeIVWith u θ j
      | ⟨4, _⟩ => IsTroubledTypeVWith u θ j := rfl

@[simp, grind =] theorem isTroubledOfClassWith_zero (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    IsTroubledOfClassWith u θ j 0 ↔ IsTroubledTypeIWith u θ j := Iff.rfl
@[simp, grind =] theorem isTroubledOfClassWith_one (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    IsTroubledOfClassWith u θ j 1 ↔ IsTroubledTypeIIWith u θ j := Iff.rfl
@[simp, grind =] theorem isTroubledOfClassWith_two (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    IsTroubledOfClassWith u θ j 2 ↔ IsTroubledTypeIIIWith u θ j := Iff.rfl
@[simp, grind =] theorem isTroubledOfClassWith_three (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    IsTroubledOfClassWith u θ j 3 ↔ IsTroubledTypeIVWith u θ j := Iff.rfl
@[simp, grind =] theorem isTroubledOfClassWith_four (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    IsTroubledOfClassWith u θ j 4 ↔ IsTroubledTypeVWith u θ j := Iff.rfl

/-- First-order Burgers Type I troubled-cell predicate (`θ = 2 / lam`). -/
def IsTroubledTypeI (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) : Prop := IsTroubledTypeIWith u (2 / lam) j
/-- First-order Burgers Type II troubled-cell predicate (`θ = 2 / lam`). -/
def IsTroubledTypeII (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) : Prop := IsTroubledTypeIIWith u (2 / lam) j
/-- First-order Burgers Type III troubled-cell predicate (`θ = 2 / lam`). -/
def IsTroubledTypeIII (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) : Prop := IsTroubledTypeIIIWith u (2 / lam) j
/-- First-order Burgers Type IV troubled-cell predicate (`θ = 2 / lam`). -/
def IsTroubledTypeIV (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) : Prop := IsTroubledTypeIVWith u (2 / lam) j
/-- First-order Burgers Type V troubled-cell predicate (`θ = 2 / lam`). -/
def IsTroubledTypeV (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) : Prop := IsTroubledTypeVWith u (2 / lam) j
/-- First-order Burgers troubled-cell predicate (`θ = 2 / lam`). -/
def IsTroubledCell (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) : Prop := IsTroubledCellWith u (2 / lam) j

theorem isTroubledTypeI_def (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsTroubledTypeI u lam j = IsTroubledTypeIWith u (2 / lam) j := rfl
theorem isTroubledTypeII_def (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsTroubledTypeII u lam j = IsTroubledTypeIIWith u (2 / lam) j := rfl
theorem isTroubledTypeIII_def (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsTroubledTypeIII u lam j = IsTroubledTypeIIIWith u (2 / lam) j := rfl
theorem isTroubledTypeIV_def (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsTroubledTypeIV u lam j = IsTroubledTypeIVWith u (2 / lam) j := rfl
theorem isTroubledTypeV_def (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsTroubledTypeV u lam j = IsTroubledTypeVWith u (2 / lam) j := rfl
theorem isTroubledCell_def (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsTroubledCell u lam j = IsTroubledCellWith u (2 / lam) j := rfl

@[simp, grind =] theorem isTroubledTypeI_iff (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsTroubledTypeI u lam j ↔ IsTroubledTypeIWith u (2 / lam) j := Iff.rfl
@[simp, grind =] theorem isTroubledTypeII_iff (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsTroubledTypeII u lam j ↔ IsTroubledTypeIIWith u (2 / lam) j := Iff.rfl
@[simp, grind =] theorem isTroubledTypeIII_iff (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsTroubledTypeIII u lam j ↔ IsTroubledTypeIIIWith u (2 / lam) j := Iff.rfl
@[simp, grind =] theorem isTroubledTypeIV_iff (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsTroubledTypeIV u lam j ↔ IsTroubledTypeIVWith u (2 / lam) j := Iff.rfl
@[simp, grind =] theorem isTroubledTypeV_iff (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsTroubledTypeV u lam j ↔ IsTroubledTypeVWith u (2 / lam) j := Iff.rfl
@[simp, grind =] theorem isTroubledCell_iff (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsTroubledCell u lam j ↔ IsTroubledCellWith u (2 / lam) j := Iff.rfl

/-- Higher-order SSP-RK Burgers Type I troubled-cell predicate (`θ = 1 / lam`). -/
def IsHigherOrderTroubledTypeI (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) : Prop :=
  IsTroubledTypeIWith u (1 / lam) j
/-- Higher-order SSP-RK Burgers Type II troubled-cell predicate (`θ = 1 / lam`). -/
def IsHigherOrderTroubledTypeII (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) : Prop :=
  IsTroubledTypeIIWith u (1 / lam) j
/-- Higher-order SSP-RK Burgers Type III troubled-cell predicate (`θ = 1 / lam`). -/
def IsHigherOrderTroubledTypeIII (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) : Prop :=
  IsTroubledTypeIIIWith u (1 / lam) j
/-- Higher-order SSP-RK Burgers Type IV troubled-cell predicate (`θ = 1 / lam`). -/
def IsHigherOrderTroubledTypeIV (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) : Prop :=
  IsTroubledTypeIVWith u (1 / lam) j
/-- Higher-order SSP-RK Burgers Type V troubled-cell predicate (`θ = 1 / lam`). -/
def IsHigherOrderTroubledTypeV (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) : Prop :=
  IsTroubledTypeVWith u (1 / lam) j
/-- Higher-order SSP-RK Burgers troubled-cell predicate (`θ = 1 / lam`). -/
def IsHigherOrderTroubledCell (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) : Prop :=
  IsTroubledCellWith u (1 / lam) j

theorem isHigherOrderTroubledTypeI_def (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsHigherOrderTroubledTypeI u lam j = IsTroubledTypeIWith u (1 / lam) j := rfl
theorem isHigherOrderTroubledTypeII_def (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsHigherOrderTroubledTypeII u lam j = IsTroubledTypeIIWith u (1 / lam) j := rfl
theorem isHigherOrderTroubledTypeIII_def (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsHigherOrderTroubledTypeIII u lam j = IsTroubledTypeIIIWith u (1 / lam) j := rfl
theorem isHigherOrderTroubledTypeIV_def (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsHigherOrderTroubledTypeIV u lam j = IsTroubledTypeIVWith u (1 / lam) j := rfl
theorem isHigherOrderTroubledTypeV_def (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsHigherOrderTroubledTypeV u lam j = IsTroubledTypeVWith u (1 / lam) j := rfl
theorem isHigherOrderTroubledCell_def (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsHigherOrderTroubledCell u lam j = IsTroubledCellWith u (1 / lam) j := rfl

@[simp, grind =] theorem isHigherOrderTroubledTypeI_iff (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsHigherOrderTroubledTypeI u lam j ↔ IsTroubledTypeIWith u (1 / lam) j := Iff.rfl
@[simp, grind =] theorem isHigherOrderTroubledTypeII_iff (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsHigherOrderTroubledTypeII u lam j ↔ IsTroubledTypeIIWith u (1 / lam) j := Iff.rfl
@[simp, grind =] theorem isHigherOrderTroubledTypeIII_iff (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsHigherOrderTroubledTypeIII u lam j ↔ IsTroubledTypeIIIWith u (1 / lam) j := Iff.rfl
@[simp, grind =] theorem isHigherOrderTroubledTypeIV_iff (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsHigherOrderTroubledTypeIV u lam j ↔ IsTroubledTypeIVWith u (1 / lam) j := Iff.rfl
@[simp, grind =] theorem isHigherOrderTroubledTypeV_iff (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsHigherOrderTroubledTypeV u lam j ↔ IsTroubledTypeVWith u (1 / lam) j := Iff.rfl
@[simp, grind =] theorem isHigherOrderTroubledCell_iff (u : ℤ → ℝ) (lam : ℝ) (j : ℤ) :
    IsHigherOrderTroubledCell u lam j ↔ IsTroubledCellWith u (1 / lam) j := Iff.rfl

/-- If the single-step Burgers downstream boundaries of uniform cell `j` cross (`< 0`) under
`0 < dx`, `0 < dt`, and `dt ≤ lam * dx`, then cell `j` is a Type I troubled cell for `lam`. -/
theorem isTroubledTypeI_of_downstream_intersect {u : ℤ → ℝ} {dx dt lam : ℝ} {j : ℤ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hcfl : dt ≤ lam * dx)
    (hcross : (cellRightEdge dx j + (u j + u (j + 1)) / 2 * dt) -
        (cellLeftEdge dx j + (u (j - 1) + u j) / 2 * dt) < 0) :
    IsTroubledTypeI u lam j := by
  have hlam : 0 < lam := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle hdx.le]
  have hdiff : dx + dt / 2 * (u (j + 1) - u (j - 1)) < 0 := by
    linarith [cellRightEdge_sub_cellLeftEdge dx j]
  have hmul : (2 / lam) * (dt / 2) ≤ dx := by
    have h1 : dt / lam ≤ dx := (div_le_iff₀ hlam).mpr (by linarith)
    linarith [show (2 / lam) * (dt / 2) = dt / lam by ring]
  rw [isTroubledTypeI_iff, isTroubledTypeIWith_iff]
  have h3 : (2 / lam) * (dt / 2) < (u (j - 1) - u (j + 1)) * (dt / 2) := by linarith
  linarith [lt_of_mul_lt_mul_right h3 (by positivity : (0 : ℝ) ≤ dt / 2)]

/-- If the two-step Burgers downstream boundaries $x_{j \pm 1/2}^{**}$ of uniform cell `j` cross
(`< 0`) under `0 < dx`, `0 < dt`, and `dt ≤ lam * dx`, then cell `j` is a higher-order Type I
troubled cell for `lam`. -/
theorem isHigherOrderTroubledTypeI_of_twoStep_intersect {u : ℤ → ℝ} {dx dt lam : ℝ} {j : ℤ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hcfl : dt ≤ lam * dx)
    (hcross : (cellRightEdge dx j + 2 * ((u j + u (j + 1)) / 2) * dt) -
        (cellLeftEdge dx j + 2 * ((u (j - 1) + u j) / 2) * dt) < 0) :
    IsHigherOrderTroubledTypeI u lam j := by
  have hlam : 0 < lam := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle hdx.le]
  have hdiff : dx + dt * (u (j + 1) - u (j - 1)) < 0 := by
    linarith [cellRightEdge_sub_cellLeftEdge dx j]
  have hmul : (1 / lam) * dt ≤ dx := by rw [one_div_mul_eq_div, div_le_iff₀ hlam]; linarith
  rw [isHigherOrderTroubledTypeI_iff, isTroubledTypeIWith_iff]
  have h3 : (1 / lam) * dt < (u (j - 1) - u (j + 1)) * dt := by linarith
  linarith [lt_of_mul_lt_mul_right h3 hdt.le]

/-- Types I and II are disjoint at every threshold `θ`. -/
theorem not_isTroubledTypeIWith_and_typeIIWith (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    ¬ (IsTroubledTypeIWith u θ j ∧ IsTroubledTypeIIWith u θ j) := fun ⟨h1, h2⟩ ↦ h2.1 h1

/-- Types I and III are disjoint at every threshold `θ`. -/
theorem not_isTroubledTypeIWith_and_typeIIIWith (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    ¬ (IsTroubledTypeIWith u θ j ∧ IsTroubledTypeIIIWith u θ j) := fun ⟨h1, h3⟩ ↦ h3.1 h1

/-- Types I and IV are disjoint at every threshold `θ`. -/
theorem not_isTroubledTypeIWith_and_typeIVWith (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    ¬ (IsTroubledTypeIWith u θ j ∧ IsTroubledTypeIVWith u θ j) := fun ⟨h1, h4⟩ ↦ h4.1 h1

/-- Types I and V are disjoint at every threshold `θ`. -/
theorem not_isTroubledTypeIWith_and_typeVWith (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    ¬ (IsTroubledTypeIWith u θ j ∧ IsTroubledTypeVWith u θ j) := fun ⟨h1, h5⟩ ↦ h5.1 h1

/-- Types II and IV are disjoint at every threshold `θ`. -/
theorem not_isTroubledTypeIIWith_and_typeIVWith (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    ¬ (IsTroubledTypeIIWith u θ j ∧ IsTroubledTypeIVWith u θ j) := fun ⟨h2, h4⟩ ↦ h4.2.1 h2

/-- Types III and V are disjoint at every threshold `θ`. -/
theorem not_isTroubledTypeIIIWith_and_typeVWith (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    ¬ (IsTroubledTypeIIIWith u θ j ∧ IsTroubledTypeVWith u θ j) := fun ⟨h3, h5⟩ ↦ h5.2.1 h3

/-- For nonnegative threshold `0 ≤ θ`, Types II and III are disjoint. -/
theorem not_isTroubledTypeIIWith_and_typeIIIWith {u : ℤ → ℝ} {θ : ℝ} (hθ : 0 ≤ θ) (j : ℤ) :
    ¬ (IsTroubledTypeIIWith u θ j ∧ IsTroubledTypeIIIWith u θ j) := by
  rintro ⟨⟨_, h2a, _, _⟩, ⟨_, _, h3b, _⟩⟩; linarith

/-- For nonnegative threshold `0 ≤ θ`, Types II and V are disjoint. -/
theorem not_isTroubledTypeIIWith_and_typeVWith {u : ℤ → ℝ} {θ : ℝ} (hθ : 0 ≤ θ) (j : ℤ) :
    ¬ (IsTroubledTypeIIWith u θ j ∧ IsTroubledTypeVWith u θ j) := by
  rintro ⟨⟨_, _, _, h2c⟩, ⟨_, _, h5⟩⟩; linarith

/-- For nonnegative threshold `0 ≤ θ`, Types III and IV are disjoint. -/
theorem not_isTroubledTypeIIIWith_and_typeIVWith {u : ℤ → ℝ} {θ : ℝ} (hθ : 0 ≤ θ) (j : ℤ) :
    ¬ (IsTroubledTypeIIIWith u θ j ∧ IsTroubledTypeIVWith u θ j) := by
  rintro ⟨⟨_, _, h3b, _⟩, ⟨_, _, h4⟩⟩; linarith

/-- For nonnegative threshold `0 ≤ θ`, Types IV and V are disjoint. -/
theorem not_isTroubledTypeIVWith_and_typeVWith {u : ℤ → ℝ} {θ : ℝ} (hθ : 0 ≤ θ) (j : ℤ) :
    ¬ (IsTroubledTypeIVWith u θ j ∧ IsTroubledTypeVWith u θ j) := by
  rintro ⟨⟨hn1, _, h4⟩, ⟨_, _, h5⟩⟩; rw [isTroubledTypeIWith_iff] at hn1; linarith

/-- Sharpness of `0 ≤ θ` for mutual exclusivity: for every negative threshold `θ < 0` and every
index `j`, there exists a profile `u` that simultaneously satisfies Type IV and Type V at `j`. -/
theorem exists_isTroubledTypeIVWith_and_typeVWith_of_neg {θ : ℝ} (hθ : θ < 0) (j : ℤ) :
    ∃ u : ℤ → ℝ, IsTroubledTypeIVWith u θ j ∧ IsTroubledTypeVWith u θ j := by
  refine ⟨fun i ↦ if i = j - 1 then θ else if i = j then θ / 2 else 0, ?_, ?_⟩
  · rw [isTroubledTypeIVWith_iff, isTroubledTypeIWith_iff, isTroubledTypeIIWith_iff]
    have hne1 : j + 1 ≠ j - 1 := by omega
    have hne2 : j + 1 ≠ j := by omega
    have hne3 : j ≠ j - 1 := by omega
    simp only [↓reduceIte, hne1, hne2, hne3]
    exact ⟨by linarith, fun h2 ↦ by linarith [h2.2.2.1], by linarith⟩
  · rw [isTroubledTypeVWith_iff, isTroubledTypeIWith_iff, isTroubledTypeIIIWith_iff]
    have hne1 : j + 1 ≠ j - 1 := by omega
    have hne2 : j + 1 ≠ j := by omega
    have hne3 : j ≠ j - 1 := by omega
    simp only [↓reduceIte, hne1, hne2, hne3]
    exact ⟨by linarith, fun h3 ↦ by linarith [h3.2.2.2], by linarith⟩

/-- Pairwise mutual exclusivity across all five troubled-cell classes on `Fin 5` for `0 ≤ θ`. -/
theorem pairwise_disjoint_isTroubledOfClassWith {u : ℤ → ℝ} {θ : ℝ} (hθ : 0 ≤ θ) {j : ℤ}
    {k₁ k₂ : Fin 5} (h₁ : IsTroubledOfClassWith u θ j k₁)
    (h₂ : IsTroubledOfClassWith u θ j k₂) : k₁ = k₂ := by
  fin_cases k₁ <;> fin_cases k₂ <;> first
    | rfl
    | exact False.elim (not_isTroubledTypeIWith_and_typeIIWith u θ j ⟨h₁, h₂⟩)
    | exact False.elim (not_isTroubledTypeIWith_and_typeIIWith u θ j ⟨h₂, h₁⟩)
    | exact False.elim (not_isTroubledTypeIWith_and_typeIIIWith u θ j ⟨h₁, h₂⟩)
    | exact False.elim (not_isTroubledTypeIWith_and_typeIIIWith u θ j ⟨h₂, h₁⟩)
    | exact False.elim (not_isTroubledTypeIWith_and_typeIVWith u θ j ⟨h₁, h₂⟩)
    | exact False.elim (not_isTroubledTypeIWith_and_typeIVWith u θ j ⟨h₂, h₁⟩)
    | exact False.elim (not_isTroubledTypeIWith_and_typeVWith u θ j ⟨h₁, h₂⟩)
    | exact False.elim (not_isTroubledTypeIWith_and_typeVWith u θ j ⟨h₂, h₁⟩)
    | exact False.elim (not_isTroubledTypeIIWith_and_typeIIIWith hθ j ⟨h₁, h₂⟩)
    | exact False.elim (not_isTroubledTypeIIWith_and_typeIIIWith hθ j ⟨h₂, h₁⟩)
    | exact False.elim (not_isTroubledTypeIIWith_and_typeIVWith u θ j ⟨h₁, h₂⟩)
    | exact False.elim (not_isTroubledTypeIIWith_and_typeIVWith u θ j ⟨h₂, h₁⟩)
    | exact False.elim (not_isTroubledTypeIIWith_and_typeVWith hθ j ⟨h₁, h₂⟩)
    | exact False.elim (not_isTroubledTypeIIWith_and_typeVWith hθ j ⟨h₂, h₁⟩)
    | exact False.elim (not_isTroubledTypeIIIWith_and_typeIVWith hθ j ⟨h₁, h₂⟩)
    | exact False.elim (not_isTroubledTypeIIIWith_and_typeIVWith hθ j ⟨h₂, h₁⟩)
    | exact False.elim (not_isTroubledTypeIIIWith_and_typeVWith u θ j ⟨h₁, h₂⟩)
    | exact False.elim (not_isTroubledTypeIIIWith_and_typeVWith u θ j ⟨h₂, h₁⟩)
    | exact False.elim (not_isTroubledTypeIVWith_and_typeVWith hθ j ⟨h₁, h₂⟩)
    | exact False.elim (not_isTroubledTypeIVWith_and_typeVWith hθ j ⟨h₂, h₁⟩)

/-- Exact three-jump characterization of `IsTroubledCellWith`: cell `j` falls into one of Types I–V
if and only if at least one of the three stencil jumps $u_{j-1} - u_{j+1}$, $u_{j-1} - u_j$, or
$u_j - u_{j+1}$ strictly exceeds `θ`. -/
theorem isTroubledCellWith_iff_jump (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    IsTroubledCellWith u θ j ↔
      u (j - 1) > u (j + 1) + θ ∨ u (j - 1) > u j + θ ∨ u j > u (j + 1) + θ := by
  constructor
  · rintro (h1 | h2 | h3 | h4 | h5)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2.2.1)
    · exact Or.inr (Or.inr h3.2.1)
    · exact Or.inr (Or.inl h4.2.2)
    · exact Or.inr (Or.inr h5.2.2)
  · intro hjump
    by_cases h1 : IsTroubledTypeIWith u θ j
    · exact Or.inl h1
    · rcases hjump with h1' | hleft | hright
      · exact False.elim (h1 h1')
      · by_cases h2 : IsTroubledTypeIIWith u θ j
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hleft⟩)))
      · by_cases h3 : IsTroubledTypeIIIWith u θ j
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h3, hright⟩)))

/-- Equivalence between `IsTroubledCellWith` and existence of `k : Fin 5` satisfying
`IsTroubledOfClassWith`. -/
theorem isTroubledCellWith_iff_exists_class (u : ℤ → ℝ) (θ : ℝ) (j : ℤ) :
    IsTroubledCellWith u θ j ↔ ∃ k : Fin 5, IsTroubledOfClassWith u θ j k := by
  constructor
  · rintro (h0 | h1 | h2 | h3 | h4)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr (Or.inl hk))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hk)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hk)))

/-- For nonnegative threshold `0 ≤ θ`, every troubled cell belongs to a unique classification
`k : Fin 5` among Types I–V. -/
theorem existsUnique_troubledClass_of_isTroubledCellWith {u : ℤ → ℝ} {θ : ℝ} (hθ : 0 ≤ θ) {j : ℤ}
    (ht : IsTroubledCellWith u θ j) :
    ∃! k : Fin 5, IsTroubledOfClassWith u θ j k := by
  obtain ⟨k, hk⟩ := (isTroubledCellWith_iff_exists_class u θ j).mp ht
  exact ⟨k, hk, fun k' hk' ↦ pairwise_disjoint_isTroubledOfClassWith hθ hk' hk⟩

/-- For positive time-stepping ratio `0 < lam`, every first-order troubled cell belongs to a unique
classification `k : Fin 5` among Types I–V. -/
theorem existsUnique_troubledClass_of_isTroubledCell {u : ℤ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {j : ℤ} (ht : IsTroubledCell u lam j) :
    ∃! k : Fin 5, IsTroubledOfClassWith u (2 / lam) j k :=
  existsUnique_troubledClass_of_isTroubledCellWith (by positivity) ht

/-- For positive time-stepping ratio `0 < lam`, every higher-order troubled cell belongs to a unique
classification `k : Fin 5` among Types I–V. -/
theorem existsUnique_troubledClass_of_isHigherOrderTroubledCell {u : ℤ → ℝ} {lam : ℝ}
    (hlam : 0 < lam) {j : ℤ} (ht : IsHigherOrderTroubledCell u lam j) :
    ∃! k : Fin 5, IsTroubledOfClassWith u (1 / lam) j k :=
  existsUnique_troubledClass_of_isTroubledCellWith (by positivity) ht

/-- Lowering the jump threshold `θ₂ ≤ θ₁` enlarges the set of troubled cells. -/
theorem IsTroubledCellWith.mono_threshold {u : ℤ → ℝ} {θ₁ θ₂ : ℝ} {j : ℤ}
    (h : IsTroubledCellWith u θ₁ j) (hθ : θ₂ ≤ θ₁) : IsTroubledCellWith u θ₂ j := by
  rw [isTroubledCellWith_iff_jump] at h ⊢
  rcases h with h1 | h2 | h3
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

/-- For `0 < lam`, every first-order troubled cell (`θ = 2 / lam`) is also a higher-order troubled
cell (`θ = 1 / lam`). -/
theorem IsTroubledCell.isHigherOrderTroubledCell {u : ℤ → ℝ} {lam : ℝ} {j : ℤ}
    (h : IsTroubledCell u lam j) (hlam : 0 < lam) : IsHigherOrderTroubledCell u lam j :=
  IsTroubledCellWith.mono_threshold h (div_le_div_of_nonneg_right (by norm_num) hlam.le)

/-- Strict separation between higher-order and first-order troubled-cell indicators: for every
`0 < lam` and `j : ℤ`, there exists a profile `u` that is higher-order troubled at `j` (`1 / lam`)
but not first-order troubled at `j` (`2 / lam`). -/
theorem exists_isHigherOrderTroubledCell_not_isTroubledCell {lam : ℝ} (hlam : 0 < lam) (j : ℤ) :
    ∃ u : ℤ → ℝ, IsHigherOrderTroubledCell u lam j ∧ ¬ IsTroubledCell u lam j := by
  refine ⟨fun i ↦ if i = j - 1 then 3 / (2 * lam) else 0, ?_, ?_⟩
  · rw [isHigherOrderTroubledCell_iff, isTroubledCellWith_iff_jump]
    have hne : j + 1 ≠ j - 1 := by omega
    simp only [↓reduceIte, hne]
    have hlt : 1 / lam < 3 / (2 * lam) := by rw [div_lt_div_iff₀ hlam (by positivity)]; linarith
    exact Or.inl (by linarith)
  · rw [isTroubledCell_iff, isTroubledCellWith_iff_jump]
    have hne1 : j + 1 ≠ j - 1 := by omega
    have hne2 : j ≠ j - 1 := by omega
    simp only [↓reduceIte, hne1, hne2]
    have hle : 3 / (2 * lam) ≤ 2 / lam := by rw [div_le_div_iff₀ (by positivity) hlam]; linarith
    have hpos : 0 < 2 / lam := by positivity
    push Not
    exact ⟨by linarith, by linarith, by linarith⟩

/-- A monotone non-decreasing grid profile has zero troubled cells for every `0 ≤ θ`. -/
theorem not_isTroubledCellWith_of_monotone {u : ℤ → ℝ} (hu : Monotone u) {θ : ℝ} (hθ : 0 ≤ θ)
    (j : ℤ) : ¬ IsTroubledCellWith u θ j := by
  rw [isTroubledCellWith_iff_jump]
  have h1 : u (j - 1) ≤ u j := hu (by omega)
  have h2 : u j ≤ u (j + 1) := hu (by omega)
  push Not
  exact ⟨by linarith, by linarith, by linarith⟩

/-- For `0 < lam`, a monotone non-decreasing profile has zero first-order troubled cells. -/
theorem not_isTroubledCell_of_monotone {u : ℤ → ℝ} (hu : Monotone u) {lam : ℝ} (hlam : 0 < lam)
    (j : ℤ) : ¬ IsTroubledCell u lam j :=
  not_isTroubledCellWith_of_monotone hu (by positivity) j

/-- For `0 < lam`, a monotone non-decreasing profile has zero higher-order troubled cells. -/
theorem not_isHigherOrderTroubledCell_of_monotone {u : ℤ → ℝ} (hu : Monotone u) {lam : ℝ}
    (hlam : 0 < lam) (j : ℤ) : ¬ IsHigherOrderTroubledCell u lam j :=
  not_isTroubledCellWith_of_monotone hu (by positivity) j

/-- For `0 < lam`, a constant profile has zero first-order troubled cells. -/
theorem not_isTroubledCell_const (c : ℝ) {lam : ℝ} (hlam : 0 < lam) (j : ℤ) :
    ¬ IsTroubledCell (fun _ ↦ c) lam j :=
  not_isTroubledCell_of_monotone monotone_const hlam j

/-- For `0 < lam`, a constant profile has zero higher-order troubled cells. -/
theorem not_isHigherOrderTroubledCell_const (c : ℝ) {lam : ℝ} (hlam : 0 < lam) (j : ℤ) :
    ¬ IsHigherOrderTroubledCell (fun _ ↦ c) lam j :=
  not_isHigherOrderTroubledCell_of_monotone monotone_const hlam j

end Classification

/-! ### Effective Troubled Cells, Erratum 1 Disproof & Repair, and Influence Regions -/

section EffectiveAndInfluence

/-- Left-to-right effective troubled-cell selection scanning `n` consecutive cells starting at
`l₀`: when `l₀` is troubled at threshold `θ`, `l₀` is selected and its immediate right neighbor
`l₀ + 1` is skipped; otherwise the scan advances to `l₀ + 1`. -/
noncomputable def effectiveTroubledCellsWith (u : ℤ → ℝ) (θ : ℝ) (l₀ : ℤ) : ℕ → List ℤ
  | 0 => []
  | 1 => by classical exact if IsTroubledCellWith u θ l₀ then [l₀] else []
  | n + 2 => by
    classical
    exact if IsTroubledCellWith u θ l₀ then l₀ :: effectiveTroubledCellsWith u θ (l₀ + 2) n
    else effectiveTroubledCellsWith u θ (l₀ + 1) (n + 1)

theorem effectiveTroubledCellsWith_def (u : ℤ → ℝ) (θ : ℝ) (l₀ : ℤ) (n : ℕ) :
    effectiveTroubledCellsWith u θ l₀ n = match n with
      | 0 => []
      | 1 => by classical exact if IsTroubledCellWith u θ l₀ then [l₀] else []
      | m + 2 => by
        classical
        exact if IsTroubledCellWith u θ l₀ then l₀ :: effectiveTroubledCellsWith u θ (l₀ + 2) m
        else effectiveTroubledCellsWith u θ (l₀ + 1) (m + 1) := by
  cases n with | zero => rfl | succ k => cases k <;> rfl

@[simp, grind =]
theorem effectiveTroubledCellsWith_zero (u : ℤ → ℝ) (θ : ℝ) (l₀ : ℤ) :
    effectiveTroubledCellsWith u θ l₀ 0 = [] := rfl

@[grind =]
theorem effectiveTroubledCellsWith_one_of_pos {u : ℤ → ℝ} {θ : ℝ} {l₀ : ℤ}
    (h : IsTroubledCellWith u θ l₀) :
    effectiveTroubledCellsWith u θ l₀ 1 = [l₀] := by
  rw [effectiveTroubledCellsWith_def]; simp only [h, ↓reduceIte]

@[grind =]
theorem effectiveTroubledCellsWith_add_two_of_pos {u : ℤ → ℝ} {θ : ℝ} {l₀ : ℤ}
    (h : IsTroubledCellWith u θ l₀) (n : ℕ) :
    effectiveTroubledCellsWith u θ l₀ (n + 2) =
      l₀ :: effectiveTroubledCellsWith u θ (l₀ + 2) n := by
  rw [effectiveTroubledCellsWith_def]; simp only [h, ↓reduceIte]

@[grind =]
theorem effectiveTroubledCellsWith_succ_of_neg {u : ℤ → ℝ} {θ : ℝ} {l₀ : ℤ}
    (h : ¬ IsTroubledCellWith u θ l₀) (n : ℕ) :
    effectiveTroubledCellsWith u θ l₀ (n + 1) =
      effectiveTroubledCellsWith u θ (l₀ + 1) n := by
  cases n with
  | zero =>
    rw [effectiveTroubledCellsWith_def, effectiveTroubledCellsWith_zero]
    simp only [h, ↓reduceIte]
  | succ m => rw [effectiveTroubledCellsWith_def]; simp only [h, ↓reduceIte]

/-- First-order left-to-right effective troubled cells (`θ = 2 / lam`). -/
noncomputable def effectiveTroubledCells (u : ℤ → ℝ) (lam : ℝ) (l₀ : ℤ) (n : ℕ) : List ℤ :=
  effectiveTroubledCellsWith u (2 / lam) l₀ n

theorem effectiveTroubledCells_def (u : ℤ → ℝ) (lam : ℝ) (l₀ : ℤ) (n : ℕ) :
    effectiveTroubledCells u lam l₀ n = effectiveTroubledCellsWith u (2 / lam) l₀ n := rfl

/-- Higher-order left-to-right effective troubled cells (`θ = 1 / lam`). -/
noncomputable def higherOrderEffectiveTroubledCells (u : ℤ → ℝ) (lam : ℝ) (l₀ : ℤ)
    (n : ℕ) : List ℤ :=
  effectiveTroubledCellsWith u (1 / lam) l₀ n

theorem higherOrderEffectiveTroubledCells_def (u : ℤ → ℝ) (lam : ℝ) (l₀ : ℤ) (n : ℕ) :
    higherOrderEffectiveTroubledCells u lam l₀ n =
      effectiveTroubledCellsWith u (1 / lam) l₀ n := rfl

/-- Every index selected by `effectiveTroubledCellsWith u θ l₀ n` lies in `[l₀, l₀ + n)` and is a
troubled cell at threshold `θ`. -/
theorem mem_effectiveTroubledCellsWith {u : ℤ → ℝ} {θ : ℝ} {l₀ j : ℤ} {n : ℕ}
    (hj : j ∈ effectiveTroubledCellsWith u θ l₀ n) :
    (l₀ ≤ j ∧ j < l₀ + (n : ℤ)) ∧ IsTroubledCellWith u θ j := by
  induction n using Nat.strong_induction_on generalizing l₀ with
  | ind k ih =>
    match k with
    | 0 => simp at hj
    | 1 =>
      by_cases ht : IsTroubledCellWith u θ l₀
      · rw [effectiveTroubledCellsWith_one_of_pos ht, List.mem_singleton] at hj
        subst hj; exact ⟨⟨le_rfl, by omega⟩, ht⟩
      · rw [effectiveTroubledCellsWith_succ_of_neg ht, effectiveTroubledCellsWith_zero] at hj
        simp at hj
    | m + 2 =>
      by_cases ht : IsTroubledCellWith u θ l₀
      · rw [effectiveTroubledCellsWith_add_two_of_pos ht, List.mem_cons] at hj
        rcases hj with rfl | hmem
        · exact ⟨⟨le_rfl, by omega⟩, ht⟩
        · obtain ⟨⟨hlo, hhi⟩, htr⟩ := ih m (by omega) hmem
          exact ⟨⟨by omega, by omega⟩, htr⟩
      · rw [effectiveTroubledCellsWith_succ_of_neg ht] at hj
        obtain ⟨⟨hlo, hhi⟩, htr⟩ := ih (m + 1) (by omega) hj
        exact ⟨⟨by omega, by omega⟩, htr⟩

/-- Consecutive effective troubled cells selected by `effectiveTroubledCellsWith` are separated by
at least `2` grid indices (never adjacent). -/
theorem isChain_effectiveTroubledCellsWith (u : ℤ → ℝ) (θ : ℝ) (l₀ : ℤ) (n : ℕ) :
    List.IsChain (fun j₁ j₂ ↦ j₁ + 2 ≤ j₂) (effectiveTroubledCellsWith u θ l₀ n) := by
  induction n using Nat.strong_induction_on generalizing l₀ with
  | ind k ih =>
    match k with
    | 0 => exact .nil
    | 1 =>
      by_cases ht : IsTroubledCellWith u θ l₀
      · rw [effectiveTroubledCellsWith_one_of_pos ht]; exact .singleton l₀
      · rw [effectiveTroubledCellsWith_succ_of_neg ht, effectiveTroubledCellsWith_zero]; exact .nil
    | m + 2 =>
      by_cases ht : IsTroubledCellWith u θ l₀
      · rw [effectiveTroubledCellsWith_add_two_of_pos ht]
        have htail := ih m (by omega) (l₀ + 2)
        cases hEq : effectiveTroubledCellsWith u θ (l₀ + 2) m with
        | nil => exact .singleton l₀
        | cons y ys =>
          rw [hEq] at htail
          have hy : y ∈ effectiveTroubledCellsWith u θ (l₀ + 2) m := by simp [hEq]
          exact .cons_cons (mem_effectiveTroubledCellsWith hy).1.1 htail
      · rw [effectiveTroubledCellsWith_succ_of_neg ht]
        exact ih (m + 1) (by omega) (l₀ + 1)

/-- Neighbor coverage of `effectiveTroubledCellsWith`: every troubled cell `j` in `[l₀, l₀ + n)` is
either selected itself as an effective troubled cell or immediately preceded by the selected cell
`j - 1`. -/
theorem mem_or_pred_mem_effectiveTroubledCellsWith {u : ℤ → ℝ} {θ : ℝ} {l₀ j : ℤ} {n : ℕ}
    (hlo : l₀ ≤ j) (hhi : j < l₀ + (n : ℤ)) (ht : IsTroubledCellWith u θ j) :
    j ∈ effectiveTroubledCellsWith u θ l₀ n ∨
      (j - 1) ∈ effectiveTroubledCellsWith u θ l₀ n := by
  induction n using Nat.strong_induction_on generalizing l₀ with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 =>
      have hj : j = l₀ := by omega
      subst hj; rw [effectiveTroubledCellsWith_one_of_pos ht]
      exact Or.inl (List.mem_singleton_self j)
    | m + 2 =>
      by_cases ht₀ : IsTroubledCellWith u θ l₀
      · rw [effectiveTroubledCellsWith_add_two_of_pos ht₀]
        by_cases hj0 : j = l₀
        · subst hj0; exact Or.inl List.mem_cons_self
        · by_cases hj1 : j = l₀ + 1
          · subst hj1
            rw [show l₀ + 1 - 1 = l₀ by ring]
            exact Or.inr List.mem_cons_self
          · rcases ih m (by omega) (l₀ := l₀ + 2) (by omega) (by omega) with hm1 | hm2
            · exact Or.inl (List.mem_cons_of_mem l₀ hm1)
            · exact Or.inr (List.mem_cons_of_mem l₀ hm2)
      · rw [effectiveTroubledCellsWith_succ_of_neg ht₀]
        have hjne : j ≠ l₀ := fun hEq ↦ ht₀ (hEq ▸ ht)
        exact ih (m + 1) (by omega) (l₀ := l₀ + 1) (by omega) (by omega)

/-- Global EL time-stepping ratio $\lambda = 4 / (a - b)$ associated with initial-data bounds
$b \le u_0(x) \le a$. -/
noncomputable def elGlobalLambda (a b : ℝ) : ℝ := 4 / (a - b)

theorem elGlobalLambda_def (a b : ℝ) : elGlobalLambda a b = 4 / (a - b) := rfl

/-- Strict positivity of `elGlobalLambda a b` when `b < a`. -/
theorem elGlobalLambda_pos {a b : ℝ} (hab : b < a) : 0 < elGlobalLambda a b := by
  rw [elGlobalLambda_def]; exact div_pos (by norm_num) (by linarith)

@[simp, grind =]
theorem two_div_elGlobalLambda {a b : ℝ} (hab : b < a) :
    2 / elGlobalLambda a b = (a - b) / 2 := by
  rw [elGlobalLambda_def]; have hsub : a - b ≠ 0 := by linarith
  field_simp; ring

@[grind =]
theorem one_div_elGlobalLambda {a b : ℝ} (hab : b < a) :
    1 / elGlobalLambda a b = (a - b) / 4 := by
  rw [elGlobalLambda_def]; have hsub : a - b ≠ 0 := by linarith
  field_simp

@[simp, grind =]
theorem inv_elGlobalLambda {a b : ℝ} (hab : b < a) :
    (elGlobalLambda a b)⁻¹ = (a - b) / 4 := by
  rw [← one_div, one_div_elGlobalLambda hab]

/-- Every Type IV troubled cell at any threshold `θ` strictly satisfies $u_j + \theta < u_{j-1}$
and $u_{j-1} < u_{j+1}$. -/
theorem isTroubledTypeIVWith_strict_order {u : ℤ → ℝ} {θ : ℝ} {j : ℤ}
    (h : IsTroubledTypeIVWith u θ j) :
    u j + θ < u (j - 1) ∧ u (j - 1) < u (j + 1) := by
  obtain ⟨hn1, hn2, hjump⟩ := h
  rw [isTroubledTypeIWith_iff] at hn1
  rw [isTroubledTypeIIWith_iff, isTroubledTypeIWith_iff] at hn2
  refine ⟨hjump, ?_⟩
  by_contra hle; push Not at hle
  have hj1 : u (j + 1) < u j := by
    by_contra hge; push Not at hge; exact hn2 ⟨hn1, hjump, hle, hge⟩
  linarith

/-- Erratum disproof for the Type IV predecessor assertion in influence-region Case 1: with
`b = -2`, `a = 2`, and global ratio `lam = elGlobalLambda a b`, there exists a profile `u` bounded
in `[b, a]` such that cell `3` is selected as an effective troubled cell in
`effectiveTroubledCells u lam 1 4` and has Type IV, yet cell `2 = 3 - 1` is of Type III rather than
Type V (`¬ IsTroubledTypeV u lam 2`). -/
theorem exists_effectiveTroubled_typeIV_pred_not_typeV :
    ∃ (a b : ℝ) (u : ℤ → ℝ),
      b < a ∧ (∀ i : ℤ, b ≤ u i ∧ u i ≤ a) ∧
      3 ∈ effectiveTroubledCells u (elGlobalLambda a b) 1 4 ∧
      IsTroubledTypeIV u (elGlobalLambda a b) 3 ∧
      IsTroubledTypeIII u (elGlobalLambda a b) 2 ∧
      ¬ IsTroubledTypeV u (elGlobalLambda a b) 2 := by
  let u : ℤ → ℝ := fun i ↦
    if i = 0 then 2 else if i = 1 then -(1 / 2) else if i = 2 then 1 / 2
    else if i = 3 then -2 else if i = 4 then 2 else 0
  refine ⟨2, -2, u, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases h0 : i = 0; · simp [u, h0]
    by_cases h1 : i = 1; · simp [u, h1]; norm_num
    by_cases h2 : i = 2; · simp [u, h2]; norm_num
    by_cases h3 : i = 3; · simp [u, h3]
    by_cases h4 : i = 4; · simp [u, h4]
    simp [u, h0, h1, h2, h3, h4]
  · have hlam : 2 / elGlobalLambda 2 (-2) = 2 := by
      rw [two_div_elGlobalLambda (by norm_num)]; norm_num
    rw [effectiveTroubledCells_def, hlam]
    have ht1 : IsTroubledCellWith u 2 1 := by rw [isTroubledCellWith_iff_jump]; norm_num [u]
    have ht3 : IsTroubledCellWith u 2 3 := by rw [isTroubledCellWith_iff_jump]; norm_num [u]
    have hs1 : effectiveTroubledCellsWith u 2 1 4 = 1 :: effectiveTroubledCellsWith u 2 (1 + 2) 2 :=
      effectiveTroubledCellsWith_add_two_of_pos ht1 2
    have hs2 : effectiveTroubledCellsWith u 2 3 2 = 3 :: effectiveTroubledCellsWith u 2 (3 + 2) 0 :=
      effectiveTroubledCellsWith_add_two_of_pos ht3 0
    rw [hs1, show (1 : ℤ) + 2 = 3 by norm_num, hs2]
    exact List.mem_cons_of_mem 1 List.mem_cons_self
  · rw [isTroubledTypeIV_iff, two_div_elGlobalLambda (by norm_num), isTroubledTypeIVWith_iff,
      isTroubledTypeIWith_iff, isTroubledTypeIIWith_iff]
    norm_num [u]
  · rw [isTroubledTypeIII_iff, two_div_elGlobalLambda (by norm_num), isTroubledTypeIIIWith_iff,
      isTroubledTypeIWith_iff]
    norm_num [u]
  · rw [isTroubledTypeV_iff, two_div_elGlobalLambda (by norm_num), isTroubledTypeVWith_iff,
      isTroubledTypeIIIWith_iff, isTroubledTypeIWith_iff]
    norm_num [u]

/-- Second erratum witness showing that for positive `lam` (`lam = 1`, `[-3, 3]`), an effective
troubled cell `3 ∈ effectiveTroubledCells u 1 1 4` of Type IV can also have predecessor `2` of
Type I (`IsTroubledTypeI u 1 2` and `¬ IsTroubledTypeV u 1 2`). -/
theorem exists_effectiveTroubled_typeIV_pred_typeI :
    ∃ u : ℤ → ℝ,
      (∀ i : ℤ, (-3 : ℝ) ≤ u i ∧ u i ≤ 3) ∧
      3 ∈ effectiveTroubledCells u 1 1 4 ∧
      IsTroubledTypeIV u 1 3 ∧ IsTroubledTypeI u 1 2 ∧ ¬ IsTroubledTypeV u 1 2 := by
  let u : ℤ → ℝ := fun i ↦
    if i = 0 then 3 else if i = 1 then 1 / 2 else if i = 2 then 1 / 2
    else if i = 3 then -2 else if i = 4 then 2 else 0
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases h0 : i = 0; · simp [u, h0]
    by_cases h1 : i = 1; · simp [u, h1]; norm_num
    by_cases h2 : i = 2; · simp [u, h2]; norm_num
    by_cases h3 : i = 3; · simp [u, h3]; norm_num
    by_cases h4 : i = 4; · simp [u, h4]; norm_num
    simp [u, h0, h1, h2, h3, h4]
  · rw [effectiveTroubledCells_def, show (2 : ℝ) / 1 = 2 by norm_num]
    have ht1 : IsTroubledCellWith u 2 1 := by rw [isTroubledCellWith_iff_jump]; norm_num [u]
    have ht3 : IsTroubledCellWith u 2 3 := by rw [isTroubledCellWith_iff_jump]; norm_num [u]
    have hs1 : effectiveTroubledCellsWith u 2 1 4 = 1 :: effectiveTroubledCellsWith u 2 (1 + 2) 2 :=
      effectiveTroubledCellsWith_add_two_of_pos ht1 2
    have hs2 : effectiveTroubledCellsWith u 2 3 2 = 3 :: effectiveTroubledCellsWith u 2 (3 + 2) 0 :=
      effectiveTroubledCellsWith_add_two_of_pos ht3 0
    rw [hs1, show (1 : ℤ) + 2 = 3 by norm_num, hs2]
    exact List.mem_cons_of_mem 1 List.mem_cons_self
  · rw [isTroubledTypeIV_iff, isTroubledTypeIVWith_iff, isTroubledTypeIWith_iff,
      isTroubledTypeIIWith_iff]
    norm_num [u]
  · rw [isTroubledTypeI_iff, isTroubledTypeIWith_iff]; norm_num [u]
  · rw [isTroubledTypeV_iff, isTroubledTypeVWith_iff, isTroubledTypeIWith_iff]; norm_num [u]

/-- Repaired predecessor trichotomy at threshold `θ`: whenever cell `j` is of Type IV, cell
`j - 1` is troubled and falls into Type I, Type III, or Type V. -/
theorem isTroubledTypeIVWith_pred_trichotomy {u : ℤ → ℝ} {θ : ℝ} {j : ℤ}
    (h : IsTroubledTypeIVWith u θ j) :
    IsTroubledTypeIWith u θ (j - 1) ∨ IsTroubledTypeIIIWith u θ (j - 1) ∨
      IsTroubledTypeVWith u θ (j - 1) := by
  have hjump : u (j - 1) > u ((j - 1) + 1) + θ := by
    rw [show (j - 1) + 1 = j by ring]; exact h.2.2
  by_cases h1 : IsTroubledTypeIWith u θ (j - 1)
  · exact Or.inl h1
  · by_cases h3 : IsTroubledTypeIIIWith u θ (j - 1)
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr ⟨h1, h3, hjump⟩)

/-- Repaired first-order predecessor trichotomy: if cell `j` is of Type IV for `lam`, then cell
`j - 1` is of Type I, Type III, or Type V for `lam`. -/
theorem isTroubledTypeIV_pred_trichotomy {u : ℤ → ℝ} {lam : ℝ} {j : ℤ}
    (h : IsTroubledTypeIV u lam j) :
    IsTroubledTypeI u lam (j - 1) ∨ IsTroubledTypeIII u lam (j - 1) ∨
      IsTroubledTypeV u lam (j - 1) :=
  isTroubledTypeIVWith_pred_trichotomy h

/-- Sharp characterization of when a Type IV cell `j` has a Type V predecessor `j - 1` at
nonnegative threshold `0 ≤ θ`: this holds if and only if $u_{j-2} < u_j$. -/
theorem isTroubledTypeIVWith_pred_typeV_iff {u : ℤ → ℝ} {θ : ℝ} (hθ : 0 ≤ θ) {j : ℤ}
    (h : IsTroubledTypeIVWith u θ j) :
    IsTroubledTypeVWith u θ (j - 1) ↔ u (j - 2) < u j := by
  have hprev : j - 1 - 1 = j - 2 := by ring
  have hnext : j - 1 + 1 = j := by ring
  have hjump : u (j - 1) > u j + θ := h.2.2
  constructor
  · rintro ⟨hn1, hn3, _⟩
    rw [isTroubledTypeIWith_iff, hprev, hnext] at hn1
    rw [isTroubledTypeIIIWith_iff, isTroubledTypeIWith_iff, hprev, hnext] at hn3
    by_contra hge; push Not at hge
    exact hn3 ⟨by linarith, hjump, by linarith, hge⟩
  · intro hlt
    rw [isTroubledTypeVWith_iff, isTroubledTypeIWith_iff, isTroubledTypeIIIWith_iff,
      isTroubledTypeIWith_iff, hprev, hnext]
    exact ⟨by linarith, fun h3 ↦ by linarith [h3.2.2.2], hjump⟩

/-- Sharp first-order repaired theorem for influence-region Case 1: for `0 < lam` and a Type IV
cell `j`, cell `j - 1` is of Type V if and only if $u_{j-2} < u_j$. -/
theorem isTroubledTypeIV_pred_typeV_iff {u : ℤ → ℝ} {lam : ℝ} (hlam : 0 < lam) {j : ℤ}
    (h : IsTroubledTypeIV u lam j) :
    IsTroubledTypeV u lam (j - 1) ↔ u (j - 2) < u j :=
  isTroubledTypeIVWith_pred_typeV_iff (by positivity) h

/-- Case 2 influence-region condition at `j` with initial-data bounds `[b, a]`:
$u_{j-1} + u_j + u_{j+1} > (7a + 5b) / 4$ and either $u_{j+2} < (a + 3b) / 4$ or
$u_{j+2} + u_{j+3} < (a + 3b) / 2$. -/
def IsInfluenceCase2 (u : ℤ → ℝ) (a b : ℝ) (j : ℤ) : Prop :=
  u (j - 1) + u j + u (j + 1) > (7 * a + 5 * b) / 4 ∧
    (u (j + 2) < (a + 3 * b) / 4 ∨ u (j + 2) + u (j + 3) < (a + 3 * b) / 2)

theorem isInfluenceCase2_def (u : ℤ → ℝ) (a b : ℝ) (j : ℤ) :
    IsInfluenceCase2 u a b j = (u (j - 1) + u j + u (j + 1) > (7 * a + 5 * b) / 4 ∧
      (u (j + 2) < (a + 3 * b) / 4 ∨ u (j + 2) + u (j + 3) < (a + 3 * b) / 2)) := rfl

@[simp, grind =]
theorem isInfluenceCase2_iff (u : ℤ → ℝ) (a b : ℝ) (j : ℤ) :
    IsInfluenceCase2 u a b j ↔ u (j - 1) + u j + u (j + 1) > (7 * a + 5 * b) / 4 ∧
      (u (j + 2) < (a + 3 * b) / 4 ∨ u (j + 2) + u (j + 3) < (a + 3 * b) / 2) := Iff.rfl

/-- Case 3 influence-region condition at `j` with initial-data bounds `[b, a]`:
$u_{j-1} + u_j + u_{j+1} > (5a + 7b) / 4$ and either $u_{j-2} > (3a + b) / 4$ or
$u_{j-3} + u_{j-2} > (3a + b) / 2$. -/
def IsInfluenceCase3 (u : ℤ → ℝ) (a b : ℝ) (j : ℤ) : Prop :=
  u (j - 1) + u j + u (j + 1) > (5 * a + 7 * b) / 4 ∧
    (u (j - 2) > (3 * a + b) / 4 ∨ u (j - 3) + u (j - 2) > (3 * a + b) / 2)

theorem isInfluenceCase3_def (u : ℤ → ℝ) (a b : ℝ) (j : ℤ) :
    IsInfluenceCase3 u a b j = (u (j - 1) + u j + u (j + 1) > (5 * a + 7 * b) / 4 ∧
      (u (j - 2) > (3 * a + b) / 4 ∨ u (j - 3) + u (j - 2) > (3 * a + b) / 2)) := rfl

@[simp, grind =]
theorem isInfluenceCase3_iff (u : ℤ → ℝ) (a b : ℝ) (j : ℤ) :
    IsInfluenceCase3 u a b j ↔ u (j - 1) + u j + u (j + 1) > (5 * a + 7 * b) / 4 ∧
      (u (j - 2) > (3 * a + b) / 4 ∨ u (j - 3) + u (j - 2) > (3 * a + b) / 2) := Iff.rfl

/-- Left endpoint of the four-case influence region around effective troubled cell `j`: equal to
`j - 3` in Case 3 and `j - 2` in Cases 1, 2, and 4. -/
noncomputable def influenceLeftWith (u : ℤ → ℝ) (θ a b : ℝ) (j : ℤ) : ℤ := by
  classical
  exact if IsTroubledTypeIVWith u θ j then j - 2
    else if IsInfluenceCase2 u a b j then j - 2
    else if IsInfluenceCase3 u a b j then j - 3 else j - 2

theorem influenceLeftWith_def (u : ℤ → ℝ) (θ a b : ℝ) (j : ℤ) :
    influenceLeftWith u θ a b j = by
      classical
      exact if IsTroubledTypeIVWith u θ j then j - 2
        else if IsInfluenceCase2 u a b j then j - 2
        else if IsInfluenceCase3 u a b j then j - 3 else j - 2 := rfl

@[grind =]
theorem influenceLeftWith_of_typeIV {u : ℤ → ℝ} {θ a b : ℝ} {j : ℤ}
    (h : IsTroubledTypeIVWith u θ j) : influenceLeftWith u θ a b j = j - 2 := by
  rw [influenceLeftWith_def]; simp only [h, ↓reduceIte]

/-- Right endpoint of the four-case influence region around effective troubled cell `j`: equal to
`j + 1` in Case 1, `j + 3` in Case 2, and `j + 2` in Cases 3 and 4. -/
noncomputable def influenceRightWith (u : ℤ → ℝ) (θ a b : ℝ) (j : ℤ) : ℤ := by
  classical
  exact if IsTroubledTypeIVWith u θ j then j + 1
    else if IsInfluenceCase2 u a b j then j + 3
    else if IsInfluenceCase3 u a b j then j + 2 else j + 2

theorem influenceRightWith_def (u : ℤ → ℝ) (θ a b : ℝ) (j : ℤ) :
    influenceRightWith u θ a b j = by
      classical
      exact if IsTroubledTypeIVWith u θ j then j + 1
        else if IsInfluenceCase2 u a b j then j + 3
        else if IsInfluenceCase3 u a b j then j + 2 else j + 2 := rfl

@[grind =]
theorem influenceRightWith_of_typeIV {u : ℤ → ℝ} {θ a b : ℝ} {j : ℤ}
    (h : IsTroubledTypeIVWith u θ j) : influenceRightWith u θ a b j = j + 1 := by
  rw [influenceRightWith_def]; simp only [h, ↓reduceIte]

/-- Influence region `Finset.Icc (influenceLeftWith u θ a b j) (influenceRightWith u θ a b j)`
associated with effective troubled cell `j`. -/
noncomputable def influenceRegionWith (u : ℤ → ℝ) (θ a b : ℝ) (j : ℤ) : Finset ℤ :=
  Finset.Icc (influenceLeftWith u θ a b j) (influenceRightWith u θ a b j)

theorem influenceRegionWith_def (u : ℤ → ℝ) (θ a b : ℝ) (j : ℤ) :
    influenceRegionWith u θ a b j =
      Finset.Icc (influenceLeftWith u θ a b j) (influenceRightWith u θ a b j) := rfl

@[simp, grind =]
theorem mem_influenceRegionWith_iff (u : ℤ → ℝ) (θ a b : ℝ) (j i : ℤ) :
    i ∈ influenceRegionWith u θ a b j ↔
      influenceLeftWith u θ a b j ≤ i ∧ i ≤ influenceRightWith u θ a b j := by
  rw [influenceRegionWith_def, Finset.mem_Icc]

/-- Endpoint bounds `j - 3 ≤ influenceLeftWith ≤ j - 2` and `j + 1 ≤ influenceRightWith ≤ j + 3`,
together with span bounds `3 ≤ right - left ≤ 5` across all four cases. -/
theorem influenceEndpoints_bounds (u : ℤ → ℝ) (θ a b : ℝ) (j : ℤ) :
    (j - 3 ≤ influenceLeftWith u θ a b j ∧ influenceLeftWith u θ a b j ≤ j - 2) ∧
      (j + 1 ≤ influenceRightWith u θ a b j ∧ influenceRightWith u θ a b j ≤ j + 3) ∧
      (3 ≤ influenceRightWith u θ a b j - influenceLeftWith u θ a b j ∧
        influenceRightWith u θ a b j - influenceLeftWith u θ a b j ≤ 5) := by
  rw [influenceLeftWith_def, influenceRightWith_def]
  by_cases h1 : IsTroubledTypeIVWith u θ j
  · simp only [h1, ↓reduceIte]; omega
  · by_cases h2 : IsInfluenceCase2 u a b j
    · simp only [h1, h2, ↓reduceIte]; omega
    · by_cases h3 : IsInfluenceCase3 u a b j <;> simp only [h1, h2, h3, ↓reduceIte] <;> omega

/-- Every influence region unconditionally contains the four-cell core interval `[j - 2, j + 1]`. -/
theorem core_subset_influenceRegionWith (u : ℤ → ℝ) (θ a b : ℝ) (j : ℤ) :
    Finset.Icc (j - 2) (j + 1) ⊆ influenceRegionWith u θ a b j := by
  obtain ⟨⟨_, hL⟩, ⟨hR, _⟩, _⟩ := influenceEndpoints_bounds u θ a b j
  intro i hi; rw [Finset.mem_Icc] at hi; rw [mem_influenceRegionWith_iff]; omega

/-- Every influence region is contained in the seven-cell stencil `[j - 3, j + 3]`. -/
theorem influenceRegionWith_subset_window (u : ℤ → ℝ) (θ a b : ℝ) (j : ℤ) :
    influenceRegionWith u θ a b j ⊆ Finset.Icc (j - 3) (j + 3) := by
  obtain ⟨⟨hL, _⟩, ⟨_, hR⟩, _⟩ := influenceEndpoints_bounds u θ a b j
  intro i hi; rw [mem_influenceRegionWith_iff] at hi; rw [Finset.mem_Icc]; omega

/-- Every influence region contains between `4` and `6` uniform grid cells inclusive. -/
theorem card_influenceRegionWith_bounds (u : ℤ → ℝ) (θ a b : ℝ) (j : ℤ) :
    4 ≤ (influenceRegionWith u θ a b j).card ∧ (influenceRegionWith u θ a b j).card ≤ 6 := by
  obtain ⟨_, _, hspan⟩ := influenceEndpoints_bounds u θ a b j
  rw [influenceRegionWith_def, Int.card_Icc]; omega

/-- Two distinct effective troubled cells `j₁` and `j₂` are isolated when their influence regions
are disjoint. -/
def AreIsolatedEffectiveCells (u : ℤ → ℝ) (θ a b : ℝ) (j₁ j₂ : ℤ) : Prop :=
  j₁ ≠ j₂ ∧ Disjoint (influenceRegionWith u θ a b j₁) (influenceRegionWith u θ a b j₂)

theorem areIsolatedEffectiveCells_def (u : ℤ → ℝ) (θ a b : ℝ) (j₁ j₂ : ℤ) :
    AreIsolatedEffectiveCells u θ a b j₁ j₂ =
      (j₁ ≠ j₂ ∧ Disjoint (influenceRegionWith u θ a b j₁) (influenceRegionWith u θ a b j₂)) := rfl

@[simp, grind =]
theorem areIsolatedEffectiveCells_iff (u : ℤ → ℝ) (θ a b : ℝ) (j₁ j₂ : ℤ) :
    AreIsolatedEffectiveCells u θ a b j₁ j₂ ↔
      j₁ ≠ j₂ ∧ Disjoint (influenceRegionWith u θ a b j₁) (influenceRegionWith u θ a b j₂) :=
  Iff.rfl

/-- Symmetry of `AreIsolatedEffectiveCells`. -/
theorem AreIsolatedEffectiveCells.symm {u : ℤ → ℝ} {θ a b : ℝ} {j₁ j₂ : ℤ}
    (h : AreIsolatedEffectiveCells u θ a b j₁ j₂) : AreIsolatedEffectiveCells u θ a b j₂ j₁ :=
  ⟨h.1.symm, h.2.symm⟩

/-- Isolated effective troubled cells are separated by at least `4` grid indices because each
influence region contains `[j - 2, j + 1]`. -/
theorem four_le_abs_sub_of_areIsolatedEffectiveCells {u : ℤ → ℝ} {θ a b : ℝ} {j₁ j₂ : ℤ}
    (h : AreIsolatedEffectiveCells u θ a b j₁ j₂) : 4 ≤ |j₁ - j₂| := by
  by_contra hlt; push Not at hlt
  have habs := abs_lt.mp hlt
  have hdisj := Finset.disjoint_left.mp h.2
  by_cases hle : j₁ ≤ j₂
  · exact hdisj
      (core_subset_influenceRegionWith u θ a b j₁ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
      (core_subset_influenceRegionWith u θ a b j₂ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  · exact hdisj
      (core_subset_influenceRegionWith u θ a b j₁ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      (core_subset_influenceRegionWith u θ a b j₂ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))

end EffectiveAndInfluence

end Papers.arxiv_2405_09835
