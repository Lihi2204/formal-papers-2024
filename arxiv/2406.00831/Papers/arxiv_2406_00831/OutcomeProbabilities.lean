module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Percolation games on rooted, edge-weighted random trees",
   arXiv:2406.00831, https://arxiv.org/abs/2406.00831v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00831.TreeMeasureBase
public import Papers.arxiv_2406_00831.GameMeasurability
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Outcome Probabilities, Monotone Convergence, and Offspring PGF Properties

This module defines the root outcome probabilities $w_{i,j}$, $\ell_{i,j}$, $d_{i,j}$
(`\eqref{win_probab_defn}`) and their finite-horizon approximations $w_{i,j}^{(n)}$,
$\ell_{i,j}^{(n)}$, $d_{i,j}^{(n)}$, establishes partition identities, boundary values,
monotone capital/horizon bounds, convergence `\eqref{eq:limits}` as $n \to \infty$, and
analytic/order properties of the offspring probability generating function $G$ on $[0, 1]$
(`\eqref{pgf}`).

## Main declarations

- `Papers.arxiv_2406_00831.winProb`, `Papers.arxiv_2406_00831.lossProb`,
  `Papers.arxiv_2406_00831.drawProb`
- `Papers.arxiv_2406_00831.winFinProb`, `Papers.arxiv_2406_00831.lossFinProb`,
  `Papers.arxiv_2406_00831.drawFinProb`
- `Papers.arxiv_2406_00831.tendsto_winFinProb_winProb`,
  `Papers.arxiv_2406_00831.tendsto_lossFinProb_lossProb`,
  `Papers.arxiv_2406_00831.tendsto_drawFinProb_drawProb`: convergence `\eqref{eq:limits}`.
- `Papers.arxiv_2406_00831.monotoneOn_pgf_Icc`,
  `Papers.arxiv_2406_00831.continuousOn_pgf_Icc`, `Papers.arxiv_2406_00831.mapsTo_pgf_Icc`,
  `Papers.arxiv_2406_00831.strictMonoOn_pgf_Icc_iff`: properties of `pgf id χ` on $[0, 1]$.

## Source correspondence

- `arXiv:2406.00831v1` §3.2 (`\eqref{pgf}`): `monotoneOn_pgf_Icc`, `continuousOn_pgf_Icc`,
  `strictMonoOn_pgf_Icc_iff`.
- `arXiv:2406.00831v1` §6.1 (`\eqref{win_probab_defn}`, `\eqref{eq:limits}`): `winProb`,
  `lossProb`, `drawProb`, `winFinProb`, `lossFinProb`, `drawFinProb`,
  `tendsto_winFinProb_winProb`, `tendsto_lossFinProb_lossProb`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2406_00831

/-! ### 1. Root outcome probabilities and basic identities -/

section OutcomeProbabilities

/-- Probability $w_{i,j}$ that $P_1$ wins $\mathcal{G}(i,j,\kappa,T)[\phi]$ from the root. -/
def winProb (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ i j : ℕ) : ℝ :=
  (gwEdgeWeightedMeasure χ pm1 p0 p1).real {t : GameTree | [] ∈ winSet t κ i j}

/-- Probability $\ell_{i,j}$ that $P_1$ loses $\mathcal{G}(i,j,\kappa,T)[\phi]$ from the root.
-/
def lossProb (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ i j : ℕ) : ℝ :=
  (gwEdgeWeightedMeasure χ pm1 p0 p1).real {t : GameTree | [] ∈ lossSet t κ i j}

/-- Probability $d_{i,j}$ that $\mathcal{G}(i,j,\kappa,T)[\phi]$ results in a draw. -/
def drawProb (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ i j : ℕ) : ℝ :=
  (gwEdgeWeightedMeasure χ pm1 p0 p1).real {t : GameTree | [] ∈ drawSet t κ i j}

/-- Finite-horizon winning probability $w^{(n)}_{i,j}$. -/
def winFinProb (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ n i j : ℕ) : ℝ :=
  (gwEdgeWeightedMeasure χ pm1 p0 p1).real {t : GameTree | [] ∈ winFinSet t κ n i j}

/-- Finite-horizon losing probability $\ell^{(n)}_{i,j}$. -/
def lossFinProb (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ n i j : ℕ) : ℝ :=
  (gwEdgeWeightedMeasure χ pm1 p0 p1).real {t : GameTree | [] ∈ lossFinSet t κ n i j}

/-- Finite-horizon drawing probability $d^{(n)}_{i,j}$. -/
def drawFinProb (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ n i j : ℕ) : ℝ :=
  (gwEdgeWeightedMeasure χ pm1 p0 p1).real {t : GameTree | [] ∈ drawFinSet t κ n i j}

/-- Definitional unfolding of `winProb`. -/
theorem winProb_def (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ i j : ℕ) :
    winProb χ pm1 p0 p1 κ i j =
      (gwEdgeWeightedMeasure χ pm1 p0 p1).real {t : GameTree | [] ∈ winSet t κ i j} := rfl

/-- Definitional unfolding of `lossProb`. -/
theorem lossProb_def (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ i j : ℕ) :
    lossProb χ pm1 p0 p1 κ i j =
      (gwEdgeWeightedMeasure χ pm1 p0 p1).real {t : GameTree | [] ∈ lossSet t κ i j} := rfl

/-- Definitional unfolding of `drawProb`. -/
theorem drawProb_def (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ i j : ℕ) :
    drawProb χ pm1 p0 p1 κ i j =
      (gwEdgeWeightedMeasure χ pm1 p0 p1).real {t : GameTree | [] ∈ drawSet t κ i j} := rfl

/-- Definitional unfolding of `winFinProb`. -/
theorem winFinProb_def (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ n i j : ℕ) :
    winFinProb χ pm1 p0 p1 κ n i j =
      (gwEdgeWeightedMeasure χ pm1 p0 p1).real {t : GameTree | [] ∈ winFinSet t κ n i j} := rfl

/-- Definitional unfolding of `lossFinProb`. -/
theorem lossFinProb_def (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ n i j : ℕ) :
    lossFinProb χ pm1 p0 p1 κ n i j =
      (gwEdgeWeightedMeasure χ pm1 p0 p1).real {t : GameTree | [] ∈ lossFinSet t κ n i j} := rfl

/-- Definitional unfolding of `drawFinProb`. -/
theorem drawFinProb_def (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ n i j : ℕ) :
    drawFinProb χ pm1 p0 p1 κ n i j =
      (gwEdgeWeightedMeasure χ pm1 p0 p1).real {t : GameTree | [] ∈ drawFinSet t κ n i j} := rfl

section Nonnegativity

variable (χ : Measure ℕ) (pm1 p0 p1 : ℝ)

theorem winProb_nonneg (κ i j : ℕ) : 0 ≤ winProb χ pm1 p0 p1 κ i j := measureReal_nonneg
theorem lossProb_nonneg (κ i j : ℕ) : 0 ≤ lossProb χ pm1 p0 p1 κ i j := measureReal_nonneg
theorem drawProb_nonneg (κ i j : ℕ) : 0 ≤ drawProb χ pm1 p0 p1 κ i j := measureReal_nonneg
theorem winFinProb_nonneg (κ n i j : ℕ) : 0 ≤ winFinProb χ pm1 p0 p1 κ n i j := measureReal_nonneg
theorem lossFinProb_nonneg (κ n i j : ℕ) : 0 ≤ lossFinProb χ pm1 p0 p1 κ n i j :=
  measureReal_nonneg
theorem drawFinProb_nonneg (κ n i j : ℕ) : 0 ≤ drawFinProb χ pm1 p0 p1 κ n i j :=
  measureReal_nonneg

end Nonnegativity

section BasicProbIdentities

variable (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 p1 : ℝ}
  (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)

include hpm1 hp0 hp1 hsum

theorem winProb_le_one (κ i j : ℕ) : winProb χ pm1 p0 p1 κ i j ≤ 1 := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  exact measureReal_le_one

theorem lossProb_le_one (κ i j : ℕ) : lossProb χ pm1 p0 p1 κ i j ≤ 1 := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  exact measureReal_le_one

theorem drawProb_le_one (κ i j : ℕ) : drawProb χ pm1 p0 p1 κ i j ≤ 1 := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  exact measureReal_le_one

theorem winFinProb_le_one (κ n i j : ℕ) : winFinProb χ pm1 p0 p1 κ n i j ≤ 1 := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  exact measureReal_le_one

theorem lossFinProb_le_one (κ n i j : ℕ) : lossFinProb χ pm1 p0 p1 κ n i j ≤ 1 := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  exact measureReal_le_one

theorem drawFinProb_le_one (κ n i j : ℕ) : drawFinProb χ pm1 p0 p1 κ n i j ≤ 1 := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  exact measureReal_le_one

/-- `w_{i,j} + ℓ_{i,j} + d_{i,j} = 1`. -/
theorem winProb_add_lossProb_add_drawProb_eq_one (κ i j : ℕ) :
    winProb χ pm1 p0 p1 κ i j + lossProb χ pm1 p0 p1 κ i j + drawProb χ pm1 p0 p1 κ i j = 1 := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  have h12 : Disjoint {t : GameTree | [] ∈ winSet t κ i j}
      {t : GameTree | [] ∈ lossSet t κ i j} :=
    Set.disjoint_left.mpr fun t hw hl ↦ Set.disjoint_left.mp (disjoint_winSet_lossSet t κ i j) hw hl
  have h123 : Disjoint ({t : GameTree | [] ∈ winSet t κ i j} ∪
      {t : GameTree | [] ∈ lossSet t κ i j}) {t : GameTree | [] ∈ drawSet t κ i j} :=
    Set.disjoint_left.mpr fun t hwl hd ↦ by
      rcases hwl with hw | hl
      · exact Set.disjoint_left.mp (disjoint_winSet_drawSet t κ i j) hw hd
      · exact Set.disjoint_left.mp (disjoint_lossSet_drawSet t κ i j) hl hd
  have huniv : {t : GameTree | [] ∈ winSet t κ i j} ∪ {t : GameTree | [] ∈ lossSet t κ i j} ∪
      {t : GameTree | [] ∈ drawSet t κ i j} = Set.univ := by
    ext t; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hnil := ProbabilityTheory.nil_mem_ulamHarrisAliveSet t.1
    rw [← winSet_union_lossSet_union_drawSet t κ i j] at hnil
    simpa [Set.mem_union] using hnil
  rw [winProb_def, lossProb_def, drawProb_def,
    ← measureReal_union h12 (measurableSet_root_lossSet κ i j),
    ← measureReal_union h123 (measurableSet_root_drawSet κ i j), huniv, probReal_univ]

/-- `w^{(n)}_{i,j} + ℓ^{(n)}_{i,j} + d^{(n)}_{i,j} = 1`. -/
theorem winFinProb_add_lossFinProb_add_drawFinProb_eq_one (κ n i j : ℕ) :
    winFinProb χ pm1 p0 p1 κ n i j + lossFinProb χ pm1 p0 p1 κ n i j +
      drawFinProb χ pm1 p0 p1 κ n i j = 1 := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  have h12 : Disjoint {t : GameTree | [] ∈ winFinSet t κ n i j}
      {t : GameTree | [] ∈ lossFinSet t κ n i j} :=
    Set.disjoint_left.mpr fun t hw hl ↦
      Set.disjoint_left.mp (disjoint_winFinSet_lossFinSet t κ n i j) hw hl
  have h123 : Disjoint ({t : GameTree | [] ∈ winFinSet t κ n i j} ∪
      {t : GameTree | [] ∈ lossFinSet t κ n i j}) {t : GameTree | [] ∈ drawFinSet t κ n i j} :=
    Set.disjoint_left.mpr fun t hwl hd ↦ by
      rcases hwl with hw | hl
      · exact Set.disjoint_left.mp (disjoint_winFinSet_drawFinSet t κ n i j) hw hd
      · exact Set.disjoint_left.mp (disjoint_lossFinSet_drawFinSet t κ n i j) hl hd
  have huniv : {t : GameTree | [] ∈ winFinSet t κ n i j} ∪
      {t : GameTree | [] ∈ lossFinSet t κ n i j} ∪
      {t : GameTree | [] ∈ drawFinSet t κ n i j} = Set.univ := by
    ext t; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hnil := ProbabilityTheory.nil_mem_ulamHarrisAliveSet t.1
    rw [← winFinSet_union_lossFinSet_union_drawFinSet t κ n i j] at hnil
    simpa [Set.mem_union] using hnil
  rw [winFinProb_def, lossFinProb_def, drawFinProb_def,
    ← measureReal_union h12 (measurableSet_root_lossFinSet κ n i j),
    ← measureReal_union h123 (measurableSet_root_drawFinSet κ n i j), huniv, probReal_univ]

theorem drawProb_eq_one_sub (κ i j : ℕ) :
    drawProb χ pm1 p0 p1 κ i j =
      1 - winProb χ pm1 p0 p1 κ i j - lossProb χ pm1 p0 p1 κ i j := by
  linarith [winProb_add_lossProb_add_drawProb_eq_one χ hpm1 hp0 hp1 hsum κ i j]

theorem drawFinProb_eq_one_sub (κ n i j : ℕ) :
    drawFinProb χ pm1 p0 p1 κ n i j =
      1 - winFinProb χ pm1 p0 p1 κ n i j - lossFinProb χ pm1 p0 p1 κ n i j := by
  linarith [winFinProb_add_lossFinProb_add_drawFinProb_eq_one χ hpm1 hp0 hp1 hsum κ n i j]

theorem winProb_add_lossProb_le_one (κ i j : ℕ) :
    winProb χ pm1 p0 p1 κ i j + lossProb χ pm1 p0 p1 κ i j ≤ 1 := by
  linarith [winProb_add_lossProb_add_drawProb_eq_one χ hpm1 hp0 hp1 hsum κ i j,
    drawProb_nonneg χ pm1 p0 p1 κ i j]

theorem drawProb_eq_zero_iff (κ i j : ℕ) :
    drawProb χ pm1 p0 p1 κ i j = 0 ↔
      lossProb χ pm1 p0 p1 κ i j = 1 - winProb χ pm1 p0 p1 κ i j := by
  rw [drawProb_eq_one_sub χ hpm1 hp0 hp1 hsum]; constructor <;> intro h <;> linarith

/-- Boundary value of `winFinProb` on immediate-win states (`κ ≤ i ∨ j = 0`). -/
theorem winFinProb_of_win_boundary (κ n : ℕ) {i j : ℕ} (h : κ ≤ i ∨ j = 0) :
    winFinProb χ pm1 p0 p1 κ n i j = 1 := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  simp [winFinProb_def, winFinSet_of_win_boundary _ κ n h]

omit [IsProbabilityMeasure χ] hpm1 hp0 hp1 hsum in
/-- Boundary value of `lossFinProb` on immediate-win states (`κ ≤ i ∨ j = 0`). -/
theorem lossFinProb_of_win_boundary (κ n : ℕ) {i j : ℕ} (h : κ ≤ i ∨ j = 0) :
    lossFinProb χ pm1 p0 p1 κ n i j = 0 := by
  simp [lossFinProb_def, lossFinSet_of_win_boundary _ κ n h]

omit [IsProbabilityMeasure χ] hpm1 hp0 hp1 hsum in
/-- Boundary value of `winFinProb` on immediate-loss states (`i = 0 ∨ κ ≤ j`). -/
theorem winFinProb_of_loss_boundary (κ n : ℕ) {i j : ℕ} (h1 : ¬(κ ≤ i ∨ j = 0))
    (h2 : i = 0 ∨ κ ≤ j) : winFinProb χ pm1 p0 p1 κ n i j = 0 := by
  simp [winFinProb_def, winFinSet_of_loss_boundary _ κ n h1 h2]

/-- Boundary value of `lossFinProb` on immediate-loss states (`i = 0 ∨ κ ≤ j`). -/
theorem lossFinProb_of_loss_boundary (κ n : ℕ) {i j : ℕ} (h1 : ¬(κ ≤ i ∨ j = 0))
    (h2 : i = 0 ∨ κ ≤ j) : lossFinProb χ pm1 p0 p1 κ n i j = 1 := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  simp [lossFinProb_def, lossFinSet_of_loss_boundary _ κ n h1 h2]

/-- Boundary value $w_{i,j} = 1$ on immediate-win states (`κ ≤ i ∨ j = 0`). -/
theorem winProb_of_win_boundary (κ : ℕ) {i j : ℕ} (h : κ ≤ i ∨ j = 0) :
    winProb χ pm1 p0 p1 κ i j = 1 := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  have hset : {t : GameTree | [] ∈ winSet t κ i j} = Set.univ := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact winFinSet_subset_winSet t κ 0 i j (by
      rw [winFinSet_of_win_boundary t κ 0 h]
      exact ProbabilityTheory.nil_mem_ulamHarrisAliveSet t.1)
  rw [winProb_def, hset, probReal_univ]

/-- Boundary value $\ell_{i,j} = 0$ on immediate-win states (`κ ≤ i ∨ j = 0`). -/
theorem lossProb_of_win_boundary (κ : ℕ) {i j : ℕ} (h : κ ≤ i ∨ j = 0) :
    lossProb χ pm1 p0 p1 κ i j = 0 := by
  have hlt := winProb_add_lossProb_le_one χ hpm1 hp0 hp1 hsum κ i j
  rw [winProb_of_win_boundary χ hpm1 hp0 hp1 hsum κ h] at hlt
  linarith [lossProb_nonneg χ pm1 p0 p1 κ i j]

/-- Boundary value $w_{i,j} = 0$ on immediate-loss states (`i = 0 ∨ κ ≤ j`). -/
theorem winProb_of_loss_boundary (κ : ℕ) {i j : ℕ} (h1 : ¬(κ ≤ i ∨ j = 0))
    (h2 : i = 0 ∨ κ ≤ j) : winProb χ pm1 p0 p1 κ i j = 0 := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  have hset : {t : GameTree | [] ∈ lossSet t κ i j} = Set.univ := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact lossFinSet_subset_lossSet t κ 0 i j (by
      rw [lossFinSet_of_loss_boundary t κ 0 h1 h2]
      exact ProbabilityTheory.nil_mem_ulamHarrisAliveSet t.1)
  have hl1 : lossProb χ pm1 p0 p1 κ i j = 1 := by rw [lossProb_def, hset, probReal_univ]
  have hlt := winProb_add_lossProb_le_one χ hpm1 hp0 hp1 hsum κ i j
  rw [hl1] at hlt; linarith [winProb_nonneg χ pm1 p0 p1 κ i j]

/-- Boundary value $\ell_{i,j} = 1$ on immediate-loss states (`i = 0 ∨ κ ≤ j`). -/
theorem lossProb_of_loss_boundary (κ : ℕ) {i j : ℕ} (h1 : ¬(κ ≤ i ∨ j = 0))
    (h2 : i = 0 ∨ κ ≤ j) : lossProb χ pm1 p0 p1 κ i j = 1 := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  have hset : {t : GameTree | [] ∈ lossSet t κ i j} = Set.univ := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact lossFinSet_subset_lossSet t κ 0 i j (by
      rw [lossFinSet_of_loss_boundary t κ 0 h1 h2]
      exact ProbabilityTheory.nil_mem_ulamHarrisAliveSet t.1)
  rw [lossProb_def, hset, probReal_univ]

omit [IsProbabilityMeasure χ] hpm1 hp0 hp1 hsum in
theorem winFinProb_zero {κ i j : ℕ} (hi0 : 1 ≤ i) (hiκ : i < κ) (hj0 : 1 ≤ j) (hjκ : j < κ) :
    winFinProb χ pm1 p0 p1 κ 0 i j = 0 := by
  simp [winFinProb_def, winFinSet_zero _ hi0 hiκ hj0 hjκ]

omit [IsProbabilityMeasure χ] hpm1 hp0 hp1 hsum in
theorem lossFinProb_zero {κ i j : ℕ} (hi0 : 1 ≤ i) (hiκ : i < κ) (hj0 : 1 ≤ j) (hjκ : j < κ) :
    lossFinProb χ pm1 p0 p1 κ 0 i j = 0 := by
  simp [lossFinProb_def, lossFinSet_zero _ hi0 hiκ hj0 hjκ]

theorem winFinProb_mono_horizon (κ : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (i j : ℕ) :
    winFinProb χ pm1 p0 p1 κ n₁ i j ≤ winFinProb χ pm1 p0 p1 κ n₂ i j := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  exact measureReal_mono (fun t ht ↦ winFinSet_mono_horizon t κ hn i j ht)

theorem lossFinProb_mono_horizon (κ : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (i j : ℕ) :
    lossFinProb χ pm1 p0 p1 κ n₁ i j ≤ lossFinProb χ pm1 p0 p1 κ n₂ i j := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  exact measureReal_mono (fun t ht ↦ lossFinSet_mono_horizon t κ hn i j ht)

theorem winFinProb_le_winProb (κ n i j : ℕ) :
    winFinProb χ pm1 p0 p1 κ n i j ≤ winProb χ pm1 p0 p1 κ i j := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  exact measureReal_mono (fun t ht ↦ winFinSet_subset_winSet t κ n i j ht)

theorem lossFinProb_le_lossProb (κ n i j : ℕ) :
    lossFinProb χ pm1 p0 p1 κ n i j ≤ lossProb χ pm1 p0 p1 κ i j := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  exact measureReal_mono (fun t ht ↦ lossFinSet_subset_lossSet t κ n i j ht)

theorem drawProb_le_drawFinProb (κ n i j : ℕ) :
    drawProb χ pm1 p0 p1 κ i j ≤ drawFinProb χ pm1 p0 p1 κ n i j := by
  rw [drawProb_eq_one_sub χ hpm1 hp0 hp1 hsum, drawFinProb_eq_one_sub χ hpm1 hp0 hp1 hsum]
  linarith [winFinProb_le_winProb χ hpm1 hp0 hp1 hsum κ n i j,
    lossFinProb_le_lossProb χ hpm1 hp0 hp1 hsum κ n i j]

/-- Monotone convergence `\eqref{eq:limits}` for `winFinProb` → `winProb`. -/
theorem tendsto_winFinProb_winProb (κ i j : ℕ) :
    Tendsto (fun n ↦ winFinProb χ pm1 p0 p1 κ n i j) atTop
      (𝓝 (winProb χ pm1 p0 p1 κ i j)) := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  let P := gwEdgeWeightedMeasure χ pm1 p0 p1
  let s : ℕ → Set GameTree := fun n ↦ {t | [] ∈ winFinSet t κ n i j}
  have hm : Monotone s := fun a b hab t ht ↦ winFinSet_mono_horizon t κ hab i j ht
  have htend : Tendsto (fun n ↦ (P (s n)).toReal) atTop (𝓝 (P (⋃ n, s n)).toReal) :=
    (ENNReal.tendsto_toReal (measure_ne_top P (⋃ n, s n))).comp
      (MeasureTheory.tendsto_measure_iUnion_atTop (μ := P) (s := s) hm)
  have heq : (⋃ n, s n) = {t : GameTree | [] ∈ winSet t κ i j} := by
    ext t; simp [s, winSet_eq_iUnion_winFinSet]
  simpa [P, s, heq, winFinProb_def, winProb_def, Measure.real] using htend

/-- Monotone convergence `\eqref{eq:limits}` for `lossFinProb` → `lossProb`. -/
theorem tendsto_lossFinProb_lossProb (κ i j : ℕ) :
    Tendsto (fun n ↦ lossFinProb χ pm1 p0 p1 κ n i j) atTop
      (𝓝 (lossProb χ pm1 p0 p1 κ i j)) := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  let P := gwEdgeWeightedMeasure χ pm1 p0 p1
  let s : ℕ → Set GameTree := fun n ↦ {t | [] ∈ lossFinSet t κ n i j}
  have hm : Monotone s := fun a b hab t ht ↦ lossFinSet_mono_horizon t κ hab i j ht
  have htend : Tendsto (fun n ↦ (P (s n)).toReal) atTop (𝓝 (P (⋃ n, s n)).toReal) :=
    (ENNReal.tendsto_toReal (measure_ne_top P (⋃ n, s n))).comp
      (MeasureTheory.tendsto_measure_iUnion_atTop (μ := P) (s := s) hm)
  have heq : (⋃ n, s n) = {t : GameTree | [] ∈ lossSet t κ i j} := by
    ext t; simp [s, lossSet_eq_iUnion_lossFinSet]
  simpa [P, s, heq, lossFinProb_def, lossProb_def, Measure.real] using htend

/-- Convergence of `drawFinProb` to `drawProb`. -/
theorem tendsto_drawFinProb_drawProb (κ i j : ℕ) :
    Tendsto (fun n ↦ drawFinProb χ pm1 p0 p1 κ n i j) atTop
      (𝓝 (drawProb χ pm1 p0 p1 κ i j)) := by
  simp_rw [drawFinProb_eq_one_sub χ hpm1 hp0 hp1 hsum, drawProb_eq_one_sub χ hpm1 hp0 hp1 hsum]
  exact (tendsto_const_nhds.sub (tendsto_winFinProb_winProb χ hpm1 hp0 hp1 hsum κ i j)).sub
    (tendsto_lossFinProb_lossProb χ hpm1 hp0 hp1 hsum κ i j)

theorem winProb_mono_left (κ : ℕ) {i₁ i₂ j : ℕ} (hi : i₁ ≤ i₂) :
    winProb χ pm1 p0 p1 κ i₁ j ≤ winProb χ pm1 p0 p1 κ i₂ j := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  exact measureReal_mono (fun t ht ↦ winSet_mono_left t κ hi ht)

theorem winProb_antitone_right (κ : ℕ) {i j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    winProb χ pm1 p0 p1 κ i j₂ ≤ winProb χ pm1 p0 p1 κ i j₁ := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  exact measureReal_mono (fun t ht ↦ winSet_antitone_right t κ hj ht)

theorem lossProb_antitone_left (κ : ℕ) {i₁ i₂ j : ℕ} (hi : i₁ ≤ i₂) :
    lossProb χ pm1 p0 p1 κ i₂ j ≤ lossProb χ pm1 p0 p1 κ i₁ j := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  exact measureReal_mono (fun t ht ↦ lossSet_antitone_left t κ hi ht)

theorem lossProb_mono_right (κ : ℕ) {i j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    lossProb χ pm1 p0 p1 κ i j₁ ≤ lossProb χ pm1 p0 p1 κ i j₂ := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  exact measureReal_mono (fun t ht ↦ lossSet_mono_right t κ hj ht)

end BasicProbIdentities

end OutcomeProbabilities

/-! ### 2. Continuity and strict monotonicity of the offspring PGF -/

section PGFProperties

/-- Monotonicity of `pgf id χ` on `[0, 1]`. -/
theorem monotoneOn_pgf_Icc (χ : Measure ℕ) [IsFiniteMeasure χ] :
    MonotoneOn (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) := by
  intro s₁ hs₁ s₂ hs₂ hle
  have habs₁ : |s₁| ≤ 1 := abs_le.mpr ⟨by linarith [hs₁.1], hs₁.2⟩
  have habs₂ : |s₂| ≤ 1 := abs_le.mpr ⟨by linarith [hs₂.1], hs₂.2⟩
  rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
  exact integral_mono
    (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id habs₁)
    (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id habs₂)
    fun k ↦ pow_le_pow_left₀ hs₁.1 hle k

/-- Continuity of `pgf id χ` on `[-1, 1]`. -/
theorem continuousOn_pgf_Icc (χ : Measure ℕ) [IsFiniteMeasure χ] :
    ContinuousOn (TauCeti.Probability.pgf id χ) (Icc (-1 : ℝ) 1) := by
  have hsum : Summable (fun k : ℕ ↦ χ.real {k}) := by
    simpa using (TauCeti.Probability.hasSum_pgf χ (by norm_num : |(1 : ℝ)| ≤ 1)).summable
  have hunif : TendstoUniformlyOn (fun (s : Finset ℕ) (t : ℝ) ↦ ∑ k ∈ s, χ.real {k} * t ^ k)
      (fun t : ℝ ↦ ∑' k : ℕ, χ.real {k} * t ^ k) atTop (Icc (-1 : ℝ) 1) :=
    tendstoUniformlyOn_tsum hsum fun k t ht ↦ by
      have htabs : |t| ≤ 1 := abs_le.mpr ht
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, norm_pow, Real.norm_eq_abs]
      exact mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ (abs_nonneg t) htabs)
  have hcont : ContinuousOn (fun t : ℝ ↦ ∑' k : ℕ, χ.real {k} * t ^ k) (Icc (-1 : ℝ) 1) :=
    hunif.continuousOn ((Eventually.of_forall fun s : Finset ℕ ↦
      continuousOn_finsetSum s fun k _ ↦ continuousOn_const.mul (continuousOn_pow k)).frequently)
  exact hcont.congr fun t ht ↦ TauCeti.Probability.pgf_eq_tsum χ (abs_le.mpr ht)

/-- For a probability measure `χ`, `pgf id χ` maps `[0, 1]` into `[0, 1]`. -/
theorem mapsTo_pgf_Icc (χ : Measure ℕ) [IsProbabilityMeasure χ] :
    MapsTo (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun x hx ↦
  ⟨le_trans (TauCeti.Probability.pgf_zero χ ▸ measureReal_nonneg)
      (monotoneOn_pgf_Icc χ ⟨le_rfl, zero_le_one⟩ hx hx.1),
    le_trans (monotoneOn_pgf_Icc χ hx ⟨zero_le_one, le_rfl⟩ hx.2) (by simp)⟩

/-- Strict monotonicity of `pgf id χ` on `[0, 1]` holds iff `χ.real {0} < 1`. -/
theorem strictMonoOn_pgf_Icc_iff (χ : Measure ℕ) [IsProbabilityMeasure χ] :
    StrictMonoOn (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) ↔ χ.real {0} < 1 := by
  constructor
  · intro hsm
    have hlt := hsm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
    simpa [TauCeti.Probability.pgf_zero] using hlt
  · intro h0 x hx y hy hxy
    have hcompl : ({0} : Set ℕ)ᶜ = Set.Ici 1 := by ext k; simp; omega
    have hpos_sum : 0 < χ.real (Set.Ici 1) := by
      rw [← hcompl, probReal_compl_eq_one_sub (measurableSet_singleton 0)]; linarith
    obtain ⟨m, hm1, hm_pos⟩ : ∃ m : ℕ, 1 ≤ m ∧ 0 < χ.real {m} := by
      by_contra hall; push Not at hall
      have hzero : χ (Set.Ici 1) = 0 := by
        rw [← Set.biUnion_of_singleton (Set.Ici 1), measure_biUnion_null_iff (Set.to_countable _)]
        intro k hk
        have hle := hall k hk
        have hnonneg : 0 ≤ χ.real {k} := measureReal_nonneg
        have heq : χ.real {k} = 0 := le_antisymm hle hnonneg
        rwa [Measure.real, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top χ _)] at heq
      rw [Measure.real, hzero, ENNReal.toReal_zero] at hpos_sum
      exact lt_irrefl 0 hpos_sum
    have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hy_abs : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
    have hsum_x := TauCeti.Probability.hasSum_pgf χ hx_abs
    have hsum_y := TauCeti.Probability.hasSum_pgf χ hy_abs
    have hle : ∀ n : ℕ, χ.real {n} * x ^ n ≤ χ.real {n} * y ^ n := fun n ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy.le n) measureReal_nonneg
    have hlt_m : χ.real {m} * x ^ m < χ.real {m} * y ^ m :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.1 (by omega)) hm_pos
    exact (hsum_x.tsum_eq.symm ▸ hsum_y.tsum_eq.symm ▸
      hsum_x.summable.tsum_lt_tsum hle hlt_m hsum_y.summable)

end PGFProperties

end Papers.arxiv_2406_00831
