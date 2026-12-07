module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Percolation games on rooted, edge-weighted random trees",
   arXiv:2406.00831, https://arxiv.org/abs/2406.00831v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00831.GameDefs

/-!
# Finite-Horizon Sets, Partitions, Shift Invariance, and Capital Monotonicity

This module defines the finite-horizon winning, losing, and drawing vertex sets
$W^{(n)}_{i,j}(t)$, $L^{(n)}_{i,j}(t)$, and $D^{(n)}_{i,j}(t)$ via `finHorizonPair`, proves
disjointness and alive-set partitions at both finite and infinite horizons, proves subtree-shift
invariance for outcome sets and `gameDuration`, and proves finite-horizon capital monotonicity
(Lemma 1 at finite depth).

## Main declarations

- `Papers.arxiv_2406_00831.finHorizonPair`, `Papers.arxiv_2406_00831.winFinSet`,
  `Papers.arxiv_2406_00831.lossFinSet`, `Papers.arxiv_2406_00831.drawFinSet`
- `Papers.arxiv_2406_00831.disjoint_winFinSet_lossFinSet`,
  `Papers.arxiv_2406_00831.winFinSet_union_lossFinSet_union_drawFinSet`,
  `Papers.arxiv_2406_00831.disjoint_winSet_lossSet`,
  `Papers.arxiv_2406_00831.winSet_union_lossSet_union_drawSet`
- `Papers.arxiv_2406_00831.winFinSet_mono_horizon`,
  `Papers.arxiv_2406_00831.lossFinSet_mono_horizon`,
  `Papers.arxiv_2406_00831.drawFinSet_antitone_horizon`
- `Papers.arxiv_2406_00831.mem_winFinSet_iff_treeShift`,
  `Papers.arxiv_2406_00831.mem_lossFinSet_iff_treeShift`,
  `Papers.arxiv_2406_00831.mem_winSet_iff_treeShift`,
  `Papers.arxiv_2406_00831.mem_lossSet_iff_treeShift`,
  `Papers.arxiv_2406_00831.gameDuration_eq_treeShift`
- `Papers.arxiv_2406_00831.winFinSet_mono_left`,
  `Papers.arxiv_2406_00831.winFinSet_antitone_right`,
  `Papers.arxiv_2406_00831.lossFinSet_antitone_left`,
  `Papers.arxiv_2406_00831.lossFinSet_mono_right`

## Source correspondence

- `arXiv:2406.00831v2` §6.1: `winFinSet`, `lossFinSet`,
  `drawFinSet`.
- `arXiv:2406.00831v2` §6.1: `winFinSet_mono_left`,
  `winFinSet_antitone_right`, `lossFinSet_antitone_left`, `lossFinSet_mono_right`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_00831

open Set

/-! ### 1. Finite-horizon winning, losing, and drawing sets -/

section FiniteHorizonSets

/-- Mutually recursive pair of finite-horizon winning and losing vertex sets, parameterized by
`leafLoss : Bool` (distinguishing `W^{(n)}/L^{(n)}` when `false` from `≤ n` duration sets when
`true`). -/
def finHorizonPair (leafLoss : Bool) (t : GameTree) (κ n i j : ℕ) :
    Set (List ℕ) × Set (List ℕ) :=
  match n with
  | 0 =>
    if κ ≤ i ∨ j = 0 then (ProbabilityTheory.ulamHarrisAliveSet t.1, ∅)
    else if i = 0 ∨ κ ≤ j then (∅, ProbabilityTheory.ulamHarrisAliveSet t.1)
    else (∅, if leafLoss then {u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 | t.1 u = 0} else ∅)
  | m + 1 =>
    if κ ≤ i ∨ j = 0 then (ProbabilityTheory.ulamHarrisAliveSet t.1, ∅)
    else if i = 0 ∨ κ ≤ j then (∅, ProbabilityTheory.ulamHarrisAliveSet t.1)
    else
      ({u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 | ∃ k < t.1 u,
          (u ++ [k]) ∈ (finHorizonPair leafLoss t κ m j (capStep i (t.2 (u ++ [k])))).2},
       {u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 | ∀ k < t.1 u,
          (u ++ [k]) ∈ (finHorizonPair leafLoss t κ m j (capStep i (t.2 (u ++ [k])))).1})

/-- Zero-horizon unfolding of `finHorizonPair`. -/
theorem finHorizonPair_zero (leafLoss : Bool) (t : GameTree) (κ i j : ℕ) :
    finHorizonPair leafLoss t κ 0 i j =
      (if κ ≤ i ∨ j = 0 then (ProbabilityTheory.ulamHarrisAliveSet t.1, ∅)
       else if i = 0 ∨ κ ≤ j then (∅, ProbabilityTheory.ulamHarrisAliveSet t.1)
       else (∅, if leafLoss then {u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 | t.1 u = 0}
         else ∅)) := by rfl

/-- Successor-horizon unfolding of `finHorizonPair`. -/
theorem finHorizonPair_succ (leafLoss : Bool) (t : GameTree) (κ m i j : ℕ) :
    finHorizonPair leafLoss t κ (m + 1) i j =
      (if κ ≤ i ∨ j = 0 then (ProbabilityTheory.ulamHarrisAliveSet t.1, ∅)
       else if i = 0 ∨ κ ≤ j then (∅, ProbabilityTheory.ulamHarrisAliveSet t.1)
       else
         ({u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 | ∃ k < t.1 u,
            (u ++ [k]) ∈ (finHorizonPair leafLoss t κ m j (capStep i (t.2 (u ++ [k])))).2},
          {u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 | ∀ k < t.1 u,
            (u ++ [k]) ∈ (finHorizonPair leafLoss t κ m j (capStep i (t.2 (u ++ [k])))).1})) :=
  by exact rfl

/-- Finite-horizon winning vertex set $W^{(n)}_{i,j}(t)$. -/
def winFinSet (t : GameTree) (κ n i j : ℕ) : Set (List ℕ) := (finHorizonPair false t κ n i j).1

/-- Finite-horizon losing vertex set $L^{(n)}_{i,j}(t)$. -/
def lossFinSet (t : GameTree) (κ n i j : ℕ) : Set (List ℕ) := (finHorizonPair false t κ n i j).2

/-- Finite-horizon drawing vertex set $D^{(n)}_{i,j}(t)$. -/
def drawFinSet (t : GameTree) (κ n i j : ℕ) : Set (List ℕ) :=
  ProbabilityTheory.ulamHarrisAliveSet t.1 \ (winFinSet t κ n i j ∪ lossFinSet t κ n i j)

/-- Definitional unfolding of `winFinSet`. -/
theorem winFinSet_def (t : GameTree) (κ n i j : ℕ) :
    winFinSet t κ n i j = (finHorizonPair false t κ n i j).1 := by rfl

/-- Definitional unfolding of `lossFinSet`. -/
theorem lossFinSet_def (t : GameTree) (κ n i j : ℕ) :
    lossFinSet t κ n i j = (finHorizonPair false t κ n i j).2 := by rfl

/-- Definitional unfolding of `drawFinSet`. -/
theorem drawFinSet_def (t : GameTree) (κ n i j : ℕ) :
    drawFinSet t κ n i j =
      ProbabilityTheory.ulamHarrisAliveSet t.1 \ (winFinSet t κ n i j ∪ lossFinSet t κ n i j) :=
  by exact rfl

/-- Boundary value of `finHorizonPair` when `P_1` wins immediately (`κ ≤ i ∨ j = 0`). -/
theorem finHorizonPair_win_boundary (leafLoss : Bool) (t : GameTree) (κ n : ℕ) {i j : ℕ}
    (h : κ ≤ i ∨ j = 0) :
    finHorizonPair leafLoss t κ n i j = (ProbabilityTheory.ulamHarrisAliveSet t.1, ∅) := by
  cases n <;> simp [finHorizonPair_zero, finHorizonPair_succ, h]

/-- Boundary value of `finHorizonPair` when `P_2` wins immediately (`i = 0 ∨ κ ≤ j`). -/
theorem finHorizonPair_loss_boundary (leafLoss : Bool) (t : GameTree) (κ n : ℕ) {i j : ℕ}
    (h1 : ¬(κ ≤ i ∨ j = 0)) (h2 : i = 0 ∨ κ ≤ j) :
    finHorizonPair leafLoss t κ n i j = (∅, ProbabilityTheory.ulamHarrisAliveSet t.1) := by
  cases n <;> simp [finHorizonPair_zero, finHorizonPair_succ, h1, h2]

/-- Immediate `P_1` win boundary for `winFinSet`. -/
theorem winFinSet_of_win_boundary (t : GameTree) (κ n : ℕ) {i j : ℕ} (h : κ ≤ i ∨ j = 0) :
    winFinSet t κ n i j = ProbabilityTheory.ulamHarrisAliveSet t.1 := by
  rw [winFinSet_def, finHorizonPair_win_boundary false t κ n h]

/-- Immediate `P_1` win boundary for `lossFinSet`. -/
theorem lossFinSet_of_win_boundary (t : GameTree) (κ n : ℕ) {i j : ℕ} (h : κ ≤ i ∨ j = 0) :
    lossFinSet t κ n i j = ∅ := by
  rw [lossFinSet_def, finHorizonPair_win_boundary false t κ n h]

/-- Immediate `P_2` win boundary for `winFinSet`. -/
theorem winFinSet_of_loss_boundary (t : GameTree) (κ n : ℕ) {i j : ℕ} (h1 : ¬(κ ≤ i ∨ j = 0))
    (h2 : i = 0 ∨ κ ≤ j) : winFinSet t κ n i j = ∅ := by
  rw [winFinSet_def, finHorizonPair_loss_boundary false t κ n h1 h2]

/-- Immediate `P_2` win boundary for `lossFinSet`. -/
theorem lossFinSet_of_loss_boundary (t : GameTree) (κ n : ℕ) {i j : ℕ} (h1 : ¬(κ ≤ i ∨ j = 0))
    (h2 : i = 0 ∨ κ ≤ j) : lossFinSet t κ n i j = ProbabilityTheory.ulamHarrisAliveSet t.1 := by
  rw [lossFinSet_def, finHorizonPair_loss_boundary false t κ n h1 h2]

/-- At horizon `0` in the interior `1 ≤ i, j < κ`, `winFinSet` is empty. -/
theorem winFinSet_zero (t : GameTree) {κ i j : ℕ} (hi0 : 1 ≤ i) (hiκ : i < κ) (hj0 : 1 ≤ j)
    (hjκ : j < κ) : winFinSet t κ 0 i j = ∅ := by
  rw [winFinSet_def, finHorizonPair_zero, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- At horizon `0` in the interior `1 ≤ i, j < κ`, `lossFinSet` is empty. -/
theorem lossFinSet_zero (t : GameTree) {κ i j : ℕ} (hi0 : 1 ≤ i) (hiκ : i < κ) (hj0 : 1 ≤ j)
    (hjκ : j < κ) : lossFinSet t κ 0 i j = ∅ := by
  rw [lossFinSet_def, finHorizonPair_zero, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

/-- Interior one-step recurrence for `winFinSet` at horizon `n + 1`. -/
theorem mem_winFinSet_succ_iff {t : GameTree} {κ n i j : ℕ} (hi0 : 1 ≤ i) (hiκ : i < κ)
    (hj0 : 1 ≤ j) (hjκ : j < κ) {u : List ℕ} :
    u ∈ winFinSet t κ (n + 1) i j ↔ u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 ∧
      ∃ k < t.1 u, (u ++ [k]) ∈ lossFinSet t κ n j (capStep i (t.2 (u ++ [k]))) := by
  rw [winFinSet_def, finHorizonPair_succ, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

/-- Interior one-step recurrence for `lossFinSet` at horizon `n + 1`. -/
theorem mem_lossFinSet_succ_iff {t : GameTree} {κ n i j : ℕ} (hi0 : 1 ≤ i) (hiκ : i < κ)
    (hj0 : 1 ≤ j) (hjκ : j < κ) {u : List ℕ} :
    u ∈ lossFinSet t κ (n + 1) i j ↔ u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 ∧
      ∀ k < t.1 u, (u ++ [k]) ∈ winFinSet t κ n j (capStep i (t.2 (u ++ [k]))) := by
  rw [lossFinSet_def, finHorizonPair_succ, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

@[simp, grind =] theorem mem_drawFinSet_iff {t : GameTree} {κ n i j : ℕ} {u : List ℕ} :
    u ∈ drawFinSet t κ n i j ↔ u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 ∧
      u ∉ winFinSet t κ n i j ∧ u ∉ lossFinSet t κ n i j := by simp [drawFinSet_def, not_or]

end FiniteHorizonSets

/-! ### 2. Disjointness, partitions, horizon monotonicity, and shift invariance -/

section PartitionsAndShifts

private lemma finHorizonPair_subset_alive (leafLoss : Bool) (t : GameTree) (κ n i j : ℕ) :
    (finHorizonPair leafLoss t κ n i j).1 ⊆ ProbabilityTheory.ulamHarrisAliveSet t.1 ∧
      (finHorizonPair leafLoss t κ n i j).2 ⊆ ProbabilityTheory.ulamHarrisAliveSet t.1 := by
  cases n
  · rw [finHorizonPair_zero]; split_ifs
    exacts [⟨Subset.rfl, empty_subset _⟩, ⟨empty_subset _, Subset.rfl⟩,
      ⟨empty_subset _, fun _ hu ↦ hu.1⟩, ⟨empty_subset _, empty_subset _⟩]
  · rw [finHorizonPair_succ]; split_ifs
    exacts [⟨Subset.rfl, empty_subset _⟩, ⟨empty_subset _, Subset.rfl⟩,
      ⟨fun _ hu ↦ hu.1, fun _ hu ↦ hu.1⟩]

/-- Every vertex in `winFinSet` is alive. -/
theorem winFinSet_subset_alive (t : GameTree) (κ n i j : ℕ) :
    winFinSet t κ n i j ⊆ ProbabilityTheory.ulamHarrisAliveSet t.1 :=
  (finHorizonPair_subset_alive false t κ n i j).1

/-- Every vertex in `lossFinSet` is alive. -/
theorem lossFinSet_subset_alive (t : GameTree) (κ n i j : ℕ) :
    lossFinSet t κ n i j ⊆ ProbabilityTheory.ulamHarrisAliveSet t.1 :=
  (finHorizonPair_subset_alive false t κ n i j).2

/-- Every vertex in `drawFinSet` is alive. -/
theorem drawFinSet_subset_alive (t : GameTree) (κ n i j : ℕ) :
    drawFinSet t κ n i j ⊆ ProbabilityTheory.ulamHarrisAliveSet t.1 := Set.sdiff_subset

/-- Finite-horizon winning and losing vertex sets are disjoint. -/
theorem disjoint_winFinSet_lossFinSet (t : GameTree) (κ n i j : ℕ) :
    Disjoint (winFinSet t κ n i j) (lossFinSet t κ n i j) := by
  rw [Set.disjoint_left]; induction n generalizing i j with
  | zero =>
    intro u huW huL; by_cases h1 : κ ≤ i ∨ j = 0
    · rw [lossFinSet_of_win_boundary t κ 0 h1] at huL; exact huL
    · by_cases h2 : i = 0 ∨ κ ≤ j
      · rw [winFinSet_of_loss_boundary t κ 0 h1 h2] at huW; exact huW
      · rw [winFinSet_zero t (by omega) (by omega) (by omega) (by omega)] at huW; exact huW
  | succ m ih =>
    intro u huW huL; by_cases h1 : κ ≤ i ∨ j = 0
    · rw [lossFinSet_of_win_boundary t κ (m + 1) h1] at huL; exact huL
    · by_cases h2 : i = 0 ∨ κ ≤ j
      · rw [winFinSet_of_loss_boundary t κ (m + 1) h1 h2] at huW; exact huW
      · rw [mem_winFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)] at huW
        rw [mem_lossFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)] at huL
        rcases huW.2 with ⟨k, hk, hvk⟩; exact ih j _ (huL.2 k hk) hvk

/-- `winFinSet`, `lossFinSet`, and `drawFinSet` partition the alive set of `t`. -/
theorem winFinSet_union_lossFinSet_union_drawFinSet (t : GameTree) (κ n i j : ℕ) :
    winFinSet t κ n i j ∪ lossFinSet t κ n i j ∪ drawFinSet t κ n i j =
      ProbabilityTheory.ulamHarrisAliveSet t.1 := by
  rw [drawFinSet_def, Set.union_sdiff_cancel]
  exact union_subset (winFinSet_subset_alive t κ n i j) (lossFinSet_subset_alive t κ n i j)

/-- `winFinSet` and `drawFinSet` are disjoint. -/
theorem disjoint_winFinSet_drawFinSet (t : GameTree) (κ n i j : ℕ) :
    Disjoint (winFinSet t κ n i j) (drawFinSet t κ n i j) :=
  Set.disjoint_left.mpr fun _ huW huD ↦ (mem_drawFinSet_iff.mp huD).2.1 huW

/-- `lossFinSet` and `drawFinSet` are disjoint. -/
theorem disjoint_lossFinSet_drawFinSet (t : GameTree) (κ n i j : ℕ) :
    Disjoint (lossFinSet t κ n i j) (drawFinSet t κ n i j) :=
  Set.disjoint_left.mpr fun _ huL huD ↦ (mem_drawFinSet_iff.mp huD).2.2 huL

private lemma finSet_succ_subset (t : GameTree) (κ n : ℕ) : ∀ i j,
    winFinSet t κ n i j ⊆ winFinSet t κ (n + 1) i j ∧
      lossFinSet t κ n i j ⊆ lossFinSet t κ (n + 1) i j := by
  induction n with
  | zero =>
    intro i j; by_cases h1 : κ ≤ i ∨ j = 0
    · simp [winFinSet_of_win_boundary, lossFinSet_of_win_boundary, h1]
    · by_cases h2 : i = 0 ∨ κ ≤ j
      · simp [winFinSet_of_loss_boundary, lossFinSet_of_loss_boundary, h1, h2]
      · simp [winFinSet_zero, lossFinSet_zero, show 1 ≤ i by omega, show i < κ by omega,
          show 1 ≤ j by omega, show j < κ by omega]
  | succ m ih =>
    intro i j; by_cases h1 : κ ≤ i ∨ j = 0
    · simp [winFinSet_of_win_boundary, lossFinSet_of_win_boundary, h1]
    · by_cases h2 : i = 0 ∨ κ ≤ j
      · simp [winFinSet_of_loss_boundary, lossFinSet_of_loss_boundary, h1, h2]
      · refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
        · rw [mem_winFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)] at hu ⊢
          rcases hu with ⟨hal, k, hk, hvk⟩; exact ⟨hal, k, hk, (ih j _).2 hvk⟩
        · rw [mem_lossFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)] at hu ⊢
          exact ⟨hu.1, fun k hk ↦ (ih j _).1 (hu.2 k hk)⟩

/-- `winFinSet` is monotone in the horizon `n`. -/
theorem winFinSet_mono_horizon (t : GameTree) (κ : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (i j : ℕ) :
    winFinSet t κ n₁ i j ⊆ winFinSet t κ n₂ i j := by
  induction n₂, hn using Nat.le_induction with
  | base => exact Subset.rfl | succ m _ ih => exact ih.trans (finSet_succ_subset t κ m i j).1

/-- `lossFinSet` is monotone in the horizon `n`. -/
theorem lossFinSet_mono_horizon (t : GameTree) (κ : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (i j : ℕ) :
    lossFinSet t κ n₁ i j ⊆ lossFinSet t κ n₂ i j := by
  induction n₂, hn using Nat.le_induction with
  | base => exact Subset.rfl | succ m _ ih => exact ih.trans (finSet_succ_subset t κ m i j).2

/-- `drawFinSet` is antitone in the horizon `n`. -/
theorem drawFinSet_antitone_horizon (t : GameTree) (κ : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂)
    (i j : ℕ) : drawFinSet t κ n₂ i j ⊆ drawFinSet t κ n₁ i j := fun _ hu ↦
  let hu' := mem_drawFinSet_iff.mp hu
  mem_drawFinSet_iff.mpr ⟨hu'.1, fun h ↦ hu'.2.1 (winFinSet_mono_horizon t κ hn i j h),
    fun h ↦ hu'.2.2 (lossFinSet_mono_horizon t κ hn i j h)⟩

/-- Every vertex in `winSet` is alive. -/
theorem winSet_subset_alive (t : GameTree) (κ i j : ℕ) :
    winSet t κ i j ⊆ ProbabilityTheory.ulamHarrisAliveSet t.1 := fun _ h ↦ (mem_winSet_iff.mp h).1

/-- Every vertex in `lossSet` is alive. -/
theorem lossSet_subset_alive (t : GameTree) (κ i j : ℕ) :
    lossSet t κ i j ⊆ ProbabilityTheory.ulamHarrisAliveSet t.1 := fun _ h ↦ (mem_lossSet_iff.mp h).1

/-- Every vertex in `drawSet` is alive. -/
theorem drawSet_subset_alive (t : GameTree) (κ i j : ℕ) :
    drawSet t κ i j ⊆ ProbabilityTheory.ulamHarrisAliveSet t.1 := by
  rw [drawSet_def]; exact Set.sdiff_subset

/-- Infinite-horizon winning and losing vertex sets are disjoint. -/
theorem disjoint_winSet_lossSet (t : GameTree) (κ i j : ℕ) :
    Disjoint (winSet t κ i j) (lossSet t κ i j) := by
  rw [Set.disjoint_left]; intro u huW huL
  rcases mem_winSet_iff.mp huW with ⟨_, σ, hσ⟩
  rcases mem_lossSet_iff.mp huL with ⟨_, τ, hτ⟩
  rcases hσ τ with ⟨r₁, hr₁⟩; rcases hτ σ with ⟨r₂, hr₂⟩
  exact not_isP1Wins_and_isP2Wins hr₁ hr₂

/-- `winSet` and `drawSet` are disjoint. -/
theorem disjoint_winSet_drawSet (t : GameTree) (κ i j : ℕ) :
    Disjoint (winSet t κ i j) (drawSet t κ i j) :=
  Set.disjoint_left.mpr fun _ huW huD ↦ (mem_drawSet_iff.mp huD).2.1 huW

/-- `lossSet` and `drawSet` are disjoint. -/
theorem disjoint_lossSet_drawSet (t : GameTree) (κ i j : ℕ) :
    Disjoint (lossSet t κ i j) (drawSet t κ i j) :=
  Set.disjoint_left.mpr fun _ huL huD ↦ (mem_drawSet_iff.mp huD).2.2 huL

/-- `winSet`, `lossSet`, and `drawSet` partition the alive set of `t`. -/
theorem winSet_union_lossSet_union_drawSet (t : GameTree) (κ i j : ℕ) :
    winSet t κ i j ∪ lossSet t κ i j ∪ drawSet t κ i j =
      ProbabilityTheory.ulamHarrisAliveSet t.1 := by
  rw [drawSet_def, Set.union_sdiff_cancel]
  exact union_subset (winSet_subset_alive t κ i j) (lossSet_subset_alive t κ i j)

private lemma mem_finSet_append_iff (t : GameTree) (κ n : ℕ) (u : List ℕ) : ∀ i j v,
    (u ++ v ∈ winFinSet t κ n i j ↔
      u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 ∧ v ∈ winFinSet (treeShift u t) κ n i j) ∧
    (u ++ v ∈ lossFinSet t κ n i j ↔
      u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 ∧
        v ∈ lossFinSet (treeShift u t) κ n i j) := by
  induction n with
  | zero =>
    intro i j v; by_cases h1 : κ ≤ i ∨ j = 0
    · simp [winFinSet_of_win_boundary, lossFinSet_of_win_boundary, h1]
    · by_cases h2 : i = 0 ∨ κ ≤ j
      · simp [winFinSet_of_loss_boundary, lossFinSet_of_loss_boundary, h1, h2]
      · simp [winFinSet_zero, lossFinSet_zero, show 1 ≤ i by omega, show i < κ by omega,
          show 1 ≤ j by omega, show j < κ by omega]
  | succ m ih =>
    intro i j v; by_cases h1 : κ ≤ i ∨ j = 0
    · simp [winFinSet_of_win_boundary, lossFinSet_of_win_boundary, h1]
    · by_cases h2 : i = 0 ∨ κ ≤ j
      · simp [winFinSet_of_loss_boundary, lossFinSet_of_loss_boundary, h1, h2]
      · constructor
        · rw [mem_winFinSet_succ_iff (by omega) (by omega) (by omega) (by omega),
            mem_winFinSet_succ_iff (by omega) (by omega) (by omega) (by omega),
            ProbabilityTheory.mem_ulamHarrisAliveSet_append_iff]
          simp only [treeShift_fst, ProbabilityTheory.ulamHarrisShift_apply, treeShift_snd,
            List.append_assoc]
          exact ⟨fun ⟨⟨hu, hv⟩, k, hk, hm⟩ ↦ ⟨hu, hv, k, hk,
            ((ih j _ (v ++ [k])).2.mp (by simpa [List.append_assoc] using hm)).2⟩,
            fun ⟨hu, hv, k, hk, hm⟩ ↦ ⟨⟨hu, hv⟩, k, hk, by
              simpa [List.append_assoc] using (ih j _ (v ++ [k])).2.mpr ⟨hu, hm⟩⟩⟩
        · rw [mem_lossFinSet_succ_iff (by omega) (by omega) (by omega) (by omega),
            mem_lossFinSet_succ_iff (by omega) (by omega) (by omega) (by omega),
            ProbabilityTheory.mem_ulamHarrisAliveSet_append_iff]
          simp only [treeShift_fst, ProbabilityTheory.ulamHarrisShift_apply, treeShift_snd,
            List.append_assoc]
          exact ⟨fun ⟨⟨hu, hv⟩, hall⟩ ↦ ⟨hu, hv, fun k hk ↦
            ((ih j _ (v ++ [k])).1.mp (by simpa [List.append_assoc] using hall k hk)).2⟩,
            fun ⟨hu, hv, hall⟩ ↦ ⟨⟨hu, hv⟩, fun k hk ↦ by
              simpa [List.append_assoc] using (ih j _ (v ++ [k])).1.mpr ⟨hu, hall k hk⟩⟩⟩

/-- Shift-invariance of `winFinSet`. -/
theorem mem_winFinSet_iff_treeShift {t : GameTree} {κ n i j : ℕ} {u : List ℕ} :
    u ∈ winFinSet t κ n i j ↔
      u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 ∧ [] ∈ winFinSet (treeShift u t) κ n i j := by
  simpa using (mem_finSet_append_iff t κ n u i j []).1

/-- Shift-invariance of `lossFinSet`. -/
theorem mem_lossFinSet_iff_treeShift {t : GameTree} {κ n i j : ℕ} {u : List ℕ} :
    u ∈ lossFinSet t κ n i j ↔
      u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 ∧ [] ∈ lossFinSet (treeShift u t) κ n i j := by
  simpa using (mem_finSet_append_iff t κ n u i j []).2

/-- Shift-invariance of `drawFinSet`. -/
theorem mem_drawFinSet_iff_treeShift {t : GameTree} {κ n i j : ℕ} {u : List ℕ} :
    u ∈ drawFinSet t κ n i j ↔
      u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 ∧ [] ∈ drawFinSet (treeShift u t) κ n i j := by
  rw [mem_drawFinSet_iff, mem_winFinSet_iff_treeShift, mem_lossFinSet_iff_treeShift,
    mem_drawFinSet_iff]
  have hnil := ProbabilityTheory.nil_mem_ulamHarrisAliveSet (treeShift u t).1; tauto

private lemma shift_p1_iff (t : GameTree) (κ i j : ℕ) (u : List ℕ) (P : (ℕ → PlayOutcome) → Prop) :
    (∃ σ : Strategy, ∀ τ : Strategy, P (outcomeAt t κ i j u σ τ)) ↔
      (∃ σ' : Strategy, ∀ τ' : Strategy, P (outcomeAt (treeShift u t) κ i j [] σ' τ')) := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨fun w ↦ σ (u ++ w), fun τ' ↦ ?_⟩,
    fun ⟨σ', hσ'⟩ ↦ ⟨fun v ↦ σ' (v.drop u.length), fun τ ↦ ?_⟩⟩
  · let τ : Strategy := fun v ↦ τ' (v.drop u.length)
    have h : outcomeAt (treeShift u t) κ i j [] (fun w ↦ σ (u ++ w)) τ' =
        outcomeAt t κ i j u σ τ := by
      ext r; rw [show τ' = fun w ↦ τ (u ++ w) by ext w; simp [τ],
        ← (playTrace_treeShift u σ τ r).2.2]
    exact h ▸ hσ τ
  · have h : outcomeAt t κ i j u (fun v ↦ σ' (v.drop u.length)) τ =
        outcomeAt (treeShift u t) κ i j [] σ' (fun w ↦ τ (u ++ w)) := by
      ext r; rw [(playTrace_treeShift u (fun v ↦ σ' (v.drop u.length)) τ r).2.2,
        show (fun w ↦ σ' ((u ++ w).drop u.length)) = σ' by ext w; simp]
    exact h ▸ hσ' (fun w ↦ τ (u ++ w))

private lemma shift_p2_iff (t : GameTree) (κ i j : ℕ) (u : List ℕ) (P : (ℕ → PlayOutcome) → Prop) :
    (∃ τ : Strategy, ∀ σ : Strategy, P (outcomeAt t κ i j u σ τ)) ↔
      (∃ τ' : Strategy, ∀ σ' : Strategy, P (outcomeAt (treeShift u t) κ i j [] σ' τ')) := by
  refine ⟨fun ⟨τ, hτ⟩ ↦ ⟨fun w ↦ τ (u ++ w), fun σ' ↦ ?_⟩,
    fun ⟨τ', hτ'⟩ ↦ ⟨fun v ↦ τ' (v.drop u.length), fun σ ↦ ?_⟩⟩
  · let σ : Strategy := fun v ↦ σ' (v.drop u.length)
    have h : outcomeAt (treeShift u t) κ i j [] σ' (fun w ↦ τ (u ++ w)) =
        outcomeAt t κ i j u σ τ := by
      ext r; rw [show σ' = fun w ↦ σ (u ++ w) by ext w; simp [σ],
        ← (playTrace_treeShift u σ τ r).2.2]
    exact h ▸ hτ σ
  · have h : outcomeAt t κ i j u σ (fun v ↦ τ' (v.drop u.length)) =
        outcomeAt (treeShift u t) κ i j [] (fun w ↦ σ (u ++ w)) τ' := by
      ext r; rw [(playTrace_treeShift u σ (fun v ↦ τ' (v.drop u.length)) r).2.2,
        show (fun w ↦ τ' ((u ++ w).drop u.length)) = τ' by ext w; simp]
    exact h ▸ hτ' (fun w ↦ σ (u ++ w))

/-- Shift-invariance of `winSet`. -/
theorem mem_winSet_iff_treeShift {t : GameTree} {κ i j : ℕ} {u : List ℕ} :
    u ∈ winSet t κ i j ↔
      u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 ∧ [] ∈ winSet (treeShift u t) κ i j := by
  simp only [mem_winSet_iff, ProbabilityTheory.nil_mem_ulamHarrisAliveSet, true_and]
  exact and_congr_right fun _ ↦ shift_p1_iff t κ i j u (fun f ↦ ∃ r, (f r).isP1Wins = true)

/-- Shift-invariance of `lossSet`. -/
theorem mem_lossSet_iff_treeShift {t : GameTree} {κ i j : ℕ} {u : List ℕ} :
    u ∈ lossSet t κ i j ↔
      u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 ∧ [] ∈ lossSet (treeShift u t) κ i j := by
  simp only [mem_lossSet_iff, ProbabilityTheory.nil_mem_ulamHarrisAliveSet, true_and]
  exact and_congr_right fun _ ↦ shift_p2_iff t κ i j u (fun f ↦ ∃ r, (f r).isP2Wins = true)

/-- Shift-invariance of `drawSet`. -/
theorem mem_drawSet_iff_treeShift {t : GameTree} {κ i j : ℕ} {u : List ℕ} :
    u ∈ drawSet t κ i j ↔
      u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 ∧ [] ∈ drawSet (treeShift u t) κ i j := by
  rw [mem_drawSet_iff, mem_winSet_iff_treeShift, mem_lossSet_iff_treeShift, mem_drawSet_iff]
  have hnil := ProbabilityTheory.nil_mem_ulamHarrisAliveSet (treeShift u t).1; tauto

/-- Shift-invariance of `gameDuration` on alive vertices. -/
theorem gameDuration_eq_treeShift {t : GameTree} {κ i j : ℕ} {u : List ℕ}
    (hu : u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1) :
    gameDuration t κ i j u = gameDuration (treeShift u t) κ i j [] := by
  classical
  rw [gameDuration_def, gameDuration_def, mem_winSet_iff_treeShift, mem_lossSet_iff_treeShift]
  simp only [hu, true_and]; split_ifs
  · refine iInf_congr fun n ↦ ?_
    have hiff := shift_p1_iff t κ i j u (fun f ↦ (f n).isP1Wins = true)
    by_cases h : ∃ σ, ∀ τ, (outcomeAt t κ i j u σ τ n).isP1Wins = true
    · simp [h, hiff.mp h]
    · simp [h, show ¬∃ σ', ∀ τ', (outcomeAt (treeShift u t) κ i j [] σ' τ' n).isP1Wins = true
        from fun hx ↦ h (hiff.mpr hx)]
  · refine iInf_congr fun n ↦ ?_
    have hiff := shift_p2_iff t κ i j u (fun f ↦ (f n).isP2Wins = true)
    by_cases h : ∃ τ, ∀ σ, (outcomeAt t κ i j u σ τ n).isP2Wins = true
    · simp [h, hiff.mp h]
    · simp [h, show ¬∃ τ', ∀ σ', (outcomeAt (treeShift u t) κ i j [] σ' τ' n).isP2Wins = true
        from fun hx ↦ h (hiff.mpr hx)]
  · rfl

end PartitionsAndShifts

/-! ### 3. Finite-horizon capital monotonicity and antitonicity -/

section CapitalMonotonicity

private lemma containment_fin_step (t : GameTree) (κ n : ℕ) :
    (∀ i j, winFinSet t κ n i j ⊆ winFinSet t κ n (i + 1) j) ∧
      (∀ i j, winFinSet t κ n i (j + 1) ⊆ winFinSet t κ n i j) ∧
      (∀ i j, lossFinSet t κ n (i + 1) j ⊆ lossFinSet t κ n i j) ∧
      (∀ i j, lossFinSet t κ n i j ⊆ lossFinSet t κ n i (j + 1)) := by
  induction n with
  | zero =>
    refine ⟨fun i j u hu ↦ ?_, fun i j u hu ↦ ?_, fun i j u hu ↦ ?_, fun i j u hu ↦ ?_⟩
    · by_cases h1 : κ ≤ i + 1 ∨ j = 0
      · rw [winFinSet_of_win_boundary t κ 0 h1]; exact winFinSet_subset_alive t κ 0 i j hu
      · by_cases h2 : i = 0 ∨ κ ≤ j
        · exact ((winFinSet_of_loss_boundary t κ 0 (by omega) h2) ▸ hu).elim
        · have h0 : winFinSet t κ 0 i j = ∅ :=
            winFinSet_zero t (by omega) (by omega) (by omega) (by omega)
          exact (h0 ▸ hu).elim
    · by_cases h1 : κ ≤ i ∨ j = 0
      · rw [winFinSet_of_win_boundary t κ 0 h1]; exact winFinSet_subset_alive t κ 0 i (j + 1) hu
      · by_cases h2 : i = 0 ∨ κ ≤ j + 1
        · exact ((winFinSet_of_loss_boundary t κ 0 (by omega) h2) ▸ hu).elim
        · have h0 : winFinSet t κ 0 i (j + 1) = ∅ :=
            winFinSet_zero t (by omega) (by omega) (by omega) (by omega)
          exact (h0 ▸ hu).elim
    · by_cases h1 : κ ≤ i + 1 ∨ j = 0
      · exact ((lossFinSet_of_win_boundary t κ 0 h1) ▸ hu).elim
      · by_cases h2 : i = 0 ∨ κ ≤ j
        · rw [lossFinSet_of_loss_boundary t κ 0 (by omega) h2]
          exact lossFinSet_subset_alive t κ 0 (i + 1) j hu
        · have h0 : lossFinSet t κ 0 (i + 1) j = ∅ :=
            lossFinSet_zero t (by omega) (by omega) (by omega) (by omega)
          exact (h0 ▸ hu).elim
    · by_cases h1 : κ ≤ i ∨ j = 0
      · exact ((lossFinSet_of_win_boundary t κ 0 h1) ▸ hu).elim
      · by_cases h2 : i = 0 ∨ κ ≤ j + 1
        · rw [lossFinSet_of_loss_boundary t κ 0 (by omega) h2]
          exact lossFinSet_subset_alive t κ 0 i j hu
        · have h0 : lossFinSet t κ 0 i j = ∅ :=
            lossFinSet_zero t (by omega) (by omega) (by omega) (by omega)
          exact (h0 ▸ hu).elim
  | succ m ih =>
    have ih_wR : ∀ i {j₁ j₂}, j₁ ≤ j₂ → winFinSet t κ m i j₂ ⊆ winFinSet t κ m i j₁ :=
      fun i _ _ hj ↦ Nat.le_induction Subset.rfl (fun _ _ ihb ↦ (ih.2.1 i _).trans ihb) _ hj
    have ih_lR : ∀ i {j₁ j₂}, j₁ ≤ j₂ → lossFinSet t κ m i j₁ ⊆ lossFinSet t κ m i j₂ :=
      fun i _ _ hj ↦ Nat.le_induction Subset.rfl (fun _ _ ihb ↦ ihb.trans (ih.2.2.2 i _)) _ hj
    refine ⟨fun i j u hu ↦ ?_, fun i j u hu ↦ ?_, fun i j u hu ↦ ?_, fun i j u hu ↦ ?_⟩
    · by_cases h1 : κ ≤ i + 1 ∨ j = 0
      · rw [winFinSet_of_win_boundary t κ (m + 1) h1]
        exact winFinSet_subset_alive t κ (m + 1) i j hu
      · by_cases h2 : i = 0 ∨ κ ≤ j
        · exact ((winFinSet_of_loss_boundary t κ (m + 1) (by omega) h2) ▸ hu).elim
        · rcases (mem_winFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)).mp hu with
            ⟨hal, k, hk, hvk⟩
          exact (mem_winFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)).mpr
            ⟨hal, k, hk, ih_lR j (capStep_mono_left (Nat.le_succ i) _) hvk⟩
    · by_cases h1 : κ ≤ i ∨ j = 0
      · rw [winFinSet_of_win_boundary t κ (m + 1) h1]
        exact winFinSet_subset_alive t κ (m + 1) i (j + 1) hu
      · by_cases h2 : i = 0 ∨ κ ≤ j + 1
        · exact ((winFinSet_of_loss_boundary t κ (m + 1) (by omega) h2) ▸ hu).elim
        · rcases (mem_winFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)).mp hu with
            ⟨hal, k, hk, hvk⟩
          exact (mem_winFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)).mpr
            ⟨hal, k, hk, ih.2.2.1 j _ hvk⟩
    · by_cases h1 : κ ≤ i + 1 ∨ j = 0
      · exact ((lossFinSet_of_win_boundary t κ (m + 1) h1) ▸ hu).elim
      · by_cases h2 : i = 0 ∨ κ ≤ j
        · rw [lossFinSet_of_loss_boundary t κ (m + 1) (by omega) h2]
          exact lossFinSet_subset_alive t κ (m + 1) (i + 1) j hu
        · rcases (mem_lossFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)).mp hu with
            ⟨hal, hall⟩
          exact (mem_lossFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)).mpr
            ⟨hal, fun k hk ↦ ih_wR j (capStep_mono_left (Nat.le_succ i) _) (hall k hk)⟩
    · by_cases h1 : κ ≤ i ∨ j = 0
      · exact ((lossFinSet_of_win_boundary t κ (m + 1) h1) ▸ hu).elim
      · by_cases h2 : i = 0 ∨ κ ≤ j + 1
        · rw [lossFinSet_of_loss_boundary t κ (m + 1) (by omega) h2]
          exact lossFinSet_subset_alive t κ (m + 1) i j hu
        · rcases (mem_lossFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)).mp hu with
            ⟨hal, hall⟩
          exact (mem_lossFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)).mpr
            ⟨hal, fun k hk ↦ ih.1 j _ (hall k hk)⟩

/-- `winFinSet` is monotone in $P_1$'s initial capital `i`. -/
theorem winFinSet_mono_left (t : GameTree) (κ n : ℕ) {i₁ i₂ j : ℕ} (hi : i₁ ≤ i₂) :
    winFinSet t κ n i₁ j ⊆ winFinSet t κ n i₂ j :=
  Nat.le_induction Subset.rfl (fun _ _ ih ↦ ih.trans ((containment_fin_step t κ n).1 _ j)) _ hi

/-- `winFinSet` is antitone in $P_2$'s initial capital `j`. -/
theorem winFinSet_antitone_right (t : GameTree) (κ n : ℕ) {i j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    winFinSet t κ n i j₂ ⊆ winFinSet t κ n i j₁ :=
  Nat.le_induction Subset.rfl (fun _ _ ih ↦ ((containment_fin_step t κ n).2.1 i _).trans ih) _ hj

/-- `lossFinSet` is antitone in $P_1$'s initial capital `i`. -/
theorem lossFinSet_antitone_left (t : GameTree) (κ n : ℕ) {i₁ i₂ j : ℕ} (hi : i₁ ≤ i₂) :
    lossFinSet t κ n i₂ j ⊆ lossFinSet t κ n i₁ j :=
  Nat.le_induction Subset.rfl (fun _ _ ih ↦ ((containment_fin_step t κ n).2.2.1 _ j).trans ih) _ hi

/-- `lossFinSet` is monotone in $P_2$'s initial capital `j`. -/
theorem lossFinSet_mono_right (t : GameTree) (κ n : ℕ) {i j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    lossFinSet t κ n i j₁ ⊆ lossFinSet t κ n i j₂ :=
  Nat.le_induction Subset.rfl (fun _ _ ih ↦ ih.trans ((containment_fin_step t κ n).2.2.2 i _)) _ hj

end CapitalMonotonicity

end Papers.arxiv_2406_00831
