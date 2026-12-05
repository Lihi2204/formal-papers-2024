module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Noschese, Lothar Reichel,
   "Communication in Multiplex Transportation Networks", arXiv:2409.05575,
   https://arxiv.org/abs/2409.05575. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2409_05575.Multiplex

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplex Path Lengths, Global Efficiency, Harmonic Centralities, and Spectral Bounds

This module formalizes the efficiency approach to multiplex communication from Section 3 (with
single-layer tropical reduction from Section 5.1) of Silvia Noschese and Lothar Reichel,
*Communication in Multiplex Transportation Networks* (`arXiv:2409.05575`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2409_05575.switchCost`, `Papers.arxiv_2409_05575.stepLength`,
  `Papers.arxiv_2409_05575.edgeLength`, `Papers.arxiv_2409_05575.pathLengthOne`:
  inter-layer switching cost `1 / γ` (guarded by `⊤` when `γ ≤ 0`), intra-layer step length,
  reciprocal edge-length tensor `p_{ij}^{(ℓ)}`, and `1`-path length matrix `P^1`.
* `Papers.arxiv_2409_05575.MultiplexWalk`, `Papers.arxiv_2409_05575.walkLength`: inductive
  multiplex walks with explicit inter-layer switching penalties and cycle-deletion shortening to
  simple paths of at most `N - 1` intra-layer edges (`exists_simple_walk_le`).
* `Papers.arxiv_2409_05575.dpLayerLen`, `Papers.arxiv_2409_05575.pathLength`,
  `Papers.arxiv_2409_05575.pathLengthMatrix`, `Papers.arxiv_2409_05575.fullPathLengthMatrix`:
  layer-tracked dynamic programming for `P^K(γ)` and `P(γ)`, proved equal to the exact infimum of
  `walkLength` over walks of at most `K` edges (`pathLength_eq_iInf_walkLength`) and shown to
  stabilize at `P = P^{N-1}` (`pathLength_eq_pathLength_pred`).
* `Papers.arxiv_2409_05575.minPlusMul`, `Papers.arxiv_2409_05575.pathLengthMatrix_finOne_succ`:
  tropical min-plus matrix multiplication and exact single-layer (`L = 1`) reduction.
* `Papers.arxiv_2409_05575.efficiencyMatrix`,
  `Papers.arxiv_2409_05575.fullEfficiencyMatrix`,
  `Papers.arxiv_2409_05575.globalKEfficiency`, `Papers.arxiv_2409_05575.globalEfficiency`,
  `Papers.arxiv_2409_05575.harmonicInCentrality`,
  `Papers.arxiv_2409_05575.harmonicOutCentrality`, and Propositions 1–8 of Sections 3.3–3.4.

## Source correspondence

* Section 1 (lines 186–200 of `main.tex`):
  `MultiplexWalk`, `walkLength`.
* Section 3.1 (lines 348–364 of `main.tex`):
  `edgeLength`, `pathLengthOne`.
* Section 3.2 (lines 374–436 of `main.tex`):
  `dpLayerLen`, `pathLength`, `pathLength_eq_iInf_walkLength`, `pathLength_eq_pathLength_pred`,
  `minPlusMul`, `pathLengthMatrix_finOne_succ`.
* Section 3.3 (lines 466–499 of `main.tex`, Proposition 1):
  `efficiencyMatrix`, `fullEfficiencyMatrix`, `globalKEfficiency`, `globalEfficiency`,
  `globalKEfficiency_mono`, `globalKEfficiency_chain`.
* Section 3.4 (lines 501–613 of `main.tex`, Propositions 2–8):
  `harmonicInCentrality`, `harmonicOutCentrality`, `globalEfficiency_eq_l1VecNorm_harmonicIn`,
  `globalEfficiency_eq_l1VecNorm_harmonicOut`, `perronRoot_fullEfficiencyMatrix_le_min_harmonic`,
  `perronRoot_fullEfficiencyMatrix_le_globalEfficiency`, `perronRoot_efficiencyMatrix_mono`,
  `perronRoot_efficiencyMatrix_chain`, `globalKEfficiency_eq_l1VecNorm_harmonicIn`,
  `globalKEfficiency_eq_l1VecNorm_harmonicOut`, `perronRoot_efficiencyMatrix_le_min_harmonic`,
  `perronRoot_efficiencyMatrix_le_globalKEfficiency`.

## Formalization Notes

* Section 3.2 (lines 415–436 of `main.tex`): `dpLayerLen` tracks
  minimum walk lengths conditioned on the terminal edge layer to repair the scalar recurrence
  discrepancy demonstrated in `Papers.arxiv_2409_05575.erratumTensor_discrepancy`.
-/

@[expose] public section

namespace Papers.arxiv_2409_05575

open scoped Matrix ENNReal

/-! ### 1. Inter-layer switch cost, edge-length tensor, and 1-path length matrix -/

section EdgeLengths

/-- Inter-layer switching cost `1 / γ` in `ℝ≥0∞`, guarded to `⊤` when `γ ≤ 0`. -/
noncomputable def switchCost (γ : ℝ) : ℝ≥0∞ :=
  if 0 < γ then ENNReal.ofReal (1 / γ) else ⊤

/-- Definitional unfolding of `switchCost`. -/
theorem switchCost_def (γ : ℝ) :
    switchCost γ = if 0 < γ then ENNReal.ofReal (1 / γ) else ⊤ := rfl

/-- Evaluation of `switchCost γ` for positive coupling `0 < γ`. -/
theorem switchCost_of_pos {γ : ℝ} (hγ : 0 < γ) : switchCost γ = ENNReal.ofReal (1 / γ) := by
  simp [switchCost_def, hγ]

/-- Guarded value `switchCost γ = ⊤` when `γ ≤ 0`. -/
theorem switchCost_of_nonpos {γ : ℝ} (hγ : γ ≤ 0) : switchCost γ = ⊤ := by
  simp [switchCost_def, not_lt.mpr hγ]

/-- Strict positivity of `switchCost γ` in `ℝ≥0∞` for all `γ`. -/
theorem switchCost_pos (γ : ℝ) : 0 < switchCost γ := by
  by_cases hγ : 0 < γ
  · rw [switchCost_of_pos hγ, ENNReal.ofReal_pos]; positivity
  · rw [switchCost_of_nonpos (not_lt.mp hγ)]; exact bot_lt_top

/-- Length of a single intra-layer edge from `i` to `j` in layer `ℓ`: `1 / A ℓ i j` if
`0 < A ℓ i j`, and `⊤` otherwise. -/
noncomputable def stepLength {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (ℓ : Fin L) (i j : Fin N) : ℝ≥0∞ :=
  if 0 < A ℓ i j then ENNReal.ofReal (1 / A ℓ i j) else ⊤

/-- Value of `stepLength A ℓ i j` when `0 < A ℓ i j`. -/
theorem stepLength_of_pos {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    {ℓ : Fin L} {i j : Fin N} (h : 0 < A ℓ i j) :
    stepLength A ℓ i j = ENNReal.ofReal (1 / A ℓ i j) := by simp [stepLength, h]

/-- Guarded value `stepLength A ℓ i j = ⊤` when `A ℓ i j ≤ 0`. -/
theorem stepLength_of_nonpos {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    {ℓ : Fin L} {i j : Fin N} (h : A ℓ i j ≤ 0) : stepLength A ℓ i j = ⊤ := by
  simp [stepLength, not_lt.mpr h]

/-- Strict positivity of `stepLength A ℓ i j` in `ℝ≥0∞`. -/
theorem stepLength_pos {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (ℓ : Fin L) (i j : Fin N) : 0 < stepLength A ℓ i j := by
  by_cases h : 0 < A ℓ i j
  · rw [stepLength_of_pos h, ENNReal.ofReal_pos]; positivity
  · rw [stepLength_of_nonpos (not_lt.mp h)]; exact bot_lt_top

/-- `stepLength A ℓ i j < ⊤` if and only if `0 < A ℓ i j`. -/
theorem stepLength_lt_top_iff {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    {ℓ : Fin L} {i j : Fin N} : stepLength A ℓ i j < ⊤ ↔ 0 < A ℓ i j := by
  by_cases h : 0 < A ℓ i j <;> simp [stepLength, h]

/-- Reciprocal edge-length tensor entry `p_{ij}^{(ℓ)}`: `0` on `i = j`, `1 / A ℓ i j` when
`i ≠ j` and `0 < A ℓ i j`, and `⊤` otherwise. -/
noncomputable def edgeLength {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (ℓ : Fin L) (i j : Fin N) : ℝ≥0∞ :=
  if i = j then 0 else if 0 < A ℓ i j then ENNReal.ofReal (1 / A ℓ i j) else ⊤

/-- Definitional unfolding of `edgeLength`. -/
theorem edgeLength_def {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (ℓ : Fin L) (i j : Fin N) :
    edgeLength A ℓ i j =
      if i = j then 0 else if 0 < A ℓ i j then ENNReal.ofReal (1 / A ℓ i j) else ⊤ := rfl

/-- Diagonal entries of `edgeLength` vanish. -/
@[simp, grind =] theorem edgeLength_self {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (ℓ : Fin L) (i : Fin N) : edgeLength A ℓ i i = 0 := by simp [edgeLength_def]

/-- On off-diagonal pairs `i ≠ j`, `edgeLength A ℓ i j = stepLength A ℓ i j`. -/
theorem edgeLength_of_ne {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (ℓ : Fin L)
    {i j : Fin N} (hij : i ≠ j) : edgeLength A ℓ i j = stepLength A ℓ i j := by
  simp [edgeLength_def, stepLength, hij]

/-- Off-diagonal positive-weight formula for `edgeLength A ℓ i j`. -/
theorem edgeLength_of_pos {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    {ℓ : Fin L} {i j : Fin N} (hij : i ≠ j) (h : 0 < A ℓ i j) :
    edgeLength A ℓ i j = ENNReal.ofReal (1 / A ℓ i j) := by
  rw [edgeLength_of_ne A ℓ hij, stepLength_of_pos h]

/-- Off-diagonal nonpositive-weight value `edgeLength A ℓ i j = ⊤`. -/
theorem edgeLength_of_nonpos {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    {ℓ : Fin L} {i j : Fin N} (hij : i ≠ j) (h : A ℓ i j ≤ 0) : edgeLength A ℓ i j = ⊤ := by
  rw [edgeLength_of_ne A ℓ hij, stepLength_of_nonpos h]

/-- Strict positivity of off-diagonal entries `edgeLength A ℓ i j` (`i ≠ j`). -/
theorem edgeLength_pos_of_ne {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (ℓ : Fin L) {i j : Fin N} (hij : i ≠ j) : 0 < edgeLength A ℓ i j := by
  rw [edgeLength_of_ne A ℓ hij]; exact stepLength_pos A ℓ i j

/-- Upper bound `edgeLength A ℓ i j ≤ stepLength A ℓ i j` for all `i, j`. -/
theorem edgeLength_le_stepLength {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (ℓ : Fin L) (i j : Fin N) : edgeLength A ℓ i j ≤ stepLength A ℓ i j := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [edgeLength_of_ne A ℓ hij]

/-- Multiplex `1`-path length matrix entry `p_{ij}^1 = min_ℓ p_{ij}^{(ℓ)}`. -/
noncomputable def pathLengthOne {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) : ℝ≥0∞ :=
  if i = j then 0
  else if hL : 0 < L then
    Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ (fun ℓ : Fin L ↦ edgeLength A ℓ i j)
  else ⊤

/-- Definitional unfolding of `pathLengthOne`. -/
theorem pathLengthOne_def {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    pathLengthOne A i j =
      if i = j then 0
      else if hL : 0 < L then
        Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ (fun ℓ : Fin L ↦ edgeLength A ℓ i j)
      else ⊤ := rfl

/-- Diagonal entries of `pathLengthOne` vanish. -/
@[simp, grind =] theorem pathLengthOne_self {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) : pathLengthOne A i i = 0 := by simp [pathLengthOne_def]

/-- Minimum-over-layers expression for `pathLengthOne A i j` when `0 < L`. -/
theorem pathLengthOne_eq_inf'_of_pos {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (hL : 0 < L) (i j : Fin N) :
    pathLengthOne A i j =
      Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ (fun ℓ : Fin L ↦ edgeLength A ℓ i j) := by
  by_cases hij : i = j
  · subst hij; rw [pathLengthOne_self]
    exact le_antisymm bot_le
      ((Finset.inf'_le (fun ℓ ↦ edgeLength A ℓ i i) (Finset.mem_univ ⟨0, hL⟩)).trans (by simp))
  · simp [pathLengthOne_def, hij, hL]

/-- `pathLengthOne A i j ≤ edgeLength A ℓ i j` for every layer `ℓ`. -/
theorem pathLengthOne_le_edgeLength {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (ℓ : Fin L) (i j : Fin N) : pathLengthOne A i j ≤ edgeLength A ℓ i j := by
  rw [pathLengthOne_eq_inf'_of_pos A (Fin.pos ℓ)]
  exact Finset.inf'_le (fun m : Fin L ↦ edgeLength A m i j) (Finset.mem_univ ℓ)

/-- Strict positivity of off-diagonal `1`-path length entries `pathLengthOne A i j` (`i ≠ j`). -/
theorem pathLengthOne_pos_of_ne {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    {i j : Fin N} (hij : i ≠ j) : 0 < pathLengthOne A i j := by
  by_cases hL : 0 < L
  · rw [pathLengthOne_eq_inf'_of_pos A hL]
    exact (Finset.lt_inf'_iff _).mpr fun ℓ _ ↦ edgeLength_pos_of_ne A ℓ hij
  · simp [pathLengthOne_def, hij, hL]

end EdgeLengths

/-! ### 2. Layer-tracked multiplex walks and cycle deletion -/

section MultiplexWalks

/-- A directed walk in the multiplex network from vertex `i` to vertex `j`, given by a finite
sequence of intra-layer edges `(ℓ, u, v)` with `0 < A ℓ u v`. -/
inductive MultiplexWalk {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) :
    Fin N → Fin N → Type where
  | nil (i : Fin N) : MultiplexWalk A i i
  | cons {i u j : Fin N} (ℓ : Fin L) (h : 0 < A ℓ i u) (w : MultiplexWalk A u j) :
      MultiplexWalk A i j

/-- Number of intra-layer edges in a `MultiplexWalk`. -/
def MultiplexWalk.edgeCount {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} :
    ∀ {i j : Fin N}, MultiplexWalk A i j → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ w => w.edgeCount + 1

/-- Ordered list of vertices visited along a `MultiplexWalk`. -/
def MultiplexWalk.vertices {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} :
    ∀ {i j : Fin N}, MultiplexWalk A i j → List (Fin N)
  | i, _, .nil _ => [i]
  | i, _, .cons _ _ w => i :: w.vertices

/-- A `MultiplexWalk` with `k` edges visits `k + 1` vertices. -/
theorem MultiplexWalk.vertices_length {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} :
    ∀ {i j : Fin N} (w : MultiplexWalk A i j), w.vertices.length = w.edgeCount + 1
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ w => by
      simp [MultiplexWalk.vertices, MultiplexWalk.edgeCount, w.vertices_length]

/-- A walk with zero edges has coinciding endpoints. -/
theorem MultiplexWalk.eq_of_edgeCount_eq_zero {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} :
    ∀ {i j : Fin N} (w : MultiplexWalk A i j), w.edgeCount = 0 → i = j
  | _, _, .nil _, _ => rfl
  | _, _, .cons _ _ w, h => by simp [MultiplexWalk.edgeCount] at h

/-- Any walk between distinct vertices `i ≠ j` has at least one edge. -/
theorem MultiplexWalk.edgeCount_pos_of_ne {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    {i j : Fin N} (hij : i ≠ j) (w : MultiplexWalk A i j) : 0 < w.edgeCount :=
  Nat.pos_of_ne_zero fun h ↦ hij (w.eq_of_edgeCount_eq_zero h)

/-- Optional layer of the first edge of a `MultiplexWalk` (`none` if empty). -/
@[simp]
def MultiplexWalk.firstLayer? {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} :
    ∀ {i j : Fin N}, MultiplexWalk A i j → Option (Fin L)
  | _, _, .nil _ => none
  | _, _, .cons ℓ _ _ => some ℓ

/-- Optional layer of the last edge of a `MultiplexWalk` (`none` if empty). -/
@[simp]
def MultiplexWalk.lastLayer? {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} :
    ∀ {i j : Fin N}, MultiplexWalk A i j → Option (Fin L)
  | _, _, .nil _ => none
  | _, _, .cons ℓ _ w => some (w.lastLayer?.getD ℓ)

/-- `w.firstLayer?` is `some _` if and only if `0 < w.edgeCount`. -/
theorem MultiplexWalk.isSome_firstLayer?_iff {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} :
    ∀ {i j : Fin N} (w : MultiplexWalk A i j), w.firstLayer?.isSome ↔ 0 < w.edgeCount
  | _, _, .nil _ => by simp [MultiplexWalk.edgeCount]
  | _, _, .cons _ _ _ => by simp [MultiplexWalk.edgeCount]

/-- `w.lastLayer?` is `some _` if and only if `0 < w.edgeCount`. -/
theorem MultiplexWalk.isSome_lastLayer?_iff {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} :
    ∀ {i j : Fin N} (w : MultiplexWalk A i j), w.lastLayer?.isSome ↔ 0 < w.edgeCount
  | _, _, .nil _ => by simp [MultiplexWalk.edgeCount]
  | _, _, .cons _ _ _ => by simp [MultiplexWalk.edgeCount]

/-- Edge count of the empty walk vanishes. -/
theorem MultiplexWalk.edgeCount_nil {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} (i : Fin N) :
    (MultiplexWalk.nil (A := A) i).edgeCount = 0 := rfl

/-- Recursive edge count along `MultiplexWalk.cons`. -/
theorem MultiplexWalk.edgeCount_cons {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    {i u j : Fin N} (ℓ : Fin L) (h : 0 < A ℓ i u) (w : MultiplexWalk A u j) :
    (MultiplexWalk.cons ℓ h w).edgeCount = w.edgeCount + 1 := rfl

/-- First edge layer of the empty walk is `none`. -/
theorem MultiplexWalk.firstLayer?_nil {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} (i : Fin N) :
    (MultiplexWalk.nil (A := A) i).firstLayer? = none := rfl

/-- First edge layer along `MultiplexWalk.cons`. -/
theorem MultiplexWalk.firstLayer?_cons {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    {i u j : Fin N} (ℓ : Fin L) (h : 0 < A ℓ i u) (w : MultiplexWalk A u j) :
    (MultiplexWalk.cons ℓ h w).firstLayer? = some ℓ := rfl

/-- Inter-layer switch cost between two optional adjacent edge layers. -/
noncomputable def junctionCost {L : ℕ} (γ : ℝ) : Option (Fin L) → Option (Fin L) → ℝ≥0∞
  | some ℓ₁, some ℓ₂ => if ℓ₁ = ℓ₂ then 0 else switchCost γ
  | _, _ => 0

/-- Evaluation of `junctionCost` on two present edge layers `some ℓ₁` and `some ℓ₂`. -/
@[simp, grind =] theorem junctionCost_some_some {L : ℕ} (γ : ℝ) (ℓ₁ ℓ₂ : Fin L) :
    junctionCost γ (some ℓ₁) (some ℓ₂) = if ℓ₁ = ℓ₂ then 0 else switchCost γ := rfl

/-- `junctionCost` vanishes when the left optional layer is `none`. -/
@[simp] theorem junctionCost_none_left {L : ℕ} (γ : ℝ) (o : Option (Fin L)) :
    junctionCost γ none o = 0 := by cases o <;> rfl

/-- `junctionCost` vanishes when the right optional layer is `none`. -/
@[simp] theorem junctionCost_none_right {L : ℕ} (γ : ℝ) (o : Option (Fin L)) :
    junctionCost γ o none = 0 := by cases o <;> rfl

/-- `junctionCost` vanishes on identical optional layers. -/
@[simp] theorem junctionCost_self {L : ℕ} (γ : ℝ) (o : Option (Fin L)) :
    junctionCost γ o o = 0 := by cases o <;> simp

/-- Total length of a `MultiplexWalk`: sum of reciprocal intra-layer weights plus `switchCost γ`
at each consecutive layer transition. -/
noncomputable def walkLength {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} (γ : ℝ) :
    ∀ {i j : Fin N}, MultiplexWalk A i j → ℝ≥0∞
  | _, _, .nil _ => 0
  | i, _, .cons (u := u) ℓ _ w =>
      ENNReal.ofReal (1 / A ℓ i u) + junctionCost γ (some ℓ) w.firstLayer? + walkLength γ w

/-- Length of the empty walk vanishes. -/
@[simp, grind =] theorem walkLength_nil {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    (γ : ℝ) (i : Fin N) : walkLength γ (MultiplexWalk.nil (A := A) i) = 0 := rfl

/-- Recursive unfolding of `walkLength` along `MultiplexWalk.cons`. -/
@[simp, grind =] theorem walkLength_cons {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    (γ : ℝ) {i u j : Fin N} (ℓ : Fin L) (h : 0 < A ℓ i u) (w : MultiplexWalk A u j) :
    walkLength γ (MultiplexWalk.cons ℓ h w) =
      ENNReal.ofReal (1 / A ℓ i u) + junctionCost γ (some ℓ) w.firstLayer? + walkLength γ w := rfl

/-- Length of a single-edge `MultiplexWalk` equals `ENNReal.ofReal (1 / A ℓ i j)`. -/
theorem walkLength_singleton {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} (γ : ℝ)
    {i j : Fin N} (ℓ : Fin L) (h : 0 < A ℓ i j) :
    walkLength γ (MultiplexWalk.cons ℓ h (MultiplexWalk.nil j)) = ENNReal.ofReal (1 / A ℓ i j) := by
  simp

/-- Any walk has length at least the switching cost between its first and last edge layers. -/
theorem junctionCost_first_last_le_walkLength {N L : ℕ}
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} (γ : ℝ) :
    ∀ {i j : Fin N} (w : MultiplexWalk A i j),
      junctionCost γ w.firstLayer? w.lastLayer? ≤ walkLength γ w
  | _, _, .nil _ => by simp
  | _, _, .cons _ _ (.nil _) => by simp
  | _, _, .cons ℓ hpos (.cons ℓ' h' w') => by
      have ih := junctionCost_first_last_le_walkLength γ (.cons ℓ' h' w')
      dsimp only [MultiplexWalk.firstLayer?, MultiplexWalk.lastLayer?] at ih
      change junctionCost γ (some ℓ) (some (w'.lastLayer?.getD ℓ')) ≤
        ENNReal.ofReal (1 / A ℓ _ _) + junctionCost γ (some ℓ) (some ℓ') +
          walkLength γ (.cons ℓ' h' w')
      by_cases hℓb : ℓ = w'.lastLayer?.getD ℓ'
      · rw [hℓb]; simp
      · by_cases hℓℓ' : ℓ = ℓ'
        · subst hℓℓ'; simp only [junctionCost_some_some, hℓb, ↓reduceIte] at ih ⊢
          exact le_trans ih le_add_self
        · simp only [junctionCost_some_some, hℓb, hℓℓ', ↓reduceIte]
          exact le_trans le_add_self le_self_add

/-- Concatenation of two compatible `MultiplexWalk`s. -/
def MultiplexWalk.append {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} :
    ∀ {i h j : Fin N}, MultiplexWalk A i h → MultiplexWalk A h j → MultiplexWalk A i j
  | _, _, _, .nil _, w₂ => w₂
  | _, _, _, .cons ℓ hp w₁, w₂ => .cons ℓ hp (w₁.append w₂)

/-- The edge count of a concatenated walk is the sum of the edge counts. -/
@[simp]
theorem MultiplexWalk.edgeCount_append {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} :
    ∀ {i h j : Fin N} (w₁ : MultiplexWalk A i h) (w₂ : MultiplexWalk A h j),
      (w₁.append w₂).edgeCount = w₁.edgeCount + w₂.edgeCount
  | _, _, _, .nil _, _ => by simp [MultiplexWalk.append, MultiplexWalk.edgeCount]
  | _, _, _, .cons _ _ w₁, w₂ => by
      simp [MultiplexWalk.append, MultiplexWalk.edgeCount, w₁.edgeCount_append w₂]; ring

/-- The first edge layer of `w₁.append w₂` equals `w₁.firstLayer?` when `w₁` is nonempty. -/
theorem MultiplexWalk.firstLayer?_append_of_pos {N L : ℕ}
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} :
    ∀ {i h j : Fin N} (w₁ : MultiplexWalk A i h) (w₂ : MultiplexWalk A h j),
      0 < w₁.edgeCount → (w₁.append w₂).firstLayer? = w₁.firstLayer?
  | _, _, _, .nil _, _, h => absurd h (Nat.lt_irrefl 0)
  | _, _, _, .cons _ _ _, _, _ => rfl

/-- The last edge layer of `w₁.append w₂` equals `w₂.lastLayer?` when `w₂` is nonempty. -/
theorem MultiplexWalk.lastLayer?_append_of_pos {N L : ℕ}
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} :
    ∀ {i h j : Fin N} (w₁ : MultiplexWalk A i h) (w₂ : MultiplexWalk A h j),
      0 < w₂.edgeCount → (w₁.append w₂).lastLayer? = w₂.lastLayer?
  | _, _, _, .nil _, _, _ => rfl
  | _, _, _, .cons ℓ hp w₁, w₂, hw₂ => by
      have ih := w₁.lastLayer?_append_of_pos w₂ hw₂
      obtain ⟨b, hb⟩ : ∃ b, w₂.lastLayer? = some b :=
        Option.isSome_iff_exists.mp ((w₂.isSome_lastLayer?_iff).mpr hw₂)
      simp only [MultiplexWalk.append, MultiplexWalk.lastLayer?, ih, hb, Option.getD_some]

/-- Length of a concatenated walk splits cleanly at the junction layer switch. -/
theorem walkLength_append {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} (γ : ℝ) :
    ∀ {i h j : Fin N} (w₁ : MultiplexWalk A i h) (w₂ : MultiplexWalk A h j),
      walkLength γ (w₁.append w₂) =
        walkLength γ w₁ + junctionCost γ w₁.lastLayer? w₂.firstLayer? + walkLength γ w₂
  | _, _, _, .nil _, w₂ => by simp [MultiplexWalk.append]
  | _, _, _, .cons ℓ hp (.nil _), w₂ => by simp [MultiplexWalk.append, add_assoc]
  | _, _, _, .cons ℓ hp (.cons ℓ₁ hp₁ w₁'), w₂ => by
      have ih := walkLength_append γ (.cons ℓ₁ hp₁ w₁') w₂
      simp only [MultiplexWalk.append, walkLength_cons, MultiplexWalk.firstLayer?,
        MultiplexWalk.lastLayer?, Option.getD_some] at ih ⊢
      rw [ih]; ring

/-- Appending a single intra-layer edge on the right of a walk. -/
def MultiplexWalk.snoc {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    {i h j : Fin N} (w : MultiplexWalk A i h) (ℓ : Fin L) (hp : 0 < A ℓ h j) :
    MultiplexWalk A i j := w.append (.cons ℓ hp (.nil j))

/-- Appending a single edge increases `edgeCount` by one. -/
@[simp]
theorem MultiplexWalk.edgeCount_snoc {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    {i h j : Fin N} (w : MultiplexWalk A i h) (ℓ : Fin L) (hp : 0 < A ℓ h j) :
    (w.snoc ℓ hp).edgeCount = w.edgeCount + 1 := by
  simp [MultiplexWalk.snoc, MultiplexWalk.edgeCount]

/-- The last edge layer of `w.snoc ℓ hp` is `some ℓ`. -/
@[simp]
theorem MultiplexWalk.lastLayer?_snoc {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    {i h j : Fin N} (w : MultiplexWalk A i h) (ℓ : Fin L) (hp : 0 < A ℓ h j) :
    (w.snoc ℓ hp).lastLayer? = some ℓ :=
  (w.lastLayer?_append_of_pos (.cons ℓ hp (.nil j)) (by simp [MultiplexWalk.edgeCount])).trans rfl

/-- Total length of `w.snoc ℓ hp` splits at the junction preceding layer `ℓ`. -/
theorem walkLength_snoc {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} (γ : ℝ)
    {i h j : Fin N} (w : MultiplexWalk A i h) (ℓ : Fin L) (hp : 0 < A ℓ h j) :
    walkLength γ (w.snoc ℓ hp) =
      walkLength γ w + junctionCost γ w.lastLayer? (some ℓ) + ENNReal.ofReal (1 / A ℓ h j) := by
  rw [MultiplexWalk.snoc, walkLength_append, walkLength_singleton]; rfl

/-- Deleting a nonempty sub-cycle `c : MultiplexWalk A v v` never increases total walk length,
even in the presence of layer-switching costs. -/
theorem walkLength_append_le_append_cycle_append {N L : ℕ}
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} (γ : ℝ)
    {i v j : Fin N} (w₁ : MultiplexWalk A i v) (c : MultiplexWalk A v v)
    (hc : 0 < c.edgeCount) (w₂ : MultiplexWalk A v j) :
    walkLength γ (w₁.append w₂) ≤ walkLength γ (w₁.append (c.append w₂)) := by
  rw [walkLength_append, walkLength_append, walkLength_append, c.firstLayer?_append_of_pos w₂ hc]
  have hmid : junctionCost γ w₁.lastLayer? w₂.firstLayer? ≤
      junctionCost γ w₁.lastLayer? c.firstLayer? + walkLength γ c +
        junctionCost γ c.lastLayer? w₂.firstLayer? := by
    cases ho1 : w₁.lastLayer? with
    | none => simp
    | some ℓ₁ =>
        cases ho2 : w₂.firstLayer? with
        | none => simp
        | some ℓ₂ =>
            by_cases h12 : ℓ₁ = ℓ₂
            · subst h12; simp
            · obtain ⟨a, ha⟩ : ∃ a, c.firstLayer? = some a :=
                Option.isSome_iff_exists.mp ((c.isSome_firstLayer?_iff).mpr hc)
              obtain ⟨b, hb⟩ : ∃ b, c.lastLayer? = some b :=
                Option.isSome_iff_exists.mp ((c.isSome_lastLayer?_iff).mpr hc)
              have hj := junctionCost_first_last_le_walkLength γ c
              rw [ha, hb] at hj ⊢
              simp only [junctionCost_some_some, h12, ↓reduceIte]
              by_cases h1a : ℓ₁ = a
              · by_cases hab : a = b
                · have hb2 : b ≠ ℓ₂ := fun h ↦ h12 (h1a.trans (hab.trans h))
                  simp only [hb2, ↓reduceIte]; exact le_add_self
                · simp only [junctionCost_some_some, hab, ↓reduceIte] at hj
                  exact le_trans hj (le_trans le_add_self le_self_add)
              · simp only [h1a, ↓reduceIte]; exact le_trans le_self_add le_self_add
  calc walkLength γ w₁ + junctionCost γ w₁.lastLayer? w₂.firstLayer? + walkLength γ w₂
      ≤ walkLength γ w₁ +
          (junctionCost γ w₁.lastLayer? c.firstLayer? + walkLength γ c +
            junctionCost γ c.lastLayer? w₂.firstLayer?) + walkLength γ w₂ := by gcongr
    _ = walkLength γ w₁ + junctionCost γ w₁.lastLayer? c.firstLayer? +
          (walkLength γ c + junctionCost γ c.lastLayer? w₂.firstLayer? + walkLength γ w₂) := by
        ring

private lemma exists_split_at_mem {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} :
    ∀ {i j v : Fin N} (w : MultiplexWalk A i j), v ∈ w.vertices →
      ∃ (w₁ : MultiplexWalk A i v) (w₂ : MultiplexWalk A v j),
        w = w₁.append w₂ ∧ w₁.edgeCount + w₂.edgeCount = w.edgeCount
  | _, _, _, .nil _, hv => by
      simp only [MultiplexWalk.vertices, List.mem_singleton] at hv
      subst hv; exact ⟨.nil _, .nil _, rfl, rfl⟩
  | _, _, _, .cons ℓ hp w', hv => by
      simp only [MultiplexWalk.vertices, List.mem_cons] at hv
      rcases hv with rfl | hv'
      · exact ⟨.nil _, .cons ℓ hp w', rfl, by simp [MultiplexWalk.edgeCount]⟩
      · obtain ⟨w₁', w₂, hw', _⟩ := exists_split_at_mem w' hv'
        refine ⟨.cons ℓ hp w₁', w₂, by simp [MultiplexWalk.append, hw'], ?_⟩
        simp only [MultiplexWalk.edgeCount]; omega

private lemma exists_cycle_split_of_not_nodup {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} :
    ∀ {i j : Fin N} (w : MultiplexWalk A i j), ¬ w.vertices.Nodup →
      ∃ (v : Fin N) (w₁ : MultiplexWalk A i v) (c : MultiplexWalk A v v)
        (w₂ : MultiplexWalk A v j),
        0 < c.edgeCount ∧ w₁.edgeCount + w₂.edgeCount < w.edgeCount ∧
          w = w₁.append (c.append w₂)
  | i, _, .nil _, hdup => absurd (List.nodup_singleton i) hdup
  | i, j, .cons ℓ hp w', hdup => by
      rw [MultiplexWalk.vertices, List.nodup_cons, not_and] at hdup
      by_cases himem : i ∈ w'.vertices
      · obtain ⟨w₁', w₂, hw', hcnt⟩ := exists_split_at_mem w' himem
        refine ⟨i, .nil i, .cons ℓ hp w₁', w₂, by simp [MultiplexWalk.edgeCount], ?_, ?_⟩
        · simp only [MultiplexWalk.edgeCount]; omega
        · simp [MultiplexWalk.append, hw']
      · obtain ⟨v, w₁', c, w₂, hc, hcnt, hw'⟩ := exists_cycle_split_of_not_nodup w' (hdup himem)
        refine ⟨v, .cons ℓ hp w₁', c, w₂, hc, ?_, ?_⟩
        · simp only [MultiplexWalk.edgeCount]; omega
        · simp [MultiplexWalk.append, hw']

/-- Every `MultiplexWalk` can be shortened (by iteratively deleting cycles) to a simple walk
without repeated vertices, hence with at most `N - 1` intra-layer edges and weakly smaller length.
-/
theorem exists_simple_walk_le {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} (γ : ℝ) :
    ∀ {i j : Fin N} (w : MultiplexWalk A i j),
      ∃ w' : MultiplexWalk A i j,
        w'.vertices.Nodup ∧ w'.edgeCount ≤ N - 1 ∧ w'.edgeCount ≤ w.edgeCount ∧
          walkLength γ w' ≤ walkLength γ w
  | i, j, w => by
      have aux : ∀ k : ℕ, ∀ (w : MultiplexWalk A i j), w.edgeCount ≤ k →
          ∃ w' : MultiplexWalk A i j,
            w'.vertices.Nodup ∧ w'.edgeCount ≤ w.edgeCount ∧ walkLength γ w' ≤ walkLength γ w := by
        intro k; induction k with
        | zero =>
            intro w hw
            have h0 : w.edgeCount = 0 := Nat.le_zero.mp hw
            have hnodup : w.vertices.Nodup := by
              cases w with
              | nil => exact List.nodup_singleton _
              | cons => simp [MultiplexWalk.edgeCount] at h0
            exact ⟨w, hnodup, le_rfl, le_rfl⟩
        | succ k ih =>
            intro w hw
            by_cases hnodup : w.vertices.Nodup
            · exact ⟨w, hnodup, le_rfl, le_rfl⟩
            · obtain ⟨_, w₁, c, w₂, hc, hcnt, hw_eq⟩ := exists_cycle_split_of_not_nodup w hnodup
              let w_short : MultiplexWalk A i j := w₁.append w₂
              have hshort_lt : w_short.edgeCount < w.edgeCount := by
                simpa [w_short, MultiplexWalk.edgeCount_append] using hcnt
              obtain ⟨w', hw'_nodup, hw'_cnt, hw'_len⟩ := ih w_short (by omega)
              refine ⟨w', hw'_nodup, hw'_cnt.trans hshort_lt.le, hw'_len.trans ?_⟩
              rw [hw_eq]; exact walkLength_append_le_append_cycle_append γ w₁ c hc w₂
      obtain ⟨w', hw'_nodup, hw'_cnt, hw'_len⟩ := aux w.edgeCount w le_rfl
      have hcard : w'.edgeCount + 1 ≤ N := by
        rw [← w'.vertices_length]; simpa [Fintype.card_fin] using hw'_nodup.length_le_card
      exact ⟨w', hw'_nodup, by omega, hw'_cnt, hw'_len⟩

end MultiplexWalks

/-! ### 3. Faithful layer-tracked K-path length DP and walk equivalence -/

section PathLengthDP

/-- Layer-tracked dynamic programming value: minimum length of a nonempty multiplex walk from `i`
to `j` using at most `k` intra-layer edges whose last edge lies in layer `ℓ`. -/
noncomputable def dpLayerLen {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    ℕ → Fin N → Fin N → Fin L → ℝ≥0∞
  | 0, _, _, _ => ⊤
  | k + 1, i, j, ℓ =>
      min (dpLayerLen A γ k i j ℓ)
        (min (stepLength A ℓ i j)
          (Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ fun h : Fin N ↦
            Finset.univ.inf' ⟨ℓ, Finset.mem_univ ℓ⟩ fun ℓ' : Fin L ↦
              dpLayerLen A γ k i h ℓ' +
                (if ℓ' = ℓ then 0 else switchCost γ) +
                stepLength A ℓ h j))

/-- Base value `dpLayerLen A γ 0 i j ℓ = ⊤`. -/
@[simp]
theorem dpLayerLen_zero {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (i j : Fin N) (ℓ : Fin L) : dpLayerLen A γ 0 i j ℓ = ⊤ := rfl

/-- Recursive dynamic-programming step for `dpLayerLen A γ (k + 1) i j ℓ`. -/
theorem dpLayerLen_succ {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (k : ℕ) (i j : Fin N) (ℓ : Fin L) :
    dpLayerLen A γ (k + 1) i j ℓ =
      min (dpLayerLen A γ k i j ℓ)
        (min (stepLength A ℓ i j)
          (Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ fun h : Fin N ↦
            Finset.univ.inf' ⟨ℓ, Finset.mem_univ ℓ⟩ fun ℓ' : Fin L ↦
              dpLayerLen A γ k i h ℓ' +
                (if ℓ' = ℓ then 0 else switchCost γ) +
                stepLength A ℓ h j)) := rfl

/-- At `k = 1`, `dpLayerLen A γ 1 i j ℓ` equals `stepLength A ℓ i j`. -/
@[simp]
theorem dpLayerLen_one {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (i j : Fin N) (ℓ : Fin L) : dpLayerLen A γ 1 i j ℓ = stepLength A ℓ i j := by
  rw [dpLayerLen_succ]
  have hinf : (Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ fun h : Fin N ↦
      Finset.univ.inf' ⟨ℓ, Finset.mem_univ ℓ⟩ fun ℓ' : Fin L ↦
        dpLayerLen A γ 0 i h ℓ' + (if ℓ' = ℓ then 0 else switchCost γ) +
          stepLength A ℓ h j) = ⊤ :=
    le_antisymm le_top (Finset.le_inf' _ _ fun _ _ ↦ Finset.le_inf' _ _ fun _ _ ↦ by simp)
  rw [dpLayerLen_zero, hinf]; simp

/-- `dpLayerLen A γ k i j ℓ` is antitone in the step budget `k`. -/
theorem dpLayerLen_antitone {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (i j : Fin N) (ℓ : Fin L) :
    dpLayerLen A γ k₂ i j ℓ ≤ dpLayerLen A γ k₁ i j ℓ := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => refine le_trans ?_ ih; rw [dpLayerLen_succ]; exact min_le_left _ _

/-- Strict positivity `0 < dpLayerLen A γ k i j ℓ` in `ℝ≥0∞`. -/
theorem dpLayerLen_pos {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    ∀ (k : ℕ) (i j : Fin N) (ℓ : Fin L), 0 < dpLayerLen A γ k i j ℓ
  | 0, _, _, _ => by simp
  | k + 1, i, j, ℓ => by
      rw [dpLayerLen_succ, lt_min_iff, lt_min_iff]
      refine ⟨dpLayerLen_pos A γ k i j ℓ, stepLength_pos A ℓ i j, (Finset.lt_inf'_iff _).mpr ?_⟩
      intro h _
      exact (Finset.lt_inf'_iff _).mpr fun ℓ' _ ↦
        lt_of_lt_of_le (stepLength_pos A ℓ h j) le_add_self

private lemma decompose_snoc_of_two_le {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} :
    ∀ {i j : Fin N} (w : MultiplexWalk A i j), 2 ≤ w.edgeCount →
      ∃ (h : Fin N) (ℓ : Fin L) (hp : 0 < A ℓ h j) (w' : MultiplexWalk A i h),
        0 < w'.edgeCount ∧ w'.edgeCount + 1 = w.edgeCount ∧ w = w'.snoc ℓ hp
  | _, _, .nil _, h => by simp [MultiplexWalk.edgeCount] at h
  | _, _, .cons _ _ (.nil _), h => by simp [MultiplexWalk.edgeCount] at h
  | _, _, .cons (u := u) ℓ₁ hp₁ (.cons ℓ₂ hp₂ (.nil _)), _ =>
      ⟨u, ℓ₂, hp₂, .cons ℓ₁ hp₁ (.nil u), by simp [MultiplexWalk.edgeCount], rfl, rfl⟩
  | _, _, .cons ℓ₁ hp₁ (.cons ℓ₂ hp₂ (.cons ℓ₃ hp₃ w)), _ => by
      have hw : 2 ≤ (MultiplexWalk.cons ℓ₂ hp₂ (.cons ℓ₃ hp₃ w)).edgeCount := by
        simp [MultiplexWalk.edgeCount]
      obtain ⟨h', ℓ, hp, w', hw'_pos, hw'_cnt, hw_eq⟩ :=
        decompose_snoc_of_two_le (.cons ℓ₂ hp₂ (.cons ℓ₃ hp₃ w)) hw
      refine ⟨h', ℓ, hp, .cons ℓ₁ hp₁ w', by simp [MultiplexWalk.edgeCount], ?_, ?_⟩
      · simp only [MultiplexWalk.edgeCount] at hw'_cnt ⊢; exact congrArg (· + 1) hw'_cnt
      · exact congrArg (MultiplexWalk.cons ℓ₁ hp₁) hw_eq

/-- Any `MultiplexWalk` from `i` to `j` of at most `k` edges ending in layer `ℓ` has length at
least `dpLayerLen A γ k i j ℓ`. -/
theorem dpLayerLen_le_walkLength {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} (γ : ℝ) :
    ∀ (k : ℕ) {i j : Fin N} (ℓ : Fin L) (w : MultiplexWalk A i j),
      w.edgeCount ≤ k → w.lastLayer? = some ℓ → dpLayerLen A γ k i j ℓ ≤ walkLength γ w
  | 0, _, _, ℓ, w, hk, hlast => by
      have h0 : w.edgeCount = 0 := Nat.le_zero.mp hk
      exact absurd ((w.isSome_lastLayer?_iff).mp (by simp [hlast])) (by simp [h0])
  | k + 1, i, j, ℓ, w, hk, hlast => by
      by_cases hk' : w.edgeCount ≤ k
      · exact (dpLayerLen_antitone A γ (Nat.le_succ k) i j ℓ).trans
          (dpLayerLen_le_walkLength γ k ℓ w hk' hlast)
      · by_cases h1 : w.edgeCount = 1
        · cases w with
          | nil => simp [MultiplexWalk.edgeCount] at h1
          | cons ℓ₁ hp₁ w₁ =>
              cases w₁ with
              | nil =>
                  have hℓ : ℓ₁ = ℓ := by simpa using hlast
                  subst hℓ
                  rw [dpLayerLen_succ, walkLength_singleton, ← stepLength_of_pos hp₁]
                  exact min_le_of_right_le (min_le_left _ _)
              | cons => simp [MultiplexWalk.edgeCount] at h1
        · have hpos : 0 < w.edgeCount := (w.isSome_lastLayer?_iff).mp (by simp [hlast])
          obtain ⟨h, ℓ₂, hp₂, w', hw'_pos, hw'_cnt, hw_eq⟩ := decompose_snoc_of_two_le w (by omega)
          have hℓ : ℓ₂ = ℓ :=
            Option.some.inj (by rw [← hlast, hw_eq]; exact (w'.lastLayer?_snoc ℓ₂ hp₂).symm)
          subst hℓ
          obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ', w'.lastLayer? = some ℓ' :=
            Option.isSome_iff_exists.mp ((w'.isSome_lastLayer?_iff).mpr hw'_pos)
          have ih := dpLayerLen_le_walkLength γ k ℓ' w' (by omega) hℓ'
          rw [hw_eq, walkLength_snoc, hℓ', junctionCost_some_some, dpLayerLen_succ,
            ← stepLength_of_pos hp₂]
          refine min_le_of_right_le (min_le_of_right_le ?_)
          refine le_trans (Finset.inf'_le _ (Finset.mem_univ h))
            (le_trans (Finset.inf'_le _ (Finset.mem_univ ℓ')) ?_)
          gcongr

private lemma exists_walk_of_dpLayerLen_lt_top {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    (γ : ℝ) :
    ∀ (k : ℕ) {i j : Fin N} (ℓ : Fin L), dpLayerLen A γ k i j ℓ < ⊤ →
      ∃ w : MultiplexWalk A i j,
        w.edgeCount ≤ k ∧ w.lastLayer? = some ℓ ∧ walkLength γ w ≤ dpLayerLen A γ k i j ℓ
  | 0, _, _, _, hlt => by simp at hlt
  | k + 1, i, j, ℓ, hlt => by
      rw [dpLayerLen_succ] at hlt ⊢
      set a := dpLayerLen A γ k i j ℓ
      set b := stepLength A ℓ i j
      set f : Fin N → ℝ≥0∞ := fun h ↦
        Finset.univ.inf' ⟨ℓ, Finset.mem_univ ℓ⟩ fun ℓ' : Fin L ↦
          dpLayerLen A γ k i h ℓ' + (if ℓ' = ℓ then 0 else switchCost γ) + stepLength A ℓ h j
      set c := Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ f
      rcases le_total a (min b c) with ha | hbc
      · rw [min_eq_left ha] at hlt ⊢
        obtain ⟨w, hw_cnt, hw_last, hw_len⟩ := exists_walk_of_dpLayerLen_lt_top γ k ℓ hlt
        exact ⟨w, hw_cnt.trans (Nat.le_succ k), hw_last, hw_len⟩
      · rw [min_eq_right hbc] at hlt ⊢
        rcases le_total b c with hb | hc
        · rw [min_eq_left hb] at hlt ⊢
          have hpos : 0 < A ℓ i j := stepLength_lt_top_iff.mp hlt
          refine ⟨.cons ℓ hpos (.nil j), Nat.le_add_left 1 k, by simp, ?_⟩
          dsimp only [b]; rw [walkLength_singleton, stepLength_of_pos hpos]
        · rw [min_eq_right hc] at hlt ⊢
          obtain ⟨h, _, hh⟩ := Finset.exists_mem_eq_inf' ⟨i, Finset.mem_univ i⟩ f
          let g : Fin L → ℝ≥0∞ := fun ℓ' ↦
            dpLayerLen A γ k i h ℓ' + (if ℓ' = ℓ then 0 else switchCost γ) + stepLength A ℓ h j
          obtain ⟨ℓ', _, hℓ'⟩ := Finset.exists_mem_eq_inf' ⟨ℓ, Finset.mem_univ ℓ⟩ g
          have hterm : c = g ℓ' := hh.trans hℓ'
          rw [hterm] at hlt ⊢
          have hdp_lt : dpLayerLen A γ k i h ℓ' < ⊤ :=
            lt_of_le_of_lt (le_trans le_self_add le_self_add) hlt
          have hpos : 0 < A ℓ h j := stepLength_lt_top_iff.mp (lt_of_le_of_lt le_add_self hlt)
          obtain ⟨w', hw'_cnt, hw'_last, hw'_len⟩ := exists_walk_of_dpLayerLen_lt_top γ k ℓ' hdp_lt
          refine ⟨w'.snoc ℓ hpos, by rw [w'.edgeCount_snoc]; omega, w'.lastLayer?_snoc ℓ hpos, ?_⟩
          rw [walkLength_snoc, hw'_last, junctionCost_some_some, ← stepLength_of_pos hpos]
          dsimp only [g]; gcongr

/-- `dpLayerLen A γ k i j ℓ` equals the infimum of `walkLength γ w` over all walks from `i` to `j`
with at most `k` intra-layer edges whose last edge lies in layer `ℓ`. -/
theorem dpLayerLen_eq_iInf_walkLength {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (k : ℕ) (i j : Fin N) (ℓ : Fin L) :
    dpLayerLen A γ k i j ℓ =
      ⨅ (w : MultiplexWalk A i j) (_ : w.edgeCount ≤ k) (_ : w.lastLayer? = some ℓ),
        walkLength γ w := by
  refine le_antisymm (le_iInf fun w ↦ le_iInf fun hw ↦ le_iInf fun hlast ↦
      dpLayerLen_le_walkLength γ k ℓ w hw hlast) ?_
  by_cases htop : dpLayerLen A γ k i j ℓ = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨w, hw_cnt, hw_last, hw_len⟩ :=
      exists_walk_of_dpLayerLen_lt_top γ k ℓ (lt_top_iff_ne_top.mpr htop)
    exact (iInf_le_of_le w (iInf_le_of_le hw_cnt (iInf_le _ hw_last))).trans hw_len

/-- Entry `p_{ij}^K` of the multiplex `K`-path length matrix `P^K(γ)`: `0` on the diagonal `i = j`,
`⊤` when `K = 0` or `L = 0` off the diagonal, and `min_ℓ dpLayerLen A γ K i j ℓ` otherwise. -/
noncomputable def pathLength {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (K : ℕ) (i j : Fin N) : ℝ≥0∞ :=
  if i = j then 0
  else if K = 0 then ⊤
  else if hL : 0 < L then
    Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ (fun ℓ : Fin L ↦ dpLayerLen A γ K i j ℓ)
  else ⊤

/-- Definitional unfolding of `pathLength`. -/
theorem pathLength_def {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (K : ℕ) (i j : Fin N) :
    pathLength A γ K i j =
      if i = j then 0
      else if K = 0 then ⊤
      else if hL : 0 < L then
        Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ (fun ℓ : Fin L ↦ dpLayerLen A γ K i j ℓ)
      else ⊤ := rfl

/-- Diagonal entries of `pathLength` vanish. -/
@[simp, grind =] theorem pathLength_self {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (K : ℕ) (i : Fin N) : pathLength A γ K i i = 0 := by simp [pathLength_def]

/-- Off-diagonal entries of `pathLength A γ 0` equal `⊤`. -/
theorem pathLength_zero_of_ne {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    {i j : Fin N} (hij : i ≠ j) : pathLength A γ 0 i j = ⊤ := by simp [pathLength_def, hij]

/-- Off-diagonal positive-budget formula for `pathLength A γ K i j`. -/
theorem pathLength_of_ne_of_pos {N L K : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    {i j : Fin N} (hij : i ≠ j) (hK : K ≠ 0) (hL : 0 < L) :
    pathLength A γ K i j =
      Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ (fun ℓ : Fin L ↦ dpLayerLen A γ K i j ℓ) := by
  rw [pathLength_def]; split_ifs <;> first | contradiction | rfl

/-- At `K = 1`, `pathLength A γ 1 i j` equals `pathLengthOne A i j`. -/
theorem pathLength_one {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (i j : Fin N) : pathLength A γ 1 i j = pathLengthOne A i j := by
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hL : 0 < L
    · rw [pathLength_of_ne_of_pos A γ hij one_ne_zero hL, pathLengthOne_eq_inf'_of_pos A hL]
      refine Finset.inf'_congr ⟨⟨0, hL⟩, Finset.mem_univ _⟩ rfl fun ℓ _ ↦ ?_
      rw [dpLayerLen_one, edgeLength_of_ne A ℓ hij]
    · simp [pathLength_def, pathLengthOne_def, hij, hL]

/-- Off-diagonal entries `pathLength A γ K i j` (`i ≠ j`) are strictly positive. -/
theorem pathLength_pos_of_ne {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (K : ℕ) {i j : Fin N} (hij : i ≠ j) : 0 < pathLength A γ K i j := by
  by_cases hK : K = 0
  · subst hK; rw [pathLength_zero_of_ne A γ hij]; exact bot_lt_top
  · by_cases hL : 0 < L
    · rw [pathLength_of_ne_of_pos A γ hij hK hL]
      exact (Finset.lt_inf'_iff _).mpr fun ℓ _ ↦ dpLayerLen_pos A γ K i j ℓ
    · simp [pathLength_def, hij, hK, hL]

/-- `pathLength A γ K i j ≤ dpLayerLen A γ K i j ℓ` for every layer `ℓ`. -/
theorem pathLength_le_dpLayerLen {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (K : ℕ) (i j : Fin N) (ℓ : Fin L) : pathLength A γ K i j ≤ dpLayerLen A γ K i j ℓ := by
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hK : K = 0
    · subst hK; simp
    · rw [pathLength_of_ne_of_pos A γ hij hK (Fin.pos ℓ)]
      exact Finset.inf'_le (fun m : Fin L ↦ dpLayerLen A γ K i j m) (Finset.mem_univ ℓ)

/-- `pathLength A γ K i j` is antitone in the step budget `K`. -/
theorem pathLength_antitone {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (i j : Fin N) : pathLength A γ K₂ i j ≤ pathLength A γ K₁ i j := by
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hK₁ : K₁ = 0
    · subst hK₁; rw [pathLength_zero_of_ne A γ hij]; exact le_top
    · have hK₂ : K₂ ≠ 0 := by omega
      by_cases hL : 0 < L
      · rw [pathLength_of_ne_of_pos A γ hij hK₁ hL, pathLength_of_ne_of_pos A γ hij hK₂ hL]
        exact Finset.le_inf' _ _ fun ℓ _ ↦ (Finset.inf'_le (fun m ↦ dpLayerLen A γ K₂ i j m)
          (Finset.mem_univ ℓ)).trans (dpLayerLen_antitone A γ hK i j ℓ)
      · simp [pathLength_def, hij, hK₁, hK₂, hL]

private lemma exists_walk_of_pathLength_lt_top {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) {i j : Fin N} (hlt : pathLength A γ K i j < ⊤) :
    ∃ w : MultiplexWalk A i j, w.edgeCount ≤ K ∧ walkLength γ w ≤ pathLength A γ K i j := by
  by_cases hij : i = j
  · subst hij; exact ⟨.nil i, Nat.zero_le K, by simp⟩
  · by_cases hK : K = 0
    · subst hK; simp [pathLength_zero_of_ne A γ hij] at hlt
    · by_cases hL : 0 < L
      · rw [pathLength_of_ne_of_pos A γ hij hK hL] at hlt ⊢
        obtain ⟨ℓ, _, hℓ⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
          (fun m : Fin L ↦ dpLayerLen A γ K i j m)
        obtain ⟨w, hw_cnt, _, hw_len⟩ := exists_walk_of_dpLayerLen_lt_top γ K ℓ (hℓ ▸ hlt)
        exact ⟨w, hw_cnt, hw_len.trans hℓ.symm.le⟩
      · simp [pathLength_def, hij, hK, hL] at hlt

/-- **Walk-infimum characterization of `pathLength`**: `pathLength A γ K i j` equals the exact
infimum of `walkLength γ w` over all `MultiplexWalk`s from `i` to `j` with at most `K`
intra-layer edges. -/
theorem pathLength_eq_iInf_walkLength {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) (i j : Fin N) :
    pathLength A γ K i j =
      ⨅ (w : MultiplexWalk A i j) (_ : w.edgeCount ≤ K), walkLength γ w := by
  refine le_antisymm (le_iInf fun w ↦ le_iInf fun hw ↦ ?_) ?_
  · by_cases hij : i = j
    · subst hij; simp
    · obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin L, w.lastLayer? = some ℓ :=
        Option.isSome_iff_exists.mp ((w.isSome_lastLayer?_iff).mpr (w.edgeCount_pos_of_ne hij))
      exact (pathLength_le_dpLayerLen A γ K i j ℓ).trans (dpLayerLen_le_walkLength γ K ℓ w hw hℓ)
  · by_cases htop : pathLength A γ K i j = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨w, hw_cnt, hw_len⟩ :=
        exists_walk_of_pathLength_lt_top A γ K (lt_top_iff_ne_top.mpr htop)
      exact (iInf_le_of_le w (iInf_le _ hw_cnt)).trans hw_len

/-- For any `K ≥ N - 1`, `pathLength A γ K i j` stabilizes to `pathLength A γ (N - 1) i j` (i.e.,
`P^K = P^{N-1}`). -/
theorem pathLength_eq_pathLength_pred {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) {K : ℕ} (hK : N - 1 ≤ K) (i j : Fin N) :
    pathLength A γ K i j = pathLength A γ (N - 1) i j := by
  refine le_antisymm (pathLength_antitone A γ hK i j) ?_
  rw [pathLength_eq_iInf_walkLength, pathLength_eq_iInf_walkLength]
  refine le_iInf fun w ↦ le_iInf fun _ ↦ ?_
  obtain ⟨w', _, hw'_pred, _, hw'_len⟩ := exists_simple_walk_le γ w
  exact (iInf_le_of_le w' (iInf_le _ hw'_pred)).trans hw'_len

/-- For `K ≥ N - 1`, `pathLength A γ K i j` equals the unbounded infimum of `walkLength γ w` over
all `MultiplexWalk`s from `i` to `j`. -/
theorem pathLength_eq_iInf_walkLength_unbounded {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) {K : ℕ} (hK : N - 1 ≤ K) (i j : Fin N) :
    pathLength A γ K i j = ⨅ w : MultiplexWalk A i j, walkLength γ w := by
  refine le_antisymm ?_
    (by rw [pathLength_eq_iInf_walkLength]; exact le_iInf fun w ↦ le_iInf fun _ ↦ iInf_le _ w)
  rw [pathLength_eq_iInf_walkLength]
  refine le_iInf fun w ↦ ?_
  obtain ⟨w', _, hw'_pred, _, hw'_len⟩ := exists_simple_walk_le γ w
  exact (iInf_le_of_le w' (iInf_le _ (hw'_pred.trans hK))).trans hw'_len

/-- The multiplex `K`-path length matrix `P^K(γ)` in `Matrix (Fin N) (Fin N) ℝ≥0∞`. -/
noncomputable def pathLengthMatrix {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) : Matrix (Fin N) (Fin N) ℝ≥0∞ := Matrix.of (pathLength A γ K)

/-- Entrywise evaluation of `pathLengthMatrix A γ K`. -/
@[simp, grind =] theorem pathLengthMatrix_apply {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) (i j : Fin N) : pathLengthMatrix A γ K i j = pathLength A γ K i j := rfl

/-- The multiplex path length matrix `P(γ) = P^{N-1}(γ)`. -/
noncomputable def fullPathLengthMatrix {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) : Matrix (Fin N) (Fin N) ℝ≥0∞ := pathLengthMatrix A γ (N - 1)

/-- Matrix stabilization `P^K(γ) = P(γ)` for `K ≥ N - 1`. -/
theorem pathLengthMatrix_eq_full_of_le {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) {K : ℕ} (hK : N - 1 ≤ K) : pathLengthMatrix A γ K = fullPathLengthMatrix A γ := by
  ext i j; exact pathLength_eq_pathLength_pred A γ hK i j

end PathLengthDP

/-! ### 4. Single-layer (`L = 1`) tropical min-plus reduction -/

section SingleLayerReduction

/-- Tropical min-plus matrix multiplication over `ℝ≥0∞`: `(P ⋆ Q)_{ij} = min_h (P_{ih} + Q_{hj})`.
-/
noncomputable def minPlusMul {N : ℕ} (P Q : Matrix (Fin N) (Fin N) ℝ≥0∞) :
    Matrix (Fin N) (Fin N) ℝ≥0∞ :=
  Matrix.of fun i j ↦ Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ (fun h : Fin N ↦ P i h + Q h j)

/-- Entrywise evaluation of `minPlusMul P Q`. -/
@[simp, grind =]
theorem minPlusMul_apply {N : ℕ} (P Q : Matrix (Fin N) (Fin N) ℝ≥0∞) (i j : Fin N) :
    minPlusMul P Q i j =
      Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ (fun h : Fin N ↦ P i h + Q h j) := rfl

/-- In a single-layer network (`L = 1`), `walkLength` is independent of `γ`. -/
theorem walkLength_finOne_independent_gamma {N : ℕ} (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ)
    (γ₁ γ₂ : ℝ) : ∀ {i j : Fin N} (w : MultiplexWalk A i j), walkLength γ₁ w = walkLength γ₂ w
  | _, _, .nil _ => rfl
  | _, _, .cons ℓ _ w => by
      have hjunc : junctionCost γ₁ (some ℓ) w.firstLayer? =
          junctionCost γ₂ (some ℓ) w.firstLayer? := by
        cases w.firstLayer? with
        | none => simp
        | some ℓ' => simp [Subsingleton.elim ℓ ℓ']
      rw [walkLength_cons, walkLength_cons, hjunc, walkLength_finOne_independent_gamma A γ₁ γ₂ w]

/-- In a single-layer network (`L = 1`), `pathLength` is independent of `γ`. -/
theorem pathLength_finOne_independent_gamma {N : ℕ} (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ)
    (γ₁ γ₂ : ℝ) (K : ℕ) (i j : Fin N) : pathLength A γ₁ K i j = pathLength A γ₂ K i j := by
  rw [pathLength_eq_iInf_walkLength, pathLength_eq_iInf_walkLength]
  exact iInf_congr fun w ↦ iInf_congr fun _ ↦ walkLength_finOne_independent_gamma A γ₁ γ₂ w

private lemma pathLength_finOne_of_ne {N : ℕ} (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) {k : ℕ} (hk : k ≠ 0) {i j : Fin N} (hij : i ≠ j) :
    pathLength A γ k i j = dpLayerLen A γ k i j 0 := by
  rw [pathLength_of_ne_of_pos A γ hij hk zero_lt_one]
  exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
    (Finset.le_inf' _ _ fun ℓ _ ↦ by rw [Subsingleton.elim ℓ 0])

/-- For a single-layer network (`L = 1`), `P^{K+1}` satisfies the tropical min-plus recurrence
`P^{K+1} = P^K ⋆ P^1` entrywise for every `K : ℕ`. -/
theorem pathLength_finOne_succ {N : ℕ} (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) (i j : Fin N) :
    pathLength A γ (K + 1) i j =
      minPlusMul (pathLengthMatrix A γ K) (pathLengthMatrix A γ 1) i j := by
  rw [minPlusMul_apply]
  by_cases hij : i = j
  · subst hij; rw [pathLength_self]
    exact le_antisymm bot_le
      ((Finset.inf'_le (fun h ↦ pathLengthMatrix A γ K i h + pathLengthMatrix A γ 1 h i)
        (Finset.mem_univ i)).trans (by simp))
  · cases K with
    | zero =>
        rw [pathLength_one]
        refine le_antisymm (Finset.le_inf' _ _ fun h _ ↦ ?_)
          ((Finset.inf'_le _ (Finset.mem_univ i)).trans (by simp [pathLength_one]))
        by_cases hhi : h = i
        · subst hhi; simp [pathLength_one]
        · simp [pathLength_zero_of_ne A γ (Ne.symm hhi)]
    | succ k =>
        rw [pathLength_finOne_of_ne A γ (Nat.succ_ne_zero (k + 1)) hij, dpLayerLen_succ]
        have hstep_le : ∀ h : Fin N, pathLength A γ (k + 1) i h + pathLength A γ 1 h j ≤
            dpLayerLen A γ (k + 1) i h 0 + stepLength A 0 h j := fun h ↦ by
          refine add_le_add (pathLength_le_dpLayerLen A γ (k + 1) i h 0) ?_
          rw [pathLength_one]
          exact (pathLengthOne_le_edgeLength A 0 h j).trans (edgeLength_le_stepLength A 0 h j)
        refine le_antisymm (Finset.le_inf' _ _ fun h _ ↦ ?_) (le_min ?_ (le_min ?_ ?_))
        · by_cases hhi : h = i
          · rcases hhi with rfl
            have hi1 : stepLength A 0 h j ≤
                pathLength A γ (k + 1) h h + pathLength A γ 1 h j := by
              rw [pathLength_self, zero_add, pathLength_one,
                pathLengthOne_eq_inf'_of_pos A zero_lt_one, ← edgeLength_of_ne A 0 hij]
              exact Finset.le_inf' _ _ fun ℓ _ ↦ by rw [Subsingleton.elim ℓ 0]
            exact (min_le_of_right_le (min_le_left _ _)).trans hi1
          · by_cases hhj : h = j
            · subst hhj
              have hj1 : dpLayerLen A γ (k + 1) i h 0 ≤
                  pathLength A γ (k + 1) i h + pathLength A γ 1 h h := by
                rw [pathLength_self, add_zero, pathLength_finOne_of_ne A γ (Nat.succ_ne_zero k) hij]
              exact (min_le_left _ _).trans hj1
            · simp only [pathLengthMatrix_apply]
              rw [pathLength_finOne_of_ne A γ (Nat.succ_ne_zero k) (Ne.symm hhi),
                pathLength_finOne_of_ne A γ one_ne_zero hhj, dpLayerLen_one]
              refine min_le_of_right_le (min_le_of_right_le ?_)
              refine le_trans (Finset.inf'_le _ (Finset.mem_univ h)) ?_
              refine le_trans (Finset.inf'_le _ (Finset.mem_univ 0)) ?_
              simp
        · refine (Finset.inf'_le (fun h ↦ pathLengthMatrix A γ (k + 1) i h +
            pathLengthMatrix A γ 1 h j) (Finset.mem_univ j)).trans ?_
          simp only [pathLengthMatrix_apply, pathLength_self, add_zero]
          exact pathLength_le_dpLayerLen A γ (k + 1) i j 0
        · refine (Finset.inf'_le (fun h ↦ pathLengthMatrix A γ (k + 1) i h +
            pathLengthMatrix A γ 1 h j) (Finset.mem_univ i)).trans ?_
          simp only [pathLengthMatrix_apply, pathLength_self, zero_add, pathLength_one]
          exact (pathLengthOne_le_edgeLength A 0 i j).trans (edgeLength_le_stepLength A 0 i j)
        · refine Finset.le_inf' _ _ fun h _ ↦ Finset.le_inf' _ _ fun ℓ' _ ↦ ?_
          rw [Subsingleton.elim ℓ' 0]; simp only [↓reduceIte, add_zero]
          exact (Finset.inf'_le (fun u ↦ pathLengthMatrix A γ (k + 1) i u +
            pathLengthMatrix A γ 1 u j) (Finset.mem_univ h)).trans (hstep_le h)

/-- Matrix form of the single-layer tropical min-plus recurrence:
`P^{K+1} = P^K ⋆ P^1` for all `K : ℕ`. -/
theorem pathLengthMatrix_finOne_succ {N : ℕ} (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) :
    pathLengthMatrix A γ (K + 1) =
      minPlusMul (pathLengthMatrix A γ K) (pathLengthMatrix A γ 1) := by
  ext i j; exact pathLength_finOne_succ A γ K i j

end SingleLayerReduction

/-! ### 5. Efficiency matrices, global efficiency, harmonic centralities, and bounds -/

section EfficiencyTheory

/-- The multiplex `K`-efficiency matrix `P^K_{-1}` with diagonal entries `0` and off-diagonal
entries `(p_{ij}^K)⁻¹.toReal` (automatically mapping `⊤⁻¹` to `0`). -/
noncomputable def efficiencyMatrix {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else (pathLength A γ K i j)⁻¹.toReal

/-- Definitional unfolding of `efficiencyMatrix`. -/
theorem efficiencyMatrix_def {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) :
    efficiencyMatrix A γ K =
      Matrix.of fun i j ↦ if i = j then 0 else (pathLength A γ K i j)⁻¹.toReal := rfl

/-- Entrywise evaluation of `efficiencyMatrix A γ K`. -/
@[simp, grind =] theorem efficiencyMatrix_apply {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) (i j : Fin N) :
    efficiencyMatrix A γ K i j = if i = j then 0 else (pathLength A γ K i j)⁻¹.toReal := rfl

/-- Diagonal entries of `efficiencyMatrix A γ K` vanish. -/
theorem efficiencyMatrix_diag {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) (i : Fin N) : efficiencyMatrix A γ K i i = 0 := by simp

/-- All entries of `efficiencyMatrix A γ K` are nonnegative. -/
theorem efficiencyMatrix_nonneg {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) : (efficiencyMatrix A γ K).IsEntrywiseNonneg := fun i j ↦ by
  rw [efficiencyMatrix_apply]; split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- For finite off-diagonal `pathLength A γ K i j < ⊤`, `efficiencyMatrix A γ K i j` equals
`1 / (pathLength A γ K i j).toReal` and is strictly positive. -/
theorem efficiencyMatrix_eq_inv_toReal_of_lt_top {N L : ℕ}
    (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (K : ℕ) {i j : Fin N}
    (hij : i ≠ j) (hlt : pathLength A γ K i j < ⊤) :
    efficiencyMatrix A γ K i j = 1 / (pathLength A γ K i j).toReal ∧
      0 < efficiencyMatrix A γ K i j := by
  have hval : efficiencyMatrix A γ K i j = 1 / (pathLength A γ K i j).toReal := by
    simp only [efficiencyMatrix_apply, hij, ↓reduceIte, ENNReal.toReal_inv, one_div]
  have hreal_pos : 0 < (pathLength A γ K i j).toReal :=
    ENNReal.toReal_pos (pathLength_pos_of_ne A γ K hij).ne' hlt.ne
  exact ⟨hval, by rw [hval]; positivity⟩

/-- Entrywise monotonicity of `efficiencyMatrix A γ K` in the step budget `K`. -/
theorem efficiencyMatrix_le_of_le {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (i j : Fin N) :
    efficiencyMatrix A γ K₁ i j ≤ efficiencyMatrix A γ K₂ i j := by
  rw [efficiencyMatrix_apply, efficiencyMatrix_apply]; split_ifs with hij
  · exact le_rfl
  · exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (pathLength_pos_of_ne A γ K₂ hij).ne')
      (ENNReal.inv_le_inv.mpr (pathLength_antitone A γ hK i j))

/-- The full multiplex efficiency matrix `P_{-1} = P^{N-1}_{-1}`. -/
noncomputable def fullEfficiencyMatrix {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) : Matrix (Fin N) (Fin N) ℝ := efficiencyMatrix A γ (N - 1)

/-- Definitional unfolding of `fullEfficiencyMatrix`. -/
theorem fullEfficiencyMatrix_def {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    fullEfficiencyMatrix A γ = efficiencyMatrix A γ (N - 1) := rfl

/-- All entries of `fullEfficiencyMatrix A γ` are nonnegative. -/
theorem fullEfficiencyMatrix_nonneg {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    (fullEfficiencyMatrix A γ).IsEntrywiseNonneg := efficiencyMatrix_nonneg A γ (N - 1)

/-- Stabilization `P^K_{-1}(γ) = P_{-1}(γ)` for `K ≥ N - 1`. -/
theorem efficiencyMatrix_eq_full_of_le {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) {K : ℕ} (hK : N - 1 ≤ K) :
    efficiencyMatrix A γ K = fullEfficiencyMatrix A γ := by
  ext i j; rw [fullEfficiencyMatrix_def, efficiencyMatrix_apply, efficiencyMatrix_apply,
    pathLength_eq_pathLength_pred A γ hK i j]

/-- Entrywise upper bound `efficiencyMatrix A γ K i j ≤ fullEfficiencyMatrix A γ i j`. -/
theorem efficiencyMatrix_le_full {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) (i j : Fin N) :
    efficiencyMatrix A γ K i j ≤ fullEfficiencyMatrix A γ i j := by
  rcases le_or_gt K (N - 1) with hle | hgt
  · exact efficiencyMatrix_le_of_le A γ hle i j
  · rw [efficiencyMatrix_eq_full_of_le A γ hgt.le]

/-- Multiplex global `K`-efficiency `e_A^K(γ) = (1 / (N(N-1))) ∑_{i,j} P^K_{-1} i j`. -/
noncomputable def globalKEfficiency {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) : ℝ :=
  (1 / ((N : ℝ) * ((N : ℝ) - 1))) * ∑ i : Fin N, ∑ j : Fin N, efficiencyMatrix A γ K i j

/-- Definitional unfolding of `globalKEfficiency`. -/
theorem globalKEfficiency_def {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (K : ℕ) :
    globalKEfficiency A γ K =
      (1 / ((N : ℝ) * ((N : ℝ) - 1))) *
        ∑ i : Fin N, ∑ j : Fin N, efficiencyMatrix A γ K i j := rfl

/-- Multiplex global efficiency `e_A(γ) = e_A^{N-1}(γ)`. -/
noncomputable def globalEfficiency {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) : ℝ :=
  globalKEfficiency A γ (N - 1)

/-- Definitional unfolding of `globalEfficiency`. -/
theorem globalEfficiency_def {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    globalEfficiency A γ = globalKEfficiency A γ (N - 1) := rfl

private lemma one_div_N_mul_pred_nonneg (N : ℕ) : 0 ≤ (1 : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  rcases Nat.lt_or_ge N 2 with hN | hN
  · interval_cases N <;> norm_num
  · have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    positivity

private lemma N_mul_pred_pos {N : ℕ} (hN : 2 ≤ N) : 0 < (N : ℝ) * ((N : ℝ) - 1) := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  positivity

/-- Nonnegativity of `globalKEfficiency A γ K`. -/
theorem globalKEfficiency_nonneg {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) : 0 ≤ globalKEfficiency A γ K :=
  mul_nonneg (one_div_N_mul_pred_nonneg N) (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ efficiencyMatrix_nonneg A γ K i j)

/-- Quadratic-form expression `globalKEfficiency A γ K = (1 / (N(N-1))) (1ᵀ P^K_{-1} 1)`. -/
theorem globalKEfficiency_eq_dotProduct_mulVec_one {N L : ℕ}
    (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (K : ℕ) :
    globalKEfficiency A γ K =
      (1 / ((N : ℝ) * ((N : ℝ) - 1))) *
        ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (efficiencyMatrix A γ K *ᵥ (fun _ : Fin N ↦ 1))) := by
  rw [globalKEfficiency_def]; congr 1; simp [dotProduct, Matrix.mulVec]

/-- Off-diagonal sum expression for `globalKEfficiency A γ K`. -/
theorem globalKEfficiency_eq_sum_ne {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) :
    globalKEfficiency A γ K =
      (1 / ((N : ℝ) * ((N : ℝ) - 1))) *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, efficiencyMatrix A γ K i j := by
  rw [globalKEfficiency_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ efficiencyMatrix A γ K i j) (Finset.mem_univ i),
    efficiencyMatrix_diag, zero_add]

/-- Monotonicity of `globalKEfficiency A γ K` in the step budget `K`. -/
theorem globalKEfficiency_mono {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    globalKEfficiency A γ K₁ ≤ globalKEfficiency A γ K₂ :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ efficiencyMatrix_le_of_le A γ hK i j)
    (one_div_N_mul_pred_nonneg N)

/-- Step monotonicity `e_A^K(γ) ≤ e_A^{K+1}(γ)`. -/
theorem globalKEfficiency_succ_le {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) : globalKEfficiency A γ K ≤ globalKEfficiency A γ (K + 1) :=
  globalKEfficiency_mono A γ (Nat.le_succ K)

/-- Upper bound `e_A^K(γ) ≤ e_A(γ)` for all `K`. -/
theorem globalKEfficiency_le_globalEfficiency {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) : globalKEfficiency A γ K ≤ globalEfficiency A γ := by
  rcases le_or_gt K (N - 1) with hle | hgt
  · exact globalKEfficiency_mono A γ hle
  · rw [globalEfficiency_def, globalKEfficiency_def, globalKEfficiency_def,
      efficiencyMatrix_eq_full_of_le A γ hgt.le, fullEfficiencyMatrix_def]

/-- Stabilization `e_A^K(γ) = e_A(γ)` for `K ≥ N - 1`. -/
theorem globalKEfficiency_eq_globalEfficiency_of_le {N L : ℕ}
    (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) {K : ℕ} (hK : N - 1 ≤ K) :
    globalKEfficiency A γ K = globalEfficiency A γ := by
  rw [globalEfficiency_def, globalKEfficiency_def, globalKEfficiency_def,
    efficiencyMatrix_eq_full_of_le A γ hK, fullEfficiencyMatrix_def]

/-- Chain of global `K`-efficiency inequalities
`e_A^1(γ) ≤ e_A^K(γ) ≤ e_A^{K+1}(γ) ≤ e_A^{N-1}(γ) = e_A(γ)` for `1 ≤ K < N - 1`. -/
theorem globalKEfficiency_chain {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) {K : ℕ} (h1 : 1 ≤ K) (hK : K < N - 1) :
    globalKEfficiency A γ 1 ≤ globalKEfficiency A γ K ∧
    globalKEfficiency A γ K ≤ globalKEfficiency A γ (K + 1) ∧
    globalKEfficiency A γ (K + 1) ≤ globalKEfficiency A γ (N - 1) ∧
    globalKEfficiency A γ (N - 1) = globalEfficiency A γ :=
  ⟨globalKEfficiency_mono A γ h1, globalKEfficiency_succ_le A γ K,
    globalKEfficiency_mono A γ hK, rfl⟩

/-- Harmonic `K`-in-centrality vector `(h^K_{in})_i = ∑_{h ≠ i} 1 / p_{hi}^K`. -/
noncomputable def harmonicInCentrality {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) (i : Fin N) : ℝ := ∑ h : Fin N, efficiencyMatrix A γ K h i

/-- Harmonic `K`-out-centrality vector `(h^K_{out})_i = ∑_{h ≠ i} 1 / p_{ih}^K`. -/
noncomputable def harmonicOutCentrality {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) (i : Fin N) : ℝ := ∑ h : Fin N, efficiencyMatrix A γ K i h

/-- Full harmonic in-centrality vector `h_{in} = h^{N-1}_{in}`. -/
noncomputable def fullHarmonicInCentrality {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) : Fin N → ℝ := harmonicInCentrality A γ (N - 1)

/-- Full harmonic out-centrality vector `h_{out} = h^{N-1}_{out}`. -/
noncomputable def fullHarmonicOutCentrality {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) : Fin N → ℝ := harmonicOutCentrality A γ (N - 1)

/-- Nonnegativity of harmonic `K`-in-centrality entries. -/
theorem harmonicInCentrality_nonneg {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) (i : Fin N) : 0 ≤ harmonicInCentrality A γ K i :=
  Finset.sum_nonneg fun h _ ↦ efficiencyMatrix_nonneg A γ K h i

/-- Nonnegativity of harmonic `K`-out-centrality entries. -/
theorem harmonicOutCentrality_nonneg {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) (i : Fin N) : 0 ≤ harmonicOutCentrality A γ K i :=
  Finset.sum_nonneg fun h _ ↦ efficiencyMatrix_nonneg A γ K i h

/-- Global `K`-efficiency expressed via `l1VecNorm (harmonicInCentrality A γ K)`. -/
theorem globalKEfficiency_eq_l1VecNorm_harmonicIn {N L : ℕ}
    (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (K : ℕ) :
    globalKEfficiency A γ K =
      (1 / ((N : ℝ) * ((N : ℝ) - 1))) * Matrix.l1VecNorm (harmonicInCentrality A γ K) := by
  rw [globalKEfficiency_def, Matrix.l1VecNorm_eq_sum_of_nonneg (harmonicInCentrality_nonneg A γ K)]
  congr 1
  change ∑ i : Fin N, ∑ j : Fin N, efficiencyMatrix A γ K i j =
    ∑ i : Fin N, ∑ h : Fin N, efficiencyMatrix A γ K h i
  exact Finset.sum_comm

/-- Global `K`-efficiency expressed via `l1VecNorm (harmonicOutCentrality A γ K)`. -/
theorem globalKEfficiency_eq_l1VecNorm_harmonicOut {N L : ℕ}
    (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (K : ℕ) :
    globalKEfficiency A γ K =
      (1 / ((N : ℝ) * ((N : ℝ) - 1))) * Matrix.l1VecNorm (harmonicOutCentrality A γ K) := by
  rw [globalKEfficiency_def, Matrix.l1VecNorm_eq_sum_of_nonneg (harmonicOutCentrality_nonneg A γ K)]
  rfl

/-- Global efficiency expressed via `l1VecNorm (fullHarmonicInCentrality A γ)`. -/
theorem globalEfficiency_eq_l1VecNorm_harmonicIn {N L : ℕ}
    (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    globalEfficiency A γ =
      (1 / ((N : ℝ) * ((N : ℝ) - 1))) * Matrix.l1VecNorm (fullHarmonicInCentrality A γ) :=
  globalKEfficiency_eq_l1VecNorm_harmonicIn A γ (N - 1)

/-- Global efficiency expressed via `l1VecNorm (fullHarmonicOutCentrality A γ)`. -/
theorem globalEfficiency_eq_l1VecNorm_harmonicOut {N L : ℕ}
    (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    globalEfficiency A γ =
      (1 / ((N : ℝ) * ((N : ℝ) - 1))) * Matrix.l1VecNorm (fullHarmonicOutCentrality A γ) :=
  globalKEfficiency_eq_l1VecNorm_harmonicOut A γ (N - 1)

/-- Induced `ℓ¹` norm of `efficiencyMatrix A γ K` equals `‖h^K_{in}‖_∞`. -/
theorem l1OpNorm_efficiencyMatrix {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (K : ℕ) :
    Matrix.l1OpNorm (efficiencyMatrix A γ K) = Matrix.linftyVecNorm (harmonicInCentrality A γ K) :=
  Matrix.l1OpNorm_eq_linftyVecNorm_colSum (efficiencyMatrix_nonneg A γ K)

/-- Induced `ℓ_∞` norm of `efficiencyMatrix A γ K` equals `‖h^K_{out}‖_∞`. -/
theorem linftyOpNorm_efficiencyMatrix {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) :
    Matrix.linftyOpNorm (efficiencyMatrix A γ K) =
      Matrix.linftyVecNorm (harmonicOutCentrality A γ K) :=
  Matrix.linftyOpNorm_eq_linftyVecNorm_rowSum (efficiencyMatrix_nonneg A γ K)

/-- Spectral bound `ρ(P^K_{-1}) ≤ min {‖h^K_{in}‖_∞, ‖h^K_{out}‖_∞}`. -/
theorem perronRoot_efficiencyMatrix_le_min_harmonic {N L : ℕ}
    (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (K : ℕ) :
    Matrix.perronRoot (efficiencyMatrix A γ K) ≤
      min (Matrix.linftyVecNorm (harmonicInCentrality A γ K))
        (Matrix.linftyVecNorm (harmonicOutCentrality A γ K)) :=
  le_min (by rw [← l1OpNorm_efficiencyMatrix]; exact Matrix.perronRoot_le_l1OpNorm _)
    (by rw [← linftyOpNorm_efficiencyMatrix]; exact Matrix.perronRoot_le_linftyOpNorm _)

/-- Spectral bound `ρ(P_{-1}) ≤ min {‖h_{in}‖_∞, ‖h_{out}‖_∞}`. -/
theorem perronRoot_fullEfficiencyMatrix_le_min_harmonic {N L : ℕ}
    (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    Matrix.perronRoot (fullEfficiencyMatrix A γ) ≤
      min (Matrix.linftyVecNorm (fullHarmonicInCentrality A γ))
        (Matrix.linftyVecNorm (fullHarmonicOutCentrality A γ)) :=
  perronRoot_efficiencyMatrix_le_min_harmonic A γ (N - 1)

/-- Spectral bound `ρ(P^K_{-1}) ≤ ∑_{i,j} P^K_{-1}(i, j)`. -/
theorem perronRoot_efficiencyMatrix_le_sum {N L : ℕ}
    (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (K : ℕ) :
    Matrix.perronRoot (efficiencyMatrix A γ K) ≤
      ∑ i : Fin N, ∑ j : Fin N, efficiencyMatrix A γ K i j := by
  have h1 := (perronRoot_efficiencyMatrix_le_min_harmonic A γ K).trans (min_le_right _ _)
  have h2 := Matrix.linftyVecNorm_le_l1VecNorm (harmonicOutCentrality A γ K)
  rw [Matrix.l1VecNorm_eq_sum_of_nonneg (harmonicOutCentrality_nonneg A γ K)] at h2
  exact h1.trans h2

/-- Global `K`-efficiency spectral bound `ρ(P^K_{-1}) ≤ N(N - 1) e_A^K(γ)` for `2 ≤ N`. -/
theorem perronRoot_efficiencyMatrix_le_globalKEfficiency {N L : ℕ}
    (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (K : ℕ) (hN : 2 ≤ N) :
    Matrix.perronRoot (efficiencyMatrix A γ K) ≤
      (N : ℝ) * ((N : ℝ) - 1) * globalKEfficiency A γ K := by
  rw [globalKEfficiency_def, ← mul_assoc, mul_one_div_cancel (N_mul_pred_pos hN).ne', one_mul]
  exact perronRoot_efficiencyMatrix_le_sum A γ K

/-- Global efficiency spectral bound `ρ(P_{-1}) ≤ N(N - 1) e_A(γ)` for `2 ≤ N`. -/
theorem perronRoot_fullEfficiencyMatrix_le_globalEfficiency {N L : ℕ}
    (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (hN : 2 ≤ N) :
    Matrix.perronRoot (fullEfficiencyMatrix A γ) ≤
      (N : ℝ) * ((N : ℝ) - 1) * globalEfficiency A γ :=
  perronRoot_efficiencyMatrix_le_globalKEfficiency A γ (N - 1) hN

/-- Monotonicity of `perronRoot (efficiencyMatrix A γ K)` in the step budget `K`. -/
theorem perronRoot_efficiencyMatrix_mono {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    Matrix.perronRoot (efficiencyMatrix A γ K₁) ≤
      Matrix.perronRoot (efficiencyMatrix A γ K₂) :=
  Matrix.perronRoot_le_of_entrywise_le (efficiencyMatrix_nonneg A γ K₁)
    (efficiencyMatrix_le_of_le A γ hK)

/-- Upper bound `ρ(P^K_{-1}) ≤ ρ(P_{-1})` for all `K`. -/
theorem perronRoot_efficiencyMatrix_le_full {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) :
    Matrix.perronRoot (efficiencyMatrix A γ K) ≤
      Matrix.perronRoot (fullEfficiencyMatrix A γ) :=
  Matrix.perronRoot_le_of_entrywise_le (efficiencyMatrix_nonneg A γ K)
    (efficiencyMatrix_le_full A γ K)

/-- Chain of Perron-root inequalities `ρ(P^K_{-1}) ≤ ρ(P^{K+1}_{-1}) ≤ ρ(P_{-1})` for
`K < N - 1`. -/
theorem perronRoot_efficiencyMatrix_chain {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) {K : ℕ} (hK : K < N - 1) :
    Matrix.perronRoot (efficiencyMatrix A γ K) ≤
      Matrix.perronRoot (efficiencyMatrix A γ (K + 1)) ∧
    Matrix.perronRoot (efficiencyMatrix A γ (K + 1)) ≤
      Matrix.perronRoot (fullEfficiencyMatrix A γ) :=
  ⟨perronRoot_efficiencyMatrix_mono A γ (Nat.le_succ K), perronRoot_efficiencyMatrix_mono A γ hK⟩

end EfficiencyTheory

end Papers.arxiv_2409_05575
