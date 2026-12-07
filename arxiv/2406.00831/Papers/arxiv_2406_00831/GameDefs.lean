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

public import PaperLib.Probability.BranchingProcess.UlamHarrisTree
public import Mathlib.Data.ENat.Basic

import Mathlib.Data.ENat.Lattice

/-!
# Deterministic Percolation Game Definitions and Play Semantics

This module defines the deterministic two-player perfect-information weighted-tree percolation
game $\mathcal{G}(i, j, \kappa, t)[u]$ on rooted, locally finite, edge-weighted Ulam–Harris
trees $t = (\omega, \eta) \in (\mathrm{List}\;\mathbb{N} \to \mathbb{N}) \times
(\mathrm{List}\;\mathbb{N} \to \mathbb{Z})$:

1. **Tree shifts and capital dynamics**: `GameTree`, `treeShift`, `ValidCapitals`, and `capStep`.
2. **Play trajectories and game semantics**: `PlayOutcome`, `Strategy`, `clampMove`,
   `stateOutcome`, `playTrace`, `playPath`, `playCaps`, `outcomeAt`, `winSet`, `lossSet`,
   `drawSet`, and `gameDuration`.

## Main declarations

- `Papers.arxiv_2406_00831.GameTree`, `Papers.arxiv_2406_00831.treeShift`,
  `Papers.arxiv_2406_00831.ValidCapitals`, `Papers.arxiv_2406_00831.capStep`
- `Papers.arxiv_2406_00831.PlayOutcome`, `Papers.arxiv_2406_00831.Strategy`,
  `Papers.arxiv_2406_00831.playPath`, `Papers.arxiv_2406_00831.playCaps`,
  `Papers.arxiv_2406_00831.outcomeAt`, `Papers.arxiv_2406_00831.winSet`,
  `Papers.arxiv_2406_00831.lossSet`, `Papers.arxiv_2406_00831.drawSet`,
  `Papers.arxiv_2406_00831.gameDuration`

## Source correspondence

- `arXiv:2406.00831v2` §3.1, Eq. (3.1):
  `GameTree`, `ValidCapitals`, `capStep`, `PlayOutcome`, `playPath`, `playCaps`, `outcomeAt`,
  `winSet`, `lossSet`, `drawSet`, `gameDuration`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_00831

open MeasureTheory Set

/-! ### 1. Edge-weighted Ulam–Harris trees, subtree shifts, and capital transitions -/

section TreeShiftsAndCapitals

/-- Rooted, locally finite, $\mathbb{Z}$-edge-weighted Ulam–Harris tree $(\omega, \eta)$. -/
abbrev GameTree := (List ℕ → ℕ) × (List ℕ → ℤ)

/-- Subtree shift of an edge-weighted Ulam–Harris tree $t = (\omega, \eta)$ at word $v$. -/
def treeShift (v : List ℕ) (t : GameTree) : GameTree :=
  (ProbabilityTheory.ulamHarrisShift v t.1, fun u ↦ t.2 (v ++ u))

/-- Definitional unfolding of `treeShift`. -/
theorem treeShift_def (v : List ℕ) (t : GameTree) :
    treeShift v t = (ProbabilityTheory.ulamHarrisShift v t.1, fun u ↦ t.2 (v ++ u)) := by rfl

/-- First coordinate of `treeShift v t`. -/
@[simp, grind =]
theorem treeShift_fst (v : List ℕ) (t : GameTree) :
    (treeShift v t).1 = ProbabilityTheory.ulamHarrisShift v t.1 := by rfl

/-- Second coordinate of `treeShift v t`. -/
@[simp, grind =]
theorem treeShift_snd (v : List ℕ) (t : GameTree) :
    (treeShift v t).2 = fun u ↦ t.2 (v ++ u) := by rfl

/-- Shifting at `[]` is the identity on `GameTree`. -/
@[simp, grind =]
theorem treeShift_nil (t : GameTree) : treeShift [] t = t := by ext <;> simp

/-- Composition law for `treeShift`. -/
@[simp, grind =]
theorem treeShift_append (v w : List ℕ) (t : GameTree) :
    treeShift (v ++ w) t = treeShift w (treeShift v t) := by ext u <;> simp [List.append_assoc]

/-- Measurability of `treeShift v`. -/
@[fun_prop]
theorem measurable_treeShift (v : List ℕ) : Measurable (treeShift v) :=
  Measurable.prodMk ((ProbabilityTheory.measurable_ulamHarrisShift v).comp measurable_fst)
    (measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply (v ++ u)).comp measurable_snd)

/-- Valid initial capital domain $\mathcal{R} = \{0, \dots, \kappa\}^2 \setminus \{(0, 0),
(\kappa, \kappa)\}$. -/
def ValidCapitals (κ i j : ℕ) : Prop :=
  i ≤ κ ∧ j ≤ κ ∧ ¬(i = 0 ∧ j = 0) ∧ ¬(i = κ ∧ j = κ)

/-- Definitional unfolding of `ValidCapitals`. -/
theorem validCapitals_def (κ i j : ℕ) :
    ValidCapitals κ i j ↔ i ≤ κ ∧ j ≤ κ ∧ ¬(i = 0 ∧ j = 0) ∧ ¬(i = κ ∧ j = κ) := by exact Iff.rfl

/-- `simp` normalization for `ValidCapitals`. -/
@[simp, grind =]
theorem validCapitals_iff {κ i j : ℕ} :
    ValidCapitals κ i j ↔ i ≤ κ ∧ j ≤ κ ∧ ¬(i = 0 ∧ j = 0) ∧ ¬(i = κ ∧ j = κ) := by exact Iff.rfl

/-- A valid capital pair forces `0 < κ`. -/
theorem ValidCapitals.pos_kappa {κ i j : ℕ} (h : ValidCapitals κ i j) : 0 < κ := by
  rcases h with ⟨hi, hj, h0, _⟩; omega

/-- Symmetry of `ValidCapitals` in `(i, j)`. -/
theorem ValidCapitals.symm {κ i j : ℕ} (h : ValidCapitals κ i j) : ValidCapitals κ j i := by
  rcases h with ⟨hi, hj, h0, hκ⟩
  exact ⟨hj, hi, fun ⟨a, b⟩ ↦ h0 ⟨b, a⟩, fun ⟨a, b⟩ ↦ hκ ⟨b, a⟩⟩

/-- Capital transition function $\max(0, i + w)$ as a natural number. -/
def capStep (i : ℕ) (w : ℤ) : ℕ := (max 0 ((i : ℤ) + w)).toNat

/-- Definitional unfolding of `capStep`. -/
theorem capStep_def (i : ℕ) (w : ℤ) : capStep i w = (max 0 ((i : ℤ) + w)).toNat := by rfl

/-- Zero edge weight leaves capital unchanged. -/
@[simp, grind =]
theorem capStep_zero (i : ℕ) : capStep i 0 = i := by simp [capStep_def]

/-- Edge weight `-1` decrements capital with floor `0`. -/
@[simp, grind =]
theorem capStep_neg_one (i : ℕ) : capStep i (-1) = i - 1 := by rw [capStep_def]; omega

/-- Edge weight `1` increments capital by `1`. -/
@[simp, grind =]
theorem capStep_one (i : ℕ) : capStep i 1 = i + 1 := by rw [capStep_def]; omega

/-- `capStep` is monotone in capital. -/
theorem capStep_mono_left {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) (w : ℤ) :
    capStep i₁ w ≤ capStep i₂ w := by rw [capStep_def, capStep_def]; omega

/-- `capStep` is monotone in edge weight. -/
theorem capStep_mono_right (i : ℕ) {w₁ w₂ : ℤ} (hw : w₁ ≤ w₂) :
    capStep i w₁ ≤ capStep i w₂ := by rw [capStep_def, capStep_def]; omega

/-- For `i < κ` and `w ∈ {-1, 0, 1}`, the updated capital never exceeds `κ`. -/
theorem capStep_le_of_lt {κ i : ℕ} (hi : i < κ) {w : ℤ} (hw : w ∈ ({-1, 0, 1} : Set ℤ)) :
    capStep i w ≤ κ := by rcases hw with rfl | rfl | rfl <;> simp <;> omega

/-- Swapped updated capitals `(j, capStep i w)` stay in `ValidCapitals κ`. -/
theorem validCapitals_swap_capStep {κ i j : ℕ} (hiκ : i < κ) (hj0 : 1 ≤ j) (hjκ : j < κ)
    {w : ℤ} (hw : w ∈ ({-1, 0, 1} : Set ℤ)) : ValidCapitals κ j (capStep i w) := by
  refine ⟨hjκ.le, capStep_le_of_lt hiκ hw, ?_, ?_⟩ <;> omega

end TreeShiftsAndCapitals

/-! ### 2. Two-player perfect-information game semantics -/

section GameSemantics

/-- Outcome of a finite prefix of play in the percolation game. -/
inductive PlayOutcome where | p1Wins (rounds : ℕ) | p2Wins (rounds : ℕ) | draw
  deriving DecidableEq, Repr

/-- Boolean test for whether a `PlayOutcome` is a win for player $P_1$. -/
def PlayOutcome.isP1Wins : PlayOutcome → Bool | .p1Wins _ => true | _ => false

/-- Boolean test for whether a `PlayOutcome` is a win for player $P_2$. -/
def PlayOutcome.isP2Wins : PlayOutcome → Bool | .p2Wins _ => true | _ => false

@[simp, grind =] theorem PlayOutcome.isP1Wins_p1Wins (r : ℕ) :
    (PlayOutcome.p1Wins r).isP1Wins = true := by rfl
@[simp, grind =] theorem PlayOutcome.isP1Wins_p2Wins (r : ℕ) :
    (PlayOutcome.p2Wins r).isP1Wins = false := by rfl
@[simp, grind =] theorem PlayOutcome.isP1Wins_draw : PlayOutcome.draw.isP1Wins = false := by rfl
@[simp, grind =] theorem PlayOutcome.isP2Wins_p1Wins (r : ℕ) :
    (PlayOutcome.p1Wins r).isP2Wins = false := by rfl
@[simp, grind =] theorem PlayOutcome.isP2Wins_p2Wins (r : ℕ) :
    (PlayOutcome.p2Wins r).isP2Wins = true := by rfl
@[simp, grind =] theorem PlayOutcome.isP2Wins_draw : PlayOutcome.draw.isP2Wins = false := by rfl

/-- Characterization of `PlayOutcome.isP1Wins = true`. -/
theorem PlayOutcome.isP1Wins_eq_true_iff {o : PlayOutcome} :
    o.isP1Wins = true ↔ ∃ r, o = .p1Wins r := by cases o <;> simp

/-- Characterization of `PlayOutcome.isP2Wins = true`. -/
theorem PlayOutcome.isP2Wins_eq_true_iff {o : PlayOutcome} :
    o.isP2Wins = true ↔ ∃ r, o = .p2Wins r := by cases o <;> simp

/-- Positional strategy on the Ulam–Harris tree, mapping each vertex to a child index. -/
abbrev Strategy := List ℕ → ℕ

/-- Legal move selector: returns $\sigma(v)$ when $\sigma(v) < t.1(v)$, and $0$ otherwise. -/
def clampMove (t : GameTree) (σ : Strategy) (v : List ℕ) : ℕ :=
  if σ v < t.1 v then σ v else 0

/-- Definitional unfolding of `clampMove`. -/
theorem clampMove_def (t : GameTree) (σ : Strategy) (v : List ℕ) :
    clampMove t σ v = if σ v < t.1 v then σ v else 0 := by rfl

/-- When vertex `v` has positive degree, `clampMove t σ v` is a valid child index `< t.1 v`. -/
theorem clampMove_lt {t : GameTree} (σ : Strategy) {v : List ℕ} (hv : 0 < t.1 v) :
    clampMove t σ v < t.1 v := by rw [clampMove_def]; split_ifs <;> assumption

/-- A legal move `σ v < t.1 v` is preserved by `clampMove`. -/
@[simp, grind =]
theorem clampMove_eq_self {t : GameTree} {σ : Strategy} {v : List ℕ}
    (h : σ v < t.1 v) : clampMove t σ v = σ v := by rw [clampMove_def, ite_eq_left h]

/-- Instantaneous stopping outcome at round $r$, vertex $v$, and capitals $(c_1, c_2)$. -/
def stateOutcome (t : GameTree) (κ r : ℕ) (v : List ℕ) (c₁ c₂ : ℕ) : PlayOutcome :=
  if κ ≤ c₁ ∨ c₂ = 0 then .p1Wins r
  else if c₁ = 0 ∨ κ ≤ c₂ then .p2Wins r
  else if t.1 v = 0 then if r % 2 = 0 then .p2Wins r else .p1Wins r
  else .draw

/-- Definitional unfolding of `stateOutcome`. -/
theorem stateOutcome_def (t : GameTree) (κ r : ℕ) (v : List ℕ) (c₁ c₂ : ℕ) :
    stateOutcome t κ r v c₁ c₂ =
      if κ ≤ c₁ ∨ c₂ = 0 then .p1Wins r
      else if c₁ = 0 ∨ κ ≤ c₂ then .p2Wins r
      else if t.1 v = 0 then if r % 2 = 0 then .p2Wins r else .p1Wins r
      else .draw := by rfl

/-- Full game trajectory at round $r$: current vertex, capital pair, and stabilized outcome. -/
def playTrace (t : GameTree) (κ i j : ℕ) (u : List ℕ) (σ τ : Strategy) :
    ℕ → List ℕ × (ℕ × ℕ) × PlayOutcome
  | 0 => (u, (i, j), stateOutcome t κ 0 u i j)
  | r + 1 =>
    let prev := playTrace t κ i j u σ τ r
    if prev.2.2 ≠ .draw then prev
    else if r % 2 = 0 then
      let v' := prev.1 ++ [clampMove t σ prev.1]
      let c₁' := capStep prev.2.1.1 (t.2 v')
      (v', (c₁', prev.2.1.2), stateOutcome t κ (r + 1) v' c₁' prev.2.1.2)
    else
      let v' := prev.1 ++ [clampMove t τ prev.1]
      let c₂' := capStep prev.2.1.2 (t.2 v')
      (v', (prev.2.1.1, c₂'), stateOutcome t κ (r + 1) v' prev.2.1.1 c₂')

/-- Vertex occupied at round $r$ along the play from $u$ under strategies $(\sigma, \tau)$. -/
def playPath (t : GameTree) (κ i j : ℕ) (u : List ℕ) (σ τ : Strategy) (r : ℕ) : List ℕ :=
  (playTrace t κ i j u σ τ r).1

/-- Capital pair $(c_1, c_2)$ at round $r$ along the play from $u$ under $(\sigma, \tau)$. -/
def playCaps (t : GameTree) (κ i j : ℕ) (u : List ℕ) (σ τ : Strategy) (r : ℕ) : ℕ × ℕ :=
  (playTrace t κ i j u σ τ r).2.1

/-- Stabilized game outcome after at most $r$ moves from $u$ under $(\sigma, \tau)$. -/
def outcomeAt (t : GameTree) (κ i j : ℕ) (u : List ℕ) (σ τ : Strategy) (r : ℕ) :
    PlayOutcome := (playTrace t κ i j u σ τ r).2.2

/-- Definitional unfolding of `outcomeAt`. -/
theorem outcomeAt_def (t : GameTree) (κ i j : ℕ) (u : List ℕ) (σ τ : Strategy) (r : ℕ) :
    outcomeAt t κ i j u σ τ r = (playTrace t κ i j u σ τ r).2.2 := by rfl

@[simp, grind =] theorem playTrace_zero (t : GameTree) (κ i j : ℕ) (u : List ℕ)
    (σ τ : Strategy) : playTrace t κ i j u σ τ 0 = (u, (i, j), stateOutcome t κ 0 u i j) := by rfl
@[simp, grind =] theorem playPath_zero (t : GameTree) (κ i j : ℕ) (u : List ℕ)
    (σ τ : Strategy) : playPath t κ i j u σ τ 0 = u := by rfl
@[simp, grind =] theorem playCaps_zero (t : GameTree) (κ i j : ℕ) (u : List ℕ)
    (σ τ : Strategy) : playCaps t κ i j u σ τ 0 = (i, j) := by rfl
@[simp, grind =] theorem outcomeAt_zero (t : GameTree) (κ i j : ℕ) (u : List ℕ)
    (σ τ : Strategy) : outcomeAt t κ i j u σ τ 0 = stateOutcome t κ 0 u i j := by rfl

/-- Characterization of when `stateOutcome` equals `.draw`. -/
theorem stateOutcome_eq_draw_iff {t : GameTree} {κ r : ℕ} {v : List ℕ} {c₁ c₂ : ℕ} :
    stateOutcome t κ r v c₁ c₂ = .draw ↔ 1 ≤ c₁ ∧ c₁ < κ ∧ 1 ≤ c₂ ∧ c₂ < κ ∧ 0 < t.1 v := by
  rw [stateOutcome]; split_ifs <;> simp <;> omega

/-- One-step unfolding of `playTrace` when the game has not stopped at round `r`. -/
theorem playTrace_succ_of_draw {t : GameTree} {κ i j : ℕ} {u : List ℕ} {σ τ : Strategy}
    {r : ℕ} (hr : outcomeAt t κ i j u σ τ r = .draw) :
    playTrace t κ i j u σ τ (r + 1) =
      if r % 2 = 0 then
        let v' := (playTrace t κ i j u σ τ r).1 ++
          [clampMove t σ (playTrace t κ i j u σ τ r).1]
        let c₁' := capStep (playTrace t κ i j u σ τ r).2.1.1 (t.2 v')
        (v', (c₁', (playTrace t κ i j u σ τ r).2.1.2),
          stateOutcome t κ (r + 1) v' c₁' (playTrace t κ i j u σ τ r).2.1.2)
      else
        let v' := (playTrace t κ i j u σ τ r).1 ++
          [clampMove t τ (playTrace t κ i j u σ τ r).1]
        let c₂' := capStep (playTrace t κ i j u σ τ r).2.1.2 (t.2 v')
        (v', ((playTrace t κ i j u σ τ r).2.1.1, c₂'),
          stateOutcome t κ (r + 1) v' (playTrace t κ i j u σ τ r).2.1.1 c₂') := by
  rw [playTrace]; exact ite_eq_right (not_not.mpr hr)

private lemma playTrace_freeze_of_ne_draw {t : GameTree} {κ i j : ℕ} {u : List ℕ}
    {σ τ : Strategy} {r s : ℕ} (hrs : r ≤ s) (ho : outcomeAt t κ i j u σ τ r ≠ .draw) :
    playTrace t κ i j u σ τ s = playTrace t κ i j u σ τ r := by
  induction s, hrs using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    have hm : (playTrace t κ i j u σ τ m).2.2 ≠ .draw := by
      change outcomeAt t κ i j u σ τ m ≠ .draw; unfold outcomeAt; rw [ih]; exact ho
    rw [playTrace, ite_eq_left hm, ih]

private lemma outcomeAt_eq_of_le_of_ne_draw {t : GameTree} {κ i j : ℕ} {u : List ℕ}
    {σ τ : Strategy} {r s : ℕ} (hrs : r ≤ s) (ho : outcomeAt t κ i j u σ τ r ≠ .draw) :
    outcomeAt t κ i j u σ τ s = outcomeAt t κ i j u σ τ r :=
  congrArg (fun x ↦ x.2.2) (playTrace_freeze_of_ne_draw hrs ho)

/-- Once `outcomeAt` is a `P_1` win at round `r`, it stays a `P_1` win for all `s ≥ r`. -/
theorem outcomeAt_isP1Wins_mono {t : GameTree} {κ i j : ℕ} {u : List ℕ}
    {σ τ : Strategy} {r s : ℕ} (hrs : r ≤ s)
    (ho : (outcomeAt t κ i j u σ τ r).isP1Wins = true) :
    (outcomeAt t κ i j u σ τ s).isP1Wins = true := by
  rwa [outcomeAt_eq_of_le_of_ne_draw hrs (fun h ↦ by simp [h] at ho)]

/-- Once `outcomeAt` is a `P_2` win at round `r`, it stays a `P_2` win for all `s ≥ r`. -/
theorem outcomeAt_isP2Wins_mono {t : GameTree} {κ i j : ℕ} {u : List ℕ}
    {σ τ : Strategy} {r s : ℕ} (hrs : r ≤ s)
    (ho : (outcomeAt t κ i j u σ τ r).isP2Wins = true) :
    (outcomeAt t κ i j u σ τ s).isP2Wins = true := by
  rwa [outcomeAt_eq_of_le_of_ne_draw hrs (fun h ↦ by simp [h] at ho)]

/-- Along a single trajectory, `P_1` and `P_2` cannot both win at any rounds `r₁, r₂`. -/
theorem not_isP1Wins_and_isP2Wins {t : GameTree} {κ i j : ℕ} {u : List ℕ}
    {σ τ : Strategy} {r₁ r₂ : ℕ} (h1 : (outcomeAt t κ i j u σ τ r₁).isP1Wins = true)
    (h2 : (outcomeAt t κ i j u σ τ r₂).isP2Wins = true) : False := by
  rcases PlayOutcome.isP1Wins_eq_true_iff.mp (outcomeAt_isP1Wins_mono (le_max_left r₁ r₂) h1)
    with ⟨s, hs⟩
  have h2' := outcomeAt_isP2Wins_mono (le_max_right r₁ r₂) h2; rw [hs] at h2'; simp at h2'

private lemma playTrace_caps_interior_of_draw {t : GameTree} {κ i j : ℕ} {u : List ℕ}
    {σ τ : Strategy} {r : ℕ} (hdraw : outcomeAt t κ i j u σ τ r = .draw) :
    1 ≤ (playCaps t κ i j u σ τ r).1 ∧ (playCaps t κ i j u σ τ r).1 < κ ∧
      1 ≤ (playCaps t κ i j u σ τ r).2 ∧ (playCaps t κ i j u σ τ r).2 < κ ∧
      0 < t.1 (playPath t κ i j u σ τ r) := by
  cases r with
  | zero => exact stateOutcome_eq_draw_iff.mp hdraw
  | succ m =>
    have hm : outcomeAt t κ i j u σ τ m = .draw := by
      by_contra hne
      rw [outcomeAt_eq_of_le_of_ne_draw (Nat.le_succ m) hne] at hdraw; exact hne hdraw
    have hsucc := playTrace_succ_of_draw hm
    unfold outcomeAt at hdraw; unfold playCaps playPath; rw [hsucc] at hdraw ⊢
    split_ifs at hdraw ⊢ <;> exact stateOutcome_eq_draw_iff.mp hdraw

/-- Every vertex visited along `playPath` from an alive vertex $u$ remains alive and extends $u$.
-/
theorem playPath_mem_ulamHarrisAliveSet {t : GameTree} {κ i j : ℕ} {u : List ℕ}
    (hu : u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1) (σ τ : Strategy) (r : ℕ) :
    playPath t κ i j u σ τ r ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 ∧
      u <+: playPath t κ i j u σ τ r := by
  induction r with
  | zero => simp [hu]
  | succ m ih =>
    by_cases hm : outcomeAt t κ i j u σ τ m = .draw
    · have hpos := (playTrace_caps_interior_of_draw hm).2.2.2.2
      unfold playPath at ih hpos ⊢; rw [playTrace_succ_of_draw hm]; split_ifs
      · exact ⟨ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr
          ⟨ih.1, clampMove_lt σ hpos⟩, ih.2.trans ⟨[_], rfl⟩⟩
      · exact ⟨ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr
          ⟨ih.1, clampMove_lt τ hpos⟩, ih.2.trans ⟨[_], rfl⟩⟩
    · unfold playPath at ih ⊢; rwa [playTrace_freeze_of_ne_draw (Nat.le_succ m) hm]

/-- Strategies agreeing on all descendants of `u` produce identical `playTrace` values from `u`.
-/
theorem playTrace_congr_on_descendants {t : GameTree} {κ i j : ℕ} {u : List ℕ}
    {σ₁ σ₂ τ₁ τ₂ : Strategy} (hσ : ∀ w, u <+: w → σ₁ w = σ₂ w)
    (hτ : ∀ w, u <+: w → τ₁ w = τ₂ w) (r : ℕ) :
    playTrace t κ i j u σ₁ τ₁ r = playTrace t κ i j u σ₂ τ₂ r ∧
      u <+: (playTrace t κ i j u σ₁ τ₁ r).1 := by
  induction r with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨ih_eq, ih_pref⟩
    by_cases hm : outcomeAt t κ i j u σ₁ τ₁ m = .draw
    · have hm2 : outcomeAt t κ i j u σ₂ τ₂ m = .draw := by
        unfold outcomeAt at *; rw [← ih_eq]; exact hm
      have hσv : clampMove t σ₁ (playTrace t κ i j u σ₁ τ₁ m).1 =
          clampMove t σ₂ (playTrace t κ i j u σ₁ τ₁ m).1 := by simp [clampMove_def, hσ _ ih_pref]
      have hτv : clampMove t τ₁ (playTrace t κ i j u σ₁ τ₁ m).1 =
          clampMove t τ₂ (playTrace t κ i j u σ₁ τ₁ m).1 := by simp [clampMove_def, hτ _ ih_pref]
      rw [playTrace_succ_of_draw hm, playTrace_succ_of_draw hm2]
      by_cases hpar : m % 2 = 0
      · rw [ite_eq_left hpar, ite_eq_left hpar, hσv, ih_eq]
        exact ⟨rfl, by rw [← ih_eq]; exact ih_pref.trans ⟨[_], rfl⟩⟩
      · rw [ite_eq_right hpar, ite_eq_right hpar, hτv, ih_eq]
        exact ⟨rfl, by rw [← ih_eq]; exact ih_pref.trans ⟨[_], rfl⟩⟩
    · have hm2 : outcomeAt t κ i j u σ₂ τ₂ m ≠ .draw := by
        unfold outcomeAt at *; rw [← ih_eq]; exact hm
      rw [playTrace_freeze_of_ne_draw (Nat.le_succ m) hm,
        playTrace_freeze_of_ne_draw (Nat.le_succ m) hm2]; exact ⟨ih_eq, ih_pref⟩

/-- Shifting `playTrace` by one move swaps players and updates the mover's capital. -/
theorem playTrace_succ_shift {t : GameTree} {κ i j : ℕ} (hi0 : 1 ≤ i) (hiκ : i < κ)
    (hj0 : 1 ≤ j) (hjκ : j < κ) {u : List ℕ} (hu : 0 < t.1 u) (σ τ : Strategy) (r : ℕ) :
    let v := u ++ [clampMove t σ u]
    let c := capStep i (t.2 v)
    playPath t κ i j u σ τ (r + 1) = playPath t κ j c v τ σ r ∧
    playCaps t κ i j u σ τ (r + 1) = (playCaps t κ j c v τ σ r).swap ∧
    (outcomeAt t κ i j u σ τ (r + 1) = .draw ↔ outcomeAt t κ j c v τ σ r = .draw) ∧
    (outcomeAt t κ i j u σ τ (r + 1)).isP1Wins = (outcomeAt t κ j c v τ σ r).isP2Wins ∧
    (outcomeAt t κ i j u σ τ (r + 1)).isP2Wins = (outcomeAt t κ j c v τ σ r).isP1Wins := by
  intro v c; induction r with
  | zero =>
    have hL := playTrace_succ_of_draw (show outcomeAt t κ i j u σ τ 0 = .draw by
      rw [outcomeAt_zero]; exact stateOutcome_eq_draw_iff.mpr ⟨hi0, hiκ, hj0, hjκ, hu⟩)
    simp only [playTrace_zero, Nat.zero_mod, ↓reduceIte] at hL
    unfold playPath playCaps outcomeAt; rw [hL, playTrace_zero]
    dsimp only [v, c]; simp only [stateOutcome]; split_ifs <;> simp <;> omega
  | succ m ih =>
    rcases ih with ⟨ih_p, ih_c, ih_d, ih_w1, ih_w2⟩
    by_cases hm : outcomeAt t κ i j u σ τ (m + 1) = .draw
    · have hmR := ih_d.mp hm; have hcaps := playTrace_caps_interior_of_draw hm
      have h1L : 1 ≤ (playTrace t κ i j u σ τ (m + 1)).2.1.1 ∧
          (playTrace t κ i j u σ τ (m + 1)).2.1.1 < κ := ⟨hcaps.1, hcaps.2.1⟩
      have h2L : 1 ≤ (playTrace t κ i j u σ τ (m + 1)).2.1.2 ∧
          (playTrace t κ i j u σ τ (m + 1)).2.1.2 < κ := ⟨hcaps.2.2.1, hcaps.2.2.2.1⟩
      have hc1 : (playTrace t κ i j u σ τ (m + 1)).2.1.1 =
          (playTrace t κ j c v τ σ m).2.1.2 := by simpa [playCaps] using congrArg Prod.fst ih_c
      have hc2 : (playTrace t κ i j u σ τ (m + 1)).2.1.2 =
          (playTrace t κ j c v τ σ m).2.1.1 := by simpa [playCaps] using congrArg Prod.snd ih_c
      have hL := playTrace_succ_of_draw hm; have hR := playTrace_succ_of_draw hmR
      unfold playPath playCaps outcomeAt at *; rw [hL, hR]
      by_cases hpar_m : (m + 1) % 2 = 0
      · rw [ite_eq_left hpar_m, ite_eq_right (show ¬(m % 2 = 0) by omega), ih_p, hc1, hc2]
        refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> · simp only [stateOutcome]; split_ifs <;> simp <;> omega
      · rw [ite_eq_right hpar_m, ite_eq_left (show m % 2 = 0 by omega), ih_p, hc1, hc2]
        refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> · simp only [stateOutcome]; split_ifs <;> simp <;> omega
    · have hmR : outcomeAt t κ j c v τ σ m ≠ .draw := fun h ↦ hm (ih_d.mpr h)
      unfold playPath playCaps outcomeAt at *
      rw [playTrace_freeze_of_ne_draw (Nat.le_succ (m + 1)) hm,
        playTrace_freeze_of_ne_draw (Nat.le_succ m) hmR]; exact ⟨ih_p, ih_c, ih_d, ih_w1, ih_w2⟩

/-- Translating a play starting at `u` on `t` to a play from `[]` on `treeShift u t`. -/
theorem playTrace_treeShift {t : GameTree} {κ i j : ℕ} (u : List ℕ) (σ τ : Strategy)
    (r : ℕ) :
    let t' := treeShift u t
    let σ' : Strategy := fun w ↦ σ (u ++ w)
    let τ' : Strategy := fun w ↦ τ (u ++ w)
    playPath t κ i j u σ τ r = u ++ playPath t' κ i j [] σ' τ' r ∧
    playCaps t κ i j u σ τ r = playCaps t' κ i j [] σ' τ' r ∧
    outcomeAt t κ i j u σ τ r = outcomeAt t' κ i j [] σ' τ' r := by
  intro t' σ' τ'; induction r with
  | zero => simp [playPath, playCaps, outcomeAt, playTrace, stateOutcome, t']
  | succ m ih =>
    rcases ih with ⟨ih_p, ih_c, ih_o⟩
    by_cases hm : outcomeAt t κ i j u σ τ m = .draw
    · have hm' : outcomeAt t' κ i j [] σ' τ' m = .draw := ih_o ▸ hm
      have hp_eq : (playTrace t κ i j u σ τ m).1 = u ++ (playTrace t' κ i j [] σ' τ' m).1 := ih_p
      have hc1 : (playTrace t κ i j u σ τ m).2.1.1 =
          (playTrace t' κ i j [] σ' τ' m).2.1.1 := congrArg Prod.fst ih_c
      have hc2 : (playTrace t κ i j u σ τ m).2.1.2 =
          (playTrace t' κ i j [] σ' τ' m).2.1.2 := congrArg Prod.snd ih_c
      have hσ_eq : clampMove t σ (playTrace t κ i j u σ τ m).1 =
          clampMove t' σ' (playTrace t' κ i j [] σ' τ' m).1 := by
        rw [clampMove_def, clampMove_def, hp_eq]; rfl
      have hτ_eq : clampMove t τ (playTrace t κ i j u σ τ m).1 =
          clampMove t' τ' (playTrace t' κ i j [] σ' τ' m).1 := by
        rw [clampMove_def, clampMove_def, hp_eq]; rfl
      have hL := playTrace_succ_of_draw hm; have hR := playTrace_succ_of_draw hm'
      unfold playPath playCaps outcomeAt at *; rw [hL, hR]
      by_cases hpar : m % 2 = 0
      · rw [ite_eq_left hpar, ite_eq_left hpar, hσ_eq, hp_eq, hc1, hc2]
        simp [stateOutcome, t', ProbabilityTheory.ulamHarrisShift_apply, List.append_assoc]
      · rw [ite_eq_right hpar, ite_eq_right hpar, hτ_eq, hp_eq, hc1, hc2]
        simp [stateOutcome, t', ProbabilityTheory.ulamHarrisShift_apply, List.append_assoc]
    · have hm' : outcomeAt t' κ i j [] σ' τ' m ≠ .draw := ih_o ▸ hm
      unfold playPath playCaps outcomeAt at *
      rw [playTrace_freeze_of_ne_draw (Nat.le_succ m) hm,
        playTrace_freeze_of_ne_draw (Nat.le_succ m) hm']; exact ⟨ih_p, ih_c, ih_o⟩

/-- Vertices $u \in \mathcal{T}(\omega)$ from which $P_1$ has a winning strategy. -/
def winSet (t : GameTree) (κ i j : ℕ) : Set (List ℕ) :=
  {u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 |
    ∃ σ : Strategy, ∀ τ : Strategy, ∃ r : ℕ, (outcomeAt t κ i j u σ τ r).isP1Wins = true}

/-- Vertices $u \in \mathcal{T}(\omega)$ from which $P_2$ has a winning strategy. -/
def lossSet (t : GameTree) (κ i j : ℕ) : Set (List ℕ) :=
  {u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 |
    ∃ τ : Strategy, ∀ σ : Strategy, ∃ r : ℕ, (outcomeAt t κ i j u σ τ r).isP2Wins = true}

/-- Vertices $u \in \mathcal{T}(\omega)$ from which the game results in a draw. -/
def drawSet (t : GameTree) (κ i j : ℕ) : Set (List ℕ) :=
  ProbabilityTheory.ulamHarrisAliveSet t.1 \ (winSet t κ i j ∪ lossSet t κ i j)

/-- Definitional unfolding of `winSet`. -/
theorem winSet_def (t : GameTree) (κ i j : ℕ) :
    winSet t κ i j = {u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 |
      ∃ σ : Strategy, ∀ τ : Strategy, ∃ r : ℕ, (outcomeAt t κ i j u σ τ r).isP1Wins = true} :=
  by exact rfl

/-- Definitional unfolding of `lossSet`. -/
theorem lossSet_def (t : GameTree) (κ i j : ℕ) :
    lossSet t κ i j = {u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 |
      ∃ τ : Strategy, ∀ σ : Strategy, ∃ r : ℕ, (outcomeAt t κ i j u σ τ r).isP2Wins = true} :=
  by exact rfl

/-- Definitional unfolding of `drawSet`. -/
theorem drawSet_def (t : GameTree) (κ i j : ℕ) :
    drawSet t κ i j =
      ProbabilityTheory.ulamHarrisAliveSet t.1 \ (winSet t κ i j ∪ lossSet t κ i j) := by rfl

@[simp, grind =] theorem mem_winSet_iff {t : GameTree} {κ i j : ℕ} {u : List ℕ} :
    u ∈ winSet t κ i j ↔ u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 ∧
      ∃ σ : Strategy, ∀ τ : Strategy, ∃ r : ℕ, (outcomeAt t κ i j u σ τ r).isP1Wins = true :=
  by exact Iff.rfl

@[simp, grind =] theorem mem_lossSet_iff {t : GameTree} {κ i j : ℕ} {u : List ℕ} :
    u ∈ lossSet t κ i j ↔ u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 ∧
      ∃ τ : Strategy, ∀ σ : Strategy, ∃ r : ℕ, (outcomeAt t κ i j u σ τ r).isP2Wins = true :=
  by exact Iff.rfl

@[simp, grind =] theorem mem_drawSet_iff {t : GameTree} {κ i j : ℕ} {u : List ℕ} :
    u ∈ drawSet t κ i j ↔ u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 ∧
      u ∉ winSet t κ i j ∧ u ∉ lossSet t κ i j := by simp [drawSet_def, not_or]

/-- Minimax play duration $\mathcal{T}_{i,j}(t)[u] \in \mathbb{N}\cup\{\infty\}$. -/
noncomputable def gameDuration (t : GameTree) (κ i j : ℕ) (u : List ℕ) : ℕ∞ :=
  let _ := Classical.propDecidable
  if u ∈ winSet t κ i j then
    ⨅ (n : ℕ) (_ : ∃ σ : Strategy, ∀ τ : Strategy,
      (outcomeAt t κ i j u σ τ n).isP1Wins = true), (n : ℕ∞)
  else if u ∈ lossSet t κ i j then
    ⨅ (n : ℕ) (_ : ∃ τ : Strategy, ∀ σ : Strategy,
      (outcomeAt t κ i j u σ τ n).isP2Wins = true), (n : ℕ∞)
  else ⊤

/-- Definitional unfolding of `gameDuration`. -/
theorem gameDuration_def (t : GameTree) (κ i j : ℕ) (u : List ℕ) :
    let _ := Classical.propDecidable
    gameDuration t κ i j u =
      if u ∈ winSet t κ i j then
        ⨅ (n : ℕ) (_ : ∃ σ : Strategy, ∀ τ : Strategy,
          (outcomeAt t κ i j u σ τ n).isP1Wins = true), (n : ℕ∞)
      else if u ∈ lossSet t κ i j then
        ⨅ (n : ℕ) (_ : ∃ τ : Strategy, ∀ σ : Strategy,
          (outcomeAt t κ i j u σ τ n).isP2Wins = true), (n : ℕ∞)
      else ⊤ := by rfl

end GameSemantics

end Papers.arxiv_2406_00831
