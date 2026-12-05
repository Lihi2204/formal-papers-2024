module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyothi Krishnan, Neeldhara Misra, Saraswati
   Girish Nanoti, "A Little Aggression Goes a Long Way", arXiv:2406.05742,
   https://arxiv.org/abs/2406.05742. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Game of Aggression

This module defines the two-player combinatorial game **Aggression** and its single-troop variant
**Micro Aggression** on finite simple graphs, following Section 2 and Section 5 of
*A Little Aggression Goes a Long Way* (`arXiv:2406.05742`).

## Main definitions

* `Papers.arxiv_2406_05742.Player`, `Papers.arxiv_2406_05742.Outcome`: players (Lata and Raj)
  and game outcomes.
* `Papers.arxiv_2406_05742.IsTroopPlacement`: valid two-player `(T_L, T_R)`-troop placements.
* `Papers.arxiv_2406_05742.IsVulnerableTo`: vulnerability of an enemy territory to attack.
* `Papers.arxiv_2406_05742.boardOutcome`, `Papers.arxiv_2406_05742.IsStrongWin`: territory and
  troop tie-breaking scoring rules, and strong wins (at least two extra territories).
* `Papers.arxiv_2406_05742.AttackGoal`, `Papers.arxiv_2406_05742.PlacementGoal`: exact
  inductive two-phase game semantics for Aggression and Micro Aggression.
* `Papers.arxiv_2406_05742.HasWinningStrategy`, `Papers.arxiv_2406_05742.HasDrawingStrategy`,
  `Papers.arxiv_2406_05742.HasStrongWinningStrategy`,
  `Papers.arxiv_2406_05742.HasMicroDrawingStrategy`,
  `Papers.arxiv_2406_05742.HasMicroWinningStrategy`: player strategy predicates.
* `Papers.arxiv_2406_05742.matchingGraph`: canonical graph of `m` disjoint edges.

## Main results

* `Papers.arxiv_2406_05742.AttackGoal.not_dual`,
  `Papers.arxiv_2406_05742.PlacementGoal.not_dual`: exact game-theoretic duality (a strategy for
  one player guaranteeing `P` rules out a strategy for the opponent guaranteeing `¬ P`).
* `Papers.arxiv_2406_05742.PlacementGoal.iso_transfer`: invariance of strategies under graph
  isomorphism (`G ≃g H`).
* `Papers.arxiv_2406_05742.exists_iso_matchingGraph_of_isPerfectMatching`: any finite simple
  graph whose top subgraph is a perfect matching on `2 * m` vertices is isomorphic to
  `matchingGraph m`.

## References

* J. Krishnan, N. Misra, S. G. Nanoti, *A Little Aggression Goes a Long Way*, `arXiv:2406.05742`,
  2024.
-/

public section

namespace Papers.arxiv_2406_05742

/-- The two players in Aggression: Lata (first player) and Raj (second player). -/
inductive Player : Type where
  /-- The first player (Lata). -/
  | lata
  /-- The second player (Raj). -/
  | raj
  deriving DecidableEq, Repr, Inhabited

namespace Player

/-- The opponent of a player. -/
@[expose]
def other : Player → Player
  | .lata => .raj
  | .raj => .lata

@[simp]
theorem other_lata : other .lata = .raj := rfl

@[simp]
theorem other_raj : other .raj = .lata := rfl

@[simp]
theorem other_other (p : Player) : p.other.other = p := by
  cases p <;> rfl

theorem other_ne (p : Player) : p.other ≠ p := by
  cases p <;> decide

end Player

/-- Possible outcomes of a completed game of Aggression. -/
inductive Outcome : Type where
  /-- Lata wins. -/
  | lataWin
  /-- The game ends in a draw. -/
  | draw
  /-- Raj wins. -/
  | rajWin
  deriving DecidableEq, Repr, Inhabited

/-- Outcome representing a win for player `p`. -/
@[expose]
def Player.winOutcome : Player → Outcome
  | .lata => .lataWin
  | .raj => .rajWin

@[simp]
theorem Player.winOutcome_lata : Player.lata.winOutcome = .lataWin := rfl

@[simp]
theorem Player.winOutcome_raj : Player.raj.winOutcome = .rajWin := rfl

/-- Outcome representing a loss for player `p`. -/
@[expose]
def Player.lossOutcome : Player → Outcome
  | .lata => .rajWin
  | .raj => .lataWin

@[simp]
theorem Player.lossOutcome_lata : Player.lata.lossOutcome = .rajWin := rfl

@[simp]
theorem Player.lossOutcome_raj : Player.raj.lossOutcome = .lataWin := rfl

section Board

variable {V : Type*}

/-- A vertex `v` is empty (neutral) when neither player has troops on it. -/
@[expose]
def IsEmptyVertex (f₁ f₂ : V → ℕ) (v : V) : Prop :=
  f₁ v = 0 ∧ f₂ v = 0

theorem isEmptyVertex_iff {f₁ f₂ : V → ℕ} {v : V} :
    IsEmptyVertex f₁ f₂ v ↔ f₁ v = 0 ∧ f₂ v = 0 := Iff.rfl

@[simp]
theorem isEmptyVertex_zero (v : V) : IsEmptyVertex (fun _ : V => 0) (fun _ => 0) v :=
  ⟨rfl, rfl⟩

/-- Place `k` troops at vertex `v`, leaving all other vertices unchanged. -/
@[expose]
noncomputable def placeAt (f : V → ℕ) (v : V) (k : ℕ) : V → ℕ :=
  @Function.update V (fun _ => ℕ) (Classical.decEq V) f v k

/-- Clear (eliminate) all troops at vertex `v`. -/
@[expose]
noncomputable def clearAt (f : V → ℕ) (v : V) : V → ℕ :=
  placeAt f v 0

@[simp]
theorem placeAt_self (f : V → ℕ) (v : V) (k : ℕ) : placeAt f v k v = k := by
  classical
  simp [placeAt]

theorem placeAt_of_ne (f : V → ℕ) {v u : V} (h : u ≠ v) (k : ℕ) :
    placeAt f v k u = f u := by
  classical
  simp [placeAt, h]

theorem placeAt_apply [DecidableEq V] (f : V → ℕ) (v u : V) (k : ℕ) :
    placeAt f v k u = if u = v then k else f u := by
  by_cases h : u = v
  · subst h; simp [placeAt_self]
  · simp [placeAt_of_ne f h, h]

@[simp]
theorem clearAt_self (f : V → ℕ) (v : V) : clearAt f v v = 0 :=
  placeAt_self f v 0

theorem clearAt_of_ne (f : V → ℕ) {v u : V} (h : u ≠ v) : clearAt f v u = f u :=
  placeAt_of_ne f h 0

theorem clearAt_apply [DecidableEq V] (f : V → ℕ) (v u : V) :
    clearAt f v u = if u = v then 0 else f u :=
  placeAt_apply f v u 0

theorem clearAt_eq_placeAt (f : V → ℕ) (v : V) : clearAt f v = placeAt f v 0 := rfl

theorem placeAt_comp_equiv {W : Type*} (e : V ≃ W) (f : V → ℕ) (v : V) (k : ℕ) :
    placeAt (f ∘ e.symm) (e v) k = placeAt f v k ∘ e.symm := by
  funext w
  by_cases hw : w = e v
  · subst hw
    simp
  · have hne : e.symm w ≠ v := fun h => hw (by rw [← h, e.apply_symm_apply])
    simp [placeAt_of_ne _ hw, placeAt_of_ne _ hne]

theorem clearAt_comp_equiv {W : Type*} (e : V ≃ W) (f : V → ℕ) (v : V) :
    clearAt (f ∘ e.symm) (e v) = clearAt f v ∘ e.symm :=
  placeAt_comp_equiv e f v 0

variable [Fintype V]

/-- Number of territories occupied by a troop assignment `f`. -/
@[expose]
def territories (f : V → ℕ) : ℕ :=
  (Finset.univ.filter fun v => 0 < f v).card

theorem territories_eq_card_filter (f : V → ℕ) :
    territories f = (Finset.univ.filter fun v => 0 < f v).card := rfl

@[simp]
theorem territories_zero : territories (fun _ : V => 0) = 0 := by
  simp [territories]

/-- Total number of troops placed by `f`. -/
@[expose]
def totalTroops (f : V → ℕ) : ℕ :=
  ∑ v : V, f v

theorem totalTroops_eq_sum (f : V → ℕ) : totalTroops f = ∑ v : V, f v := rfl

@[simp]
theorem totalTroops_zero : totalTroops (fun _ : V => 0) = 0 := by
  simp [totalTroops]

/-- A pair `(f₁, f₂)` is a valid two-player `(T_L, T_R)`-troop placement when total troops respect
the budgets and each vertex hosts troops from at most one player. -/
@[expose]
def IsTroopPlacement (T_L T_R : ℕ) (f₁ f₂ : V → ℕ) : Prop :=
  totalTroops f₁ ≤ T_L ∧ totalTroops f₂ ≤ T_R ∧ ∀ v, f₁ v = 0 ∨ f₂ v = 0

/-- Sum of `f` over all neighbors of `v` in `G`. -/
@[expose]
noncomputable def neighborSum (G : SimpleGraph V) (f : V → ℕ) (v : V) : ℕ :=
  ∑ u : V, @ite ℕ (G.Adj v u) (Classical.decRel G.Adj v u) (f u) 0

theorem neighborSum_eq_sum_ite (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) (v : V) :
    neighborSum G f v = ∑ u : V, if G.Adj v u then f u else 0 := by
  unfold neighborSum
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : G.Adj v u <;> simp [h]

@[simp]
theorem neighborSum_zero (G : SimpleGraph V) (v : V) :
    neighborSum G (fun _ => 0) v = 0 := by
  classical
  rw [neighborSum_eq_sum_ite]
  simp

theorem neighborSum_eq_sum_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℕ) (v : V) :
    neighborSum G f v = ∑ u ∈ G.neighborFinset v, f u := by
  unfold neighborSum
  have hfeq : G.neighborFinset v = Finset.univ.filter (fun u => G.Adj v u) := by
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  rw [hfeq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : G.Adj v u <;> simp [h]

theorem neighborSum_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (f : V → ℕ) (v : V) :
    neighborSum H (f ∘ e.symm) (e v) = neighborSum G f v := by
  classical
  unfold neighborSum
  refine Fintype.sum_equiv e.symm _ _ fun w => ?_
  simp only [Function.comp_apply]
  have hadj : H.Adj (e v) w ↔ G.Adj v (e.symm w) := by
    have h := e.map_rel_iff (a := v) (b := e.symm w)
    rw [e.apply_symm_apply] at h
    exact h
  by_cases h : G.Adj v (e.symm w)
  · simp [hadj.mpr h, h]
  · simp [show ¬ H.Adj (e v) w from mt hadj.mp h, h]

theorem territories_comp_equiv {W : Type*} [Fintype W] (e : V ≃ W) (f : V → ℕ) :
    territories (f ∘ e.symm) = territories f := by
  unfold territories
  refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hw ⊢
    exact hw
  · intro w₁ _ w₂ _ h
    exact e.symm.injective h
  · intro v hv
    refine ⟨e v, ?_, e.symm_apply_apply v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      e.symm_apply_apply] at hv ⊢
    exact hv

theorem territories_comp_equiv_fwd {W : Type*} [Fintype W] (e : V ≃ W) (g : W → ℕ) :
    territories (g ∘ e) = territories g := by
  simpa using territories_comp_equiv e.symm g

theorem totalTroops_comp_equiv {W : Type*} [Fintype W] (e : V ≃ W) (f : V → ℕ) :
    totalTroops (f ∘ e.symm) = totalTroops f := by
  unfold totalTroops
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

theorem totalTroops_comp_equiv_fwd {W : Type*} [Fintype W] (e : V ≃ W) (g : W → ℕ) :
    totalTroops (g ∘ e) = totalTroops g := by
  simpa using totalTroops_comp_equiv e.symm g

/-- Vertex `v` is vulnerable to an attack by player `p`: `v` belongs to `p.other` and the sum of
`p`'s troops on neighbors of `v` strictly exceeds the troops on `v`. -/
@[expose]
def IsVulnerableTo (G : SimpleGraph V) (p : Player) (f₁ f₂ : V → ℕ) (v : V) : Prop :=
  match p with
  | .lata => 0 < f₂ v ∧ f₂ v < neighborSum G f₁ v
  | .raj => 0 < f₁ v ∧ f₁ v < neighborSum G f₂ v

theorem isVulnerableTo_lata_iff {G : SimpleGraph V} {f₁ f₂ : V → ℕ} {v : V} :
    IsVulnerableTo G .lata f₁ f₂ v ↔ 0 < f₂ v ∧ f₂ v < neighborSum G f₁ v := Iff.rfl

theorem isVulnerableTo_raj_iff {G : SimpleGraph V} {f₁ f₂ : V → ℕ} {v : V} :
    IsVulnerableTo G .raj f₁ f₂ v ↔ 0 < f₁ v ∧ f₁ v < neighborSum G f₂ v := Iff.rfl

@[simp]
theorem not_isVulnerableTo_zero_left {G : SimpleGraph V} {f₂ : V → ℕ} {v : V} :
    ¬ IsVulnerableTo G .raj (fun _ => 0) f₂ v := by
  simp [IsVulnerableTo]

@[simp]
theorem not_isVulnerableTo_zero_right {G : SimpleGraph V} {f₁ : V → ℕ} {v : V} :
    ¬ IsVulnerableTo G .lata f₁ (fun _ => 0) v := by
  simp [IsVulnerableTo]

theorem isVulnerableTo_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (p : Player) (f₁ f₂ : V → ℕ) (v : V) :
    IsVulnerableTo H p (f₁ ∘ e.symm) (f₂ ∘ e.symm) (e v) ↔ IsVulnerableTo G p f₁ f₂ v := by
  cases p <;> simp [IsVulnerableTo, neighborSum_iso e]

/-- Outcome of a terminal board: the player with more territories wins; ties are broken by total
surviving troops; if both are equal, the game is a draw. -/
@[expose]
def boardOutcome (f₁ f₂ : V → ℕ) : Outcome :=
  if territories f₂ < territories f₁ then .lataWin
  else if territories f₁ < territories f₂ then .rajWin
  else if totalTroops f₂ < totalTroops f₁ then .lataWin
  else if totalTroops f₁ < totalTroops f₂ then .rajWin
  else .draw

theorem boardOutcome_eq_ite (f₁ f₂ : V → ℕ) :
    boardOutcome f₁ f₂ =
      if territories f₂ < territories f₁ then .lataWin
      else if territories f₁ < territories f₂ then .rajWin
      else if totalTroops f₂ < totalTroops f₁ then .lataWin
      else if totalTroops f₁ < totalTroops f₂ then .rajWin
      else .draw := rfl

@[simp]
theorem boardOutcome_zero_zero :
    boardOutcome (fun _ : V => 0) (fun _ => 0) = .draw := by
  simp [boardOutcome]

theorem boardOutcome_comp_equiv {W : Type*} [Fintype W] (e : V ≃ W) (f₁ f₂ : V → ℕ) :
    boardOutcome (f₁ ∘ e.symm) (f₂ ∘ e.symm) = boardOutcome f₁ f₂ := by
  simp [boardOutcome, territories_comp_equiv e, totalTroops_comp_equiv e]

theorem boardOutcome_comp_equiv_fwd {W : Type*} [Fintype W] (e : V ≃ W) (g₁ g₂ : W → ℕ) :
    boardOutcome (g₁ ∘ e) (g₂ ∘ e) = boardOutcome g₁ g₂ := by
  simpa using boardOutcome_comp_equiv e.symm g₁ g₂

/-- A player achieves a strong win when they control at least two more territories than their
opponent at the end of the game. -/
@[expose]
def IsStrongWin (p : Player) (f₁ f₂ : V → ℕ) : Prop :=
  match p with
  | .lata => territories f₂ + 2 ≤ territories f₁
  | .raj => territories f₁ + 2 ≤ territories f₂

theorem isStrongWin_lata_iff {f₁ f₂ : V → ℕ} :
    IsStrongWin .lata f₁ f₂ ↔ territories f₂ + 2 ≤ territories f₁ := Iff.rfl

theorem isStrongWin_raj_iff {f₁ f₂ : V → ℕ} :
    IsStrongWin .raj f₁ f₂ ↔ territories f₁ + 2 ≤ territories f₂ := Iff.rfl

/-- Territory-only win condition (strictly more surviving territories, ignoring troop ties). -/
@[expose]
def TerritoryWin (p : Player) (f₁ f₂ : V → ℕ) : Prop :=
  match p with
  | .lata => territories f₂ < territories f₁
  | .raj => territories f₁ < territories f₂

theorem territoryWin_lata_iff {f₁ f₂ : V → ℕ} :
    TerritoryWin .lata f₁ f₂ ↔ territories f₂ < territories f₁ := Iff.rfl

theorem territoryWin_raj_iff {f₁ f₂ : V → ℕ} :
    TerritoryWin .raj f₁ f₂ ↔ territories f₁ < territories f₂ := Iff.rfl

/-- Territory-only draw-or-win condition (at least as many surviving territories). -/
@[expose]
def TerritoryDraw (p : Player) (f₁ f₂ : V → ℕ) : Prop :=
  match p with
  | .lata => territories f₂ ≤ territories f₁
  | .raj => territories f₁ ≤ territories f₂

theorem territoryDraw_lata_iff {f₁ f₂ : V → ℕ} :
    TerritoryDraw .lata f₁ f₂ ↔ territories f₂ ≤ territories f₁ := Iff.rfl

theorem territoryDraw_raj_iff {f₁ f₂ : V → ℕ} :
    TerritoryDraw .raj f₁ f₂ ↔ territories f₁ ≤ territories f₂ := Iff.rfl

theorem territoryWin_implies_win {p : Player} {f₁ f₂ : V → ℕ} (h : TerritoryWin p f₁ f₂) :
    boardOutcome f₁ f₂ = p.winOutcome := by
  cases p
  · simp only [TerritoryWin] at h
    simp [boardOutcome, Player.winOutcome, h]
  · simp only [TerritoryWin] at h
    have hnot : ¬ territories f₂ < territories f₁ := Nat.not_lt.mpr (Nat.le_of_lt h)
    simp [boardOutcome, Player.winOutcome, h, hnot]

theorem strongWin_implies_territoryWin {p : Player} {f₁ f₂ : V → ℕ} (h : IsStrongWin p f₁ f₂) :
    TerritoryWin p f₁ f₂ := by
  cases p <;> simp only [IsStrongWin, TerritoryWin] at h ⊢ <;> omega

theorem win_implies_not_loss {p : Player} {f₁ f₂ : V → ℕ}
    (h : boardOutcome f₁ f₂ = p.winOutcome) :
    boardOutcome f₁ f₂ ≠ p.lossOutcome := by
  cases p <;> rw [h] <;> decide

theorem boardOutcome_eq_lataWin_iff {f₁ f₂ : V → ℕ} :
    boardOutcome f₁ f₂ = .lataWin ↔
      territories f₂ < territories f₁ ∨
        (territories f₁ = territories f₂ ∧ totalTroops f₂ < totalTroops f₁) := by
  unfold boardOutcome
  split_ifs with h1 h2 h3 h4
  · simp [h1]
  · simp only [false_iff, not_or, not_and]
    exact ⟨h1, fun heq => by omega⟩
  · simp only [true_iff]
    exact Or.inr ⟨by omega, h3⟩
  · simp only [false_iff, not_or, not_and]
    exact ⟨h1, fun _ => h3⟩
  · simp only [false_iff, not_or, not_and]
    exact ⟨h1, fun _ => h3⟩

theorem boardOutcome_eq_rajWin_iff {f₁ f₂ : V → ℕ} :
    boardOutcome f₁ f₂ = .rajWin ↔
      territories f₁ < territories f₂ ∨
        (territories f₁ = territories f₂ ∧ totalTroops f₁ < totalTroops f₂) := by
  unfold boardOutcome
  split_ifs with h1 h2 h3 h4
  · simp only [false_iff, not_or, not_and]
    exact ⟨by omega, fun _ => by omega⟩
  · simp [h2]
  · simp only [false_iff, not_or, not_and]
    exact ⟨h2, fun _ => by omega⟩
  · simp only [true_iff]
    exact Or.inr ⟨by omega, h4⟩
  · simp only [false_iff, not_or, not_and]
    exact ⟨h2, fun _ => h4⟩

theorem boardOutcome_ne_rajWin_iff {f₁ f₂ : V → ℕ} :
    boardOutcome f₁ f₂ ≠ .rajWin ↔
      territories f₂ < territories f₁ ∨
        (territories f₁ = territories f₂ ∧ totalTroops f₂ ≤ totalTroops f₁) := by
  rw [ne_eq, boardOutcome_eq_rajWin_iff]
  omega

theorem boardOutcome_ne_lataWin_iff {f₁ f₂ : V → ℕ} :
    boardOutcome f₁ f₂ ≠ .lataWin ↔
      territories f₁ < territories f₂ ∨
        (territories f₁ = territories f₂ ∧ totalTroops f₁ ≤ totalTroops f₂) := by
  rw [ne_eq, boardOutcome_eq_lataWin_iff]
  omega

end Board

section GameSemantics

variable {V : Type*} [Fintype V]

/-- Execute an attack by `attacker` on vertex `v`, clearing the opponent's troops at `v`. -/
@[expose]
noncomputable def applyAttackLata (attacker : Player) (v : V) (f₁ : V → ℕ) : V → ℕ :=
  if attacker = .raj then clearAt f₁ v else f₁

omit [Fintype V] in
@[simp]
theorem applyAttackLata_lata (v : V) (f₁ : V → ℕ) : applyAttackLata .lata v f₁ = f₁ := rfl

omit [Fintype V] in
@[simp]
theorem applyAttackLata_raj (v : V) (f₁ : V → ℕ) : applyAttackLata .raj v f₁ = clearAt f₁ v := rfl

/-- Update Raj's troop map after an attack by `attacker` on vertex `v`. -/
@[expose]
noncomputable def applyAttackRaj (attacker : Player) (v : V) (f₂ : V → ℕ) : V → ℕ :=
  if attacker = .lata then clearAt f₂ v else f₂

omit [Fintype V] in
@[simp]
theorem applyAttackRaj_lata (v : V) (f₂ : V → ℕ) : applyAttackRaj .lata v f₂ = clearAt f₂ v := rfl

omit [Fintype V] in
@[simp]
theorem applyAttackRaj_raj (v : V) (f₂ : V → ℕ) : applyAttackRaj .raj v f₂ = f₂ := rfl

/-- Inductive winning-strategy predicate for the attack phase. `AttackGoal G goal mover turn f₁ f₂`
holds iff player `mover` has a strategy from board `(f₁, f₂)` with `turn` to move ensuring that
`goal` holds once no attacks remain. -/
inductive AttackGoal (G : SimpleGraph V) (goal : (V → ℕ) → (V → ℕ) → Prop)
    (mover : Player) : Player → (V → ℕ) → (V → ℕ) → Prop where
  | done {turn f₁ f₂} :
      (∀ v, ¬ IsVulnerableTo G .lata f₁ f₂ v) →
      (∀ v, ¬ IsVulnerableTo G .raj f₁ f₂ v) →
      goal f₁ f₂ →
      AttackGoal G goal mover turn f₁ f₂
  | pass {turn f₁ f₂} :
      (∀ v, ¬ IsVulnerableTo G turn f₁ f₂ v) →
      (∃ v, IsVulnerableTo G turn.other f₁ f₂ v) →
      AttackGoal G goal mover turn.other f₁ f₂ →
      AttackGoal G goal mover turn f₁ f₂
  | moveOwn {f₁ f₂} (v : V) :
      IsVulnerableTo G mover f₁ f₂ v →
      AttackGoal G goal mover mover.other
        (applyAttackLata mover v f₁) (applyAttackRaj mover v f₂) →
      AttackGoal G goal mover mover f₁ f₂
  | moveOpp {f₁ f₂} :
      (∃ v, IsVulnerableTo G mover.other f₁ f₂ v) →
      (∀ v, IsVulnerableTo G mover.other f₁ f₂ v →
        AttackGoal G goal mover mover
          (applyAttackLata mover.other v f₁) (applyAttackRaj mover.other v f₂)) →
      AttackGoal G goal mover mover.other f₁ f₂

theorem AttackGoal.mono {G : SimpleGraph V} {P Q : (V → ℕ) → (V → ℕ) → Prop}
    {mover turn : Player} {f₁ f₂ : V → ℕ}
    (hPQ : ∀ a b, P a b → Q a b) (h : AttackGoal G P mover turn f₁ f₂) :
    AttackGoal G Q mover turn f₁ f₂ := by
  induction h with
  | done hl hr hg => exact .done hl hr (hPQ _ _ hg)
  | pass hno hex _ ih => exact .pass hno hex ih
  | moveOwn v hv _ ih => exact .moveOwn v hv ih
  | moveOpp hex _ ih => exact .moveOpp hex fun v hv => ih v hv

private theorem no_vuln_of_both {G : SimpleGraph V} {f₁ f₂ : V → ℕ}
    (hl : ∀ v, ¬ IsVulnerableTo G .lata f₁ f₂ v)
    (hr : ∀ v, ¬ IsVulnerableTo G .raj f₁ f₂ v)
    (p : Player) (v : V) : ¬ IsVulnerableTo G p f₁ f₂ v := by
  cases p
  · exact hl v
  · exact hr v

theorem AttackGoal.not_dual {G : SimpleGraph V} {P : (V → ℕ) → (V → ℕ) → Prop}
    {mover turn : Player} {f₁ f₂ : V → ℕ}
    (h₁ : AttackGoal G P mover turn f₁ f₂)
    (h₂ : AttackGoal G (fun a b => ¬ P a b) mover.other turn f₁ f₂) : False := by
  induction h₁ with
  | @done t a b hl hr hg =>
      cases h₂ with
      | done _ _ hng => exact hng hg
      | pass _ hex _ =>
          obtain ⟨v, hv⟩ := hex
          exact no_vuln_of_both hl hr t.other v hv
      | moveOwn v hv _ =>
          exact no_vuln_of_both hl hr mover.other v hv
      | moveOpp hex _ =>
          obtain ⟨v, hv⟩ := hex
          exact no_vuln_of_both hl hr mover.other.other v hv
  | @pass t a b hno hex _ ih =>
      cases h₂ with
      | done hl hr _ =>
          obtain ⟨v, hv⟩ := hex
          exact no_vuln_of_both hl hr t.other v hv
      | pass _ _ hnext => exact ih hnext
      | moveOwn v hv _ => exact hno v hv
      | moveOpp hex' _ =>
          obtain ⟨v, hv⟩ := hex'
          exact hno v hv
  | @moveOwn a b v hv _ ih =>
      cases mover
      · cases h₂ with
        | done hl _ _ => exact hl v hv
        | pass hno _ _ => exact hno v hv
        | moveOpp _ hnext => exact ih (hnext v hv)
      · cases h₂ with
        | done _ hr _ => exact hr v hv
        | pass hno _ _ => exact hno v hv
        | moveOpp _ hnext => exact ih (hnext v hv)
  | @moveOpp a b hex _ ih =>
      cases mover
      · cases h₂ with
        | done _ hr _ =>
            obtain ⟨v, hv⟩ := hex
            exact hr v hv
        | pass hno _ _ =>
            obtain ⟨v, hv⟩ := hex
            exact hno v hv
        | moveOwn v hv hnext => exact ih v hv hnext
      · cases h₂ with
        | done hl _ _ =>
            obtain ⟨v, hv⟩ := hex
            exact hl v hv
        | pass hno _ _ =>
            obtain ⟨v, hv⟩ := hex
            exact hno v hv
        | moveOwn v hv hnext => exact ih v hv hnext

theorem AttackGoal.iso_transfer {W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {P : (V → ℕ) → (V → ℕ) → Prop} {mover turn : Player} {f₁ f₂ : V → ℕ}
    (h : AttackGoal G P mover turn f₁ f₂) :
    AttackGoal H (fun g₁ g₂ => P (g₁ ∘ e) (g₂ ∘ e)) mover turn
      (f₁ ∘ e.symm) (f₂ ∘ e.symm) := by
  induction h with
  | @done t a b hl hr hg =>
      refine .done (fun w hw => ?_) (fun w hw => ?_) ?_
      · have hw' : IsVulnerableTo G .lata a b (e.symm w) :=
          (isVulnerableTo_iso e .lata a b (e.symm w)).mp (by simpa [e.apply_symm_apply] using hw)
        exact hl _ hw'
      · have hw' : IsVulnerableTo G .raj a b (e.symm w) :=
          (isVulnerableTo_iso e .raj a b (e.symm w)).mp (by simpa [e.apply_symm_apply] using hw)
        exact hr _ hw'
      · have h1 : (a ∘ e.symm) ∘ e = a := by funext v; simp
        have h2 : (b ∘ e.symm) ∘ e = b := by funext v; simp
        rw [h1, h2]
        exact hg
  | @pass t a b hno hex _ ih =>
      refine .pass (fun w hw => ?_) ?_ ih
      · exact hno (e.symm w) ((isVulnerableTo_iso e t a b (e.symm w)).mp
          (by simpa [e.apply_symm_apply] using hw))
      · obtain ⟨v, hv⟩ := hex
        exact ⟨e v, (isVulnerableTo_iso e t.other a b v).mpr hv⟩
  | @moveOwn a b v hv _ ih =>
      refine .moveOwn (e v) ((isVulnerableTo_iso e mover a b v).mpr hv) ?_
      have hl : applyAttackLata mover (e v) (a ∘ e.symm) =
          applyAttackLata mover v a ∘ e.symm := by
        cases mover
        · rfl
        · exact clearAt_comp_equiv e.toEquiv a v
      have hr : applyAttackRaj mover (e v) (b ∘ e.symm) =
          applyAttackRaj mover v b ∘ e.symm := by
        cases mover
        · exact clearAt_comp_equiv e.toEquiv b v
        · rfl
      rw [hl, hr]
      exact ih
  | @moveOpp a b hex _ ih =>
      refine .moveOpp ?_ fun w hw => ?_
      · obtain ⟨v, hv⟩ := hex
        exact ⟨e v, (isVulnerableTo_iso e mover.other a b v).mpr hv⟩
      · have hv : IsVulnerableTo G mover.other a b (e.symm w) :=
          (isVulnerableTo_iso e mover.other a b (e.symm w)).mp
            (by simpa [e.apply_symm_apply] using hw)
        have hstep := ih (e.symm w) hv
        have hclear : ∀ f : V → ℕ, clearAt (f ∘ e.symm) w = clearAt f (e.symm w) ∘ e.symm := by
          intro f
          funext x
          by_cases hx : x = w
          · subst hx
            simp
          · have hne : e.symm x ≠ e.symm w := fun h => hx (e.symm.injective h)
            simp [clearAt_of_ne _ hx, clearAt_of_ne _ hne]
        have hl : applyAttackLata mover.other w (a ∘ e.symm) =
            applyAttackLata mover.other (e.symm w) a ∘ e.symm := by
          cases mover
          · exact hclear a
          · rfl
        have hr : applyAttackRaj mover.other w (b ∘ e.symm) =
            applyAttackRaj mover.other (e.symm w) b ∘ e.symm := by
          cases mover
          · rfl
          · exact hclear b
        rw [hl, hr]
        exact hstep

/-- A troop amount `k` is legal given remaining budget `rem` and mode `micro` (`true` for Micro
Aggression, where exactly one troop is placed per turn; `false` for standard Aggression). -/
@[expose]
def LegalTroops (micro : Bool) (rem k : ℕ) : Prop :=
  if micro then k = 1 ∧ 1 ≤ rem else 1 ≤ k ∧ k ≤ rem

theorem legalTroops_false_iff {rem k : ℕ} :
    LegalTroops false rem k ↔ 1 ≤ k ∧ k ≤ rem := Iff.rfl

theorem legalTroops_true_iff {rem k : ℕ} :
    LegalTroops true rem k ↔ k = 1 ∧ 1 ≤ rem := Iff.rfl

/-- A player with remaining budget `rem` can make a placement move on board `(f₁, f₂)`. -/
@[expose]
def CanPlace (f₁ f₂ : V → ℕ) (rem : ℕ) : Prop :=
  0 < rem ∧ ∃ v, IsEmptyVertex f₁ f₂ v

/-- Remaining troop budget for player `p`. -/
@[expose]
def budgetOf (p : Player) (tl tr : ℕ) : ℕ :=
  match p with
  | .lata => tl
  | .raj => tr

@[simp]
theorem budgetOf_lata (tl tr : ℕ) : budgetOf .lata tl tr = tl := rfl

@[simp]
theorem budgetOf_raj (tl tr : ℕ) : budgetOf .raj tl tr = tr := rfl

/-- Update Lata's troop map when `placer` places `k` troops at `v`. -/
@[expose]
noncomputable def applyPlaceLata (placer : Player) (v : V) (k : ℕ) (f₁ : V → ℕ) : V → ℕ :=
  if placer = .lata then placeAt f₁ v k else f₁

omit [Fintype V] in
@[simp]
theorem applyPlaceLata_lata (v : V) (k : ℕ) (f₁ : V → ℕ) :
    applyPlaceLata .lata v k f₁ = placeAt f₁ v k := rfl

omit [Fintype V] in
@[simp]
theorem applyPlaceLata_raj (v : V) (k : ℕ) (f₁ : V → ℕ) :
    applyPlaceLata .raj v k f₁ = f₁ := rfl

/-- Update Raj's troop map when `placer` places `k` troops at `v`. -/
@[expose]
noncomputable def applyPlaceRaj (placer : Player) (v : V) (k : ℕ) (f₂ : V → ℕ) : V → ℕ :=
  if placer = .raj then placeAt f₂ v k else f₂

omit [Fintype V] in
@[simp]
theorem applyPlaceRaj_lata (v : V) (k : ℕ) (f₂ : V → ℕ) :
    applyPlaceRaj .lata v k f₂ = f₂ := rfl

omit [Fintype V] in
@[simp]
theorem applyPlaceRaj_raj (v : V) (k : ℕ) (f₂ : V → ℕ) :
    applyPlaceRaj .raj v k f₂ = placeAt f₂ v k := rfl

/-- Update Lata's remaining budget when `placer` places `k` troops. -/
@[expose]
def applyBudgetLata (placer : Player) (k tl : ℕ) : ℕ :=
  if placer = .lata then tl - k else tl

@[simp]
theorem applyBudgetLata_lata (k tl : ℕ) : applyBudgetLata .lata k tl = tl - k := rfl

@[simp]
theorem applyBudgetLata_raj (k tl : ℕ) : applyBudgetLata .raj k tl = tl := rfl

/-- Update Raj's remaining budget when `placer` places `k` troops. -/
@[expose]
def applyBudgetRaj (placer : Player) (k tr : ℕ) : ℕ :=
  if placer = .raj then tr - k else tr

@[simp]
theorem applyBudgetRaj_lata (k tr : ℕ) : applyBudgetRaj .lata k tr = tr := rfl

@[simp]
theorem applyBudgetRaj_raj (k tr : ℕ) : applyBudgetRaj .raj k tr = tr - k := rfl

/-- Inductive winning-strategy predicate for the placement phase (followed by the attack phase).
`firstPasser` records the first player who passed in placement (who leads the attack phase), and
`prevPassed` tracks whether the immediately preceding turn was a pass. -/
inductive PlacementGoal (G : SimpleGraph V) (micro : Bool)
    (goal : (V → ℕ) → (V → ℕ) → Prop) (mover : Player) :
    Player → Option Player → Bool → (V → ℕ) → (V → ℕ) → ℕ → ℕ → Prop where
  | toAttack {turn firstPasser f₁ f₂ tl tr} :
      ¬ CanPlace f₁ f₂ (budgetOf turn tl tr) →
      AttackGoal G goal mover (firstPasser.getD turn) f₁ f₂ →
      PlacementGoal G micro goal mover turn firstPasser true f₁ f₂ tl tr
  | pass {turn firstPasser f₁ f₂ tl tr} :
      ¬ CanPlace f₁ f₂ (budgetOf turn tl tr) →
      PlacementGoal G micro goal mover turn.other (firstPasser.or (some turn)) true
        f₁ f₂ tl tr →
      PlacementGoal G micro goal mover turn firstPasser false f₁ f₂ tl tr
  | moveOwn {firstPasser prevPassed f₁ f₂ tl tr} (v : V) (k : ℕ) :
      IsEmptyVertex f₁ f₂ v →
      LegalTroops micro (budgetOf mover tl tr) k →
      PlacementGoal G micro goal mover mover.other firstPasser false
        (applyPlaceLata mover v k f₁) (applyPlaceRaj mover v k f₂)
        (applyBudgetLata mover k tl) (applyBudgetRaj mover k tr) →
      PlacementGoal G micro goal mover mover firstPasser prevPassed f₁ f₂ tl tr
  | moveOpp {firstPasser prevPassed f₁ f₂ tl tr} :
      CanPlace f₁ f₂ (budgetOf mover.other tl tr) →
      (∀ v k, IsEmptyVertex f₁ f₂ v →
        LegalTroops micro (budgetOf mover.other tl tr) k →
        PlacementGoal G micro goal mover mover firstPasser false
          (applyPlaceLata mover.other v k f₁) (applyPlaceRaj mover.other v k f₂)
          (applyBudgetLata mover.other k tl) (applyBudgetRaj mover.other k tr)) →
      PlacementGoal G micro goal mover mover.other firstPasser prevPassed f₁ f₂ tl tr

theorem legalTroops_pos {micro : Bool} {rem k : ℕ} (h : LegalTroops micro rem k) :
    0 < k ∧ k ≤ rem := by
  cases micro <;> simp only [LegalTroops, Bool.false_eq_true, ↓reduceIte] at h <;> omega

theorem PlacementGoal.mono {G : SimpleGraph V} {micro : Bool}
    {P Q : (V → ℕ) → (V → ℕ) → Prop} {mover turn : Player} {fp : Option Player} {pp : Bool}
    {f₁ f₂ : V → ℕ} {tl tr : ℕ}
    (hPQ : ∀ a b, P a b → Q a b)
    (h : PlacementGoal G micro P mover turn fp pp f₁ f₂ tl tr) :
    PlacementGoal G micro Q mover turn fp pp f₁ f₂ tl tr := by
  induction h with
  | toAttack hno ha => exact .toAttack hno (ha.mono hPQ)
  | pass hno _ ih => exact .pass hno ih
  | moveOwn v k hv hk _ ih => exact .moveOwn v k hv hk ih
  | moveOpp hcan _ ih => exact .moveOpp hcan fun v k hv hk => ih v k hv hk

theorem PlacementGoal.not_dual {G : SimpleGraph V} {micro : Bool}
    {P : (V → ℕ) → (V → ℕ) → Prop} {mover turn : Player} {fp : Option Player} {pp : Bool}
    {f₁ f₂ : V → ℕ} {tl tr : ℕ}
    (h₁ : PlacementGoal G micro P mover turn fp pp f₁ f₂ tl tr)
    (h₂ : PlacementGoal G micro (fun a b => ¬ P a b) mover.other turn fp pp f₁ f₂ tl tr) :
    False := by
  induction h₁ with
  | toAttack hno ha =>
      cases h₂ with
      | toAttack _ ha' => exact ha.not_dual ha'
      | moveOwn v k hv hk _ =>
          have ⟨hkp, hkle⟩ := legalTroops_pos hk
          exact hno ⟨lt_of_lt_of_le hkp hkle, v, hv⟩
      | moveOpp hcan _ => exact hno hcan
  | pass hno _ ih =>
      cases h₂ with
      | pass _ hnext => exact ih hnext
      | moveOwn v k hv hk _ =>
          have ⟨hkp, hkle⟩ := legalTroops_pos hk
          exact hno ⟨lt_of_lt_of_le hkp hkle, v, hv⟩
      | moveOpp hcan _ => exact hno hcan
  | @moveOwn fp' pp' a b tl' tr' v k hv hk _ ih =>
      have ⟨hkp, hkle⟩ := legalTroops_pos hk
      have hcan : CanPlace a b (budgetOf mover tl' tr') := ⟨lt_of_lt_of_le hkp hkle, v, hv⟩
      cases mover
      · cases h₂ with
        | toAttack hno _ => exact hno hcan
        | pass hno _ => exact hno hcan
        | moveOpp _ hnext => exact ih (hnext v k hv hk)
      · cases h₂ with
        | toAttack hno _ => exact hno hcan
        | pass hno _ => exact hno hcan
        | moveOpp _ hnext => exact ih (hnext v k hv hk)
  | @moveOpp fp' pp' a b tl' tr' hcan _ ih =>
      cases mover
      · cases h₂ with
        | toAttack hno _ => exact hno hcan
        | pass hno _ => exact hno hcan
        | moveOwn v k hv hk hnext => exact ih v k hv hk hnext
      · cases h₂ with
        | toAttack hno _ => exact hno hcan
        | pass hno _ => exact hno hcan
        | moveOwn v k hv hk hnext => exact ih v k hv hk hnext

theorem PlacementGoal.iso_transfer {W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {micro : Bool} {P : (V → ℕ) → (V → ℕ) → Prop} {mover turn : Player}
    {fp : Option Player} {pp : Bool} {f₁ f₂ : V → ℕ} {tl tr : ℕ}
    (h : PlacementGoal G micro P mover turn fp pp f₁ f₂ tl tr) :
    PlacementGoal H micro (fun g₁ g₂ => P (g₁ ∘ e) (g₂ ∘ e)) mover turn fp pp
      (f₁ ∘ e.symm) (f₂ ∘ e.symm) tl tr := by
  have hcan_iff : ∀ (a b : V → ℕ) (r : ℕ),
      CanPlace (a ∘ e.symm) (b ∘ e.symm) r ↔ CanPlace a b r := by
    intro a b r
    constructor
    · rintro ⟨hr, w, h1, h2⟩
      exact ⟨hr, e.symm w, h1, h2⟩
    · rintro ⟨hr, v, h1, h2⟩
      exact ⟨hr, e v, by simpa using h1, by simpa using h2⟩
  induction h with
  | @toAttack t fp' a b tl' tr' hno ha =>
      exact .toAttack (by rwa [hcan_iff]) (ha.iso_transfer e)
  | @pass t fp' a b tl' tr' hno _ ih =>
      exact .pass (by rwa [hcan_iff]) ih
  | @moveOwn fp' pp' a b tl' tr' v k hv hk _ ih =>
      refine .moveOwn (e v) k ⟨by simpa using hv.1, by simpa using hv.2⟩ hk ?_
      have hl : applyPlaceLata mover (e v) k (a ∘ e.symm) =
          applyPlaceLata mover v k a ∘ e.symm := by
        cases mover
        · exact placeAt_comp_equiv e.toEquiv a v k
        · rfl
      have hr : applyPlaceRaj mover (e v) k (b ∘ e.symm) =
          applyPlaceRaj mover v k b ∘ e.symm := by
        cases mover
        · rfl
        · exact placeAt_comp_equiv e.toEquiv b v k
      rw [hl, hr]
      exact ih
  | @moveOpp fp' pp' a b tl' tr' hcan _ ih =>
      refine .moveOpp ((hcan_iff a b _).mpr hcan) fun w k hw hk => ?_
      have hv : IsEmptyVertex a b (e.symm w) := ⟨hw.1, hw.2⟩
      have hstep := ih (e.symm w) k hv hk
      have hplace : ∀ f : V → ℕ, placeAt (f ∘ e.symm) w k = placeAt f (e.symm w) k ∘ e.symm := by
        intro f
        funext x
        by_cases hx : x = w
        · subst hx
          simp
        · have hne : e.symm x ≠ e.symm w := fun h => hx (e.symm.injective h)
          simp [placeAt_of_ne _ hx, placeAt_of_ne _ hne]
      have hl : applyPlaceLata mover.other w k (a ∘ e.symm) =
          applyPlaceLata mover.other (e.symm w) k a ∘ e.symm := by
        cases mover
        · rfl
        · exact hplace a
      have hr : applyPlaceRaj mover.other w k (b ∘ e.symm) =
          applyPlaceRaj mover.other (e.symm w) k b ∘ e.symm := by
        cases mover
        · exact hplace b
        · rfl
      rw [hl, hr]
      exact hstep

/-- Player `p` has a strategy in Aggression on `G` with budgets `(T_L, T_R)` achieving `goal`. -/
@[expose]
def HasStrategy (G : SimpleGraph V) (T_L T_R : ℕ) (p : Player)
    (goal : (V → ℕ) → (V → ℕ) → Prop) : Prop :=
  PlacementGoal G false goal p .lata none false (fun _ => 0) (fun _ => 0) T_L T_R

/-- Player `p` has a winning strategy in Aggression on `G` with budgets `(T_L, T_R)`. -/
@[expose]
def HasWinningStrategy (G : SimpleGraph V) (T_L T_R : ℕ) (p : Player) : Prop :=
  HasStrategy G T_L T_R p fun f₁ f₂ => boardOutcome f₁ f₂ = p.winOutcome

/-- Player `p` has a drawing strategy (guarantees not losing) in Aggression on `G`. -/
@[expose]
def HasDrawingStrategy (G : SimpleGraph V) (T_L T_R : ℕ) (p : Player) : Prop :=
  HasStrategy G T_L T_R p fun f₁ f₂ => boardOutcome f₁ f₂ ≠ p.lossOutcome

/-- Player `p` has a strongly winning strategy (at least two extra territories) in Aggression. -/
@[expose]
def HasStrongWinningStrategy (G : SimpleGraph V) (T_L T_R : ℕ) (p : Player) : Prop :=
  HasStrategy G T_L T_R p (IsStrongWin p)

/-- Player `p` has a territory-only winning strategy (strictly more surviving territories). -/
@[expose]
def HasTerritoryWinningStrategy (G : SimpleGraph V) (T_L T_R : ℕ) (p : Player) : Prop :=
  HasStrategy G T_L T_R p (TerritoryWin p)

/-- Player `p` has a territory-only drawing strategy (at least as many surviving territories). -/
@[expose]
def HasTerritoryDrawingStrategy (G : SimpleGraph V) (T_L T_R : ℕ) (p : Player) : Prop :=
  HasStrategy G T_L T_R p (TerritoryDraw p)

/-- Player `p` has a strategy in Micro Aggression on `G` with budgets `(T_L, T_R)`. -/
@[expose]
def HasMicroStrategy (G : SimpleGraph V) (T_L T_R : ℕ) (p : Player)
    (goal : (V → ℕ) → (V → ℕ) → Prop) : Prop :=
  PlacementGoal G true goal p .lata none false (fun _ => 0) (fun _ => 0) T_L T_R

/-- Player `p` has a winning strategy in Micro Aggression on `G`. -/
@[expose]
def HasMicroWinningStrategy (G : SimpleGraph V) (T_L T_R : ℕ) (p : Player) : Prop :=
  HasMicroStrategy G T_L T_R p fun f₁ f₂ => boardOutcome f₁ f₂ = p.winOutcome

/-- Player `p` has a drawing strategy (guarantees not losing) in Micro Aggression on `G`. -/
@[expose]
def HasMicroDrawingStrategy (G : SimpleGraph V) (T_L T_R : ℕ) (p : Player) : Prop :=
  HasMicroStrategy G T_L T_R p fun f₁ f₂ => boardOutcome f₁ f₂ ≠ p.lossOutcome

theorem not_hasDrawingStrategy_of_opp_winning {G : SimpleGraph V} {T_L T_R : ℕ} {p : Player}
    (h : HasWinningStrategy G T_L T_R p.other) : ¬ HasDrawingStrategy G T_L T_R p := by
  intro hd
  have h1 : HasStrategy G T_L T_R p.other (fun f₁ f₂ => ¬ (boardOutcome f₁ f₂ ≠ p.lossOutcome)) :=
    h.mono fun f₁ f₂ hw => by
      cases p
      · exact not_not.mpr hw
      · exact not_not.mpr hw
  exact hd.not_dual h1

theorem not_hasMicroDrawingStrategy_of_opp_winning {G : SimpleGraph V} {T_L T_R : ℕ} {p : Player}
    (h : HasMicroWinningStrategy G T_L T_R p.other) : ¬ HasMicroDrawingStrategy G T_L T_R p := by
  intro hd
  have h1 : HasMicroStrategy G T_L T_R p.other
      (fun f₁ f₂ => ¬ (boardOutcome f₁ f₂ ≠ p.lossOutcome)) :=
    h.mono fun f₁ f₂ hw => by
      cases p
      · exact not_not.mpr hw
      · exact not_not.mpr hw
  exact hd.not_dual h1

theorem not_hasStrongWinningStrategy_of_opp_guard {G : SimpleGraph V} {T_L T_R : ℕ} {p : Player}
    (h : HasStrategy G T_L T_R p.other fun f₁ f₂ => ¬ IsStrongWin p f₁ f₂) :
    ¬ HasStrongWinningStrategy G T_L T_R p :=
  fun hs => hs.not_dual h

theorem HasTerritoryWinningStrategy.hasWinningStrategy {G : SimpleGraph V} {T_L T_R : ℕ}
    {p : Player} (h : HasTerritoryWinningStrategy G T_L T_R p) :
    HasWinningStrategy G T_L T_R p :=
  h.mono fun _ _ => territoryWin_implies_win

theorem HasWinningStrategy.hasDrawingStrategy {G : SimpleGraph V} {T_L T_R : ℕ}
    {p : Player} (h : HasWinningStrategy G T_L T_R p) :
    HasDrawingStrategy G T_L T_R p :=
  h.mono fun _ _ => win_implies_not_loss

theorem HasStrongWinningStrategy.hasTerritoryWinningStrategy {G : SimpleGraph V} {T_L T_R : ℕ}
    {p : Player} (h : HasStrongWinningStrategy G T_L T_R p) :
    HasTerritoryWinningStrategy G T_L T_R p :=
  h.mono fun _ _ => strongWin_implies_territoryWin

theorem HasWinningStrategy.iso_transfer {W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {T_L T_R : ℕ} {p : Player} (h : HasWinningStrategy G T_L T_R p) :
    HasWinningStrategy H T_L T_R p := by
  have h1 := PlacementGoal.iso_transfer e h
  refine h1.mono fun g₁ g₂ hg => ?_
  have hbo : boardOutcome (g₁ ∘ e) (g₂ ∘ e) = boardOutcome g₁ g₂ :=
    boardOutcome_comp_equiv_fwd e.toEquiv g₁ g₂
  rwa [hbo] at hg

theorem HasDrawingStrategy.iso_transfer {W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {T_L T_R : ℕ} {p : Player} (h : HasDrawingStrategy G T_L T_R p) :
    HasDrawingStrategy H T_L T_R p := by
  have h1 := PlacementGoal.iso_transfer e h
  refine h1.mono fun g₁ g₂ hg => ?_
  have hbo : boardOutcome (g₁ ∘ e) (g₂ ∘ e) = boardOutcome g₁ g₂ :=
    boardOutcome_comp_equiv_fwd e.toEquiv g₁ g₂
  rwa [hbo] at hg

theorem HasStrongWinningStrategy.iso_transfer {W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {T_L T_R : ℕ} {p : Player} (h : HasStrongWinningStrategy G T_L T_R p) :
    HasStrongWinningStrategy H T_L T_R p := by
  have h1 := PlacementGoal.iso_transfer e h
  refine h1.mono fun g₁ g₂ hg => ?_
  have ht1 : territories (g₁ ∘ e) = territories g₁ := territories_comp_equiv_fwd e.toEquiv g₁
  have ht2 : territories (g₂ ∘ e) = territories g₂ := territories_comp_equiv_fwd e.toEquiv g₂
  cases p
  · simpa only [IsStrongWin, ht1, ht2] using hg
  · simpa only [IsStrongWin, ht1, ht2] using hg

theorem HasTerritoryDrawingStrategy.iso_transfer {W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {T_L T_R : ℕ} {p : Player} (h : HasTerritoryDrawingStrategy G T_L T_R p) :
    HasTerritoryDrawingStrategy H T_L T_R p := by
  have h1 := PlacementGoal.iso_transfer e h
  refine h1.mono fun g₁ g₂ hg => ?_
  have ht1 : territories (g₁ ∘ e) = territories g₁ := territories_comp_equiv_fwd e.toEquiv g₁
  have ht2 : territories (g₂ ∘ e) = territories g₂ := territories_comp_equiv_fwd e.toEquiv g₂
  cases p
  · simpa only [TerritoryDraw, ht1, ht2] using hg
  · simpa only [TerritoryDraw, ht1, ht2] using hg

theorem HasTerritoryWinningStrategy.iso_transfer {W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {T_L T_R : ℕ} {p : Player} (h : HasTerritoryWinningStrategy G T_L T_R p) :
    HasTerritoryWinningStrategy H T_L T_R p := by
  have h1 := PlacementGoal.iso_transfer e h
  refine h1.mono fun g₁ g₂ hg => ?_
  have ht1 : territories (g₁ ∘ e) = territories g₁ := territories_comp_equiv_fwd e.toEquiv g₁
  have ht2 : territories (g₂ ∘ e) = territories g₂ := territories_comp_equiv_fwd e.toEquiv g₂
  cases p
  · simpa only [TerritoryWin, ht1, ht2] using hg
  · simpa only [TerritoryWin, ht1, ht2] using hg

end GameSemantics

section MatchingCarrier

/-- The canonical disjoint union of `m` edges on `Fin m × Bool`, where `(i, false)` and
`(i, true)` are adjacent for each `i : Fin m`. -/
@[expose]
def matchingGraph (m : ℕ) : SimpleGraph (Fin m × Bool) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance instDecidableRelMatchingGraphAdj (m : ℕ) : DecidableRel (matchingGraph m).Adj :=
  fun u v => inferInstanceAs (Decidable (u.1 = v.1 ∧ u.2 ≠ v.2))

theorem matchingGraph_adj {m : ℕ} {u v : Fin m × Bool} :
    (matchingGraph m).Adj u v ↔ u.1 = v.1 ∧ u.2 ≠ v.2 :=
  Iff.rfl

theorem matchingGraph_neighborSum {m : ℕ} (f : Fin m × Bool → ℕ) (i : Fin m) (b : Bool) :
    neighborSum (matchingGraph m) f (i, b) = f (i, !b) := by
  classical
  unfold neighborSum
  rw [Finset.sum_eq_single (i, !b)]
  · simp [matchingGraph]
  · intro x _ hx
    have hnot : ¬ (matchingGraph m).Adj (i, b) x := by
      rintro ⟨h1, h2⟩
      apply hx
      rcases x with ⟨j, c⟩
      simp only at h1 h2
      subst h1
      cases b <;> cases c <;> simp_all
    simp [hnot]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Any finite simple graph whose top subgraph is a perfect matching on `2 * m` vertices is
isomorphic to `matchingGraph m`. -/
theorem exists_iso_matchingGraph_of_isPerfectMatching {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : ℕ) (hpm : (⊤ : G.Subgraph).IsPerfectMatching)
    (hcard : Fintype.card V = 2 * m) :
    Nonempty (G ≃g matchingGraph m) := by
  classical
  let ord : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have huniq : ∀ v : V, ∃! w : V, G.Adj v w := by
    intro v
    obtain ⟨w, hw, hwu⟩ := (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hpm) v
    exact ⟨w, hw, fun u hu => hwu u hu⟩
  let mate : V → V := fun v => (huniq v).choose
  have hmate_adj : ∀ v, G.Adj v (mate v) := fun v => (huniq v).choose_spec.1
  have hmate_eq : ∀ {v w}, G.Adj v w → w = mate v := fun {v w} h =>
    (huniq v).choose_spec.2 w h
  have hmate_inv : ∀ v, mate (mate v) = v := fun v =>
    (hmate_eq (G.symm.symm _ _ (hmate_adj v))).symm
  have hmate_ne : ∀ v, mate v ≠ v := by
    intro v h
    have h1 := hmate_adj v
    rw [h] at h1
    exact G.loopless.irrefl v h1
  let low : Finset V := Finset.univ.filter fun v => ord v < ord (mate v)
  let high : Finset V := Finset.univ.filter fun v => ord (mate v) < ord v
  have hdisj : Disjoint low high := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h2
    exact lt_asymm h1 h2
  have hunion : low ∪ high = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, low, high]
    have hne : ord v ≠ ord (mate v) := fun h => hmate_ne v (ord.injective h).symm
    exact lt_or_gt_of_ne hne
  have hcard_eq : low.card = high.card := by
    refine Finset.card_bij (fun v _ => mate v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, low, high] at hv ⊢
      rwa [hmate_inv]
    · intro v₁ _ v₂ _ h
      have := congrArg mate h
      rwa [hmate_inv, hmate_inv] at this
    · intro w hw
      refine ⟨mate w, ?_, hmate_inv w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, low, high] at hw ⊢
      rwa [hmate_inv]
  have hlow_card : low.card = m := by
    have hsum : low.card + high.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    omega
  let eLow : Fin m ≃ {v : V // v ∈ low} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hlow_card])).symm
  let toFun : Fin m × Bool → V := fun ⟨i, b⟩ => if b then mate (eLow i).1 else (eLow i).1
  have hinj : Function.Injective toFun := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    have hi₁ : (eLow i₁).1 ∈ low := (eLow i₁).2
    have hi₂ : (eLow i₂).1 ∈ low := (eLow i₂).2
    cases b₁ <;> cases b₂
    · simp only [toFun, Bool.false_eq_true, ↓reduceIte] at h
      have : eLow i₁ = eLow i₂ := Subtype.ext h
      exact Prod.ext (eLow.injective this) rfl
    · simp only [toFun, Bool.false_eq_true, ↓reduceIte] at h
      have hm : mate (eLow i₂).1 ∈ high := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, low, high] at hi₂ ⊢
        rwa [hmate_inv]
      exact (Finset.disjoint_left.mp hdisj hi₁ (h ▸ hm)).elim
    · simp only [toFun, Bool.false_eq_true, ↓reduceIte] at h
      have hm : mate (eLow i₁).1 ∈ high := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, low, high] at hi₁ ⊢
        rwa [hmate_inv]
      exact (Finset.disjoint_left.mp hdisj hi₂ (h ▸ hm)).elim
    · simp only [toFun, ↓reduceIte] at h
      have h' := congrArg mate h
      rw [hmate_inv, hmate_inv] at h'
      exact Prod.ext (eLow.injective (Subtype.ext h')) rfl
  have hcard_prod : Fintype.card (Fin m × Bool) = Fintype.card V := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hcard, mul_comm]
  let eqv : Fin m × Bool ≃ V :=
    Equiv.ofBijective toFun
      ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, hcard_prod⟩)
  let iso : matchingGraph m ≃g G :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
        change G.Adj (toFun (i₁, b₁)) (toFun (i₂, b₂)) ↔ i₁ = i₂ ∧ b₁ ≠ b₂
        constructor
        · intro hadj
          have h2 : toFun (i₂, b₂) = mate (toFun (i₁, b₁)) := hmate_eq hadj
          have hmate_toFun : mate (toFun (i₁, b₁)) = toFun (i₁, !b₁) := by
            cases b₁ <;> simp [toFun, hmate_inv]
          rw [hmate_toFun] at h2
          have hpair : (i₂, b₂) = (i₁, !b₁) := hinj h2
          rcases Prod.mk.inj hpair with ⟨rfl, hb⟩
          refine ⟨rfl, ?_⟩
          cases b₁ <;> simp_all
        · rintro ⟨rfl, hb⟩
          cases b₁ <;> cases b₂
          · exact (hb rfl).elim
          · simp only [toFun, Bool.false_eq_true, ↓reduceIte]
            exact hmate_adj _
          · simp only [toFun, Bool.false_eq_true, ↓reduceIte]
            exact G.symm.symm _ _ (hmate_adj _)
          · exact (hb rfl).elim }
  exact ⟨iso.symm⟩

end MatchingCarrier

end Papers.arxiv_2406_05742
