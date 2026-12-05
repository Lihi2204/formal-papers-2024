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

public import Papers.arxiv_2406_05742.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Matching Game Foundations and Basic Drawing Strategies

This module establishes the attack-phase determinism invariants on `matchingGraph m`, a generic
closed-invariant induction principle for `PlacementGoal`, edge-level placement lemmas, and the
basic drawing strategies of Section 4.1 (*Matchings*) of *A Little Aggression Goes a Long Way*
(`arXiv:2406.05742`).

## Main definitions

* `Papers.arxiv_2406_05742.edgeSurvL`, `Papers.arxiv_2406_05742.edgeSurvR`,
  `Papers.arxiv_2406_05742.edgeTroopsL`, `Papers.arxiv_2406_05742.edgeTroopsR`: exact
  edge-by-edge post-attack surviving territory and troop contributions on `matchingGraph m`.
* `Papers.arxiv_2406_05742.IsEmptyEdge`, `Papers.arxiv_2406_05742.PairedBoard`,
  `Papers.arxiv_2406_05742.emptyEdges`: edge-occupancy predicates for paired matching play.

## Main results

* `Papers.arxiv_2406_05742.attackGoal_matchingGraph_of_edgeSum`: attack-phase determinism on
  `matchingGraph m`.
* `Papers.arxiv_2406_05742.placementGoal_of_closed_inv`: closed-invariant induction for
  `PlacementGoal` on arbitrary finite simple graphs.
* `Papers.arxiv_2406_05742.raj_drawingStrategy_matching` and
  `Papers.arxiv_2406_05742.raj_drawingStrategy_of_isPerfectMatching`: **Lemma
  `lem:raj-draw-matching`** — Raj has a drawing strategy on any matching.
* `Papers.arxiv_2406_05742.lata_territoryDrawingStrategy_matching_of_two_mul_le`,
  `Papers.arxiv_2406_05742.lata_territoryDrawingStrategy_of_isPerfectMatching`, and
  `Papers.arxiv_2406_05742.lata_drawingStrategy_matching_of_le_one`: valid territory-only and
  `T ≤ 1` companions to the unlabeled Lemma (`main.tex:356`).

## References

* J. Krishnan, N. Misra, S. G. Nanoti, *A Little Aggression Goes a Long Way*, `arXiv:2406.05742`,
  2024.
-/

public section

namespace Papers.arxiv_2406_05742

/-! ### Attack-phase determinism on `matchingGraph m` -/

/-- Surviving Lata territory count on edge `i` of `matchingGraph m` after all attacks resolve. -/
@[expose]
def edgeSurvL {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) (i : Fin m) : ℕ :=
  (if 0 < f₁ (i, false) ∧ f₂ (i, true) ≤ f₁ (i, false) then 1 else 0) +
  (if 0 < f₁ (i, true) ∧ f₂ (i, false) ≤ f₁ (i, true) then 1 else 0)

/-- Surviving Raj territory count on edge `i` of `matchingGraph m` after all attacks resolve. -/
@[expose]
def edgeSurvR {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) (i : Fin m) : ℕ :=
  (if 0 < f₂ (i, false) ∧ f₁ (i, true) ≤ f₂ (i, false) then 1 else 0) +
  (if 0 < f₂ (i, true) ∧ f₁ (i, false) ≤ f₂ (i, true) then 1 else 0)

/-- Surviving Lata troop count on edge `i` of `matchingGraph m` after all attacks resolve. -/
@[expose]
def edgeTroopsL {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) (i : Fin m) : ℕ :=
  (if f₂ (i, true) ≤ f₁ (i, false) then f₁ (i, false) else 0) +
  (if f₂ (i, false) ≤ f₁ (i, true) then f₁ (i, true) else 0)

/-- Surviving Raj troop count on edge `i` of `matchingGraph m` after all attacks resolve. -/
@[expose]
def edgeTroopsR {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) (i : Fin m) : ℕ :=
  (if f₁ (i, true) ≤ f₂ (i, false) then f₂ (i, false) else 0) +
  (if f₁ (i, false) ≤ f₂ (i, true) then f₂ (i, true) else 0)

/-- Total post-attack surviving Lata territories on `matchingGraph m`. -/
@[expose]
def matchingSurvL {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) : ℕ :=
  ∑ i : Fin m, edgeSurvL f₁ f₂ i

/-- Total post-attack surviving Raj territories on `matchingGraph m`. -/
@[expose]
def matchingSurvR {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) : ℕ :=
  ∑ i : Fin m, edgeSurvR f₁ f₂ i

/-- Total post-attack surviving Lata troops on `matchingGraph m`. -/
@[expose]
def matchingTroopsL {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) : ℕ :=
  ∑ i : Fin m, edgeTroopsL f₁ f₂ i

/-- Total post-attack surviving Raj troops on `matchingGraph m`. -/
@[expose]
def matchingTroopsR {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) : ℕ :=
  ∑ i : Fin m, edgeTroopsR f₁ f₂ i

theorem edgeSurvL_eq {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) (i : Fin m) :
    edgeSurvL f₁ f₂ i =
      (if 0 < f₁ (i, false) ∧ f₂ (i, true) ≤ f₁ (i, false) then 1 else 0) +
      (if 0 < f₁ (i, true) ∧ f₂ (i, false) ≤ f₁ (i, true) then 1 else 0) := rfl

theorem edgeSurvR_eq {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) (i : Fin m) :
    edgeSurvR f₁ f₂ i =
      (if 0 < f₂ (i, false) ∧ f₁ (i, true) ≤ f₂ (i, false) then 1 else 0) +
      (if 0 < f₂ (i, true) ∧ f₁ (i, false) ≤ f₂ (i, true) then 1 else 0) := rfl

theorem edgeTroopsL_eq {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) (i : Fin m) :
    edgeTroopsL f₁ f₂ i =
      (if f₂ (i, true) ≤ f₁ (i, false) then f₁ (i, false) else 0) +
      (if f₂ (i, false) ≤ f₁ (i, true) then f₁ (i, true) else 0) := rfl

theorem edgeTroopsR_eq {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) (i : Fin m) :
    edgeTroopsR f₁ f₂ i =
      (if f₁ (i, true) ≤ f₂ (i, false) then f₂ (i, false) else 0) +
      (if f₁ (i, false) ≤ f₂ (i, true) then f₂ (i, true) else 0) := rfl

theorem matchingSurvL_eq_sum {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) :
    matchingSurvL f₁ f₂ = ∑ i : Fin m, edgeSurvL f₁ f₂ i := rfl

theorem matchingSurvR_eq_sum {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) :
    matchingSurvR f₁ f₂ = ∑ i : Fin m, edgeSurvR f₁ f₂ i := rfl

theorem matchingTroopsL_eq_sum {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) :
    matchingTroopsL f₁ f₂ = ∑ i : Fin m, edgeTroopsL f₁ f₂ i := rfl

theorem matchingTroopsR_eq_sum {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) :
    matchingTroopsR f₁ f₂ = ∑ i : Fin m, edgeTroopsR f₁ f₂ i := rfl

@[simp]
theorem edgeSurvL_zero {m : ℕ} (i : Fin m) :
    edgeSurvL (fun _ : Fin m × Bool => 0) (fun _ => 0) i = 0 := by
  simp [edgeSurvL]

@[simp]
theorem edgeSurvR_zero {m : ℕ} (i : Fin m) :
    edgeSurvR (fun _ : Fin m × Bool => 0) (fun _ => 0) i = 0 := by
  simp [edgeSurvR]

@[simp]
theorem edgeTroopsL_zero {m : ℕ} (i : Fin m) :
    edgeTroopsL (fun _ : Fin m × Bool => 0) (fun _ => 0) i = 0 := by
  simp [edgeTroopsL]

@[simp]
theorem edgeTroopsR_zero {m : ℕ} (i : Fin m) :
    edgeTroopsR (fun _ : Fin m × Bool => 0) (fun _ => 0) i = 0 := by
  simp [edgeTroopsR]

@[simp]
theorem matchingSurvL_zero {m : ℕ} :
    matchingSurvL (fun _ : Fin m × Bool => 0) (fun _ => 0) = 0 := by
  simp [matchingSurvL]

@[simp]
theorem matchingSurvR_zero {m : ℕ} :
    matchingSurvR (fun _ : Fin m × Bool => 0) (fun _ => 0) = 0 := by
  simp [matchingSurvR]

@[simp]
theorem matchingTroopsL_zero {m : ℕ} :
    matchingTroopsL (fun _ : Fin m × Bool => 0) (fun _ => 0) = 0 := by
  simp [matchingTroopsL]

@[simp]
theorem matchingTroopsR_zero {m : ℕ} :
    matchingTroopsR (fun _ : Fin m × Bool => 0) (fun _ => 0) = 0 := by
  simp [matchingTroopsR]

private theorem matching_isVulnerableTo_lata_iff {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ)
    (i : Fin m) (b : Bool) :
    IsVulnerableTo (matchingGraph m) .lata f₁ f₂ (i, b) ↔
      0 < f₂ (i, b) ∧ f₂ (i, b) < f₁ (i, !b) := by
  rw [isVulnerableTo_lata_iff, matchingGraph_neighborSum]

private theorem matching_isVulnerableTo_raj_iff {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ)
    (i : Fin m) (b : Bool) :
    IsVulnerableTo (matchingGraph m) .raj f₁ f₂ (i, b) ↔
      0 < f₁ (i, b) ∧ f₁ (i, b) < f₂ (i, !b) := by
  rw [isVulnerableTo_raj_iff, matchingGraph_neighborSum]

private theorem edgeSums_clear_lata {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ} {v : Fin m × Bool}
    (hv : IsVulnerableTo (matchingGraph m) .lata f₁ f₂ v) :
    matchingSurvL f₁ (clearAt f₂ v) = matchingSurvL f₁ f₂ ∧
    matchingSurvR f₁ (clearAt f₂ v) = matchingSurvR f₁ f₂ ∧
    matchingTroopsL f₁ (clearAt f₂ v) = matchingTroopsL f₁ f₂ ∧
    matchingTroopsR f₁ (clearAt f₂ v) = matchingTroopsR f₁ f₂ := by
  rcases v with ⟨i₀, b₀⟩
  rw [matching_isVulnerableTo_lata_iff] at hv
  refine ⟨Finset.sum_congr rfl fun i _ => ?_, Finset.sum_congr rfl fun i _ => ?_,
    Finset.sum_congr rfl fun i _ => ?_, Finset.sum_congr rfl fun i _ => ?_⟩
  · unfold edgeSurvL
    by_cases hi : i = i₀
    · subst hi; cases b₀ <;> (simp [clearAt_apply] at hv ⊢; split_ifs) <;> omega
    · have h1 : (i, false) ≠ (i₀, b₀) := fun h => hi (congrArg Prod.fst h)
      have h2 : (i, true) ≠ (i₀, b₀) := fun h => hi (congrArg Prod.fst h)
      simp [clearAt_of_ne _ h1, clearAt_of_ne _ h2]
  · unfold edgeSurvR
    by_cases hi : i = i₀
    · subst hi; cases b₀ <;> simp [clearAt_apply] at hv ⊢ <;> omega
    · have h1 : (i, false) ≠ (i₀, b₀) := fun h => hi (congrArg Prod.fst h)
      have h2 : (i, true) ≠ (i₀, b₀) := fun h => hi (congrArg Prod.fst h)
      simp [clearAt_of_ne _ h1, clearAt_of_ne _ h2]
  · unfold edgeTroopsL
    by_cases hi : i = i₀
    · subst hi; cases b₀ <;> simp [clearAt_apply] at hv ⊢ <;> omega
    · have h1 : (i, false) ≠ (i₀, b₀) := fun h => hi (congrArg Prod.fst h)
      have h2 : (i, true) ≠ (i₀, b₀) := fun h => hi (congrArg Prod.fst h)
      simp [clearAt_of_ne _ h1, clearAt_of_ne _ h2]
  · unfold edgeTroopsR
    by_cases hi : i = i₀
    · subst hi; cases b₀ <;> simp [clearAt_apply] at hv ⊢ <;> omega
    · have h1 : (i, false) ≠ (i₀, b₀) := fun h => hi (congrArg Prod.fst h)
      have h2 : (i, true) ≠ (i₀, b₀) := fun h => hi (congrArg Prod.fst h)
      simp [clearAt_of_ne _ h1, clearAt_of_ne _ h2]

private theorem edgeSums_clear_raj {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ} {v : Fin m × Bool}
    (hv : IsVulnerableTo (matchingGraph m) .raj f₁ f₂ v) :
    matchingSurvL (clearAt f₁ v) f₂ = matchingSurvL f₁ f₂ ∧
    matchingSurvR (clearAt f₁ v) f₂ = matchingSurvR f₁ f₂ ∧
    matchingTroopsL (clearAt f₁ v) f₂ = matchingTroopsL f₁ f₂ ∧
    matchingTroopsR (clearAt f₁ v) f₂ = matchingTroopsR f₁ f₂ := by
  rcases v with ⟨i₀, b₀⟩
  rw [matching_isVulnerableTo_raj_iff] at hv
  refine ⟨Finset.sum_congr rfl fun i _ => ?_, Finset.sum_congr rfl fun i _ => ?_,
    Finset.sum_congr rfl fun i _ => ?_, Finset.sum_congr rfl fun i _ => ?_⟩
  · unfold edgeSurvL
    by_cases hi : i = i₀
    · subst hi; cases b₀ <;> simp [clearAt_apply] at hv ⊢ <;> omega
    · have h1 : (i, false) ≠ (i₀, b₀) := fun h => hi (congrArg Prod.fst h)
      have h2 : (i, true) ≠ (i₀, b₀) := fun h => hi (congrArg Prod.fst h)
      simp [clearAt_of_ne _ h1, clearAt_of_ne _ h2]
  · unfold edgeSurvR
    by_cases hi : i = i₀
    · subst hi; cases b₀ <;> (simp [clearAt_apply] at hv ⊢; split_ifs) <;> omega
    · have h1 : (i, false) ≠ (i₀, b₀) := fun h => hi (congrArg Prod.fst h)
      have h2 : (i, true) ≠ (i₀, b₀) := fun h => hi (congrArg Prod.fst h)
      simp [clearAt_of_ne _ h1, clearAt_of_ne _ h2]
  · unfold edgeTroopsL
    by_cases hi : i = i₀
    · subst hi; cases b₀ <;> simp [clearAt_apply] at hv ⊢ <;> omega
    · have h1 : (i, false) ≠ (i₀, b₀) := fun h => hi (congrArg Prod.fst h)
      have h2 : (i, true) ≠ (i₀, b₀) := fun h => hi (congrArg Prod.fst h)
      simp [clearAt_of_ne _ h1, clearAt_of_ne _ h2]
  · unfold edgeTroopsR
    by_cases hi : i = i₀
    · subst hi; cases b₀ <;> simp [clearAt_apply] at hv ⊢ <;> omega
    · have h1 : (i, false) ≠ (i₀, b₀) := fun h => hi (congrArg Prod.fst h)
      have h2 : (i, true) ≠ (i₀, b₀) := fun h => hi (congrArg Prod.fst h)
      simp [clearAt_of_ne _ h1, clearAt_of_ne _ h2]

theorem sum_prod_bool {m : ℕ} (g : Fin m × Bool → ℕ) :
    (∑ v : Fin m × Bool, g v) = ∑ i : Fin m, (g (i, false) + g (i, true)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, add_comm]

theorem territories_eq_sum_ite {V : Type*} [Fintype V] (f : V → ℕ) :
    territories f = ∑ v : V, if 0 < f v then 1 else 0 := by
  classical
  rw [territories_eq_card_filter]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]

private theorem edgeSums_terminal {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ}
    (hL : ∀ v, ¬ IsVulnerableTo (matchingGraph m) .lata f₁ f₂ v)
    (hR : ∀ v, ¬ IsVulnerableTo (matchingGraph m) .raj f₁ f₂ v) :
    territories f₁ = matchingSurvL f₁ f₂ ∧
    territories f₂ = matchingSurvR f₁ f₂ ∧
    totalTroops f₁ = matchingTroopsL f₁ f₂ ∧
    totalTroops f₂ = matchingTroopsR f₁ f₂ := by
  have hnoR : ∀ i b, 0 < f₁ (i, b) → f₂ (i, !b) ≤ f₁ (i, b) := by
    intro i b hpos
    by_contra hlt
    exact hR (i, b) ((matching_isVulnerableTo_raj_iff f₁ f₂ i b).mpr ⟨hpos, by omega⟩)
  have hnoL : ∀ i b, 0 < f₂ (i, b) → f₁ (i, !b) ≤ f₂ (i, b) := by
    intro i b hpos
    by_contra hlt
    exact hL (i, b) ((matching_isVulnerableTo_lata_iff f₁ f₂ i b).mpr ⟨hpos, by omega⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [territories_eq_sum_ite, sum_prod_bool]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold edgeSurvL
    have h1 := hnoR i false
    have h2 := hnoR i true
    simp only [Bool.not_false, Bool.not_true] at h1 h2
    split_ifs <;> omega
  · rw [territories_eq_sum_ite, sum_prod_bool]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold edgeSurvR
    have h1 := hnoL i false
    have h2 := hnoL i true
    simp only [Bool.not_false, Bool.not_true] at h1 h2
    split_ifs <;> omega
  · rw [totalTroops_eq_sum, matchingTroopsL_eq_sum]
    rw [sum_prod_bool]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold edgeTroopsL
    have h1 := hnoR i false
    have h2 := hnoR i true
    simp only [Bool.not_false, Bool.not_true] at h1 h2
    split_ifs <;> omega
  · rw [totalTroops_eq_sum, matchingTroopsR_eq_sum]
    rw [sum_prod_bool]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold edgeTroopsR
    have h1 := hnoL i false
    have h2 := hnoL i true
    simp only [Bool.not_false, Bool.not_true] at h1 h2
    split_ifs <;> omega

private theorem territories_clearAt_lt {V : Type*} [Fintype V] {f : V → ℕ} {v : V}
    (hv : 0 < f v) : territories (clearAt f v) < territories f := by
  rw [territories_eq_card_filter, territories_eq_card_filter]
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun u hu => ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    by_cases huv : u = v
    · subst huv; simp [clearAt_self] at hu
    · rwa [clearAt_of_ne _ huv] at hu
  · intro heq
    have hmem : v ∈ Finset.univ.filter (fun u => 0 < f u) := by simp [hv]
    rw [← heq] at hmem
    have hlt := (Finset.mem_filter.mp hmem).2
    simp [clearAt_self] at hlt

/-- **Matching Attack-Phase Determinism**: on `matchingGraph m`, any outcome predicate `Q`
depending only on `(territories f₁, territories f₂, totalTroops f₁, totalTroops f₂)` is forced for
every mover and every first attacker whenever `Q` holds for the closed-form edge-by-edge sums. -/
theorem attackGoal_matchingGraph_of_edgeSum {m : ℕ}
    {Q : ℕ → ℕ → ℕ → ℕ → Prop} {mover turn : Player} {f₁ f₂ : Fin m × Bool → ℕ}
    (hQ : Q (matchingSurvL f₁ f₂) (matchingSurvR f₁ f₂)
      (matchingTroopsL f₁ f₂) (matchingTroopsR f₁ f₂)) :
    AttackGoal (matchingGraph m)
      (fun g₁ g₂ => Q (territories g₁) (territories g₂) (totalTroops g₁) (totalTroops g₂))
      mover turn f₁ f₂ := by
  suffices ∀ n : ℕ, ∀ (turn : Player) (f₁ f₂ : Fin m × Bool → ℕ),
      territories f₁ + territories f₂ = n →
      Q (matchingSurvL f₁ f₂) (matchingSurvR f₁ f₂)
        (matchingTroopsL f₁ f₂) (matchingTroopsR f₁ f₂) →
      AttackGoal (matchingGraph m)
        (fun g₁ g₂ => Q (territories g₁) (territories g₂) (totalTroops g₁) (totalTroops g₂))
        mover turn f₁ f₂ from this _ turn f₁ f₂ rfl hQ
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro turn f₁ f₂ hn hQ'
    by_cases hL : ∃ v, IsVulnerableTo (matchingGraph m) .lata f₁ f₂ v
    · by_cases hturn : turn = mover
      · subst turn
        cases mover
        · obtain ⟨v, hv⟩ := hL
          have hinv := edgeSums_clear_lata hv
          have hlt : territories f₁ + territories (clearAt f₂ v) < n := by
            have := territories_clearAt_lt hv.1; omega
          refine .moveOwn v hv ?_
          simpa only [applyAttackLata_lata, applyAttackRaj_lata, Player.other_lata] using
            ih _ hlt .raj f₁ (clearAt f₂ v) rfl (by rwa [hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2])
        · by_cases hR : ∃ v, IsVulnerableTo (matchingGraph m) .raj f₁ f₂ v
          · obtain ⟨v, hv⟩ := hR
            have hinv := edgeSums_clear_raj hv
            have hlt : territories (clearAt f₁ v) + territories f₂ < n := by
              have := territories_clearAt_lt hv.1; omega
            refine .moveOwn v hv ?_
            simpa only [applyAttackLata_raj, applyAttackRaj_raj, Player.other_raj] using
              ih _ hlt .lata (clearAt f₁ v) f₂ rfl
                (by rwa [hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2])
          · have hnoR : ∀ v, ¬ IsVulnerableTo (matchingGraph m) .raj f₁ f₂ v := fun v hv =>
              hR ⟨v, hv⟩
            refine .pass hnoR hL ?_
            refine .moveOpp hL fun w hw => ?_
            have hinv := edgeSums_clear_lata hw
            have hlt : territories f₁ + territories (clearAt f₂ w) < n := by
              have := territories_clearAt_lt hw.1; omega
            simpa only [applyAttackLata_lata, applyAttackRaj_lata, Player.other_raj] using
              ih _ hlt .raj f₁ (clearAt f₂ w) rfl
                (by rwa [hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2])
      · have hturn_eq : turn = mover.other := by cases mover <;> cases turn <;> simp_all
        subst turn
        cases mover
        · by_cases hR : ∃ v, IsVulnerableTo (matchingGraph m) .raj f₁ f₂ v
          · refine .moveOpp hR fun w hw => ?_
            have hinv := edgeSums_clear_raj hw
            have hlt : territories (clearAt f₁ w) + territories f₂ < n := by
              have := territories_clearAt_lt hw.1; omega
            simpa only [applyAttackLata_raj, applyAttackRaj_raj, Player.other_lata] using
              ih _ hlt .lata (clearAt f₁ w) f₂ rfl
                (by rwa [hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2])
          · have hnoR : ∀ v, ¬ IsVulnerableTo (matchingGraph m) .raj f₁ f₂ v := fun v hv =>
              hR ⟨v, hv⟩
            refine .pass hnoR hL ?_
            obtain ⟨v, hv⟩ := hL
            have hinv := edgeSums_clear_lata hv
            have hlt : territories f₁ + territories (clearAt f₂ v) < n := by
              have := territories_clearAt_lt hv.1; omega
            refine .moveOwn v hv ?_
            simpa only [applyAttackLata_lata, applyAttackRaj_lata, Player.other_lata] using
              ih _ hlt .raj f₁ (clearAt f₂ v) rfl
                (by rwa [hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2])
        · refine .moveOpp hL fun w hw => ?_
          have hinv := edgeSums_clear_lata hw
          have hlt : territories f₁ + territories (clearAt f₂ w) < n := by
            have := territories_clearAt_lt hw.1; omega
          simpa only [applyAttackLata_lata, applyAttackRaj_lata, Player.other_raj] using
            ih _ hlt .raj f₁ (clearAt f₂ w) rfl
              (by rwa [hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2])
    · have hnoL : ∀ v, ¬ IsVulnerableTo (matchingGraph m) .lata f₁ f₂ v := fun v hv => hL ⟨v, hv⟩
      by_cases hR : ∃ v, IsVulnerableTo (matchingGraph m) .raj f₁ f₂ v
      · by_cases hturn : turn = mover
        · subst turn
          cases mover
          · refine .pass hnoL hR ?_
            refine .moveOpp hR fun w hw => ?_
            have hinv := edgeSums_clear_raj hw
            have hlt : territories (clearAt f₁ w) + territories f₂ < n := by
              have := territories_clearAt_lt hw.1; omega
            simpa only [applyAttackLata_raj, applyAttackRaj_raj, Player.other_lata] using
              ih _ hlt .lata (clearAt f₁ w) f₂ rfl
                (by rwa [hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2])
          · obtain ⟨v, hv⟩ := hR
            have hinv := edgeSums_clear_raj hv
            have hlt : territories (clearAt f₁ v) + territories f₂ < n := by
              have := territories_clearAt_lt hv.1; omega
            refine .moveOwn v hv ?_
            simpa only [applyAttackLata_raj, applyAttackRaj_raj, Player.other_raj] using
              ih _ hlt .lata (clearAt f₁ v) f₂ rfl
                (by rwa [hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2])
        · have hturn_eq : turn = mover.other := by cases mover <;> cases turn <;> simp_all
          subst turn
          cases mover
          · refine .moveOpp hR fun w hw => ?_
            have hinv := edgeSums_clear_raj hw
            have hlt : territories (clearAt f₁ w) + territories f₂ < n := by
              have := territories_clearAt_lt hw.1; omega
            simpa only [applyAttackLata_raj, applyAttackRaj_raj, Player.other_lata] using
              ih _ hlt .lata (clearAt f₁ w) f₂ rfl
                (by rwa [hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2])
          · refine .pass hnoL hR ?_
            obtain ⟨v, hv⟩ := hR
            have hinv := edgeSums_clear_raj hv
            have hlt : territories (clearAt f₁ v) + territories f₂ < n := by
              have := territories_clearAt_lt hv.1; omega
            refine .moveOwn v hv ?_
            simpa only [applyAttackLata_raj, applyAttackRaj_raj, Player.other_raj] using
              ih _ hlt .lata (clearAt f₁ v) f₂ rfl
                (by rwa [hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2])
      · have hnoR : ∀ v, ¬ IsVulnerableTo (matchingGraph m) .raj f₁ f₂ v := fun v hv => hR ⟨v, hv⟩
        have ht := edgeSums_terminal hnoL hnoR
        refine .done hnoL hnoR ?_
        rwa [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2]

/-- Specialized attack-phase determinism for `boardOutcome` predicates on `matchingGraph m`. -/
theorem attackGoal_matchingGraph_outcome {m : ℕ} {R : Outcome → Prop} {mover turn : Player}
    {f₁ f₂ : Fin m × Bool → ℕ}
    (hR : R (if matchingSurvL f₁ f₂ > matchingSurvR f₁ f₂ then .lataWin
      else if matchingSurvR f₁ f₂ > matchingSurvL f₁ f₂ then .rajWin
      else if matchingTroopsL f₁ f₂ > matchingTroopsR f₁ f₂ then .lataWin
      else if matchingTroopsR f₁ f₂ > matchingTroopsL f₁ f₂ then .rajWin
      else .draw)) :
    AttackGoal (matchingGraph m) (fun g₁ g₂ => R (boardOutcome g₁ g₂)) mover turn f₁ f₂ :=
  attackGoal_matchingGraph_of_edgeSum
    (Q := fun sL sR tL tR => R (if sL > sR then .lataWin else if sR > sL then .rajWin
      else if tL > tR then .lataWin else if tR > tL then .rajWin else .draw)) hR

/-! ### Generic closed-invariant induction for placement games -/

/-- Number of currently empty vertices on a finite board `(f₁, f₂)`. -/
@[expose]
def emptyVertexCount {V : Type*} [Fintype V] (f₁ f₂ : V → ℕ) : ℕ :=
  (Finset.univ.filter fun v : V => f₁ v = 0 ∧ f₂ v = 0).card

theorem emptyVertexCount_eq_card_filter {V : Type*} [Fintype V] (f₁ f₂ : V → ℕ) :
    emptyVertexCount f₁ f₂ = (Finset.univ.filter fun v : V => f₁ v = 0 ∧ f₂ v = 0).card := rfl

@[simp]
theorem emptyVertexCount_zero {V : Type*} [Fintype V] :
    emptyVertexCount (fun _ : V => 0) (fun _ => 0) = Fintype.card V := by
  simp [emptyVertexCount]

theorem emptyVertexCount_place_lt {V : Type*} [Fintype V] {f₁ f₂ : V → ℕ}
    {p : Player} {v : V} {k : ℕ} (hv : IsEmptyVertex f₁ f₂ v) (hk : 0 < k) :
    emptyVertexCount (applyPlaceLata p v k f₁) (applyPlaceRaj p v k f₂) <
      emptyVertexCount f₁ f₂ := by
  unfold emptyVertexCount
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun u hu => ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    by_cases huv : u = v
    · subst huv
      cases p <;> simp [placeAt_self] at hu <;> omega
    · cases p <;>
        simpa only [applyPlaceLata_lata, applyPlaceLata_raj, applyPlaceRaj_lata,
          applyPlaceRaj_raj, placeAt_of_ne _ huv] using hu
  · intro heq
    have hmem : v ∈ Finset.univ.filter (fun u => f₁ u = 0 ∧ f₂ u = 0) := by
      simp [hv.1, hv.2]
    rw [← heq] at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases p <;> simp [placeAt_self] at hmem <;> omega

/-- General closed-invariant induction principle for `PlacementGoal`: any invariant preserved by
single-player passes, a chosen move for `mover`, and all legal opponent moves, and implying
`AttackGoal` once neither player can place, yields a `PlacementGoal` strategy. -/
theorem placementGoal_of_closed_inv {V : Type*} [Fintype V] {G : SimpleGraph V} {micro : Bool}
    {P : (V → ℕ) → (V → ℕ) → Prop} {mover : Player}
    (Inv : Player → (V → ℕ) → (V → ℕ) → ℕ → ℕ → Prop)
    (hTerm : ∀ f₁ f₂ tl tr t,
      ¬ CanPlace f₁ f₂ tl → ¬ CanPlace f₁ f₂ tr → Inv t f₁ f₂ tl tr →
      ∀ fa, AttackGoal G P mover fa f₁ f₂)
    (hPass : ∀ t f₁ f₂ tl tr,
      ¬ CanPlace f₁ f₂ (budgetOf t tl tr) → CanPlace f₁ f₂ (budgetOf t.other tl tr) →
      Inv t f₁ f₂ tl tr → Inv t.other f₁ f₂ tl tr)
    (hOwn : ∀ f₁ f₂ tl tr,
      CanPlace f₁ f₂ (budgetOf mover tl tr) → Inv mover f₁ f₂ tl tr →
      ∃ v k, IsEmptyVertex f₁ f₂ v ∧ LegalTroops micro (budgetOf mover tl tr) k ∧
        Inv mover.other (applyPlaceLata mover v k f₁) (applyPlaceRaj mover v k f₂)
          (applyBudgetLata mover k tl) (applyBudgetRaj mover k tr))
    (hOpp : ∀ f₁ f₂ tl tr,
      CanPlace f₁ f₂ (budgetOf mover.other tl tr) → Inv mover.other f₁ f₂ tl tr →
      ∀ v k, IsEmptyVertex f₁ f₂ v → LegalTroops micro (budgetOf mover.other tl tr) k →
        Inv mover (applyPlaceLata mover.other v k f₁) (applyPlaceRaj mover.other v k f₂)
          (applyBudgetLata mover.other k tl) (applyBudgetRaj mover.other k tr))
    {turn : Player} {fp : Option Player} {pp : Bool} {f₁ f₂ : V → ℕ} {tl tr : ℕ}
    (hI : Inv turn f₁ f₂ tl tr)
    (hpp : pp = true → ¬ CanPlace f₁ f₂ (budgetOf turn.other tl tr)) :
    PlacementGoal G micro P mover turn fp pp f₁ f₂ tl tr := by
  suffices ∀ n : ℕ, ∀ (turn : Player) (fp : Option Player) (pp : Bool) (f₁ f₂ : V → ℕ) (tl tr : ℕ),
      2 * emptyVertexCount f₁ f₂ + (if pp then 0 else 1) = n →
      Inv turn f₁ f₂ tl tr →
      (pp = true → ¬ CanPlace f₁ f₂ (budgetOf turn.other tl tr)) →
      PlacementGoal G micro P mover turn fp pp f₁ f₂ tl tr from
    this _ turn fp pp f₁ f₂ tl tr rfl hI hpp
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro turn fp pp f₁ f₂ tl tr hn hI' hpp'
    by_cases hcan : CanPlace f₁ f₂ (budgetOf turn tl tr)
    · by_cases hturn : turn = mover
      · subst turn
        obtain ⟨v, k, hv, hk, hnext⟩ := hOwn f₁ f₂ tl tr hcan hI'
        have hpos := (legalTroops_pos hk).1
        have hlt := emptyVertexCount_place_lt (p := mover) hv hpos
        refine .moveOwn v k hv hk ?_
        have hlt_n : 2 * emptyVertexCount (applyPlaceLata mover v k f₁)
            (applyPlaceRaj mover v k f₂) + (if false then 0 else 1) < n := by
          cases pp <;> simp at hn ⊢ <;> omega
        exact ih _ hlt_n mover.other fp false _ _ _ _ rfl hnext (by simp)
      · have hturn_eq : turn = mover.other := by cases mover <;> cases turn <;> simp_all
        subst turn
        refine .moveOpp hcan fun v k hv hk => ?_
        have hpos := (legalTroops_pos hk).1
        have hlt := emptyVertexCount_place_lt (p := mover.other) hv hpos
        have hlt_n : 2 * emptyVertexCount (applyPlaceLata mover.other v k f₁)
            (applyPlaceRaj mover.other v k f₂) + (if false then 0 else 1) < n := by
          cases pp <;> simp at hn ⊢ <;> omega
        exact ih _ hlt_n mover fp false _ _ _ _ rfl
          (hOpp f₁ f₂ tl tr hcan hI' v k hv hk) (by simp)
    · cases pp
      · by_cases hother : CanPlace f₁ f₂ (budgetOf turn.other tl tr)
        · refine .pass hcan ?_
          have hlt_n : 2 * emptyVertexCount f₁ f₂ + (if true then 0 else 1) < n := by
            simp at hn ⊢; omega
          refine ih _ hlt_n turn.other (fp.or (some turn)) true f₁ f₂ tl tr rfl
            (hPass turn f₁ f₂ tl tr hcan hother hI') ?_
          intro _
          simpa [Player.other_other] using hcan
        · have hboth : ¬ CanPlace f₁ f₂ tl ∧ ¬ CanPlace f₁ f₂ tr := by
            cases turn
            · exact ⟨hcan, hother⟩
            · exact ⟨hother, hcan⟩
          exact .pass hcan (.toAttack hother (hTerm f₁ f₂ tl tr turn hboth.1 hboth.2 hI' _))
      · have hother := hpp' rfl
        have hboth : ¬ CanPlace f₁ f₂ tl ∧ ¬ CanPlace f₁ f₂ tr := by
          cases turn
          · exact ⟨hcan, hother⟩
          · exact ⟨hother, hcan⟩
        exact .toAttack hcan (hTerm f₁ f₂ tl tr turn hboth.1 hboth.2 hI' _)

/-! ### Edge-level helpers for matching placement proofs -/

/-- Edge `i` of `matchingGraph m` has both endpoints currently unoccupied. -/
@[expose]
def IsEmptyEdge {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) (i : Fin m) : Prop :=
  IsEmptyVertex f₁ f₂ (i, false) ∧ IsEmptyVertex f₁ f₂ (i, true)

theorem isEmptyEdge_iff {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ} {i : Fin m} :
    IsEmptyEdge f₁ f₂ i ↔
      IsEmptyVertex f₁ f₂ (i, false) ∧ IsEmptyVertex f₁ f₂ (i, true) := Iff.rfl

/-- Every edge of `matchingGraph m` is either completely empty or completely occupied. -/
@[expose]
def PairedBoard {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) : Prop :=
  ∀ i : Fin m, IsEmptyEdge f₁ f₂ i ∨
    (¬ IsEmptyVertex f₁ f₂ (i, false) ∧ ¬ IsEmptyVertex f₁ f₂ (i, true))

/-- Finset of completely empty edges on `matchingGraph m`. -/
@[expose]
def emptyEdges {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => f₁ (i, false) = 0 ∧ f₂ (i, false) = 0 ∧
    f₁ (i, true) = 0 ∧ f₂ (i, true) = 0

theorem emptyEdges_eq_filter {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) :
    emptyEdges f₁ f₂ = Finset.univ.filter (fun i => f₁ (i, false) = 0 ∧ f₂ (i, false) = 0 ∧
      f₁ (i, true) = 0 ∧ f₂ (i, true) = 0) := rfl

theorem mem_emptyEdges_iff {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ} {i : Fin m} :
    i ∈ emptyEdges f₁ f₂ ↔ IsEmptyEdge f₁ f₂ i := by
  simp [emptyEdges, IsEmptyEdge, isEmptyVertex_iff, and_assoc]

theorem edgeSurvL_zero_of_empty {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ} {i : Fin m}
    (hi : IsEmptyEdge f₁ f₂ i) : edgeSurvL f₁ f₂ i = 0 := by
  rcases hi with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  simp [edgeSurvL, h1, h2, h3, h4]

theorem edgeSurvR_zero_of_empty {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ} {i : Fin m}
    (hi : IsEmptyEdge f₁ f₂ i) : edgeSurvR f₁ f₂ i = 0 := by
  rcases hi with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  simp [edgeSurvR, h1, h2, h3, h4]

theorem edgeTroopsL_zero_of_empty {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ} {i : Fin m}
    (hi : IsEmptyEdge f₁ f₂ i) : edgeTroopsL f₁ f₂ i = 0 := by
  rcases hi with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  simp [edgeTroopsL, h1, h2, h3, h4]

theorem edgeTroopsR_zero_of_empty {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ} {i : Fin m}
    (hi : IsEmptyEdge f₁ f₂ i) : edgeTroopsR f₁ f₂ i = 0 := by
  rcases hi with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  simp [edgeTroopsR, h1, h2, h3, h4]

theorem sum_update_single {m : ℕ} (g g' : Fin m → ℕ) (i₀ : Fin m)
    (hne : ∀ j, j ≠ i₀ → g' j = g j) :
    (∑ j : Fin m, g' j) + g i₀ = (∑ j : Fin m, g j) + g' i₀ := by
  classical
  have h1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₀)
  have h2 := Finset.add_sum_erase Finset.univ g' (Finset.mem_univ i₀)
  have hcongr : ∑ j ∈ Finset.univ.erase i₀, g' j = ∑ j ∈ Finset.univ.erase i₀, g j :=
    Finset.sum_congr rfl fun j hj => hne j (Finset.ne_of_mem_erase hj)
  omega

theorem edgeSums_place_pair {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ} {i : Fin m} {b : Bool}
    {a c : ℕ} (he : IsEmptyEdge f₁ f₂ i) (ha : 0 < a) (hc : 0 < c) :
    let f₁' := placeAt f₁ (i, b) a
    let f₂' := placeAt f₂ (i, !b) c
    matchingSurvL f₁' f₂' = matchingSurvL f₁ f₂ + (if c ≤ a then 1 else 0) ∧
    matchingSurvR f₁' f₂' = matchingSurvR f₁ f₂ + (if a ≤ c then 1 else 0) ∧
    matchingTroopsL f₁' f₂' = matchingTroopsL f₁ f₂ + (if c ≤ a then a else 0) ∧
    matchingTroopsR f₁' f₂' = matchingTroopsR f₁ f₂ + (if a ≤ c then c else 0) := by
  intro f₁' f₂'
  have hne : ∀ j, j ≠ i →
      edgeSurvL f₁' f₂' j = edgeSurvL f₁ f₂ j ∧
      edgeSurvR f₁' f₂' j = edgeSurvR f₁ f₂ j ∧
      edgeTroopsL f₁' f₂' j = edgeTroopsL f₁ f₂ j ∧
      edgeTroopsR f₁' f₂' j = edgeTroopsR f₁ f₂ j := by
    intro j hj
    have h1 : (j, false) ≠ (i, b) := fun h => hj (congrArg Prod.fst h)
    have h2 : (j, true) ≠ (i, b) := fun h => hj (congrArg Prod.fst h)
    have h3 : (j, false) ≠ (i, !b) := fun h => hj (congrArg Prod.fst h)
    have h4 : (j, true) ≠ (i, !b) := fun h => hj (congrArg Prod.fst h)
    simp [f₁', f₂', edgeSurvL, edgeSurvR, edgeTroopsL, edgeTroopsR,
      placeAt_of_ne _ h1, placeAt_of_ne _ h2, placeAt_of_ne _ h3, placeAt_of_ne _ h4]
  have hs1 := sum_update_single (edgeSurvL f₁ f₂) (edgeSurvL f₁' f₂') i (fun j hj => (hne j hj).1)
  have hs2 := sum_update_single (edgeSurvR f₁ f₂) (edgeSurvR f₁' f₂') i (fun j hj => (hne j hj).2.1)
  have hs3 := sum_update_single (edgeTroopsL f₁ f₂) (edgeTroopsL f₁' f₂') i
    (fun j hj => (hne j hj).2.2.1)
  have hs4 := sum_update_single (edgeTroopsR f₁ f₂) (edgeTroopsR f₁' f₂') i
    (fun j hj => (hne j hj).2.2.2)
  have hz1 := edgeSurvL_zero_of_empty he
  have hz2 := edgeSurvR_zero_of_empty he
  have hz3 := edgeTroopsL_zero_of_empty he
  have hz4 := edgeTroopsR_zero_of_empty he
  rcases he with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hev : edgeSurvL f₁' f₂' i = (if c ≤ a then 1 else 0) ∧
      edgeSurvR f₁' f₂' i = (if a ≤ c then 1 else 0) ∧
      edgeTroopsL f₁' f₂' i = (if c ≤ a then a else 0) ∧
      edgeTroopsR f₁' f₂' i = (if a ≤ c then c else 0) := by
    cases b <;>
      simp [f₁', f₂', edgeSurvL, edgeSurvR, edgeTroopsL, edgeTroopsR, placeAt_apply,
        h1, h2, h3, h4, ha, hc]
  unfold matchingSurvL matchingSurvR matchingTroopsL matchingTroopsR
  omega

theorem pairedBoard_place_pair {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ} {i : Fin m} {b : Bool}
    {a c : ℕ} (hp : PairedBoard f₁ f₂) (he : IsEmptyEdge f₁ f₂ i) (ha : 0 < a) (hc : 0 < c) :
    let f₁' := placeAt f₁ (i, b) a
    let f₂' := placeAt f₂ (i, !b) c
    PairedBoard f₁' f₂' ∧ (emptyEdges f₁' f₂').card + 1 = (emptyEdges f₁ f₂).card := by
  intro f₁' f₂'
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      right
      cases b <;> simp [f₁', f₂', isEmptyVertex_iff, placeAt_apply] <;> omega
    · have h1 : (j, false) ≠ (i, b) := fun h => hj (congrArg Prod.fst h)
      have h2 : (j, true) ≠ (i, b) := fun h => hj (congrArg Prod.fst h)
      have h3 : (j, false) ≠ (i, !b) := fun h => hj (congrArg Prod.fst h)
      have h4 : (j, true) ≠ (i, !b) := fun h => hj (congrArg Prod.fst h)
      simpa only [f₁', f₂', IsEmptyEdge, isEmptyVertex_iff, placeAt_of_ne _ h1, placeAt_of_ne _ h2,
        placeAt_of_ne _ h3, placeAt_of_ne _ h4] using hp j
  · have heq : emptyEdges f₁' f₂' = (emptyEdges f₁ f₂).erase i := by
      ext j
      simp only [Finset.mem_erase, mem_emptyEdges_iff]
      by_cases hj : j = i
      · subst hj
        cases b <;> simp [f₁', f₂', IsEmptyEdge, isEmptyVertex_iff, placeAt_apply] <;> omega
      · have h1 : (j, false) ≠ (i, b) := fun h => hj (congrArg Prod.fst h)
        have h2 : (j, true) ≠ (i, b) := fun h => hj (congrArg Prod.fst h)
        have h3 : (j, false) ≠ (i, !b) := fun h => hj (congrArg Prod.fst h)
        have h4 : (j, true) ≠ (i, !b) := fun h => hj (congrArg Prod.fst h)
        simp [hj, f₁', f₂', IsEmptyEdge, isEmptyVertex_iff, placeAt_of_ne _ h1, placeAt_of_ne _ h2,
          placeAt_of_ne _ h3, placeAt_of_ne _ h4]
    have hmem : i ∈ emptyEdges f₁ f₂ := mem_emptyEdges_iff.mpr he
    rw [heq, Finset.card_erase_of_mem hmem]
    have hpos : 0 < (emptyEdges f₁ f₂).card := Finset.card_pos.mpr ⟨i, hmem⟩
    omega

theorem emptyVertexCount_eq_two_mul_emptyEdges {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ}
    (hp : PairedBoard f₁ f₂) :
    emptyVertexCount f₁ f₂ = 2 * (emptyEdges f₁ f₂).card := by
  have h1 : emptyVertexCount f₁ f₂ =
      ∑ v : Fin m × Bool, if f₁ v = 0 ∧ f₂ v = 0 then 1 else 0 := by
    unfold emptyVertexCount
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  have h2 : (emptyEdges f₁ f₂).card =
      ∑ i : Fin m, if f₁ (i, false) = 0 ∧ f₂ (i, false) = 0 ∧
        f₁ (i, true) = 0 ∧ f₂ (i, true) = 0 then 1 else 0 := by
    unfold emptyEdges
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  rw [h1, h2, sum_prod_bool, two_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hp i with ⟨⟨h1', h2'⟩, ⟨h3', h4'⟩⟩ | ⟨h1', h2'⟩
  · simp [h1', h2', h3', h4']
  · simp only [isEmptyVertex_iff] at h1' h2'
    simp [h1', h2']

theorem raj_solo_gain {m : ℕ} {Q : ℕ → ℕ → ℕ → ℕ → Prop} {turn : Player}
    {fp : Option Player} {pp : Bool} {f₁ f₂ : Fin m × Bool → ℕ} {tr : ℕ}
    (hsafe : ∀ v : Fin m × Bool, IsEmptyVertex f₁ f₂ v → f₁ (v.1, !v.2) = 0)
    (hpp : pp = true → ¬ CanPlace f₁ f₂ (budgetOf turn.other 0 tr))
    (hQ : ∀ d, d = min tr (emptyVertexCount f₁ f₂) →
      Q (matchingSurvL f₁ f₂) (matchingSurvR f₁ f₂ + d)
        (matchingTroopsL f₁ f₂) (matchingTroopsR f₁ f₂ + d)) :
    PlacementGoal (matchingGraph m) false
      (fun g₁ g₂ => Q (territories g₁) (territories g₂) (totalTroops g₁) (totalTroops g₂))
      .raj turn fp pp f₁ f₂ 0 tr := by
  let Inv : Player → (Fin m × Bool → ℕ) → (Fin m × Bool → ℕ) → ℕ → ℕ → Prop :=
    fun _ a b tl r =>
      tl = 0 ∧ (∀ v, IsEmptyVertex a b v → a (v.1, !v.2) = 0) ∧
      Q (matchingSurvL a b) (matchingSurvR a b + min r (emptyVertexCount a b))
        (matchingTroopsL a b) (matchingTroopsR a b + min r (emptyVertexCount a b))
  refine placementGoal_of_closed_inv (mover := .raj) Inv ?_ ?_ ?_ ?_ ⟨rfl, hsafe, hQ _ rfl⟩ hpp
  · intro a b tl r _ _ hnoR ⟨_, _, hq⟩ fa
    have hmin : min r (emptyVertexCount a b) = 0 := by
      by_cases hr : r = 0
      · simp [hr]
      · have hempty : emptyVertexCount a b = 0 := by
          unfold emptyVertexCount
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _ hv
          exact hnoR ⟨by omega, v, hv⟩
        simp [hempty]
    rw [hmin, add_zero, add_zero] at hq
    exact attackGoal_matchingGraph_of_edgeSum hq
  · intro _ a b tl r _ _ hI; exact hI
  · intro a b tl r hcan ⟨htl, hsf, hq⟩
    simp only [budgetOf_raj] at hcan ⊢
    obtain ⟨hrpos, v, hv⟩ := hcan
    refine ⟨v, 1, hv, ?_, ?_⟩
    · rw [legalTroops_false_iff]; omega
    simp only [applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj, applyBudgetRaj_raj]
    refine ⟨htl, ?_, ?_⟩
    · intro u hu
      apply hsf u
      by_cases huv : u = v
      · subst huv; simp [placeAt_self, isEmptyVertex_iff] at hu
      · simpa [isEmptyVertex_iff, placeAt_of_ne _ huv] using hu
    · rcases v with ⟨i₀, b₀⟩
      have hne : ∀ j, j ≠ i₀ →
          edgeSurvL a (placeAt b (i₀, b₀) 1) j = edgeSurvL a b j ∧
          edgeSurvR a (placeAt b (i₀, b₀) 1) j = edgeSurvR a b j ∧
          edgeTroopsL a (placeAt b (i₀, b₀) 1) j = edgeTroopsL a b j ∧
          edgeTroopsR a (placeAt b (i₀, b₀) 1) j = edgeTroopsR a b j := by
        intro j hj
        have h1 : (j, false) ≠ (i₀, b₀) := fun h => hj (congrArg Prod.fst h)
        have h2 : (j, true) ≠ (i₀, b₀) := fun h => hj (congrArg Prod.fst h)
        simp [edgeSurvL, edgeSurvR, edgeTroopsL, edgeTroopsR,
          placeAt_of_ne _ h1, placeAt_of_ne _ h2]
      have hs1 := sum_update_single (edgeSurvL a b) (edgeSurvL a (placeAt b (i₀, b₀) 1)) i₀
        (fun j hj => (hne j hj).1)
      have hs2 := sum_update_single (edgeSurvR a b) (edgeSurvR a (placeAt b (i₀, b₀) 1)) i₀
        (fun j hj => (hne j hj).2.1)
      have hs3 := sum_update_single (edgeTroopsL a b) (edgeTroopsL a (placeAt b (i₀, b₀) 1)) i₀
        (fun j hj => (hne j hj).2.2.1)
      have hs4 := sum_update_single (edgeTroopsR a b) (edgeTroopsR a (placeAt b (i₀, b₀) 1)) i₀
        (fun j hj => (hne j hj).2.2.2)
      have hmate := hsf (i₀, b₀) hv
      have hv1 := hv.1; have hv2 := hv.2
      have hstep :
          edgeSurvL a (placeAt b (i₀, b₀) 1) i₀ = edgeSurvL a b i₀ ∧
          edgeSurvR a (placeAt b (i₀, b₀) 1) i₀ = edgeSurvR a b i₀ + 1 ∧
          edgeTroopsL a (placeAt b (i₀, b₀) 1) i₀ = edgeTroopsL a b i₀ ∧
          edgeTroopsR a (placeAt b (i₀, b₀) 1) i₀ = edgeTroopsR a b i₀ + 1 := by
        cases b₀
        · simp only [Bool.not_false] at hmate
          simp [edgeSurvL, edgeSurvR, edgeTroopsL, edgeTroopsR, placeAt_apply, hv1, hv2, hmate]
          omega
        · simp only [Bool.not_true] at hmate
          simp [edgeSurvL, edgeSurvR, edgeTroopsL, edgeTroopsR, placeAt_apply, hv1, hv2, hmate]
      have hcnt : emptyVertexCount a (placeAt b (i₀, b₀) 1) + 1 = emptyVertexCount a b := by
        unfold emptyVertexCount
        have heq : (Finset.univ.filter fun u : Fin m × Bool =>
              a u = 0 ∧ placeAt b (i₀, b₀) 1 u = 0) =
            (Finset.univ.filter fun u : Fin m × Bool => a u = 0 ∧ b u = 0).erase (i₀, b₀) := by
          ext u
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hu : u = (i₀, b₀)
          · subst hu; simp [placeAt_self]
          · simp [hu, placeAt_of_ne _ hu]
        rw [heq, Finset.card_erase_of_mem (by simp [hv1, hv2])]
        have hpos : 0 < (Finset.univ.filter fun u : Fin m × Bool => a u = 0 ∧ b u = 0).card :=
          Finset.card_pos.mpr ⟨(i₀, b₀), by simp [hv1, hv2]⟩
        omega
      have heq1 : matchingSurvL a (placeAt b (i₀, b₀) 1) = matchingSurvL a b := by
        unfold matchingSurvL; omega
      have heq2 : matchingSurvR a (placeAt b (i₀, b₀) 1) +
          min (r - 1) (emptyVertexCount a (placeAt b (i₀, b₀) 1)) =
          matchingSurvR a b + min r (emptyVertexCount a b) := by
        unfold matchingSurvR; omega
      have heq3 : matchingTroopsL a (placeAt b (i₀, b₀) 1) = matchingTroopsL a b := by
        unfold matchingTroopsL; omega
      have heq4 : matchingTroopsR a (placeAt b (i₀, b₀) 1) +
          min (r - 1) (emptyVertexCount a (placeAt b (i₀, b₀) 1)) =
          matchingTroopsR a b + min r (emptyVertexCount a b) := by
        unfold matchingTroopsR; omega
      rwa [heq1, heq2, heq3, heq4]
  · intro a b tl r hcan ⟨htl, _, _⟩
    simp only [Player.other_raj, budgetOf_lata] at hcan
    obtain ⟨hpos, _, _⟩ := hcan
    omega

/-! ### Lemma `lem:raj-draw-matching`: Raj always draws on a matching -/

/-- **Lemma `lem:raj-draw-matching`** (`arXiv:2406.05742`, Section 4.1): on any matching
`matchingGraph m`, Raj has a drawing strategy by mirroring Lata's moves on the opposite endpoint
of the chosen edge (valid for all `m` and all equal budgets `T`). -/
theorem raj_drawingStrategy_matching (m T : ℕ) :
    HasDrawingStrategy (matchingGraph m) T T .raj := by
  let Inv : Player → (Fin m × Bool → ℕ) → (Fin m × Bool → ℕ) → ℕ → ℕ → Prop :=
    fun turn f₁ f₂ tl tr =>
      match turn with
      | .lata => tl = tr ∧ ∀ i b, f₁ (i, b) = f₂ (i, !b)
      | .raj => ∃ i b k, 0 < k ∧ tr = tl + k ∧ f₁ (i, b) = k ∧ f₂ (i, !b) = 0 ∧
          f₁ (i, !b) = 0 ∧ f₂ (i, b) = 0 ∧
          ∀ j c, j ≠ i → f₁ (j, c) = f₂ (j, !c)
  refine placementGoal_of_closed_inv (mover := .raj) Inv ?_ ?_ ?_ ?_ ⟨rfl, fun _ _ => rfl⟩ (by simp)
  · intro f₁ f₂ tl tr turn _ hnoR hI fa
    cases turn
    · rcases hI with ⟨_, hsym⟩
      refine attackGoal_matchingGraph_outcome (R := fun o => o ≠ .lataWin) ?_
      have hS : matchingSurvL f₁ f₂ = matchingSurvR f₁ f₂ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold edgeSurvL edgeSurvR
        have h1 := hsym i false; have h2 := hsym i true
        simp only [Bool.not_false, Bool.not_true] at h1 h2
        rw [h1, h2]; omega
      have hT : matchingTroopsL f₁ f₂ = matchingTroopsR f₁ f₂ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold edgeTroopsL edgeTroopsR
        have h1 := hsym i false; have h2 := hsym i true
        simp only [Bool.not_false, Bool.not_true] at h1 h2
        rw [h1, h2]; omega
      rw [hS, hT]; simp
    · rcases hI with ⟨i, b, k, hk, htr, _, hf2, hf1, _, _⟩
      exact (hnoR ⟨by omega, (i, !b), hf1, hf2⟩).elim
  · intro turn f₁ f₂ tl tr hno hother hI
    cases turn
    · rcases hI with ⟨ht, _⟩
      simp only [Player.other_lata, budgetOf_lata, budgetOf_raj] at hno hother
      exact (hno (ht ▸ hother)).elim
    · rcases hI with ⟨i, b, k, hk, htr, _, hf2, hf1, _, _⟩
      simp only [budgetOf_raj] at hno
      exact (hno ⟨by omega, (i, !b), hf1, hf2⟩).elim
  · intro f₁ f₂ tl tr _ hI
    rcases hI with ⟨i, b, k, hk, htr, hf1b, hf2nb, hf1nb, hf2b, hrest⟩
    refine ⟨(i, !b), k, ⟨hf1nb, hf2nb⟩, ?_, ?_⟩
    · simp only [budgetOf_raj]; rw [legalTroops_false_iff]; omega
    simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
      applyBudgetRaj_raj]
    refine ⟨by omega, fun j c => ?_⟩
    by_cases hj : j = i
    · subst j
      by_cases hc : c = b
      · subst hc; simp [placeAt_self, hf1b]
      · have hc' : c = !b := by cases b <;> cases c <;> first | rfl | exact (hc rfl).elim
        subst hc'
        have hne : (i, b) ≠ (i, !b) := fun h => by cases b <;> cases h
        simp [placeAt_of_ne _ hne, hf1nb, hf2b]
    · have hne : (j, !c) ≠ (i, !b) := fun h => hj (congrArg Prod.fst h)
      rw [placeAt_of_ne _ hne]
      exact hrest j c hj
  · intro f₁ f₂ tl tr _ ⟨ht, hsym⟩ v k hv hk
    simp only [Player.other_raj, budgetOf_lata] at hk
    rw [legalTroops_false_iff] at hk
    rcases v with ⟨i, b⟩
    have h1 := hsym i b
    have h2 := hsym i (!b)
    simp only [Bool.not_not] at h2
    simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
      applyBudgetRaj_lata]
    refine ⟨i, b, k, hk.1, by omega, by simp [placeAt_self], ?_, ?_, ?_, ?_⟩
    · have := hv.1; omega
    · have hne : (i, !b) ≠ (i, b) := fun h => by cases b <;> cases h
      simp only [placeAt_of_ne _ hne]; have := hv.2; omega
    · exact hv.2
    · intro j c hj
      have hne : (j, c) ≠ (i, b) := fun h => hj (congrArg Prod.fst h)
      simp only [placeAt_of_ne _ hne]
      exact hsym j c

/-- **Lemma `lem:raj-draw-matching`** transferred to any finite simple graph whose top subgraph is
a perfect matching. -/
theorem raj_drawingStrategy_of_isPerfectMatching {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m T : ℕ) (hpm : (⊤ : G.Subgraph).IsPerfectMatching)
    (hcard : Fintype.card V = 2 * m) :
    HasDrawingStrategy G T T .raj := by
  obtain ⟨e⟩ := exists_iso_matchingGraph_of_isPerfectMatching G m hpm hcard
  exact (raj_drawingStrategy_matching m T).iso_transfer e.symm

/-! ### Unlabeled Lemma (`main.tex:356`): territory-only companion and `T ≤ 1` full draw -/

private theorem totalTroops_placeAt_empty {V : Type*} [Fintype V] {f : V → ℕ} {v : V} {k : ℕ}
    (hv : f v = 0) : totalTroops (placeAt f v k) = totalTroops f + k := by
  classical
  rw [totalTroops_eq_sum, totalTroops_eq_sum]
  have h1 := Finset.add_sum_erase Finset.univ (placeAt f v k) (Finset.mem_univ v)
  have h2 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)
  have hcongr : ∑ u ∈ Finset.univ.erase v, placeAt f v k u = ∑ u ∈ Finset.univ.erase v, f u :=
    Finset.sum_congr rfl fun u hu => placeAt_of_ne f (Finset.ne_of_mem_erase hu) k
  have hself : placeAt f v k v = k := placeAt_self f v k
  omega

private theorem edge_surv_bound_of_lata_le_one {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ} {i : Fin m}
    (hdisj : ∀ b, f₁ (i, b) = 0 ∨ f₂ (i, b) = 0)
    (hle1 : ∀ b, f₁ (i, b) ≤ 1) :
    edgeSurvR f₁ f₂ i + f₁ (i, false) + f₁ (i, true) ≤
      edgeSurvL f₁ f₂ i + f₂ (i, false) + f₂ (i, true) := by
  have hd0 := hdisj false; have hd1 := hdisj true
  have hl0 := hle1 false; have hl1 := hle1 true
  unfold edgeSurvL edgeSurvR
  split_ifs <;> omega

/-- Territory-only companion to the unlabeled Lemma (`main.tex:356`): when `2 * T ≤ m`, Lata
guarantees at least as many surviving territories as Raj (`TerritoryDraw`). Under the Section 2
troop-count tie-breaker this does not prevent a Raj win once `T ≥ 2` (see
`not_lata_drawingStrategy_matching_of_two_le`). -/
theorem lata_territoryDrawingStrategy_matching_of_two_mul_le {m T : ℕ} (hm : 2 * T ≤ m) :
    HasTerritoryDrawingStrategy (matchingGraph m) T T .lata := by
  let Inv : Player → (Fin m × Bool → ℕ) → (Fin m × Bool → ℕ) → ℕ → ℕ → Prop :=
    fun _ f₁ f₂ tl tr =>
      (∀ v, f₁ v = 0 ∨ f₂ v = 0) ∧
      (∀ v, f₁ v ≤ 1) ∧
      totalTroops f₁ + tl = T ∧
      totalTroops f₂ + tr ≤ T
  have hex_empty : ∀ {f₁ f₂ tl tr},
      totalTroops f₁ + tl = T → totalTroops f₂ + tr ≤ T →
      0 < tl → ∃ i : Fin m, IsEmptyEdge f₁ f₂ i := by
    intro f₁ f₂ tl tr hL hR htl
    by_contra hno
    push Not at hno
    have hcard : m ≤ totalTroops f₁ + totalTroops f₂ := by
      calc m = ∑ _i : Fin m, 1 := by simp
        _ ≤ ∑ i : Fin m, (f₁ (i, false) + f₁ (i, true) + f₂ (i, false) + f₂ (i, true)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hne := hno i
            simp only [IsEmptyEdge, isEmptyVertex_iff] at hne
            omega
        _ = totalTroops f₁ + totalTroops f₂ := by
            rw [totalTroops_eq_sum, totalTroops_eq_sum]
            rw [sum_prod_bool, sum_prod_bool, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by omega
    omega
  refine placementGoal_of_closed_inv (mover := .lata) Inv ?_ ?_ ?_ ?_
    ⟨fun _ => Or.inl rfl, fun _ => Nat.zero_le 1, by simp, by simp⟩ (by simp)
  · intro f₁ f₂ tl tr _ hnoL _ ⟨hdisj, hle1, hL, hR⟩ fa
    have htl0 : tl = 0 := by
      by_contra hpos
      obtain ⟨i, hi⟩ := hex_empty hL hR (Nat.pos_of_ne_zero hpos)
      exact hnoL ⟨Nat.pos_of_ne_zero hpos, (i, false), hi.1⟩
    have hsum : matchingSurvR f₁ f₂ + totalTroops f₁ ≤ matchingSurvL f₁ f₂ + totalTroops f₂ := by
      rw [matchingSurvR_eq_sum, matchingSurvL_eq_sum, totalTroops_eq_sum, totalTroops_eq_sum]
      rw [sum_prod_bool, sum_prod_bool, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h := edge_surv_bound_of_lata_le_one (i := i) (fun b => hdisj (i, b))
        (fun b => hle1 (i, b))
      omega
    refine attackGoal_matchingGraph_of_edgeSum (Q := fun sL sR _ _ => sR ≤ sL) ?_
    omega
  · intro _ f₁ f₂ tl tr _ _ hI; exact hI
  · intro f₁ f₂ tl tr hcan ⟨hdisj, hle1, hL, hR⟩
    simp only [budgetOf_lata] at hcan ⊢
    have htl_pos : 0 < tl := hcan.1
    obtain ⟨i, hi⟩ := hex_empty hL hR htl_pos
    refine ⟨(i, false), 1, hi.1, ?_, ?_⟩
    · rw [legalTroops_false_iff]; omega
    simp only [applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata, applyBudgetRaj_lata]
    refine ⟨?_, ?_, ?_, hR⟩
    · intro v
      by_cases hv : v = (i, false)
      · subst hv; exact Or.inr hi.1.2
      · simp only [placeAt_of_ne _ hv]; exact hdisj v
    · intro v
      by_cases hv : v = (i, false)
      · subst hv; simp [placeAt_self]
      · simp only [placeAt_of_ne _ hv]; exact hle1 v
    · rw [totalTroops_placeAt_empty hi.1.1]; omega
  · intro f₁ f₂ tl tr _ ⟨hdisj, hle1, hL, hR⟩ v k hv hk
    simp only [Player.other_lata, budgetOf_raj] at hk
    rw [legalTroops_false_iff] at hk
    simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
      applyBudgetRaj_raj]
    refine ⟨?_, hle1, hL, ?_⟩
    · intro u
      by_cases hu : u = v
      · subst hu; exact Or.inl hv.1
      · simp only [placeAt_of_ne _ hu]; exact hdisj u
    · rw [totalTroops_placeAt_empty hv.2]; omega

/-- Territory-only companion to the unlabeled Lemma (`main.tex:356`) transferred to any finite
perfect matching. -/
theorem lata_territoryDrawingStrategy_of_isPerfectMatching {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m T : ℕ) (hpm : (⊤ : G.Subgraph).IsPerfectMatching)
    (hcard : Fintype.card V = 2 * m) (hm : 2 * T ≤ m) :
    HasTerritoryDrawingStrategy G T T .lata := by
  obtain ⟨e⟩ := exists_iso_matchingGraph_of_isPerfectMatching G m hpm hcard
  exact (lata_territoryDrawingStrategy_matching_of_two_mul_le hm).iso_transfer e.symm

/-- Sharp full-draw boundary for the unlabeled Lemma (`main.tex:356`): for `T ≤ 1` and `2 * T ≤ m`,
Lata does have a full drawing strategy under Section 2 rules. -/
theorem lata_drawingStrategy_matching_of_le_one {m T : ℕ} (hm : 2 * T ≤ m) (hT : T ≤ 1) :
    HasDrawingStrategy (matchingGraph m) T T .lata := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hT with rfl | rfl
  · refine .pass (by rintro ⟨h, _⟩; simp at h) (.toAttack (by rintro ⟨h, _⟩; simp at h) ?_)
    exact attackGoal_matchingGraph_outcome (R := fun o => o ≠ .rajWin) (by simp)
  · have hm2 : 2 ≤ m := by omega
    refine .moveOwn (⟨0, by omega⟩, false) 1 ⟨rfl, rfl⟩
      (by simp only [budgetOf_lata]; rw [legalTroops_false_iff]; omega) ?_
    simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
      applyBudgetRaj_lata, Nat.sub_self]
    refine .moveOpp ⟨by simp, (⟨0, by omega⟩, true), by simp [placeAt_apply], rfl⟩
      fun v k hv hk => ?_
    simp only [Player.other_lata, budgetOf_raj] at hk
    rw [legalTroops_false_iff] at hk
    have hk1 : k = 1 := by omega
    subst hk1
    simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
      applyBudgetRaj_raj, Nat.sub_self]
    refine .pass (by rintro ⟨h, _⟩; simp at h) (.toAttack (by rintro ⟨h, _⟩; simp at h) ?_)
    refine attackGoal_matchingGraph_outcome (R := fun o => o ≠ .rajWin) ?_
    rcases v with ⟨i, b⟩
    have h0ne : (i, b) ≠ (⟨0, by omega⟩, false) := fun h => by
      rw [h] at hv; simp [isEmptyVertex_iff, placeAt_self] at hv
    have hS : matchingSurvL (placeAt (fun _ => 0) (⟨0, by omega⟩, false) 1)
        (placeAt (fun _ => 0) (i, b) 1) = 1 ∧
        matchingSurvR (placeAt (fun _ => 0) (⟨0, by omega⟩, false) 1)
          (placeAt (fun _ => 0) (i, b) 1) = 1 ∧
        matchingTroopsL (placeAt (fun _ => 0) (⟨0, by omega⟩, false) 1)
          (placeAt (fun _ => 0) (i, b) 1) = 1 ∧
        matchingTroopsR (placeAt (fun _ => 0) (⟨0, by omega⟩, false) 1)
          (placeAt (fun _ => 0) (i, b) 1) = 1 := by
      have hf1 : ∀ j : Fin m,
          edgeSurvL (placeAt (fun _ => 0) (⟨0, by omega⟩, false) 1)
            (placeAt (fun _ => 0) (i, b) 1) j = (if j = ⟨0, by omega⟩ then 1 else 0) ∧
          edgeTroopsL (placeAt (fun _ => 0) (⟨0, by omega⟩, false) 1)
            (placeAt (fun _ => 0) (i, b) 1) j = (if j = ⟨0, by omega⟩ then 1 else 0) := by
        intro j
        by_cases hj : j = ⟨0, by omega⟩
        · subst j
          by_cases hi : i = ⟨0, by omega⟩
          · subst i
            have hb : b = true := by cases b <;> simp_all
            subst hb
            simp [edgeSurvL, edgeTroopsL, placeAt_apply]
          · have h1 : (⟨0, by omega⟩, false) ≠ (i, b) := fun h => hi (congrArg Prod.fst h).symm
            have h2 : (⟨0, by omega⟩, true) ≠ (i, b) := fun h => hi (congrArg Prod.fst h).symm
            simp [edgeSurvL, edgeTroopsL, placeAt_apply, h1, h2]
        · have h1 : (j, false) ≠ (⟨0, by omega⟩, false) := fun h => hj (congrArg Prod.fst h)
          have h2 : (j, true) ≠ (⟨0, by omega⟩, false) := fun h => hj (congrArg Prod.fst h)
          simp [edgeSurvL, edgeTroopsL, placeAt_of_ne _ h1, placeAt_of_ne _ h2, hj]
      have hf2 : ∀ j : Fin m,
          edgeSurvR (placeAt (fun _ => 0) (⟨0, by omega⟩, false) 1)
            (placeAt (fun _ => 0) (i, b) 1) j = (if j = i then 1 else 0) ∧
          edgeTroopsR (placeAt (fun _ => 0) (⟨0, by omega⟩, false) 1)
            (placeAt (fun _ => 0) (i, b) 1) j = (if j = i then 1 else 0) := by
        intro j
        by_cases hj : j = i
        · subst j
          by_cases hi : i = ⟨0, by omega⟩
          · subst i
            have hb : b = true := by cases b <;> simp_all
            subst hb
            simp [edgeSurvR, edgeTroopsR, placeAt_apply]
          · have h1 : (i, false) ≠ (⟨0, by omega⟩, false) := fun h => hi (congrArg Prod.fst h)
            have h2 : (i, true) ≠ (⟨0, by omega⟩, false) := fun h => hi (congrArg Prod.fst h)
            cases b <;> simp [edgeSurvR, edgeTroopsR, placeAt_apply, h1, h2]
        · have h1 : (j, false) ≠ (i, b) := fun h => hj (congrArg Prod.fst h)
          have h2 : (j, true) ≠ (i, b) := fun h => hj (congrArg Prod.fst h)
          simp [edgeSurvR, edgeTroopsR, placeAt_of_ne _ h1, placeAt_of_ne _ h2, hj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold matchingSurvL; simp [fun j => (hf1 j).1]
      · unfold matchingSurvR; simp [fun j => (hf2 j).1]
      · unfold matchingTroopsL; simp [fun j => (hf1 j).2]
      · unfold matchingTroopsR; simp [fun j => (hf2 j).2]
    rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2]
    decide

end Papers.arxiv_2406_05742
