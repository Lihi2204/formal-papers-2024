module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio,
"The Graph Coloring Game on $4\times n$-Grids", arXiv:2412.17668 (v1),
https://arxiv.org/abs/2412.17668v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_17668.StateTransitions

import Mathlib.Tactic.FinCases

/-!
# Shared Case 3 Geometry, Legality, Doctor, and Special-Configuration Utilities

Reusable local helpers for Case 3 of Alice's winning $4$-coloring strategy on $P_4 \square P_n$
(`arXiv:2412.17668v1`, Section 3): row-flip legality and adjacency helpers, interior degree-$4$
unsafeness criteria, non-border column invariants, conditional doctor assignment, and
special-configuration preservation under Case 3 moves.

## Main declarations

- Row-flip legality and adjacency helpers: `isLegalColorMove_flip0`, `isLegalColorMove_flip1`,
  `isLegalColorMove_flip2`, `isLegalColorMove_flip3`, `grid_adj_vert`, `grid_adj_horiz_step`,
  `not_isSafeVertex_flip1_of_three_none`
- Border and doctor predicates: `IsNonBorderCol`, `LeftBorderProp5`, `Case3SafeTarget`,
  `NoNewDeltaDoc`, `assignDoctorIfUnsafe`, `validDoctorMap_cleanDocs_case3`
- Special-configuration preservation: `case3SafeTarget_ne_gamma_prev`,
  `specialConfig_valid_or_delta_of_case3`

## Source correspondence

Supports the Case 3 analysis (`3-new`, `3\pi`, `3\delta`, `3\alpha F`, `3\beta F`, `3\gamma F`,
`3\gamma`, `3\beta`, `3\alpha`) in `arXiv:2412.17668v1`, Section 3 (`Graph coloring game in
P_4 \times P_n`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_17668

open SimpleGraph
open scoped Finset

/-! ### 1. Row-Flip, Direction, Adjacency, and Legality Helpers -/

section BasicHelpers

lemma stepDir_eq_one_or_neg_one (isRight : Bool) : stepDir isRight = 1 ∨ stepDir isRight = -1 := by
  cases isRight <;> simp

lemma neg_stepDir_eq_one_or_neg_one (isRight : Bool) :
    -stepDir isRight = 1 ∨ -stepDir isRight = -1 := by
  cases isRight <;> simp

lemma flipRow_true_0 : flipRow true 0 = 3 := rfl
lemma flipRow_true_1 : flipRow true 1 = 2 := rfl
lemma flipRow_true_2 : flipRow true 2 = 1 := rfl
lemma flipRow_true_3 : flipRow true 3 = 0 := rfl

lemma flipRow_not_0 (hf : Bool) : flipRow (!hf) 0 = flipRow hf 3 := by cases hf <;> rfl
lemma flipRow_not_1 (hf : Bool) : flipRow (!hf) 1 = flipRow hf 2 := by cases hf <;> rfl
lemma flipRow_not_2 (hf : Bool) : flipRow (!hf) 2 = flipRow hf 1 := by cases hf <;> rfl
lemma flipRow_not_3 (hf : Bool) : flipRow (!hf) 3 = flipRow hf 0 := by cases hf <;> rfl

lemma adj_flipRow_01 (hf : Bool) : (pathGraph 4).Adj (flipRow hf 0) (flipRow hf 1) :=
  (flipRow_adj_iff hf 0 1).mpr (by rw [pathGraph_adj]; decide)

lemma adj_flipRow_12 (hf : Bool) : (pathGraph 4).Adj (flipRow hf 1) (flipRow hf 2) :=
  (flipRow_adj_iff hf 1 2).mpr (by rw [pathGraph_adj]; decide)

lemma adj_flipRow_23 (hf : Bool) : (pathGraph 4).Adj (flipRow hf 2) (flipRow hf 3) :=
  (flipRow_adj_iff hf 2 3).mpr (by rw [pathGraph_adj]; decide)

lemma flipRow_ne_of_ne (hf : Bool) {r₁ r₂ : Fin 4} (h : r₁ ≠ r₂) :
    flipRow hf r₁ ≠ flipRow hf r₂ :=
  fun heq ↦ h ((flipRow_inj hf).mp heq)

lemma grid_adj_vert {n : ℕ} (hf : Bool) {r₁ r₂ : Fin 4} (j : Fin n)
    (h : (pathGraph 4).Adj r₁ r₂) :
    (pathGraph 4 □ pathGraph n).Adj (flipRow hf r₁, j) (flipRow hf r₂, j) :=
  boxProd_adj_left.mpr ((flipRow_adj_iff hf r₁ r₂).mpr h)

lemma grid_adj_horiz_step {n : ℕ} (r : Fin 4) {j₁ j₂ : Fin n} {isRight : Bool}
    (h : (j₁ : ℤ) + stepDir isRight = (j₂ : ℤ)) :
    (pathGraph 4 □ pathGraph n).Adj (r, j₁) (r, j₂) := by
  refine boxProd_adj_right.mpr (pathGraph_adj.mpr ?_)
  cases isRight <;> simp only [stepDir_true, stepDir_false] at h <;> omega

lemma isLegalColorMove_flip0 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    (hf isRight : Bool) {j : Fin n} {a : Fin 4}
    (h0 : colAt c (flipRow hf 0) j = none) (h1 : colAt c (flipRow hf 1) j ≠ some a)
    (hm : colAt c (flipRow hf 0) ((j : ℤ) - stepDir isRight) ≠ some a)
    (hp : colAt c (flipRow hf 0) ((j : ℤ) + stepDir isRight) ≠ some a) :
    (pathGraph 4 □ pathGraph n).IsLegalColorMove c (flipRow hf 0, j) a := by
  refine (isLegalColorMove_grid_flip_iff hf isRight).mpr ⟨h0, fun r' hr' ↦ ?_, hm, hp⟩
  fin_cases r' <;> simp [pathGraph_adj] at hr'
  exact h1

lemma isLegalColorMove_flip1 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    (hf isRight : Bool) {j : Fin n} {a : Fin 4}
    (h1 : colAt c (flipRow hf 1) j = none) (h0 : colAt c (flipRow hf 0) j ≠ some a)
    (h2 : colAt c (flipRow hf 2) j ≠ some a)
    (hm : colAt c (flipRow hf 1) ((j : ℤ) - stepDir isRight) ≠ some a)
    (hp : colAt c (flipRow hf 1) ((j : ℤ) + stepDir isRight) ≠ some a) :
    (pathGraph 4 □ pathGraph n).IsLegalColorMove c (flipRow hf 1, j) a := by
  refine (isLegalColorMove_grid_flip_iff hf isRight).mpr ⟨h1, fun r' hr' ↦ ?_, hm, hp⟩
  fin_cases r' <;> simp [pathGraph_adj] at hr'
  · exact h0
  · exact h2

lemma isLegalColorMove_flip2 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    (hf isRight : Bool) {j : Fin n} {a : Fin 4}
    (h2 : colAt c (flipRow hf 2) j = none) (h1 : colAt c (flipRow hf 1) j ≠ some a)
    (h3 : colAt c (flipRow hf 3) j ≠ some a)
    (hm : colAt c (flipRow hf 2) ((j : ℤ) - stepDir isRight) ≠ some a)
    (hp : colAt c (flipRow hf 2) ((j : ℤ) + stepDir isRight) ≠ some a) :
    (pathGraph 4 □ pathGraph n).IsLegalColorMove c (flipRow hf 2, j) a := by
  refine (isLegalColorMove_grid_flip_iff hf isRight).mpr ⟨h2, fun r' hr' ↦ ?_, hm, hp⟩
  fin_cases r' <;> simp [pathGraph_adj] at hr'
  · exact h1
  · exact h3

lemma isLegalColorMove_flip3 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    (hf isRight : Bool) {j : Fin n} {a : Fin 4}
    (h3 : colAt c (flipRow hf 3) j = none) (h2 : colAt c (flipRow hf 2) j ≠ some a)
    (hm : colAt c (flipRow hf 3) ((j : ℤ) - stepDir isRight) ≠ some a)
    (hp : colAt c (flipRow hf 3) ((j : ℤ) + stepDir isRight) ≠ some a) :
    (pathGraph 4 □ pathGraph n).IsLegalColorMove c (flipRow hf 3, j) a := by
  refine (isLegalColorMove_grid_flip_iff hf isRight).mpr ⟨h3, fun r' hr' ↦ ?_, hm, hp⟩
  fin_cases r' <;> simp [pathGraph_adj] at hr'
  exact h2

lemma isSafeVertex_of_flip_corner_pos {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {hf isRight : Bool} {r₁ r₂ : Fin 4} {j : Fin n} {a : Fin 4}
    (hadj : (pathGraph 4).Adj r₁ r₂) (hvert : colAt c (flipRow hf r₂) j = some a)
    (hhoriz : colAt c (flipRow hf r₁) ((j : ℤ) + stepDir isRight) = some a) :
    IsSafeVertex c (flipRow hf r₁, j) :=
  isSafeVertex_of_flip_corner hadj (stepDir_eq_one_or_neg_one isRight) hvert hhoriz

lemma isSafeVertex_of_flip_corner_neg {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {hf isRight : Bool} {r₁ r₂ : Fin 4} {j : Fin n} {a : Fin 4}
    (hadj : (pathGraph 4).Adj r₁ r₂) (hvert : colAt c (flipRow hf r₂) j = some a)
    (hhoriz : colAt c (flipRow hf r₁) ((j : ℤ) - stepDir isRight) = some a) :
    IsSafeVertex c (flipRow hf r₁, j) :=
  isSafeVertex_of_flip_corner (s := -stepDir isRight) hadj
    (neg_stepDir_eq_one_or_neg_one isRight) hvert (by rwa [← sub_eq_add_neg])

lemma degree_interior_flip1 {n : ℕ} (hf : Bool) {j : Fin n} (h0 : 0 < j.val)
    (hn : j.val + 1 < n) :
    (pathGraph 4 □ pathGraph n).degree (flipRow hf 1, j) = 4 := by
  let u₁ : Fin 4 × Fin n := (flipRow hf 0, j)
  let u₂ : Fin 4 × Fin n := (flipRow hf 2, j)
  let u₃ : Fin 4 × Fin n := (flipRow hf 1, ⟨j.val - 1, by omega⟩)
  let u₄ : Fin 4 × Fin n := (flipRow hf 1, ⟨j.val + 1, hn⟩)
  have hne12 : u₁ ≠ u₂ := fun h ↦ by have := (flipRow_inj hf).mp (Prod.mk.inj h).1; simp at this
  have hne13 : u₁ ≠ u₃ := fun h ↦ by have := (flipRow_inj hf).mp (Prod.mk.inj h).1; simp at this
  have hne14 : u₁ ≠ u₄ := fun h ↦ by have := (flipRow_inj hf).mp (Prod.mk.inj h).1; simp at this
  have hne23 : u₂ ≠ u₃ := fun h ↦ by have := (flipRow_inj hf).mp (Prod.mk.inj h).1; simp at this
  have hne24 : u₂ ≠ u₄ := fun h ↦ by have := (flipRow_inj hf).mp (Prod.mk.inj h).1; simp at this
  have hne34 : u₃ ≠ u₄ := fun h ↦ by
    have := congrArg Fin.val (Prod.mk.inj h).2; dsimp [u₃, u₄] at this; omega
  have hsub : ({u₁, u₂, u₃, u₄} : Finset (Fin 4 × Fin n)) ⊆
      (pathGraph 4 □ pathGraph n).neighborFinset (flipRow hf 1, j) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl | rfl
    · exact grid_adj_vert hf j (by rw [pathGraph_adj]; decide)
    · exact grid_adj_vert hf j (by rw [pathGraph_adj]; decide)
    · exact boxProd_adj_right.mpr (pathGraph_adj.mpr (Or.inr (by dsimp; omega)))
    · exact boxProd_adj_right.mpr (pathGraph_adj.mpr (Or.inl (by dsimp)))
  have hcard : ({u₁, u₂, u₃, u₄} : Finset (Fin 4 × Fin n)).card = 4 := by
    simp [hne12, hne13, hne14, hne23, hne24, hne34]
  have hge : 4 ≤ (pathGraph 4 □ pathGraph n).degree (flipRow hf 1, j) := by
    calc 4 = ({u₁, u₂, u₃, u₄} : Finset (Fin 4 × Fin n)).card := hcard.symm
      _ ≤ ((pathGraph 4 □ pathGraph n).neighborFinset (flipRow hf 1, j)).card :=
        Finset.card_le_card hsub
      _ = (pathGraph 4 □ pathGraph n).degree (flipRow hf 1, j) :=
        SimpleGraph.card_neighborFinset_eq_degree ..
  have hle := degree_pathGraph_four_boxProd_pathGraph_le_four n (flipRow hf 1, j)
  omega

/-- An interior row-1/2 vertex with `c v = none` and at most one colored neighbor is unsafe. -/
lemma not_isSafeVertex_flip1_of_atMostOne_some {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {hf : Bool} {j : Fin n} (h0 : 0 < j.val) (hn : j.val + 1 < n)
    (hself : colAt c (flipRow hf 1) j = none)
    (huniq : ∀ u₁ u₂ : Fin 4 × Fin n, u₁ ≠ u₂ →
      (pathGraph 4 □ pathGraph n).Adj (flipRow hf 1, j) u₁ →
      (pathGraph 4 □ pathGraph n).Adj (flipRow hf 1, j) u₂ →
      (c u₁).isSome → (c u₂).isSome → False) :
    ¬ IsSafeVertex c (flipRow hf 1, j) := by
  rw [colAt_fin] at hself
  rintro (hsome | hdeg | ⟨u₁, u₂, a, hne, hu₁, hu₂, h1, h2⟩ |
    ⟨u₁, u₂, _, _, _, a₁, a₂, _, _, h12, _, _, _, _, _, hu₁, hu₂, _, _, _, h1, h2, _⟩)
  · rw [hself] at hsome; simp at hsome
  · have h4 := degree_interior_flip1 hf h0 hn; omega
  · exact huniq u₁ u₂ hne hu₁ hu₂ (by simp [h1]) (by simp [h2])
  · have hne : u₁ ≠ u₂ := fun h ↦ h12 (Option.some.inj (h1.symm.trans (h ▸ h2)))
    exact huniq u₁ u₂ hne hu₁ hu₂ (by simp [h1]) (by simp [h2])

lemma not_isSafeVertex_flip1_of_three_none {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {hf : Bool} {j : Fin n} (h0 : 0 < j.val) (hn : j.val + 1 < n)
    (hself : colAt c (flipRow hf 1) j = none)
    (h3 : (colAt c (flipRow hf 2) j = none ∧
            colAt c (flipRow hf 1) ((j : ℤ) - 1) = none ∧
            colAt c (flipRow hf 1) ((j : ℤ) + 1) = none) ∨
          (colAt c (flipRow hf 0) j = none ∧
            colAt c (flipRow hf 1) ((j : ℤ) - 1) = none ∧
            colAt c (flipRow hf 1) ((j : ℤ) + 1) = none) ∨
          (colAt c (flipRow hf 0) j = none ∧
            colAt c (flipRow hf 2) j = none ∧
            colAt c (flipRow hf 1) ((j : ℤ) - 1) = none)) :
    ¬ IsSafeVertex c (flipRow hf 1, j) := by
  refine not_isSafeVertex_flip1_of_atMostOne_some h0 hn hself fun u₁ u₂ hne hu₁ hu₂ hs₁ hs₂ ↦ ?_
  have hnb : ∀ u : Fin 4 × Fin n, (pathGraph 4 □ pathGraph n).Adj (flipRow hf 1, j) u →
      u = (flipRow hf 0, j) ∨ u = (flipRow hf 2, j) ∨
      u = (flipRow hf 1, ⟨j.val - 1, by omega⟩) ∨ u = (flipRow hf 1, ⟨j.val + 1, hn⟩) := by
    rintro ⟨ru, ju⟩ hadj
    rcases boxProd_adj.mp hadj with ⟨hr, hcol⟩ | ⟨hj, hrow⟩
    · dsimp at hr hcol; subst hcol
      have hr' := (flipRow_adj_iff hf 1 (flipRow hf ru)).mp (by simpa using hr)
      have heq : flipRow hf ru = 0 ∨ flipRow hf ru = 2 := by
        generalize flipRow hf ru = m at hr'; fin_cases m <;> simp [pathGraph_adj] at hr' ⊢
      rcases heq with h | h
      · left; exact Prod.ext (by rw [← flipRow_flipRow hf ru, h]) rfl
      · right; left; exact Prod.ext (by rw [← flipRow_flipRow hf ru, h]) rfl
    · dsimp at hj hrow; subst hrow
      rcases pathGraph_adj.mp hj with hlt | hgt
      · right; right; right; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
      · right; right; left; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  have hc0 : colAt c (flipRow hf 0) j = none → ¬ (c (flipRow hf 0, j)).isSome := fun h ↦ by
    rw [colAt_fin] at h; simp [h]
  have hc2 : colAt c (flipRow hf 2) j = none → ¬ (c (flipRow hf 2, j)).isSome := fun h ↦ by
    rw [colAt_fin] at h; simp [h]
  have hcm : colAt c (flipRow hf 1) ((j : ℤ) - 1) = none →
      ¬ (c (flipRow hf 1, ⟨j.val - 1, by omega⟩)).isSome := fun h ↦ by
    rw [show ((j : ℤ) - 1) = ((⟨j.val - 1, by omega⟩ : Fin n) : ℤ) by dsimp; omega,
      colAt_fin] at h; simp [h]
  have hcp : colAt c (flipRow hf 1) ((j : ℤ) + 1) = none →
      ¬ (c (flipRow hf 1, ⟨j.val + 1, hn⟩)).isSome := fun h ↦ by
    rw [show ((j : ℤ) + 1) = ((⟨j.val + 1, hn⟩ : Fin n) : ℤ) by push_cast; rfl,
      colAt_fin] at h; simp [h]
  have hbad : ∀ u : Fin 4 × Fin n, (c u).isSome →
      (u = (flipRow hf 0, j) → colAt c (flipRow hf 0) j ≠ none) ∧
      (u = (flipRow hf 2, j) → colAt c (flipRow hf 2) j ≠ none) ∧
      (u = (flipRow hf 1, ⟨j.val - 1, by omega⟩) → colAt c (flipRow hf 1) ((j : ℤ) - 1) ≠ none) ∧
      (u = (flipRow hf 1, ⟨j.val + 1, hn⟩) → colAt c (flipRow hf 1) ((j : ℤ) + 1) ≠ none) :=
    fun u hsu ↦ ⟨fun e h ↦ hc0 h (e ▸ hsu), fun e h ↦ hc2 h (e ▸ hsu),
      fun e h ↦ hcm h (e ▸ hsu), fun e h ↦ hcp h (e ▸ hsu)⟩
  have hb1 := hbad u₁ hs₁; have hb2 := hbad u₂ hs₂
  rcases hnb u₁ hu₁ with h1 | h1 | h1 | h1 <;> rcases hnb u₂ hu₂ with h2 | h2 | h2 | h2
  · exact hne (h1.trans h2.symm)
  · rcases h3 with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩
    · exact hb2.2.1 h2 a
    · exact hb1.1 h1 a
    · exact hb1.1 h1 a
  · rcases h3 with ⟨_, b, _⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩
    · exact hb2.2.2.1 h2 b
    · exact hb1.1 h1 a
    · exact hb1.1 h1 a
  · rcases h3 with ⟨_, _, e⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩
    · exact hb2.2.2.2 h2 e
    · exact hb1.1 h1 a
    · exact hb1.1 h1 a
  · rcases h3 with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩
    · exact hb1.2.1 h1 a
    · exact hb2.1 h2 a
    · exact hb2.1 h2 a
  · exact hne (h1.trans h2.symm)
  · rcases h3 with ⟨a, _, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩
    · exact hb1.2.1 h1 a
    · exact hb2.2.2.1 h2 b
    · exact hb1.2.1 h1 b
  · rcases h3 with ⟨a, _, _⟩ | ⟨_, _, e⟩ | ⟨_, b, _⟩
    · exact hb1.2.1 h1 a
    · exact hb2.2.2.2 h2 e
    · exact hb1.2.1 h1 b
  · rcases h3 with ⟨_, b, _⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩
    · exact hb1.2.2.1 h1 b
    · exact hb2.1 h2 a
    · exact hb2.1 h2 a
  · rcases h3 with ⟨a, _, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩
    · exact hb2.2.1 h2 a
    · exact hb1.2.2.1 h1 b
    · exact hb2.2.1 h2 b
  · exact hne (h1.trans h2.symm)
  · rcases h3 with ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, _, e⟩
    · exact hb1.2.2.1 h1 b
    · exact hb1.2.2.1 h1 b
    · exact hb1.2.2.1 h1 e
  · rcases h3 with ⟨_, _, e⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩
    · exact hb1.2.2.2 h1 e
    · exact hb2.1 h2 a
    · exact hb2.1 h2 a
  · rcases h3 with ⟨a, _, _⟩ | ⟨_, _, e⟩ | ⟨_, b, _⟩
    · exact hb2.2.1 h2 a
    · exact hb1.2.2.2 h1 e
    · exact hb2.2.1 h2 b
  · rcases h3 with ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, _, e⟩
    · exact hb2.2.2.1 h2 b
    · exact hb2.2.2.1 h2 b
    · exact hb2.2.2.1 h2 e
  · exact hne (h1.trans h2.symm)

end BasicHelpers

/-! ### 2. Non-Border Columns, Border Geometry, and Doctor Utilities -/

section BordersAndDoctors

/-- Column `j` is neither a left border nor a right border under `c`: column `j + 1` is nonempty,
and either `j = 0` or column `j - 1` is nonempty. -/
def IsNonBorderCol {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (j : Fin n) : Prop :=
  ¬ ColEmpty c ((j : ℤ) + 1) ∧ (j.val = 0 ∨ ¬ ColEmpty c ((j : ℤ) - 1))

lemma IsNonBorderCol.not_isLeftBorder {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {j : Fin n}
    (h : IsNonBorderCol c j) : ¬ IsLeftBorder c j :=
  fun hlb ↦ h.2.elim (fun h0 ↦ by have := hlb.2.1; omega) fun hne ↦ hne hlb.2.2

lemma IsNonBorderCol.not_isRightBorder {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {j : Fin n}
    (h : IsNonBorderCol c j) : ¬ IsRightBorder c j :=
  fun hrb ↦ h.1 hrb.2.2.1

lemma isNonBorderCol_of_step {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {j : Fin n}
    (isRight : Bool) (hp : ¬ ColEmpty c ((j : ℤ) + stepDir isRight))
    (hm : ¬ ColEmpty c ((j : ℤ) - stepDir isRight)) : IsNonBorderCol c j := by
  cases isRight
  · simp only [stepDir_false, ← sub_eq_add_neg, sub_neg_eq_add] at hp hm
    exact ⟨hm, Or.inr hp⟩
  · simp only [stepDir_true] at hp hm
    exact ⟨hp, Or.inr hm⟩

lemma isNonBorderCol_of_step_or_zero {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {j : Fin n}
    (isRight : Bool) (hp : ¬ ColEmpty c ((j : ℤ) + stepDir isRight))
    (hm : ¬ ColEmpty c ((j : ℤ) - stepDir isRight) ∨ (isRight = true ∧ j.val = 0)) :
    IsNonBorderCol c j := by
  rcases hm with hm | ⟨rfl, hj0⟩
  · exact isNonBorderCol_of_step isRight hp hm
  · simp only [stepDir_true] at hp; exact ⟨hp, Or.inl hj0⟩

/-- Property (5) clause required at every left border `j` in `ValidGridState`. -/
def LeftBorderProp5 {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (docs : DoctorMap n)
    (specials : List SpecialConfig) (j : Fin n) : Prop :=
  IsBetaBorder c j false ∨ IsGammaBorder c docs j false ∨
    IsDeltaBorder c j false ∨ IsPiBorder c j false ∨
    (∃ sp ∈ specials, sp.kind.IsLambda ∧ sp.col = j.val) ∨
    (∃ (hf : Bool) (a : Fin 4),
      colAt c (flipRow hf 0) j = some a ∧ colAt c (flipRow hf 2) j = some a ∧
      colAt c (flipRow hf 1) j = none ∧ colAt c (flipRow hf 3) j = none ∧
      ¬ IsDoctor docs (flipRow hf 1, j) ∧ ¬ IsDoctor docs (flipRow hf 3, j))

lemma isBorderInDir_of_adj_nonSingle {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {j k : Fin n} {isRight : Bool} (hj_ne : ¬ ColEmpty c j) (hk_emp : ColEmpty c k)
    (hk_nb : ¬ InBlock c k) (hstep : (j : ℤ) + stepDir isRight = (k : ℤ))
    (hns : isRight = true → ¬ (0 < j.val ∧ ColEmpty c ((j : ℤ) - 1))) :
    IsBorderInDir c j isRight := by
  cases isRight
  · simp only [isBorderInDir_false]
    have hjk : (j : ℤ) - 1 = (k : ℤ) := by simpa [stepDir_false, sub_eq_add_neg] using hstep
    exact ⟨Or.inl hj_ne, by omega, hjk.symm ▸ hk_emp⟩
  · simp only [isBorderInDir_true]
    have hjk : (j : ℤ) + 1 = (k : ℤ) := by simpa [stepDir_true] using hstep
    have hk_lt : k.val + 1 < n := by
      by_contra hge
      exact hk_nb (Or.inr ⟨by omega, by omega,
        by rwa [show (k : ℤ) - 1 = (j : ℤ) by omega]⟩)
    exact ⟨Or.inl hj_ne, by omega, hjk.symm ▸ hk_emp, hns rfl⟩

lemma isBorderInDir_of_beta {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {j k : Fin n} {isRight : Bool} (hk_emp : ColEmpty c k) (hk_nb : ¬ InBlock c k)
    (hstep : (j : ℤ) + stepDir isRight = (k : ℤ)) (hbeta : IsBetaBorder c j isRight) :
    IsBorderInDir c j isRight := by
  obtain ⟨hf, a, h2, _, hprev⟩ := hbeta
  refine isBorderInDir_of_adj_nonSingle (not_colEmpty_of_colAt_eq_some h2) hk_emp hk_nb hstep
    fun hr ⟨hpos, hemp⟩ ↦ ?_
  rcases hprev with hp | ⟨_, hj0⟩
  · rw [hr, stepDir_true] at hp; exact not_colEmpty_of_colAt_eq_some hp hemp
  · omega

lemma isBorderInDir_of_gamma {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {j k : Fin n} {isRight : Bool} (hk_emp : ColEmpty c k) (hk_nb : ¬ InBlock c k)
    (hstep : (j : ℤ) + stepDir isRight = (k : ℤ)) (hgam : IsGammaBorder c docs j isRight) :
    IsBorderInDir c j isRight := by
  obtain ⟨_, hf, a, h0, _, _, _, hm2, _⟩ := hgam
  refine isBorderInDir_of_adj_nonSingle (not_colEmpty_of_colAt_eq_some h0) hk_emp hk_nb hstep
    fun hr ⟨_, hemp⟩ ↦ ?_
  rw [hr, stepDir_true] at hm2; exact not_colEmpty_of_colAt_eq_some hm2 hemp

lemma isBorderInDir_of_delta {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {j k : Fin n} {isRight : Bool} (hk_emp : ColEmpty c k) (hk_nb : ¬ InBlock c k)
    (hstep : (j : ℤ) + stepDir isRight = (k : ℤ)) (hdel : IsDeltaBorder c j isRight) :
    IsBorderInDir c j isRight := by
  obtain ⟨hf, a, _, _, h3, _, _, hm2⟩ := hdel
  refine isBorderInDir_of_adj_nonSingle (not_colEmpty_of_colAt_eq_some h3) hk_emp hk_nb hstep
    fun hr ⟨_, hemp⟩ ↦ ?_
  rw [hr, stepDir_true] at hm2; exact not_colEmpty_of_colAt_eq_some hm2 hemp

lemma isBorderInDir_of_pi {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {j k : Fin n} {isRight : Bool} (hk_emp : ColEmpty c k) (hk_nb : ¬ InBlock c k)
    (hstep : (j : ℤ) + stepDir isRight = (k : ℤ)) (hpi : IsPiBorder c j isRight) :
    IsBorderInDir c j isRight := by
  obtain ⟨hf, a, _, _, _, _, _, h0, _, _, _, _, hne⟩ := hpi
  refine isBorderInDir_of_adj_nonSingle (not_colEmpty_of_colAt_eq_some h0) hk_emp hk_nb hstep
    fun hr ⟨_, hemp⟩ ↦ ?_
  rw [hr, stepDir_true] at hne; exact hne hemp

lemma isSafeVertex_of_beta_r1 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {hf isRight : Bool} {j : Fin n} {a : Fin 4}
    (h2 : colAt c (flipRow hf 2) j = some a)
    (hprev : colAt c (flipRow hf 1) ((j : ℤ) - stepDir isRight) = some a ∨
      (isRight = true ∧ j.val = 0)) :
    IsSafeVertex c (flipRow hf 1, j) := by
  rcases hprev with hp | ⟨_, hj0⟩
  · exact isSafeVertex_of_flip_corner_neg (by rw [pathGraph_adj]; decide) h2 hp
  · exact isSafeVertex_of_col_border c (Or.inl hj0)

lemma isSafeVertex_of_delta_r2 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {hf isRight : Bool} {j : Fin n} {a : Fin 4}
    (h3 : colAt c (flipRow hf 3) j = some a)
    (hm2 : colAt c (flipRow hf 2) ((j : ℤ) - stepDir isRight) = some a) :
    IsSafeVertex c (flipRow hf 2, j) :=
  isSafeVertex_of_flip_corner_neg (by rw [pathGraph_adj]; decide) h3 hm2

/-- No vertex of a $\gamma$-border `j` can serve as a doctor of a patient in another column. -/
lemma ValidGridState.not_doctor_other_col_of_gamma {n : ℕ}
    {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n} {specials : List SpecialConfig}
    (h : ValidGridState c docs specials) {j : Fin n} {isRight : Bool}
    (hgam : IsGammaBorder c docs j isRight) {p d₁ d₂ : Fin 4 × Fin n}
    (hp : docs p = some (d₁, d₂)) (hcol : d₁.2 = j ∨ d₂.2 = j) : p.2 = j := by
  obtain ⟨_, hf, a, h0, h3, _, _, _, _, _, hdoc⟩ := hgam
  have hv_doc : ∀ v : Fin 4 × Fin n, (v = d₁ ∨ v = d₂) → v.2 = j → p.2 = j := by
    rintro ⟨rv, jv⟩ hv hvj
    dsimp only at hvj; subst jv
    rw [← flipRow_flipRow hf rv] at hv
    generalize flipRow hf rv = k at hv
    fin_cases k
    · exact False.elim (h.validDocs.not_isDoctor_of_isSome (by rw [colAt_fin] at h0; simp [h0])
        ⟨p, d₁, d₂, hp, hv⟩)
    · have hns : ¬ IsSafeVertex c (flipRow hf 1, j) := by
        rcases hdoc with hd | hd <;> exact (h.validDocs.1 _ _ _ hd).1
      have hsafe : IsSafeVertex c (flipRow hf 1, j) :=
        hv.elim (fun h1 ↦ h1 ▸ (h.validDocs.1 p d₁ d₂ hp).2.2.2.2.2.2.1)
          (fun h2 ↦ h2 ▸ (h.validDocs.1 p d₁ d₂ hp).2.2.2.2.2.2.2)
      exact False.elim (hns hsafe)
    · have hpeq : p = (flipRow hf 1, j) := by
        rcases hdoc with hd | hd <;> rcases hv with h1 | h2
        · exact h.validDocs.2 p _ d₁ d₂ _ _ hp hd (Or.inr (Or.inl h1.symm))
        · exact h.validDocs.2 p _ d₁ d₂ _ _ hp hd (Or.inr (Or.inr (Or.inr h2.symm)))
        · exact h.validDocs.2 p _ d₁ d₂ _ _ hp hd (Or.inl h1.symm)
        · exact h.validDocs.2 p _ d₁ d₂ _ _ hp hd (Or.inr (Or.inr (Or.inl h2.symm)))
      rw [hpeq]
    · exact False.elim (h.validDocs.not_isDoctor_of_isSome (by rw [colAt_fin] at h3; simp [h3])
        ⟨p, d₁, d₂, hp, hv⟩)
  exact hcol.elim (hv_doc d₁ (Or.inl rfl)) (hv_doc d₂ (Or.inr rfl))

/-- An empty column equal to or adjacent to an out-of-block column `k₀` is also outside all
blocks. -/
lemma not_inBlock_of_colEmpty_adj {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {k₀ k : Fin n}
    (hnb : ¬ InBlock c k₀) (hk_emp : ColEmpty c k)
    (hadj : k = k₀ ∨ (k : ℤ) = (k₀ : ℤ) + 1 ∨ (k : ℤ) = (k₀ : ℤ) - 1) :
    ¬ InBlock c k := by
  have hk₀_emp : ColEmpty c k₀ := by by_contra hne; exact hnb (Or.inl hne)
  rintro (hne | ⟨hlast, _, hprev⟩)
  · exact hne hk_emp
  · rcases hadj with rfl | hp | hm
    · exact hnb (Or.inr ⟨hlast, by omega, hprev⟩)
    · exact hprev (by rwa [show (k : ℤ) - 1 = (k₀ : ℤ) by omega])
    · have := k₀.isLt; omega

/-- Conditionally assigns doctors `(d₁, d₂)` to `p` only if `p` is not already safe under `c`. -/
noncomputable def assignDoctorIfUnsafe {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    (docs : DoctorMap n) (p d₁ d₂ : Fin 4 × Fin n) : DoctorMap n := by
  classical exact if IsSafeVertex c p then docs else Function.update docs p (some (d₁, d₂))

lemma assignDoctorIfUnsafe_valid {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {p d₁ d₂ : Fin 4 × Fin n} (hvd : ValidDoctorMap c docs)
    (hne : d₁ ≠ d₂) (hadj₁ : (pathGraph 4 □ pathGraph n).Adj p d₁)
    (hadj₂ : (pathGraph 4 □ pathGraph n).Adj p d₂) (hc₁ : c d₁ = none) (hc₂ : c d₂ = none)
    (hs₁ : IsSafeVertex c d₁) (hs₂ : IsSafeVertex c d₂)
    (hnd₁ : ¬ IsDoctor docs d₁) (hnd₂ : ¬ IsDoctor docs d₂) :
    ValidDoctorMap c (assignDoctorIfUnsafe c docs p d₁ d₂) := by
  classical
  simp only [assignDoctorIfUnsafe]; split_ifs with hs
  · exact hvd
  · exact validDoctorMap_update_some hvd hs hne hadj₁ hadj₂ hc₁ hc₂ hs₁ hs₂
      (fun hd ↦ hnd₁ (isDoctor_update_none_imp hd))
      (fun hd ↦ hnd₂ (isDoctor_update_none_imp hd))

lemma assignDoctorIfUnsafe_safe_or_sound {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    (docs : DoctorMap n) (p d₁ d₂ : Fin 4 × Fin n) :
    IsSafeVertex c p ∨ IsSoundVertex (assignDoctorIfUnsafe c docs p d₁ d₂) p := by
  classical
  simp only [assignDoctorIfUnsafe]; split_ifs with hs
  · exact Or.inl hs
  · exact Or.inr (by simp)

lemma assignDoctorIfUnsafe_eq_some_of_not_safe {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {p d₁ d₂ : Fin 4 × Fin n} (hns : ¬ IsSafeVertex c p) :
    assignDoctorIfUnsafe c docs p d₁ d₂ p = some (d₁, d₂) := by
  classical simp [assignDoctorIfUnsafe, hns]

lemma assignDoctorIfUnsafe_mono {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {p d₁ d₂ : Fin 4 × Fin n} (hp_none : docs p = none)
    {v : Fin 4 × Fin n} {x : (Fin 4 × Fin n) × (Fin 4 × Fin n)} (hv : docs v = some x) :
    assignDoctorIfUnsafe c docs p d₁ d₂ v = some x := by
  classical
  simp only [assignDoctorIfUnsafe]; split_ifs
  · exact hv
  · have hvp : v ≠ p := fun h ↦ by subst h; rw [hp_none] at hv; cases hv
    rwa [Function.update_of_ne hvp]

lemma assignDoctorIfUnsafe_isDoctor_imp {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {p d₁ d₂ v : Fin 4 × Fin n}
    (hv : IsDoctor (assignDoctorIfUnsafe c docs p d₁ d₂) v) :
    IsDoctor docs v ∨ v = d₁ ∨ v = d₂ := by
  classical
  simp only [assignDoctorIfUnsafe] at hv; split_ifs at hv
  · exact Or.inl hv
  · obtain ⟨q, x₁, x₂, hq, hvx⟩ := hv
    by_cases hqp : q = p
    · subst hqp; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hq
      rcases hq with ⟨rfl, rfl⟩; exact Or.inr hvx
    · rw [Function.update_of_ne hqp] at hq; exact Or.inl ⟨q, x₁, x₂, hq, hvx⟩

lemma assignDoctorIfUnsafe_isSound_imp {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {p d₁ d₂ v : Fin 4 × Fin n}
    (hv : IsSoundVertex (assignDoctorIfUnsafe c docs p d₁ d₂) v) :
    IsSoundVertex docs v ∨ v = p := by
  classical
  simp only [assignDoctorIfUnsafe, isSoundVertex_iff] at hv; split_ifs at hv
  · exact Or.inl hv
  · by_cases hvp : v = p
    · exact Or.inr hvp
    · rw [Function.update_of_ne hvp] at hv; exact Or.inl hv

lemma ext_of_two_moves {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    {u : Fin 4 × Fin n} {a : Fin 4} (hu : c u = some a) :
    Function.update (Function.update c vB (some aB)) vA (some aA) u = some a := by
  have huB : u ≠ vB := fun heq ↦ by subst heq; rw [hB.eq_none] at hu; cases hu
  have hu₁ : Function.update c vB (some aB) u = some a := by rw [Function.update_of_ne huB, hu]
  have huA : u ≠ vA := fun heq ↦ by subst heq; rw [hA.eq_none] at hu₁; cases hu₁
  rw [Function.update_of_ne huA, hu₁]

/-- Cleaning `docs` after Bob's move `vB` (outside blocks) and Alice's move `vA` yields a valid
doctor map whenever either `vA` is not a doctor in `docs`, or `vA`'s unique patient is safe in
`c₂`. -/
lemma validDoctorMap_cleanDocs_case3 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB) (hnb : ¬ InBlock c vB.2)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hvA_doc : ¬ IsDoctor docs vA ∨
      ∃ p₀ d₁ d₂, docs p₀ = some (d₁, d₂) ∧ (vA = d₁ ∨ vA = d₂) ∧
        IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) p₀) :
    let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
    ValidDoctorMap c₂ (cleanDocs c₂ docs) := by
  let c₁ := Function.update c vB (some aB)
  let c₂ := Function.update c₁ vA (some aA)
  have hc₂ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₂ :=
    (h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA
  refine validDoctorMap_cleanDocs_of_extend hc₂ (fun _ _ hu ↦ ext_of_two_moves hB hA hu)
    h.validDocs fun p d₁ d₂ hp hns ↦ ?_
  obtain ⟨_, _, _, _, hd₁, hd₂, _, _⟩ := h.validDocs.1 p d₁ d₂ hp
  have hd_ne_B : ∀ d, (d = d₁ ∨ d = d₂) → d ≠ vB := fun d hd heq ↦ by
    subst heq; exact h.not_isDoctor_of_not_inBlock hnb ⟨p, d₁, d₂, hp, hd⟩
  have hd_ne_A : ∀ d, (d = d₁ ∨ d = d₂) → d ≠ vA := fun d hd heq ↦ by
    subst heq
    rcases hvA_doc with hnd | ⟨p₀, x₁, x₂, hp₀, hAeq, hsafe₀⟩
    · exact hnd ⟨p, d₁, d₂, hp, hd⟩
    · have hpeq : p = p₀ := by
        rcases hd with rfl | rfl <;> rcases hAeq with rfl | rfl
        · exact h.validDocs.2 p p₀ _ _ _ _ hp hp₀ (Or.inl rfl)
        · exact h.validDocs.2 p p₀ _ _ _ _ hp hp₀ (Or.inr (Or.inl rfl))
        · exact h.validDocs.2 p p₀ _ _ _ _ hp hp₀ (Or.inr (Or.inr (Or.inl rfl)))
        · exact h.validDocs.2 p p₀ _ _ _ _ hp hp₀ (Or.inr (Or.inr (Or.inr rfl)))
      exact hns (hpeq ▸ hsafe₀)
  exact ⟨by rw [Function.update_of_ne (hd_ne_A d₁ (Or.inl rfl)),
        Function.update_of_ne (hd_ne_B d₁ (Or.inl rfl)), hd₁],
      by rw [Function.update_of_ne (hd_ne_A d₂ (Or.inr rfl)),
        Function.update_of_ne (hd_ne_B d₂ (Or.inr rfl)), hd₂]⟩

end BordersAndDoctors

/-! ### 3. Special-Configuration Preservation and $\Delta$ Exclusion -/

section SpecialPreservation

/-- Structural predicate characterizing Alice's target vertex `vA` in every Case 3 subcase except
$3\alpha 5$: either `vA.2` is empty in `c` and equals or borders `vB.2`, or `vA.2` is a $\beta$,
$\gamma$, or $\delta$ border adjacent to `vB.2`. -/
def Case3SafeTarget {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (docs : DoctorMap n)
    (vB vA : Fin 4 × Fin n) : Prop :=
  (ColEmpty c vA.2 ∧
    (vA.2 = vB.2 ∨ (vA.2 : ℤ) = (vB.2 : ℤ) + 1 ∨ (vA.2 : ℤ) = (vB.2 : ℤ) - 1)) ∨
  (∃ isRight : Bool, (vA.2 : ℤ) + stepDir isRight = (vB.2 : ℤ) ∧
    (IsBetaBorder c vA.2 isRight ∨ IsGammaBorder c docs vA.2 isRight ∨
      IsDeltaBorder c vA.2 isRight))

/-- Structural predicate ensuring a newly added doctor `v` cannot land in columns `sp.col + 1` or
`sp.col + 2` of any active $\Delta$ configuration. -/
def NoNewDeltaDoc {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (docs : DoctorMap n)
    (vB v : Fin 4 × Fin n) : Prop :=
  ColEmpty c v.2 ∨
  (∃ isRight : Bool, (v.2 : ℤ) + stepDir isRight = (vB.2 : ℤ) ∧
    (IsBetaBorder c v.2 isRight ∨ IsGammaBorder c docs v.2 isRight ∨
      IsDeltaBorder c v.2 isRight)) ∨
  (ColEmpty c ((v.2 : ℤ) - 1) ∧ ¬ ColEmpty c ((v.2 : ℤ) + 1))

private lemma col_ne_D_interior_of_border {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {sp : SpecialConfig} (hk : sp.kind = .D) (hsp : sp.Valid c docs)
    {j k : Fin n} {isRight : Bool} (hk_emp : ColEmpty c k)
    (hstep : (j : ℤ) + stepDir isRight = (k : ℤ))
    (hbc : IsBetaBorder c j isRight ∨ IsGammaBorder c docs j isRight ∨
      IsDeltaBorder c j isRight) :
    (j : ℤ) ≠ (sp.col : ℤ) + 1 ∧ (j : ℤ) ≠ (sp.col : ℤ) + 2 := by
  obtain ⟨_, a, b, hab, h0, _, h01, h11, h21, h31, h02, h12, h22, h32, he3, _, _⟩ :=
    (SpecialConfig.valid_D_iff hk).mp hsp
  constructor
  · intro heq
    cases isRight
    · simp only [stepDir_false] at hstep
      exact not_colEmpty_of_colAt_eq_some h0 (by rwa [show (sp.col : ℤ) = (k : ℤ) by omega])
    · simp only [stepDir_true] at hstep
      exact not_colEmpty_of_colAt_eq_some h12
        (by rwa [show (sp.col : ℤ) + 2 = (k : ℤ) by omega])
  · intro heq
    have hisR : isRight = true := by
      cases isRight
      · simp only [stepDir_false] at hstep
        exact False.elim (not_colEmpty_of_colAt_eq_some h11
          (by rwa [show (sp.col : ℤ) + 1 = (k : ℤ) by omega]))
      · rfl
    subst hisR
    rcases hbc with ⟨hf, x, hx2, hx1, hprev⟩ | ⟨_, hf, x, hx0, hx3, _, _, _, _, _, _⟩ |
      ⟨hf, x, y, hxy, hx3, _, hx1, _⟩
    · rw [heq] at hx2 hx1
      cases h1 : hf <;> cases h2 : sp.hflip <;>
        simp only [h1, h2, flipRow_false, flipRow_true_0, flipRow_true_1, flipRow_true_2,
          flipRow_true_3] at hx1 hx2 h02 h12 h22 h32 hprev h21
      · rw [h22] at hx2; cases hx2
      · rcases hprev with hp | ⟨_, hj0⟩
        · rw [stepDir_true, show (j : ℤ) - 1 = (sp.col : ℤ) + 1 by omega, h21] at hp; cases hp
        · omega
      · rcases hprev with hp | ⟨_, hj0⟩
        · rw [stepDir_true, show (j : ℤ) - 1 = (sp.col : ℤ) + 1 by omega, h21] at hp; cases hp
        · omega
      · rw [h22] at hx2; cases hx2
    · rw [heq] at hx0 hx3
      cases h1 : hf <;> cases h2 : sp.hflip <;>
        simp only [h1, h2, flipRow_false, flipRow_true_0, flipRow_true_3] at hx0 hx3 h02
      · rw [h02] at hx0; cases hx0
      · rw [h02] at hx3; cases hx3
      · rw [h02] at hx3; cases hx3
      · rw [h02] at hx0; cases hx0
    · rw [heq] at hx3 hx1
      cases h1 : hf <;> cases h2 : sp.hflip <;>
        simp only [h1, h2, flipRow_false, flipRow_true_0, flipRow_true_1,
          flipRow_true_3] at hx3 hx1 h02 h12 h32
      · rw [h32] at hx3; rw [h12] at hx1
        exact hxy ((Option.some.inj hx3).symm.trans (Option.some.inj hx1))
      · rw [h02] at hx3; cases hx3
      · rw [h02] at hx3; cases hx3
      · rw [h32] at hx3; rw [h12] at hx1
        exact hxy ((Option.some.inj hx3).symm.trans (Option.some.inj hx1))

lemma noNewDeltaDoc_ne_D_cols {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {sp : SpecialConfig} (hk : sp.kind = .D) (hsp : sp.Valid c docs)
    {vB v : Fin 4 × Fin n} (hB_emp : ColEmpty c vB.2) (hnd : NoNewDeltaDoc c docs vB v) :
    (v.2 : ℤ) ≠ (sp.col : ℤ) + 1 ∧ (v.2 : ℤ) ≠ (sp.col : ℤ) + 2 := by
  obtain ⟨_, a, b, _, h0, _, _, h11, _, _, _, h12, _, _, he3, _, _⟩ :=
    (SpecialConfig.valid_D_iff hk).mp hsp
  rcases hnd with hemp | ⟨isR, hstep, hbc⟩ | ⟨hempm, hnep⟩
  · exact ⟨fun h ↦ not_colEmpty_of_colAt_eq_some h11 (h ▸ hemp),
      fun h ↦ not_colEmpty_of_colAt_eq_some h12 (h ▸ hemp)⟩
  · exact col_ne_D_interior_of_border hk hsp hB_emp hstep hbc
  · exact ⟨fun h ↦ not_colEmpty_of_colAt_eq_some h0
        (by rwa [show (sp.col : ℤ) = (v.2 : ℤ) - 1 by omega]),
      fun h ↦ hnep (by rwa [show (v.2 : ℤ) + 1 = (sp.col : ℤ) + 3 by omega])⟩

/-- If `vA` satisfies `Case3SafeTarget`, then `vA.2` cannot be the adjacent interior column
`k - stepDir isR` of any untouched $\gamma$-border `k ∉ {vB.2, vA.2}`. -/
lemma case3SafeTarget_ne_gamma_prev {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB vA : Fin 4 × Fin n} (hnb : ¬ InBlock c vB.2) (ht : Case3SafeTarget c docs vB vA)
    {k : Fin n} {isR : Bool} (hkA : k ≠ vA.2) (hgam : IsGammaBorder c docs k isR) :
    (k : ℤ) - stepDir isR ≠ (vA.2 : ℤ) := by
  have hB_emp : ColEmpty c vB.2 := by by_contra hne; exact hnb (Or.inl hne)
  obtain ⟨hb, hf, a, _, _, _, _, hm2, _, _, hdoc⟩ := hgam
  intro heq
  rcases ht with ⟨hA_emp, _⟩ | ⟨isR', hstep, hbc⟩
  · exact not_colEmpty_of_colAt_eq_some hm2 (heq.symm ▸ hA_emp)
  · have hvA_eq : (⟨((k : ℤ) - stepDir isR).toNat, by omega⟩ : Fin n) = vA.2 :=
      Fin.ext (by dsimp; omega)
    have hdoc_in_vA : ∃ d₁ d₂, docs (flipRow hf 1, k) = some (d₁, d₂) ∧
        (d₁.2 = vA.2 ∨ d₂.2 = vA.2) := by
      rcases hdoc with hd | hd
      · exact ⟨_, _, hd, Or.inl (by simpa using hvA_eq)⟩
      · exact ⟨_, _, hd, Or.inr (by simpa using hvA_eq)⟩
    obtain ⟨d₁, d₂, hdp, hdcol⟩ := hdoc_in_vA
    rcases hbc with hbeta | hgam' | hdel
    · have hbd := isBorderInDir_of_beta hB_emp hnb hstep hbeta
      rcases hdcol with h1 | h2
      · exact h.not_isDoctor_of_beta hbd hbeta d₁.1 ⟨_, d₁, d₂, hdp, Or.inl (by rw [← h1])⟩
      · exact h.not_isDoctor_of_beta hbd hbeta d₂.1 ⟨_, d₁, d₂, hdp, Or.inr (by rw [← h2])⟩
    · exact hkA (h.not_doctor_other_col_of_gamma hgam' hdp hdcol)
    · have hbd := isBorderInDir_of_delta hB_emp hnb hstep hdel
      rcases hdcol with h1 | h2
      · exact h.not_isDoctor_of_delta hbd hdel d₁.1 ⟨_, d₁, d₂, hdp, Or.inl (by rw [← h1])⟩
      · exact h.not_isDoctor_of_delta hbd hdel d₂.1 ⟨_, d₁, d₂, hdp, Or.inr (by rw [← h2])⟩

private lemma border_ne_LP_succ {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {hf : Bool} {k : ℤ} {j : Fin n} {isR : Bool}
    (hp0 : colAt c (flipRow hf 0) k = none) (hp1 : colAt c (flipRow hf 1) k = none)
    (hp2 : colAt c (flipRow hf 2) k = none)
    (hbc : IsBetaBorder c j isR ∨ IsGammaBorder c docs j isR ∨ IsDeltaBorder c j isR) :
    k ≠ (j : ℤ) := by
  intro eq
  rcases hbc with ⟨hf', _, hx2, _, _⟩ | ⟨_, hf', _, hx0, hx3, _⟩ | ⟨hf', _, _, _, _, _, hx1, _⟩
  · rw [← eq] at hx2
    cases h1 : hf' <;> cases h2 : hf <;>
      simp only [h1, h2, flipRow_false, flipRow_true_1, flipRow_true_2] at hx2 hp1 hp2
    · rw [hp2] at hx2; cases hx2
    · rw [hp1] at hx2; cases hx2
    · rw [hp1] at hx2; cases hx2
    · rw [hp2] at hx2; cases hx2
  · rw [← eq] at hx0 hx3
    cases h1 : hf' <;> cases h2 : hf <;>
      simp only [h1, h2, flipRow_false, flipRow_true_0, flipRow_true_3] at hx0 hx3 hp0
    · rw [hp0] at hx0; cases hx0
    · rw [hp0] at hx3; cases hx3
    · rw [hp0] at hx3; cases hx3
    · rw [hp0] at hx0; cases hx0
  · rw [← eq] at hx1
    cases h1 : hf' <;> cases h2 : hf <;>
      simp only [h1, h2, flipRow_false, flipRow_true_1, flipRow_true_2] at hx1 hp1 hp2
    · rw [hp1] at hx1; cases hx1
    · rw [hp2] at hx1; cases hx1
    · rw [hp2] at hx1; cases hx1
    · rw [hp1] at hx1; cases hx1

private lemma case3SafeTarget_ne_lambda_cols {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {vB vA : Fin 4 × Fin n} (hB_emp : ColEmpty c vB.2)
    (ht : Case3SafeTarget c docs vB vA) {s : ℕ} {hf : Bool} {a : Fin 4}
    (h0 : colAt c (flipRow hf 0) s = some a) (hemp : ColEmpty c ((s : ℤ) - 1))
    (hm1 : colAt c (flipRow hf 1) ((s : ℤ) - 2) = some a) (hp1_ne : ¬ ColEmpty c ((s : ℤ) + 1))
    (hB_m1 : (s : ℤ) - 1 ≠ (vB.2 : ℤ)) :
    (s : ℤ) - 1 ≠ (vA.2 : ℤ) ∧ (s : ℤ) ≠ (vA.2 : ℤ) ∧ (s : ℤ) - 2 ≠ (vA.2 : ℤ) := by
  refine ⟨fun eq ↦ ?_, fun eq ↦ ?_, fun eq ↦ ?_⟩
  · rcases ht with ⟨_, hEq | hP | hM⟩ | ⟨_, _, hbc⟩
    · exact hB_m1 (by rw [eq, hEq])
    · exact not_colEmpty_of_colAt_eq_some hm1 (by rwa [show (s : ℤ) - 2 = (vB.2 : ℤ) by omega])
    · exact not_colEmpty_of_colAt_eq_some h0 (by rwa [show (s : ℤ) = (vB.2 : ℤ) by omega])
    · rcases hbc with ⟨_, _, hx, _, _⟩ | ⟨_, _, _, hx, _⟩ | ⟨_, _, _, _, hx, _⟩ <;>
        exact not_colEmpty_of_colAt_eq_some hx (eq ▸ hemp)
  · rcases ht with ⟨hA_emp, _⟩ | ⟨isR', hstep, _⟩
    · exact not_colEmpty_of_colAt_eq_some h0 (eq.symm ▸ hA_emp)
    · cases isR' <;> simp only [stepDir_true, stepDir_false] at hstep
      · exact hB_m1 (by omega)
      · exact hp1_ne (by rwa [show (s : ℤ) + 1 = (vB.2 : ℤ) by omega])
  · rcases ht with ⟨hA_emp, _⟩ | ⟨isR', hstep, hbc⟩
    · exact not_colEmpty_of_colAt_eq_some hm1 (eq.symm ▸ hA_emp)
    · have hisR' : isR' = false := by
        cases isR' <;> simp only [stepDir_true, stepDir_false] at hstep
        · rfl
        · exact False.elim (hB_m1 (by omega))
      subst hisR'
      rcases hbc with ⟨_, _, _, _, hprev⟩ | ⟨_, _, _, _, _, _, _, hpm2, _⟩ |
        ⟨_, _, _, _, _, _, _, hpm2⟩
      · rcases hprev with hp | ⟨hc, _⟩
        · simp only [stepDir_false, sub_neg_eq_add] at hp
          exact not_colEmpty_of_colAt_eq_some hp
            (by rwa [show (vA.2 : ℤ) + 1 = (s : ℤ) - 1 by omega])
        · cases hc
      · simp only [stepDir_false, sub_neg_eq_add] at hpm2
        exact not_colEmpty_of_colAt_eq_some hpm2
          (by rwa [show (vA.2 : ℤ) + 1 = (s : ℤ) - 1 by omega])
      · simp only [stepDir_false, sub_neg_eq_add] at hpm2
        exact not_colEmpty_of_colAt_eq_some hpm2
          (by rwa [show (vA.2 : ℤ) + 1 = (s : ℤ) - 1 by omega])

private lemma not_isSafe_gamma_like {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {hf isR : Bool} {j : Fin n} (h0 : 0 < j.val) (hn : j.val + 1 < n)
    (h1 : colAt c (flipRow hf 1) j = none)
    (hv : colAt c (flipRow hf 2) j = none ∨ colAt c (flipRow hf 0) j = none)
    (hm : colAt c (flipRow hf 1) ((j : ℤ) - stepDir isR) = none)
    (hp : colAt c (flipRow hf 1) ((j : ℤ) + stepDir isR) = none) :
    ¬ IsSafeVertex c (flipRow hf 1, j) := by
  have hlr : colAt c (flipRow hf 1) ((j : ℤ) - 1) = none ∧
      colAt c (flipRow hf 1) ((j : ℤ) + 1) = none := by
    cases isR
    · simp only [stepDir_false, sub_neg_eq_add, ← sub_eq_add_neg] at hm hp; exact ⟨hp, hm⟩
    · simp only [stepDir_true] at hm hp; exact ⟨hm, hp⟩
  refine not_isSafeVertex_flip1_of_three_none h0 hn h1 ?_
  rcases hv with h2 | h0'
  · exact Or.inl ⟨h2, hlr.1, hlr.2⟩
  · exact Or.inr (Or.inl ⟨h0', hlr.1, hlr.2⟩)

/-- Helper showing that under `Case3SafeTarget`, every active `sp ∈ specials` either stays
`sp.Valid c₂ docs₁`, or is a `.D` configuration whose column `sp.col + 3` became occupied (so its
sick vertex is already safe/sound in `(c₂, docs₁)`, or `sp` is `DeltaDissolvable`). -/
lemma specialConfig_valid_or_delta_of_case3 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs docs₁ : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (ht : Case3SafeTarget c docs vB vA)
    (hdocs₁_clean : ∀ v x,
      cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs v = some x →
      docs₁ v = some x)
    (hdocs₁_new : ∀ v, IsDoctor docs₁ v →
      IsDoctor docs v ∨
      ((IsNonBorderCol (Function.update (Function.update c vB (some aB)) vA (some aA)) v.2 ∨
          v.2 = vB.2) ∧ NoNewDeltaDoc c docs vB v))
    {sp : SpecialConfig} (hmem : sp ∈ specials) :
    let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
    sp.Valid c₂ docs₁ ∨
    (sp.kind = .D ∧
      (DeltaDissolvable c₂ docs₁ sp ∨
        ∃ v : Fin 4 × Fin n, sp.sickCoord = (v.1, (v.2 : ℤ)) ∧
          (IsSafeVertex c₂ v ∨ IsSoundVertex docs₁ v))) := by
  let c₁ := Function.update c vB (some aB)
  let c₂ := Function.update c₁ vA (some aA)
  have hc₂ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₂ :=
    (h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA
  have hB_emp : ColEmpty c vB.2 := by by_contra hne; exact hnb (Or.inl hne)
  have hext : ∀ u a, c u = some a → c₂ u = some a := fun _ _ hu ↦ ext_of_two_moves hB hA hu
  have hsome : ∀ {r : Fin 4} {k : ℤ} {a : Fin 4}, colAt c r k = some a → colAt c₂ r k = some a := by
    intro r k a hck
    have hb := colAt_eq_some_imp_bounds hck
    rw [colAt_of_bounds c r hb.1 hb.2] at hck
    rw [colAt_of_bounds c₂ r hb.1 hb.2]; exact hext _ _ hck
  have hnone_of_ne : ∀ {r : Fin 4} {k : ℤ},
      k ≠ (vB.2 : ℤ) → k ≠ (vA.2 : ℤ) → colAt c r k = none → colAt c₂ r k = none := by
    intro r k hkB hkA hck
    simp only [c₂, c₁, colAt_update, hkA, hkB, and_false, ↓reduceIte, hck]
  have hemp_of_ne : ∀ {k : ℤ}, k ≠ (vB.2 : ℤ) → k ≠ (vA.2 : ℤ) → ColEmpty c k → ColEmpty c₂ k :=
    fun hkB hkA hk r ↦ hnone_of_ne hkB hkA (hk r)
  have hne_col_of_ne : ∀ {k : ℤ}, ¬ ColEmpty c k → ¬ ColEmpty c₂ k := by
    intro k hne hemp; exact hne fun r ↦ by
      cases h0 : colAt c r k with
      | none => rfl
      | some a => have h2 := hsome h0; rw [hemp r] at h2; cases h2
  have hnd_of_emp_adj : ∀ {v : Fin 4 × Fin n},
      ¬ ColEmpty c v.2 →
      (ColEmpty c₂ ((v.2 : ℤ) + 1) ∨ (0 < v.2.val ∧ ColEmpty c₂ ((v.2 : ℤ) - 1))) →
      ¬ IsDoctor docs v → ¬ IsDoctor docs₁ v := by
    intro v hv_ne hadj hnd hd₁
    rcases hdocs₁_new v hd₁ with hd₀ | ⟨hnbv | hvB, _⟩
    · exact hnd hd₀
    · rcases hadj with hp | ⟨hpos, hm⟩
      · exact hnbv.1 hp
      · exact hnbv.2.elim (fun h0 ↦ by omega) fun hne ↦ hne hm
    · exact hv_ne (hvB ▸ hB_emp)
  have hvA_not_doc_other : ∀ {p d₁ d₂ : Fin 4 × Fin n},
      docs p = some (d₁, d₂) → (d₁.2 = vA.2 ∨ d₂.2 = vA.2) → p.2 ≠ vA.2 → False := by
    intro p d₁ d₂ hp hd hne
    rcases ht with ⟨hA_emp, hadjA⟩ | ⟨isR', hstep, hbc⟩
    · have hnbA : ¬ InBlock c vA.2 := not_inBlock_of_colEmpty_adj hnb hA_emp hadjA
      rcases hd with h1 | h2
      · exact h.not_isDoctor_of_not_inBlock (h1.symm ▸ hnbA) ⟨p, d₁, d₂, hp, Or.inl rfl⟩
      · exact h.not_isDoctor_of_not_inBlock (h2.symm ▸ hnbA) ⟨p, d₁, d₂, hp, Or.inr rfl⟩
    · rcases hbc with hbeta | hgam' | hdel
      · have hbd := isBorderInDir_of_beta hB_emp hnb hstep hbeta
        rcases hd with h1 | h2
        · exact h.not_isDoctor_of_beta hbd hbeta d₁.1 ⟨p, d₁, d₂, hp, Or.inl (by rw [← h1])⟩
        · exact h.not_isDoctor_of_beta hbd hbeta d₂.1 ⟨p, d₁, d₂, hp, Or.inr (by rw [← h2])⟩
      · exact hne (h.not_doctor_other_col_of_gamma hgam' hp hd)
      · have hbd := isBorderInDir_of_delta hB_emp hnb hstep hdel
        rcases hd with h1 | h2
        · exact h.not_isDoctor_of_delta hbd hdel d₁.1 ⟨p, d₁, d₂, hp, Or.inl (by rw [← h1])⟩
        · exact h.not_isDoctor_of_delta hbd hdel d₂.1 ⟨p, d₁, d₂, hp, Or.inr (by rw [← h2])⟩
  have hsp := h.validSpecials hmem
  have hnh := hnoSpec sp hmem
  cases hk : sp.kind
  · rw [SpecialConfig.valid_D_iff hk] at hsp
    obtain ⟨hb, a, b, hab, h0, h2, h01, h11, h21, h31, h02, h12, h22, h32, he3, hd0, hd2⟩ := hsp
    have hne1B : (sp.col : ℤ) + 1 ≠ (vB.2 : ℤ) := fun e ↦
      not_colEmpty_of_colAt_eq_some h11 (e.symm ▸ hB_emp)
    have hne2B : (sp.col : ℤ) + 2 ≠ (vB.2 : ℤ) := fun e ↦
      not_colEmpty_of_colAt_eq_some h12 (e.symm ▸ hB_emp)
    have hneA : (vA.2 : ℤ) ≠ (sp.col : ℤ) + 1 ∧ (vA.2 : ℤ) ≠ (sp.col : ℤ) + 2 := by
      rcases ht with ⟨hA_emp, _⟩ | ⟨isR', hstep, hbc⟩
      · exact ⟨fun e ↦ not_colEmpty_of_colAt_eq_some h11 (e ▸ hA_emp),
          fun e ↦ not_colEmpty_of_colAt_eq_some h12 (e ▸ hA_emp)⟩
      · exact col_ne_D_interior_of_border hk (h.validSpecials hmem) hB_emp hstep hbc
    by_cases he3' : ColEmpty c₂ ((sp.col : ℤ) + 3)
    · left; rw [SpecialConfig.valid_D_iff hk]
      have hne_col2 : ¬ ColEmpty c (⟨sp.col + 2, by omega⟩ : Fin n) :=
        not_colEmpty_of_colAt_eq_some (by simpa [Nat.cast_add] using h12)
      refine ⟨hb, a, b, hab, hsome h0, hsome h2,
        hnone_of_ne hne1B hneA.1.symm h01, hsome h11, hnone_of_ne hne1B hneA.1.symm h21,
        hnone_of_ne hne1B hneA.1.symm h31, hnone_of_ne hne2B hneA.2.symm h02, hsome h12,
        hnone_of_ne hne2B hneA.2.symm h22, hsome h32, he3', ?_, ?_⟩
      · exact hnd_of_emp_adj hne_col2 (Or.inl (by simpa [Nat.cast_add, add_assoc] using he3')) hd0
      · exact hnd_of_emp_adj hne_col2 (Or.inl (by simpa [Nat.cast_add, add_assoc] using he3')) hd2
    · right; refine ⟨rfl, ?_⟩
      let psick : Fin 4 × Fin n := (flipRow sp.hflip 2, ⟨sp.col + 1, by omega⟩)
      by_cases hdone : IsSafeVertex c₂ psick ∨ IsSoundVertex docs₁ psick
      · exact Or.inr ⟨psick, by simp [SpecialConfig.sickCoord_of_D hk, psick], hdone⟩
      · push Not at hdone; obtain ⟨hns_p, hnsd_p⟩ := hdone
        have hnsd_old : ¬ IsSoundVertex docs psick := fun hsd ↦ by
          obtain ⟨⟨x₁, x₂⟩, hx⟩ := Option.isSome_iff_exists.mp hsd
          have hd1 := hdocs₁_clean psick (x₁, x₂) ((cleanDocs_eq_some_iff ..).mpr ⟨hns_p, hx⟩)
          exact hnsd_p (by simp [hd1])
        have hnd31_old := h.not_isDoctor_delta_r3 hmem hk (hb := hb) hnsd_old
        have hnd31 : ¬ IsDoctor docs₁ (flipRow sp.hflip 3, ⟨sp.col + 1, by omega⟩) := fun hd ↦ by
          rcases hdocs₁_new _ hd with hd₀ | ⟨_, hndd⟩
          · exact hnd31_old hd₀
          · exact (noNewDeltaDoc_ne_D_cols hk (h.validSpecials hmem) hB_emp hndd).1
              (by push_cast; rfl)
        have hnd22 : ¬ IsDoctor docs₁ (flipRow sp.hflip 2, ⟨sp.col + 2, by omega⟩) := fun hd ↦ by
          rcases hdocs₁_new _ hd with hd₀ | ⟨_, hndd⟩
          · exact hd2 hd₀
          · exact (noNewDeltaDoc_ne_D_cols hk (h.validSpecials hmem) hB_emp hndd).2
              (by push_cast; rfl)
        exact Or.inl ⟨hk, hb, a, b, hab, hsome h0, hsome h2,
          hnone_of_ne hne1B hneA.1.symm h01, hsome h11, hnone_of_ne hne1B hneA.1.symm h21,
          hnone_of_ne hne1B hneA.1.symm h31, hnone_of_ne hne2B hneA.2.symm h02, hsome h12,
          hnone_of_ne hne2B hneA.2.symm h22, hsome h32, he3', hnd31, hnd22⟩
  · left; rw [SpecialConfig.valid_DP_iff hk] at hsp ⊢
    obtain ⟨hb, a, hm2, hm1, hsafe, h0, h3, h1, h2, h01, h11, h21, h31,
      h02, h12, h22, h32, h13, hd0, hd1⟩ := hsp
    let d := stepDir sp.isRight
    have hneB : (sp.col : ℤ) - d ≠ (vB.2 : ℤ) ∧ (sp.col : ℤ) ≠ (vB.2 : ℤ) ∧
        (sp.col : ℤ) + d ≠ (vB.2 : ℤ) ∧ (sp.col : ℤ) + 2 * d ≠ (vB.2 : ℤ) :=
      ⟨fun e ↦ not_colEmpty_of_colAt_eq_some hm2 (e.symm ▸ hB_emp),
       fun e ↦ not_colEmpty_of_colAt_eq_some h0 (e.symm ▸ hB_emp),
       fun e ↦ not_colEmpty_of_colAt_eq_some h21 (e.symm ▸ hB_emp),
       fun e ↦ not_colEmpty_of_colAt_eq_some h02 (e.symm ▸ hB_emp)⟩
    have hneA_mid : (sp.col : ℤ) ≠ (vA.2 : ℤ) ∧ (sp.col : ℤ) + d ≠ (vA.2 : ℤ) ∧
        (sp.col : ℤ) + 2 * d ≠ (vA.2 : ℤ) := by
      rcases ht with ⟨hA_emp, _⟩ | ⟨isR', hstep, _⟩
      · exact ⟨fun e ↦ not_colEmpty_of_colAt_eq_some h0 (e.symm ▸ hA_emp),
          fun e ↦ not_colEmpty_of_colAt_eq_some h21 (e.symm ▸ hA_emp),
          fun e ↦ not_colEmpty_of_colAt_eq_some h02 (e.symm ▸ hA_emp)⟩
      · have hdir' : stepDir isR' = d ∨ stepDir isR' = -d := by
          cases isR' <;> cases hsr : sp.isRight <;> simp [d, hsr]
        refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩
        · rcases hdir' with hd' | hd'
          · exact not_colEmpty_of_colAt_eq_some h21
              (by rwa [show (sp.col : ℤ) + d = (vB.2 : ℤ) by omega])
          · exact not_colEmpty_of_colAt_eq_some hm2
              (by rwa [show (sp.col : ℤ) - d = (vB.2 : ℤ) by omega])
        · rcases hdir' with hd' | hd'
          · exact not_colEmpty_of_colAt_eq_some h02
              (by rwa [show (sp.col : ℤ) + 2 * d = (vB.2 : ℤ) by omega])
          · exact not_colEmpty_of_colAt_eq_some h0
              (by rwa [show (sp.col : ℤ) = (vB.2 : ℤ) by omega])
        · rcases hdir' with hd' | hd'
          · exact not_colEmpty_of_colAt_eq_some h13
              (by rwa [show (sp.col : ℤ) + 3 * d = (vB.2 : ℤ) by omega])
          · exact not_colEmpty_of_colAt_eq_some h21
              (by rwa [show (sp.col : ℤ) + d = (vB.2 : ℤ) by omega])
    have hcol_b : 0 < sp.col ∧ sp.col + 1 < n := by
      cases hsr : sp.isRight <;> simp only [hsr, stepDir_true, stepDir_false] at hb <;> omega
    have hneA_prev : (sp.col : ℤ) - d ≠ (vA.2 : ℤ) := fun e ↦ by
      have hp_ne : (⟨sp.col, by omega⟩ : Fin n) ≠ vA.2 :=
        fun h' ↦ hneA_mid.1 (by simpa using congrArg (fun x : Fin n ↦ (x : ℤ)) h')
      have hprev_eq : (⟨((sp.col : ℤ) - d).toNat, by omega⟩ : Fin n) = vA.2 :=
        Fin.ext (by dsimp; omega)
      rcases hd0 with hd | hd
      · exact hvA_not_doc_other hd (Or.inl (by simpa using hprev_eq)) hp_ne
      · exact hvA_not_doc_other hd (Or.inr (by simpa using hprev_eq)) hp_ne
    have hm1' := hnone_of_ne hneB.1 hneA_prev hm1
    have h1' := hnone_of_ne hneB.2.1 hneA_mid.1 h1
    have h2' := hnone_of_ne hneB.2.1 hneA_mid.1 h2
    have h01' := hnone_of_ne hneB.2.2.1 hneA_mid.2.1 h01
    have h11' := hnone_of_ne hneB.2.2.1 hneA_mid.2.1 h11
    have h31' := hnone_of_ne hneB.2.2.1 hneA_mid.2.1 h31
    have h12' := hnone_of_ne hneB.2.2.2 hneA_mid.2.2 h12
    have h22' := hnone_of_ne hneB.2.2.2 hneA_mid.2.2 h22
    have h32' := hnone_of_ne hneB.2.2.2 hneA_mid.2.2 h32
    have h1_b : 0 < ((sp.col : ℤ) + d).toNat ∧ ((sp.col : ℤ) + d).toNat + 1 < n ∧
        ((((sp.col : ℤ) + d).toNat : ℤ) = (sp.col : ℤ) + d) := by
      cases hsr : sp.isRight <;> simp only [d, hsr, stepDir_true, stepDir_false] at hb ⊢ <;> omega
    have hns0 : ¬ IsSafeVertex c₂ (flipRow sp.hflip 1, ⟨sp.col, by omega⟩) :=
      not_isSafe_gamma_like (isR := sp.isRight) hcol_b.1 hcol_b.2 h1' (Or.inl h2') hm1' h11'
    have hns1 : ¬ IsSafeVertex c₂ (flipRow sp.hflip 1, ⟨((sp.col : ℤ) + d).toNat, by omega⟩) :=
      not_isSafe_gamma_like (isR := sp.isRight) h1_b.1 h1_b.2.1
        (by rw [show ((⟨((sp.col : ℤ) + d).toNat, by omega⟩ : Fin n) : ℤ) = (sp.col : ℤ) + d from
          h1_b.2.2]; exact h11')
        (Or.inr (by rw [show ((⟨((sp.col : ℤ) + d).toNat, by omega⟩ : Fin n) : ℤ) =
          (sp.col : ℤ) + d from h1_b.2.2]; exact h01'))
        (by rw [show ((⟨((sp.col : ℤ) + d).toNat, by omega⟩ : Fin n) : ℤ) - d = (sp.col : ℤ) by
          have := h1_b.2.2; dsimp only; omega]; exact h1')
        (by rw [show ((⟨((sp.col : ℤ) + d).toNat, by omega⟩ : Fin n) : ℤ) + d =
          (sp.col : ℤ) + 2 * d by have := h1_b.2.2; dsimp only; omega]; exact h12')
    exact ⟨hb, a, hsome hm2, hm1', hsafe.mono hc₂ hext, hsome h0, hsome h3, h1', h2',
      h01', h11', hsome h21, h31', hsome h02, h12', h22', h32', hsome h13,
      hd0.imp (fun hd ↦ hdocs₁_clean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns0, hd⟩))
        (fun hd ↦ hdocs₁_clean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns0, hd⟩)),
      hd1.imp (fun hd ↦ hdocs₁_clean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns1, hd⟩))
        (fun hd ↦ hdocs₁_clean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns1, hd⟩))⟩
  · left; rw [SpecialConfig.valid_DP2_iff hk] at hsp ⊢
    obtain ⟨hb, a, b, hab, hm2, hm1, hsafe, h0, h3, h1, h2, h01, h11, h21, h31, h02, h12, hd0⟩ :=
      hsp
    let d := stepDir sp.isRight
    have hneB : (sp.col : ℤ) - d ≠ (vB.2 : ℤ) ∧ (sp.col : ℤ) ≠ (vB.2 : ℤ) ∧
        (sp.col : ℤ) + d ≠ (vB.2 : ℤ) :=
      ⟨fun e ↦ not_colEmpty_of_colAt_eq_some hm2 (e.symm ▸ hB_emp),
       fun e ↦ not_colEmpty_of_colAt_eq_some h0 (e.symm ▸ hB_emp),
       fun e ↦ not_colEmpty_of_colAt_eq_some h21 (e.symm ▸ hB_emp)⟩
    have hneA_mid : (sp.col : ℤ) ≠ (vA.2 : ℤ) ∧ (sp.col : ℤ) + d ≠ (vA.2 : ℤ) := by
      rcases ht with ⟨hA_emp, _⟩ | ⟨isR', hstep, _⟩
      · exact ⟨fun e ↦ not_colEmpty_of_colAt_eq_some h0 (e.symm ▸ hA_emp),
          fun e ↦ not_colEmpty_of_colAt_eq_some h21 (e.symm ▸ hA_emp)⟩
      · have hdir' : stepDir isR' = d ∨ stepDir isR' = -d := by
          cases isR' <;> cases hsr : sp.isRight <;> simp [d, hsr]
        refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
        · rcases hdir' with hd' | hd'
          · exact not_colEmpty_of_colAt_eq_some h21
              (by rwa [show (sp.col : ℤ) + d = (vB.2 : ℤ) by omega])
          · exact not_colEmpty_of_colAt_eq_some hm2
              (by rwa [show (sp.col : ℤ) - d = (vB.2 : ℤ) by omega])
        · rcases hdir' with hd' | hd'
          · exact not_colEmpty_of_colAt_eq_some h02
              (by rwa [show (sp.col : ℤ) + 2 * d = (vB.2 : ℤ) by omega])
          · exact not_colEmpty_of_colAt_eq_some h0
              (by rwa [show (sp.col : ℤ) = (vB.2 : ℤ) by omega])
    have hcol_b : 0 < sp.col ∧ sp.col + 1 < n := by
      cases hsr : sp.isRight <;> simp only [hsr, stepDir_true, stepDir_false] at hb <;> omega
    have hneA_prev : (sp.col : ℤ) - d ≠ (vA.2 : ℤ) := fun e ↦ by
      have hp_ne : (⟨sp.col, by omega⟩ : Fin n) ≠ vA.2 :=
        fun h' ↦ hneA_mid.1 (by simpa using congrArg (fun x : Fin n ↦ (x : ℤ)) h')
      have hprev_eq : (⟨((sp.col : ℤ) - d).toNat, by omega⟩ : Fin n) = vA.2 :=
        Fin.ext (by dsimp; omega)
      rcases hd0 with hd | hd
      · exact hvA_not_doc_other hd (Or.inl (by simpa using hprev_eq)) hp_ne
      · exact hvA_not_doc_other hd (Or.inr (by simpa using hprev_eq)) hp_ne
    have hm1' := hnone_of_ne hneB.1 hneA_prev hm1
    have h1' := hnone_of_ne hneB.2.1 hneA_mid.1 h1
    have h2' := hnone_of_ne hneB.2.1 hneA_mid.1 h2
    have h11' := hnone_of_ne hneB.2.2 hneA_mid.2 h11
    have hns0 : ¬ IsSafeVertex c₂ (flipRow sp.hflip 1, ⟨sp.col, by omega⟩) :=
      not_isSafe_gamma_like (isR := sp.isRight) hcol_b.1 hcol_b.2 h1' (Or.inl h2') hm1' h11'
    exact ⟨hb, a, b, hab, hsome hm2, hm1', hsafe.mono hc₂ hext, hsome h0, hsome h3, h1', h2',
      hnone_of_ne hneB.2.2 hneA_mid.2 h01, h11', hsome h21, hnone_of_ne hneB.2.2 hneA_mid.2 h31,
      hsome h02, hsome h12,
      hd0.imp (fun hd ↦ hdocs₁_clean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns0, hd⟩))
        (fun hd ↦ hdocs₁_clean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns0, hd⟩))⟩
  · left; rw [SpecialConfig.valid_L_iff hk] at hsp ⊢
    rw [SpecialConfig.hitsCase1_L_iff hk] at hnh
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2, hm0, hm2, e, heb, hp1⟩ :=
      hsp
    have hneB_m1 : (sp.col : ℤ) - 1 ≠ (vB.2 : ℤ) := fun eq ↦ hnh (Or.inr (Or.inl eq.symm))
    have hneB_0 : (sp.col : ℤ) ≠ (vB.2 : ℤ) := fun eq ↦ hnh (Or.inl eq.symm)
    have hneB_m2 : (sp.col : ℤ) - 2 ≠ (vB.2 : ℤ) := fun eq ↦
      not_colEmpty_of_colAt_eq_some hm1 (eq.symm ▸ hB_emp)
    have hneA := case3SafeTarget_ne_lambda_cols hB_emp ht h0 hemp hm1
      (not_colEmpty_of_colAt_eq_some hp1) hneB_m1
    have hemp' := hemp_of_ne hneB_m1 hneA.1 hemp
    have hne_0 : ¬ ColEmpty c (⟨sp.col, by omega⟩ : Fin n) :=
      not_colEmpty_of_colAt_eq_some (by simpa using h0)
    have hne_m2 : ¬ ColEmpty c (⟨sp.col - 2, by omega⟩ : Fin n) :=
      not_colEmpty_of_colAt_eq_some (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) =
        (sp.col : ℤ) - 2 by dsimp; omega])
    refine ⟨hb, a, b, hab, hsome h0, hsome h2, hsome h3, hnone_of_ne hneB_0 hneA.2.1 h1, hemp',
      hsome hm1, hsome hm3,
      hnd_of_emp_adj hne_0 (Or.inr ⟨by dsimp; omega, by simpa using hemp'⟩) hd1,
      hnd_of_emp_adj hne_m2 (Or.inl (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega])) hd0,
      hnd_of_emp_adj hne_m2 (Or.inl (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega])) hd2,
      hnone_of_ne hneB_m2 hneA.2.2 hm0, hnone_of_ne hneB_m2 hneA.2.2 hm2, e, heb, hsome hp1⟩
  · left; rw [SpecialConfig.valid_L2_iff hk] at hsp ⊢
    rw [SpecialConfig.hitsCase1_L2_iff hk] at hnh
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2, hne3, hcol2, e, heb,
      hp1⟩ := hsp
    have hneB_m1 : (sp.col : ℤ) - 1 ≠ (vB.2 : ℤ) := fun eq ↦ hnh (Or.inr (Or.inl eq.symm))
    have hneB_0 : (sp.col : ℤ) ≠ (vB.2 : ℤ) := fun eq ↦ hnh (Or.inl eq.symm)
    have hneB_m2 : (sp.col : ℤ) - 2 ≠ (vB.2 : ℤ) := fun eq ↦
      not_colEmpty_of_colAt_eq_some hm1 (eq.symm ▸ hB_emp)
    have hneA := case3SafeTarget_ne_lambda_cols hB_emp ht h0 hemp hm1
      (not_colEmpty_of_colAt_eq_some hp1) hneB_m1
    have hemp' := hemp_of_ne hneB_m1 hneA.1 hemp
    have hne_0 : ¬ ColEmpty c (⟨sp.col, by omega⟩ : Fin n) :=
      not_colEmpty_of_colAt_eq_some (by simpa using h0)
    have hne_m2 : ¬ ColEmpty c (⟨sp.col - 2, by omega⟩ : Fin n) :=
      not_colEmpty_of_colAt_eq_some (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) =
        (sp.col : ℤ) - 2 by dsimp; omega])
    refine ⟨hb, a, b, hab, hsome h0, hsome h2, hsome h3, hnone_of_ne hneB_0 hneA.2.1 h1, hemp',
      hsome hm1, hsome hm3,
      hnd_of_emp_adj hne_0 (Or.inr ⟨by dsimp; omega, by simpa using hemp'⟩) hd1,
      hnd_of_emp_adj hne_m2 (Or.inl (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega])) hd0,
      hnd_of_emp_adj hne_m2 (Or.inl (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega])) hd2,
      hne_col_of_ne hne3,
      hcol2.imp
        (fun ⟨hm0, e', hea, hm2⟩ ↦ ⟨hnone_of_ne hneB_m2 hneA.2.2 hm0, e', hea, hsome hm2⟩)
        (fun ⟨hm2, e', hea, hm0⟩ ↦ ⟨hnone_of_ne hneB_m2 hneA.2.2 hm2, e', hea, hsome hm0⟩),
      e, heb, hsome hp1⟩
  · left; rw [SpecialConfig.valid_LP_iff hk] at hsp ⊢
    rw [SpecialConfig.hitsCase1_LP_iff hk] at hnh
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2, hm0, hm2,
      hp0, hp1, hp2, hp3, hsafe, hdocs1⟩ := hsp
    have hneB_m1 : (sp.col : ℤ) - 1 ≠ (vB.2 : ℤ) := fun eq ↦ hnh (Or.inr (Or.inr (Or.inl eq.symm)))
    have hneB_0 : (sp.col : ℤ) ≠ (vB.2 : ℤ) := fun eq ↦ hnh (Or.inr (Or.inl eq.symm))
    have hneB_p1 : (sp.col : ℤ) + 1 ≠ (vB.2 : ℤ) := fun eq ↦ hnh (Or.inl eq.symm)
    have hneB_m2 : (sp.col : ℤ) - 2 ≠ (vB.2 : ℤ) := fun eq ↦
      not_colEmpty_of_colAt_eq_some hm1 (eq.symm ▸ hB_emp)
    have hneA := case3SafeTarget_ne_lambda_cols hB_emp ht h0 hemp hm1
      (not_colEmpty_of_colAt_eq_some hp3) hneB_m1
    have hneA_p1 : (sp.col : ℤ) + 1 ≠ (vA.2 : ℤ) := by
      rcases ht with ⟨hA_emp, _⟩ | ⟨_, _, hbc⟩
      · exact fun eq ↦ not_colEmpty_of_colAt_eq_some hp3 (eq.symm ▸ hA_emp)
      · exact border_ne_LP_succ hp0 hp1 hp2 hbc
    have hemp' := hemp_of_ne hneB_m1 hneA.1 hemp
    have h1' := hnone_of_ne hneB_0 hneA.2.1 h1
    have hp0' := hnone_of_ne hneB_p1 hneA_p1 hp0
    have hp1' := hnone_of_ne hneB_p1 hneA_p1 hp1
    have hp2' := hnone_of_ne hneB_p1 hneA_p1 hp2
    have hns1 : ¬ IsSafeVertex c₂ (flipRow sp.hflip 1, ⟨sp.col + 1, by omega⟩) :=
      not_isSafeVertex_flip1_of_three_none (by dsimp; omega) (by dsimp; omega)
        (by simpa [Nat.cast_add] using hp1')
        (Or.inr (Or.inr ⟨by simpa [Nat.cast_add] using hp0',
          by simpa [Nat.cast_add] using hp2',
          by rwa [show ((⟨sp.col + 1, by omega⟩ : Fin n) : ℤ) - 1 = (sp.col : ℤ) by dsimp; omega]⟩))
    have hne_0 : ¬ ColEmpty c (⟨sp.col, by omega⟩ : Fin n) :=
      not_colEmpty_of_colAt_eq_some (by simpa using h0)
    have hne_m2 : ¬ ColEmpty c (⟨sp.col - 2, by omega⟩ : Fin n) :=
      not_colEmpty_of_colAt_eq_some (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) =
        (sp.col : ℤ) - 2 by dsimp; omega])
    refine ⟨hb, a, b, hab, hsome h0, hsome h2, hsome h3, h1', hemp', hsome hm1, hsome hm3,
      hnd_of_emp_adj hne_0 (Or.inr ⟨by dsimp; omega, by simpa using hemp'⟩) hd1,
      hnd_of_emp_adj hne_m2 (Or.inl (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega])) hd0,
      hnd_of_emp_adj hne_m2 (Or.inl (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega])) hd2,
      hnone_of_ne hneB_m2 hneA.2.2 hm0, hnone_of_ne hneB_m2 hneA.2.2 hm2,
      hp0', hp1', hp2', hsome hp3, hsafe.mono hc₂ hext,
      hdocs1.imp (fun hd ↦ hdocs₁_clean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns1, hd⟩))
        (fun hd ↦ hdocs₁_clean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns1, hd⟩))⟩
  · left; rw [SpecialConfig.valid_LP2_iff hk] at hsp ⊢
    rw [SpecialConfig.hitsCase1_LP2_iff hk] at hnh
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2, hne3, hcol2,
      hp0, hp1, hp2, hp3, hsafe, hdocs1⟩ := hsp
    have hneB_m1 : (sp.col : ℤ) - 1 ≠ (vB.2 : ℤ) := fun eq ↦ hnh (Or.inr (Or.inr (Or.inl eq.symm)))
    have hneB_0 : (sp.col : ℤ) ≠ (vB.2 : ℤ) := fun eq ↦ hnh (Or.inr (Or.inl eq.symm))
    have hneB_p1 : (sp.col : ℤ) + 1 ≠ (vB.2 : ℤ) := fun eq ↦ hnh (Or.inl eq.symm)
    have hneB_m2 : (sp.col : ℤ) - 2 ≠ (vB.2 : ℤ) := fun eq ↦
      not_colEmpty_of_colAt_eq_some hm1 (eq.symm ▸ hB_emp)
    have hneA := case3SafeTarget_ne_lambda_cols hB_emp ht h0 hemp hm1
      (not_colEmpty_of_colAt_eq_some hp3) hneB_m1
    have hneA_p1 : (sp.col : ℤ) + 1 ≠ (vA.2 : ℤ) := by
      rcases ht with ⟨hA_emp, _⟩ | ⟨_, _, hbc⟩
      · exact fun eq ↦ not_colEmpty_of_colAt_eq_some hp3 (eq.symm ▸ hA_emp)
      · exact border_ne_LP_succ hp0 hp1 hp2 hbc
    have hemp' := hemp_of_ne hneB_m1 hneA.1 hemp
    have h1' := hnone_of_ne hneB_0 hneA.2.1 h1
    have hp0' := hnone_of_ne hneB_p1 hneA_p1 hp0
    have hp1' := hnone_of_ne hneB_p1 hneA_p1 hp1
    have hp2' := hnone_of_ne hneB_p1 hneA_p1 hp2
    have hns1 : ¬ IsSafeVertex c₂ (flipRow sp.hflip 1, ⟨sp.col + 1, by omega⟩) :=
      not_isSafeVertex_flip1_of_three_none (by dsimp; omega) (by dsimp; omega)
        (by simpa [Nat.cast_add] using hp1')
        (Or.inr (Or.inr ⟨by simpa [Nat.cast_add] using hp0',
          by simpa [Nat.cast_add] using hp2',
          by rwa [show ((⟨sp.col + 1, by omega⟩ : Fin n) : ℤ) - 1 = (sp.col : ℤ) by dsimp; omega]⟩))
    have hne_0 : ¬ ColEmpty c (⟨sp.col, by omega⟩ : Fin n) :=
      not_colEmpty_of_colAt_eq_some (by simpa using h0)
    have hne_m2 : ¬ ColEmpty c (⟨sp.col - 2, by omega⟩ : Fin n) :=
      not_colEmpty_of_colAt_eq_some (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) =
        (sp.col : ℤ) - 2 by dsimp; omega])
    refine ⟨hb, a, b, hab, hsome h0, hsome h2, hsome h3, h1', hemp', hsome hm1, hsome hm3,
      hnd_of_emp_adj hne_0 (Or.inr ⟨by dsimp; omega, by simpa using hemp'⟩) hd1,
      hnd_of_emp_adj hne_m2 (Or.inl (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega])) hd0,
      hnd_of_emp_adj hne_m2 (Or.inl (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega])) hd2,
      hne_col_of_ne hne3,
      hcol2.imp
        (fun ⟨hm0, e', hea, hm2⟩ ↦ ⟨hnone_of_ne hneB_m2 hneA.2.2 hm0, e', hea, hsome hm2⟩)
        (fun ⟨hm2, e', hea, hm0⟩ ↦ ⟨hnone_of_ne hneB_m2 hneA.2.2 hm2, e', hea, hsome hm0⟩),
      hp0', hp1', hp2', hsome hp3, hsafe.mono hc₂ hext,
      hdocs1.imp (fun hd ↦ hdocs₁_clean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns1, hd⟩))
        (fun hd ↦ hdocs₁_clean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns1, hd⟩))⟩

end SpecialPreservation

end Papers.arxiv_2412_17668
