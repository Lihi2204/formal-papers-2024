module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Cashman, Steven J. Miller, Jenna
   Shuffleton, Daeyoung Son, "Black Hole Zeckendorf Games", arXiv:2409.10981,
   https://arxiv.org/abs/2409.10981. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10981.F4SingleColumn

/-!
# Section 5.2 (Part 1): Mid-Game Lemmas and Complete Classification of $(3\alpha, 1, c)$

This module formalizes the mid-game structural lemmas and the complete classification of all
$F_4$ Black Hole Zeckendorf setups with middle-column occupancy $b = 1$ (Section 5.2,
Remark 5.6 through Theorem 5.13, Figures 4–5) of Cashman, Miller, Shuffleton, and Son,
*Black Hole Zeckendorf Games* (`arXiv:2409.10981`), proved under standard Lean axioms on
`Papers.arxiv_2409_10981.blackHoleDigraph 4`:

1. **Remark 5.6 pruning helpers**:
   `f4_isPPosition_threeMul_one` (discharging `S₃` moves from `(3α, 1, c)` via Lemma 5.5 and
   unifying the `M` and `A₁` replies into `(3(α - 1), 1, c + 1)`) and
   `f4_isPPosition_of_b_zero_mod3_ne_two`.
2. **Lemma 5.7 and Corollary 5.8**:
   `f4_threeMul_zero_fourMul_isPPosition`, `f4_threeMul_one_fourMul_add_one_isNPosition`, and
   `f4_threeMul_one_fourMul_isNPosition`.
3. **Corollaries 5.9 and 5.10**:
   `f4_cor_nca_gt_c_zero`, `f4_cor_nca_gt_c_one`, `f4_cor_nca_gt_c_two`, `f4_cor_nca_gt_c_three`,
   `f4_threeMul_one_fourMul_add_two_isNPosition_of_le`, and
   `f4_threeMul_one_fourMul_add_three_isNPosition`.
4. **Lemma 5.11 and Corollary 5.12**:
   `f4_lemma_stk0` and `f4_threeMul_one_fourMul_diag_isPPosition` (following Figure 5).
5. **Theorem 5.13 (complete classification of `(3α, 1, 4γ + k₃)` for `k₃ ∈ {0, 1, 2, 3}`)**:
   `f4_bOne_k3_zero_isPPosition`, `f4_bOne_k3_zero_isNPosition`,
   `f4_bOne_k3_zero_isPPosition_iff`, `f4_bOne_k3_one_isPPosition`,
   `f4_bOne_k3_one_isNPosition`, `f4_bOne_k3_one_isPPosition_iff`,
   `f4_bOne_k3_two_isPPosition`, `f4_bOne_k3_two_isNPosition`, `f4_bOne_k3_two_isPPosition_iff`,
   `f4_bOne_k3_three_isPPosition`, `f4_bOne_k3_three_isNPosition`, and
   `f4_bOne_k3_three_isPPosition_iff`.

## Main declarations

* `Papers.arxiv_2409_10981.f4_isPPosition_threeMul_one`,
  `Papers.arxiv_2409_10981.f4_isPPosition_of_b_zero_mod3_ne_two`
* `Papers.arxiv_2409_10981.f4_threeMul_zero_fourMul_isPPosition`
* `Papers.arxiv_2409_10981.f4_threeMul_one_fourMul_add_one_isNPosition`,
  `Papers.arxiv_2409_10981.f4_threeMul_one_fourMul_isNPosition`
* `Papers.arxiv_2409_10981.f4_cor_nca_gt_c_zero`,
  `Papers.arxiv_2409_10981.f4_cor_nca_gt_c_one`,
  `Papers.arxiv_2409_10981.f4_cor_nca_gt_c_two`,
  `Papers.arxiv_2409_10981.f4_cor_nca_gt_c_three`
* `Papers.arxiv_2409_10981.f4_threeMul_one_fourMul_add_two_isNPosition_of_le`,
  `Papers.arxiv_2409_10981.f4_threeMul_one_fourMul_add_three_isNPosition`
* `Papers.arxiv_2409_10981.f4_lemma_stk0`,
  `Papers.arxiv_2409_10981.f4_threeMul_one_fourMul_diag_isPPosition`
* `Papers.arxiv_2409_10981.f4_bOne_k3_zero_isPPosition`,
  `Papers.arxiv_2409_10981.f4_bOne_k3_zero_isNPosition`,
  `Papers.arxiv_2409_10981.f4_bOne_k3_zero_isPPosition_iff`,
  `Papers.arxiv_2409_10981.f4_bOne_k3_one_isPPosition`,
  `Papers.arxiv_2409_10981.f4_bOne_k3_one_isNPosition`,
  `Papers.arxiv_2409_10981.f4_bOne_k3_one_isPPosition_iff`,
  `Papers.arxiv_2409_10981.f4_bOne_k3_two_isPPosition`,
  `Papers.arxiv_2409_10981.f4_bOne_k3_two_isNPosition`,
  `Papers.arxiv_2409_10981.f4_bOne_k3_two_isPPosition_iff`,
  `Papers.arxiv_2409_10981.f4_bOne_k3_three_isPPosition`,
  `Papers.arxiv_2409_10981.f4_bOne_k3_three_isNPosition`,
  `Papers.arxiv_2409_10981.f4_bOne_k3_three_isPPosition_iff`

## Source correspondence

* `BlackHoleZeck8.27.25.tex`:
  * Remark 5.6 (lines 542–544) — `f4_isPPosition_threeMul_one`,
    `f4_isPPosition_of_b_zero_mod3_ne_two`
  * Lemma 5.7 (`\label{lemma:(3,0,4)}`, Figure 4 `\label{fig:(3,0,4)}`, lines 546–599) —
    `f4_threeMul_zero_fourMul_isPPosition`
  * Corollary 5.8 (`\label{cor:nck0}`, lines 600–624) —
    `f4_threeMul_one_fourMul_add_one_isNPosition`, `f4_threeMul_one_fourMul_isNPosition`
  * Corollary 5.9 (`\label{cor: nca>c}`, lines 625–669) — `f4_cor_nca_gt_c_zero`,
    `f4_cor_nca_gt_c_one`, `f4_cor_nca_gt_c_two`, `f4_cor_nca_gt_c_three`
  * Corollary 5.10 (`\label{cor: nca>c+2}`, lines 670–677) —
    `f4_threeMul_one_fourMul_add_two_isNPosition_of_le`,
    `f4_threeMul_one_fourMul_add_three_isNPosition`
  * Lemma 5.11 (`\label{lemma:stk0}`, Figure 5 `\label{fig:(3a,1,4a)}`, lines 679–807) &
    Corollary 5.12 (`\label{cor:nc010}`, lines 809–814) — `f4_lemma_stk0`,
    `f4_threeMul_one_fourMul_diag_isPPosition`
  * Theorem 5.13 (`\label{thm:wink1=0}`, lines 817–983) — `f4_bOne_k3_zero_*`, `f4_bOne_k3_one_*`,
    `f4_bOne_k3_two_*`, `f4_bOne_k3_three_*`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_10981

/-! ### Remark 5.6 pruning helpers for `(3α, 1, c)` and `(a, 0, c)` -/

/-- For an $F_4$ board `![3 * α, 1, c]`, any `S₃` move yields `![3 * α + 1, 1, c - 2]` (an
N-position since `3 ∤ 3 * α + 1`), and when `1 ≤ α` both `M` and `A₁` have legal replies to
`![3 * (α - 1), 1, c + 1]`; hence checking `![3 * (α - 1), 1, c + 1]` (when `1 ≤ α`) and the
`A₂` option `![3 * α, 0, c - 1]` (when `1 ≤ c`) suffices to prove a P-position. -/
theorem f4_isPPosition_threeMul_one {α c : ℕ}
    (hMA1 : 1 ≤ α → (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * (α - 1), 1, c + 1])
    (hA2 : 1 ≤ c → (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 0, c - 1]) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![3 * α, 1, c] := by
  refine f4_isPPosition_of_all_adj (fun ha ↦ ?_) (fun ha _ ↦ ?_) (fun _ hc ↦ hA2 hc)
    (fun hb ↦ by omega) (fun _ ↦ f4_bOne_mod3_ne_zero_isNPosition (by omega))
  · refine f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega)) ?_
    simpa [show 3 * α - 2 - 1 = 3 * (α - 1) by omega] using hMA1 (by omega)
  · refine f4_isNPosition_of_move (f4Move_M (by omega)) ?_
    simpa [show 3 * α - 1 - 2 = 3 * (α - 1) by omega] using hMA1 (by omega)

/-- For an $F_4$ board `![a, 0, c]` with `a % 3 ≠ 2`, any `M` move leaves `(a - 2) % 3 ≠ 0`
(an N-position), so checking only `S₃` suffices to establish a P-position. -/
theorem f4_isPPosition_of_b_zero_mod3_ne_two {a c : ℕ} (ha : a % 3 ≠ 2)
    (hS3 : 2 ≤ c → (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![a + 1, 0, c - 2]) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![a, 0, c] :=
  f4_isPPosition_of_b_zero (fun _ ↦ f4_bOne_mod3_ne_zero_isNPosition (by omega)) hS3

/-! ### Lemma 5.7 and Corollary 5.8 -/

/-- Center branch induction for `![a', 0, 4 * m + 1]` given P-positions at `![3 * β, 0, 4 * d]`
for all `d ≤ M` and `d ≤ β`. -/
private lemma f4_center_branch_isPPosition {M : ℕ}
    (hIH : ∀ d ≤ M, ∀ β, d ≤ β →
      (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![3 * β, 0, 4 * d]) :
    ∀ m ≤ M, ∀ a', 3 * m + 2 ≤ a' →
      (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
        ![a', 0, 4 * m + 1] := by
  intro m
  induction m with
  | zero =>
    intro _ a' _
    exact f4_a_zero_one_isPPosition a'
  | succ m' ih =>
    intro hm a' ha'
    refine f4_isPPosition_of_b_zero (fun _ ↦ ?_) (fun _ ↦ ?_)
    · by_cases hmod : (a' - 2) % 3 = 0
      · have heq : a' - 2 = 3 * ((a' - 2) / 3) := by omega
        rw [heq]
        exact f4_isNPosition_of_move (f4Move_A2 (by omega) (by omega))
          (hIH (m' + 1) hm ((a' - 2) / 3) (by omega))
      · exact f4_bOne_mod3_ne_zero_isNPosition hmod
    · rw [show 4 * (m' + 1) + 1 - 2 = 4 * m' + 3 by omega]
      refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
      rw [show a' + 1 + 1 = a' + 2 by omega, show 4 * m' + 3 - 2 = 4 * m' + 1 by omega]
      exact ih (by omega) (a' + 2) (by omega)

/-- For all `α, γ : ℕ` with `γ ≤ α`, the setup `![3 * α, 0, 4 * γ]` is a P-position in the
$F_4$ Black Hole Zeckendorf game. -/
theorem f4_threeMul_zero_fourMul_isPPosition {α γ : ℕ} (h : γ ≤ α) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 0, 4 * γ] := by
  induction γ using Nat.strongRecOn generalizing α with
  | ind γ ih =>
    match γ with
    | 0 => exact f4_allInFirst_isPPosition_of_ne_two (by omega)
    | g + 1 =>
      have hIH : ∀ d ≤ g, ∀ β, d ≤ β →
          (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
            ![3 * β, 0, 4 * d] :=
        fun d hd β hβ ↦ ih d (by omega) hβ
      refine f4_isPPosition_of_b_zero_mod3_ne_two (by omega) (fun _ ↦ ?_)
      rw [show 4 * (g + 1) - 2 = 4 * g + 2 by omega]
      refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
      rw [show 3 * α + 1 + 1 = 3 * α + 2 by omega, show 4 * g + 2 - 2 = 4 * g by omega]
      refine f4_isPPosition_of_b_zero (fun _ ↦ ?_) (fun hg ↦ ?_)
      · rw [show 3 * α + 2 - 2 = 3 * α by omega]
        exact f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega))
          (f4_center_branch_isPPosition hIH g le_rfl (3 * α - 1) (by omega))
      · refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
        rw [show 3 * α + 2 + 1 + 1 = 3 * α + 4 by omega,
          show 4 * g - 2 - 2 = 4 * (g - 1) by omega]
        by_cases hg1 : g = 1
        · subst hg1
          exact f4_allInFirst_isPPosition_of_ne_two (by omega)
        · refine f4_isPPosition_of_b_zero_mod3_ne_two (by omega) (fun _ ↦ ?_)
          refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
          rw [show 3 * α + 4 + 1 + 1 = 3 * (α + 2) by omega,
            show 4 * (g - 1) - 2 - 2 = 4 * (g - 2) by omega]
          exact ih (g - 2) (by omega) (by omega)

/-- For all `α, γ : ℕ` with `γ ≤ α`, the setup `![3 * α, 1, 4 * γ + 1]` is an N-position via
`A₂ → ![3 * α, 0, 4 * γ]`. -/
theorem f4_threeMul_one_fourMul_add_one_isNPosition {α γ : ℕ} (h : γ ≤ α) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 1, 4 * γ + 1] :=
  f4_isNPosition_of_move (f4Move_A2 (by omega) (by omega))
    (f4_threeMul_zero_fourMul_isPPosition h)

/-- For all `α, γ : ℕ` with `γ + 1 ≤ α`, the setup `![3 * α, 1, 4 * γ]` is an N-position. -/
theorem f4_threeMul_one_fourMul_isNPosition {α γ : ℕ} (h : γ + 1 ≤ α) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 1, 4 * γ] := by
  rcases Nat.eq_zero_or_pos γ with rfl | hγ
  · exact f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega))
      (f4_a_zero_one_isPPosition (3 * α - 1))
  · rw [Digraph.isNPosition_iff_not_isPPosition]
    intro hP
    have hall := Digraph.isPPosition_iff_forall_isNPosition.mp hP
    have hA2_N := hall ![3 * α, 0, 4 * γ - 1] (f4Move_A2 (by omega) (by omega))
    have hA1_N := hall ![3 * α - 1, 0, 4 * γ + 1] (f4Move_A1 (by omega) (by omega))
    obtain ⟨s', hs'move, hs'P⟩ := Digraph.isNPosition_iff.mp hA1_N
    rw [blackHoleDigraph_adj, blackHoleMove_four_iff] at hs'move
    rcases hs'move with ⟨_, rfl⟩ | ⟨_, hb, -⟩ | ⟨hb, _, -⟩ | ⟨hb, -⟩ | ⟨_, rfl⟩
    · rw [show 3 * α - 1 - 2 = 3 * (α - 1) by omega] at hs'P
      exact Digraph.isNPosition_iff_not_isPPosition.mp
        (f4_threeMul_one_fourMul_add_one_isNPosition (by omega)) hs'P
    · omega
    · omega
    · omega
    · rw [show 3 * α - 1 + 1 = 3 * α by omega, show 4 * γ + 1 - 2 = 4 * γ - 1 by omega] at hs'P
      exact Digraph.isNPosition_iff_not_isPPosition.mp hA2_N hs'P

/-! ### Corollaries 5.9 and 5.10 -/

/-- For all `α, γ, k₁ : ℕ` with `k₁ ≤ 2` and `γ + 1 ≤ α`, the setup `![3 * α + k₁, 0, 4 * γ]`
is a P-position. -/
theorem f4_cor_nca_gt_c_zero {α γ k₁ : ℕ} (hk₁ : k₁ ≤ 2) (h : γ + 1 ≤ α) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α + k₁, 0, 4 * γ] := by
  induction γ generalizing α k₁ with
  | zero => exact f4_allInFirst_isPPosition_of_ne_two (by omega)
  | succ g ih =>
    refine f4_isPPosition_of_b_zero (fun _ ↦ ?_) (fun _ ↦ ?_)
    · have hk : k₁ = 0 ∨ k₁ = 1 ∨ k₁ = 2 := by omega
      rcases hk with rfl | rfl | rfl
      · exact f4_bOne_mod3_ne_zero_isNPosition (by omega)
      · exact f4_bOne_mod3_ne_zero_isNPosition (by omega)
      · rw [show 3 * α + 2 - 2 = 3 * α by omega]
        exact f4_threeMul_one_fourMul_isNPosition h
    · rw [show 4 * (g + 1) - 2 = 4 * g + 2 by omega]
      refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
      rw [show 4 * g + 2 - 2 = 4 * g by omega]
      have hk : k₁ = 0 ∨ k₁ = 1 ∨ k₁ = 2 := by omega
      rcases hk with rfl | rfl | rfl
      · simpa [Nat.add_assoc] using ih (α := α) (k₁ := 2) (by omega) (by omega)
      · rw [show 3 * α + 1 + 1 + 1 = 3 * (α + 1) + 0 by omega]
        exact ih (α := α + 1) (k₁ := 0) (by omega) (by omega)
      · rw [show 3 * α + 2 + 1 + 1 = 3 * (α + 1) + 1 by omega]
        exact ih (α := α + 1) (k₁ := 1) (by omega) (by omega)

/-- For all `α, γ, k₁ : ℕ` with `k₁ ≤ 2` and `γ ≤ α`, the setup `![3 * α + k₁, 0, 4 * γ + 1]`
is a P-position. -/
theorem f4_cor_nca_gt_c_one {α γ k₁ : ℕ} (hk₁ : k₁ ≤ 2) (h : γ ≤ α) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α + k₁, 0, 4 * γ + 1] := by
  induction γ generalizing α k₁ with
  | zero => exact f4_a_zero_one_isPPosition (3 * α + k₁)
  | succ g ih =>
    refine f4_isPPosition_of_b_zero (fun _ ↦ ?_) (fun _ ↦ ?_)
    · have hk : k₁ = 0 ∨ k₁ = 1 ∨ k₁ = 2 := by omega
      rcases hk with rfl | rfl | rfl
      · exact f4_bOne_mod3_ne_zero_isNPosition (by omega)
      · exact f4_bOne_mod3_ne_zero_isNPosition (by omega)
      · rw [show 3 * α + 2 - 2 = 3 * α by omega]
        exact f4_threeMul_one_fourMul_add_one_isNPosition h
    · rw [show 4 * (g + 1) + 1 - 2 = 4 * g + 3 by omega]
      refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
      rw [show 4 * g + 3 - 2 = 4 * g + 1 by omega]
      have hk : k₁ = 0 ∨ k₁ = 1 ∨ k₁ = 2 := by omega
      rcases hk with rfl | rfl | rfl
      · simpa [Nat.add_assoc] using ih (α := α) (k₁ := 2) (by omega) (by omega)
      · rw [show 3 * α + 1 + 1 + 1 = 3 * (α + 1) + 0 by omega]
        exact ih (α := α + 1) (k₁ := 0) (by omega) (by omega)
      · rw [show 3 * α + 2 + 1 + 1 = 3 * (α + 1) + 1 by omega]
        exact ih (α := α + 1) (k₁ := 1) (by omega) (by omega)

/-- For all `α, γ, k₁ : ℕ` with `k₁ ≤ 2` and `γ + 1 ≤ α`, the setup
`![3 * α + k₁, 0, 4 * γ + 2]` is an N-position via `S₃ → ![3 * α + k₁ + 1, 0, 4 * γ]`. -/
theorem f4_cor_nca_gt_c_two {α γ k₁ : ℕ} (hk₁ : k₁ ≤ 2) (h : γ + 1 ≤ α) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α + k₁, 0, 4 * γ + 2] := by
  refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
  rw [show 4 * γ + 2 - 2 = 4 * γ by omega]
  have hk : k₁ = 0 ∨ k₁ = 1 ∨ k₁ = 2 := by omega
  rcases hk with rfl | rfl | rfl
  · exact f4_cor_nca_gt_c_zero (α := α) (k₁ := 1) (by omega) h
  · exact f4_cor_nca_gt_c_zero (α := α) (k₁ := 2) (by omega) h
  · rw [show 3 * α + 2 + 1 = 3 * (α + 1) + 0 by omega]
    exact f4_cor_nca_gt_c_zero (α := α + 1) (k₁ := 0) (by omega) (by omega)

/-- For all `α, γ, k₁ : ℕ` with `k₁ ≤ 2` and `γ ≤ α`, the setup
`![3 * α + k₁, 0, 4 * γ + 3]` is an N-position via `S₃ → ![3 * α + k₁ + 1, 0, 4 * γ + 1]`. -/
theorem f4_cor_nca_gt_c_three {α γ k₁ : ℕ} (hk₁ : k₁ ≤ 2) (h : γ ≤ α) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α + k₁, 0, 4 * γ + 3] := by
  refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
  rw [show 4 * γ + 3 - 2 = 4 * γ + 1 by omega]
  have hk : k₁ = 0 ∨ k₁ = 1 ∨ k₁ = 2 := by omega
  rcases hk with rfl | rfl | rfl
  · exact f4_cor_nca_gt_c_one (α := α) (k₁ := 1) (by omega) h
  · exact f4_cor_nca_gt_c_one (α := α) (k₁ := 2) (by omega) h
  · rw [show 3 * α + 2 + 1 = 3 * (α + 1) + 0 by omega]
    exact f4_cor_nca_gt_c_one (α := α + 1) (k₁ := 0) (by omega) (by omega)

/-- For all `α, γ : ℕ` with `γ ≤ α`, the setup `![3 * α, 1, 4 * γ + 2]` is an N-position via
`A₂ → ![3 * α, 0, 4 * γ + 1]`. -/
theorem f4_threeMul_one_fourMul_add_two_isNPosition_of_le {α γ : ℕ} (h : γ ≤ α) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 1, 4 * γ + 2] :=
  f4_isNPosition_of_move (f4Move_A2 (by omega) (by omega))
    (f4_cor_nca_gt_c_one (α := α) (k₁ := 0) (by omega) h)

/-- For all `α, γ : ℕ` with `γ + 3 ≤ α`, the setup `![3 * α, 1, 4 * γ + 3]` is an N-position via
`A₁ → ![3 * (α - 1) + 2, 0, 4 * (γ + 1)]`. -/
theorem f4_threeMul_one_fourMul_add_three_isNPosition {α γ : ℕ} (h : γ + 3 ≤ α) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 1, 4 * γ + 3] := by
  refine f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega)) ?_
  rw [show 3 * α - 1 = 3 * (α - 1) + 2 by omega, show 4 * γ + 3 + 1 = 4 * (γ + 1) by omega]
  exact f4_cor_nca_gt_c_zero (α := α - 1) (γ := γ + 1) (k₁ := 2) (by omega) (by omega)

/-! ### Lemma 5.11 and Corollary 5.12: `![3 * α, 1, 4 * γ + k₃]` and `![3 * α, 1, 4 * α]` -/

/-- Diagonal game tree for `![3 * β, 1, 4 * β]` up to `β ≤ α`, given the `α' + 2 ≤ γ'` P-positions
for strictly smaller sums `γ' + α' < 2 * α + 2`. -/
private lemma f4_threeMul_one_fourMul_diag_of_ih {α : ℕ}
    (hIH : ∀ {β' g' k₃' : ℕ}, g' + β' < 2 * α + 2 → k₃' ≤ 3 → β' + 2 ≤ g' →
      (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
        ![3 * β', 1, 4 * g' + k₃']) :
    ∀ β ≤ α, (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * β, 1, 4 * β] := by
  intro β
  induction β with
  | zero => intro _; exact f4_zero_one_zero_isPPosition
  | succ b ih =>
    intro hb
    match b with
    | 0 =>
      refine f4_isPPosition_threeMul_one (fun _ ↦ ?_) (fun _ ↦ ?_)
      · exact f4_zero_one_c_isPPosition (by omega) (by omega) (by omega)
      · exact f4_isNPosition_of_move (f4Move_S3 (by omega)) (f4_a_zero_one_isPPosition 4)
    | m + 1 =>
      refine f4_isPPosition_threeMul_one (fun _ ↦ ?_) (fun _ ↦ ?_)
      · rw [show m + 1 + 1 - 1 = m + 1 by omega]
        refine f4_isPPosition_threeMul_one (fun _ ↦ ?_) (fun _ ↦ ?_)
        · rw [show m + 1 - 1 = m by omega,
            show 4 * (m + 1 + 1) + 1 + 1 = 4 * (m + 2) + 2 by omega]
          exact hIH (β' := m) (g' := m + 2) (k₃' := 2) (by omega) (by omega) (by omega)
        · rw [show 4 * (m + 1 + 1) + 1 - 1 = 4 * (m + 2) by omega]
          refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
          rw [show 4 * (m + 2) - 2 = 4 * (m + 1) + 2 by omega]
          refine f4_isPPosition_of_b_zero_mod3_ne_two (by omega) (fun _ ↦ ?_)
          rw [show 3 * (m + 1) + 1 + 1 = 3 * (m + 1) + 2 by omega,
            show 4 * (m + 1) + 2 - 2 = 4 * (m + 1) by omega]
          refine f4_isNPosition_of_move (f4Move_M (by omega)) ?_
          rw [show 3 * (m + 1) + 2 - 2 = 3 * (m + 1) by omega]
          exact ih (by omega)
      · rw [show 4 * (m + 1 + 1) - 1 = 4 * (m + 1) + 3 by omega]
        refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
        rw [show 4 * (m + 1) + 3 - 2 = 4 * (m + 1) + 1 by omega]
        exact f4_cor_nca_gt_c_one (α := m + 2) (γ := m + 1) (k₁ := 1) (by omega) (by omega)

/-- Combined strong induction on `N = γ + α` and inner induction on `α` establishing
`![3 * α, 1, 4 * γ + k₃]` as a P-position whenever `k₃ ≤ 3` and `α + 2 ≤ γ`. -/
private lemma f4_lemma_stk0_aux :
    ∀ (N α γ k₃ : ℕ), γ + α = N → k₃ ≤ 3 → α + 2 ≤ γ →
      (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
        ![3 * α, 1, 4 * γ + k₃] := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ihN =>
    intro α
    induction α with
    | zero =>
      intro γ k₃ _ _ hle
      exact f4_zero_one_c_isPPosition (by omega) (by omega) (by omega)
    | succ a iha =>
      intro γ k₃ hsum hk₃ hle
      refine f4_isPPosition_threeMul_one (fun _ ↦ ?_) (fun _ ↦ ?_)
      · rw [show a + 1 - 1 = a by omega]
        by_cases hk3 : k₃ = 3
        · subst hk3
          rw [show 4 * γ + 3 + 1 = 4 * (γ + 1) + 0 by omega]
          exact iha (γ + 1) 0 (by omega) (by omega) (by omega)
        · exact ihN (γ + a) (by omega) a γ (k₃ + 1) rfl (by omega) (by omega)
      · refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
        refine f4_isPPosition_of_b_zero_mod3_ne_two (by omega) (fun _ ↦ ?_)
        rw [show 3 * (a + 1) + 1 + 1 = 3 * (a + 1) + 2 by omega]
        have hk : k₃ = 0 ∨ k₃ = 1 ∨ k₃ = 2 ∨ k₃ = 3 := by omega
        rcases hk with rfl | rfl | rfl | rfl
        · by_cases hgap : a + 5 ≤ γ
          · refine f4_isNPosition_of_move (f4Move_M (by omega)) ?_
            rw [show 3 * (a + 1) + 2 - 2 = 3 * (a + 1) by omega,
              show 4 * γ + 0 - 1 - 2 - 2 = 4 * (γ - 2) + 3 by omega]
            exact ihN (γ - 2 + (a + 1)) (by omega) (a + 1) (γ - 2) 3 rfl (by omega) (by omega)
          · refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
            rw [show 3 * (a + 1) + 2 + 1 = 3 * (a + 2) + 0 by omega,
              show 4 * γ + 0 - 1 - 2 - 2 - 2 = 4 * (γ - 2) + 1 by omega]
            exact f4_cor_nca_gt_c_one (α := a + 2) (γ := γ - 2) (k₁ := 0) (by omega) (by omega)
        · refine f4_isNPosition_of_move (f4Move_M (by omega)) ?_
          rw [show 3 * (a + 1) + 2 - 2 = 3 * (a + 1) by omega,
            show 4 * γ + 1 - 1 - 2 - 2 = 4 * (γ - 1) + 0 by omega]
          by_cases hgap : a + 4 ≤ γ
          · exact ihN (γ - 1 + (a + 1)) (by omega) (a + 1) (γ - 1) 0 rfl (by omega) (by omega)
          · have hγeq : γ - 1 = a + 2 := by omega
            rw [hγeq, add_zero]
            refine f4_isPPosition_threeMul_one (fun _ ↦ ?_) (fun _ ↦ ?_)
            · rw [show a + 1 - 1 = a by omega]
              exact ihN (a + 2 + a) (by omega) a (a + 2) 1 rfl (by omega) (by omega)
            · rw [show 4 * (a + 2) - 1 = 4 * (a + 1) + 3 by omega]
              refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
              rw [show 4 * (a + 1) + 3 - 2 = 4 * (a + 1) + 1 by omega]
              exact f4_cor_nca_gt_c_one (α := a + 1) (γ := a + 1) (k₁ := 1) (by omega) le_rfl
        · refine f4_isNPosition_of_move (f4Move_M (by omega)) ?_
          rw [show 3 * (a + 1) + 2 - 2 = 3 * (a + 1) by omega,
            show 4 * γ + 2 - 1 - 2 - 2 = 4 * (γ - 1) + 1 by omega]
          by_cases hgap : a + 4 ≤ γ
          · exact ihN (γ - 1 + (a + 1)) (by omega) (a + 1) (γ - 1) 1 rfl (by omega) (by omega)
          · have hγeq : γ - 1 = a + 2 := by omega
            rw [hγeq]
            refine f4_isPPosition_threeMul_one (fun _ ↦ ?_) (fun _ ↦ ?_)
            · rw [show a + 1 - 1 = a by omega]
              exact ihN (a + 2 + a) (by omega) a (a + 2) 2 rfl (by omega) (by omega)
            · rw [show 4 * (a + 2) + 1 - 1 = 4 * (a + 2) by omega]
              refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
              rw [show 4 * (a + 2) - 2 = 4 * (a + 1) + 2 by omega]
              refine f4_isPPosition_of_b_zero_mod3_ne_two (by omega) (fun _ ↦ ?_)
              rw [show 3 * (a + 1) + 1 + 1 = 3 * (a + 1) + 2 by omega,
                show 4 * (a + 1) + 2 - 2 = 4 * (a + 1) by omega]
              refine f4_isNPosition_of_move (f4Move_M (by omega)) ?_
              rw [show 3 * (a + 1) + 2 - 2 = 3 * (a + 1) by omega]
              exact f4_threeMul_one_fourMul_diag_of_ih (α := a + 1)
                (fun hlt hk₃' hle' ↦ ihN _ (by omega) _ _ _ rfl hk₃' hle') (a + 1) le_rfl
        · by_cases hgap : a + 4 ≤ γ
          · refine f4_isNPosition_of_move (f4Move_M (by omega)) ?_
            rw [show 3 * (a + 1) + 2 - 2 = 3 * (a + 1) by omega,
              show 4 * γ + 3 - 1 - 2 - 2 = 4 * (γ - 1) + 2 by omega]
            exact ihN (γ - 1 + (a + 1)) (by omega) (a + 1) (γ - 1) 2 rfl (by omega) (by omega)
          · refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
            rw [show 3 * (a + 1) + 2 + 1 = 3 * (a + 2) by omega,
              show 4 * γ + 3 - 1 - 2 - 2 - 2 = 4 * (a + 2) by omega]
            exact f4_threeMul_zero_fourMul_isPPosition le_rfl

/-- For all `α, γ, k₃ : ℕ` with `k₃ ≤ 3` and `α + 2 ≤ γ`, the setup `![3 * α, 1, 4 * γ + k₃]`
is a P-position in the $F_4$ Black Hole Zeckendorf game. -/
theorem f4_lemma_stk0 {α γ k₃ : ℕ} (hk₃ : k₃ ≤ 3) (h : α + 2 ≤ γ) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 1, 4 * γ + k₃] :=
  f4_lemma_stk0_aux (γ + α) α γ k₃ rfl hk₃ h

/-- For every `α : ℕ`, the diagonal setup `![3 * α, 1, 4 * α]` is a P-position in the $F_4$
Black Hole Zeckendorf game. -/
theorem f4_threeMul_one_fourMul_diag_isPPosition (α : ℕ) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![3 * α, 1, 4 * α] :=
  f4_threeMul_one_fourMul_diag_of_ih (fun _ hk₃ hle ↦ f4_lemma_stk0 hk₃ hle) α le_rfl

/-! ### Theorem 5.13: Complete classification of `(3α, 1, 4γ + k₃)` for `k₃ ∈ {0, 1, 2, 3}` -/

/-- For all `α, γ : ℕ` with `α ≤ γ`, the setup `![3 * α, 1, 4 * γ]` is a P-position. -/
theorem f4_bOne_k3_zero_isPPosition {α γ : ℕ} (h : α ≤ γ) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 1, 4 * γ] := by
  by_cases hdiag : γ = α
  · subst hdiag
    exact f4_threeMul_one_fourMul_diag_isPPosition _
  · by_cases hgap : α + 2 ≤ γ
    · simpa using f4_lemma_stk0 (α := α) (γ := γ) (k₃ := 0) (by omega) hgap
    · have hγ : γ = α + 1 := by omega
      subst hγ
      refine f4_isPPosition_threeMul_one (fun hα ↦ ?_) (fun _ ↦ ?_)
      · exact f4_lemma_stk0 (α := α - 1) (γ := α + 1) (k₃ := 1) (by omega) (by omega)
      · rw [show 4 * (α + 1) - 1 = 4 * α + 3 by omega]
        refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
        rw [show 4 * α + 3 - 2 = 4 * α + 1 by omega]
        exact f4_cor_nca_gt_c_one (α := α) (γ := α) (k₁ := 1) (by omega) le_rfl

/-- For all `α, γ : ℕ` with `γ + 1 ≤ α`, the setup `![3 * α, 1, 4 * γ]` is an N-position. -/
theorem f4_bOne_k3_zero_isNPosition {α γ : ℕ} (h : γ + 1 ≤ α) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![3 * α, 1, 4 * γ] :=
  f4_threeMul_one_fourMul_isNPosition h

/-- Complete P-position characterization for `![3 * α, 1, 4 * γ]`: it is a P-position if and
only if `α ≤ γ`. -/
theorem f4_bOne_k3_zero_isPPosition_iff (α γ : ℕ) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![3 * α, 1, 4 * γ] ↔
      α ≤ γ := by
  refine ⟨fun hP ↦ ?_, f4_bOne_k3_zero_isPPosition⟩
  by_contra hlt
  exact Digraph.isNPosition_iff_not_isPPosition.mp (f4_bOne_k3_zero_isNPosition (by omega)) hP

/-- For all `α, γ : ℕ` with `α + 1 ≤ γ`, the setup `![3 * α, 1, 4 * γ + 1]` is a P-position. -/
theorem f4_bOne_k3_one_isPPosition {α γ : ℕ} (h : α + 1 ≤ γ) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 1, 4 * γ + 1] := by
  by_cases hgap : α + 2 ≤ γ
  · exact f4_lemma_stk0 (α := α) (γ := γ) (k₃ := 1) (by omega) hgap
  · have hγ : γ = α + 1 := by omega
    subst hγ
    refine f4_isPPosition_threeMul_one (fun hα ↦ ?_) (fun _ ↦ ?_)
    · exact f4_lemma_stk0 (α := α - 1) (γ := α + 1) (k₃ := 2) (by omega) (by omega)
    · rw [show 4 * (α + 1) + 1 - 1 = 4 * (α + 1) by omega]
      refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
      rw [show 4 * (α + 1) - 2 = 4 * α + 2 by omega]
      refine f4_isPPosition_of_b_zero_mod3_ne_two (by omega) (fun _ ↦ ?_)
      rw [show 3 * α + 1 + 1 = 3 * α + 2 by omega, show 4 * α + 2 - 2 = 4 * α by omega]
      refine f4_isNPosition_of_move (f4Move_M (by omega)) ?_
      rw [show 3 * α + 2 - 2 = 3 * α by omega]
      exact f4_threeMul_one_fourMul_diag_isPPosition α

/-- For all `α, γ : ℕ` with `γ ≤ α`, the setup `![3 * α, 1, 4 * γ + 1]` is an N-position. -/
theorem f4_bOne_k3_one_isNPosition {α γ : ℕ} (h : γ ≤ α) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 1, 4 * γ + 1] :=
  f4_threeMul_one_fourMul_add_one_isNPosition h

/-- Complete P-position characterization for `![3 * α, 1, 4 * γ + 1]`: it is a P-position if
and only if `α + 1 ≤ γ`. -/
theorem f4_bOne_k3_one_isPPosition_iff (α γ : ℕ) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 1, 4 * γ + 1] ↔ α + 1 ≤ γ := by
  refine ⟨fun hP ↦ ?_, f4_bOne_k3_one_isPPosition⟩
  by_contra hlt
  exact Digraph.isNPosition_iff_not_isPPosition.mp (f4_bOne_k3_one_isNPosition (by omega)) hP

/-- For all `α, γ : ℕ` with `α + 2 ≤ γ`, the setup `![3 * α, 1, 4 * γ + 2]` is a P-position. -/
theorem f4_bOne_k3_two_isPPosition {α γ : ℕ} (h : α + 2 ≤ γ) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 1, 4 * γ + 2] :=
  f4_lemma_stk0 (α := α) (γ := γ) (k₃ := 2) (by omega) h

/-- For all `α, γ : ℕ` with `γ ≤ α + 1`, the setup `![3 * α, 1, 4 * γ + 2]` is an N-position. -/
theorem f4_bOne_k3_two_isNPosition {α γ : ℕ} (h : γ ≤ α + 1) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 1, 4 * γ + 2] := by
  by_cases hle : γ ≤ α
  · exact f4_threeMul_one_fourMul_add_two_isNPosition_of_le hle
  · have hγ : γ = α + 1 := by omega
    subst hγ
    refine f4_isNPosition_of_move (f4Move_A2 (by omega) (by omega)) ?_
    rw [show 4 * (α + 1) + 2 - 1 = 4 * (α + 1) + 1 by omega]
    refine f4_isPPosition_of_b_zero_mod3_ne_two (by omega) (fun _ ↦ ?_)
    rw [show 4 * (α + 1) + 1 - 2 = 4 * α + 3 by omega]
    refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
    rw [show 3 * α + 1 + 1 = 3 * α + 2 by omega, show 4 * α + 3 - 2 = 4 * α + 1 by omega]
    exact f4_cor_nca_gt_c_one (α := α) (γ := α) (k₁ := 2) (by omega) le_rfl

/-- Complete P-position characterization for `![3 * α, 1, 4 * γ + 2]`: it is a P-position if
and only if `α + 2 ≤ γ`. -/
theorem f4_bOne_k3_two_isPPosition_iff (α γ : ℕ) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 1, 4 * γ + 2] ↔ α + 2 ≤ γ := by
  refine ⟨fun hP ↦ ?_, f4_bOne_k3_two_isPPosition⟩
  by_contra hlt
  exact Digraph.isNPosition_iff_not_isPPosition.mp (f4_bOne_k3_two_isNPosition (by omega)) hP

/-- For all `α, γ : ℕ` with `α ≤ γ + 2`, the setup `![3 * α, 1, 4 * γ + 3]` is a P-position. -/
theorem f4_bOne_k3_three_isPPosition {α γ : ℕ} (h : α ≤ γ + 2) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 1, 4 * γ + 3] := by
  rcases Nat.eq_zero_or_pos α with rfl | hα
  · exact f4_zero_one_c_isPPosition (by omega) (by omega) (by omega)
  · by_cases hgap : α + 2 ≤ γ
    · exact f4_lemma_stk0 (α := α) (γ := γ) (k₃ := 3) (by omega) hgap
    · refine f4_isPPosition_threeMul_one (fun _ ↦ ?_) (fun _ ↦ ?_)
      · rw [show 4 * γ + 3 + 1 = 4 * (γ + 1) by omega]
        exact f4_bOne_k3_zero_isPPosition (by omega)
      · rw [show 4 * γ + 3 - 1 = 4 * γ + 2 by omega]
        refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
        rw [show 4 * γ + 2 - 2 = 4 * γ by omega]
        by_cases hle : γ + 1 ≤ α
        · exact f4_cor_nca_gt_c_zero (α := α) (γ := γ) (k₁ := 1) (by omega) hle
        · refine f4_isPPosition_of_b_zero_mod3_ne_two (by omega) (fun _ ↦ ?_)
          refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
          rw [show 3 * α + 1 + 1 + 1 = 3 * (α + 1) + 0 by omega,
            show 4 * γ - 2 - 2 = 4 * (γ - 1) by omega]
          exact f4_cor_nca_gt_c_zero (α := α + 1) (γ := γ - 1) (k₁ := 0) (by omega) (by omega)

/-- For all `α, γ : ℕ` with `γ + 3 ≤ α`, the setup `![3 * α, 1, 4 * γ + 3]` is an N-position. -/
theorem f4_bOne_k3_three_isNPosition {α γ : ℕ} (h : γ + 3 ≤ α) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 1, 4 * γ + 3] :=
  f4_threeMul_one_fourMul_add_three_isNPosition h

/-- Complete P-position characterization for `![3 * α, 1, 4 * γ + 3]`: it is a P-position if
and only if `α ≤ γ + 2`. -/
theorem f4_bOne_k3_three_isPPosition_iff (α γ : ℕ) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 1, 4 * γ + 3] ↔ α ≤ γ + 2 := by
  refine ⟨fun hP ↦ ?_, f4_bOne_k3_three_isPPosition⟩
  by_contra hlt
  exact Digraph.isNPosition_iff_not_isPPosition.mp (f4_bOne_k3_three_isNPosition (by omega)) hP

end Papers.arxiv_2409_10981
