module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, Joseph Cooper, Kareem Jaber,
   Raul Marquez, Steven J. Miller, "Variants of Conway Checkers and k-nacci Jumping",
   arXiv:2408.08856, https://arxiv.org/abs/2408.08856. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2408_08856.Defs
public import Papers.arxiv_2408_08856.Knacci
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# One-Dimensional $k$-nacci Jumping and Lower Bounds

This module formalizes the one-dimensional constructive lower bounds and $k$-nacci jumping
machinery from Section 4 of Bruda, Cooper, Jaber, Marquez, and Miller, *Variants of Conway
Checkers and $k$-nacci Jumping* (`arXiv:2408.08856`), working under standard Lean axioms:

* `MoveOnSegment` and `ReachableOnSegment`: one-dimensional moves localized to a finite integer
  segment $[a, b] \subseteq \mathbb{Z}$, together with `repeat_upward_jump_on_segment`.
* `knacciJumpTarget`, `knacci_jumping_from_base`, and `knacci_jumping`: Equation (4.2) and Lemma
  4.1, $k$-nacci jumping in $\mathbb{Z}$.
* `sum_knacciJumpTarget_mul_knacci`: Lemma 4.2, the convolution identity
  $\sum_{j=1}^k S_{k-j}(n) F_k(k - j + i) = F_k(n + i + k - 1)$.
* `exists_segment_prepare_one_dim`: unified finite-segment preparation lemma turning an eventually
  non-positive recurrence for required checker additions into a finite sequence of upward moves on
  a bounded segment $[-L, 0]$.
* `exists_segment_reach_row_of_pow_lt`, `exists_segment_reach_one_dim`,
  `rowAttainable_one_dim_lower`, `rowAttainable_one_dim_two_lower`, and `rowAttainable_one_one_dim`:
  lower bounds of Theorem 4.3 and Section 4.2 Equation (4.8).
* `exists_segment_add_row_one` and `exists_reachable_row_one_floor`: the constructive lower bound
  of Lemma 4.4, adding $\lfloor m / (\phi_k - 1) \rfloor$ checkers
  to row $1$ using only a finite segment of the column.
-/

public section

namespace Papers.arxiv_2408_08856

open Finset Filter Topology

/-! ### 1. Localized One-Dimensional Moves on a Finite Segment -/

/-- A single legal $k$-jumping move on $\mathbb{Z}$ whose entire $(k+1)$-square footprint
$x, x + v, \dots, x + k v$ lies in the closed integer segment $[\mathrm{lo}, \mathrm{hi}]$. -/
def MoveOnSegment (k : ℕ) (lo hi : ℤ) (B B' : Board 1) : Prop :=
  2 ≤ k ∧ ∃ (x v : Fin 1 → ℤ), IsAxialUnitVec v ∧
    (∀ j ≤ k, lo ≤ (x + (j : ℤ) • v) 0 ∧ (x + (j : ℤ) • v) 0 ≤ hi) ∧
    (∀ j < k, 1 ≤ B (x + (j : ℤ) • v)) ∧
    B' = moveBoard k B x v

theorem moveOnSegment_def (k : ℕ) (lo hi : ℤ) (B B' : Board 1) :
    MoveOnSegment k lo hi B B' =
      (2 ≤ k ∧ ∃ (x v : Fin 1 → ℤ), IsAxialUnitVec v ∧
        (∀ j ≤ k, lo ≤ (x + (j : ℤ) • v) 0 ∧ (x + (j : ℤ) • v) 0 ≤ hi) ∧
        (∀ j < k, 1 ≤ B (x + (j : ℤ) • v)) ∧
        B' = moveBoard k B x v) := by
  rfl

/-- `ReachableOnSegment k lo hi B₀ B` holds if boardstate $B$ can be reached from $B_0$ in
finitely many $k$-jumping moves confined to the integer segment $[\mathrm{lo}, \mathrm{hi}]$. -/
def ReachableOnSegment (k : ℕ) (lo hi : ℤ) (B₀ B : Board 1) : Prop :=
  Relation.ReflTransGen (MoveOnSegment k lo hi) B₀ B

theorem reachableOnSegment_def (k : ℕ) (lo hi : ℤ) (B₀ B : Board 1) :
    ReachableOnSegment k lo hi B₀ B =
      Relation.ReflTransGen (MoveOnSegment k lo hi) B₀ B := by
  rfl

@[simp]
theorem reachableOnSegment_refl (k : ℕ) (lo hi : ℤ) (B : Board 1) :
    ReachableOnSegment k lo hi B B :=
  Relation.ReflTransGen.refl

theorem ReachableOnSegment.trans {k : ℕ} {lo hi : ℤ} {B₀ B₁ B₂ : Board 1}
    (h1 : ReachableOnSegment k lo hi B₀ B₁) (h2 : ReachableOnSegment k lo hi B₁ B₂) :
    ReachableOnSegment k lo hi B₀ B₂ :=
  Relation.ReflTransGen.trans h1 h2

theorem MoveOnSegment.reachableOnSegment {k : ℕ} {lo hi : ℤ} {B B' : Board 1}
    (h : MoveOnSegment k lo hi B B') : ReachableOnSegment k lo hi B B' :=
  Relation.ReflTransGen.single h

theorem ReachableOnSegment.reachable {k : ℕ} {lo hi : ℤ} {B₀ B : Board 1}
    (h : ReachableOnSegment k lo hi B₀ B) : Reachable k B₀ B := by
  induction h with
  | refl => exact reachable_refl k _
  | tail _ hstep ih =>
    rcases hstep with ⟨hk, x, v, hv, _, hB, rfl⟩
    exact ih.trans (Move.reachable ((move_iff k _ _).mpr ⟨hk, x, v, hv, hB, rfl⟩))

theorem ReachableOnSegment.mono {k : ℕ} {lo hi lo' hi' : ℤ} {B₀ B : Board 1}
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') (h : ReachableOnSegment k lo hi B₀ B) :
    ReachableOnSegment k lo' hi' B₀ B := by
  induction h with
  | refl => exact reachableOnSegment_refl k lo' hi' _
  | tail _ hstep ih =>
    rcases hstep with ⟨hk, x, v, hv, hseg, hB, rfl⟩
    refine ih.trans (MoveOnSegment.reachableOnSegment ⟨hk, x, v, hv, fun j hj => ?_, hB, rfl⟩)
    obtain ⟨h1, h2⟩ := hseg j hj
    exact ⟨le_trans hlo h1, le_trans h2 hhi⟩

theorem ReachableOnSegment.eq_outside {k : ℕ} {lo hi : ℤ} {B₀ B : Board 1}
    (h : ReachableOnSegment k lo hi B₀ B) {z : ℤ} (hz : z < lo ∨ hi < z) :
    B (fun _ => z) = B₀ (fun _ => z) := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨_, x, v, _, hseg, _, rfl⟩
    rw [moveBoard_other, ih]
    intro j hj hEq
    have h0 := congr_fun hEq 0
    obtain ⟨h1, h2⟩ := hseg j hj
    omega

private lemma isAxialUnitVec_one_up : IsAxialUnitVec (fun _ : Fin 1 => (1 : ℤ)) := by
  rw [isAxialUnitVec_iff]
  refine ⟨0, 1, Or.inl rfl, ?_⟩
  ext i
  rw [Fin.eq_zero i]
  simp

private lemma one_dim_add_zsmul_up (a b : ℤ) :
    (fun _ : Fin 1 => a) + b • (fun _ : Fin 1 => (1 : ℤ)) = fun _ => a + b := by
  ext i
  simp

/-- Performing $c$ upward $k$-jumps landing at row $r$ from rows $r - k, \dots, r - 1$ within a
segment $[\mathrm{lo}, \mathrm{hi}]$ adds $c$ checkers to row $r$, subtracts $c$ checkers from
each of rows $r - 1, \dots, r - k$, and leaves all other rows unchanged. -/
theorem repeat_upward_jump_on_segment {k : ℕ} (hk : 2 ≤ k) {lo hi : ℤ} (r : ℤ) (c : ℕ)
    (B₀ : Board 1) (hlo : lo ≤ r - (k : ℤ)) (hhi : r ≤ hi)
    (hB : ∀ j ∈ Finset.Icc 1 k, c ≤ B₀ (fun _ => r - (j : ℤ))) :
    ∃ B : Board 1, ReachableOnSegment k lo hi B₀ B ∧
      B (fun _ => r) = B₀ (fun _ => r) + c ∧
      (∀ j ∈ Finset.Icc 1 k, B (fun _ => r - (j : ℤ)) = B₀ (fun _ => r - (j : ℤ)) - c) ∧
      (∀ z : ℤ, z ≠ r → (∀ j ∈ Finset.Icc 1 k, z ≠ r - (j : ℤ)) →
        B (fun _ => z) = B₀ (fun _ => z)) := by
  induction c with
  | zero =>
    exact ⟨B₀, reachableOnSegment_refl k lo hi B₀, by simp, fun _ _ => by simp,
      fun _ _ _ => rfl⟩
  | succ c ih =>
    obtain ⟨B₁, hreach1, hland1, hstep1, hother1⟩ :=
      ih fun j hj => le_trans (Nat.le_succ c) (hB j hj)
    let x : Fin 1 → ℤ := fun _ => r - (k : ℤ)
    let v : Fin 1 → ℤ := fun _ => (1 : ℤ)
    have hv : IsAxialUnitVec v := isAxialUnitVec_one_up
    have hstep_pos : ∀ j < k, 1 ≤ B₁ (x + (j : ℤ) • v) := by
      intro j hj
      have hEq : x + (j : ℤ) • v = fun _ => r - ((k - j : ℕ) : ℤ) := by
        dsimp only [x, v]
        rw [one_dim_add_zsmul_up]
        ext i; omega
      rw [hEq]
      have hmem : k - j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [hstep1 (k - j) hmem]
      have hbc := hB (k - j) hmem
      omega
    have hseg : ∀ j ≤ k, lo ≤ (x + (j : ℤ) • v) 0 ∧ (x + (j : ℤ) • v) 0 ≤ hi := by
      intro j hj
      dsimp only [x, v]
      rw [one_dim_add_zsmul_up]
      dsimp only
      omega
    have hmove : MoveOnSegment k lo hi B₁ (moveBoard k B₁ x v) :=
      ⟨hk, x, v, hv, hseg, hstep_pos, rfl⟩
    refine ⟨moveBoard k B₁ x v, hreach1.trans hmove.reachableOnSegment, ?_, ?_, ?_⟩
    · have hxland : (fun _ : Fin 1 => r) = x + (k : ℤ) • v := by
        dsimp only [x, v]
        rw [one_dim_add_zsmul_up]
        ext i; omega
      rw [hxland, moveBoard_land, ← hxland, hland1]
      omega
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hxstep : (fun _ : Fin 1 => r - (j : ℤ)) = x + ((k - j : ℕ) : ℤ) • v := by
        dsimp only [x, v]
        rw [one_dim_add_zsmul_up]
        ext i; omega
      rw [hxstep, moveBoard_step B₁ hv (by omega), ← hxstep, hstep1 j hj]
      omega
    · intro z hzr hzother
      rw [moveBoard_other, hother1 z hzr hzother]
      intro j hj hEq
      have h0 := congr_fun hEq 0
      dsimp only [x, v] at h0
      rw [one_dim_add_zsmul_up] at h0
      dsimp only at h0
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact hzr (by omega)
      · exact hzother (k - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)

/-! ### 2. Section 4.1: $k$-nacci Jumping (`knacciJumpTarget` and Lemma 4.1) -/

/-- **Equation (4.2)**: The $k$-nacci jumping target counts
$S_i(n) := \sum_{j=0}^{i} F_k(n + k - 2 - j)$. -/
def knacciJumpTarget (k i n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (i + 1), knacci k (n + k - 2 - j)

theorem knacciJumpTarget_def (k i n : ℕ) :
    knacciJumpTarget k i n = ∑ j ∈ Finset.range (i + 1), knacci k (n + k - 2 - j) := by
  rfl

@[simp]
theorem knacciJumpTarget_zero (k n : ℕ) :
    knacciJumpTarget k 0 n = knacci k (n + k - 2) := by
  simp [knacciJumpTarget]

theorem knacciJumpTarget_sub_one {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    knacciJumpTarget k (k - 1) n = knacci k (n + k - 1) := by
  rw [knacciJumpTarget_def, Nat.sub_add_cancel (by omega)]
  have hEq : n + k - 1 = (n - 1) + k := by omega
  rw [hEq, knacci_add hk (n - 1), ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < k := Finset.mem_range.mp hj
  congr 1
  omega

theorem knacciJumpTarget_mono {k n i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    knacciJumpTarget k i₁ n ≤ knacciJumpTarget k i₂ n := by
  rw [knacciJumpTarget_def, knacciJumpTarget_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

private lemma knacciJumpTarget_succ_succ (k i n : ℕ) (hk : 2 ≤ k) :
    knacciJumpTarget k (i + 1) (n + 1) =
      knacciJumpTarget k i n + knacci k (n + k - 1) := by
  rw [knacciJumpTarget_def, Finset.sum_range_succ', knacciJumpTarget_def]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    omega
  · congr 1
    omega

/-- Localized $k$-nacci jumping from an arbitrary base row $r$: if rows $r - i$ for
$i = 0, \dots, k - 1$ hold at least $S_{k - 1 - i}(n)$ checkers, then a checker can reach row
$r + n$ using only moves in the segment $[r - (k - 1), r + n]$. -/
theorem knacci_jumping_from_base {k : ℕ} (hk : 2 ≤ k) (r : ℤ) {n : ℕ} (hn : 1 ≤ n)
    (B₀ : Board 1)
    (hB : ∀ i < k, knacciJumpTarget k (k - 1 - i) n ≤ B₀ (fun _ => r - (i : ℤ))) :
    ∃ B : Board 1,
      ReachableOnSegment k (r - ((k - 1 : ℕ) : ℤ)) (r + (n : ℤ)) B₀ B ∧
      1 ≤ B (fun _ => r + (n : ℤ)) := by
  induction n generalizing r B₀ with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · have hB1 : ∀ j ∈ Finset.Icc 1 k, 1 ≤ B₀ (fun _ => (r + 1) - (j : ℤ)) := by
        intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have hEq : (r + 1) - (j : ℤ) = r - ((j - 1 : ℕ) : ℤ) := by omega
        rw [hEq]
        have hle := hB (j - 1) (by omega)
        have h0 : knacciJumpTarget k 0 1 = 1 := by
          rw [knacciJumpTarget_zero, show 1 + k - 2 = k - 1 by omega, knacci_sub_one]
        have h1 : 1 ≤ knacciJumpTarget k (k - 1 - (j - 1)) 1 :=
          calc
            1 = knacciJumpTarget k 0 1 := h0.symm
            _ ≤ knacciJumpTarget k (k - 1 - (j - 1)) 1 := knacciJumpTarget_mono (Nat.zero_le _)
        exact le_trans h1 hle
      obtain ⟨B₁, hreach1, hland1, _, _⟩ :=
        repeat_upward_jump_on_segment hk (r + 1) 1 B₀ (lo := r - ((k - 1 : ℕ) : ℤ))
          (hi := r + (1 : ℤ)) (by omega) (by omega) hB1
      have hrow : r + ((0 + 1 : ℕ) : ℤ) = r + 1 := by omega
      rw [hrow]
      exact ⟨B₁, hreach1, by omega⟩
    · set c : ℕ := knacci k (m + 1 + k - 1)
      have hBc : ∀ j ∈ Finset.Icc 1 k, c ≤ B₀ (fun _ => (r + 1) - (j : ℤ)) := by
        intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have hEq : (r + 1) - (j : ℤ) = r - ((j - 1 : ℕ) : ℤ) := by omega
        rw [hEq]
        have h0 : c = knacciJumpTarget k 0 (m + 1 + 1) := by
          dsimp only [c]
          rw [knacciJumpTarget_zero]
          congr 1
          omega
        rw [h0]
        exact le_trans (knacciJumpTarget_mono (Nat.zero_le _)) (hB (j - 1) (by omega))
      obtain ⟨B₁, hreach1, hland1, hstep1, _⟩ :=
        repeat_upward_jump_on_segment hk (r + 1) c B₀ (lo := r - ((k - 1 : ℕ) : ℤ))
          (hi := r + 1) (by omega) le_rfl hBc
      have hB₁ : ∀ i < k, knacciJumpTarget k (k - 1 - i) (m + 1) ≤
          B₁ (fun _ => (r + 1) - (i : ℤ)) := by
        intro i hi
        rcases i with _ | i
        · simp only [Nat.sub_zero, Nat.cast_zero, sub_zero]
          rw [knacciJumpTarget_sub_one hk (by omega), hland1]
          exact Nat.le_add_left _ _
        · have hmem : i + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [hstep1 (i + 1) hmem]
          have hEq : (r + 1) - ((i + 1 : ℕ) : ℤ) = r - (i : ℤ) := by omega
          rw [hEq]
          have hprev := hB i (by omega)
          have hidx : k - 1 - i = (k - 1 - (i + 1)) + 1 := by omega
          rw [hidx, knacciJumpTarget_succ_succ k (k - 1 - (i + 1)) (m + 1) hk] at hprev
          omega
      obtain ⟨B₂, hreach2, hgoal2⟩ := ih (r + 1) (by omega) B₁ hB₁
      have h1' : ReachableOnSegment k (r - ((k - 1 : ℕ) : ℤ)) (r + ((m + 2 : ℕ) : ℤ)) B₀ B₁ :=
        hreach1.mono le_rfl (by omega)
      have h2' : ReachableOnSegment k (r - ((k - 1 : ℕ) : ℤ)) (r + ((m + 2 : ℕ) : ℤ)) B₁ B₂ :=
        hreach2.mono (by omega) (by omega)
      have hrow : (r + 1) + ((m + 1 : ℕ) : ℤ) = r + ((m + 2 : ℕ) : ℤ) := by omega
      rw [hrow] at hgoal2
      exact ⟨B₂, h1'.trans h2', hgoal2⟩

/-- **Lemma 4.1**: If row $-i$ contains at least $S_{k - 1 - i}(n)$
checkers for each $i = 0, \dots, k - 1$, then it is possible to reach row $n$ in finitely many
moves. -/
theorem knacci_jumping {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) (B₀ : Board 1)
    (hB : ∀ i < k, knacciJumpTarget k (k - 1 - i) n ≤ B₀ (fun _ => -(i : ℤ))) :
    ∃ B : Board 1, Reachable k B₀ B ∧ 1 ≤ B (fun _ => (n : ℤ)) := by
  have hB' : ∀ i < k, knacciJumpTarget k (k - 1 - i) n ≤ B₀ (fun _ => 0 - (i : ℤ)) := by
    intro i hi
    simpa using hB i hi
  obtain ⟨B, hreach, hgoal⟩ := knacci_jumping_from_base hk 0 hn B₀ hB'
  exact ⟨B, hreach.reachable, by simpa using hgoal⟩

/-! ### 3. Lemma 4.2: The $S$-Identity -/

private lemma sum_range_knacciJumpTarget_mul_knacci {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    ∀ n : ℕ, 1 ≤ n →
      ∑ ℓ ∈ Finset.range k, knacciJumpTarget k ℓ n * knacci k (ℓ + i) =
        knacci k (n + i + k - 1) := by
  induction i with
  | zero =>
    intro n hn
    simp only [add_zero]
    rw [Finset.sum_eq_single (k - 1)]
    · rw [knacci_sub_one, mul_one, knacciJumpTarget_sub_one hk hn]
    · intro ℓ hℓ hne
      have hℓ' : ℓ < k := Finset.mem_range.mp hℓ
      rw [knacci_of_lt (by omega), mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  | succ i ih =>
    intro n hn
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    have hstep :
        ∑ ℓ ∈ Finset.range (t + 1),
          knacciJumpTarget (t + 1) ℓ n * knacci (t + 1) (ℓ + (i + 1)) =
        ∑ ℓ ∈ Finset.range (t + 1),
          knacciJumpTarget (t + 1) ℓ (n + 1) * knacci (t + 1) (ℓ + i) := by
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ']
      have hlast : knacci (t + 1) (t + (i + 1)) =
          knacci (t + 1) i + ∑ ℓ ∈ Finset.range t, knacci (t + 1) (ℓ + (i + 1)) := by
        rw [show t + (i + 1) = i + (t + 1) by omega, knacci_add hk i, Finset.sum_range_succ',
          add_zero, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun ℓ _ => by congr 1; omega
      rw [hlast, mul_add, Finset.mul_sum, ← add_assoc, add_right_comm, ← Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [← add_mul]
        have hS : knacciJumpTarget (t + 1) ℓ n + knacciJumpTarget (t + 1) t n =
            knacciJumpTarget (t + 1) (ℓ + 1) (n + 1) := by
          rw [knacciJumpTarget_succ_succ (t + 1) ℓ n hk]
          have hsub := knacciJumpTarget_sub_one (k := t + 1) hk hn
          simp only [Nat.add_sub_cancel] at hsub
          rw [hsub]
        rw [hS]
        congr 2
        omega
      · rw [zero_add, knacciJumpTarget_zero]
        have hsub := knacciJumpTarget_sub_one (k := t + 1) hk hn
        simp only [Nat.add_sub_cancel] at hsub
        rw [hsub]
        congr 2
        omega
    rw [hstep, ih (n + 1) (by omega)]
    congr 1
    omega

/-- **Lemma 4.2**: For all $k \ge 2$, $n \ge 1$, and $i \in \mathbb{N}$,
$\sum_{j=1}^{k} S_{k-j}(n) F_k(k - j + i) = F_k(n + i + k - 1)$. -/
theorem sum_knacciJumpTarget_mul_knacci {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, knacciJumpTarget k (k - j) n * knacci k (k - j + i) =
      knacci k (n + i + k - 1) := by
  rw [← sum_range_knacciJumpTarget_mul_knacci hk i n hn]
  refine Finset.sum_bij (fun j _ => k - j)
    (fun j hj => by
      have hj' := Finset.mem_Icc.mp hj
      exact Finset.mem_range.mpr (by omega))
    (fun j₁ hj₁ j₂ hj₂ h => by
      have h1 := Finset.mem_Icc.mp hj₁
      have h2 := Finset.mem_Icc.mp hj₂
      omega)
    (fun ℓ hℓ => ⟨k - ℓ, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hℓ; omega),
      by have := Finset.mem_range.mp hℓ; omega⟩)
    (fun _ _ => rfl)

/-! ### 4. Unified 1D Finite-Segment Preparation Lemma -/

private def prepJumps (k m : ℕ) (t : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then t 0 - m
  else (t i + ∑ j ∈ Finset.range (min k i), prepJumps k m t (i - 1 - j)) - m
termination_by i
decreasing_by
  omega

private lemma prepJumps_eq (k m : ℕ) (t : ℕ → ℕ) (i : ℕ) :
    prepJumps k m t i =
      (t i + ∑ s ∈ Finset.Ico (i - k) i, prepJumps k m t s) - m := by
  conv_lhs => rw [prepJumps]
  rcases i with _ | i
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    congr 2
    refine Finset.sum_bij (fun j _ => i - j)
      (fun j hj => by
        have hj' := Finset.mem_range.mp hj
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun j₁ hj₁ j₂ hj₂ h => by
        have h1 := Finset.mem_range.mp hj₁
        have h2 := Finset.mem_range.mp hj₂
        omega)
      (fun s hs => ⟨i - s, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hs; omega),
        by have := Finset.mem_Ico.mp hs; omega⟩)
      (fun _ _ => rfl)

private lemma prepJumps_absorption {k m : ℕ} (hk : 2 ≤ k) {t : ℕ → ℕ} (ht : Antitone t)
    {i₀ : ℕ} (h0 : prepJumps k m t i₀ = 0) :
    ∀ j ≥ i₀, prepJumps k m t j = 0 := by
  intro j hj
  obtain ⟨r, rfl⟩ : ∃ r, j = i₀ + r := ⟨j - i₀, by omega⟩
  clear hj
  induction r with
  | zero => simpa using h0
  | succ r ih =>
    set u := i₀ + r
    have hsucc : i₀ + (r + 1) = u + 1 := by omega
    rw [hsucc]
    have hu : prepJumps k m t u = 0 := ih
    rw [prepJumps_eq] at hu ⊢
    have hle_m : t u + ∑ s ∈ Finset.Ico (u - k) u, prepJumps k m t s ≤ m := by omega
    have hsplit : Finset.Ico (u + 1 - k) (u + 1) =
        insert u (Finset.Ico (u + 1 - k) u) := by
      ext s
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : u ∉ Finset.Ico (u + 1 - k) u := by
      simp only [Finset.mem_Ico]
      omega
    have hsum_eq : ∑ s ∈ Finset.Ico (u + 1 - k) (u + 1), prepJumps k m t s =
        prepJumps k m t u + ∑ s ∈ Finset.Ico (u + 1 - k) u, prepJumps k m t s := by
      rw [hsplit, Finset.sum_insert hnotmem]
    have hsub : Finset.Ico (u + 1 - k) u ⊆ Finset.Ico (u - k) u := by
      intro s hs
      simp only [Finset.mem_Ico] at hs ⊢
      omega
    have hsum_le : ∑ s ∈ Finset.Ico (u + 1 - k) u, prepJumps k m t s ≤
        ∑ s ∈ Finset.Ico (u - k) u, prepJumps k m t s :=
      Finset.sum_le_sum_of_subset hsub
    have ht_le : t (u + 1) ≤ t u := ht (Nat.le_succ u)
    rw [hsum_eq, ih, zero_add]
    omega

private lemma prepJumps_eventually_zero {k m : ℕ} (hk : 2 ≤ k) {t : ℕ → ℕ} (ht : Antitone t)
    {d : ℕ → ℤ}
    (hd_rec : ∀ i : ℕ, d i = (t i : ℤ) - (m : ℤ) + ∑ s ∈ Finset.Ico (i - k) i, d s)
    (hd_ev : ∃ N₀ : ℕ, ∀ i ≥ N₀, d i ≤ 0) :
    ∃ N : ℕ, ∀ j ≥ N, prepJumps k m t j = 0 := by
  by_contra hno
  push Not at hno
  have hpos : ∀ i : ℕ, 0 < prepJumps k m t i := by
    intro i
    by_contra hle
    have h0 : prepJumps k m t i = 0 := by omega
    obtain ⟨j, hj, hne⟩ := hno i
    exact hne (prepJumps_absorption hk ht h0 j hj)
  have heq : ∀ i : ℕ, (prepJumps k m t i : ℤ) = d i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have hqi := prepJumps_eq k m t i
      have hpi := hpos i
      have hge : m ≤ t i + ∑ s ∈ Finset.Ico (i - k) i, prepJumps k m t s := by omega
      rw [hqi, Nat.cast_sub hge, hd_rec i]
      push_cast
      have hsum : ∑ s ∈ Finset.Ico (i - k) i, (prepJumps k m t s : ℤ) =
          ∑ s ∈ Finset.Ico (i - k) i, d s := by
        refine Finset.sum_congr rfl fun s hs => ?_
        exact ih s (Finset.mem_Ico.mp hs).2
      rw [hsum]
      ring
  obtain ⟨N₀, hN₀⟩ := hd_ev
  have h1 := hN₀ N₀ le_rfl
  have h2 := heq N₀
  have h3 := hpos N₀
  omega

private lemma prepJumps_execute {k m : ℕ} (hk : 2 ≤ k) {t : ℕ → ℕ} {N : ℕ}
    (hzero : ∀ j ≥ N, prepJumps k m t j = 0)
    (B₀ : Board 1)
    (hB₀ : ∀ z : ℤ, -((N + k : ℕ) : ℤ) ≤ z → z ≤ 0 → m ≤ B₀ (fun _ => z)) :
    ∀ a ≤ N, ∃ B : Board 1,
      ReachableOnSegment k (-((N + k : ℕ) : ℤ)) 0 B₀ B ∧
      (∀ j < a, B (fun _ => -(j : ℤ)) = B₀ (fun _ => -(j : ℤ))) ∧
      (∀ j : ℕ, a ≤ j → j ≤ N + k →
        B (fun _ => -(j : ℤ)) +
          ∑ s ∈ Finset.Ico (max a (j - k)) j, prepJumps k m t s =
          B₀ (fun _ => -(j : ℤ)) + prepJumps k m t j) := by
  intro a ha
  obtain ⟨r, hr⟩ : ∃ r, a = N - r := ⟨N - a, by omega⟩
  subst hr
  induction r with
  | zero =>
    simp only [Nat.sub_zero]
    refine ⟨B₀, reachableOnSegment_refl k _ 0 B₀, fun _ _ => rfl, fun j hj _ => ?_⟩
    have hqj : prepJumps k m t j = 0 := hzero j hj
    have hsum : ∑ s ∈ Finset.Ico (max N (j - k)) j, prepJumps k m t s = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      have hs' := Finset.mem_Ico.mp hs
      exact hzero s (le_trans (le_max_left _ _) hs'.1)
    rw [hqj, hsum]
  | succ r ih =>
    by_cases hrN : N ≤ r
    · have heq1 : N - (r + 1) = N - r := by omega
      rw [heq1]
      exact ih (by omega)
    · set b := N - (r + 1)
      have hb_lt : b < N := by omega
      have hb_succ : N - r = b + 1 := by omega
      obtain ⟨B, hreach, hlt, hge⟩ := ih (by omega)
      rw [hb_succ] at hlt hge
      have havail : ∀ d ∈ Finset.Icc 1 k,
          prepJumps k m t b ≤ B (fun _ => -(b : ℤ) - (d : ℤ)) := by
        intro d hd
        have hd' := Finset.mem_Icc.mp hd
        have hEq : -(b : ℤ) - (d : ℤ) = -((b + d : ℕ) : ℤ) := by omega
        rw [hEq]
        have hinv := hge (b + d) (by omega) (by omega)
        have hmax : max (b + 1) (b + d - k) = b + 1 := by omega
        rw [hmax] at hinv
        have hq := prepJumps_eq k m t (b + d)
        have hm_le : m ≤ B₀ (fun _ => -((b + d : ℕ) : ℤ)) := hB₀ _ (by omega) (by omega)
        have hsub : insert b (Finset.Ico (b + 1) (b + d)) ⊆
            Finset.Ico (b + d - k) (b + d) := by
          intro s hs
          simp only [Finset.mem_insert, Finset.mem_Ico] at hs ⊢
          omega
        have hnotmem : b ∉ Finset.Ico (b + 1) (b + d) := by
          simp only [Finset.mem_Ico]
          omega
        have hsum_le : prepJumps k m t b +
            ∑ s ∈ Finset.Ico (b + 1) (b + d), prepJumps k m t s ≤
            ∑ s ∈ Finset.Ico (b + d - k) (b + d), prepJumps k m t s := by
          rw [← Finset.sum_insert hnotmem]
          exact Finset.sum_le_sum_of_subset hsub
        omega
      obtain ⟨B', hstep, hland', hdec', hother'⟩ :=
        repeat_upward_jump_on_segment hk (-(b : ℤ)) (prepJumps k m t b) B
          (lo := -((N + k : ℕ) : ℤ)) (hi := 0) (by omega) (by omega) havail
      refine ⟨B', hreach.trans hstep, ?_, ?_⟩
      · intro j hj
        rw [hother' (-(j : ℤ)) (by omega) (fun d hd => by
          have := Finset.mem_Icc.mp hd; omega), hlt j (by omega)]
      · intro j hbj hjN
        rcases eq_or_lt_of_le hbj with rfl | hgt
        · rw [hland', hlt b (by omega)]
          have hmax : max b (b - k) = b := by omega
          rw [hmax, Finset.Ico_self, Finset.sum_empty, add_zero]
        · by_cases hjk : j ≤ b + k
          · have hdmem : j - b ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hEq : -(j : ℤ) = -(b : ℤ) - ((j - b : ℕ) : ℤ) := by omega
            have hinv := hge j (by omega) hjN
            have hmax1 : max (b + 1) (j - k) = b + 1 := by omega
            have hmax2 : max b (j - k) = b := by omega
            rw [hmax1] at hinv
            rw [hmax2, hEq, hdec' (j - b) hdmem, ← hEq]
            have hsplit : Finset.Ico b j = insert b (Finset.Ico (b + 1) j) := by
              ext s
              simp only [Finset.mem_Ico, Finset.mem_insert]
              omega
            have hnotmem : b ∉ Finset.Ico (b + 1) j := by
              simp only [Finset.mem_Ico]
              omega
            rw [hsplit, Finset.sum_insert hnotmem]
            have hleB : prepJumps k m t b ≤ B (fun _ => -(j : ℤ)) := by
              rw [hEq]
              exact havail (j - b) hdmem
            omega
          · have hinv := hge j (by omega) hjN
            have hmax1 : max (b + 1) (j - k) = j - k := by omega
            have hmax2 : max b (j - k) = j - k := by omega
            rw [hmax1] at hinv
            rw [hmax2, hother' (-(j : ℤ)) (by omega) (fun d hd => by
              have := Finset.mem_Icc.mp hd; omega)]
            exact hinv

/-- **Unified 1D Finite-Segment Preparation Lemma**: Given an antitone target sequence
$t : \mathbb{N} \to \mathbb{N}$ whose linear deficiency recurrence
$d_i = t_i - m + \sum_{s = i - k}^{i - 1} d_s$ is eventually non-positive, there is a finite
depth $L \in \mathbb{N}$ such that from any boardstate with at least $m$ checkers on every square
of $[-L, 0]$, one can reach a boardstate with at least $t_i$ checkers on row $-i$ for all
$0 \le i < k$, using only moves inside $[-L, 0]$. -/
theorem exists_segment_prepare_one_dim {k m : ℕ} (hk : 2 ≤ k) {t : ℕ → ℕ} (ht : Antitone t)
    {d : ℕ → ℤ}
    (hd_rec : ∀ i : ℕ, d i = (t i : ℤ) - (m : ℤ) + ∑ s ∈ Finset.Ico (i - k) i, d s)
    (hd_ev : ∃ N₀ : ℕ, ∀ i ≥ N₀, d i ≤ 0) :
    ∃ L : ℕ, ∀ B₀ : Board 1,
      (∀ z : ℤ, -(L : ℤ) ≤ z → z ≤ 0 → m ≤ B₀ (fun _ => z)) →
      ∃ B : Board 1, ReachableOnSegment k (-(L : ℤ)) 0 B₀ B ∧
        ∀ i < k, t i ≤ B (fun _ => -(i : ℤ)) := by
  obtain ⟨N, hzero⟩ := prepJumps_eventually_zero hk ht hd_rec hd_ev
  refine ⟨N + k, fun B₀ hB₀ => ?_⟩
  obtain ⟨B, hreach, _, hge⟩ := prepJumps_execute hk hzero B₀ hB₀ 0 (Nat.zero_le N)
  refine ⟨B, hreach, fun i hi => ?_⟩
  have hinv := hge i (Nat.zero_le i) (by omega)
  simp only [Nat.zero_max] at hinv
  have hq := prepJumps_eq k m t i
  have hm_le : m ≤ B₀ (fun _ => -(i : ℤ)) := hB₀ (-(i : ℤ)) (by omega) (by omega)
  omega

/-! ### 5. Theorem 4.3 Lower Bounds & Finite-Segment Reachability -/

private lemma sum_range_eq_sum_Ico_add (f : ℕ → ℕ) (r k : ℕ) :
    ∑ j ∈ Finset.range k, f (r + j) = ∑ s ∈ Finset.Ico r (r + k), f s :=
  Finset.sum_bij (fun j _ => r + j)
    (fun j hj => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
    (fun _ _ _ _ h => by omega)
    (fun s hs => ⟨s - r, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hs; omega),
      by have := Finset.mem_Ico.mp hs; omega⟩)
    (fun _ _ => rfl)

private lemma knacciPlusOneSeq_eq_one_add_sum_Ico {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    knacciPlusOneSeq k i = 1 + ∑ s ∈ Finset.Ico (i - k) i, knacciPlusOneSeq k s := by
  by_cases hi : i < k
  · have hsub : i - k = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hi)
    rw [hsub, Nat.Ico_zero_eq_range, knacciPlusOneSeq_of_lt hk hi]
    have hsum : ∑ s ∈ Finset.range i, knacciPlusOneSeq k s = ∑ s ∈ Finset.range i, 2 ^ s :=
      Finset.sum_congr rfl fun s hs =>
        knacciPlusOneSeq_of_lt hk (lt_trans (Finset.mem_range.mp hs) hi)
    rw [hsum, Nat.geomSum_eq (by decide), Nat.div_one]
    have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    omega
  · obtain ⟨r, rfl⟩ : ∃ r, i = r + k := ⟨i - k, by omega⟩
    rw [Nat.add_sub_cancel, knacciPlusOneSeq_add hk r, add_comm]
    congr 1
    exact sum_range_eq_sum_Ico_add (knacciPlusOneSeq k) r k

private lemma knacci_shift_eq_target_add_sum_Ico {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (i : ℕ) :
    knacci k (n + i + k - 1) =
      (if i < k then knacciJumpTarget k (k - 1 - i) n else 0) +
        ∑ s ∈ Finset.Ico (i - k) i, knacci k (n + s + k - 1) := by
  by_cases hi : i < k
  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hi))]
    have hsub : i - k = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hi)
    rw [hsub, Nat.Ico_zero_eq_range]
    have harg : n + i + k - 1 = (n + i - 1) + k := by omega
    rw [harg, knacci_add hk (n + i - 1)]
    have hsplit : Finset.range k = Finset.Ico 0 (k - i) ∪ Finset.Ico (k - i) k := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.Ico 0 (k - i)) (Finset.Ico (k - i) k) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Ico] at hj1 hj2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    · rw [knacciJumpTarget_def, show k - 1 - i + 1 = k - i by omega, Nat.Ico_zero_eq_range,
        ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      congr 1
      omega
    · refine Finset.sum_bij (fun j _ => j - (k - i))
        (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h => by
          have := Finset.mem_Ico.mp hj₁
          have := Finset.mem_Ico.mp hj₂
          omega)
        (fun s hs => ⟨s + (k - i), Finset.mem_Ico.mpr
          ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩, by omega⟩)
        (fun j hj => by
          have := Finset.mem_Ico.mp hj
          congr 1
          omega)
  · rw [ite_eq_right_iff.mpr (fun h => False.elim (hi h)), zero_add]
    obtain ⟨r, rfl⟩ : ∃ r, i = r + k := ⟨i - k, by omega⟩
    rw [Nat.add_sub_cancel, show n + (r + k) + k - 1 = (n + r + k - 1) + k by omega,
      knacci_add hk (n + r + k - 1)]
    rw [← sum_range_eq_sum_Ico_add (fun s => knacci k (n + s + k - 1)) r k]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    omega

/-- Finite-segment reachability of row $n$ whenever $\phi_k^{n-1} < \frac{m}{\phi_k - 1}$. -/
theorem exists_segment_reach_row_of_pow_lt {m k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hlt : knacciConstant k ^ (n - 1) < (m : ℝ) / (knacciConstant k - 1)) :
    ∃ L : ℕ, ∀ B₀ : Board 1,
      (∀ z : ℤ, -(L : ℤ) ≤ z → z ≤ 0 → m ≤ B₀ (fun _ => z)) →
      ∃ B : Board 1, ReachableOnSegment k (-(L : ℤ)) (n : ℤ) B₀ B ∧
        1 ≤ B (fun _ => (n : ℤ)) := by
  let t : ℕ → ℕ := fun i => if i < k then knacciJumpTarget k (k - 1 - i) n else 0
  have ht_anti : Antitone t := by
    intro i₁ i₂ hle
    dsimp only [t]
    split_ifs with h1 h2 h2
    · exact knacciJumpTarget_mono (by omega)
    · omega
    · exact Nat.zero_le _
    · exact le_rfl
  let d : ℕ → ℤ := fun i =>
    (knacci k (n + i + k - 1) : ℤ) - (knacciPlusOneSeq k i : ℤ) * (m : ℤ)
  have hd_rec : ∀ i : ℕ, d i = (t i : ℤ) - (m : ℤ) + ∑ s ∈ Finset.Ico (i - k) i, d s := by
    intro i
    have h1 := knacci_shift_eq_target_add_sum_Ico hk hn i
    have h2 := knacciPlusOneSeq_eq_one_add_sum_Ico hk i
    have h1Z : (knacci k (n + i + k - 1) : ℤ) =
        (t i : ℤ) + ∑ s ∈ Finset.Ico (i - k) i, (knacci k (n + s + k - 1) : ℤ) := by
      dsimp only [t]
      exact_mod_cast h1
    have h2Z : (knacciPlusOneSeq k i : ℤ) =
        1 + ∑ s ∈ Finset.Ico (i - k) i, (knacciPlusOneSeq k s : ℤ) := by
      exact_mod_cast h2
    dsimp only [d]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h1Z, h2Z]
    ring
  have hd_ev : ∃ N₀ : ℕ, ∀ i ≥ N₀, d i ≤ 0 := by
    set φ := knacciConstant k
    have hφ_pos : 0 < φ := knacciConstant_pos hk
    have hφ_gt1 : 1 < φ := one_lt_knacciConstant hk
    obtain ⟨c, hc, hlim⟩ := exists_pos_tendsto_knacci_div_pow hk
    have ha_lim := tendsto_knacciPlusOneSeq_div_pow hk hc hlim
    have hF_lim :
        Tendsto (fun i : ℕ => (knacci k (n + i + k - 1) : ℝ) / (c * φ ^ (i + k - 1))) atTop
          (𝓝 (φ ^ n)) := by
      have h1 := (hlim.comp (tendsto_add_atTop_nat (n + k - 1))).mul_const (φ ^ n)
      rw [one_mul] at h1
      refine h1.congr fun i => ?_
      have hidx : i + (n + k - 1) = n + i + k - 1 := by omega
      have hpow : φ ^ (i + (n + k - 1)) = φ ^ (i + k - 1) * φ ^ n := by
        rw [← pow_add]
        congr 1
        omega
      rw [Function.comp_apply, hpow, hidx]
      have hne : φ ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hφ_pos)
      field_simp
    have hsub_lim :
        Tendsto (fun i : ℕ => (d i : ℝ) / (c * φ ^ (i + k - 1))) atTop
          (𝓝 (φ ^ n - (φ / (φ - 1)) * (m : ℝ))) := by
      have h1 := hF_lim.sub (ha_lim.mul_const (m : ℝ))
      refine h1.congr fun i => ?_
      dsimp only [d]
      push_cast
      rw [sub_div, mul_div_right_comm]
    have hlim_neg : φ ^ n - (φ / (φ - 1)) * (m : ℝ) < 0 := by
      have hpow : φ ^ n = φ * φ ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
      rw [hpow, show (φ / (φ - 1)) * (m : ℝ) = φ * ((m : ℝ) / (φ - 1)) by ring, ← mul_sub]
      exact mul_neg_of_pos_of_neg hφ_pos (sub_neg.mpr hlt)
    have hev : ∀ᶠ i in atTop, (d i : ℝ) / (c * φ ^ (i + k - 1)) < 0 :=
      hsub_lim.eventually (gt_mem_nhds hlim_neg)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
    refine ⟨N₀, fun i hi => ?_⟩
    have hneg := hN₀ i hi
    have hden_pos : 0 < c * φ ^ (i + k - 1) := mul_pos hc (pow_pos hφ_pos _)
    have hd_neg : (d i : ℝ) < 0 := by
      rcases div_neg_iff.mp hneg with ⟨_, hlt'⟩ | ⟨hlt', _⟩
      · linarith
      · exact hlt'
    have : d i < 0 := by exact_mod_cast hd_neg
    omega
  obtain ⟨L₁, hL₁⟩ := exists_segment_prepare_one_dim hk ht_anti hd_rec hd_ev
  refine ⟨max L₁ (k - 1), fun B₀ hB₀ => ?_⟩
  have hB₀' : ∀ z : ℤ, -(L₁ : ℤ) ≤ z → z ≤ 0 → m ≤ B₀ (fun _ => z) := by
    intro z h1 h2
    exact hB₀ z (by omega) h2
  obtain ⟨B₁, hreach1, hprep1⟩ := hL₁ B₀ hB₀'
  have hB₁ : ∀ i < k, knacciJumpTarget k (k - 1 - i) n ≤ B₁ (fun _ => 0 - (i : ℤ)) := by
    intro i hi
    have hti := hprep1 i hi
    dsimp only [t] at hti
    rw [ite_eq_left_iff.mpr (fun h => False.elim (h hi))] at hti
    simpa using hti
  obtain ⟨B₂, hreach2, hgoal2⟩ := knacci_jumping_from_base hk 0 hn B₁ hB₁
  have h1' : ReachableOnSegment k (-((max L₁ (k - 1) : ℕ) : ℤ)) (n : ℤ) B₀ B₁ :=
    hreach1.mono (by omega) (by omega)
  have h2' : ReachableOnSegment k (-((max L₁ (k - 1) : ℕ) : ℤ)) (n : ℤ) B₁ B₂ :=
    hreach2.mono (by omega) (by omega)
  exact ⟨B₂, h1'.trans h2', by simpa using hgoal2⟩

/-- **Theorem 4.3 (finite-segment lower bound)**: For $m > 1$
and $k \ge 2$, there is a finite depth $L \in \mathbb{N}$ such that from any boardstate with at
least $m$ checkers on every square of $[-L, 0]$, one can reach row
$\lfloor \log_{\phi_k}(m) - \log_{\phi_k}(\phi_k - 1) \rfloor + 1$ using only moves in
$[-L, \lfloor \log_{\phi_k}(m) - \log_{\phi_k}(\phi_k - 1) \rfloor + 1]$. -/
theorem exists_segment_reach_one_dim {m k : ℕ} (hm : 1 < m) (hk : 2 ≤ k) :
    ∃ L : ℕ, ∀ B₀ : Board 1,
      (∀ z : ℤ, -(L : ℤ) ≤ z → z ≤ 0 → m ≤ B₀ (fun _ => z)) →
      ∃ B : Board 1,
        ReachableOnSegment k (-(L : ℤ))
          (⌊Real.logb (knacciConstant k) (m : ℝ) -
            Real.logb (knacciConstant k) (knacciConstant k - 1)⌋ + 1) B₀ B ∧
        1 ≤ B (fun _ =>
          ⌊Real.logb (knacciConstant k) (m : ℝ) -
            Real.logb (knacciConstant k) (knacciConstant k - 1)⌋ + 1) := by
  set φ := knacciConstant k
  have hφ_gt1 : 1 < φ := one_lt_knacciConstant hk
  have hφ_lt2 : φ < 2 := knacciConstant_lt_two hk
  have hsub_pos : 0 < φ - 1 := sub_pos.mpr hφ_gt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set x : ℝ := Real.logb φ (m : ℝ) - Real.logb φ (φ - 1)
  have hx_eq : x = Real.logb φ ((m : ℝ) / (φ - 1)) := by
    dsimp only [x]
    rw [Real.logb_div (ne_of_gt hm_pos) (ne_of_gt hsub_pos)]
  have hratio_gt1 : 1 < (m : ℝ) / (φ - 1) := by
    rw [one_lt_div hsub_pos]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hx_pos : 0 < x := by
    rw [hx_eq]
    exact Real.logb_pos hφ_gt1 hratio_gt1
  have hfl_nonneg : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr (le_of_lt hx_pos)
  set n : ℕ := (⌊x⌋ + 1).toNat
  have hn_cast : (n : ℤ) = ⌊x⌋ + 1 := Int.toNat_of_nonneg (by omega)
  have hn_pos : 1 ≤ n := by omega
  have hnm1_cast : ((n - 1 : ℕ) : ℝ) = (⌊x⌋ : ℝ) := by
    have hZ : ((n - 1 : ℕ) : ℤ) = ⌊x⌋ := by omega
    exact_mod_cast hZ
  have hpow_le : φ ^ (n - 1) ≤ (m : ℝ) / (φ - 1) := by
    have hle : ((n - 1 : ℕ) : ℝ) ≤ Real.logb φ ((m : ℝ) / (φ - 1)) := by
      rw [hnm1_cast, ← hx_eq]
      exact Int.floor_le x
    calc
      φ ^ (n - 1) = φ ^ ((n - 1 : ℕ) : ℝ) := (Real.rpow_natCast φ (n - 1)).symm
      _ ≤ φ ^ Real.logb φ ((m : ℝ) / (φ - 1)) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt hφ_gt1) hle
      _ = (m : ℝ) / (φ - 1) :=
        Real.rpow_logb (knacciConstant_pos hk) (ne_of_gt hφ_gt1) (div_pos hm_pos hsub_pos)
  have hpow_lt : φ ^ (n - 1) < (m : ℝ) / (φ - 1) := by
    refine lt_of_le_of_ne hpow_le ?_
    intro hEq
    have hmul : φ ^ (n - 1) * (φ - 1) = (m : ℝ) := by
      rw [hEq, div_mul_cancel₀ _ (ne_of_gt hsub_pos)]
    exact knacciConstant_pow_mul_sub_one_ne_nat hk hm hn_pos hmul
  obtain ⟨L, hL⟩ := exists_segment_reach_row_of_pow_lt hk hn_pos hpow_lt
  rw [hn_cast] at hL
  exact ⟨L, hL⟩

/-- **Theorem 4.3 (lower bound for $m > 1$)**: In the Conway
$(m, k, 1)$-game with $m > 1$ and $k \ge 2$, row
$\lfloor \log_{\phi_k}(m) - \log_{\phi_k}(\phi_k - 1) \rfloor + 1$ is attainable. -/
theorem rowAttainable_one_dim_lower {m k : ℕ} (hm : 1 < m) (hk : 2 ≤ k) :
    RowAttainable m k 1
      (⌊Real.logb (knacciConstant k) (m : ℝ) -
        Real.logb (knacciConstant k) (knacciConstant k - 1)⌋ + 1) := by
  obtain ⟨L, hL⟩ := exists_segment_reach_one_dim hm hk
  obtain ⟨B, hreach, hgoal⟩ := hL (initialBoard m 1) fun z _ hz => by
    rw [initialBoard_of_le_zero (by decide) hz]
  exact (rowAttainable_iff m k 1 _).mpr ⟨B, hreach.reachable, _, fun _ => rfl, hgoal⟩

/-- **Section 4.2 Equation (4.8)**: In the Conway $(m, 2, 1)$-game
with $m > 1$, row $\lfloor \log_{\varphi}(m) \rfloor + 2$ is attainable. -/
theorem rowAttainable_one_dim_two_lower {m : ℕ} (hm : 1 < m) :
    RowAttainable m 2 1 (⌊Real.logb Real.goldenRatio (m : ℝ)⌋ + 2) := by
  have h := rowAttainable_one_dim_lower hm (by decide : 2 ≤ 2)
  rw [knacciConstant_two] at h
  have hsub : Real.goldenRatio - 1 = Real.goldenRatio⁻¹ := by
    have hsq := Real.goldenRatio_sq
    have hpos := Real.goldenRatio_pos
    apply mul_left_cancel₀ (ne_of_gt hpos)
    rw [mul_inv_cancel₀ (ne_of_gt hpos)]
    linarith
  have hlog : Real.logb Real.goldenRatio (Real.goldenRatio - 1) = -1 := by
    rw [hsub, Real.logb_inv, Real.logb_self_eq_one Real.one_lt_goldenRatio]
  rw [hlog, sub_neg_eq_add, Int.floor_add_one] at h
  have hEq : ⌊Real.logb Real.goldenRatio (m : ℝ)⌋ + 1 + 1 =
      ⌊Real.logb Real.goldenRatio (m : ℝ)⌋ + 2 := by omega
  rwa [hEq] at h

/-- **Theorem 4.3 ($m = 1$ attainability)**: In the Conway
$(1, k, 1)$-game with $k \ge 2$, row $1$ is attainable. -/
theorem rowAttainable_one_one_dim {k : ℕ} (hk : 2 ≤ k) :
    RowAttainable 1 k 1 1 := by
  obtain ⟨B, hreach, hland, _, _⟩ :=
    repeat_upward_jump_on_segment hk (1 : ℤ) 1 (initialBoard 1 1)
      (lo := 1 - (k : ℤ)) (hi := 1) le_rfl le_rfl (fun j hj => by
        have hj' := Finset.mem_Icc.mp hj
        rw [initialBoard_of_le_zero (by decide) (by omega)])
  exact (rowAttainable_iff 1 k 1 1).mpr
    ⟨B, hreach.reachable, fun _ => 1, fun _ => rfl, by omega⟩

/-! ### 6. Lemma 4.4: Finite-Segment Lower Bound for Checkers in Row 1 -/

private lemma knacci_add_eq_ind_add_sum_Ico {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    knacci k (k + i) =
      (if i < k then 1 else 0) + ∑ s ∈ Finset.Ico (i - k) i, knacci k (k + s) := by
  by_cases hi : i < k
  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hi))]
    have hsub : i - k = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hi)
    rw [hsub, Nat.Ico_zero_eq_range, add_comm k i, knacci_add hk i]
    have hsplit1 : Finset.range k = Finset.Ico 0 (k - i) ∪ Finset.Ico (k - i) k := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj1 : Disjoint (Finset.Ico 0 (k - i)) (Finset.Ico (k - i) k) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Ico] at hj1 hj2
      omega
    rw [hsplit1, Finset.sum_union hdisj1]
    congr 1
    · rw [Finset.sum_eq_single (k - 1 - i)]
      · rw [show i + (k - 1 - i) = k - 1 by omega, knacci_sub_one]
      · intro j hj hne
        have hj' := Finset.mem_Ico.mp hj
        exact knacci_of_lt (by omega)
      · intro hnot
        exact False.elim (hnot (Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩))
    · refine Finset.sum_bij (fun j _ => j - (k - i))
        (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h => by
          have := Finset.mem_Ico.mp hj₁
          have := Finset.mem_Ico.mp hj₂
          omega)
        (fun s hs => ⟨s + (k - i), Finset.mem_Ico.mpr
          ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩, by omega⟩)
        (fun j hj => by
          have := Finset.mem_Ico.mp hj
          congr 1
          omega)
  · rw [ite_eq_right_iff.mpr (fun h => False.elim (hi h)), zero_add]
    obtain ⟨r, rfl⟩ : ∃ r, i = r + k := ⟨i - k, by omega⟩
    rw [Nat.add_sub_cancel, show k + (r + k) = (k + r) + k by omega, knacci_add hk (k + r)]
    rw [← sum_range_eq_sum_Ico_add (fun s => knacci k (k + s)) r k]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    omega

/-- **Lemma 4.4 (finite-segment lower bound)**: For $m \ge 1$ and
$k \ge 2$, there is a finite depth $L \in \mathbb{N}$ such that from any boardstate with at least
$m$ checkers on every square of $[-L, 0]$, one can add $\lfloor m / (\phi_k - 1) \rfloor$ checkers
to row $1$ using only moves in $[-L, 1]$. -/
theorem exists_segment_add_row_one {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ∃ L : ℕ, ∀ B₀ : Board 1,
      (∀ z : ℤ, -(L : ℤ) ≤ z → z ≤ 0 → m ≤ B₀ (fun _ => z)) →
      ∃ B : Board 1, ReachableOnSegment k (-(L : ℤ)) 1 B₀ B ∧
        B (fun _ => 1) = B₀ (fun _ => 1) + ⌊(m : ℝ) / (knacciConstant k - 1)⌋₊ := by
  set φ := knacciConstant k
  set M : ℕ := ⌊(m : ℝ) / (φ - 1)⌋₊
  let t : ℕ → ℕ := fun i => if i < k then M else 0
  have ht_anti : Antitone t := by
    intro i₁ i₂ hle
    dsimp only [t]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact Nat.zero_le _
    · exact le_rfl
  let d : ℕ → ℤ := fun i =>
    (knacci k (k + i) : ℤ) * (M : ℤ) - (knacciPlusOneSeq k i : ℤ) * (m : ℤ)
  have hd_rec : ∀ i : ℕ, d i = (t i : ℤ) - (m : ℤ) + ∑ s ∈ Finset.Ico (i - k) i, d s := by
    intro i
    have h1 := knacci_add_eq_ind_add_sum_Ico hk i
    have h2 := knacciPlusOneSeq_eq_one_add_sum_Ico hk i
    have h1Z : (knacci k (k + i) : ℤ) * (M : ℤ) =
        (t i : ℤ) + ∑ s ∈ Finset.Ico (i - k) i, (knacci k (k + s) : ℤ) * (M : ℤ) := by
      have h1M : knacci k (k + i) * M =
          t i + ∑ s ∈ Finset.Ico (i - k) i, knacci k (k + s) * M := by
        rw [h1, add_mul, Finset.sum_mul]
        congr 1
        dsimp only [t]
        split_ifs <;> simp
      exact_mod_cast h1M
    have h2Z : (knacciPlusOneSeq k i : ℤ) * (m : ℤ) =
        (m : ℤ) + ∑ s ∈ Finset.Ico (i - k) i, (knacciPlusOneSeq k s : ℤ) * (m : ℤ) := by
      have h2m : knacciPlusOneSeq k i * m =
          m + ∑ s ∈ Finset.Ico (i - k) i, knacciPlusOneSeq k s * m := by
        rw [h2, add_mul, one_mul, Finset.sum_mul]
      exact_mod_cast h2m
    dsimp only [d]
    rw [Finset.sum_sub_distrib, h1Z, h2Z]
    ring
  have hd_ev : ∃ N₀ : ℕ, ∀ i ≥ N₀, d i ≤ 0 := by
    have hφ_pos : 0 < φ := knacciConstant_pos hk
    have hφ_gt1 : 1 < φ := one_lt_knacciConstant hk
    have hsub_pos : 0 < φ - 1 := sub_pos.mpr hφ_gt1
    have hM_lt : (M : ℝ) < (m : ℝ) / (φ - 1) := by
      have hnonneg : 0 ≤ (m : ℝ) / (φ - 1) := div_nonneg (Nat.cast_nonneg m) (le_of_lt hsub_pos)
      have hcast : (M : ℝ) = (⌊(m : ℝ) / (φ - 1)⌋ : ℝ) := by
        dsimp only [M]
        rw [← Int.natCast_floor_eq_floor hnonneg, Int.cast_natCast]
      rw [hcast]
      exact floor_div_knacciConstant_sub_one_lt hk hm
    obtain ⟨c, hc, hlim⟩ := exists_pos_tendsto_knacci_div_pow hk
    have ha_lim := tendsto_knacciPlusOneSeq_div_pow hk hc hlim
    have hF_lim :
        Tendsto (fun i : ℕ => ((knacci k (k + i) : ℝ) * (M : ℝ)) / (c * φ ^ (i + k - 1))) atTop
          (𝓝 (φ * (M : ℝ))) := by
      have h1 := (hlim.comp (tendsto_add_atTop_nat k)).mul_const (φ * (M : ℝ))
      rw [one_mul] at h1
      refine h1.congr fun i => ?_
      change (knacci k (i + k) : ℝ) / (c * φ ^ (i + k)) * (φ * (M : ℝ)) =
        (knacci k (k + i) : ℝ) * (M : ℝ) / (c * φ ^ (i + k - 1))
      have hpow : φ ^ (i + k) = φ ^ (i + k - 1) * φ := by
        rw [← pow_succ, show i + k - 1 + 1 = i + k by omega]
      rw [hpow, show i + k = k + i by omega]
      have hne : φ ≠ 0 := ne_of_gt hφ_pos
      field_simp
    have hsub_lim :
        Tendsto (fun i : ℕ => (d i : ℝ) / (c * φ ^ (i + k - 1))) atTop
          (𝓝 (φ * (M : ℝ) - (φ / (φ - 1)) * (m : ℝ))) := by
      have h1 := hF_lim.sub (ha_lim.mul_const (m : ℝ))
      refine h1.congr fun i => ?_
      change (knacci k (k + i) : ℝ) * (M : ℝ) / (c * φ ^ (i + k - 1)) -
        (knacciPlusOneSeq k i : ℝ) / (c * φ ^ (i + k - 1)) * (m : ℝ) =
        (d i : ℝ) / (c * φ ^ (i + k - 1))
      dsimp only [d]
      push_cast
      ring
    have hlim_neg : φ * (M : ℝ) - (φ / (φ - 1)) * (m : ℝ) < 0 := by
      rw [show (φ / (φ - 1)) * (m : ℝ) = φ * ((m : ℝ) / (φ - 1)) by ring, ← mul_sub]
      exact mul_neg_of_pos_of_neg hφ_pos (sub_neg.mpr hM_lt)
    have hev : ∀ᶠ i in atTop, (d i : ℝ) / (c * φ ^ (i + k - 1)) < 0 :=
      hsub_lim.eventually (gt_mem_nhds hlim_neg)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
    refine ⟨N₀, fun i hi => ?_⟩
    have hneg := hN₀ i hi
    have hden_pos : 0 < c * φ ^ (i + k - 1) := mul_pos hc (pow_pos hφ_pos _)
    have hd_neg : (d i : ℝ) < 0 := by
      rcases div_neg_iff.mp hneg with ⟨_, hlt'⟩ | ⟨hlt', _⟩
      · linarith
      · exact hlt'
    have : d i < 0 := by exact_mod_cast hd_neg
    omega
  obtain ⟨L₁, hL₁⟩ := exists_segment_prepare_one_dim hk ht_anti hd_rec hd_ev
  refine ⟨max L₁ (k - 1), fun B₀ hB₀ => ?_⟩
  have hB₀' : ∀ z : ℤ, -(L₁ : ℤ) ≤ z → z ≤ 0 → m ≤ B₀ (fun _ => z) := by
    intro z h1 h2
    exact hB₀ z (by omega) h2
  obtain ⟨B₁, hreach1, hprep1⟩ := hL₁ B₀ hB₀'
  have hB₁_row1 : B₁ (fun _ => 1) = B₀ (fun _ => 1) :=
    hreach1.eq_outside (Or.inr zero_lt_one)
  have hB₁_avail : ∀ j ∈ Finset.Icc 1 k, M ≤ B₁ (fun _ => 1 - (j : ℤ)) := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hEq : 1 - (j : ℤ) = -((j - 1 : ℕ) : ℤ) := by omega
    rw [hEq]
    have hti := hprep1 (j - 1) (by omega)
    dsimp only [t] at hti
    rwa [ite_eq_left_iff.mpr (fun h => False.elim (h (by omega)))] at hti
  obtain ⟨B₂, hreach2, hland2, _, _⟩ :=
    repeat_upward_jump_on_segment hk (1 : ℤ) M B₁
      (lo := -((max L₁ (k - 1) : ℕ) : ℤ)) (hi := 1) (by omega) le_rfl hB₁_avail
  have h1' : ReachableOnSegment k (-((max L₁ (k - 1) : ℕ) : ℤ)) 1 B₀ B₁ :=
    hreach1.mono (by omega) (by omega)
  exact ⟨B₂, h1'.trans hreach2, by rw [hland2, hB₁_row1]⟩

/-- **Lemma 4.4 (lower bound)**: In the Conway $(m, k, 1)$-game
with $m \ge 1$ and $k \ge 2$, it is possible to place $\lfloor m / (\phi_k - 1) \rfloor$ checkers
on row $1$ in finitely many moves. -/
theorem exists_reachable_row_one_floor {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ∃ B : Board 1, Reachable k (initialBoard m 1) B ∧
      B (fun _ => 1) = ⌊(m : ℝ) / (knacciConstant k - 1)⌋₊ := by
  obtain ⟨L, hL⟩ := exists_segment_add_row_one hm hk
  obtain ⟨B, hreach, hrow1⟩ := hL (initialBoard m 1) fun z _ hz => by
    rw [initialBoard_of_le_zero (by decide) hz]
  rw [initialBoard_of_gt_zero (by decide) zero_lt_one, zero_add] at hrow1
  exact ⟨B, hreach.reachable, hrow1⟩

end Papers.arxiv_2408_08856
