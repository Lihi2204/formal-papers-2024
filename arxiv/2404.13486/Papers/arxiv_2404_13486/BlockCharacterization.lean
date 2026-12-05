module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13486.BlockDecomp

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotonicity and Entry Characterization Lemmas (Section 3.1, Part 2)

This module formalizes the second half of Section 3.1 (`\label{sec41}`, `main.tex:401-537`) of
Jaehyun Koo, *An Optimal MPC Algorithm for Subunit-Monge Matrix Multiplication, with Applications
to LIS* (`arXiv:2404.13486`).

## Main definitions

- `blockOpt`: $\mathrm{opt}(i, j)$, the smallest block index minimizing $F_q(i, j)$.
- `blockDelta`: $\delta_{q, r}(i, j) = F_q(i, j) - F_r(i, j) \in \mathbb{Z}$.
- `IsInteresting`: cell $(\hat{i}, \hat{j})$ where $\mathrm{opt}(i, j) = \mathrm{opt}(i + 1, j)$
  and $\mathrm{opt}(i, j) = \mathrm{opt}(i, j + 1) \neq \mathrm{opt}(i + 1, j + 1)$.

## Main results

- `blockDelta_col_step_eq`, `lemma_inc1` (`\label{lem:inc1}`, `main.tex:411-430`)
- `blockDelta_row_step_eq`, `lemma_inc2` (`\label{lem:inc2}`, `main.tex:432-451`)
- `lemma_opt1`, `lemma_opt2` (`\label{lem:opt1}`, `\label{lem:opt2}`, `main.tex:456-469`)
- `lemma_char1`, `lemma_char2`, `lemma_char3`, `lemma_char4` (`\label{lem:char1}`–`char4`,
  `main.tex:473-534`)
- `permBoxdot_eq_of_interesting_and_union`: full reconstruction of $P_C$ from interesting points
  and the union permutation $p$ (`main.tex:536`).
-/

public section

namespace Papers.arxiv_2404_13486

section BlockChar

variable {H B : ℕ}

/-- The optimal block index $\mathrm{opt}(i, j) \in \mathrm{Fin}\, H$: the smallest block index
attaining $\min_q F_q(i, j)$ (`main.tex:401`). -/
def blockOpt (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i j : Fin (H * B + 1)) : Fin H :=
  have : Nonempty (Fin H) := Fin.pos_iff_nonempty.mp hH
  let m := Finset.univ.inf' Finset.univ_nonempty fun q : Fin H ↦ blockF hB σA σB q i j
  Fin.find (fun q : Fin H ↦ blockF hB σA σB q i j = m) <| by
    rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun q : Fin H ↦ blockF hB σA σB q i j) with ⟨q, _, hq⟩
    exact ⟨q, hq.symm⟩

/-- `blockF` at `blockOpt i j` achieves `distMatrix (permBoxdot σA σB) i j`. -/
theorem blockF_blockOpt (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i j : Fin (H * B + 1)) :
    blockF hB σA σB (blockOpt hH hB σA σB i j) i j =
      distMatrix ((permBoxdot σA σB).permMatrix ℕ) i j := by
  rw [lemma_pointwisemin hH hB σA σB i j]
  exact Fin.find_spec (p := fun q : Fin H ↦
    blockF hB σA σB q i j =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hH))
        fun q' : Fin H ↦ blockF hB σA σB q' i j) _

/-- `blockF (blockOpt i j) i j ≤ blockF q i j` for every `q : Fin H`. -/
theorem blockF_blockOpt_le (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i j : Fin (H * B + 1)) (q : Fin H) :
    blockF hB σA σB (blockOpt hH hB σA σB i j) i j ≤ blockF hB σA σB q i j := by
  have : Nonempty (Fin H) := Fin.pos_iff_nonempty.mp hH
  rw [blockF_blockOpt, lemma_pointwisemin hH hB σA σB i j]
  exact Finset.inf'_le (f := fun r : Fin H ↦ blockF hB σA σB r i j) (Finset.mem_univ q)

/-- Strict minimality of `blockOpt`: for any `q < blockOpt i j`,
`blockF (blockOpt i j) i j < blockF q i j`. -/
theorem blockF_blockOpt_lt_of_lt (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i j : Fin (H * B + 1)) {q : Fin H} (hq : q < blockOpt hH hB σA σB i j) :
    blockF hB σA σB (blockOpt hH hB σA σB i j) i j < blockF hB σA σB q i j := by
  have hle := blockF_blockOpt_le hH hB σA σB i j q
  have hne : blockF hB σA σB q i j ≠ blockF hB σA σB (blockOpt hH hB σA σB i j) i j := by
    have hmin : blockF hB σA σB q i j ≠
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hH))
          fun r' : Fin H ↦ blockF hB σA σB r' i j :=
      Fin.find_min _ hq
    rw [blockF_blockOpt, lemma_pointwisemin hH hB σA σB i j]
    exact hmin
  omega

/-- Characterization of `blockOpt`: `blockOpt i j = q` iff `∀ p < q, F q < F p` and
`∀ r > q, F q ≤ F r`. -/
theorem blockOpt_eq_iff (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i j : Fin (H * B + 1)) (q : Fin H) :
    blockOpt hH hB σA σB i j = q ↔
      (∀ p : Fin H, p < q → blockF hB σA σB q i j < blockF hB σA σB p i j) ∧
      (∀ r : Fin H, q < r → blockF hB σA σB q i j ≤ blockF hB σA σB r i j) := by
  constructor
  · intro hq
    subst hq
    exact ⟨fun p hp ↦ blockF_blockOpt_lt_of_lt hH hB σA σB i j hp,
      fun r _ ↦ blockF_blockOpt_le hH hB σA σB i j r⟩
  · rintro ⟨hlt, hle⟩
    set o := blockOpt hH hB σA σB i j
    rcases lt_trichotomy o q with h1 | h1 | h1
    · have h2 := hlt o h1
      have h3 : blockF hB σA σB o i j ≤ blockF hB σA σB q i j :=
        blockF_blockOpt_le hH hB σA σB i j q
      omega
    · exact h1
    · have h2 := hle o h1
      have h3 : blockF hB σA σB o i j < blockF hB σA σB q i j :=
        blockF_blockOpt_lt_of_lt hH hB σA σB i j h1
      omega

/-- The signed block difference $\delta_{q, r}(i, j) = F_q(i, j) - F_r(i, j) \in \mathbb{Z}$
(`main.tex:403-407`). -/
def blockDelta (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B))) (q r : Fin H)
    (i j : Fin (H * B + 1)) : ℤ :=
  (blockF hB σA σB q i j : ℤ) - (blockF hB σA σB r i j : ℤ)

/-- `blockDelta` is the exact signed difference of `blockF`. -/
theorem blockDelta_eq_sub (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B))) (q r : Fin H)
    (i j : Fin (H * B + 1)) :
    blockDelta hB σA σB q r i j = (blockF hB σA σB q i j : ℤ) - (blockF hB σA σB r i j : ℤ) := by
  rfl

/-- Telescoping additivity of `blockDelta`: `δ_{q, s} = δ_{q, r} + δ_{r, s}`. -/
theorem blockDelta_add (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B))) (q r s : Fin H)
    (i j : Fin (H * B + 1)) :
    blockDelta hB σA σB q s i j =
      blockDelta hB σA σB q r i j + blockDelta hB σA σB r s i j := by
  simp only [blockDelta_eq_sub]; ring

/-- Explicit formula for $\delta_{q, r}(i, j)$ when $q < r$ (`main.tex:405-406`). -/
theorem blockDelta_explicit (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    {q r : Fin H} (hqr : q < r) (i j : Fin (H * B + 1)) :
    blockDelta hB σA σB q r i j =
      (blockDist hB σA σB q i j : ℤ) +
      (∑ x : Fin H, if q < x ∧ x ≤ r then (blockDist hB σA σB x 0 j : ℤ) else 0) -
      (∑ x : Fin H, if q ≤ x ∧ x < r then
        (blockDist hB σA σB x i (Fin.last (H * B)) : ℤ) else 0) -
      (blockDist hB σA σB r i j : ℤ) := by
  rw [blockDelta_eq_sub, blockF_eq, blockF_eq]
  have hL :
      (∑ x : Fin H, if x < r then (blockDist hB σA σB x i (Fin.last (H * B)) : ℤ) else 0) -
      (∑ x : Fin H, if x < q then (blockDist hB σA σB x i (Fin.last (H * B)) : ℤ) else 0) =
      ∑ x : Fin H, if q ≤ x ∧ x < r then
        (blockDist hB σA σB x i (Fin.last (H * B)) : ℤ) else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h1 : x < r
    · by_cases h2 : x < q
      · have hnot' : ¬ (q ≤ x) := not_le.mpr h2
        simp [h1, h2, hnot']
      · have hle : q ≤ x := le_of_not_gt h2
        simp [h1, h2, hle]
    · have h2 : ¬ x < q := fun h ↦ h1 (lt_trans h hqr)
      simp [h1, h2]
  have hR :
      (∑ x : Fin H, if q < x then (blockDist hB σA σB x 0 j : ℤ) else 0) -
      (∑ x : Fin H, if r < x then (blockDist hB σA σB x 0 j : ℤ) else 0) =
      ∑ x : Fin H, if q < x ∧ x ≤ r then (blockDist hB σA σB x 0 j : ℤ) else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h1 : q < x
    · by_cases h2 : r < x
      · have hnot : ¬ x ≤ r := not_le.mpr h2
        simp [h1, h2, hnot]
      · have hle : x ≤ r := le_of_not_gt h2
        simp [h1, h2, hle]
    · have h2 : ¬ r < x := fun h ↦ h1 (lt_trans hqr h)
      simp [h1, h2]
  have hcastL : ∀ s : Fin H,
      ((∑ x : Fin H, if x < s then blockDist hB σA σB x i (Fin.last (H * B)) else 0 : ℕ) : ℤ) =
      ∑ x : Fin H, if x < s then (blockDist hB σA σB x i (Fin.last (H * B)) : ℤ) else 0 := by
    intro s; rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  have hcastR : ∀ s : Fin H,
      ((∑ x : Fin H, if s < x then blockDist hB σA σB x 0 j else 0 : ℕ) : ℤ) =
      ∑ x : Fin H, if s < x then (blockDist hB σA σB x 0 j : ℤ) else 0 := by
    intro s; rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  simp only [Nat.cast_add, hcastL, hcastR]
  linarith

/-- Column step of `blockDist`: `blockDist x i (j+1) - blockDist x i j` depends only on
column `j`'s unique entry in `unionPerm`. -/
private lemma blockDist_col_step (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (x : Fin H) (i : Fin (H * B + 1)) (j : Fin (H * B)) :
    (blockDist hB σA σB x i j.succ : ℤ) - (blockDist hB σA σB x i j.castSucc : ℤ) =
      if colColor σB j = x ∧ i.val ≤ ((unionPerm hB σA σB).symm j).val then 1 else 0 := by
  have hstep := distMatrix_succ_col
    ((blockC hB σA σB x).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) i j
  rw [← blockDist_eq_distMatrix, ← blockDist_eq_distMatrix] at hstep
  have hsum :
      (∑ r : Fin (H * B), if i.val ≤ r.val then
        ((blockC hB σA σB x).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) r j else 0) =
      if colColor σB j = x ∧ i.val ≤ ((unionPerm hB σA σB).symm j).val then 1 else 0 := by
    let r₀ := (unionPerm hB σA σB).symm j
    have hcol : rowColor σA r₀ = colColor σB j := by
      have := colColor_unionPerm hB σA σB r₀
      simpa [r₀] using this.symm
    have h1 : ∀ r : Fin (H * B),
        (if i.val ≤ r.val then
          ((blockC hB σA σB x).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) r j else 0) =
        if r = r₀ then (if colColor σB j = x ∧ i.val ≤ r₀.val then 1 else 0) else 0 := by
      intro r
      simp only [PEquiv.toMatrix_apply, Option.mem_def, blockC_eq_some_iff]
      by_cases hr : r = r₀
      · subst hr
        have h2 : unionPerm hB σA σB r₀ = j := Equiv.apply_symm_apply _ j
        rw [hcol]
        simp only [h2, and_true, ↓reduceIte]
        by_cases h1 : i.val ≤ r₀.val <;> by_cases h3 : colColor σB j = x <;> simp [h1, h3]
      · have hne : unionPerm hB σA σB r ≠ j := fun h ↦
          hr (by change r = (unionPerm hB σA σB).symm j; rw [← h, Equiv.symm_apply_apply])
        simp [hr, hne]
    simp_rw [h1]
    rw [Finset.sum_ite_eq' Finset.univ r₀]
    simp only [Finset.mem_univ, ↓reduceIte]
    rfl
  rw [hsum] at hstep
  split_ifs at hstep ⊢ <;> omega

/-- Row step of `blockDist`: `blockDist x i j - blockDist x (i+1) j` depends only on
row `i`'s unique entry in `unionPerm`. -/
private lemma blockDist_row_step (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (x : Fin H) (i : Fin (H * B)) (j : Fin (H * B + 1)) :
    (blockDist hB σA σB x i.castSucc j : ℤ) - (blockDist hB σA σB x i.succ j : ℤ) =
      if rowColor σA i = x ∧ (unionPerm hB σA σB i).val < j.val then 1 else 0 := by
  have hstep := distMatrix_castSucc_row
    ((blockC hB σA σB x).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) i j
  rw [← blockDist_eq_distMatrix, ← blockDist_eq_distMatrix] at hstep
  have hsum :
      (∑ c : Fin (H * B), if c.val < j.val then
        ((blockC hB σA σB x).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) i c else 0) =
      if rowColor σA i = x ∧ (unionPerm hB σA σB i).val < j.val then 1 else 0 := by
    let c₀ := unionPerm hB σA σB i
    have h1 : ∀ c : Fin (H * B),
        (if c.val < j.val then
          ((blockC hB σA σB x).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) i c else 0) =
        if c = c₀ then (if rowColor σA i = x ∧ c₀.val < j.val then 1 else 0) else 0 := by
      intro c
      simp only [PEquiv.toMatrix_apply, Option.mem_def, blockC_eq_some_iff]
      by_cases hc : c = c₀
      · subst hc
        simp only [c₀, and_true, ↓reduceIte]
        by_cases h1 : (unionPerm hB σA σB i).val < j.val <;>
          by_cases h2 : rowColor σA i = x <;> simp [h1, h2]
      · simp [hc, c₀, Ne.symm hc]
    simp_rw [h1]
    rw [Finset.sum_ite_eq' Finset.univ c₀]
    simp only [Finset.mem_univ, ↓reduceIte]
    rfl
  rw [hsum] at hstep
  split_ifs at hstep ⊢ <;> omega

/-- Exact 5-case column increment formula for $\delta_{q, r}(i, j+1) - \delta_{q, r}(i, j)$
(proof of `lem:inc1`, `main.tex:417-429`, also used by the local subgrid DP in Section 3.3). -/
theorem blockDelta_col_step_eq (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    {q r : Fin H} (hqr : q < r) (i : Fin (H * B + 1)) (j : Fin (H * B)) :
    blockDelta hB σA σB q r i j.succ - blockDelta hB σA σB q r i j.castSucc =
      let s := colColor σB j
      let u := ((unionPerm hB σA σB).symm j).val
      if s < q then 0
      else if s = q then (if i.val ≤ u then 1 else 0)
      else if s < r then 1
      else if s = r then (if u < i.val then 1 else 0)
      else 0 := by
  rw [blockDelta_explicit hB σA σB hqr i j.succ, blockDelta_explicit hB σA σB hqr i j.castSucc]
  have hsum :
      (∑ x : Fin H, if q < x ∧ x ≤ r then (blockDist hB σA σB x 0 j.succ : ℤ) else 0) -
      (∑ x : Fin H, if q < x ∧ x ≤ r then (blockDist hB σA σB x 0 j.castSucc : ℤ) else 0) =
      if q < colColor σB j ∧ colColor σB j ≤ r then 1 else 0 := by
    rw [← Finset.sum_sub_distrib]
    have h1 : ∀ x : Fin H,
        (if q < x ∧ x ≤ r then (blockDist hB σA σB x 0 j.succ : ℤ) else 0) -
        (if q < x ∧ x ≤ r then (blockDist hB σA σB x 0 j.castSucc : ℤ) else 0) =
        if x = colColor σB j then
          (if q < colColor σB j ∧ colColor σB j ≤ r then 1 else 0) else 0 := by
      intro x
      by_cases hx : q < x ∧ x ≤ r
      · simp only [hx.1, hx.2, and_self, ↓reduceIte]
        rw [blockDist_col_step hB σA σB x 0 j]
        simp only [Fin.val_zero, zero_le, and_true]
        by_cases hxc : x = colColor σB j
        · subst hxc; simp [hx]
        · simp [hxc, Ne.symm hxc]
      · simp only [hx, ↓reduceIte, sub_self]
        by_cases hxc : x = colColor σB j
        · subst hxc; simp [hx]
        · simp [hxc]
    simp_rw [h1]
    rw [Finset.sum_ite_eq' Finset.univ (colColor σB j)]
    simp
  have hq_step := blockDist_col_step hB σA σB q i j
  have hr_step := blockDist_col_step hB σA σB r i j
  have hmain :
      ((blockDist hB σA σB q i j.succ : ℤ) +
        (∑ x : Fin H, if q < x ∧ x ≤ r then (blockDist hB σA σB x 0 j.succ : ℤ) else 0) -
        (∑ x : Fin H, if q ≤ x ∧ x < r then
          (blockDist hB σA σB x i (Fin.last (H * B)) : ℤ) else 0) -
        (blockDist hB σA σB r i j.succ : ℤ)) -
      ((blockDist hB σA σB q i j.castSucc : ℤ) +
        (∑ x : Fin H, if q < x ∧ x ≤ r then (blockDist hB σA σB x 0 j.castSucc : ℤ) else 0) -
        (∑ x : Fin H, if q ≤ x ∧ x < r then
          (blockDist hB σA σB x i (Fin.last (H * B)) : ℤ) else 0) -
        (blockDist hB σA σB r i j.castSucc : ℤ)) =
      ((blockDist hB σA σB q i j.succ : ℤ) - (blockDist hB σA σB q i j.castSucc : ℤ)) +
      ((∑ x : Fin H, if q < x ∧ x ≤ r then (blockDist hB σA σB x 0 j.succ : ℤ) else 0) -
        (∑ x : Fin H, if q < x ∧ x ≤ r then (blockDist hB σA σB x 0 j.castSucc : ℤ) else 0)) -
      ((blockDist hB σA σB r i j.succ : ℤ) - (blockDist hB σA σB r i j.castSucc : ℤ)) := by ring
  rw [hmain, hq_step, hr_step, hsum]
  dsimp only
  generalize colColor σB j = s
  generalize ((unionPerm hB σA σB).symm j).val = u
  by_cases h1 : s < q
  · have h2 : s ≠ q := ne_of_lt h1
    have h3 : s ≠ r := ne_of_lt (lt_trans h1 hqr)
    have h4 : ¬ (q < s ∧ s ≤ r) := fun h ↦ lt_asymm h1 h.1
    simp [h1, h2, h3, h4]
  · by_cases h2 : s = q
    · subst h2
      have h3 : s ≠ r := ne_of_lt hqr
      simp [h3]
    · have hqlt : q < s := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)
      by_cases h3 : s < r
      · have h4 : s ≠ r := ne_of_lt h3
        have h5 : q < s ∧ s ≤ r := ⟨hqlt, le_of_lt h3⟩
        simp [h1, h2, h3, h4, h5]
      · by_cases h4 : s = r
        · subst h4
          simp only [h1, h2, lt_irrefl, ↓reduceIte, false_and, true_and, hqlt, le_refl, and_self,
            zero_add]
          by_cases hiu : i.val ≤ u
          · have hnot : ¬ u < i.val := by omega
            simp [hiu, hnot]
          · have hlt : u < i.val := by omega
            simp [hiu, hlt]
        · have h5 : ¬ (q < s ∧ s ≤ r) := fun h ↦ h4 (le_antisymm h.2 (le_of_not_gt h3))
          simp [h1, h2, h3, h4, h5]

/-- **Lemma `lem:inc1`** (`main.tex:411-430`):
for all `q < r`, `0 ≤ i ≤ n`, `0 ≤ j < n`,
`0 ≤ δ_{q, r}(i, j + 1) - δ_{q, r}(i, j) ≤ 1`. -/
theorem lemma_inc1 (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    {q r : Fin H} (hqr : q < r) (i : Fin (H * B + 1)) (j : Fin (H * B)) :
    0 ≤ blockDelta hB σA σB q r i j.succ - blockDelta hB σA σB q r i j.castSucc ∧
    blockDelta hB σA σB q r i j.succ - blockDelta hB σA σB q r i j.castSucc ≤ 1 := by
  rw [blockDelta_col_step_eq hB σA σB hqr i j]
  dsimp only
  split_ifs <;> omega

/-- Exact 5-case row increment formula for $\delta_{q, r}(i+1, j) - \delta_{q, r}(i, j)$
(proof of `lem:inc2`, `main.tex:437-450`, also used by the local subgrid DP in Section 3.3). -/
theorem blockDelta_row_step_eq (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    {q r : Fin H} (hqr : q < r) (i : Fin (H * B)) (j : Fin (H * B + 1)) :
    blockDelta hB σA σB q r i.succ j - blockDelta hB σA σB q r i.castSucc j =
      let s := rowColor σA i
      let v := (unionPerm hB σA σB i).val
      if s < q then 0
      else if s = q then (if j.val ≤ v then 1 else 0)
      else if s < r then 1
      else if s = r then (if v < j.val then 1 else 0)
      else 0 := by
  rw [blockDelta_explicit hB σA σB hqr i.succ j, blockDelta_explicit hB σA σB hqr i.castSucc j]
  have hsum :
      (∑ x : Fin H, if q ≤ x ∧ x < r then
        (blockDist hB σA σB x i.castSucc (Fin.last (H * B)) : ℤ) else 0) -
      (∑ x : Fin H, if q ≤ x ∧ x < r then
        (blockDist hB σA σB x i.succ (Fin.last (H * B)) : ℤ) else 0) =
      if q ≤ rowColor σA i ∧ rowColor σA i < r then 1 else 0 := by
    rw [← Finset.sum_sub_distrib]
    have h1 : ∀ x : Fin H,
        (if q ≤ x ∧ x < r then (blockDist hB σA σB x i.castSucc (Fin.last (H * B)) : ℤ) else 0) -
        (if q ≤ x ∧ x < r then (blockDist hB σA σB x i.succ (Fin.last (H * B)) : ℤ) else 0) =
        if x = rowColor σA i then
          (if q ≤ rowColor σA i ∧ rowColor σA i < r then 1 else 0) else 0 := by
      intro x
      by_cases hx : q ≤ x ∧ x < r
      · simp only [hx.1, hx.2, and_self, ↓reduceIte]
        rw [blockDist_row_step hB σA σB x i (Fin.last (H * B))]
        simp only [Fin.val_last, (unionPerm hB σA σB i).isLt, and_true]
        by_cases hxr : x = rowColor σA i
        · subst hxr; simp [hx]
        · simp [hxr, Ne.symm hxr]
      · simp only [hx, ↓reduceIte, sub_self]
        by_cases hxr : x = rowColor σA i
        · subst hxr; simp [hx]
        · simp [hxr]
    simp_rw [h1]
    rw [Finset.sum_ite_eq' Finset.univ (rowColor σA i)]
    simp
  have hq_step := blockDist_row_step hB σA σB q i j
  have hr_step := blockDist_row_step hB σA σB r i j
  have hmain :
      ((blockDist hB σA σB q i.succ j : ℤ) +
        (∑ x : Fin H, if q < x ∧ x ≤ r then (blockDist hB σA σB x 0 j : ℤ) else 0) -
        (∑ x : Fin H, if q ≤ x ∧ x < r then
          (blockDist hB σA σB x i.succ (Fin.last (H * B)) : ℤ) else 0) -
        (blockDist hB σA σB r i.succ j : ℤ)) -
      ((blockDist hB σA σB q i.castSucc j : ℤ) +
        (∑ x : Fin H, if q < x ∧ x ≤ r then (blockDist hB σA σB x 0 j : ℤ) else 0) -
        (∑ x : Fin H, if q ≤ x ∧ x < r then
          (blockDist hB σA σB x i.castSucc (Fin.last (H * B)) : ℤ) else 0) -
        (blockDist hB σA σB r i.castSucc j : ℤ)) =
      -((blockDist hB σA σB q i.castSucc j : ℤ) - (blockDist hB σA σB q i.succ j : ℤ)) +
      ((∑ x : Fin H, if q ≤ x ∧ x < r then
          (blockDist hB σA σB x i.castSucc (Fin.last (H * B)) : ℤ) else 0) -
        (∑ x : Fin H, if q ≤ x ∧ x < r then
          (blockDist hB σA σB x i.succ (Fin.last (H * B)) : ℤ) else 0)) +
      ((blockDist hB σA σB r i.castSucc j : ℤ) - (blockDist hB σA σB r i.succ j : ℤ)) := by ring
  rw [hmain, hq_step, hr_step, hsum]
  dsimp only
  generalize rowColor σA i = s
  generalize (unionPerm hB σA σB i).val = v
  by_cases h1 : s < q
  · have h2 : s ≠ q := ne_of_lt h1
    have h3 : s ≠ r := ne_of_lt (lt_trans h1 hqr)
    have h4 : ¬ (q ≤ s ∧ s < r) := fun h ↦ not_lt_of_ge h.1 h1
    simp [h1, h2, h3, h4]
  · by_cases h2 : s = q
    · subst h2
      have h3 : s ≠ r := ne_of_lt hqr
      simp only [lt_irrefl, ↓reduceIte, h3, false_and, true_and, le_refl, hqr, and_self, add_zero]
      by_cases hvj : v < j.val
      · have hnot : ¬ j.val ≤ v := by omega
        simp [hvj, hnot]
      · have hle : j.val ≤ v := by omega
        simp [hvj, hle]
    · have hqlt : q < s := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)
      by_cases h3 : s < r
      · have h4 : s ≠ r := ne_of_lt h3
        have h5 : q ≤ s ∧ s < r := ⟨le_of_lt hqlt, h3⟩
        simp [h1, h2, h3, h4, h5]
      · by_cases h4 : s = r
        · subst h4
          simp [h1, h2]
        · simp [h1, h2, h3, h4]

/-- **Lemma `lem:inc2`** (`main.tex:432-451`):
for all `q < r`, `0 ≤ i < n`, `0 ≤ j ≤ n`,
`0 ≤ δ_{q, r}(i + 1, j) - δ_{q, r}(i, j) ≤ 1`. -/
theorem lemma_inc2 (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    {q r : Fin H} (hqr : q < r) (i : Fin (H * B)) (j : Fin (H * B + 1)) :
    0 ≤ blockDelta hB σA σB q r i.succ j - blockDelta hB σA σB q r i.castSucc j ∧
    blockDelta hB σA σB q r i.succ j - blockDelta hB σA σB q r i.castSucc j ≤ 1 := by
  rw [blockDelta_row_step_eq hB σA σB hqr i j]
  dsimp only
  split_ifs <;> omega

/-- `blockDelta q r` is monotone in the row index when `q < r`. -/
theorem blockDelta_mono_row (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    {q r : Fin H} (hqr : q < r) {i₁ i₂ : Fin (H * B + 1)} (hi : i₁ ≤ i₂)
    (j : Fin (H * B + 1)) :
    blockDelta hB σA σB q r i₁ j ≤ blockDelta hB σA σB q r i₂ j := by
  have hstep : ∀ d : ℕ, ∀ (a b : Fin (H * B + 1)), a.val + d = b.val →
      blockDelta hB σA σB q r a j ≤ blockDelta hB σA σB q r b j := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have hEq : a = b := Fin.ext (by simpa using hab)
      subst hEq; exact le_rfl
    | succ d ih =>
      intro a b hab
      have hlt : a.val < H * B := by have := b.isLt; omega
      let af : Fin (H * B) := ⟨a.val, hlt⟩
      have hcs : af.castSucc = a := Fin.ext rfl
      have h1 := (lemma_inc2 hB σA σB hqr af j).1
      rw [hcs] at h1
      have ih' := ih af.succ b (by simp [af]; omega)
      omega
  exact hstep (i₂.val - i₁.val) i₁ i₂ (Nat.add_sub_of_le hi)

/-- `blockDelta q r` is monotone in the column index when `q < r`. -/
theorem blockDelta_mono_col (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    {q r : Fin H} (hqr : q < r) (i : Fin (H * B + 1))
    {j₁ j₂ : Fin (H * B + 1)} (hj : j₁ ≤ j₂) :
    blockDelta hB σA σB q r i j₁ ≤ blockDelta hB σA σB q r i j₂ := by
  have hstep : ∀ d : ℕ, ∀ (a b : Fin (H * B + 1)), a.val + d = b.val →
      blockDelta hB σA σB q r i a ≤ blockDelta hB σA σB q r i b := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have hEq : a = b := Fin.ext (by simpa using hab)
      subst hEq; exact le_rfl
    | succ d ih =>
      intro a b hab
      have hlt : a.val < H * B := by have := b.isLt; omega
      let af : Fin (H * B) := ⟨a.val, hlt⟩
      have hcs : af.castSucc = a := Fin.ext rfl
      have h1 := (lemma_inc1 hB σA σB hqr i af).1
      rw [hcs] at h1
      have ih' := ih af.succ b (by simp [af]; omega)
      omega
  exact hstep (j₂.val - j₁.val) j₁ j₂ (Nat.add_sub_of_le hj)

/-- Boundary sign of `blockDelta` at row `0` (`main.tex:557`):
`δ_{q, r}(0, j) ≤ 0` for `q < r`. -/
theorem blockDelta_zero_row_le_zero (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    {q r : Fin H} (hqr : q < r) (j : Fin (H * B + 1)) :
    blockDelta hB σA σB q r 0 j ≤ 0 := by
  rw [blockDelta_explicit hB σA σB hqr 0 j]
  have hsum :
      (blockDist hB σA σB q 0 j : ℤ) +
      (∑ x : Fin H, if q < x ∧ x ≤ r then (blockDist hB σA σB x 0 j : ℤ) else 0) -
      (blockDist hB σA σB r 0 j : ℤ) =
      ∑ x : Fin H, if q ≤ x ∧ x < r then (blockDist hB σA σB x 0 j : ℤ) else 0 := by
    have h1 : (∑ x : Fin H, if q < x ∧ x ≤ r then (blockDist hB σA σB x 0 j : ℤ) else 0) =
        (∑ x : Fin H, if q < x ∧ x < r then (blockDist hB σA σB x 0 j : ℤ) else 0) +
        (blockDist hB σA σB r 0 j : ℤ) := by
      have hsp : ∀ x : Fin H,
          (if q < x ∧ x ≤ r then (blockDist hB σA σB x 0 j : ℤ) else 0) =
          (if q < x ∧ x < r then (blockDist hB σA σB x 0 j : ℤ) else 0) +
          (if x = r then (blockDist hB σA σB r 0 j : ℤ) else 0) := by
        intro x
        by_cases hxr : x = r
        · subst hxr; simp [hqr]
        · have hle : x ≤ r ↔ x < r := ⟨fun h ↦ lt_of_le_of_ne h hxr, le_of_lt⟩
          simp [hxr, hle]
      simp_rw [hsp]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ r]
      simp
    have h2 : (∑ x : Fin H, if q ≤ x ∧ x < r then (blockDist hB σA σB x 0 j : ℤ) else 0) =
        (blockDist hB σA σB q 0 j : ℤ) +
        (∑ x : Fin H, if q < x ∧ x < r then (blockDist hB σA σB x 0 j : ℤ) else 0) := by
      have hsp : ∀ x : Fin H,
          (if q ≤ x ∧ x < r then (blockDist hB σA σB x 0 j : ℤ) else 0) =
          (if x = q then (blockDist hB σA σB q 0 j : ℤ) else 0) +
          (if q < x ∧ x < r then (blockDist hB σA σB x 0 j : ℤ) else 0) := by
        intro x
        by_cases hxq : x = q
        · subst hxq; simp [hqr]
        · have hle : q ≤ x ↔ q < x := ⟨fun h ↦ lt_of_le_of_ne h (Ne.symm hxq), le_of_lt⟩
          simp [hxq, hle]
      simp_rw [hsp]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ q]
      simp
    linarith
  have hle :
      (∑ x : Fin H, if q ≤ x ∧ x < r then (blockDist hB σA σB x 0 j : ℤ) else 0) ≤
      ∑ x : Fin H, if q ≤ x ∧ x < r then
        (blockDist hB σA σB x 0 (Fin.last (H * B)) : ℤ) else 0 := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    split_ifs
    · rw [blockDist_eq_distMatrix, blockDist_eq_distMatrix]
      exact_mod_cast distMatrix_monotone_col
        ((blockC hB σA σB x).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) 0 (Fin.le_last j)
    · exact le_rfl
  linarith

/-- Boundary sign of `blockDelta` at column `0` (transposed version for Section 3.2):
`δ_{q, r}(i, 0) ≤ 0` for `q < r`. -/
theorem blockDelta_zero_col_le_zero (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    {q r : Fin H} (hqr : q < r) (i : Fin (H * B + 1)) :
    blockDelta hB σA σB q r i 0 ≤ 0 := by
  rw [blockDelta_explicit hB σA σB hqr i 0]
  have h0 : ∀ x : Fin H, ∀ a : Fin (H * B + 1), blockDist hB σA σB x a 0 = 0 := by
    intro x a; rw [blockDist_eq_distMatrix]; exact distMatrix_zero_col _ a
  simp only [h0, Nat.cast_zero, ite_self, Finset.sum_const_zero, add_zero, zero_sub, sub_zero]
  have hnn : (0 : ℤ) ≤ ∑ x : Fin H,
      if q ≤ x ∧ x < r then (blockDist hB σA σB x i (Fin.last (H * B)) : ℤ) else 0 := by
    refine Finset.sum_nonneg fun x _ ↦ ?_
    split_ifs <;> positivity
  linarith

/-- **Lemma `lem:opt1`** (`main.tex:456-462`):
`opt(i, j) ≤ opt(i + 1, j)` for all `0 ≤ i < n`, `0 ≤ j ≤ n`. -/
theorem lemma_opt1 (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i : Fin (H * B)) (j : Fin (H * B + 1)) :
    blockOpt hH hB σA σB i.castSucc j ≤ blockOpt hH hB σA σB i.succ j := by
  by_contra hgt
  push Not at hgt
  have h1 : blockDelta hB σA σB (blockOpt hH hB σA σB i.succ j)
      (blockOpt hH hB σA σB i.castSucc j) i.succ j ≤ 0 := by
    rw [blockDelta_eq_sub]
    have := blockF_blockOpt_le hH hB σA σB i.succ j (blockOpt hH hB σA σB i.castSucc j)
    omega
  have h2 : 0 < blockDelta hB σA σB (blockOpt hH hB σA σB i.succ j)
      (blockOpt hH hB σA σB i.castSucc j) i.castSucc j := by
    rw [blockDelta_eq_sub]
    have := blockF_blockOpt_lt_of_lt hH hB σA σB i.castSucc j hgt
    omega
  have hinc := (lemma_inc2 hB σA σB hgt i j).1
  omega

/-- **Lemma `lem:opt2`** (`main.tex:463-469`):
`opt(i, j) ≤ opt(i, j + 1)` for all `0 ≤ i ≤ n`, `0 ≤ j < n`. -/
theorem lemma_opt2 (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i : Fin (H * B + 1)) (j : Fin (H * B)) :
    blockOpt hH hB σA σB i j.castSucc ≤ blockOpt hH hB σA σB i j.succ := by
  by_contra hgt
  push Not at hgt
  have h1 : blockDelta hB σA σB (blockOpt hH hB σA σB i j.succ)
      (blockOpt hH hB σA σB i j.castSucc) i j.succ ≤ 0 := by
    rw [blockDelta_eq_sub]
    have := blockF_blockOpt_le hH hB σA σB i j.succ (blockOpt hH hB σA σB i j.castSucc)
    omega
  have h2 : 0 < blockDelta hB σA σB (blockOpt hH hB σA σB i j.succ)
      (blockOpt hH hB σA σB i j.castSucc) i j.castSucc := by
    rw [blockDelta_eq_sub]
    have := blockF_blockOpt_lt_of_lt hH hB σA σB i j.castSucc hgt
    omega
  have hinc := (lemma_inc1 hB σA σB hgt i j).1
  omega

/-- Monotonicity of `blockOpt` in the row index. -/
theorem blockOpt_mono_row (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    {i₁ i₂ : Fin (H * B + 1)} (hi : i₁ ≤ i₂) (j : Fin (H * B + 1)) :
    blockOpt hH hB σA σB i₁ j ≤ blockOpt hH hB σA σB i₂ j := by
  have hstep : ∀ d : ℕ, ∀ (a b : Fin (H * B + 1)), a.val + d = b.val →
      blockOpt hH hB σA σB a j ≤ blockOpt hH hB σA σB b j := by
    intro d
    induction d with
    | zero =>
      intro a b hab; have hEq : a = b := Fin.ext (by simpa using hab); subst hEq; exact le_rfl
    | succ d ih =>
      intro a b hab
      have hlt : a.val < H * B := by have := b.isLt; omega
      let af : Fin (H * B) := ⟨a.val, hlt⟩
      have hcs : af.castSucc = a := Fin.ext rfl
      exact le_trans (hcs ▸ lemma_opt1 hH hB σA σB af j) (ih af.succ b (by simp [af]; omega))
  exact hstep (i₂.val - i₁.val) i₁ i₂ (Nat.add_sub_of_le hi)

/-- Monotonicity of `blockOpt` in the column index. -/
theorem blockOpt_mono_col (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i : Fin (H * B + 1)) {j₁ j₂ : Fin (H * B + 1)} (hj : j₁ ≤ j₂) :
    blockOpt hH hB σA σB i j₁ ≤ blockOpt hH hB σA σB i j₂ := by
  have hstep : ∀ d : ℕ, ∀ (a b : Fin (H * B + 1)), a.val + d = b.val →
      blockOpt hH hB σA σB i a ≤ blockOpt hH hB σA σB i b := by
    intro d
    induction d with
    | zero =>
      intro a b hab; have hEq : a = b := Fin.ext (by simpa using hab); subst hEq; exact le_rfl
    | succ d ih =>
      intro a b hab
      have hlt : a.val < H * B := by have := b.isLt; omega
      let af : Fin (H * B) := ⟨a.val, hlt⟩
      have hcs : af.castSucc = a := Fin.ext rfl
      exact le_trans (hcs ▸ lemma_opt2 hH hB σA σB i af) (ih af.succ b (by simp [af]; omega))
  exact hstep (j₂.val - j₁.val) j₁ j₂ (Nat.add_sub_of_le hj)

/-- 2D cross-difference of `blockF q` equals the `(i, j)` entry of `blockC q`. -/
private lemma blockF_crossDiff (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (q : Fin H) (i j : Fin (H * B)) :
    blockF hB σA σB q i.castSucc j.succ + blockF hB σA σB q i.succ j.castSucc =
      blockF hB σA σB q i.castSucc j.castSucc + blockF hB σA σB q i.succ j.succ +
        ((blockC hB σA σB q).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) i j := by
  have hcd := distMatrix_crossDiff
    ((blockC hB σA σB q).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) i j
  rw [← blockDist_eq_distMatrix, ← blockDist_eq_distMatrix,
    ← blockDist_eq_distMatrix, ← blockDist_eq_distMatrix] at hcd
  simp only [blockF_eq]
  omega

/-- Helper: if `opt(i, j + 1) < opt(i + 1, j + 1)`, then
`F_{opt(i, j+1)}(i, j+1) = F_{opt(i+1, j+1)}(i, j+1)`. -/
private lemma blockF_topRight_eq_botRight (hH : 0 < H) (hB : 0 < B)
    (σA σB : Equiv.Perm (Fin (H * B))) (i j : Fin (H * B)) :
    blockF hB σA σB (blockOpt hH hB σA σB i.castSucc j.succ) i.castSucc j.succ =
      blockF hB σA σB (blockOpt hH hB σA σB i.succ j.succ) i.castSucc j.succ := by
  by_cases hEq : blockOpt hH hB σA σB i.castSucc j.succ = blockOpt hH hB σA σB i.succ j.succ
  · rw [hEq]
  · have hlt : blockOpt hH hB σA σB i.castSucc j.succ < blockOpt hH hB σA σB i.succ j.succ :=
      lt_of_le_of_ne (lemma_opt1 hH hB σA σB i j.succ) hEq
    have h1 := blockF_blockOpt_le hH hB σA σB i.castSucc j.succ (blockOpt hH hB σA σB i.succ j.succ)
    have h2 := blockF_blockOpt_lt_of_lt hH hB σA σB i.succ j.succ hlt
    have hinc := (lemma_inc2 hB σA σB hlt i j.succ).2
    rw [blockDelta_eq_sub, blockDelta_eq_sub] at hinc
    omega

/-- Helper: `F_{opt(i+1, j)}(i+1, j) = F_{opt(i+1, j+1)}(i+1, j)`. -/
private lemma blockF_botLeft_eq_botRight (hH : 0 < H) (hB : 0 < B)
    (σA σB : Equiv.Perm (Fin (H * B))) (i j : Fin (H * B)) :
    blockF hB σA σB (blockOpt hH hB σA σB i.succ j.castSucc) i.succ j.castSucc =
      blockF hB σA σB (blockOpt hH hB σA σB i.succ j.succ) i.succ j.castSucc := by
  by_cases hEq : blockOpt hH hB σA σB i.succ j.castSucc = blockOpt hH hB σA σB i.succ j.succ
  · rw [hEq]
  · have hlt : blockOpt hH hB σA σB i.succ j.castSucc < blockOpt hH hB σA σB i.succ j.succ :=
      lt_of_le_of_ne (lemma_opt2 hH hB σA σB i.succ j) hEq
    have h1 := blockF_blockOpt_le hH hB σA σB i.succ j.castSucc (blockOpt hH hB σA σB i.succ j.succ)
    have h2 := blockF_blockOpt_lt_of_lt hH hB σA σB i.succ j.succ hlt
    have hinc := (lemma_inc1 hB σA σB hlt i.succ j).2
    rw [blockDelta_eq_sub, blockDelta_eq_sub] at hinc
    omega

/-- Helper: if `opt(i, j) ≠ opt(i, j + 1)`, then `P_C(i, j) = P_{C, opt(i+1, j+1)}(i, j)`. -/
private lemma entry_eq_blockC_of_opt_ne_col (hH : 0 < H) (hB : 0 < B)
    (σA σB : Equiv.Perm (Fin (H * B))) (i j : Fin (H * B))
    (hne : blockOpt hH hB σA σB i.castSucc j.castSucc ≠
      blockOpt hH hB σA σB i.castSucc j.succ) :
    ((permBoxdot σA σB).permMatrix ℕ) i j =
      ((blockC hB σA σB (blockOpt hH hB σA σB i.succ j.succ)).toMatrix :
        Matrix (Fin (H * B)) (Fin (H * B)) ℕ) i j := by
  have hab : blockOpt hH hB σA σB i.castSucc j.castSucc < blockOpt hH hB σA σB i.castSucc j.succ :=
    lt_of_le_of_ne (lemma_opt2 hH hB σA σB i.castSucc j) hne
  have hbd : blockOpt hH hB σA σB i.castSucc j.succ ≤ blockOpt hH hB σA σB i.succ j.succ :=
    lemma_opt1 hH hB σA σB i j.succ
  have had : blockOpt hH hB σA σB i.castSucc j.castSucc < blockOpt hH hB σA σB i.succ j.succ :=
    lt_of_lt_of_le hab hbd
  have hFb := blockF_topRight_eq_botRight hH hB σA σB i j
  have hFc := blockF_botLeft_eq_botRight hH hB σA σB i j
  have hFa : blockF hB σA σB (blockOpt hH hB σA σB i.castSucc j.castSucc) i.castSucc j.castSucc =
      blockF hB σA σB (blockOpt hH hB σA σB i.succ j.succ) i.castSucc j.castSucc := by
    have h1 := blockF_blockOpt_le hH hB σA σB i.castSucc j.castSucc
      (blockOpt hH hB σA σB i.castSucc j.succ)
    have h2 := blockF_blockOpt_lt_of_lt hH hB σA σB i.castSucc j.succ hab
    have hinc1 := (lemma_inc1 hB σA σB hab i.castSucc j).2
    have hinc2 := (lemma_inc1 hB σA σB had i.castSucc j).2
    have h3 := blockF_blockOpt_le hH hB σA σB i.castSucc j.castSucc
      (blockOpt hH hB σA σB i.succ j.succ)
    rw [blockDelta_eq_sub, blockDelta_eq_sub] at hinc1 hinc2
    omega
  have h00 := blockF_blockOpt hH hB σA σB i.castSucc j.castSucc
  have h01 := blockF_blockOpt hH hB σA σB i.castSucc j.succ
  have h10 := blockF_blockOpt hH hB σA σB i.succ j.castSucc
  have h11 := blockF_blockOpt hH hB σA σB i.succ j.succ
  have hcdP := distMatrix_crossDiff ((permBoxdot σA σB).permMatrix ℕ) i j
  have hcdF := blockF_crossDiff hB σA σB (blockOpt hH hB σA σB i.succ j.succ) i j
  omega

/-- Helper: if `opt(i, j) ≠ opt(i + 1, j)`, then `P_C(i, j) = P_{C, opt(i+1, j+1)}(i, j)`. -/
private lemma entry_eq_blockC_of_opt_ne_row (hH : 0 < H) (hB : 0 < B)
    (σA σB : Equiv.Perm (Fin (H * B))) (i j : Fin (H * B))
    (hne : blockOpt hH hB σA σB i.castSucc j.castSucc ≠
      blockOpt hH hB σA σB i.succ j.castSucc) :
    ((permBoxdot σA σB).permMatrix ℕ) i j =
      ((blockC hB σA σB (blockOpt hH hB σA σB i.succ j.succ)).toMatrix :
        Matrix (Fin (H * B)) (Fin (H * B)) ℕ) i j := by
  have hac : blockOpt hH hB σA σB i.castSucc j.castSucc < blockOpt hH hB σA σB i.succ j.castSucc :=
    lt_of_le_of_ne (lemma_opt1 hH hB σA σB i j.castSucc) hne
  have hcd : blockOpt hH hB σA σB i.succ j.castSucc ≤ blockOpt hH hB σA σB i.succ j.succ :=
    lemma_opt2 hH hB σA σB i.succ j
  have had : blockOpt hH hB σA σB i.castSucc j.castSucc < blockOpt hH hB σA σB i.succ j.succ :=
    lt_of_lt_of_le hac hcd
  have hFb := blockF_topRight_eq_botRight hH hB σA σB i j
  have hFc := blockF_botLeft_eq_botRight hH hB σA σB i j
  have hFa : blockF hB σA σB (blockOpt hH hB σA σB i.castSucc j.castSucc) i.castSucc j.castSucc =
      blockF hB σA σB (blockOpt hH hB σA σB i.succ j.succ) i.castSucc j.castSucc := by
    have h1 := blockF_blockOpt_le hH hB σA σB i.castSucc j.castSucc
      (blockOpt hH hB σA σB i.succ j.castSucc)
    have h2 := blockF_blockOpt_lt_of_lt hH hB σA σB i.succ j.castSucc hac
    have hinc1 := (lemma_inc2 hB σA σB hac i j.castSucc).2
    have hinc2 := (lemma_inc2 hB σA σB had i j.castSucc).2
    have h3 := blockF_blockOpt_le hH hB σA σB i.castSucc j.castSucc
      (blockOpt hH hB σA σB i.succ j.succ)
    rw [blockDelta_eq_sub, blockDelta_eq_sub] at hinc1 hinc2
    omega
  have h00 := blockF_blockOpt hH hB σA σB i.castSucc j.castSucc
  have h01 := blockF_blockOpt hH hB σA σB i.castSucc j.succ
  have h10 := blockF_blockOpt hH hB σA σB i.succ j.castSucc
  have h11 := blockF_blockOpt hH hB σA σB i.succ j.succ
  have hcdP := distMatrix_crossDiff ((permBoxdot σA σB).permMatrix ℕ) i j
  have hcdF := blockF_crossDiff hB σA σB (blockOpt hH hB σA σB i.succ j.succ) i j
  omega

/-- **Lemma `lem:char1`** (`main.tex:473-492`):
if `opt(i, j) ≠ opt(i, j + 1)` and `P_{C, q}(i, j) = 0` for all `q`, then `P_C(i, j) = 0`. -/
theorem lemma_char1 (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i j : Fin (H * B))
    (hne : blockOpt hH hB σA σB i.castSucc j.castSucc ≠
      blockOpt hH hB σA σB i.castSucc j.succ)
    (hzero : ∀ q : Fin H,
      ((blockC hB σA σB q).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) i j = 0) :
    ((permBoxdot σA σB).permMatrix ℕ) i j = 0 := by
  rw [entry_eq_blockC_of_opt_ne_col hH hB σA σB i j hne, hzero]

/-- **Lemma `lem:char2`** (`main.tex:494-500`):
if `opt(i, j) ≠ opt(i + 1, j)` and `P_{C, q}(i, j) = 0` for all `q`, then `P_C(i, j) = 0`. -/
theorem lemma_char2 (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i j : Fin (H * B))
    (hne : blockOpt hH hB σA σB i.castSucc j.castSucc ≠
      blockOpt hH hB σA σB i.succ j.castSucc)
    (hzero : ∀ q : Fin H,
      ((blockC hB σA σB q).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) i j = 0) :
    ((permBoxdot σA σB).permMatrix ℕ) i j = 0 := by
  rw [entry_eq_blockC_of_opt_ne_row hH hB σA σB i j hne, hzero]

/-- A half-integer cell $(\hat{i}, \hat{j})$ is **interesting** (`main.tex:586`) iff
`opt(i, j) = opt(i + 1, j) = opt(i, j + 1) ≠ opt(i + 1, j + 1)`. -/
def IsInteresting (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i j : Fin (H * B)) : Prop :=
  blockOpt hH hB σA σB i.castSucc j.castSucc = blockOpt hH hB σA σB i.succ j.castSucc ∧
  blockOpt hH hB σA σB i.castSucc j.castSucc = blockOpt hH hB σA σB i.castSucc j.succ ∧
  blockOpt hH hB σA σB i.castSucc j.castSucc ≠ blockOpt hH hB σA σB i.succ j.succ

/-- Defining characterization of `IsInteresting`. -/
theorem isInteresting_iff (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i j : Fin (H * B)) :
    IsInteresting hH hB σA σB i j ↔
      blockOpt hH hB σA σB i.castSucc j.castSucc = blockOpt hH hB σA σB i.succ j.castSucc ∧
      blockOpt hH hB σA σB i.castSucc j.castSucc = blockOpt hH hB σA σB i.castSucc j.succ ∧
      blockOpt hH hB σA σB i.castSucc j.castSucc ≠ blockOpt hH hB σA σB i.succ j.succ := by
  rfl

/-- Computable decidability of `IsInteresting`. -/
instance instDecidableIsInteresting (hH : 0 < H) (hB : 0 < B)
    (σA σB : Equiv.Perm (Fin (H * B))) (i j : Fin (H * B)) :
    Decidable (IsInteresting hH hB σA σB i j) :=
  decidable_of_iff' _ (isInteresting_iff hH hB σA σB i j)

/-- **Lemma `lem:char3`** (`main.tex:502-518`):
if `opt(i, j) = opt(i + 1, j)`, `opt(i, j) = opt(i, j + 1)`, and `opt(i, j) ≠ opt(i + 1, j + 1)`,
then `P_C(i, j) = 1`. -/
theorem lemma_char3 (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i j : Fin (H * B))
    (hrow : blockOpt hH hB σA σB i.castSucc j.castSucc =
      blockOpt hH hB σA σB i.succ j.castSucc)
    (hcol : blockOpt hH hB σA σB i.castSucc j.castSucc =
      blockOpt hH hB σA σB i.castSucc j.succ)
    (hdiag : blockOpt hH hB σA σB i.castSucc j.castSucc ≠
      blockOpt hH hB σA σB i.succ j.succ) :
    ((permBoxdot σA σB).permMatrix ℕ) i j = 1 := by
  have hab : blockOpt hH hB σA σB i.castSucc j.castSucc < blockOpt hH hB σA σB i.succ j.succ :=
    lt_of_le_of_ne (le_trans (le_of_eq hrow) (lemma_opt2 hH hB σA σB i.succ j)) hdiag
  have h1 : blockF hB σA σB (blockOpt hH hB σA σB i.castSucc j.castSucc) i.succ j.castSucc ≤
      blockF hB σA σB (blockOpt hH hB σA σB i.succ j.succ) i.succ j.castSucc := by
    rw [hrow]
    exact blockF_blockOpt_le hH hB σA σB i.succ j.castSucc (blockOpt hH hB σA σB i.succ j.succ)
  have h2 := blockF_blockOpt_lt_of_lt hH hB σA σB i.succ j.succ hab
  have hinc := (lemma_inc1 hB σA σB hab i.succ j).2
  rw [blockDelta_eq_sub, blockDelta_eq_sub] at hinc
  have h00 := blockF_blockOpt hH hB σA σB i.castSucc j.castSucc
  have h01 := blockF_blockOpt hH hB σA σB i.castSucc j.succ
  have h10 := blockF_blockOpt hH hB σA σB i.succ j.castSucc
  have h11 := blockF_blockOpt hH hB σA σB i.succ j.succ
  rw [← hcol] at h01
  rw [← hrow] at h10
  have hcdP := distMatrix_crossDiff ((permBoxdot σA σB).permMatrix ℕ) i j
  have hcdF := blockF_crossDiff hB σA σB (blockOpt hH hB σA σB i.castSucc j.castSucc) i j
  have hP01 := (isPermMatrix_permMatrix (permBoxdot σA σB)).entry_zero_or_one i j
  omega

/-- **Lemma `lem:char4`** (`main.tex:520-534`):
if `opt(i, j) = opt(i + 1, j) = opt(i, j + 1) = opt(i + 1, j + 1)`, then
`P_C(i, j) = 1 ↔ P_{C, opt(i, j)}(i, j) = 1`. -/
theorem lemma_char4 (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i j : Fin (H * B))
    (hrow : blockOpt hH hB σA σB i.castSucc j.castSucc =
      blockOpt hH hB σA σB i.succ j.castSucc)
    (hcol : blockOpt hH hB σA σB i.castSucc j.castSucc =
      blockOpt hH hB σA σB i.castSucc j.succ)
    (hdiag : blockOpt hH hB σA σB i.castSucc j.castSucc =
      blockOpt hH hB σA σB i.succ j.succ) :
    ((permBoxdot σA σB).permMatrix ℕ) i j = 1 ↔
      ((blockC hB σA σB (blockOpt hH hB σA σB i.castSucc j.castSucc)).toMatrix :
        Matrix (Fin (H * B)) (Fin (H * B)) ℕ) i j = 1 := by
  have h00 := blockF_blockOpt hH hB σA σB i.castSucc j.castSucc
  have h01 := blockF_blockOpt hH hB σA σB i.castSucc j.succ
  have h10 := blockF_blockOpt hH hB σA σB i.succ j.castSucc
  have h11 := blockF_blockOpt hH hB σA σB i.succ j.succ
  rw [← hcol] at h01
  rw [← hrow] at h10
  rw [← hdiag] at h11
  have hcdP := distMatrix_crossDiff ((permBoxdot σA σB).permMatrix ℕ) i j
  have hcdF := blockF_crossDiff hB σA σB (blockOpt hH hB σA σB i.castSucc j.castSucc) i j
  have heq : ((permBoxdot σA σB).permMatrix ℕ) i j =
      ((blockC hB σA σB (blockOpt hH hB σA σB i.castSucc j.castSucc)).toMatrix :
        Matrix (Fin (H * B)) (Fin (H * B)) ℕ) i j := by omega
  rw [heq]

/-- **Complete Reconstruction Theorem** (`main.tex:536`):
for every row `i`, if `(i, j)` is an interesting point then `permBoxdot σA σB i = j`;
otherwise (if row `i` contains no interesting point),
`permBoxdot σA σB i = unionPerm hB σA σB i`. -/
theorem permBoxdot_eq_of_interesting_and_union (hH : 0 < H) (hB : 0 < B)
    (σA σB : Equiv.Perm (Fin (H * B))) (i : Fin (H * B)) :
    (∀ j : Fin (H * B), IsInteresting hH hB σA σB i j → permBoxdot σA σB i = j) ∧
    ((∀ j : Fin (H * B), ¬ IsInteresting hH hB σA σB i j) →
      permBoxdot σA σB i = unionPerm hB σA σB i) := by
  constructor
  · intro j ⟨hr, hc, hd⟩
    have h1 := lemma_char3 hH hB σA σB i j hr hc hd
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq] at h1
    by_contra hne
    simp [hne] at h1
  · intro hno
    set j := permBoxdot σA σB i
    have hj1 : ((permBoxdot σA σB).permMatrix ℕ) i j = 1 := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, j]
    have hex : ∃ q : Fin H,
        ((blockC hB σA σB q).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) i j = 1 := by
      by_contra hall
      push Not at hall
      have hzero : ∀ q : Fin H,
          ((blockC hB σA σB q).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) i j = 0 := by
        intro q
        rcases (isSubPermMatrix_pequiv_toMatrix (blockC hB σA σB q)).entry_zero_or_one i j
          with h0 | h1
        · exact h0
        · exact absurd h1 (hall q)
      by_cases hcol : blockOpt hH hB σA σB i.castSucc j.castSucc =
          blockOpt hH hB σA σB i.castSucc j.succ
      · by_cases hrow : blockOpt hH hB σA σB i.castSucc j.castSucc =
            blockOpt hH hB σA σB i.succ j.castSucc
        · by_cases hdiag : blockOpt hH hB σA σB i.castSucc j.castSucc =
              blockOpt hH hB σA σB i.succ j.succ
          · have := (lemma_char4 hH hB σA σB i j hrow hcol hdiag).mp hj1
            rw [hzero] at this; omega
          · exact hno j ⟨hrow, hcol, hdiag⟩
        · have := lemma_char2 hH hB σA σB i j hrow hzero
          omega
      · have := lemma_char1 hH hB σA σB i j hcol hzero
        omega
    rcases hex with ⟨q, hq⟩
    simp only [PEquiv.toMatrix_apply, Option.mem_def, blockC_eq_some_iff] at hq
    by_contra hne
    have hnot : ¬ (rowColor σA i = q ∧ unionPerm hB σA σB i = j) := fun h ↦ hne h.2.symm
    simp [hnot] at hq

/-- Magnitude bound `-(H * B) ≤ blockDelta hB σA σB q r i j ≤ H * B`. -/
theorem blockDelta_bounds {H B : ℕ} (hB : 0 < B)
    (σA σB : Equiv.Perm (Fin (H * B))) (q r : Fin H) (i j : Fin (H * B + 1)) :
    -((H * B : ℕ) : ℤ) ≤ blockDelta hB σA σB q r i j ∧
    blockDelta hB σA σB q r i j ≤ (H * B : ℕ) := by
  have hF_le : ∀ x : Fin H, blockF hB σA σB x i j ≤ H * B := by
    intro x
    have hsum : ∀ (p : Fin H) (a b : Fin (H * B + 1)),
        blockDist hB σA σB p a b ≤
          ∑ r₀ : Fin (H * B), if rowColor σA r₀ = p then 1 else 0 := fun p a b ↦ by
      rw [blockDist_eq_distMatrix, distMatrix_eq_sum]
      refine Finset.sum_le_sum fun r₀ _ ↦ ?_
      rw [← blockC_row_sum hB σA σB p r₀]
      refine Finset.sum_le_sum fun c₀ _ ↦ ?_
      split_ifs <;> omega
    rw [blockF_eq]
    have hcomb :
        (∑ p : Fin H, if p < x then blockDist hB σA σB p i (Fin.last (H * B)) else 0) +
          blockDist hB σA σB x i j +
          (∑ p : Fin H, if x < p then blockDist hB σA σB p 0 j else 0) =
        ∑ p : Fin H, (if p < x then blockDist hB σA σB p i (Fin.last (H * B))
          else if p = x then blockDist hB σA σB x i j
          else blockDist hB σA σB p 0 j) := by
      have hmid : blockDist hB σA σB x i j =
          ∑ p : Fin H, if p = x then blockDist hB σA σB x i j else 0 := by
        simp [Finset.sum_ite_eq']
      rw [hmid, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rcases lt_trichotomy p x with hlt | rfl | hgt
      · simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
      · simp
      · simp [not_lt_of_gt hgt, ne_of_gt hgt, hgt]
    rw [hcomb]
    calc ∑ p : Fin H, (if p < x then blockDist hB σA σB p i (Fin.last (H * B))
            else if p = x then blockDist hB σA σB x i j else blockDist hB σA σB p 0 j)
        ≤ ∑ p : Fin H, ∑ r₀ : Fin (H * B), if rowColor σA r₀ = p then 1 else 0 :=
          Finset.sum_le_sum fun p _ ↦ by
            split_ifs with _ h2
            · exact hsum _ _ _
            · subst h2; exact hsum _ _ _
            · exact hsum _ _ _
      _ = ∑ r₀ : Fin (H * B), ∑ p : Fin H, if rowColor σA r₀ = p then 1 else 0 := Finset.sum_comm
      _ = ∑ _r₀ : Fin (H * B), 1 := Finset.sum_congr rfl fun r₀ _ ↦ by simp
      _ = H * B := by simp
  have h1 := hF_le q; have h2 := hF_le r
  rw [blockDelta_eq_sub]; omega

end BlockChar

end Papers.arxiv_2404_13486
