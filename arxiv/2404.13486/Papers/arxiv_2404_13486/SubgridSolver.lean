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

public import Papers.arxiv_2404_13486.SubgridGeometry

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Executable Local Subgrid Dynamic Program (Section 3.3)

This module formalizes the local dynamic programming algorithm for solving each subgrid instance in
Section 3.3 (`\label{sec43}`, `main.tex:597-636`) of Jaehyun Koo, *An Optimal MPC Algorithm for
Subunit-Monge Matrix Multiplication, with Applications to LIS* (`arXiv:2404.13486`).

## Main definitions

- `SubgridInstance`: local subgrid input consisting strictly of boundary invariant information
  (`topOpt`, `rightOpt`, `topDelta`, `rightDelta`) and non-invariant point maps (`rowInfo`,
  `colInfo`).
- `localRowStep`, `localColStep`, `argminRelative`, `localCellStep`, `sweepRow`, `solveSubgrid`:
  executable chain-invariant DP finding all interesting points in a subgrid `[r₀, r₁) × [c₀, c₁)`.

## Main results

- `localRowStep_eq_blockDelta_step`, `localColStep_eq_blockDelta_step`: local step increments match
  `blockDelta_row_step_eq` and `blockDelta_col_step_eq`.
- `argminRelative_eq_blockOpt`: minimizing the relative telescoping sum recovers `blockOpt`.
- `localCellStep_correct`, `sweepRow_correct`: cell-level and row-level chain invariants.
- `solveSubgrid_correct`: given exact boundary invariants and all points added by
  `PointAddedToSubgrid`, `solveSubgrid` outputs the exact set of interesting points in the subgrid.
-/

public section

namespace Papers.arxiv_2404_13486

section LocalSubgridDP

variable {H B : ℕ}

/-- Local subgrid instance input (`main.tex:597-621`) for a subgrid `[r₀, r₁) × [c₀, c₁)`
consisting strictly of:
1. Boundary `opt` values on the top row `r₀` and right column `c₁`,
2. Boundary adjacent-block differences `δ_{k, k+1}` at jumps along the top row and right column
   (invariant information), and
3. Partial maps `rowInfo` and `colInfo` giving `(color, partner)` only for points added by the
   procedure of `main.tex:627` (non-invariant information). -/
structure SubgridInstance (H n : ℕ) where
  /-- Top row boundary index `r₀`. -/
  r₀ : ℕ
  /-- Bottom row boundary index `r₁` (`r₀ ≤ r₁ ≤ n`). -/
  r₁ : ℕ
  /-- Left column boundary index `c₀`. -/
  c₀ : ℕ
  /-- Right column boundary index `c₁` (`c₀ ≤ c₁ ≤ n`). -/
  c₁ : ℕ
  /-- Boundary `opt(r₀, c)` along the top edge (`c ∈ [c₀..c₁]`). -/
  topOpt : Fin (n + 1) → Fin H
  /-- Boundary `opt(r, c₁)` along the right edge (`r ∈ [r₀..r₁]`). -/
  rightOpt : Fin (n + 1) → Fin H
  /-- Boundary `δ_{k, k+1}(r₀, c)` whenever `topOpt c ≤ k < topOpt (c + 1)`. -/
  topDelta : Fin (n + 1) → Fin H → ℤ
  /-- Boundary `δ_{k, k+1}(r, c₁)` whenever `rightOpt r ≤ k < rightOpt (r + 1)`. -/
  rightDelta : Fin (n + 1) → Fin H → ℤ
  /-- Non-invariant row information: `some (color, col)` if row `r`'s point was added. -/
  rowInfo : Fin n → Option (Fin H × Fin n)
  /-- Non-invariant column information: `some (color, row)` if column `c`'s point was added. -/
  colInfo : Fin n → Option (Fin H × Fin n)

/-- Step increment `δ_{k, k+1}(i + 1, j) - δ_{k, k+1}(i, j)` computed purely from `rowInfo i`
(`main.tex:608-613`, matching `blockDelta_row_step_eq`). -/
def localRowStep {n : ℕ} (rowInfo : Fin n → Option (Fin H × Fin n))
    (k : Fin H) (i : Fin n) (j : Fin (n + 1)) : ℤ :=
  match rowInfo i with
  | none => 0
  | some (s, v) =>
    if s.val = k.val then (if j.val ≤ v.val then 1 else 0)
    else if s.val = k.val + 1 then (if v.val < j.val then 1 else 0)
    else 0

/-- Step increment `δ_{k, k+1}(i, j + 1) - δ_{k, k+1}(i, j)` computed purely from `colInfo j`
(`main.tex:608-613`, matching `blockDelta_col_step_eq`). -/
def localColStep {n : ℕ} (colInfo : Fin n → Option (Fin H × Fin n))
    (k : Fin H) (i : Fin (n + 1)) (j : Fin n) : ℤ :=
  match colInfo j with
  | none => 0
  | some (s, u) =>
    if s.val = k.val then (if i.val ≤ u.val then 1 else 0)
    else if s.val = k.val + 1 then (if u.val < i.val then 1 else 0)
    else 0

/-- Agreement of `localRowStep` with `blockDelta_row_step_eq` whenever `rowInfo i` contains the
true point for rows of color `k` or `k + 1`. -/
theorem localRowStep_eq_blockDelta_step (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (rowInfo : Fin (H * B) → Option (Fin H × Fin (H * B)))
    {k k' : Fin H} (hkk' : k'.val = k.val + 1) (i : Fin (H * B)) (j : Fin (H * B + 1))
    (hvalid : ∀ p, rowInfo i = some p → p = (rowColor σA i, unionPerm hB σA σB i))
    (hpres : (rowColor σA i).val = k.val ∨ (rowColor σA i).val = k.val + 1 →
      rowInfo i = some (rowColor σA i, unionPerm hB σA σB i)) :
    localRowStep rowInfo k i j =
      blockDelta hB σA σB k k' i.succ j - blockDelta hB σA σB k k' i.castSucc j := by
  have hlt : k < k' := by change k.val < k'.val; omega
  rw [blockDelta_row_step_eq hB σA σB hlt i j]
  unfold localRowStep
  dsimp only
  by_cases hcol : (rowColor σA i).val = k.val ∨ (rowColor σA i).val = k.val + 1
  · rw [hpres hcol]
    rcases hcol with h1 | h1
    · have h2 : rowColor σA i = k := Fin.ext h1
      rw [h2]
      simp
    · have h2 : rowColor σA i = k' := Fin.ext (h1.trans hkk'.symm)
      rw [h2]
      have hne : k' ≠ k := fun h ↦ by have := congrArg Fin.val h; omega
      have hnotlt : ¬ k' < k := by change ¬ k'.val < k.val; omega
      simp [hne, hnotlt, hkk']
  · have hnot : (rowColor σA i).val ≠ k.val ∧ (rowColor σA i).val ≠ k.val + 1 := by
      push Not at hcol; exact hcol
    have hrhs :
        (if rowColor σA i < k then (0 : ℤ)
         else if rowColor σA i = k then (if j.val ≤ (unionPerm hB σA σB i).val then 1 else 0)
         else if rowColor σA i < k' then 1
         else if rowColor σA i = k' then (if (unionPerm hB σA σB i).val < j.val then 1 else 0)
         else 0) = 0 := by
      have h1 : rowColor σA i ≠ k := fun h ↦ hnot.1 (congrArg Fin.val h)
      have h2 : rowColor σA i ≠ k' := fun h ↦ hnot.2 ((congrArg Fin.val h).trans hkk')
      by_cases hlt' : rowColor σA i < k
      · simp [hlt']
      · have hnotlt : ¬ rowColor σA i < k' := by
          change ¬ (rowColor σA i).val < k'.val
          have : ¬ (rowColor σA i).val < k.val := hlt'
          omega
        simp [hlt', h1, hnotlt, h2]
    rw [hrhs]
    cases hr : rowInfo i with
    | none => rfl
    | some p =>
      have hp := hvalid p hr
      subst hp
      simp [hnot.1, hnot.2]

/-- Agreement of `localColStep` with `blockDelta_col_step_eq` whenever `colInfo j` contains the
true point for columns of color `k` or `k + 1`. -/
theorem localColStep_eq_blockDelta_step (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (colInfo : Fin (H * B) → Option (Fin H × Fin (H * B)))
    {k k' : Fin H} (hkk' : k'.val = k.val + 1) (i : Fin (H * B + 1)) (j : Fin (H * B))
    (hvalid : ∀ p, colInfo j = some p → p = (colColor σB j, (unionPerm hB σA σB).symm j))
    (hpres : (colColor σB j).val = k.val ∨ (colColor σB j).val = k.val + 1 →
      colInfo j = some (colColor σB j, (unionPerm hB σA σB).symm j)) :
    localColStep colInfo k i j =
      blockDelta hB σA σB k k' i j.succ - blockDelta hB σA σB k k' i j.castSucc := by
  have hlt : k < k' := by change k.val < k'.val; omega
  rw [blockDelta_col_step_eq hB σA σB hlt i j]
  unfold localColStep
  dsimp only
  by_cases hcol : (colColor σB j).val = k.val ∨ (colColor σB j).val = k.val + 1
  · rw [hpres hcol]
    rcases hcol with h1 | h1
    · have h2 : colColor σB j = k := Fin.ext h1
      rw [h2]
      simp
    · have h2 : colColor σB j = k' := Fin.ext (h1.trans hkk'.symm)
      rw [h2]
      have hne : k' ≠ k := fun h ↦ by have := congrArg Fin.val h; omega
      have hnotlt : ¬ k' < k := by change ¬ k'.val < k.val; omega
      simp [hne, hnotlt, hkk']
  · have hnot : (colColor σB j).val ≠ k.val ∧ (colColor σB j).val ≠ k.val + 1 := by
      push Not at hcol; exact hcol
    have hrhs :
        (if colColor σB j < k then (0 : ℤ)
         else if colColor σB j = k then
           (if i.val ≤ ((unionPerm hB σA σB).symm j).val then 1 else 0)
         else if colColor σB j < k' then 1
         else if colColor σB j = k' then
           (if ((unionPerm hB σA σB).symm j).val < i.val then 1 else 0)
         else 0) = 0 := by
      have h1 : colColor σB j ≠ k := fun h ↦ hnot.1 (congrArg Fin.val h)
      have h2 : colColor σB j ≠ k' := fun h ↦ hnot.2 ((congrArg Fin.val h).trans hkk')
      by_cases hlt' : colColor σB j < k
      · simp [hlt']
      · have hnotlt : ¬ colColor σB j < k' := by
          change ¬ (colColor σB j).val < k'.val
          have : ¬ (colColor σB j).val < k.val := hlt'
          omega
        simp [hlt', h1, hnotlt, h2]
    rw [hrhs]
    cases hc : colInfo j with
    | none => rfl
    | some p =>
      have hp := hvalid p hc
      subst hp
      simp [hnot.1, hnot.2]

/-- Pick the minimum block index in `[a, d]` minimizing the relative value
`v(q) = -∑_{a ≤ k < q} δ_{k, k+1}(r, c)` (`main.tex:606`). -/
def argminRelative {H : ℕ} (a d : Fin H) (δ : Fin H → ℤ) : Fin H :=
  let val : Fin H → ℤ := fun q ↦
    -∑ k : Fin H, if a ≤ k ∧ k < q then δ k else 0
  let rangeFin : Finset (Fin H) := Finset.univ.filter fun q : Fin H ↦ a ≤ q ∧ q ≤ d
  if hne : rangeFin.Nonempty then
    let m := rangeFin.inf' hne val
    Fin.find (fun q : Fin H ↦ a ≤ q ∧ q ≤ d ∧ val q = m) <| by
      rcases Finset.exists_mem_eq_inf' hne val with ⟨q, hq, hqm⟩
      simp only [rangeFin, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨q, hq.1, hq.2, hqm.symm⟩
  else a

/-- Correctness of `argminRelative`: if `a ≤ blockOpt r c ≤ d` and `δ k = δ_{k, k+1}(r, c)` for
all `a ≤ k < d`, then `argminRelative a d δ = blockOpt r c`. -/
theorem argminRelative_eq_blockOpt (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (r c : Fin (H * B + 1)) {a d : Fin H}
    (ha : a ≤ blockOpt hH hB σA σB r c) (hd : blockOpt hH hB σA σB r c ≤ d)
    (δ : Fin H → ℤ)
    (hδ : ∀ (k k' : Fin H), a ≤ k → k < d → k'.val = k.val + 1 →
      δ k = blockDelta hB σA σB k k' r c) :
    argminRelative a d δ = blockOpt hH hB σA σB r c := by
  have had : a ≤ d := le_trans ha hd
  have hval_eq : ∀ q : Fin H, a ≤ q → q ≤ d →
      (-∑ k : Fin H, if a ≤ k ∧ k < q then δ k else 0) =
      (blockF hB σA σB q r c : ℤ) - (blockF hB σA σB a r c : ℤ) := by
    intro q haq hqd
    have htele : ∀ t : ℕ, ∀ (q' : Fin H), a.val + t = q'.val → q' ≤ d →
        (∑ k : Fin H, if a ≤ k ∧ k < q' then δ k else 0) =
        (blockF hB σA σB a r c : ℤ) - (blockF hB σA σB q' r c : ℤ) := by
      intro t
      induction t with
      | zero =>
        intro q' hEq _
        have hqEq : q' = a := Fin.ext (by simpa using hEq.symm)
        subst hqEq
        have h0 : ∀ k : Fin H, ¬ (q' ≤ k ∧ k < q') := fun k h ↦ not_lt_of_ge h.1 h.2
        simp [h0]
      | succ t ih =>
        intro q' hEq hq'd
        have hlt : a.val + t < H := by have := q'.isLt; omega
        let k₀ : Fin H := ⟨a.val + t, hlt⟩
        have hk₀_le : a ≤ k₀ := by change a.val ≤ a.val + t; omega
        have hk₀_lt : k₀ < d := by
          have : q'.val ≤ d.val := hq'd
          change a.val + t < d.val; omega
        have hq'k₀ : q'.val = k₀.val + 1 := by simp [k₀]; omega
        have hsplit : (∑ k : Fin H, if a ≤ k ∧ k < q' then δ k else 0) =
            (∑ k : Fin H, if a ≤ k ∧ k < k₀ then δ k else 0) + δ k₀ := by
          have hsp : ∀ k : Fin H,
              (if a ≤ k ∧ k < q' then δ k else 0) =
              (if a ≤ k ∧ k < k₀ then δ k else 0) + (if k = k₀ then δ k₀ else 0) := by
            intro k
            by_cases hk : k = k₀
            · subst hk
              have h1 : a ≤ k₀ ∧ k₀ < q' := ⟨hk₀_le, by change k₀.val < q'.val; omega⟩
              simp [h1]
            · have hiff : (a ≤ k ∧ k < q') ↔ (a ≤ k ∧ k < k₀) := by
                have hne : k.val ≠ k₀.val := fun h ↦ hk (Fin.ext h)
                change (a.val ≤ k.val ∧ k.val < q'.val) ↔ (a.val ≤ k.val ∧ k.val < k₀.val)
                omega
              simp [hk, hiff]
          simp_rw [hsp]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k₀]
          simp
        rw [hsplit, ih k₀ rfl (le_of_lt hk₀_lt), hδ k₀ q' hk₀_le hk₀_lt hq'k₀, blockDelta_eq_sub]
        ring
    have := htele (q.val - a.val) q (Nat.add_sub_of_le haq) hqd
    linarith
  set rangeFin : Finset (Fin H) := Finset.univ.filter fun q : Fin H ↦ a ≤ q ∧ q ≤ d
  have hne : rangeFin.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, le_rfl, had⟩⟩
  set val : Fin H → ℤ := fun q ↦ -∑ k : Fin H, if a ≤ k ∧ k < q then δ k else 0
  set m := rangeFin.inf' hne val
  have hm_eq : m = (blockF hB σA σB (blockOpt hH hB σA σB r c) r c : ℤ) -
      (blockF hB σA σB a r c : ℤ) := by
    apply le_antisymm
    · have hmem : blockOpt hH hB σA σB r c ∈ rangeFin :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hd⟩
      calc m ≤ val (blockOpt hH hB σA σB r c) := Finset.inf'_le val hmem
        _ = _ := hval_eq (blockOpt hH hB σA σB r c) ha hd
    · refine Finset.le_inf' hne _ fun q hq ↦ ?_
      simp only [rangeFin, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      dsimp only [val]
      rw [hval_eq q hq.1 hq.2]
      have hle := blockF_blockOpt_le hH hB σA σB r c q
      omega
  unfold argminRelative
  dsimp only
  have hne' : (Finset.univ.filter fun q : Fin H ↦ a ≤ q ∧ q ≤ d).Nonempty := hne
  simp only [hne', ↓reduceDIte]
  have hfind := Fin.find_eq_iff (p := fun q : Fin H ↦ a ≤ q ∧ q ≤ d ∧ val q = m)
    (by rcases Finset.exists_mem_eq_inf' hne val with ⟨q, hq, hqm⟩
        simp only [rangeFin, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨q, hq.1, hq.2, hqm.symm⟩)
    (i := blockOpt hH hB σA σB r c)
  rw [hfind]
  refine ⟨⟨ha, hd, (hval_eq _ ha hd).trans hm_eq.symm⟩, ?_⟩
  rintro q hlt ⟨haq, hqd, hqm⟩
  have hltF := blockF_blockOpt_lt_of_lt hH hB σA σB r c hlt
  dsimp only [val] at hqm
  rw [hval_eq q haq hqd, hm_eq] at hqm
  omega

/-- Single-cell transition of the local subgrid DP (`main.tex:606-617`):
given the three upper/right neighbors `(opt_ul, opt_ur, opt_dr)` of cell `(r, c)` (corresponding
to `(r - 1, c)`, `(r - 1, c + 1)`, `(r, c + 1)`), the invariant differences `δ_top` on edge
`(r - 1, c) → (r - 1, c + 1)` and `δ_right` on edge `(r - 1, c + 1) → (r, c + 1)`, and the
non-invariant maps `rowInfo, colInfo`, computes:
1. `opt_dl = opt(r, c)`,
2. `δ_left` on the new edge `(r - 1, c) → (r, c)`, and
3. `δ_bot` on the new edge `(r, c) → (r, c + 1)`. -/
def localCellStep {n : ℕ}
    (rowInfo colInfo : Fin n → Option (Fin H × Fin n))
    (r_prev c_cur : Fin n)
    (opt_ul opt_ur opt_dr : Fin H)
    (δ_top δ_right : Fin H → ℤ) : Fin H × (Fin H → ℤ) × (Fin H → ℤ) :=
  let δ_ul : Fin H → ℤ := fun k ↦
    if k < opt_ur then δ_top k
    else δ_right k - localColStep colInfo k r_prev.castSucc c_cur
  let δ_dl : Fin H → ℤ := fun k ↦
    δ_ul k + localRowStep rowInfo k r_prev c_cur.castSucc
  let opt_dl := argminRelative opt_ul opt_dr δ_dl
  (opt_dl, δ_ul, δ_dl)

/-- Correctness of one local DP cell step (`main.tex:606-617`):
if the chain invariant holds at `(r_prev, c_cur)` and `rowInfo r_prev`, `colInfo c_cur` contain
any points of colors in `[opt(r_prev, c_cur), opt(r_prev + 1, c_cur + 1)]`, then `localCellStep`
produces the exact `blockOpt (r_prev + 1) c_cur` and exact `blockDelta` values needed to maintain
the chain invariant on both new edges! -/
theorem localCellStep_correct (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (rowInfo colInfo : Fin (H * B) → Option (Fin H × Fin (H * B)))
    (r_prev c_cur : Fin (H * B))
    (δ_top δ_right : Fin H → ℤ)
    (hRowValid : ∀ p, rowInfo r_prev = some p → p = (rowColor σA r_prev, unionPerm hB σA σB r_prev))
    (hColValid : ∀ p, colInfo c_cur = some p →
      p = (colColor σB c_cur, (unionPerm hB σA σB).symm c_cur))
    (hRowPres : ∀ k : Fin H,
      blockOpt hH hB σA σB r_prev.castSucc c_cur.castSucc ≤ k →
      k < blockOpt hH hB σA σB r_prev.succ c_cur.succ →
      ((rowColor σA r_prev).val = k.val ∨ (rowColor σA r_prev).val = k.val + 1) →
      rowInfo r_prev = some (rowColor σA r_prev, unionPerm hB σA σB r_prev))
    (hColPres : ∀ k : Fin H,
      blockOpt hH hB σA σB r_prev.castSucc c_cur.castSucc ≤ k →
      k < blockOpt hH hB σA σB r_prev.succ c_cur.succ →
      ((colColor σB c_cur).val = k.val ∨ (colColor σB c_cur).val = k.val + 1) →
      colInfo c_cur = some (colColor σB c_cur, (unionPerm hB σA σB).symm c_cur))
    (hTopInv : ∀ (k k' : Fin H),
      blockOpt hH hB σA σB r_prev.castSucc c_cur.castSucc ≤ k →
      k < blockOpt hH hB σA σB r_prev.castSucc c_cur.succ →
      k'.val = k.val + 1 →
      δ_top k = blockDelta hB σA σB k k' r_prev.castSucc c_cur.castSucc)
    (hRightInv : ∀ (k k' : Fin H),
      blockOpt hH hB σA σB r_prev.castSucc c_cur.succ ≤ k →
      k < blockOpt hH hB σA σB r_prev.succ c_cur.succ →
      k'.val = k.val + 1 →
      δ_right k = blockDelta hB σA σB k k' r_prev.castSucc c_cur.succ) :
    let res := localCellStep rowInfo colInfo r_prev c_cur
      (blockOpt hH hB σA σB r_prev.castSucc c_cur.castSucc)
      (blockOpt hH hB σA σB r_prev.castSucc c_cur.succ)
      (blockOpt hH hB σA σB r_prev.succ c_cur.succ)
      δ_top δ_right
    res.1 = blockOpt hH hB σA σB r_prev.succ c_cur.castSucc ∧
    (∀ (k k' : Fin H),
      blockOpt hH hB σA σB r_prev.castSucc c_cur.castSucc ≤ k →
      k < blockOpt hH hB σA σB r_prev.succ c_cur.castSucc →
      k'.val = k.val + 1 →
      res.2.1 k = blockDelta hB σA σB k k' r_prev.castSucc c_cur.castSucc) ∧
    (∀ (k k' : Fin H),
      blockOpt hH hB σA σB r_prev.succ c_cur.castSucc ≤ k →
      k < blockOpt hH hB σA σB r_prev.succ c_cur.succ →
      k'.val = k.val + 1 →
      res.2.2 k = blockDelta hB σA σB k k' r_prev.succ c_cur.castSucc) := by
  set a := blockOpt hH hB σA σB r_prev.castSucc c_cur.castSucc
  set b := blockOpt hH hB σA σB r_prev.castSucc c_cur.succ
  set c := blockOpt hH hB σA σB r_prev.succ c_cur.castSucc
  set d := blockOpt hH hB σA σB r_prev.succ c_cur.succ
  have hac : a ≤ c := lemma_opt1 hH hB σA σB r_prev c_cur.castSucc
  have hcd : c ≤ d := lemma_opt2 hH hB σA σB r_prev.succ c_cur
  have hδ_ul : ∀ (k k' : Fin H), a ≤ k → k < d → k'.val = k.val + 1 →
      (if k < b then δ_top k else δ_right k - localColStep colInfo k r_prev.castSucc c_cur) =
        blockDelta hB σA σB k k' r_prev.castSucc c_cur.castSucc := by
    intro k k' hak hkd hkk'
    by_cases hkb : k < b
    · simp only [hkb, ↓reduceIte]
      exact hTopInv k k' hak hkb hkk'
    · simp only [hkb, ↓reduceIte]
      have hbk : b ≤ k := le_of_not_gt hkb
      rw [hRightInv k k' hbk hkd hkk',
        localColStep_eq_blockDelta_step hB σA σB colInfo hkk' r_prev.castSucc c_cur hColValid
          (hColPres k hak hkd)]
      ring
  have hδ_dl : ∀ (k k' : Fin H), a ≤ k → k < d → k'.val = k.val + 1 →
      (if k < b then δ_top k else δ_right k - localColStep colInfo k r_prev.castSucc c_cur) +
        localRowStep rowInfo k r_prev c_cur.castSucc =
        blockDelta hB σA σB k k' r_prev.succ c_cur.castSucc := by
    intro k k' hak hkd hkk'
    rw [hδ_ul k k' hak hkd hkk',
      localRowStep_eq_blockDelta_step hB σA σB rowInfo hkk' r_prev c_cur.castSucc hRowValid
        (hRowPres k hak hkd)]
    ring
  dsimp only [localCellStep]
  refine ⟨?_, ?_, ?_⟩
  · exact argminRelative_eq_blockOpt hH hB σA σB r_prev.succ c_cur.castSucc hac hcd _ hδ_dl
  · intro k k' hak hkc hkk'
    exact hδ_ul k k' hak (lt_of_lt_of_le hkc hcd) hkk'
  · intro k k' hck hkd hkk'
    exact hδ_dl k k' (le_trans hac hck) hkd hkk'

/-- Sweep one full row `r_prev` from right (`c₁ - 1`) down to left (`c₀`), maintaining the
chain state `(rowOpt, topEdgeDelta)` and returning the updated row `opt`, updated edge `δ`, and
the list of interesting points found in row `r_prev`. -/
def sweepRow {n : ℕ}
    (rowInfo colInfo : Fin n → Option (Fin H × Fin n))
    (r_prev : Fin n) (c₀ : ℕ)
    (prevOpt : Fin (n + 1) → Fin H) (prevDelta : Fin (n + 1) → Fin H → ℤ)
    (rightOptVal : Fin H) (rightEdgeDelta : Fin H → ℤ) :
    ∀ (_steps : ℕ) (c_end : ℕ), c_end ≤ n →
      (Fin (n + 1) → Fin H) × (Fin (n + 1) → Fin H → ℤ) × List (Fin n × Fin n)
  | 0, _, _ => (fun _ ↦ rightOptVal, fun _ _ ↦ 0, [])
  | steps + 1, c_end, hce =>
    if hpos : c₀ < c_end then
      let c_cur : Fin n := ⟨c_end - 1, by omega⟩
      let opt_ul := prevOpt c_cur.castSucc
      let opt_ur := prevOpt c_cur.succ
      let res := localCellStep rowInfo colInfo r_prev c_cur
        opt_ul opt_ur rightOptVal (prevDelta c_cur.castSucc) rightEdgeDelta
      let opt_dl := res.1
      let δ_left := res.2.1
      let δ_bot := res.2.2
      let isInt := decide (opt_ul = opt_dl ∧ opt_ul = opt_ur ∧ opt_ul ≠ rightOptVal)
      let tail := sweepRow rowInfo colInfo r_prev c₀ prevOpt prevDelta opt_dl δ_left
        steps (c_end - 1) (by omega)
      (fun j ↦ if j.val = c_end then rightOptVal
        else if j.val = c_end - 1 then opt_dl else tail.1 j,
       fun j ↦ if j.val = c_end - 1 then δ_bot else tail.2.1 j,
       if isInt then (r_prev, c_cur) :: tail.2.2 else tail.2.2)
    else
      (fun j ↦ if j.val = c_end then rightOptVal else prevOpt j,
       fun _ _ ↦ 0, [])

/-- Correctness of `sweepRow`: sweeping row `r_prev` from `c_end` down by `steps` steps
(`c_end - steps = c₀`, `c₀ ≤ c_end ≤ c₁`) computes exact `blockOpt (r_prev + 1) j` for all
`c₀ ≤ j ≤ c_end`, exact `blockDelta` on all bottom edges `c₀ ≤ j < c_end`, and the exact list
of interesting points `(r_prev, c)` with `c₀ ≤ c < c_end`. -/
theorem sweepRow_correct (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (rowInfo colInfo : Fin (H * B) → Option (Fin H × Fin (H * B)))
    (r_prev : Fin (H * B)) (c₀ : ℕ)
    (prevOpt : Fin (H * B + 1) → Fin H) (prevDelta : Fin (H * B + 1) → Fin H → ℤ)
    (hRowValid : ∀ p, rowInfo r_prev = some p → p = (rowColor σA r_prev, unionPerm hB σA σB r_prev))
    (hColValid : ∀ c : Fin (H * B), ∀ p, colInfo c = some p →
      p = (colColor σB c, (unionPerm hB σA σB).symm c))
    (steps c_end : ℕ) (hce : c_end ≤ H * B) (hspan : c₀ + steps = c_end)
    (hPrevOpt : ∀ j : Fin (H * B + 1), c₀ ≤ j.val → j.val ≤ c_end →
      prevOpt j = blockOpt hH hB σA σB r_prev.castSucc j)
    (hPrevDelta : ∀ (j : Fin (H * B)) (k k' : Fin H), c₀ ≤ j.val → j.val < c_end →
      blockOpt hH hB σA σB r_prev.castSucc j.castSucc ≤ k →
      k < blockOpt hH hB σA σB r_prev.castSucc j.succ →
      k'.val = k.val + 1 →
      prevDelta j.castSucc k = blockDelta hB σA σB k k' r_prev.castSucc j.castSucc)
    (hRowPres : ∀ (c : Fin (H * B)) (k : Fin H), c₀ ≤ c.val → c.val < c_end →
      blockOpt hH hB σA σB r_prev.castSucc c.castSucc ≤ k →
      k < blockOpt hH hB σA σB r_prev.succ c.succ →
      ((rowColor σA r_prev).val = k.val ∨ (rowColor σA r_prev).val = k.val + 1) →
      rowInfo r_prev = some (rowColor σA r_prev, unionPerm hB σA σB r_prev))
    (hColPres : ∀ (c : Fin (H * B)) (k : Fin H), c₀ ≤ c.val → c.val < c_end →
      blockOpt hH hB σA σB r_prev.castSucc c.castSucc ≤ k →
      k < blockOpt hH hB σA σB r_prev.succ c.succ →
      ((colColor σB c).val = k.val ∨ (colColor σB c).val = k.val + 1) →
      colInfo c = some (colColor σB c, (unionPerm hB σA σB).symm c))
    (rightOptVal : Fin H) (rightEdgeDelta : Fin H → ℤ)
    (hRightOpt : rightOptVal = blockOpt hH hB σA σB r_prev.succ ⟨c_end, Nat.lt_succ_of_le hce⟩)
    (hRightDelta : ∀ (k k' : Fin H),
      blockOpt hH hB σA σB r_prev.castSucc ⟨c_end, Nat.lt_succ_of_le hce⟩ ≤ k →
      k < blockOpt hH hB σA σB r_prev.succ ⟨c_end, Nat.lt_succ_of_le hce⟩ →
      k'.val = k.val + 1 →
      rightEdgeDelta k = blockDelta hB σA σB k k' r_prev.castSucc ⟨c_end, Nat.lt_succ_of_le hce⟩) :
    let out := sweepRow rowInfo colInfo r_prev c₀ prevOpt prevDelta rightOptVal rightEdgeDelta
      steps c_end hce
    (∀ j : Fin (H * B + 1), c₀ ≤ j.val → j.val ≤ c_end →
      out.1 j = blockOpt hH hB σA σB r_prev.succ j) ∧
    (∀ (j : Fin (H * B)) (k k' : Fin H), c₀ ≤ j.val → j.val < c_end →
      blockOpt hH hB σA σB r_prev.succ j.castSucc ≤ k →
      k < blockOpt hH hB σA σB r_prev.succ j.succ →
      k'.val = k.val + 1 →
      out.2.1 j.castSucc k = blockDelta hB σA σB k k' r_prev.succ j.castSucc) ∧
    (∀ p : Fin (H * B) × Fin (H * B),
      p ∈ out.2.2 ↔ p.1 = r_prev ∧ c₀ ≤ p.2.val ∧ p.2.val < c_end ∧
        IsInteresting hH hB σA σB p.1 p.2) := by
  induction steps generalizing c_end rightOptVal rightEdgeDelta with
  | zero =>
    dsimp only [sweepRow]
    refine ⟨?_, ?_, ?_⟩
    · intro j hj1 hj2
      have hjEq : j = ⟨c_end, Nat.lt_succ_of_le hce⟩ := Fin.ext (by simp only; omega)
      rw [hjEq, hRightOpt]
    · intro j _ _ hj1 hj2; omega
    · intro p; simp only [List.not_mem_nil, false_iff]; rintro ⟨_, h1, h2, _⟩; omega
  | succ s ih =>
    have hpos : c₀ < c_end := by omega
    let c_cur : Fin (H * B) := ⟨c_end - 1, by omega⟩
    have hc_succ : c_cur.succ = ⟨c_end, Nat.lt_succ_of_le hce⟩ := Fin.ext (by simp [c_cur]; omega)
    have h_ul : prevOpt c_cur.castSucc = blockOpt hH hB σA σB r_prev.castSucc c_cur.castSucc :=
      hPrevOpt c_cur.castSucc (by simp [c_cur]; omega) (by simp [c_cur])
    have h_ur : prevOpt c_cur.succ = blockOpt hH hB σA σB r_prev.castSucc c_cur.succ :=
      hPrevOpt c_cur.succ (by simp [c_cur]; omega) (by simp [c_cur]; omega)
    have h_dr : rightOptVal = blockOpt hH hB σA σB r_prev.succ c_cur.succ := by
      rw [hRightOpt, hc_succ]
    have hstep := localCellStep_correct hH hB σA σB rowInfo colInfo r_prev c_cur
      (prevDelta c_cur.castSucc) rightEdgeDelta hRowValid (hColValid c_cur)
      (fun k hk1 hk2 hcol ↦ hRowPres c_cur k (by simp [c_cur]; omega) (by simp [c_cur]; omega)
        hk1 hk2 hcol)
      (fun k hk1 hk2 hcol ↦ hColPres c_cur k (by simp [c_cur]; omega) (by simp [c_cur]; omega)
        hk1 hk2 hcol)
      (fun k k' hk1 hk2 hkk' ↦ hPrevDelta c_cur k k' (by simp [c_cur]; omega)
        (by simp [c_cur]; omega) hk1 hk2 hkk')
      (fun k k' hk1 hk2 hkk' ↦ by
        rw [hc_succ] at hk1 hk2 ⊢
        exact hRightDelta k k' hk1 hk2 hkk')
    dsimp only at hstep
    rcases hstep with ⟨hopt_dl, hδ_left, hδ_bot⟩
    set res := localCellStep rowInfo colInfo r_prev c_cur
      (prevOpt c_cur.castSucc) (prevOpt c_cur.succ) rightOptVal
      (prevDelta c_cur.castSucc) rightEdgeDelta
    have hres_eq : res = localCellStep rowInfo colInfo r_prev c_cur
        (blockOpt hH hB σA σB r_prev.castSucc c_cur.castSucc)
        (blockOpt hH hB σA σB r_prev.castSucc c_cur.succ)
        (blockOpt hH hB σA σB r_prev.succ c_cur.succ)
        (prevDelta c_cur.castSucc) rightEdgeDelta := by
      simp only [res, h_ul, h_ur, h_dr]
    have hopt_dl' : res.1 = blockOpt hH hB σA σB r_prev.succ c_cur.castSucc := by
      rw [hres_eq]; exact hopt_dl
    have hδ_left' : ∀ (k k' : Fin H),
        blockOpt hH hB σA σB r_prev.castSucc c_cur.castSucc ≤ k →
        k < blockOpt hH hB σA σB r_prev.succ c_cur.castSucc →
        k'.val = k.val + 1 →
        res.2.1 k = blockDelta hB σA σB k k' r_prev.castSucc c_cur.castSucc := by
      rw [hres_eq]; exact hδ_left
    have hδ_bot' : ∀ (k k' : Fin H),
        blockOpt hH hB σA σB r_prev.succ c_cur.castSucc ≤ k →
        k < blockOpt hH hB σA σB r_prev.succ c_cur.succ →
        k'.val = k.val + 1 →
        res.2.2 k = blockDelta hB σA σB k k' r_prev.succ c_cur.castSucc := by
      rw [hres_eq]; exact hδ_bot
    have hce' : c_end - 1 ≤ H * B := by omega
    have htail := ih (c_end - 1) hce' (by omega)
      (fun j hj1 hj2 ↦ hPrevOpt j hj1 (by omega))
      (fun j k k' hj1 hj2 ↦ hPrevDelta j k k' hj1 (by omega))
      (fun c k hc1 hc2 ↦ hRowPres c k hc1 (by omega))
      (fun c k hc1 hc2 ↦ hColPres c k hc1 (by omega))
      res.1 res.2.1 hopt_dl' hδ_left'
    dsimp only [sweepRow]
    simp only [hpos, ↓reduceDIte]
    dsimp only at htail ⊢
    rcases htail with ⟨htOpt, htDelta, htList⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j hj1 hj2
      by_cases hjend : j.val = c_end
      · simp only [hjend, ↓reduceIte]
        have hjEq : j = ⟨c_end, Nat.lt_succ_of_le hce⟩ := Fin.ext hjend
        rw [hjEq, hRightOpt]
      · by_cases hjprev : j.val = c_end - 1
        · have hjne : c_end - 1 ≠ c_end := by omega
          simp only [hjprev, hjne, ↓reduceIte]
          have hjEq : j = c_cur.castSucc := Fin.ext hjprev
          rw [hjEq]; exact hopt_dl'
        · simp only [hjend, hjprev, ↓reduceIte]
          exact htOpt j hj1 (by omega)
    · intro j k k' hj1 hj2 hk1 hk2 hkk'
      by_cases hjprev : j.val = c_end - 1
      · simp only [Fin.val_castSucc, hjprev, ↓reduceIte]
        have hjEq : j = c_cur := Fin.ext hjprev
        subst hjEq
        exact hδ_bot' k k' hk1 hk2 hkk'
      · simp only [Fin.val_castSucc, hjprev, ↓reduceIte]
        exact htDelta j k k' hj1 (by omega) hk1 hk2 hkk'
    · intro p
      have hisInt : decide (prevOpt c_cur.castSucc = res.1 ∧
          prevOpt c_cur.castSucc = prevOpt c_cur.succ ∧ prevOpt c_cur.castSucc ≠ rightOptVal) =
          true ↔ IsInteresting hH hB σA σB r_prev c_cur := by
        rw [decide_eq_true_eq, h_ul, h_ur, h_dr, hopt_dl', isInteresting_iff]
      split_ifs with hcond
      · have hI : IsInteresting hH hB σA σB r_prev c_cur := hisInt.mp hcond
        rw [List.mem_cons, htList p]
        constructor
        · rintro (rfl | ⟨h1, h2, h3, h4⟩)
          · exact ⟨rfl, by simp; omega, by simp; omega, hI⟩
          · exact ⟨h1, h2, by omega, h4⟩
        · rintro ⟨h1, h2, h3, h4⟩
          by_cases hc : p.2 = c_cur
          · left; exact Prod.ext h1 hc
          · right
            have hne : p.2.val ≠ c_end - 1 := fun h ↦ hc (Fin.ext h)
            exact ⟨h1, h2, by omega, h4⟩
      · have hI : ¬ IsInteresting hH hB σA σB r_prev c_cur := fun h ↦ hcond (hisInt.mpr h)
        rw [htList p]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, by omega, h4⟩
        · rintro ⟨h1, h2, h3, h4⟩
          have hne : p.2 ≠ c_cur := by
            intro hc; exact hI (by rw [← h1, ← hc]; exact h4)
          have hnev : p.2.val ≠ c_end - 1 := fun h ↦ hne (Fin.ext h)
          exact ⟨h1, h2, by omega, h4⟩

/-- Full executable local subgrid solver (`main.tex:597-618`): sweeps rows `r_cur` from `r₀` up to
`r₁ - 1` using `sweepRow` and collects all interesting points in `[r₀, r₁) × [c₀, c₁)`. -/
def solveSubgridAux {n : ℕ} (inst : SubgridInstance H n)
    (curOpt : Fin (n + 1) → Fin H) (curDelta : Fin (n + 1) → Fin H → ℤ) :
    ∀ (rem : ℕ) (r_cur : ℕ), r_cur + rem ≤ n → inst.c₁ ≤ n → List (Fin n × Fin n)
  | 0, _, _, _ => []
  | rem + 1, r_cur, hr, hc₁ =>
    let r_prev : Fin n := ⟨r_cur, by omega⟩
    let rowOut := sweepRow inst.rowInfo inst.colInfo r_prev inst.c₀ curOpt curDelta
      (inst.rightOpt r_prev.succ) (inst.rightDelta r_prev.castSucc)
      (inst.c₁ - inst.c₀) inst.c₁ hc₁
    rowOut.2.2 ++ solveSubgridAux inst rowOut.1 rowOut.2.1 rem (r_cur + 1) (by omega) hc₁

/-- Top-level local subgrid solver (`main.tex:597-618`) given a `SubgridInstance H n` with
`r₀ ≤ r₁ ≤ n` and `c₀ ≤ c₁ ≤ n`. -/
def solveSubgrid {n : ℕ} (inst : SubgridInstance H n)
    (hr₁ : inst.r₁ ≤ n) (hr₀₁ : inst.r₀ ≤ inst.r₁) (hc₁ : inst.c₁ ≤ n) :
    List (Fin n × Fin n) :=
  solveSubgridAux inst inst.topOpt inst.topDelta (inst.r₁ - inst.r₀) inst.r₀ (by omega) hc₁

/-- Pierced-point correctness induction for `solveSubgridAux`: requires `rowInfo` only on
row-pierced rows and `colInfo` only on column-pierced columns inside the subgrid. -/
theorem solveSubgridAux_correct (hH : 0 < H) (hB : 0 < B)
    (σA σB : Equiv.Perm (Fin (H * B)))
    (inst : SubgridInstance H (H * B))
    (hc₀₁ : inst.c₀ ≤ inst.c₁) (hc₁ : inst.c₁ ≤ H * B)
    (hRowValid : ∀ r : Fin (H * B), ∀ p, inst.rowInfo r = some p →
      p = (rowColor σA r, unionPerm hB σA σB r))
    (hColValid : ∀ c : Fin (H * B), ∀ p, inst.colInfo c = some p →
      p = (colColor σB c, (unionPerm hB σA σB).symm c))
    (hRightOpt : ∀ r : Fin (H * B + 1), inst.r₀ ≤ r.val → r.val ≤ inst.r₁ →
      inst.rightOpt r = blockOpt hH hB σA σB r ⟨inst.c₁, Nat.lt_succ_of_le hc₁⟩)
    (hRightDelta : ∀ (r : Fin (H * B)) (k k' : Fin H), inst.r₀ ≤ r.val → r.val < inst.r₁ →
      blockOpt hH hB σA σB r.castSucc ⟨inst.c₁, Nat.lt_succ_of_le hc₁⟩ ≤ k →
      k < blockOpt hH hB σA σB r.succ ⟨inst.c₁, Nat.lt_succ_of_le hc₁⟩ →
      k'.val = k.val + 1 →
      inst.rightDelta r.castSucc k =
        blockDelta hB σA σB k k' r.castSucc ⟨inst.c₁, Nat.lt_succ_of_le hc₁⟩)
    (hRowPres : ∀ (r c : Fin (H * B)) (k : Fin H),
      inst.r₀ ≤ r.val → r.val < inst.r₁ → inst.c₀ ≤ c.val → c.val < inst.c₁ →
      blockOpt hH hB σA σB r.castSucc c.castSucc ≤ k →
      k < blockOpt hH hB σA σB r.succ c.succ →
      ((rowColor σA r).val = k.val ∨ (rowColor σA r).val = k.val + 1) →
      inst.rowInfo r = some (rowColor σA r, unionPerm hB σA σB r))
    (hColPres : ∀ (r c : Fin (H * B)) (k : Fin H),
      inst.r₀ ≤ r.val → r.val < inst.r₁ → inst.c₀ ≤ c.val → c.val < inst.c₁ →
      blockOpt hH hB σA σB r.castSucc c.castSucc ≤ k →
      k < blockOpt hH hB σA σB r.succ c.succ →
      ((colColor σB c).val = k.val ∨ (colColor σB c).val = k.val + 1) →
      inst.colInfo c = some (colColor σB c, (unionPerm hB σA σB).symm c))
    (rem r_cur : ℕ) (hrc : r_cur + rem ≤ H * B)
    (hlo : inst.r₀ ≤ r_cur) (hhi : r_cur + rem = inst.r₁)
    (curOpt : Fin (H * B + 1) → Fin H) (curDelta : Fin (H * B + 1) → Fin H → ℤ)
    (hCurOpt : ∀ j : Fin (H * B + 1), inst.c₀ ≤ j.val → j.val ≤ inst.c₁ →
      curOpt j = blockOpt hH hB σA σB ⟨r_cur, by omega⟩ j)
    (hCurDelta : ∀ (j : Fin (H * B)) (k k' : Fin H), inst.c₀ ≤ j.val → j.val < inst.c₁ →
      blockOpt hH hB σA σB ⟨r_cur, by omega⟩ j.castSucc ≤ k →
      k < blockOpt hH hB σA σB ⟨r_cur, by omega⟩ j.succ →
      k'.val = k.val + 1 →
      curDelta j.castSucc k = blockDelta hB σA σB k k' ⟨r_cur, by omega⟩ j.castSucc) :
    ∀ p : Fin (H * B) × Fin (H * B),
      p ∈ solveSubgridAux inst curOpt curDelta rem r_cur hrc hc₁ ↔
        r_cur ≤ p.1.val ∧ p.1.val < inst.r₁ ∧ inst.c₀ ≤ p.2.val ∧ p.2.val < inst.c₁ ∧
        IsInteresting hH hB σA σB p.1 p.2 := by
  induction rem generalizing r_cur curOpt curDelta with
  | zero =>
    intro p
    simp only [solveSubgridAux, List.not_mem_nil, false_iff]
    rintro ⟨h1, h2, _⟩; omega
  | succ rem' ih =>
    let r_prev : Fin (H * B) := ⟨r_cur, by omega⟩
    have hr_cs : r_prev.castSucc = ⟨r_cur, by omega⟩ := Fin.ext rfl
    have hr_sc : r_prev.succ = ⟨r_cur + 1, by omega⟩ := Fin.ext rfl
    have hrow := sweepRow_correct hH hB σA σB inst.rowInfo inst.colInfo r_prev inst.c₀
      curOpt curDelta (hRowValid r_prev) hColValid (inst.c₁ - inst.c₀) inst.c₁ hc₁
      (Nat.add_sub_of_le hc₀₁)
      (fun j hj1 hj2 ↦ hr_cs ▸ hCurOpt j hj1 hj2)
      (fun j k k' hj1 hj2 hk1 hk2 hkk' ↦
        hr_cs ▸ hCurDelta j k k' hj1 hj2 (hr_cs ▸ hk1) (hr_cs ▸ hk2) hkk')
      (fun c k hc1 hc2 hk1 hk2 hcol ↦
        hRowPres r_prev c k (by simp [r_prev]; omega) (by simp [r_prev]; omega)
          hc1 hc2 hk1 hk2 hcol)
      (fun c k hc1 hc2 hk1 hk2 hcol ↦
        hColPres r_prev c k (by simp [r_prev]; omega) (by simp [r_prev]; omega)
          hc1 hc2 hk1 hk2 hcol)
      (inst.rightOpt r_prev.succ) (inst.rightDelta r_prev.castSucc)
      (hRightOpt r_prev.succ (by simp [r_prev]; omega) (by simp [r_prev]; omega))
      (fun k k' hk1 hk2 hkk' ↦
        hRightDelta r_prev k k' (by simp [r_prev]; omega) (by simp [r_prev]; omega) hk1 hk2 hkk')
    dsimp only at hrow
    rcases hrow with ⟨hNextOpt, hNextDelta, hRowList⟩
    let rowOut := sweepRow inst.rowInfo inst.colInfo r_prev inst.c₀ curOpt curDelta
      (inst.rightOpt r_prev.succ) (inst.rightDelta r_prev.castSucc)
      (inst.c₁ - inst.c₀) inst.c₁ hc₁
    have htail := ih (r_cur + 1) (by omega) (by omega) (by omega) rowOut.1 rowOut.2.1
      (fun j hj1 hj2 ↦ by rw [← hr_sc]; exact hNextOpt j hj1 hj2)
      (fun j k k' hj1 hj2 hk1 hk2 hkk' ↦ by
        rw [← hr_sc]; exact hNextDelta j k k' hj1 hj2 (hr_sc ▸ hk1) (hr_sc ▸ hk2) hkk')
    intro p
    simp only [solveSubgridAux, List.mem_append]
    rw [hRowList p, htail p]
    constructor
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩)
      · exact ⟨by rw [h1], by rw [h1]; simp [r_prev]; omega, h2, h3, h4⟩
      · exact ⟨by omega, h2, h3, h4, h5⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      by_cases hr : p.1 = r_prev
      · exact Or.inl ⟨hr, h3, h4, h5⟩
      · have hne : p.1.val ≠ r_cur := fun h ↦ hr (Fin.ext h)
        exact Or.inr ⟨by omega, h2, h3, h4, h5⟩

/-- **Correctness of the Local Subgrid DP (`main.tex:597-618, 636`)**:
for any subgrid `(I, J)` of side length `G`, if `inst` is populated with the boundary `opt` and
`δ_{k, k+1}` invariant information (from Section 3.2) and the non-invariant points added to
subgrid `(I, J)` by `PointAddedToSubgrid` (Section 3.3, `main.tex:627`), then `solveSubgrid`
outputs the **exact** set of interesting points in subgrid `(I, J)`. -/
theorem solveSubgrid_correct (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (G I J : ℕ) (inst : SubgridInstance H (H * B))
    (hr₀ : inst.r₀ = (subgridBound (H * B) G I).val)
    (hr₁ : inst.r₁ = (subgridBound (H * B) G (I + 1)).val)
    (hc₀ : inst.c₀ = (subgridBound (H * B) G J).val)
    (hc₁ : inst.c₁ = (subgridBound (H * B) G (J + 1)).val)
    (hTopOpt : ∀ j : Fin (H * B + 1), inst.c₀ ≤ j.val → j.val ≤ inst.c₁ →
      inst.topOpt j = blockOpt hH hB σA σB (subgridBound (H * B) G I) j)
    (hTopDelta : ∀ (j : Fin (H * B)) (k k' : Fin H), inst.c₀ ≤ j.val → j.val < inst.c₁ →
      blockOpt hH hB σA σB (subgridBound (H * B) G I) j.castSucc ≤ k →
      k < blockOpt hH hB σA σB (subgridBound (H * B) G I) j.succ →
      k'.val = k.val + 1 →
      inst.topDelta j.castSucc k =
        blockDelta hB σA σB k k' (subgridBound (H * B) G I) j.castSucc)
    (hRightOpt : ∀ r : Fin (H * B + 1), inst.r₀ ≤ r.val → r.val ≤ inst.r₁ →
      inst.rightOpt r = blockOpt hH hB σA σB r (subgridBound (H * B) G (J + 1)))
    (hRightDelta : ∀ (r : Fin (H * B)) (k k' : Fin H), inst.r₀ ≤ r.val → r.val < inst.r₁ →
      blockOpt hH hB σA σB r.castSucc (subgridBound (H * B) G (J + 1)) ≤ k →
      k < blockOpt hH hB σA σB r.succ (subgridBound (H * B) G (J + 1)) →
      k'.val = k.val + 1 →
      inst.rightDelta r.castSucc k =
        blockDelta hB σA σB k k' r.castSucc (subgridBound (H * B) G (J + 1)))
    (hRowValid : ∀ r : Fin (H * B), ∀ p, inst.rowInfo r = some p →
      p = (rowColor σA r, unionPerm hB σA σB r))
    (hColValid : ∀ c : Fin (H * B), ∀ p, inst.colInfo c = some p →
      p = (colColor σB c, (unionPerm hB σA σB).symm c))
    (hRowPop : ∀ r : Fin (H * B), PointAddedToSubgrid hH hB σA σB G r I J →
      inst.rowInfo r = some (rowColor σA r, unionPerm hB σA σB r))
    (hColPop : ∀ r : Fin (H * B), PointAddedToSubgrid hH hB σA σB G r I J →
      inst.colInfo (unionPerm hB σA σB r) = some (colColor σB (unionPerm hB σA σB r), r)) :
    have hr₁_le : inst.r₁ ≤ H * B := by rw [hr₁, subgridBound_val]; exact min_le_right _ _
    have hr₀₁ : inst.r₀ ≤ inst.r₁ := by
      rw [hr₀, hr₁, subgridBound_val, subgridBound_val]
      exact min_le_min_right _ (Nat.mul_le_mul_right G (Nat.le_succ I))
    have hc₁_le : inst.c₁ ≤ H * B := by rw [hc₁, subgridBound_val]; exact min_le_right _ _
    ∀ p : Fin (H * B) × Fin (H * B),
      p ∈ solveSubgrid inst hr₁_le hr₀₁ hc₁_le ↔
        InSubgrid G I J p.1 p.2 ∧ IsInteresting hH hB σA σB p.1 p.2 := by
  have hr₁_le : inst.r₁ ≤ H * B := by rw [hr₁, subgridBound_val]; exact min_le_right _ _
  have hr₀₁ : inst.r₀ ≤ inst.r₁ := by
    rw [hr₀, hr₁, subgridBound_val, subgridBound_val]
    exact min_le_min_right _ (Nat.mul_le_mul_right G (Nat.le_succ I))
  have hc₀₁ : inst.c₀ ≤ inst.c₁ := by
    rw [hc₀, hc₁, subgridBound_val, subgridBound_val]
    exact min_le_min_right _ (Nat.mul_le_mul_right G (Nat.le_succ J))
  have hc₁_le : inst.c₁ ≤ H * B := by rw [hc₁, subgridBound_val]; exact min_le_right _ _
  have hin_iff : ∀ r c : Fin (H * B),
      InSubgrid G I J r c ↔
        inst.r₀ ≤ r.val ∧ r.val < inst.r₁ ∧ inst.c₀ ≤ c.val ∧ c.val < inst.c₁ := by
    intro r c
    rw [inSubgrid_iff, hr₀, hr₁, hc₀, hc₁, subgridBound_val, subgridBound_val, subgridBound_val,
      subgridBound_val]
    have hrlt : r.val < H * B := r.isLt
    have hclt : c.val < H * B := c.isLt
    omega
  have hAux := solveSubgridAux_correct hH hB σA σB inst hc₀₁ hc₁_le hRowValid hColValid
    (fun r h1 h2 ↦ by
      have hcEq : (⟨inst.c₁, Nat.lt_succ_of_le hc₁_le⟩ : Fin (H * B + 1)) =
          subgridBound (H * B) G (J + 1) := Fin.ext hc₁
      rw [hcEq]; exact hRightOpt r h1 h2)
    (fun r k k' h1 h2 hk1 hk2 hkk' ↦ by
      have hcEq : (⟨inst.c₁, Nat.lt_succ_of_le hc₁_le⟩ : Fin (H * B + 1)) =
          subgridBound (H * B) G (J + 1) := Fin.ext hc₁
      rw [hcEq] at hk1 hk2 ⊢
      exact hRightDelta r k k' h1 h2 hk1 hk2 hkk')
    (fun r c k hr1 hr2 hc1 hc2 hk1 hk2 hcol ↦ by
      have hkt : k.val + 1 < H := by
        have hlt : k.val < (blockOpt hH hB σA σB r.succ c.succ).val := hk2
        have h2 := (blockOpt hH hB σA σB r.succ c.succ).isLt; omega
      have hpierced : IsPierced hH hB σA σB k r c :=
        (isPierced_iff hH hB σA σB k r c).mpr ⟨hk1, hk2⟩
      have hin : InSubgrid G I J r c := (hin_iff r c).mpr ⟨hr1, hr2, hc1, hc2⟩
      exact hRowPop r ((pointAddedToSubgrid_iff hH hB σA σB G r I J).mpr
        ⟨k, hkt, hcol, Or.inl ((rowPiercedInSubgrid_def hH hB σA σB G k I J r).mpr
          ⟨c, hin, hpierced⟩)⟩))
    (fun r c k hr1 hr2 hc1 hc2 hk1 hk2 hcol ↦ by
      have hkt : k.val + 1 < H := by
        have hlt : k.val < (blockOpt hH hB σA σB r.succ c.succ).val := hk2
        have h2 := (blockOpt hH hB σA σB r.succ c.succ).isLt; omega
      have hpierced : IsPierced hH hB σA σB k r c :=
        (isPierced_iff hH hB σA σB k r c).mpr ⟨hk1, hk2⟩
      have hin : InSubgrid G I J r c := (hin_iff r c).mpr ⟨hr1, hr2, hc1, hc2⟩
      set r_c := (unionPerm hB σA σB).symm c
      have hrc_eq : unionPerm hB σA σB r_c = c := Equiv.apply_symm_apply _ c
      have hcol_eq : rowColor σA r_c = colColor σB c := by
        have := colColor_unionPerm hB σA σB r_c
        rw [hrc_eq] at this; exact this.symm
      have hpop := hColPop r_c ((pointAddedToSubgrid_iff hH hB σA σB G r_c I J).mpr
        ⟨k, hkt, hcol_eq ▸ hcol, Or.inr ((colPiercedInSubgrid_def hH hB σA σB G k I J _).mpr
          ⟨r, hrc_eq.symm ▸ hin, hrc_eq.symm ▸ hpierced⟩)⟩)
      simpa [hrc_eq] using hpop)
    (inst.r₁ - inst.r₀) inst.r₀ (by omega) le_rfl (Nat.add_sub_of_le hr₀₁)
    inst.topOpt inst.topDelta
    (fun j hj1 hj2 ↦ by
      have hrEq : (⟨inst.r₀, by omega⟩ : Fin (H * B + 1)) = subgridBound (H * B) G I := Fin.ext hr₀
      rw [hrEq]; exact hTopOpt j hj1 hj2)
    (fun j k k' hj1 hj2 hk1 hk2 hkk' ↦ by
      have hrEq : (⟨inst.r₀, by omega⟩ : Fin (H * B + 1)) = subgridBound (H * B) G I := Fin.ext hr₀
      rw [hrEq] at hk1 hk2 ⊢
      exact hTopDelta j k k' hj1 hj2 hk1 hk2 hkk')
  dsimp only
  intro p
  unfold solveSubgrid
  rw [hAux p, hin_iff p.1 p.2]
  tauto

end LocalSubgridDP

end Papers.arxiv_2404_13486
