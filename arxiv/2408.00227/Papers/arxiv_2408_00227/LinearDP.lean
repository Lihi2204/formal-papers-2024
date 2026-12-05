module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joy Z. Wan, "Finding a Shortest $M$-link
   Path in a Monge Directed Acyclic Graph", arXiv:2408.00227, https://arxiv.org/abs/2408.00227.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00227.Defs
public import Papers.arxiv_2408_00227.ParametricSearch
public import Papers.arxiv_2408_00227.SMAWK

import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Concave Dynamic Programming and Optimal SPT Computation

This module builds Wilber's (1988) linear-time 1D concave dynamic programming algorithm
(`wilberDist`) on top of `smawkColMin`, together with:

* `computeOptParents`: minimal ($\pi_s^{\min}$) and maximal ($\pi_s^{\max}$) optimal parents
  in $O(N - s + 1)$ time and space (Section 3, lines 599–606);
* `computeParamDMin`, `computeParamDMax`: $d_s^{\min}(\lambda, N)$ and
  $d_s^{\max}(\lambda, N)$ in $O(N - s + 1)$ time and space (Section 4, lines 660–675);
* `reconstructPathCostM`: linear-time construction of a shortest $M$-link $s$-$N$ path from
  any $\lambda \in \Lambda_s(M, N)$ (Section 4, lines 678–696).
-/

namespace Papers.arxiv_2408_00227

open Cslib.Algorithms.Lean

public section

variable {s N : ℕ}

/-! ### Contiguous Integer Range Helpers -/

/-- Strictly increasing list `[lo, lo + 1, ..., hi]` (empty when `hi < lo`). -/
def rangeList (lo hi : ℕ) : List ℕ :=
  if lo ≤ hi then (List.range (hi - lo + 1)).map (· + lo) else []

/-- Strictly increasing array `#[lo, lo + 1, ..., hi]` (empty when `hi < lo`). -/
def rangeArray (lo hi : ℕ) : Array ℕ :=
  (rangeList lo hi).toArray

theorem rangeList_length (lo hi : ℕ) :
    (rangeList lo hi).length = if lo ≤ hi then hi - lo + 1 else 0 := by
  unfold rangeList
  split_ifs <;> simp

theorem rangeList_length_of_le {lo hi : ℕ} (h : lo ≤ hi) :
    (rangeList lo hi).length = hi - lo + 1 := by
  simp [rangeList_length, h]

theorem mem_rangeList_iff {lo hi x : ℕ} :
    x ∈ rangeList lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  unfold rangeList
  split_ifs with h
  · simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨x - lo, by omega, by omega⟩
  · simp only [List.not_mem_nil, false_iff]; omega

theorem rangeList_pairwise_lt (lo hi : ℕ) : (rangeList lo hi).Pairwise (· < ·) := by
  unfold rangeList
  split_ifs with h
  · rw [List.pairwise_map]
    refine List.Pairwise.imp (fun {a b} hab ↦ Nat.add_lt_add_right hab lo) ?_
    exact List.pairwise_lt_range
  · exact List.Pairwise.nil

theorem rangeArray_size (lo hi : ℕ) :
    (rangeArray lo hi).size = if lo ≤ hi then hi - lo + 1 else 0 := by
  simp [rangeArray, rangeList_length]

theorem rangeArray_size_of_le {lo hi : ℕ} (h : lo ≤ hi) :
    (rangeArray lo hi).size = hi - lo + 1 := by
  simp [rangeArray_size, h]

theorem rangeArray_toList (lo hi : ℕ) : (rangeArray lo hi).toList = rangeList lo hi := by
  simp [rangeArray]

theorem rangeArray_pairwise_lt (lo hi : ℕ) : (rangeArray lo hi).toList.Pairwise (· < ·) := by
  rw [rangeArray_toList]
  exact rangeList_pairwise_lt lo hi

theorem mem_rangeArray_toList_iff {lo hi x : ℕ} :
    x ∈ (rangeArray lo hi).toList ↔ lo ≤ x ∧ x ≤ hi := by
  rw [rangeArray_toList]
  exact mem_rangeList_iff

theorem rangeArray_getElem {lo hi k : ℕ} (hk : k < (rangeArray lo hi).size) :
    (rangeArray lo hi)[k]'hk = lo + k := by
  have hle : lo ≤ hi := by
    by_contra h
    simp [rangeArray_size, h] at hk
  have hk' : k < hi - lo + 1 := by simpa [rangeArray_size_of_le hle] using hk
  simp [rangeArray, rangeList, hle, Nat.add_comm]

/-! ### Wilber's Linear-Time 1D Concave Dynamic Programming (`wilberDist`) -/

/-- Scan `k` from `0` up to `hVals.size` to locate the smallest index where
`hVals[k] < gVals[k + 1]`, or `none` if `gVals[k + 1] ≤ hVals[k]` for all `k`. -/
noncomputable def findFirstStrict (gVals hVals : Array ℝ) (k : ℕ) : CostM (Option ℕ) :=
  if hk : k < hVals.size then
    if hlt : k + 1 < gVals.size then
      if @Decidable.decide (hVals[k] < gVals[k + 1]) (Classical.dec _) then do
        CostM.tickBoth 1 1
        pure (some k)
      else do
        CostM.tickBoth 1 1
        findFirstStrict gVals hVals (k + 1)
    else do
      CostM.tickBoth 1 1
      pure none
  else do
    CostM.tickBoth 1 1
    pure none
termination_by hVals.size - k

private theorem findFirstStrict_cost (gVals hVals : Array ℝ) (k : ℕ) :
    (findFirstStrict gVals hVals k).time.steps ≤ hVals.size - k + 1 ∧
    (findFirstStrict gVals hVals k).time.space ≤ 1 := by
  induction hmeas : hVals.size - k using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    unfold findFirstStrict
    by_cases hk : k < hVals.size
    · simp only [hk, dite_true]
      by_cases hlt : k + 1 < gVals.size
      · simp only [hlt, dite_true]
        split_ifs
        · simp
        · simp only [CostM.steps_bind, CostM.steps_tickBoth,
            CostM.space_bind, CostM.space_tickBoth]
          have h := ih (hVals.size - (k + 1)) (by omega) (k + 1) rfl
          omega
      · simp [hlt]
    · simp [hk]

private theorem findFirstStrict_spec (gVals hVals : Array ℝ)
    (hsz : hVals.size + 1 = gVals.size) (k : ℕ) :
    match (findFirstStrict gVals hVals k).ret with
    | none =>
      ∀ t, k ≤ t → ∀ ht : t < hVals.size, gVals[t + 1]'(by rw [← hsz]; omega) ≤ hVals[t]'ht
    | some idx =>
      k ≤ idx ∧ ∃ hidx : idx < hVals.size,
        hVals[idx]'hidx < gVals[idx + 1]'(by rw [← hsz]; omega) ∧
        ∀ (t : ℕ) (_ : k ≤ t) (ht : t < idx),
          gVals[t + 1]'(by rw [← hsz]; omega) ≤ hVals[t]'(by omega) := by
  induction hmeas : hVals.size - k using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    unfold findFirstStrict
    by_cases hk : k < hVals.size
    · have hlt : k + 1 < gVals.size := by omega
      simp only [hk, hlt, dite_true]
      by_cases hcmp : hVals[k] < gVals[k + 1]
      · have hd : @Decidable.decide (hVals[k] < gVals[k + 1]) (Classical.dec _) = true := by
          simp [hcmp]
        simp only [hd, ite_true, TimeM.ret_bind, TimeM.ret_pure]
        exact ⟨le_rfl, hk, hcmp, fun t h1 h2 ↦ absurd h1 (not_le_of_gt h2)⟩
      · have hd : @Decidable.decide (hVals[k] < gVals[k + 1]) (Classical.dec _) = false := by
          simp [hcmp]
        simp only [hd, Bool.false_eq_true, ite_false, TimeM.ret_bind]
        have hih := ih (hVals.size - (k + 1)) (by omega) (k + 1) rfl
        cases hres : (findFirstStrict gVals hVals (k + 1)).ret with
        | none =>
          rw [hres] at hih
          intro t hkt ht
          rcases eq_or_lt_of_le hkt with rfl | hgt
          · exact le_of_not_gt hcmp
          · exact hih t (by omega) ht
        | some idx =>
          rw [hres] at hih
          rcases hih with ⟨h1, hidx, hlt', hprev⟩
          refine ⟨by omega, hidx, hlt', fun t hkt htidx ↦ ?_⟩
          rcases eq_or_lt_of_le hkt with rfl | hgt
          · exact le_of_not_gt hcmp
          · exact hprev t (by omega) htidx
    · simp only [hk, dite_false, TimeM.ret_bind, TimeM.ret_pure]
      intro t hkt ht
      omega

/-- Safe array lookup at shifted index `i - base`, returning `0` out of bounds. -/
def shiftedGet (arr : Array ℝ) (base i : ℕ) : ℝ :=
  if h : i - base < arr.size then arr[i - base] else 0

theorem shiftedGet_eq {arr : Array ℝ} {base i : ℕ} (h : i - base < arr.size) :
    shiftedGet arr base i = arr[i - base]'h := by
  simp [shiftedGet, h]

/-- Append the first `cnt` elements of `src` to `dst` in `O(cnt)` steps. -/
def appendPrefix (dst src : Array ℝ) (cnt : ℕ) : CostM (Array ℝ) := do
  let out := Array.ofFn (fun i : Fin (dst.size + cnt) ↦
    if h : i.val < dst.size then dst[i.val]
    else if h2 : i.val - dst.size < src.size then src[i.val - dst.size]
    else 0)
  CostM.tickBoth (cnt + 1) (dst.size + cnt + src.size)
  pure out

private theorem appendPrefix_size (dst src : Array ℝ) (cnt : ℕ) :
    (appendPrefix dst src cnt).ret.size = dst.size + cnt := by
  simp [appendPrefix]

private theorem appendPrefix_steps (dst src : Array ℝ) (cnt : ℕ) :
    (appendPrefix dst src cnt).time.steps = cnt + 1 := by
  simp [appendPrefix]

private theorem appendPrefix_space (dst src : Array ℝ) (cnt : ℕ) :
    (appendPrefix dst src cnt).time.space = dst.size + cnt + src.size := by
  simp [appendPrefix]

private theorem appendPrefix_getElem_lt {dst src : Array ℝ} {cnt i : ℕ}
    (hi : i < dst.size) :
    (appendPrefix dst src cnt).ret[i]'(by rw [appendPrefix_size]; omega) = dst[i] := by
  simp [appendPrefix, hi]

private theorem appendPrefix_getElem_ge {dst src : Array ℝ} {cnt i : ℕ}
    (h1 : dst.size ≤ i) (h2 : i < dst.size + cnt) (h3 : i - dst.size < src.size) :
    (appendPrefix dst src cnt).ret[i]'(by rw [appendPrefix_size]; omega) = src[i - dst.size] := by
  have hnot : ¬ i < dst.size := by omega
  simp [appendPrefix, hnot, h3]

/-- Main loop of Wilber's (1988) linear-time 1D concave DP on `G : MongeDAG s N`.
Maintains frontier indices `s ≤ c ≤ r ≤ N` and prefix distance array `F` of size `r - s + 1`. -/
noncomputable def wilberLoop (G : MongeDAG s N) (c r : ℕ) (F : Array ℝ) : CostM (Array ℝ) :=
  if h : r < N ∧ c ≤ r then do
    let L := r - c + 1
    let p := min (r + L) N
    let rows1 := rangeList c r
    let cols1 := rangeArray (r + 1) p
    let gIdx ← CostM.withLiveSpace F.size
      (smawkColMin .first (fun i j ↦ shiftedGet F s i + G.c i j) rows1 cols1)
    let gVals : Array ℝ := Array.ofFn (fun k : Fin (p - r) ↦
      let i := if hk : k.val < gIdx.size then gIdx[k.val] else c
      shiftedGet F s i + G.c i (r + 1 + k.val))
    CostM.tickBoth (p - r + 1) (F.size + gIdx.size + gVals.size)
    if hp : r + 1 < p then do
      let rows2 := rangeList (r + 1) (p - 1)
      let cols2 := rangeArray (r + 2) p
      let hIdx ← CostM.withLiveSpace (F.size + gVals.size)
        (smawkColMin .first (fun i j ↦ shiftedGet gVals (r + 1) i + G.c i j) rows2 cols2)
      let hVals : Array ℝ := Array.ofFn (fun k : Fin (p - r - 1) ↦
        let i := if hk : k.val < hIdx.size then hIdx[k.val] else r + 1
        shiftedGet gVals (r + 1) i + G.c i (r + 2 + k.val))
      CostM.tickBoth (p - r) (F.size + gVals.size + hIdx.size + hVals.size)
      let firstBetter ← CostM.withLiveSpace (F.size + gVals.size + hVals.size)
        (findFirstStrict gVals hVals 0)
      match firstBetter with
      | none => do
        let F' ← appendPrefix F gVals (p - r)
        wilberLoop G c p F'
      | some idx =>
        if hidx : idx < hVals.size then do
          let F1 ← CostM.withLiveSpace hVals.size (appendPrefix F gVals (idx + 1))
          let F' := F1.push hVals[idx]
          CostM.tickBoth 1 (F'.size + hVals.size)
          wilberLoop G (r + 1) (r + 2 + idx) F'
        else do
          let F' ← appendPrefix F gVals (p - r)
          wilberLoop G c p F'
    else do
      let F' ← appendPrefix F gVals (p - r)
      wilberLoop G c p F'
  else do
    CostM.tickBoth 1 F.size
    pure F
termination_by 2 * N - (c + r)
decreasing_by
  all_goals omega

/-- Wilber's (1988) linear-time algorithm computing all shortest-path distances $F_s(n)$ for
$n \in [s : N]$ in a Monge DAG $G_s$ (Section 3, lines 599–606). -/
noncomputable def wilberDist (G : MongeDAG s N) : CostM (Array ℝ) := do
  CostM.tickBoth 1 1
  wilberLoop G s s #[0]

private theorem wilber_steps_none_term {s N c r L p gSt hSt fbSt appSt : ℕ}
    (hL : L = r - c + 1) (hp : p = N) (hsc : s ≤ c) (hcr : c ≤ r) (hrN : r < N)
    (hg : gSt ≤ 2 * L + 20 * (p - r) + 1)
    (hh : hSt ≤ 2 * (p - r - 1) + 20 * (p - r - 1) + 1)
    (hfb : fbSt ≤ p - r - 1 - 0 + 1) (happ : appSt = p - r + 1) :
    gSt + ((p - r + 1) + (hSt + ((p - r) + (fbSt + (appSt + 1))))) ≤
      52 * (2 * N - (c + r)) + 52 * (N - s + 1) + 1 := by
  omega

private theorem wilber_steps_none_adv {s N c r L p gSt hSt fbSt appSt recSt : ℕ}
    (hL : L = r - c + 1) (hp : p = r + L) (hpN : p ≤ N) (hsc : s ≤ c) (hcr : c ≤ r)
    (hg : gSt ≤ 2 * L + 20 * (p - r) + 1)
    (hh : hSt ≤ 2 * (p - r - 1) + 20 * (p - r - 1) + 1)
    (hfb : fbSt ≤ p - r - 1 - 0 + 1) (happ : appSt = p - r + 1)
    (hrec : recSt ≤ 52 * (2 * N - (c + p)) + 52 * (N - s + 1) + 1) :
    gSt + ((p - r + 1) + (hSt + ((p - r) + (fbSt + (appSt + recSt))))) ≤
      52 * (2 * N - (c + r)) + 52 * (N - s + 1) + 1 := by
  omega

private theorem wilber_space_none {s N c r L p fSz gSp hSp fbSp recSp : ℕ}
    (hL : L = r - c + 1) (hsc : s ≤ c) (hcr : c ≤ r) (hrp : r ≤ p) (hpN : p ≤ N)
    (hf : fSz = r - s + 1) (hg : gSp ≤ 2 * L + 16 * (p - r) + 4)
    (hh : hSp ≤ 2 * (p - r - 1) + 16 * (p - r - 1) + 4)
    (hfb : fbSp ≤ 1) (hrec : recSp ≤ 26 * (N - s + 1) + 8) :
    max (fSz + gSp) (max (fSz + (p - r) + (p - r))
      (max (fSz + (p - r) + hSp)
        (max (fSz + (p - r) + (p - r - 1) + (p - r - 1))
          (max (fSz + (p - r) + (p - r - 1) + fbSp)
            (max (fSz + (p - r) + (p - r)) recSp))))) ≤ 26 * (N - s + 1) + 8 := by
  simp only [max_le_iff]
  omega

private theorem wilber_steps_some {s N c r L p idx j0 gSt hSt fbSt appSt recSt : ℕ}
    (hL : L = r - c + 1) (hj0 : j0 = r + 2 + idx) (hidx : idx < p - r - 1)
    (hpN : p ≤ N) (hsc : s ≤ c) (hcr : c ≤ r) (hpr : p - r ≤ L)
    (hg : gSt ≤ 2 * L + 20 * (p - r) + 1)
    (hh : hSt ≤ 2 * (p - r - 1) + 20 * (p - r - 1) + 1)
    (hfb : fbSt ≤ p - r - 1 - 0 + 1) (happ : appSt = idx + 1 + 1)
    (hrec : recSt ≤ 52 * (2 * N - (r + 1 + j0)) + 52 * (N - s + 1) + 1) :
    gSt + ((p - r + 1) + (hSt + ((p - r) + (fbSt + (appSt + (1 + recSt)))))) ≤
      52 * (2 * N - (c + r)) + 52 * (N - s + 1) + 1 := by
  omega

private theorem wilber_space_some {s N c r L p idx j0 fSz f'Sz gSp hSp fbSp recSp : ℕ}
    (hL : L = r - c + 1) (hj0 : j0 = r + 2 + idx) (hidx : idx < p - r - 1)
    (hsc : s ≤ c) (hcr : c ≤ r) (hrp : r ≤ p) (hpN : p ≤ N)
    (hf : fSz = r - s + 1) (hf' : f'Sz = j0 - s + 1)
    (hg : gSp ≤ 2 * L + 16 * (p - r) + 4)
    (hh : hSp ≤ 2 * (p - r - 1) + 16 * (p - r - 1) + 4)
    (hfb : fbSp ≤ 1) (hrec : recSp ≤ 26 * (N - s + 1) + 8) :
    max (fSz + gSp) (max (fSz + (p - r) + (p - r))
      (max (fSz + (p - r) + hSp)
        (max (fSz + (p - r) + (p - r - 1) + (p - r - 1))
          (max (fSz + (p - r) + (p - r - 1) + fbSp)
            (max ((p - r - 1) + (fSz + (idx + 1) + (p - r)))
              (max (f'Sz + (p - r - 1)) recSp)))))) ≤ 26 * (N - s + 1) + 8 := by
  simp only [max_le_iff]
  omega

private theorem wilber_steps_single_term {s N c r L p gSt appSt : ℕ}
    (hL : L = r - c + 1) (hp : p = N) (hp1 : p = r + 1) (hsc : s ≤ c) (hcr : c ≤ r)
    (hg : gSt ≤ 2 * L + 20 * (p - r) + 1) (happ : appSt = p - r + 1) :
    gSt + ((p - r + 1) + (appSt + 1)) ≤ 52 * (2 * N - (c + r)) + 52 * (N - s + 1) + 1 := by
  omega

private theorem wilber_steps_single_adv {s N c r L p gSt appSt recSt : ℕ}
    (hL : L = r - c + 1) (hp1 : p = r + 1) (hL1 : L = 1) (hpN : p ≤ N) (hsc : s ≤ c) (hcr : c ≤ r)
    (hg : gSt ≤ 2 * L + 20 * (p - r) + 1) (happ : appSt = p - r + 1)
    (hrec : recSt ≤ 52 * (2 * N - (c + p)) + 52 * (N - s + 1) + 1) :
    gSt + ((p - r + 1) + (appSt + recSt)) ≤ 52 * (2 * N - (c + r)) + 52 * (N - s + 1) + 1 := by
  omega

private theorem wilber_space_single {s N c r L p fSz gSp recSp : ℕ}
    (hL : L = r - c + 1) (hp1 : p = r + 1) (hsc : s ≤ c) (hcr : c ≤ r) (hpN : p ≤ N)
    (hf : fSz = r - s + 1) (hg : gSp ≤ 2 * L + 16 * (p - r) + 4)
    (hrec : recSp ≤ 26 * (N - s + 1) + 8) :
    max (fSz + gSp) (max (fSz + (p - r) + (p - r))
      (max (fSz + (p - r) + (p - r)) recSp)) ≤ 26 * (N - s + 1) + 8 := by
  simp only [max_le_iff]
  omega

private theorem wilberLoop_done (G : MongeDAG s N) (c r : ℕ) (F : Array ℝ)
    (hnot : ¬ (r < N ∧ c ≤ r)) :
    (wilberLoop G c r F).ret = F ∧
    (wilberLoop G c r F).time.steps = 1 ∧
    (wilberLoop G c r F).time.space = F.size := by
  unfold wilberLoop
  simp [hnot]

private theorem wilberLoop_step (G : MongeDAG s N) (c r : ℕ) (F : Array ℝ)
    (hr : r < N) (hcr : c ≤ r) :
    wilberLoop G c r F = (do
      let L := r - c + 1
      let p := min (r + L) N
      let rows1 := rangeList c r
      let cols1 := rangeArray (r + 1) p
      let gIdx ← CostM.withLiveSpace F.size
        (smawkColMin .first (fun i j ↦ shiftedGet F s i + G.c i j) rows1 cols1)
      let gVals : Array ℝ := Array.ofFn (fun k : Fin (p - r) ↦
        let i := if hk : k.val < gIdx.size then gIdx[k.val] else c
        shiftedGet F s i + G.c i (r + 1 + k.val))
      CostM.tickBoth (p - r + 1) (F.size + gIdx.size + gVals.size)
      if _hp : r + 1 < p then do
        let rows2 := rangeList (r + 1) (p - 1)
        let cols2 := rangeArray (r + 2) p
        let hIdx ← CostM.withLiveSpace (F.size + gVals.size)
          (smawkColMin .first (fun i j ↦ shiftedGet gVals (r + 1) i + G.c i j) rows2 cols2)
        let hVals : Array ℝ := Array.ofFn (fun k : Fin (p - r - 1) ↦
          let i := if hk : k.val < hIdx.size then hIdx[k.val] else r + 1
          shiftedGet gVals (r + 1) i + G.c i (r + 2 + k.val))
        CostM.tickBoth (p - r) (F.size + gVals.size + hIdx.size + hVals.size)
        let firstBetter ← CostM.withLiveSpace (F.size + gVals.size + hVals.size)
          (findFirstStrict gVals hVals 0)
        match firstBetter with
        | none => do
          let F' ← appendPrefix F gVals (p - r)
          wilberLoop G c p F'
        | some idx =>
          if hidx : idx < hVals.size then do
            let F1 ← CostM.withLiveSpace hVals.size (appendPrefix F gVals (idx + 1))
            let F' := F1.push hVals[idx]
            CostM.tickBoth 1 (F'.size + hVals.size)
            wilberLoop G (r + 1) (r + 2 + idx) F'
          else do
            let F' ← appendPrefix F gVals (p - r)
            wilberLoop G c p F'
      else do
        let F' ← appendPrefix F gVals (p - r)
        wilberLoop G c p F') := by
  conv_lhs => unfold wilberLoop
  exact dite_eq_left ⟨hr, hcr⟩

private theorem wilberLoop_step_none (G : MongeDAG s N) (c r : ℕ) (F : Array ℝ)
    (hr : r < N) (hcr : c ≤ r)
    (hp : r + 1 < min (r + (r - c + 1)) N)
    (gIdx : Array ℕ)
    (hgIdx_eq : (smawkColMin .first (fun i j ↦ shiftedGet F s i + G.c i j)
      (rangeList c r) (rangeArray (r + 1) (min (r + (r - c + 1)) N))).ret = gIdx)
    (gVals : Array ℝ)
    (hgVals_eq : Array.ofFn (fun k : Fin (min (r + (r - c + 1)) N - r) ↦
      let i := if hk : k.val < gIdx.size then gIdx[k.val] else c
      shiftedGet F s i + G.c i (r + 1 + k.val)) = gVals)
    (hIdx : Array ℕ)
    (hhIdx_eq : (smawkColMin .first (fun i j ↦ shiftedGet gVals (r + 1) i + G.c i j)
      (rangeList (r + 1) (min (r + (r - c + 1)) N - 1))
      (rangeArray (r + 2) (min (r + (r - c + 1)) N))).ret = hIdx)
    (hVals : Array ℝ)
    (hhVals_eq : Array.ofFn (fun k : Fin (min (r + (r - c + 1)) N - r - 1) ↦
      let i := if hk : k.val < hIdx.size then hIdx[k.val] else r + 1
      shiftedGet gVals (r + 1) i + G.c i (r + 2 + k.val)) = hVals)
    (hfb : (findFirstStrict gVals hVals 0).ret = none)
    (F' : Array ℝ)
    (hF'_eq : (appendPrefix F gVals (min (r + (r - c + 1)) N - r)).ret = F') :
    let p := min (r + (r - c + 1)) N
    let rows1 := rangeList c r
    let cols1 := rangeArray (r + 1) p
    let rows2 := rangeList (r + 1) (p - 1)
    let cols2 := rangeArray (r + 2) p
    (wilberLoop G c r F).ret = (wilberLoop G c p F').ret ∧
    (wilberLoop G c r F).time.steps =
      (smawkColMin .first (fun i j ↦ shiftedGet F s i + G.c i j) rows1 cols1).time.steps +
      ((p - r + 1) +
      ((smawkColMin .first (fun i j ↦ shiftedGet gVals (r + 1) i + G.c i j)
        rows2 cols2).time.steps +
      ((p - r) +
      ((findFirstStrict gVals hVals 0).time.steps +
      ((appendPrefix F gVals (p - r)).time.steps +
        (wilberLoop G c p F').time.steps))))) ∧
    (wilberLoop G c r F).time.space =
      max (F.size + (smawkColMin .first
          (fun i j ↦ shiftedGet F s i + G.c i j) rows1 cols1).time.space)
      (max (F.size + gIdx.size + gVals.size)
      (max (F.size + gVals.size + (smawkColMin .first
          (fun i j ↦ shiftedGet gVals (r + 1) i + G.c i j) rows2 cols2).time.space)
      (max (F.size + gVals.size + hIdx.size + hVals.size)
      (max (F.size + gVals.size + hVals.size + (findFirstStrict gVals hVals 0).time.space)
      (max (appendPrefix F gVals (p - r)).time.space
        (wilberLoop G c p F').time.space))))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [wilberLoop_step G c r F hr hcr]
    simp only [dite_eq_left hp, TimeM.ret_bind, CostM.ret_withLiveSpace,
      hgIdx_eq, hgVals_eq, hhIdx_eq, hhVals_eq, hfb, hF'_eq]
  · rw [wilberLoop_step G c r F hr hcr]
    simp only [dite_eq_left hp, CostM.steps_bind, CostM.steps_withLiveSpace,
      CostM.steps_tickBoth, CostM.ret_withLiveSpace,
      hgIdx_eq, hgVals_eq, hhIdx_eq, hhVals_eq, hfb, hF'_eq]
  · rw [wilberLoop_step G c r F hr hcr]
    simp only [dite_eq_left hp, CostM.space_bind, CostM.space_withLiveSpace,
      CostM.space_tickBoth, CostM.ret_withLiveSpace,
      hgIdx_eq, hgVals_eq, hhIdx_eq, hhVals_eq, hfb, hF'_eq]

private theorem wilberLoop_step_some (G : MongeDAG s N) (c r : ℕ) (F : Array ℝ)
    (hr : r < N) (hcr : c ≤ r)
    (hp : r + 1 < min (r + (r - c + 1)) N)
    (gIdx : Array ℕ)
    (hgIdx_eq : (smawkColMin .first (fun i j ↦ shiftedGet F s i + G.c i j)
      (rangeList c r) (rangeArray (r + 1) (min (r + (r - c + 1)) N))).ret = gIdx)
    (gVals : Array ℝ)
    (hgVals_eq : Array.ofFn (fun k : Fin (min (r + (r - c + 1)) N - r) ↦
      let i := if hk : k.val < gIdx.size then gIdx[k.val] else c
      shiftedGet F s i + G.c i (r + 1 + k.val)) = gVals)
    (hIdx : Array ℕ)
    (hhIdx_eq : (smawkColMin .first (fun i j ↦ shiftedGet gVals (r + 1) i + G.c i j)
      (rangeList (r + 1) (min (r + (r - c + 1)) N - 1))
      (rangeArray (r + 2) (min (r + (r - c + 1)) N))).ret = hIdx)
    (hVals : Array ℝ)
    (hhVals_eq : Array.ofFn (fun k : Fin (min (r + (r - c + 1)) N - r - 1) ↦
      let i := if hk : k.val < hIdx.size then hIdx[k.val] else r + 1
      shiftedGet gVals (r + 1) i + G.c i (r + 2 + k.val)) = hVals)
    (idx : ℕ) (hfb : (findFirstStrict gVals hVals 0).ret = some idx)
    (hidx_lt : idx < hVals.size)
    (F1 : Array ℝ) (hF1_eq : (appendPrefix F gVals (idx + 1)).ret = F1)
    (F' : Array ℝ) (hF'_eq : F1.push (hVals[idx]'hidx_lt) = F') :
    let p := min (r + (r - c + 1)) N
    let rows1 := rangeList c r
    let cols1 := rangeArray (r + 1) p
    let rows2 := rangeList (r + 1) (p - 1)
    let cols2 := rangeArray (r + 2) p
    (wilberLoop G c r F).ret = (wilberLoop G (r + 1) (r + 2 + idx) F').ret ∧
    (wilberLoop G c r F).time.steps =
      (smawkColMin .first (fun i j ↦ shiftedGet F s i + G.c i j) rows1 cols1).time.steps +
      ((p - r + 1) +
      ((smawkColMin .first (fun i j ↦ shiftedGet gVals (r + 1) i + G.c i j)
        rows2 cols2).time.steps +
      ((p - r) +
      ((findFirstStrict gVals hVals 0).time.steps +
      ((appendPrefix F gVals (idx + 1)).time.steps +
      (1 + (wilberLoop G (r + 1) (r + 2 + idx) F').time.steps)))))) ∧
    (wilberLoop G c r F).time.space =
      max (F.size + (smawkColMin .first
          (fun i j ↦ shiftedGet F s i + G.c i j) rows1 cols1).time.space)
      (max (F.size + gIdx.size + gVals.size)
      (max (F.size + gVals.size + (smawkColMin .first
          (fun i j ↦ shiftedGet gVals (r + 1) i + G.c i j) rows2 cols2).time.space)
      (max (F.size + gVals.size + hIdx.size + hVals.size)
      (max (F.size + gVals.size + hVals.size + (findFirstStrict gVals hVals 0).time.space)
      (max (hVals.size + (appendPrefix F gVals (idx + 1)).time.space)
      (max (F'.size + hVals.size) (wilberLoop G (r + 1) (r + 2 + idx) F').time.space)))))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [wilberLoop_step G c r F hr hcr]
    simp only [dite_eq_left hp, TimeM.ret_bind, CostM.ret_withLiveSpace,
      hgIdx_eq, hgVals_eq, hhIdx_eq, hhVals_eq, hfb, dite_eq_left hidx_lt, hF1_eq, hF'_eq]
  · rw [wilberLoop_step G c r F hr hcr]
    simp only [dite_eq_left hp, CostM.steps_bind, CostM.steps_withLiveSpace,
      CostM.steps_tickBoth, CostM.ret_withLiveSpace,
      hgIdx_eq, hgVals_eq, hhIdx_eq, hhVals_eq, hfb, dite_eq_left hidx_lt, hF1_eq, hF'_eq]
  · rw [wilberLoop_step G c r F hr hcr]
    simp only [dite_eq_left hp, CostM.space_bind, CostM.space_withLiveSpace,
      CostM.space_tickBoth, CostM.ret_withLiveSpace,
      hgIdx_eq, hgVals_eq, hhIdx_eq, hhVals_eq, hfb, dite_eq_left hidx_lt, hF1_eq, hF'_eq]

private theorem wilberLoop_step_single (G : MongeDAG s N) (c r : ℕ) (F : Array ℝ)
    (hr : r < N) (hcr : c ≤ r)
    (hp : ¬ (r + 1 < min (r + (r - c + 1)) N))
    (gIdx : Array ℕ)
    (hgIdx_eq : (smawkColMin .first (fun i j ↦ shiftedGet F s i + G.c i j)
      (rangeList c r) (rangeArray (r + 1) (min (r + (r - c + 1)) N))).ret = gIdx)
    (gVals : Array ℝ)
    (hgVals_eq : Array.ofFn (fun k : Fin (min (r + (r - c + 1)) N - r) ↦
      let i := if hk : k.val < gIdx.size then gIdx[k.val] else c
      shiftedGet F s i + G.c i (r + 1 + k.val)) = gVals)
    (F' : Array ℝ)
    (hF'_eq : (appendPrefix F gVals (min (r + (r - c + 1)) N - r)).ret = F') :
    let p := min (r + (r - c + 1)) N
    let rows1 := rangeList c r
    let cols1 := rangeArray (r + 1) p
    (wilberLoop G c r F).ret = (wilberLoop G c p F').ret ∧
    (wilberLoop G c r F).time.steps =
      (smawkColMin .first (fun i j ↦ shiftedGet F s i + G.c i j) rows1 cols1).time.steps +
      ((p - r + 1) +
      ((appendPrefix F gVals (p - r)).time.steps +
        (wilberLoop G c p F').time.steps)) ∧
    (wilberLoop G c r F).time.space =
      max (F.size + (smawkColMin .first
          (fun i j ↦ shiftedGet F s i + G.c i j) rows1 cols1).time.space)
      (max (F.size + gIdx.size + gVals.size)
      (max (appendPrefix F gVals (p - r)).time.space
        (wilberLoop G c p F').time.space)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [wilberLoop_step G c r F hr hcr]
    simp only [dite_eq_right hp, TimeM.ret_bind, CostM.ret_withLiveSpace,
      hgIdx_eq, hgVals_eq, hF'_eq]
  · rw [wilberLoop_step G c r F hr hcr]
    simp only [dite_eq_right hp, CostM.steps_bind, CostM.steps_withLiveSpace,
      CostM.steps_tickBoth, CostM.ret_withLiveSpace, hgIdx_eq, hgVals_eq, hF'_eq]
  · rw [wilberLoop_step G c r F hr hcr]
    simp only [dite_eq_right hp, CostM.space_bind, CostM.space_withLiveSpace,
      CostM.space_tickBoth, CostM.ret_withLiveSpace, hgIdx_eq, hgVals_eq, hF'_eq]

private theorem wilber_prefix_exact (G : MongeDAG s N) {c r p : ℕ}
    (hsc : s ≤ c) (hcr : c ≤ r) (hpN : p ≤ N) (gVals hVals : Array ℝ)
    (hgVals_sz : gVals.size = p - r) (hhVals_sz : hVals.size = p - r - 1)
    (hgVals_witness : ∀ (k : ℕ) (hk : k < p - r),
      ∃ i, c ≤ i ∧ i ≤ r ∧ gVals[k]'(by rw [hgVals_sz]; exact hk) =
        G.minDist i + G.c i (r + 1 + k))
    (hgVals_le_all : ∀ (k : ℕ) (hk : k < p - r) (i : ℕ), s ≤ i → i ≤ r →
      gVals[k]'(by rw [hgVals_sz]; exact hk) ≤ G.minDist i + G.c i (r + 1 + k))
    (hhVals_le_all : ∀ (k : ℕ) (hk : k < p - r - 1) (i : ℕ) (hi1 : r + 1 ≤ i) (hi2 : i < r + 2 + k),
      hVals[k]'(by rw [hhVals_sz]; exact hk) ≤
        gVals[i - (r + 1)]'(by rw [hgVals_sz]; omega) + G.c i (r + 2 + k))
    (lim : ℕ) (hlim : lim < p - r)
    (hcmp : ∀ (t : ℕ) (ht : t < lim), gVals[t + 1]'(by rw [hgVals_sz]; omega) ≤
      hVals[t]'(by rw [hhVals_sz]; omega)) :
    ∀ (t : ℕ) (ht : t ≤ lim), gVals[t]'(by rw [hgVals_sz]; omega) = G.minDist (r + 1 + t) := by
  intro t ht
  induction t using Nat.strong_induction_on with
  | ind t iht =>
    have hle : G.minDist (r + 1 + t) ≤ gVals[t]'(by rw [hgVals_sz]; omega) := by
      obtain ⟨i, hic, hir, heq⟩ := hgVals_witness t (by omega)
      rw [heq]
      exact G.minDist_le_pred (by omega) (by omega) (by omega)
    have hge : gVals[t]'(by rw [hgVals_sz]; omega) ≤ G.minDist (r + 1 + t) := by
      rw [G.minDist_eq_min_pred (by omega) (by omega), Finset.le_inf'_iff]
      intro i hi
      rcases Finset.mem_Ico.mp hi with ⟨hsi, hilt⟩
      by_cases hir : i ≤ r
      · exact hgVals_le_all t (by omega) i hsi hir
      · have h1 := hcmp (t - 1) (by omega)
        have h2 := hhVals_le_all (t - 1) (by omega) i (by omega) (by omega)
        have hidx_i : i - (r + 1) < t := by omega
        have hi_eq := iht (i - (r + 1)) hidx_i (by omega)
        have hni : r + 1 + (i - (r + 1)) = i := by omega
        rw [hni] at hi_eq
        have hnt : r + 2 + (t - 1) = r + 1 + t := by omega
        simp only [hnt] at h2
        have htm : t - 1 + 1 = t := by omega
        simp only [htm] at h1
        linarith
    exact le_antisymm hge hle

private theorem wilberLoop_full (G : MongeDAG s N) (c r : ℕ) (F : Array ℝ)
    (hsc : s ≤ c) (hcr : c ≤ r) (hrN : r ≤ N)
    (hFsz : F.size = r - s + 1)
    (hFval : ∀ (n : ℕ) (h1 : s ≤ n) (h2 : n ≤ r), F[n - s]'(by rw [hFsz]; omega) = G.minDist n)
    (hdom : ∀ j, r < j → j ≤ N → ∀ i, s ≤ i → i < c →
      ∃ i', c ≤ i' ∧ i' ≤ r ∧ G.minDist i' + G.c i' j ≤ G.minDist i + G.c i j) :
    let out := wilberLoop G c r F
    (∃ hsz : out.ret.size = N - s + 1,
      ∀ (n : ℕ) (h1 : s ≤ n) (h2 : n ≤ N), out.ret[n - s]'(by rw [hsz]; omega) = G.minDist n) ∧
    out.time.steps ≤ 52 * (2 * N - (c + r)) + 52 * (N - s + 1) + 1 ∧
    out.time.space ≤ 26 * (N - s + 1) + 8 := by
  suffices ∀ (m c r : ℕ) (F : Array ℝ),
      2 * N - (c + r) = m → s ≤ c → c ≤ r → r ≤ N → (hFsz : F.size = r - s + 1) →
      (∀ (n : ℕ) (h1 : s ≤ n) (h2 : n ≤ r), F[n - s]'(by rw [hFsz]; omega) = G.minDist n) →
      (∀ j, r < j → j ≤ N → ∀ i, s ≤ i → i < c →
        ∃ i', c ≤ i' ∧ i' ≤ r ∧ G.minDist i' + G.c i' j ≤ G.minDist i + G.c i j) →
      let out := wilberLoop G c r F
      (∃ hsz : out.ret.size = N - s + 1,
        ∀ (n : ℕ) (h1 : s ≤ n) (h2 : n ≤ N), out.ret[n - s]'(by rw [hsz]; omega) = G.minDist n) ∧
      out.time.steps ≤ 52 * (2 * N - (c + r)) + 52 * (N - s + 1) + 1 ∧
      out.time.space ≤ 26 * (N - s + 1) + 8 by
    exact this (2 * N - (c + r)) c r F rfl hsc hcr hrN hFsz hFval hdom
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro c r F hmeas hsc hcr hrN hFsz hFval hdom
    by_cases hr : r < N
    · let L := r - c + 1
      let p := min (r + L) N
      have hLpos : 1 ≤ L := by omega
      have hLle : L ≤ N - s + 1 := by omega
      have hrp : r < p := by omega
      have hpN : p ≤ N := Nat.min_le_right _ _
      have hpr_le_L : p - r ≤ L := by omega
      let rows1 := rangeList c r
      let cols1 := rangeArray (r + 1) p
      have hrows1_len : rows1.length = L := rangeList_length_of_le hcr
      have hcols1_sz : cols1.size = p - r := by
        rw [rangeArray_size_of_le (by omega)]; omega
      have hM1 : IsUpperMonge (fun i j ↦ shiftedGet F s i + G.c i j) rows1 cols1 :=
        isUpperMonge_of_mongeDAG G (shiftedGet F s) rows1 cols1
          (fun i hi ↦ by have := mem_rangeList_iff.mp hi; omega)
          (fun j hj ↦ by have := mem_rangeArray_toList_iff.mp hj; omega)
      have hvalid1 : ∀ j ∈ cols1.toList, ∃ i ∈ rows1, i < j := by
        intro j hj
        have hj' := mem_rangeArray_toList_iff.mp hj
        exact ⟨c, mem_rangeList_iff.mpr ⟨le_rfl, hcr⟩, by omega⟩
      have hg_spec := smawkColMin_spec .first (fun i j ↦ shiftedGet F s i + G.c i j) rows1 cols1
        hM1 (rangeList_pairwise_lt c r) (rangeArray_pairwise_lt (r + 1) p) hvalid1
      have hg_steps := smawkColMin_steps_le .first (fun i j ↦ shiftedGet F s i + G.c i j)
        rows1 cols1 hM1 (rangeList_pairwise_lt c r) (rangeArray_pairwise_lt (r + 1) p) hvalid1
      have hg_space := smawkColMin_space_le .first (fun i j ↦ shiftedGet F s i + G.c i j)
        rows1 cols1 hM1 (rangeList_pairwise_lt c r) (rangeArray_pairwise_lt (r + 1) p) hvalid1
      obtain ⟨gIdx, hgIdx_eq⟩ :
          ∃ a, (smawkColMin .first (fun i j ↦ shiftedGet F s i + G.c i j) rows1 cols1).ret = a :=
        ⟨_, rfl⟩
      dsimp only at hg_spec
      simp only [hgIdx_eq] at hg_spec
      have hgIdx_sz : gIdx.size = p - r := by rw [hg_spec.1, hcols1_sz]
      obtain ⟨gVals, hgVals_eq⟩ :
          ∃ a, Array.ofFn (fun k : Fin (p - r) ↦
            let i := if hk : k.val < gIdx.size then gIdx[k.val] else c
            shiftedGet F s i + G.c i (r + 1 + k.val)) = a := ⟨_, rfl⟩
      have hgVals_sz : gVals.size = p - r := by rw [← hgVals_eq]; simp
      have hgVals_witness : ∀ (k : ℕ) (hk : k < p - r),
          ∃ i, c ≤ i ∧ i ≤ r ∧ gVals[k]'(by rw [hgVals_sz]; exact hk) =
            G.minDist i + G.c i (r + 1 + k) := by
        intro k hk
        have hk1 : k < cols1.size := by omega
        have hk2 : k < gIdx.size := by omega
        have hopt := isOptRow_iff.mp (hg_spec.2 k hk1)
        have hcolEq : cols1[k]'hk1 = r + 1 + k := rangeArray_getElem hk1
        have hi_mem := mem_rangeList_iff.mp hopt.1
        refine ⟨gIdx[k]'hk2, hi_mem.1, hi_mem.2, ?_⟩
        have hget : gVals[k]'(by rw [hgVals_sz]; exact hk) =
            shiftedGet F s (gIdx[k]'hk2) + G.c (gIdx[k]'hk2) (r + 1 + k) := by
          simp [← hgVals_eq, hk2]
        rw [hget, shiftedGet_eq (by omega), hFval _ (by omega) hi_mem.2]
      have hgVals_le_all : ∀ (k : ℕ) (hk : k < p - r) (i : ℕ), s ≤ i → i ≤ r →
          gVals[k]'(by rw [hgVals_sz]; exact hk) ≤ G.minDist i + G.c i (r + 1 + k) := by
        intro k hk i hsi hir
        have hk1 : k < cols1.size := by omega
        have hk2 : k < gIdx.size := by omega
        have hopt := isOptRow_iff.mp (hg_spec.2 k hk1)
        have hcolEq : cols1[k]'hk1 = r + 1 + k := rangeArray_getElem hk1
        have hget : gVals[k]'(by rw [hgVals_sz]; exact hk) =
            shiftedGet F s (gIdx[k]'hk2) + G.c (gIdx[k]'hk2) (r + 1 + k) := by
          simp [← hgVals_eq, hk2]
        rw [hget]
        by_cases hic : c ≤ i
        · have hle := hopt.2.2.1 i (mem_rangeList_iff.mpr ⟨hic, hir⟩) (by rw [hcolEq]; omega)
          rw [hcolEq] at hle
          rwa [shiftedGet_eq (i := i) (by rw [hFsz]; omega), hFval _ (by omega) hir] at hle
        · obtain ⟨i', hi'c, hi'r, hdom_le⟩ :=
            hdom (r + 1 + k) (by omega) (by omega) i hsi (by omega)
          have hle := hopt.2.2.1 i' (mem_rangeList_iff.mpr ⟨hi'c, hi'r⟩) (by rw [hcolEq]; omega)
          rw [hcolEq] at hle
          rw [shiftedGet_eq (i := i') (by rw [hFsz]; omega), hFval _ (by omega) hi'r] at hle
          exact le_trans hle hdom_le
      by_cases hp : r + 1 < p
      · let rows2 := rangeList (r + 1) (p - 1)
        let cols2 := rangeArray (r + 2) p
        have hrows2_len : rows2.length = p - r - 1 := by
          rw [rangeList_length_of_le (by omega)]; omega
        have hcols2_sz : cols2.size = p - r - 1 := by
          rw [rangeArray_size_of_le (by omega)]; omega
        have hM2 : IsUpperMonge (fun i j ↦ shiftedGet gVals (r + 1) i + G.c i j) rows2 cols2 :=
          isUpperMonge_of_mongeDAG G (shiftedGet gVals (r + 1)) rows2 cols2
            (fun i hi ↦ by have := mem_rangeList_iff.mp hi; omega)
            (fun j hj ↦ by have := mem_rangeArray_toList_iff.mp hj; omega)
        have hvalid2 : ∀ j ∈ cols2.toList, ∃ i ∈ rows2, i < j := by
          intro j hj
          have hj' := mem_rangeArray_toList_iff.mp hj
          exact ⟨r + 1, mem_rangeList_iff.mpr ⟨le_rfl, by omega⟩, by omega⟩
        have hh_spec := smawkColMin_spec .first
          (fun i j ↦ shiftedGet gVals (r + 1) i + G.c i j) rows2 cols2
          hM2 (rangeList_pairwise_lt (r + 1) (p - 1)) (rangeArray_pairwise_lt (r + 2) p) hvalid2
        have hh_steps := smawkColMin_steps_le .first
          (fun i j ↦ shiftedGet gVals (r + 1) i + G.c i j) rows2 cols2
          hM2 (rangeList_pairwise_lt (r + 1) (p - 1)) (rangeArray_pairwise_lt (r + 2) p) hvalid2
        have hh_space := smawkColMin_space_le .first
          (fun i j ↦ shiftedGet gVals (r + 1) i + G.c i j) rows2 cols2
          hM2 (rangeList_pairwise_lt (r + 1) (p - 1)) (rangeArray_pairwise_lt (r + 2) p) hvalid2
        obtain ⟨hIdx, hhIdx_eq⟩ :
            ∃ a, (smawkColMin .first
              (fun i j ↦ shiftedGet gVals (r + 1) i + G.c i j) rows2 cols2).ret = a := ⟨_, rfl⟩
        dsimp only at hh_spec
        simp only [hhIdx_eq] at hh_spec
        have hhIdx_sz : hIdx.size = p - r - 1 := by rw [hh_spec.1, hcols2_sz]
        obtain ⟨hVals, hhVals_eq⟩ :
            ∃ a, Array.ofFn (fun k : Fin (p - r - 1) ↦
              let i := if hk : k.val < hIdx.size then hIdx[k.val] else r + 1
              shiftedGet gVals (r + 1) i + G.c i (r + 2 + k.val)) = a := ⟨_, rfl⟩
        have hhVals_sz : hVals.size = p - r - 1 := by rw [← hhVals_eq]; simp
        have hhVals_witness : ∀ (k : ℕ) (hk : k < p - r - 1),
            ∃ (i : ℕ) (_ : r + 1 ≤ i) (_ : i < r + 2 + k),
              hVals[k]'(by rw [hhVals_sz]; exact hk) =
                gVals[i - (r + 1)]'(by rw [hgVals_sz]; omega) + G.c i (r + 2 + k) := by
          intro k hk
          have hk1 : k < cols2.size := by omega
          have hk2 : k < hIdx.size := by omega
          have hopt := isOptRow_iff.mp (hh_spec.2 k hk1)
          have hcolEq : cols2[k]'hk1 = r + 2 + k := rangeArray_getElem hk1
          have hi_mem := mem_rangeList_iff.mp hopt.1
          have hi_lt : hIdx[k]'hk2 < r + 2 + k := hcolEq ▸ hopt.2.1
          refine ⟨hIdx[k]'hk2, hi_mem.1, hi_lt, ?_⟩
          have hget : hVals[k]'(by rw [hhVals_sz]; exact hk) =
              shiftedGet gVals (r + 1) (hIdx[k]'hk2) + G.c (hIdx[k]'hk2) (r + 2 + k) := by
            simp [← hhVals_eq, hk2]
          rw [hget, shiftedGet_eq (by rw [hgVals_sz]; omega)]
        have hhVals_le_all : ∀ (k : ℕ) (hk : k < p - r - 1) (i : ℕ) (hi1 : r + 1 ≤ i)
            (hi2 : i < r + 2 + k),
            hVals[k]'(by rw [hhVals_sz]; exact hk) ≤
              gVals[i - (r + 1)]'(by rw [hgVals_sz]; omega) + G.c i (r + 2 + k) := by
          intro k hk i hi1 hi2
          have hk1 : k < cols2.size := by omega
          have hk2 : k < hIdx.size := by omega
          have hopt := isOptRow_iff.mp (hh_spec.2 k hk1)
          have hcolEq : cols2[k]'hk1 = r + 2 + k := rangeArray_getElem hk1
          have hget : hVals[k]'(by rw [hhVals_sz]; exact hk) =
              shiftedGet gVals (r + 1) (hIdx[k]'hk2) + G.c (hIdx[k]'hk2) (r + 2 + k) := by
            simp [← hhVals_eq, hk2]
          rw [hget]
          have hle :=
            hopt.2.2.1 i (mem_rangeList_iff.mpr ⟨hi1, by omega⟩) (by rw [hcolEq]; exact hi2)
          rw [hcolEq] at hle
          rwa [shiftedGet_eq (i := i) (by rw [hgVals_sz]; omega)] at hle
        have hfb_cost := findFirstStrict_cost gVals hVals 0
        have hfb_spec := findFirstStrict_spec gVals hVals (by omega) 0
        cases hfb : (findFirstStrict gVals hVals 0).ret with
        | none =>
          rw [hfb] at hfb_spec
          have hAll : ∀ t (ht : t < p - r),
              gVals[t]'(by rw [hgVals_sz]; exact ht) = G.minDist (r + 1 + t) := fun t ht ↦
            wilber_prefix_exact G hsc hcr hpN gVals hVals hgVals_sz hhVals_sz
              hgVals_witness hgVals_le_all hhVals_le_all (p - r - 1) (by omega)
              (fun u hu ↦ hfb_spec u (Nat.zero_le _) (by omega)) t (by omega)
          obtain ⟨F', hF'_eq⟩ : ∃ a, (appendPrefix F gVals (p - r)).ret = a := ⟨_, rfl⟩
          have hF'sz : F'.size = p - s + 1 := by
            rw [← hF'_eq, appendPrefix_size]; omega
          have hF'val : ∀ (n : ℕ) (h1 : s ≤ n) (h2 : n ≤ p),
              F'[n - s]'(by rw [hF'sz]; omega) = G.minDist n := by
            intro n hsn hnp
            by_cases hnr : n ≤ r
            · have h1 := appendPrefix_getElem_lt (dst := F) (src := gVals) (cnt := p - r)
                (i := n - s) (by omega)
              simp only [← hF'_eq, h1]
              exact hFval n hsn hnr
            · have h1 := appendPrefix_getElem_ge (dst := F) (src := gVals) (cnt := p - r)
                (i := n - s) (by omega) (by omega) (by rw [hgVals_sz]; omega)
              have hk : n - s - F.size = n - (r + 1) := by omega
              have h2 := hAll (n - (r + 1)) (by omega)
              have hn_eq : r + 1 + (n - (r + 1)) = n := by omega
              rw [hn_eq] at h2
              simp only [← hF'_eq, h1, hk]
              exact h2
          have hF'dom : ∀ j, p < j → j ≤ N → ∀ i, s ≤ i → i < c →
              ∃ i', c ≤ i' ∧ i' ≤ p ∧ G.minDist i' + G.c i' j ≤ G.minDist i + G.c i j := by
            intro j hjp hjN i hsi hic
            obtain ⟨i', h1, h2, h3⟩ := hdom j (by omega) hjN i hsi hic
            exact ⟨i', h1, by omega, h3⟩
          have hrec := ih (2 * N - (c + p)) (by omega) c p F' rfl hsc (by omega) hpN
            hF'sz hF'val hF'dom
          dsimp only at hrec
          have hstep := wilberLoop_step_none G c r F hr hcr hp gIdx hgIdx_eq gVals hgVals_eq
            hIdx hhIdx_eq hVals hhVals_eq hfb F' hF'_eq
          have happ_st := appendPrefix_steps F gVals (p - r)
          have happ_sp := appendPrefix_space F gVals (p - r)
          refine ⟨⟨by rw [hstep.1]; exact hrec.1.1, fun n h1 h2 ↦ ?_⟩, ?_, ?_⟩
          · simp only [hstep.1]
            exact hrec.1.2 n h1 h2
          · rw [hstep.2.1]
            rw [hrows1_len, hcols1_sz] at hg_steps
            rw [hrows2_len, hcols2_sz] at hh_steps
            rw [hhVals_sz] at hfb_cost
            by_cases hp_eq : p = N
            · have hterm := (wilberLoop_done G c p F' (by omega)).2.1
              rw [hterm]
              exact wilber_steps_none_term rfl hp_eq hsc hcr hr hg_steps hh_steps
                hfb_cost.1 happ_st
            · have hp_adv : p = r + L :=
                min_eq_left (le_of_not_gt fun hlt ↦ hp_eq (min_eq_right (le_of_lt hlt)))
              exact wilber_steps_none_adv rfl hp_adv hpN hsc hcr hg_steps hh_steps hfb_cost.1
                happ_st hrec.2.1
          · rw [hstep.2.2, happ_sp, hgIdx_sz, hgVals_sz, hhIdx_sz, hhVals_sz]
            rw [hrows1_len, hcols1_sz] at hg_space
            rw [hrows2_len, hcols2_sz] at hh_space
            exact wilber_space_none rfl hsc hcr (le_of_lt hrp) hpN hFsz hg_space hh_space
              hfb_cost.2 hrec.2.2
        | some idx =>
          rw [hfb] at hfb_spec
          rcases hfb_spec with ⟨_, hidx_lt, hlt_idx, hprev_le⟩
          have hidx_lt' : idx < p - r - 1 := by rwa [hhVals_sz] at hidx_lt
          have hPre : ∀ (t : ℕ) (ht : t ≤ idx),
              gVals[t]'(by rw [hgVals_sz]; omega) = G.minDist (r + 1 + t) :=
            wilber_prefix_exact G hsc hcr hpN gVals hVals hgVals_sz hhVals_sz
              hgVals_witness hgVals_le_all hhVals_le_all idx (by omega)
              (fun u hu ↦ hprev_le u (Nat.zero_le _) hu)
          let j0 := r + 2 + idx
          have hj0_dist : hVals[idx]'hidx_lt = G.minDist j0 := by
            have hle : G.minDist j0 ≤ hVals[idx]'hidx_lt := by
              obtain ⟨i, hi1, hi2, heq⟩ := hhVals_witness idx hidx_lt'
              have hgi := hPre (i - (r + 1)) (by omega)
              have hni : r + 1 + (i - (r + 1)) = i := by omega
              rw [hni] at hgi
              rw [heq, hgi]
              exact G.minDist_le_pred (by omega) hi2 (by omega)
            have hge : hVals[idx]'hidx_lt ≤ G.minDist j0 := by
              rw [G.minDist_eq_min_pred (by omega) (by omega), Finset.le_inf'_iff]
              intro i hi
              rcases Finset.mem_Ico.mp hi with ⟨hsi, hilt⟩
              by_cases hir : i ≤ r
              · have h1 := hgVals_le_all (idx + 1) (by omega) i hsi hir
                have hj0_eq : r + 1 + (idx + 1) = j0 := by omega
                rw [hj0_eq] at h1
                linarith
              · have h1 := hhVals_le_all idx hidx_lt' i (by omega) hilt
                have hgi := hPre (i - (r + 1)) (by omega)
                have hni : r + 1 + (i - (r + 1)) = i := by omega
                rw [hni] at hgi
                linarith
            exact le_antisymm hge hle
          have hdom_next : ∀ j, j0 < j → j ≤ N → ∀ i, s ≤ i → i < r + 1 →
              ∃ i', r + 1 ≤ i' ∧ i' ≤ j0 ∧
                G.minDist i' + G.c i' j ≤ G.minDist i + G.c i j := by
            intro j hjj0 hjN i hsi hir1
            obtain ⟨i1, hi1_lo, hi1_hi, hi1_eq⟩ := hhVals_witness idx hidx_lt'
            have hgi1 := hPre (i1 - (r + 1)) (by omega)
            have hni1 : r + 1 + (i1 - (r + 1)) = i1 := by omega
            rw [hni1] at hgi1
            have hi1_val : G.minDist i1 + G.c i1 j0 = hVals[idx]'hidx_lt := by
              rw [hi1_eq, hgi1]
            have hi_ge : gVals[idx + 1]'(by rw [hgVals_sz]; omega) ≤
                G.minDist i + G.c i j0 := by
              have h1 := hgVals_le_all (idx + 1) (by omega) i hsi (by omega)
              have hj0_eq : r + 1 + (idx + 1) = j0 := by omega
              rwa [hj0_eq] at h1
            have hm := G.monge hsi (by omega : i < i1) hi1_hi hjj0 hjN
            refine ⟨i1, hi1_lo, by omega, ?_⟩
            linarith
          obtain ⟨F1, hF1_eq⟩ : ∃ a, (appendPrefix F gVals (idx + 1)).ret = a := ⟨_, rfl⟩
          obtain ⟨F', hF'_eq⟩ : ∃ a, F1.push (hVals[idx]'hidx_lt) = a := ⟨_, rfl⟩
          have hF1sz : F1.size = r - s + 1 + (idx + 1) := by
            rw [← hF1_eq, appendPrefix_size]; omega
          have hF'sz : F'.size = j0 - s + 1 := by
            rw [← hF'_eq, Array.size_push]; omega
          have hF'val : ∀ (n : ℕ) (h1 : s ≤ n) (h2 : n ≤ j0),
              F'[n - s]'(by rw [hF'sz]; omega) = G.minDist n := by
            intro n hsn hnj0
            by_cases hlast : n = j0
            · subst hlast
              have hidx_eq : j0 - s = F1.size := by omega
              have hget : F'[j0 - s]'(by rw [hF'sz]; omega) = hVals[idx]'hidx_lt := by
                simp only [← hF'_eq, hidx_eq, Array.getElem_push_eq]
              rw [hget, hj0_dist]
            · have hlt_F1 : n - s < F1.size := by omega
              have hget : F'[n - s]'(by rw [hF'sz]; omega) = F1[n - s]'hlt_F1 := by
                simp only [← hF'_eq]
                exact Array.getElem_push_lt hlt_F1
              rw [hget]
              by_cases hnr : n ≤ r
              · have h1 := appendPrefix_getElem_lt (dst := F) (src := gVals) (cnt := idx + 1)
                  (i := n - s) (by omega)
                simp only [← hF1_eq, h1]
                exact hFval n hsn hnr
              · have h1 := appendPrefix_getElem_ge (dst := F) (src := gVals) (cnt := idx + 1)
                  (i := n - s) (by omega) (by omega) (by rw [hgVals_sz]; omega)
                have hk : n - s - F.size = n - (r + 1) := by omega
                have h2 := hPre (n - (r + 1)) (by omega)
                have hn_eq : r + 1 + (n - (r + 1)) = n := by omega
                rw [hn_eq] at h2
                simp only [← hF1_eq, h1, hk]
                exact h2
          have hrec := ih (2 * N - (r + 1 + j0)) (by omega) (r + 1) j0 F' rfl
            (by omega) (by omega) (by omega) hF'sz hF'val hdom_next
          dsimp only at hrec
          have hstep := wilberLoop_step_some G c r F hr hcr hp gIdx hgIdx_eq gVals hgVals_eq
            hIdx hhIdx_eq hVals hhVals_eq idx hfb hidx_lt F1 hF1_eq F' hF'_eq
          have happ_st := appendPrefix_steps F gVals (idx + 1)
          have happ_sp := appendPrefix_space F gVals (idx + 1)
          refine ⟨⟨by rw [hstep.1]; exact hrec.1.1, fun n h1 h2 ↦ ?_⟩, ?_, ?_⟩
          · simp only [hstep.1]
            exact hrec.1.2 n h1 h2
          · rw [hstep.2.1]
            rw [hrows1_len, hcols1_sz] at hg_steps
            rw [hrows2_len, hcols2_sz] at hh_steps
            rw [hhVals_sz] at hfb_cost
            exact wilber_steps_some rfl rfl hidx_lt' hpN hsc hcr hpr_le_L hg_steps hh_steps
              hfb_cost.1 happ_st hrec.2.1
          · rw [hstep.2.2, happ_sp, hgIdx_sz, hgVals_sz, hhIdx_sz, hhVals_sz]
            rw [hrows1_len, hcols1_sz] at hg_space
            rw [hrows2_len, hcols2_sz] at hh_space
            exact wilber_space_some rfl rfl hidx_lt' hsc hcr (le_of_lt hrp) hpN hFsz hF'sz
              hg_space hh_space hfb_cost.2 hrec.2.2
      · have hp_eq : p = r + 1 := by omega
        have hg0_eq : gVals[0]'(by rw [hgVals_sz]; omega) = G.minDist (r + 1) := by
          have hle : G.minDist (r + 1) ≤ gVals[0]'(by rw [hgVals_sz]; omega) := by
            obtain ⟨i, hic, hir, heq⟩ := hgVals_witness 0 (by omega)
            rw [heq]
            exact G.minDist_le_pred (by omega) (by omega) (by omega)
          have hge : gVals[0]'(by rw [hgVals_sz]; omega) ≤ G.minDist (r + 1) := by
            rw [G.minDist_eq_min_pred (by omega) (by omega), Finset.le_inf'_iff]
            intro i hi
            rcases Finset.mem_Ico.mp hi with ⟨hsi, hilt⟩
            exact hgVals_le_all 0 (by omega) i hsi (by omega)
          exact le_antisymm hge hle
        obtain ⟨F', hF'_eq⟩ : ∃ a, (appendPrefix F gVals (p - r)).ret = a := ⟨_, rfl⟩
        have hF'sz : F'.size = p - s + 1 := by
          rw [← hF'_eq, appendPrefix_size]; omega
        have hF'val : ∀ (n : ℕ) (h1 : s ≤ n) (h2 : n ≤ p),
            F'[n - s]'(by rw [hF'sz]; omega) = G.minDist n := by
          intro n hsn hnp
          by_cases hnr : n ≤ r
          · have h1 := appendPrefix_getElem_lt (dst := F) (src := gVals) (cnt := p - r)
              (i := n - s) (by omega)
            simp only [← hF'_eq, h1]
            exact hFval n hsn hnr
          · have hneq : n = r + 1 := by omega
            subst hneq
            have h1 := appendPrefix_getElem_ge (dst := F) (src := gVals) (cnt := p - r)
              (i := r + 1 - s) (by omega) (by omega) (by rw [hgVals_sz]; omega)
            have hk : r + 1 - s - F.size = 0 := by omega
            simp only [← hF'_eq, h1, hk]
            exact hg0_eq
        have hF'dom : ∀ j, p < j → j ≤ N → ∀ i, s ≤ i → i < c →
            ∃ i', c ≤ i' ∧ i' ≤ p ∧ G.minDist i' + G.c i' j ≤ G.minDist i + G.c i j := by
          intro j hjp hjN i hsi hic
          obtain ⟨i', h1, h2, h3⟩ := hdom j (by omega) hjN i hsi hic
          exact ⟨i', h1, by omega, h3⟩
        have hrec := ih (2 * N - (c + p)) (by omega) c p F' rfl hsc (by omega) hpN
          hF'sz hF'val hF'dom
        dsimp only at hrec
        have hstep := wilberLoop_step_single G c r F hr hcr hp gIdx hgIdx_eq gVals hgVals_eq
          F' hF'_eq
        have happ_st := appendPrefix_steps F gVals (p - r)
        have happ_sp := appendPrefix_space F gVals (p - r)
        refine ⟨⟨by rw [hstep.1]; exact hrec.1.1, fun n h1 h2 ↦ ?_⟩, ?_, ?_⟩
        · simp only [hstep.1]
          exact hrec.1.2 n h1 h2
        · rw [hstep.2.1]
          rw [hrows1_len, hcols1_sz] at hg_steps
          by_cases hpN_eq : p = N
          · have hterm := (wilberLoop_done G c p F' (by omega)).2.1
            rw [hterm]
            exact wilber_steps_single_term rfl hpN_eq hp_eq hsc hcr hg_steps happ_st
          · have hp_adv : p = r + L :=
              min_eq_left (le_of_not_gt fun hlt ↦ hpN_eq (min_eq_right (le_of_lt hlt)))
            have hL1 : L = 1 := Nat.add_left_cancel (hp_adv.symm.trans hp_eq)
            exact wilber_steps_single_adv rfl hp_eq hL1 hpN hsc hcr hg_steps happ_st hrec.2.1
        · rw [hstep.2.2, happ_sp, hgIdx_sz, hgVals_sz]
          rw [hrows1_len, hcols1_sz] at hg_space
          exact wilber_space_single rfl hp_eq hsc hcr hpN hFsz hg_space hrec.2.2
    · have hrEq : r = N := by omega
      have hdone := wilberLoop_done G c r F (by omega)
      refine ⟨⟨by rw [hdone.1]; omega, fun n hsn hnN ↦ ?_⟩, by rw [hdone.2.1]; omega,
        by rw [hdone.2.2]; omega⟩
      simp only [hdone.1]
      exact hFval n hsn (by omega)

/-- Exactness and linear time/space bounds of `wilberDist` (Wilber 1988; Section 3, lines 599–606):
computes $F_s(n)$ for all $n \in [s : N]$ in $\le 156(N - s + 1) + 2$ steps and
$\le 26(N - s + 1) + 8$ working space. -/
theorem wilberDist_spec (G : MongeDAG s N) :
    let out := wilberDist G
    (∃ hsz : out.ret.size = N - s + 1,
      ∀ (n : ℕ) (h1 : s ≤ n) (h2 : n ≤ N), out.ret[n - s]'(by rw [hsz]; omega) = G.minDist n) ∧
    out.time.steps ≤ 156 * (N - s + 1) + 2 ∧
    out.time.space ≤ 26 * (N - s + 1) + 8 := by
  have h := wilberLoop_full G s s #[0] le_rfl le_rfl (le_of_lt G.hsN) (by simp)
    (fun n h1 h2 ↦ by
      have hns : n = s := by omega
      subst hns
      simp [G.minDist_self])
    (fun j _ _ i h1 h2 ↦ absurd h1 (not_le_of_gt h2))
  dsimp only at h
  simp only [wilberDist, TimeM.ret_bind, CostM.steps_bind, CostM.steps_tickBoth,
    CostM.space_bind, CostM.space_tickBoth]
  refine ⟨h.1, ?_, ?_⟩ <;> omega

/-! ### Linear-Time Optimal Parents, Depths, and Path Reconstruction (Sections 3–4) -/

/-- Compute minimal (`tb = .first`) or maximal (`tb = .last`) optimal parent pointers on
`[s + 1 : N]` in $O(N - s + 1)$ time and space (Section 3, lines 599–606). -/
noncomputable def computeOptParents (G : MongeDAG s N) (tb : TieBreak) : CostM (Array ℕ) := do
  let F ← wilberDist G
  CostM.withLiveSpace F.size
    (smawkColMin tb (fun i j ↦ shiftedGet F s i + G.c i j)
      (rangeList s (N - 1)) (rangeArray (s + 1) N))

theorem computeOptParents_spec (G : MongeDAG s N) (tb : TieBreak) :
    let out := computeOptParents G tb
    (∃ hsz : out.ret.size = N - s,
      ∀ (n : ℕ) (h1 : s < n) (h2 : n ≤ N),
        out.ret[n - (s + 1)]'(by rw [hsz]; omega) =
          match tb with | .first => G.minParent n | .last => G.maxParent n) ∧
    out.time.steps ≤ 180 * (N - s + 1) + 3 ∧
    out.time.space ≤ 28 * (N - s + 1) + 8 := by
  have hw := wilberDist_spec G
  obtain ⟨F, hF_eq⟩ : ∃ a, (wilberDist G).ret = a := ⟨_, rfl⟩
  dsimp only at hw
  simp only [hF_eq] at hw
  have hFsz : F.size = N - s + 1 := hw.1.1
  have hsN := G.hsN
  let rows := rangeList s (N - 1)
  let cols := rangeArray (s + 1) N
  have hrows_len : rows.length = N - s := by
    rw [rangeList_length_of_le (by omega)]; omega
  have hcols_sz : cols.size = N - s := by
    rw [rangeArray_size_of_le (by omega)]; omega
  have hM := isUpperMonge_of_mongeDAG G (shiftedGet F s) rows cols
    (fun i hi ↦ by have := mem_rangeList_iff.mp hi; omega)
    (fun j hj ↦ by have := mem_rangeArray_toList_iff.mp hj; omega)
  have hvalid : ∀ j ∈ cols.toList, ∃ i ∈ rows, i < j := by
    intro j hj
    have hj' := mem_rangeArray_toList_iff.mp hj
    exact ⟨s, mem_rangeList_iff.mpr ⟨le_rfl, by omega⟩, by omega⟩
  have hsm_spec := smawkColMin_spec tb (fun i j ↦ shiftedGet F s i + G.c i j) rows cols
    hM (rangeList_pairwise_lt s (N - 1)) (rangeArray_pairwise_lt (s + 1) N) hvalid
  have hsm_st := smawkColMin_steps_le tb (fun i j ↦ shiftedGet F s i + G.c i j) rows cols
    hM (rangeList_pairwise_lt s (N - 1)) (rangeArray_pairwise_lt (s + 1) N) hvalid
  have hsm_sp := smawkColMin_space_le tb (fun i j ↦ shiftedGet F s i + G.c i j) rows cols
    hM (rangeList_pairwise_lt s (N - 1)) (rangeArray_pairwise_lt (s + 1) N) hvalid
  have hret : (computeOptParents G tb).ret =
      (smawkColMin tb (fun i j ↦ shiftedGet F s i + G.c i j) rows cols).ret := by
    simp [computeOptParents, hF_eq, rows, cols]
  have hst : (computeOptParents G tb).time.steps =
      (wilberDist G).time.steps +
      (smawkColMin tb (fun i j ↦ shiftedGet F s i + G.c i j) rows cols).time.steps := by
    simp [computeOptParents, hF_eq, rows, cols]
  have hsp : (computeOptParents G tb).time.space =
      max (wilberDist G).time.space
        (F.size +
          (smawkColMin tb (fun i j ↦ shiftedGet F s i + G.c i j) rows cols).time.space) := by
    simp [computeOptParents, hF_eq, rows, cols]
  have hsz : (computeOptParents G tb).ret.size = N - s := by
    rw [hret, hsm_spec.1, hcols_sz]
  refine ⟨⟨hsz, ?_⟩, ?_, ?_⟩
  · intro n hsn hnN
    have hc : n - (s + 1) < cols.size := by omega
    have hopt := hsm_spec.2 (n - (s + 1)) hc
    have hcolEq : cols[n - (s + 1)]'hc = n := by
      rw [rangeArray_getElem hc]; omega
    rw [hcolEq] at hopt
    cases tb with
    | first =>
      have htarget : IsOptRow .first (fun i j ↦ shiftedGet F s i + G.c i j) rows n
          (G.minParent n) := by
        rw [isOptRow_iff]
        have hmem := (G.mem_optParents_iff hsn).mp (G.minParent_mem (le_of_lt hsn) hnN)
        refine ⟨mem_rangeList_iff.mpr ⟨hmem.1, by omega⟩, hmem.2.1, ?_, ?_⟩
        · intro r hr hrn
          have hr' := mem_rangeList_iff.mp hr
          rw [shiftedGet_eq (i := G.minParent n) (by rw [hFsz]; omega),
            hw.1.2 _ hmem.1 (by omega), hmem.2.2,
            shiftedGet_eq (i := r) (by rw [hFsz]; omega), hw.1.2 _ hr'.1 (by omega)]
          exact G.minDist_le_pred hr'.1 hrn hnN
        · intro r hr hrn heq
          have hr' := mem_rangeList_iff.mp hr
          rw [shiftedGet_eq (i := r) (by rw [hFsz]; omega), hw.1.2 _ hr'.1 (by omega),
            shiftedGet_eq (i := G.minParent n) (by rw [hFsz]; omega),
            hw.1.2 _ hmem.1 (by omega), hmem.2.2] at heq
          exact G.minParent_le_of_mem ((G.mem_optParents_iff hsn).mpr ⟨hr'.1, hrn, heq⟩)
      have heq := hopt.unique htarget
      simpa [hret] using heq
    | last =>
      have htarget : IsOptRow .last (fun i j ↦ shiftedGet F s i + G.c i j) rows n
          (G.maxParent n) := by
        rw [isOptRow_iff]
        have hmem := (G.mem_optParents_iff hsn).mp (G.maxParent_mem (le_of_lt hsn) hnN)
        refine ⟨mem_rangeList_iff.mpr ⟨hmem.1, by omega⟩, hmem.2.1, ?_, ?_⟩
        · intro r hr hrn
          have hr' := mem_rangeList_iff.mp hr
          rw [shiftedGet_eq (i := G.maxParent n) (by rw [hFsz]; omega),
            hw.1.2 _ hmem.1 (by omega), hmem.2.2,
            shiftedGet_eq (i := r) (by rw [hFsz]; omega), hw.1.2 _ hr'.1 (by omega)]
          exact G.minDist_le_pred hr'.1 hrn hnN
        · intro r hr hrn heq
          have hr' := mem_rangeList_iff.mp hr
          rw [shiftedGet_eq (i := r) (by rw [hFsz]; omega), hw.1.2 _ hr'.1 (by omega),
            shiftedGet_eq (i := G.maxParent n) (by rw [hFsz]; omega),
            hw.1.2 _ hmem.1 (by omega), hmem.2.2] at heq
          exact G.le_maxParent_of_mem ((G.mem_optParents_iff hsn).mpr ⟨hr'.1, hrn, heq⟩)
      have heq := hopt.unique htarget
      simpa [hret] using heq
  · rw [hst]; omega
  · rw [hsp]; omega

/-- Follow parent pointers backward from `n` to `s` to compute the tree depth in `≤ n - s + 1`
steps and `O(1)` auxiliary space. -/
def traceDepth (s : ℕ) (parents : Array ℕ) (n : ℕ) : CostM ℕ :=
  if h : s < n then
    if hi : n - (s + 1) < parents.size then
      let p := parents[n - (s + 1)]
      if hp : p < n then do
        CostM.tickBoth 1 1
        let d ← traceDepth s parents p
        pure (d + 1)
      else do
        CostM.tickBoth 1 1
        pure 0
    else do
      CostM.tickBoth 1 1
      pure 0
  else do
    CostM.tickBoth 1 1
    pure 0
termination_by n

private theorem traceDepth_spec (G : MongeDAG s N) {π : ℕ → ℕ}
    (hπ : G.IsParentSelection π)
    (hπ_mem : ∀ n, s < n → n ≤ N → π n ∈ G.optParents n) (parents : Array ℕ)
    (hsz : parents.size = N - s)
    (hval : ∀ (k : ℕ) (h1 : s < k) (h2 : k ≤ N), parents[k - (s + 1)]'(by rw [hsz]; omega) = π k)
    (n : ℕ) (hsn : s ≤ n) (hnN : n ≤ N) :
    (traceDepth s parents n).ret = MongeDAG.sptDepth s π n ∧
    (traceDepth s parents n).time.steps ≤ n - s + 1 ∧
    (traceDepth s parents n).time.space ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    unfold traceDepth
    by_cases h : s < n
    · have hi : n - (s + 1) < parents.size := by omega
      have hpeq : parents[n - (s + 1)]'hi = π n := hval n h hnN
      have hmem := (G.mem_optParents_iff h).mp (hπ_mem n h hnN)
      have hp : parents[n - (s + 1)]'hi < n := hpeq ▸ hmem.2.1
      simp only [h, hi, hp, dite_true, TimeM.ret_bind, TimeM.ret_pure,
        CostM.steps_bind, CostM.steps_tickBoth, CostM.steps_pure,
        CostM.space_bind, CostM.space_tickBoth, CostM.space_pure]
      have hrec := ih (π n) hmem.2.1 hmem.1 (by omega)
      rw [hpeq, G.sptDepth_of_parentSelection hπ h hnN]
      refine ⟨by omega, ?_, ?_⟩ <;> omega
    · have hns : n = s := by omega
      subst hns
      simp [MongeDAG.sptDepth_self]

/-- Compute $d_s^{\min}(\lambda, N)$ in $O(N - s + 1)$ time and space
(Section 4, lines 660–675). -/
noncomputable def computeParamDMin (G : MongeDAG s N) (lam : ℝ) : CostM ℕ := do
  let parents ← computeOptParents (G.shift lam) .first
  CostM.withLiveSpace parents.size (traceDepth s parents N)

/-- Compute $d_s^{\max}(\lambda, N)$ in $O(N - s + 1)$ time and space
(Section 4, lines 660–675). -/
noncomputable def computeParamDMax (G : MongeDAG s N) (lam : ℝ) : CostM ℕ := do
  let parents ← computeOptParents (G.shift lam) .last
  CostM.withLiveSpace parents.size (traceDepth s parents N)

/-- Exactness and linear time/space of `computeParamDMin` (using Theorem 3.1 `t_depth`). -/
theorem computeParamDMin_spec (G : MongeDAG s N) (lam : ℝ) :
    (computeParamDMin G lam).ret = G.paramDMin lam N ∧
    (computeParamDMin G lam).time.steps ≤ 182 * (N - s + 1) + 4 ∧
    (computeParamDMin G lam).time.space ≤ 28 * (N - s + 1) + 8 := by
  have hp := computeOptParents_spec (G.shift lam) .first
  obtain ⟨parents, hpar_eq⟩ : ∃ a, (computeOptParents (G.shift lam) .first).ret = a := ⟨_, rfl⟩
  dsimp only at hp
  simp only [hpar_eq] at hp
  have hpsz : parents.size = N - s := hp.1.1
  have ht := traceDepth_spec (G.shift lam) (G.shift lam).isParentSelection_minParent
    (fun _ hn hnN ↦ (G.shift lam).minParent_mem (le_of_lt hn) hnN)
    parents hpsz hp.1.2 N (le_of_lt G.hsN) le_rfl
  have hd := (G.shift lam).sptDepth_minParent_eq_dMin (le_of_lt G.hsN) le_rfl
  simp only [computeParamDMin, TimeM.ret_bind, CostM.ret_withLiveSpace,
    CostM.steps_bind, CostM.steps_withLiveSpace,
    CostM.space_bind, CostM.space_withLiveSpace, hpar_eq]
  refine ⟨by rw [ht.1, hd], by omega, by omega⟩

/-- Exactness and linear time/space of `computeParamDMax` (using Theorem 3.1 `t_depth`). -/
theorem computeParamDMax_spec (G : MongeDAG s N) (lam : ℝ) :
    (computeParamDMax G lam).ret = G.paramDMax lam N ∧
    (computeParamDMax G lam).time.steps ≤ 182 * (N - s + 1) + 4 ∧
    (computeParamDMax G lam).time.space ≤ 28 * (N - s + 1) + 8 := by
  have hp := computeOptParents_spec (G.shift lam) .last
  obtain ⟨parents, hpar_eq⟩ : ∃ a, (computeOptParents (G.shift lam) .last).ret = a := ⟨_, rfl⟩
  dsimp only at hp
  simp only [hpar_eq] at hp
  have hpsz : parents.size = N - s := hp.1.1
  have ht := traceDepth_spec (G.shift lam) (G.shift lam).isParentSelection_maxParent
    (fun _ hn hnN ↦ (G.shift lam).maxParent_mem (le_of_lt hn) hnN)
    parents hpsz hp.1.2 N (le_of_lt G.hsN) le_rfl
  have hd := (G.shift lam).sptDepth_maxParent_eq_dMax (le_of_lt G.hsN) le_rfl
  simp only [computeParamDMax, TimeM.ret_bind, CostM.ret_withLiveSpace,
    CostM.steps_bind, CostM.steps_withLiveSpace,
    CostM.space_bind, CostM.space_withLiveSpace, hpar_eq]
  refine ⟨by rw [ht.1, hd], by omega, by omega⟩

/-- Trace the vertices of a shortest-path tree from `n` back to `s` in `O(n - s + 1)` time and
space, returning them in root-to-`n` order. -/
def tracePathNodesLoop (s : ℕ) (parents : Array ℕ) (n : ℕ) (acc : List ℕ) : CostM (List ℕ) :=
  if h : s < n then
    if hi : n - (s + 1) < parents.size then
      let p := parents[n - (s + 1)]
      if hp : p < n then do
        CostM.tickBoth 1 (acc.length + 1)
        tracePathNodesLoop s parents p (n :: acc)
      else do
        CostM.tickBoth 1 (acc.length + 1)
        pure (n :: acc)
    else do
      CostM.tickBoth 1 (acc.length + 1)
      pure (n :: acc)
  else do
    CostM.tickBoth 1 (acc.length + 1)
    pure (n :: acc)
termination_by n

private theorem tracePathNodesLoop_cost (s : ℕ) (parents : Array ℕ) (n : ℕ) (acc : List ℕ) :
    (tracePathNodesLoop s parents n acc).time.steps ≤ n - s + 1 ∧
    (tracePathNodesLoop s parents n acc).time.space ≤ acc.length + (n - s) + 1 := by
  induction n using Nat.strong_induction_on generalizing acc with
  | ind n ih =>
    unfold tracePathNodesLoop
    by_cases h : s < n
    · by_cases hi : n - (s + 1) < parents.size
      · by_cases hp : parents[n - (s + 1)]'hi < n
        · simp only [h, hi, hp, dite_true, CostM.steps_bind, CostM.steps_tickBoth,
            CostM.space_bind, CostM.space_tickBoth]
          have hrec := ih (parents[n - (s + 1)]'hi) hp (n :: acc)
          simp only [List.length_cons] at hrec
          omega
        · simp [h, hi, hp]
      · simp [h, hi]
    · simp [h]

/-- Linear-time reconstruction of a shortest $M$-link $s$-$N$ path from any
$\lambda \in \Lambda_s(M, N)$ (Section 4, lines 678–696): computes $T_s^{\min}(\lambda)$ and
$T_s^{\max}(\lambda)$ via `computeOptParents`, traces both $s$-$N$ tree paths $P$ and $Q$,
and applies path swapping $Q \oplus_M P$. -/
noncomputable def reconstructPathCostM (G : MongeDAG s N) {M : ℕ}
    (hM₁ : 1 ≤ M) (hM₂ : M ≤ N - s) (lam : ℝ) (hlam : lam ∈ G.lambdaInterval M N) :
    CostM (DAGPath s N M) := do
  let pMin ← computeOptParents (G.shift lam) .first
  let nodesP ← CostM.withLiveSpace pMin.size (tracePathNodesLoop s pMin N [])
  let pMax ← CostM.withLiveSpace nodesP.length (computeOptParents (G.shift lam) .last)
  let nodesQ ← CostM.withLiveSpace (nodesP.length + pMax.size) (tracePathNodesLoop s pMax N [])
  CostM.tickBoth (M + 2) (nodesP.length + nodesQ.length + M + 2)
  pure (G.reconstructFromLambda hM₁ hM₂ lam hlam)

/-- Correctness and linear time/space complexity of `reconstructPathCostM`
(Section 4, lines 689–696): returns a path in $\mathcal{P}_s^*(M, N)$ in $O(N - s + 1)$ time
and space. -/
theorem reconstructPathCostM_spec (G : MongeDAG s N) {M : ℕ}
    (hM₁ : 1 ≤ M) (hM₂ : M ≤ N - s) (lam : ℝ) (hlam : lam ∈ G.lambdaInterval M N) :
    let out := reconstructPathCostM G hM₁ hM₂ lam hlam
    out.ret ∈ G.shortestLinkPaths M N ∧
    out.time.steps ≤ 370 * (N - s + 1) + 12 ∧
    out.time.space ≤ 34 * (N - s + 1) + 12 := by
  have hp1 := computeOptParents_spec (G.shift lam) .first
  have hp2 := computeOptParents_spec (G.shift lam) .last
  obtain ⟨pMin, hpMin_eq⟩ : ∃ a, (computeOptParents (G.shift lam) .first).ret = a := ⟨_, rfl⟩
  obtain ⟨pMax, hpMax_eq⟩ : ∃ a, (computeOptParents (G.shift lam) .last).ret = a := ⟨_, rfl⟩
  dsimp only at hp1 hp2
  simp only [hpMin_eq] at hp1
  simp only [hpMax_eq] at hp2
  have hpMin_sz : pMin.size = N - s := hp1.1.1
  have hpMax_sz : pMax.size = N - s := hp2.1.1
  have ht1 := tracePathNodesLoop_cost s pMin N []
  have ht2 := tracePathNodesLoop_cost s pMax N []
  have hlen1 : (tracePathNodesLoop s pMin N []).ret.length ≤ N - s + 1 := by
    suffices ∀ (k : ℕ) (acc : List ℕ),
        (tracePathNodesLoop s pMin k acc).ret.length ≤ acc.length + (k - s) + 1 by
      simpa using this N []
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro acc
      unfold tracePathNodesLoop
      by_cases h : s < k
      · by_cases hi : k - (s + 1) < pMin.size
        · by_cases hp : pMin[k - (s + 1)]'hi < k
          · simp only [h, hi, hp, dite_true, TimeM.ret_bind]
            have hr := ih (pMin[k - (s + 1)]'hi) hp (k :: acc)
            simp only [List.length_cons] at hr; omega
          · simp [h, hi, hp]
        · simp [h, hi]
      · simp [h]
  have hlen2 : (tracePathNodesLoop s pMax N []).ret.length ≤ N - s + 1 := by
    suffices ∀ (k : ℕ) (acc : List ℕ),
        (tracePathNodesLoop s pMax k acc).ret.length ≤ acc.length + (k - s) + 1 by
      simpa using this N []
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro acc
      unfold tracePathNodesLoop
      by_cases h : s < k
      · by_cases hi : k - (s + 1) < pMax.size
        · by_cases hp : pMax[k - (s + 1)]'hi < k
          · simp only [h, hi, hp, dite_true, TimeM.ret_bind]
            have hr := ih (pMax[k - (s + 1)]'hi) hp (k :: acc)
            simp only [List.length_cons] at hr; omega
          · simp [h, hi, hp]
        · simp [h, hi]
      · simp [h]
  simp only [reconstructPathCostM, TimeM.ret_bind, CostM.ret_withLiveSpace, TimeM.ret_pure,
    CostM.steps_bind, CostM.steps_withLiveSpace, CostM.steps_tickBoth, CostM.steps_pure,
    CostM.space_bind, CostM.space_withLiveSpace, CostM.space_tickBoth, CostM.space_pure,
    hpMin_eq, hpMax_eq]
  refine ⟨G.reconstructFromLambda_mem hM₁ hM₂ lam hlam, ?_, ?_⟩
  · omega
  · simp only [List.length_nil] at ht1 ht2
    omega

end

end Papers.arxiv_2408_00227
