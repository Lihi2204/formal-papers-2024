module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Pham, Hoang Ta, Hoa T. Vu,
   "Constructing Decision Trees from Data Streams", arXiv:2403.19867,
   https://arxiv.org/abs/2403.19867. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotone Binary Search and Batched Multi-Guess Optimization

This module abstracts the shared monotone binary-search engine used by:
- Algorithm 3 (`alg:regression-multiplicative`) and Theorem `thm:main-regression` (3)–(4),
- Algorithm 5 (`alg:classification-multiplicative`) and Theorem `thm:main-classification` (2)–(3),
- Theorem `mpc:regression` (2) and Theorem 11 (2) in the MPC model.

Given a monotone left error `errL : ℕ → ℝ` and an antitone right error `errR : ℕ → ℝ` on
`[1, N]`:
- `monotoneBinarySearch` runs in at most `Nat.log 2 N + 1` iterations (each querying one split),
  finding a feasible split with `errL j ≤ zL` and `errR j ≤ zR` whenever one exists.
- `monotoneBatchSearch` simulates `r` binary-search steps per round using at most `2 ^ r - 1`
  pre-fetched split queries per guess, achieving exact equivalence with `monotoneBinarySearch` in
  `O(1 / β)` rounds when `r = max 1 ⌊β log₂ N⌋₊`.
- `geomGrid` and `intGeomGrid` provide geometric guess grids of size `O((1/ε) log(U/δ))` covering
  any optimal `(zL*, zR*)` up to factor `(1 + ε)`.
- `monotoneGridOptimize` runs all `(zL, zR)` guesses and selects the feasible split minimizing
  `zL + zR`, guaranteeing `errL j + errR j ≤ (1 + ε) * min_{j' ∈ [1, N]} (errL j' + errR j')`.
-/

public section

namespace Papers.arxiv_2403_19867

open Finset

/-! ### Single-guess binary search (`main.tex:589–609`, `759–786`) -/

/-- Recursive binary search loop for a single error-budget guess `(zL, zR)` with step budget `fuel`
on search interval `[jl, jr]`. Returns `some j` upon finding a feasible split (`errL j ≤ zL` and
`errR j ≤ zR`), or `none` if the guess is pruned as infeasible or the interval becomes empty. -/
noncomputable def monotoneBinarySearchLoop (errL errR : ℕ → ℝ) (zL zR : ℝ) :
    ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | fuel + 1, jl, jr =>
    if jl ≤ jr then
      let j := (jl + jr) / 2
      if errL j ≤ zL ∧ errR j ≤ zR then some j
      else if zL < errL j ∧ zR < errR j then none
      else if zL < errL j then
        if j = 0 then none
        else monotoneBinarySearchLoop errL errR zL zR fuel jl (j - 1)
      else
        monotoneBinarySearchLoop errL errR zL zR fuel (j + 1) jr
    else none

/-- Binary search over `[1, N]` using `Nat.log 2 N + 1` iterations. -/
noncomputable def monotoneBinarySearch (N : ℕ) (errL errR : ℕ → ℝ) (zL zR : ℝ) : Option ℕ :=
  monotoneBinarySearchLoop errL errR zL zR (Nat.log 2 N + 1) 1 N

/-- Soundness of `monotoneBinarySearchLoop`: any returned split lies in `[jl, jr]` and satisfies
both `errL j ≤ zL` and `errR j ≤ zR`. -/
theorem monotoneBinarySearchLoop_sound (errL errR : ℕ → ℝ) (zL zR : ℝ) :
    ∀ fuel jl jr j,
      monotoneBinarySearchLoop errL errR zL zR fuel jl jr = some j →
      jl ≤ j ∧ j ≤ jr ∧ errL j ≤ zL ∧ errR j ≤ zR
  | 0, _, _, _, h => by simp [monotoneBinarySearchLoop] at h
  | fuel + 1, jl, jr, j, h => by
    unfold monotoneBinarySearchLoop at h
    split_ifs at h with hle
    · dsimp only at h
      split_ifs at h with hfeas hboth hleft hj0
      · injection h with hEq
        subst hEq
        exact ⟨by omega, by omega, hfeas.1, hfeas.2⟩
      · have ih := monotoneBinarySearchLoop_sound errL errR zL zR fuel jl ((jl + jr) / 2 - 1) j h
        exact ⟨ih.1, by omega, ih.2.2.1, ih.2.2.2⟩
      · have ih := monotoneBinarySearchLoop_sound errL errR zL zR fuel ((jl + jr) / 2 + 1) jr j h
        exact ⟨by omega, ih.2.1, ih.2.2.1, ih.2.2.2⟩

/-- Soundness of `monotoneBinarySearch` on `[1, N]`. -/
theorem monotoneBinarySearch_sound {N : ℕ} (errL errR : ℕ → ℝ) (zL zR : ℝ) {j : ℕ}
    (h : monotoneBinarySearch N errL errR zL zR = some j) :
    1 ≤ j ∧ j ≤ N ∧ errL j ≤ zL ∧ errR j ≤ zR :=
  monotoneBinarySearchLoop_sound errL errR zL zR (Nat.log 2 N + 1) 1 N j h

/-- Completeness of `monotoneBinarySearchLoop`: whenever `errL` is monotone and `errR` is antitone
on `[1, N]`, there exists a feasible split `jStar ∈ [jl, jr]`, and `jr - jl + 1 < 2 ^ fuel`, the
binary search returns some feasible split `j ∈ [jl, jr]`. -/
theorem monotoneBinarySearchLoop_complete {N : ℕ} {errL errR : ℕ → ℝ}
    (hL : ∀ a b, 1 ≤ a → a ≤ b → b ≤ N → errL a ≤ errL b)
    (hR : ∀ a b, 1 ≤ a → a ≤ b → b ≤ N → errR b ≤ errR a)
    {zL zR : ℝ} :
    ∀ fuel jl jr jStar,
      1 ≤ jl → jr ≤ N → jl ≤ jStar → jStar ≤ jr →
      jr - jl + 1 < 2 ^ fuel →
      errL jStar ≤ zL → errR jStar ≤ zR →
      ∃ j, monotoneBinarySearchLoop errL errR zL zR fuel jl jr = some j ∧
        jl ≤ j ∧ j ≤ jr ∧ errL j ≤ zL ∧ errR j ≤ zR
  | 0, jl, jr, jStar, _, _, h1, h2, hlen, _, _ => by
    simp only [pow_zero] at hlen
    omega
  | fuel + 1, jl, jr, jStar, hjl, hjr, h1, h2, hlen, hzL, hzR => by
    have hle : jl ≤ jr := le_trans h1 h2
    set mid := (jl + jr) / 2
    have hmid1 : 1 ≤ mid := by omega
    have hmidN : mid ≤ N := by omega
    unfold monotoneBinarySearchLoop
    rw [ite_eq_left hle]
    dsimp only
    by_cases hfeas : errL mid ≤ zL ∧ errR mid ≤ zR
    · rw [ite_eq_left hfeas]
      exact ⟨mid, rfl, by omega, by omega, hfeas.1, hfeas.2⟩
    · rw [ite_eq_right hfeas]
      by_cases hboth : zL < errL mid ∧ zR < errR mid
      · exfalso
        rcases le_or_gt mid jStar with hmj | hjm
        · exact absurd (hL mid jStar hmid1 hmj (le_trans h2 hjr) |>.trans hzL) (not_le.mpr hboth.1)
        · exact absurd (hR jStar mid (le_trans hjl h1) hjm.le hmidN |>.trans hzR)
            (not_le.mpr hboth.2)
      · rw [ite_eq_right hboth]
        by_cases hleft : zL < errL mid
        · rw [ite_eq_left hleft]
          have hjm : jStar < mid := by
            by_contra hge
            push Not at hge
            exact absurd (hL mid jStar hmid1 hge (le_trans h2 hjr) |>.trans hzL) (not_le.mpr hleft)
          have hmid_ne : mid ≠ 0 := by omega
          rw [ite_eq_right hmid_ne]
          have hlen' : (mid - 1) - jl + 1 < 2 ^ fuel := by
            rw [pow_succ] at hlen
            omega
          obtain ⟨j, hj, hjl', hjr', heL, heR⟩ :=
            monotoneBinarySearchLoop_complete hL hR fuel jl (mid - 1) jStar
              hjl (by omega) h1 (by omega) hlen' hzL hzR
          exact ⟨j, hj, hjl', by omega, heL, heR⟩
        · rw [ite_eq_right hleft]
          have hright : zR < errR mid := by
            by_contra hleR
            exact hfeas ⟨le_of_not_gt hleft, le_of_not_gt hleR⟩
          have hmj : mid < jStar := by
            by_contra hge
            push Not at hge
            exact absurd (hR jStar mid (le_trans hjl h1) hge hmidN |>.trans hzR)
              (not_le.mpr hright)
          have hlen' : jr - (mid + 1) + 1 < 2 ^ fuel := by
            rw [pow_succ] at hlen
            omega
          obtain ⟨j, hj, hjl', hjr', heL, heR⟩ :=
            monotoneBinarySearchLoop_complete hL hR fuel (mid + 1) jr jStar
              (by omega) hjr (by omega) h2 hlen' hzL hzR
          exact ⟨j, hj, by omega, hjr', heL, heR⟩

/-- Completeness of `monotoneBinarySearch` on `[1, N]`. -/
theorem monotoneBinarySearch_complete {N : ℕ} (hN : 0 < N) {errL errR : ℕ → ℝ}
    (hL : ∀ a b, 1 ≤ a → a ≤ b → b ≤ N → errL a ≤ errL b)
    (hR : ∀ a b, 1 ≤ a → a ≤ b → b ≤ N → errR b ≤ errR a)
    {zL zR : ℝ} {jStar : ℕ} (hj1 : 1 ≤ jStar) (hjN : jStar ≤ N)
    (hzL : errL jStar ≤ zL) (hzR : errR jStar ≤ zR) :
    ∃ j, monotoneBinarySearch N errL errR zL zR = some j ∧
      1 ≤ j ∧ j ≤ N ∧ errL j ≤ zL ∧ errR j ≤ zR := by
  have hlen : N - 1 + 1 < 2 ^ (Nat.log 2 N + 1) := by
    rw [Nat.sub_add_cancel hN]
    exact Nat.lt_pow_succ_log_self (by norm_num) N
  exact monotoneBinarySearchLoop_complete hL hR (Nat.log 2 N + 1) 1 N jStar
    le_rfl le_rfl hj1 hjN hlen hzL hzR

/-! ### Batched `r`-step binary search simulation (`main.tex:649–657`) -/

/-- Set of all split points that `r` steps of binary search on `[jl, jr]` can query. -/
def batchQueryPoints : ℕ → ℕ → ℕ → Finset ℕ
  | 0, _, _ => ∅
  | r + 1, jl, jr =>
    if jl ≤ jr then
      let mid := (jl + jr) / 2
      insert mid
        ((if mid = 0 then ∅ else batchQueryPoints r jl (mid - 1)) ∪
          batchQueryPoints r (mid + 1) jr)
    else ∅

/-- At most `2 ^ r - 1` split points are queried across `r` simulated binary-search steps. -/
theorem card_batchQueryPoints_le : ∀ r jl jr, (batchQueryPoints r jl jr).card ≤ 2 ^ r - 1
  | 0, _, _ => by simp [batchQueryPoints]
  | r + 1, jl, jr => by
    unfold batchQueryPoints
    split_ifs with hle
    · have h1 : (if (jl + jr) / 2 = 0 then (∅ : Finset ℕ)
          else batchQueryPoints r jl ((jl + jr) / 2 - 1)).card ≤ 2 ^ r - 1 := by
        split_ifs
        · simp
        · exact card_batchQueryPoints_le r jl ((jl + jr) / 2 - 1)
      have h2 := card_batchQueryPoints_le r ((jl + jr) / 2 + 1) jr
      have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      refine (Finset.card_insert_le _ _).trans ?_
      refine (Nat.add_le_add_right (Finset.card_union_le _ _) 1).trans ?_
      rw [pow_succ]
      omega
    · simp only [Finset.card_empty, Nat.zero_le]

/-- Every query point generated from `[jl, jr]` lies inside `[jl, jr]`. -/
theorem mem_batchQueryPoints_bounds : ∀ r jl jr q,
    q ∈ batchQueryPoints r jl jr → jl ≤ q ∧ q ≤ jr
  | 0, _, _, _, h => by simp [batchQueryPoints] at h
  | r + 1, jl, jr, q, h => by
    unfold batchQueryPoints at h
    split_ifs at h with hle
    · rcases Finset.mem_insert.mp h with rfl | hu
      · omega
      · rcases Finset.mem_union.mp hu with hl | hr
        · split_ifs at hl with hm0
          · simp at hl
          · have hb := mem_batchQueryPoints_bounds r jl ((jl + jr) / 2 - 1) q hl
            omega
        · have hb := mem_batchQueryPoints_bounds r ((jl + jr) / 2 + 1) jr q hr
          omega
    · simp at h

/-- Outcome of simulating `r` steps of binary search on `[jl, jr]`:
either resolved (`Sum.inl (some j)` feasible or `Sum.inl none` infeasible/exhausted), or
continuing on a narrowed interval `Sum.inr (jl', jr')`. -/
noncomputable def monotoneBatchRound (errL errR : ℕ → ℝ) (zL zR : ℝ) :
    ℕ → ℕ → ℕ → Sum (Option ℕ) (ℕ × ℕ)
  | 0, jl, jr => Sum.inr (jl, jr)
  | r + 1, jl, jr =>
    if jl ≤ jr then
      let j := (jl + jr) / 2
      if errL j ≤ zL ∧ errR j ≤ zR then Sum.inl (some j)
      else if zL < errL j ∧ zR < errR j then Sum.inl none
      else if zL < errL j then
        if j = 0 then Sum.inl none
        else monotoneBatchRound errL errR zL zR r jl (j - 1)
      else
        monotoneBatchRound errL errR zL zR r (j + 1) jr
    else Sum.inl none

/-- `monotoneBatchRound` depends on `(errL, errR)` ONLY on `batchQueryPoints r jl jr`. -/
theorem monotoneBatchRound_congr {errL₁ errR₁ errL₂ errR₂ : ℕ → ℝ} {zL zR : ℝ} :
    ∀ r jl jr,
      (∀ q ∈ batchQueryPoints r jl jr, errL₁ q = errL₂ q ∧ errR₁ q = errR₂ q) →
      monotoneBatchRound errL₁ errR₁ zL zR r jl jr =
        monotoneBatchRound errL₂ errR₂ zL zR r jl jr
  | 0, _, _, _ => rfl
  | r + 1, jl, jr, h => by
    unfold monotoneBatchRound
    split_ifs with hle
    · set mid := (jl + jr) / 2
      have hmid_mem : mid ∈ batchQueryPoints (r + 1) jl jr := by
        unfold batchQueryPoints
        rw [ite_eq_left hle]
        exact Finset.mem_insert_self _ _
      have ⟨hLmid, hRmid⟩ := h mid hmid_mem
      dsimp only
      rw [hLmid, hRmid]
      split_ifs with hfeas hboth hleft hmid0
      · rfl
      · rfl
      · rfl
      · apply monotoneBatchRound_congr r jl (mid - 1)
        intro q hq
        apply h q
        unfold batchQueryPoints
        rw [ite_eq_left hle]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simp [mid, hmid0, hq]))
      · apply monotoneBatchRound_congr r (mid + 1) jr
        intro q hq
        apply h q
        unfold batchQueryPoints
        rw [ite_eq_left hle]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hq)
    · rfl

/-- Multi-round batched binary search: performs `rounds` rounds, each simulating `r` steps using
pre-fetched evaluations on `batchQueryPoints r jl jr`. -/
noncomputable def monotoneBatchSearch (errL errR : ℕ → ℝ) (zL zR : ℝ) (r : ℕ) :
    ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | rounds + 1, jl, jr =>
    match monotoneBatchRound errL errR zL zR r jl jr with
    | Sum.inl res => res
    | Sum.inr (jl', jr') => monotoneBatchSearch errL errR zL zR r rounds jl' jr'

/-- One batch round followed by `k` single steps equals `r + k` single steps of binary search. -/
private theorem monotoneBatchRound_bind_loop (errL errR : ℕ → ℝ) (zL zR : ℝ) :
    ∀ r k jl jr,
      (match monotoneBatchRound errL errR zL zR r jl jr with
        | Sum.inl res => res
        | Sum.inr (jl', jr') => monotoneBinarySearchLoop errL errR zL zR k jl' jr') =
        monotoneBinarySearchLoop errL errR zL zR (r + k) jl jr
  | 0, k, jl, jr => by simp [monotoneBatchRound]
  | r + 1, k, jl, jr => by
    rw [show r + 1 + k = (r + k) + 1 by omega]
    conv_lhs => rw [monotoneBatchRound]
    conv_rhs => rw [monotoneBinarySearchLoop]
    by_cases hle : jl ≤ jr
    · simp only [ite_eq_left hle]
      set j := (jl + jr) / 2
      by_cases hfeas : errL j ≤ zL ∧ errR j ≤ zR
      · simp only [ite_eq_left hfeas]
      · simp only [ite_eq_right hfeas]
        by_cases hboth : zL < errL j ∧ zR < errR j
        · simp only [ite_eq_left hboth]
        · simp only [ite_eq_right hboth]
          by_cases hleft : zL < errL j
          · simp only [ite_eq_left hleft]
            by_cases hj0 : j = 0
            · simp only [ite_eq_left hj0]
            · simp only [ite_eq_right hj0]
              exact monotoneBatchRound_bind_loop errL errR zL zR r k jl (j - 1)
          · simp only [ite_eq_right hleft]
            exact monotoneBatchRound_bind_loop errL errR zL zR r k (j + 1) jr
    · simp only [ite_eq_right hle]

/-- Exact equivalence: `rounds` rounds of `r`-step batched binary search produce the exact same
result as `rounds * r` iterations of single-step binary search. -/
theorem monotoneBatchSearch_eq_loop (errL errR : ℕ → ℝ) (zL zR : ℝ) (r : ℕ) :
    ∀ rounds jl jr,
      monotoneBatchSearch errL errR zL zR r rounds jl jr =
        monotoneBinarySearchLoop errL errR zL zR (rounds * r) jl jr
  | 0, jl, jr => by simp [monotoneBatchSearch, monotoneBinarySearchLoop]
  | rounds + 1, jl, jr => by
    unfold monotoneBatchSearch
    have hstep : (rounds + 1) * r = r + rounds * r := by ring
    rw [hstep, ← monotoneBatchRound_bind_loop errL errR zL zR r (rounds * r) jl jr]
    cases monotoneBatchRound errL errR zL zR r jl jr with
    | inl res => rfl
    | inr p => exact monotoneBatchSearch_eq_loop errL errR zL zR r rounds p.1 p.2

/-- Parameter choice for `O(1 / β)` rounds with `≤ N ^ β` queries per round (`main.tex:655`). -/
noncomputable def batchStepSize (N : ℕ) (β : ℝ) : ℕ :=
  max 1 ⌊β * Real.logb 2 (N : ℝ)⌋₊

/-- Round count `⌊2 / β⌋₊ + 1 = O(1 / β)` sufficient for `batchStepSize N β`. -/
noncomputable def batchRoundCount (β : ℝ) : ℕ :=
  ⌊2 / β⌋₊ + 1

/-- Each batched round queries at most `N ^ β` split points per guess (for `1 ≤ N`, `0 < β`). -/
theorem batchQueryPoints_card_le_rpow {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ0 : 0 < β) (jl jr : ℕ) :
    ((batchQueryPoints (batchStepSize N β) jl jr).card : ℝ) ≤ (N : ℝ) ^ β := by
  have hcard : (batchQueryPoints (batchStepSize N β) jl jr).card ≤ 2 ^ batchStepSize N β - 1 :=
    card_batchQueryPoints_le _ jl jr
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNrpow : (1 : ℝ) ≤ (N : ℝ) ^ β := Real.one_le_rpow hN1 hβ0.le
  by_cases h1 : ⌊β * Real.logb 2 (N : ℝ)⌋₊ ≤ 1
  · have hmax : batchStepSize N β = 1 := max_eq_left h1
    rw [hmax] at hcard
    have hle1 : (batchQueryPoints (batchStepSize N β) jl jr).card ≤ 1 := by
      rw [hmax]
      simpa using hcard
    exact (Nat.cast_le.mpr hle1).trans (by simpa using hNrpow)
  · push Not at h1
    have hmax : batchStepSize N β = ⌊β * Real.logb 2 (N : ℝ)⌋₊ := max_eq_right h1.le
    have hcard' : (batchQueryPoints (batchStepSize N β) jl jr).card ≤
        2 ^ ⌊β * Real.logb 2 (N : ℝ)⌋₊ - 1 := by
      rw [hmax] at hcard ⊢
      exact hcard
    have hpow_le : ((2 ^ ⌊β * Real.logb 2 (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (⌊β * Real.logb 2 (N : ℝ)⌋₊ : ℝ) := by
      rw [Real.rpow_natCast]
      have h1le : 1 ≤ 2 ^ ⌊β * Real.logb 2 (N : ℝ)⌋₊ := Nat.one_le_pow _ 2 (by norm_num)
      rw [Nat.cast_sub h1le]
      push_cast
      linarith
    have hfloor : (⌊β * Real.logb 2 (N : ℝ)⌋₊ : ℝ) ≤ β * Real.logb 2 (N : ℝ) :=
      Nat.floor_le (mul_nonneg hβ0.le (Real.logb_nonneg (by norm_num) hN1))
    have hrpow_eq : (2 : ℝ) ^ (β * Real.logb 2 (N : ℝ)) = (N : ℝ) ^ β := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hNpos]
    calc ((batchQueryPoints (batchStepSize N β) jl jr).card : ℝ)
        ≤ ((2 ^ ⌊β * Real.logb 2 (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard'
      _ ≤ (2 : ℝ) ^ (⌊β * Real.logb 2 (N : ℝ)⌋₊ : ℝ) := hpow_le
      _ ≤ (2 : ℝ) ^ (β * Real.logb 2 (N : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hfloor
      _ = (N : ℝ) ^ β := hrpow_eq

/-- `batchRoundCount β * batchStepSize N β` binary-search steps strictly exceed `log₂ N`, so
`N < 2 ^ (batchRoundCount β * batchStepSize N β)` for all `1 ≤ N` and `0 < β`. -/
theorem lt_two_pow_batchRoundCount_mul {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ0 : 0 < β) :
    N < 2 ^ (batchRoundCount β * batchStepSize N β) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  suffices hR : (N : ℝ) < (2 : ℝ) ^ ((batchRoundCount β * batchStepSize N β : ℕ) : ℝ) by
    rw [Real.rpow_natCast] at hR
    exact_mod_cast hR
  have hlog : Real.logb 2 (N : ℝ) < ((batchRoundCount β * batchStepSize N β : ℕ) : ℝ) := by
    have ht : 2 / β < (batchRoundCount β : ℝ) := by
      unfold batchRoundCount
      push_cast
      exact Nat.lt_floor_add_one (2 / β)
    by_cases hx : 1 ≤ β * Real.logb 2 (N : ℝ)
    · have hfl_gt : (β * Real.logb 2 (N : ℝ)) / 2 < (⌊β * Real.logb 2 (N : ℝ)⌋₊ : ℝ) := by
        have hlt := Nat.lt_floor_add_one (β * Real.logb 2 (N : ℝ))
        have hfl_ge1 : (1 : ℝ) ≤ (⌊β * Real.logb 2 (N : ℝ)⌋₊ : ℝ) := by
          exact_mod_cast (Nat.le_floor (by simpa using hx))
        by_cases hx2 : β * Real.logb 2 (N : ℝ) < 2
        · linarith
        · push Not at hx2
          linarith
      have hr : (β * Real.logb 2 (N : ℝ)) / 2 < (batchStepSize N β : ℝ) := by
        have hle : (⌊β * Real.logb 2 (N : ℝ)⌋₊ : ℝ) ≤ (batchStepSize N β : ℝ) := by
          exact_mod_cast le_max_right 1 ⌊β * Real.logb 2 (N : ℝ)⌋₊
        linarith
      have hprod : (2 / β) * ((β * Real.logb 2 (N : ℝ)) / 2) = Real.logb 2 (N : ℝ) := by
        field_simp
      have hpos1 : 0 < 2 / β := by positivity
      have hpos2 : 0 < (β * Real.logb 2 (N : ℝ)) / 2 := by linarith
      rw [Nat.cast_mul, ← hprod]
      exact mul_lt_mul'' ht hr hpos1.le hpos2.le
    · push Not at hx
      have hlog_lt : Real.logb 2 (N : ℝ) < 1 / β := by
        rw [lt_div_iff₀ hβ0, mul_comm]
        exact hx
      have h1le : (1 : ℝ) ≤ (batchStepSize N β : ℝ) := by
        exact_mod_cast le_max_left 1 ⌊β * Real.logb 2 (N : ℝ)⌋₊
      have ht1 : 1 / β < (batchRoundCount β : ℝ) := by
        have : 1 / β < 2 / β := div_lt_div_of_pos_right (by norm_num) hβ0
        linarith
      rw [Nat.cast_mul]
      nlinarith
  calc (N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (N : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
    _ < (2 : ℝ) ^ ((batchRoundCount β * batchStepSize N β : ℕ) : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlog

/-! ### Geometric guess grids (`main.tex:313`, `586`, `756`) -/

/-- Logarithmic bound `log_{1 + ε}(x) ≤ (2 / ε) * log x` for `x ≥ 1` and `0 < ε ≤ 1`
(`main.tex:313`). -/
theorem logb_one_add_le {x ε : ℝ} (hx : 1 ≤ x) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Real.logb (1 + ε) x ≤ (2 / ε) * Real.log x := by
  rw [Real.logb]
  have hlog_ge : ε / 2 ≤ Real.log (1 + ε) := by
    have h1 := Real.le_log_one_add_of_nonneg hε0.le
    have h2 : ε / 2 ≤ 2 * ε / (ε + 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hpos : 0 < ε / 2 := by positivity
  calc Real.log x / Real.log (1 + ε)
      ≤ Real.log x / (ε / 2) := div_le_div_of_nonneg_left hlogx hpos hlog_ge
    _ = (2 / ε) * Real.log x := by field_simp

/-- Geometric guess grid `{0} ∪ {δmin * (1 + ε)^k | k ≤ ⌈log_{1+ε}(U / δmin)⌉}` for real
errors bounded above by `U` with positive floor `δmin`. -/
noncomputable def geomGrid (δmin U ε : ℝ) : List ℝ :=
  0 :: (List.range (⌈Real.logb (1 + ε) (U / δmin)⌉₊ + 1)).map
    fun k => δmin * (1 + ε) ^ k

/-- Length of `geomGrid δmin U ε` is `⌈log_{1 + ε}(U / δmin)⌉₊ + 2`. -/
theorem length_geomGrid (δmin U ε : ℝ) :
    (geomGrid δmin U ε).length = ⌈Real.logb (1 + ε) (U / δmin)⌉₊ + 2 := by
  simp [geomGrid]

/-- Covering property of `geomGrid`: any `z ∈ [0, U]` with `z = 0 ∨ δmin ≤ z` is approximated
above within factor `(1 + ε)` by some element of `geomGrid δmin U ε`. -/
theorem exists_mem_geomGrid_approx {δmin U ε z : ℝ} (hδ : 0 < δmin) (hε : 0 < ε)
    (hz0 : 0 ≤ z) (hzU : z ≤ U) (hfloor : z = 0 ∨ δmin ≤ z) :
    ∃ g ∈ geomGrid δmin U ε, z ≤ g ∧ g ≤ (1 + ε) * z := by
  rcases hfloor with rfl | hge
  · exact ⟨0, by simp [geomGrid], le_rfl, by simp⟩
  · have h1ε : 1 < 1 + ε := by linarith
    have hz_pos : 0 < z := lt_of_lt_of_le hδ hge
    set k := ⌈Real.logb (1 + ε) (z / δmin)⌉₊
    have hk_le : k ≤ ⌈Real.logb (1 + ε) (U / δmin)⌉₊ := by
      apply Nat.ceil_mono
      exact Real.logb_le_logb_of_le h1ε (div_pos hz_pos hδ) (div_le_div_of_nonneg_right hzU hδ.le)
    have hmem : δmin * (1 + ε) ^ k ∈ geomGrid δmin U ε := by
      simp only [geomGrid, List.mem_cons, List.mem_map, List.mem_range]
      exact Or.inr ⟨k, Nat.lt_succ_of_le hk_le, rfl⟩
    refine ⟨δmin * (1 + ε) ^ k, hmem, ?_, ?_⟩
    · have hceil : Real.logb (1 + ε) (z / δmin) ≤ (k : ℝ) := Nat.le_ceil _
      have hrpow : z / δmin ≤ (1 + ε) ^ k := by
        calc z / δmin = (1 + ε) ^ Real.logb (1 + ε) (z / δmin) :=
              (Real.rpow_logb (by linarith) h1ε.ne' (div_pos hz_pos hδ)).symm
          _ ≤ (1 + ε) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le h1ε.le hceil
          _ = (1 + ε) ^ k := Real.rpow_natCast _ k
      exact (div_le_iff₀ hδ).mp hrpow |>.trans_eq (mul_comm _ _)
    · rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · simp only [hk0, pow_zero, mul_one]
        nlinarith
      · have hprev : ((k - 1 : ℕ) : ℝ) < Real.logb (1 + ε) (z / δmin) := by
          by_contra hle
          push Not at hle
          have hk' : k ≤ k - 1 := Nat.ceil_le.mpr hle
          omega
        have hrpow : (1 + ε) ^ (k - 1) < z / δmin := by
          calc (1 + ε) ^ (k - 1) = (1 + ε) ^ ((k - 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
            _ < (1 + ε) ^ Real.logb (1 + ε) (z / δmin) :=
                Real.rpow_lt_rpow_of_exponent_lt h1ε hprev
            _ = z / δmin := Real.rpow_logb (by linarith) h1ε.ne' (div_pos hz_pos hδ)
        have hmul : δmin * (1 + ε) ^ (k - 1) < z := by
          have := (lt_div_iff₀ hδ).mp hrpow
          linarith
        have hpow : (1 + ε) ^ k = (1 + ε) * (1 + ε) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow]
        nlinarith

/-- Integer geometric guess grid `{0, 1 + ε, (1 + ε)^2, ..., (1 + ε)^(⌈log_{1+ε} U⌉₊ + 1)}`
matching Algorithm 5 (`main.tex:756`). -/
noncomputable def intGeomGrid (U : ℕ) (ε : ℝ) : List ℝ :=
  0 :: (List.range (⌈Real.logb (1 + ε) (U : ℝ)⌉₊ + 1)).map
    fun k => (1 + ε) ^ (k + 1)

/-- Length of `intGeomGrid U ε` is `⌈log_{1 + ε} U⌉₊ + 2`. -/
theorem length_intGeomGrid (U : ℕ) (ε : ℝ) :
    (intGeomGrid U ε).length = ⌈Real.logb (1 + ε) (U : ℝ)⌉₊ + 2 := by
  simp [intGeomGrid]

/-- Covering property of `intGeomGrid`: every integer `z ∈ {0, 1, ..., U}` is approximated above
within factor `(1 + ε)` by some element of `intGeomGrid U ε`. -/
theorem exists_mem_intGeomGrid_approx {U z : ℕ} {ε : ℝ} (hε : 0 < ε) (hzU : z ≤ U) :
    ∃ g ∈ intGeomGrid U ε, (z : ℝ) ≤ g ∧ g ≤ (1 + ε) * (z : ℝ) := by
  rcases Nat.eq_zero_or_pos z with rfl | hzpos
  · exact ⟨0, by simp [intGeomGrid], by simp, by simp⟩
  · have h1ε : 1 < 1 + ε := by linarith
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hzpos
    have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (lt_of_lt_of_le hzpos hzU)
    by_cases hz_eq1 : z = 1
    · subst hz_eq1
      refine ⟨(1 + ε) ^ (0 + 1), ?_, ?_, ?_⟩
      · simp only [intGeomGrid, List.mem_cons, List.mem_map, List.mem_range]
        exact Or.inr ⟨0, Nat.succ_pos _, rfl⟩
      · simp [hε.le]
      · simp
    · have hz_gt1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (show 1 < z by omega)
      set k := ⌈Real.logb (1 + ε) (z : ℝ)⌉₊
      have hkpos : 0 < k := by
        apply Nat.ceil_pos.mpr
        exact Real.logb_pos h1ε hz_gt1
      have hk_le : k - 1 < ⌈Real.logb (1 + ε) (U : ℝ)⌉₊ + 1 := by
        have hmono : k ≤ ⌈Real.logb (1 + ε) (U : ℝ)⌉₊ :=
          Nat.ceil_mono (Real.logb_le_logb_of_le h1ε (by positivity) (by exact_mod_cast hzU))
        omega
      have hmem : (1 + ε) ^ ((k - 1) + 1) ∈ intGeomGrid U ε := by
        simp only [intGeomGrid, List.mem_cons, List.mem_map, List.mem_range]
        exact Or.inr ⟨k - 1, hk_le, rfl⟩
      rw [Nat.sub_add_cancel hkpos] at hmem
      refine ⟨(1 + ε) ^ k, hmem, ?_, ?_⟩
      · have hceil : Real.logb (1 + ε) (z : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
        calc (z : ℝ) = (1 + ε) ^ Real.logb (1 + ε) (z : ℝ) :=
              (Real.rpow_logb (by linarith) h1ε.ne' (by positivity)).symm
          _ ≤ (1 + ε) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le h1ε.le hceil
          _ = (1 + ε) ^ k := Real.rpow_natCast _ k
      · have hprev : ((k - 1 : ℕ) : ℝ) < Real.logb (1 + ε) (z : ℝ) := by
          by_contra hle
          push Not at hle
          have hk' : k ≤ k - 1 := Nat.ceil_le.mpr hle
          omega
        have hrpow : (1 + ε) ^ (k - 1) < (z : ℝ) := by
          calc (1 + ε) ^ (k - 1) = (1 + ε) ^ ((k - 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
            _ < (1 + ε) ^ Real.logb (1 + ε) (z : ℝ) :=
                Real.rpow_lt_rpow_of_exponent_lt h1ε hprev
            _ = (z : ℝ) := Real.rpow_logb (by linarith) h1ε.ne' (by positivity)
        have hpow : (1 + ε) ^ k = (1 + ε) * (1 + ε) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow]
        nlinarith

/-! ### Multi-guess optimization over a grid (`main.tex:586–611`, `755–789`) -/

/-- Fold over all candidate `(zL, zR)` pairs in `grid × grid` using a single-guess solver
`search : ℝ → ℝ → Option ℕ`, returning the feasible split `j` with minimum certificate
`zL + zR` (defaulting to `1` if no guess succeeds). -/
noncomputable def selectBestFeasible (grid : List ℝ) (search : ℝ → ℝ → Option ℕ) : ℕ :=
  let candidates : List (ℕ × ℝ) :=
    grid.flatMap fun zL =>
      grid.filterMap fun zR =>
        (search zL zR).map fun j => (j, zL + zR)
  match candidates.foldl
      (fun acc p => match acc with
        | none => some p
        | some best => if p.2 < best.2 then some p else some best)
      none with
  | none => 1
  | some best => best.1

private theorem foldl_min_snd_spec (l : List (ℕ × ℝ)) (init : Option (ℕ × ℝ)) :
    let step := fun (acc : Option (ℕ × ℝ)) (p : ℕ × ℝ) =>
      match acc with
      | none => some p
      | some best => if p.2 < best.2 then some p else some best
    (∀ b, l.foldl step init = some b →
      (init = some b ∨ b ∈ l) ∧
      (∀ a, init = some a → b.2 ≤ a.2) ∧
      (∀ p ∈ l, b.2 ≤ p.2)) ∧
    (l.foldl step init = none → init = none ∧ l = []) := by
  induction l generalizing init with
  | nil =>
    refine ⟨fun b hb => ?_, fun h => ⟨h, rfl⟩⟩
    simp only [List.foldl_nil] at hb
    refine ⟨Or.inl hb, fun a ha => ?_, by simp⟩
    rw [hb] at ha
    cases ha
    rfl
  | cons x xs ih =>
    intro step
    dsimp only [List.foldl_cons]
    have hih := ih (step init x)
    constructor
    · intro b hb
      obtain ⟨hmem, hinit, hxs⟩ := hih.1 b hb
      have hstep_mem : ∀ c, step init x = some c →
          (init = some c ∨ c = x) ∧ (∀ a, init = some a → c.2 ≤ a.2) ∧ c.2 ≤ x.2 := by
        intro c hc
        rcases init with _ | a
        · simp only [step] at hc
          injection hc with hcx
          subst hcx
          exact ⟨Or.inr rfl, (fun _ ha => nomatch ha), le_rfl⟩
        · simp only [step] at hc
          split_ifs at hc with hlt
          · injection hc with hcx
            subst hcx
            exact ⟨Or.inr rfl, fun a' ha' => by injection ha' with ha; subst ha; exact hlt.le,
              le_rfl⟩
          · injection hc with hca
            subst hca
            exact ⟨Or.inl rfl, fun a' ha' => by injection ha' with ha; subst ha; exact le_rfl,
              le_of_not_gt hlt⟩
      have hstep_some : ∃ c : ℕ × ℝ, step init x = some c := by
        rcases init with _ | a
        · exact ⟨x, rfl⟩
        · simp only [step]
          split_ifs
          · exact ⟨x, rfl⟩
          · exact ⟨a, rfl⟩
      obtain ⟨c, hc⟩ := hstep_some
      obtain ⟨hcmem, hcle_init, hcle_x⟩ := hstep_mem c hc
      have hbc : b.2 ≤ c.2 := hinit c hc
      refine ⟨?_, fun a ha => hbc.trans (hcle_init a ha), fun p hp => ?_⟩
      · rcases hmem with hstep_eq | hbxs
        · rw [hc] at hstep_eq
          injection hstep_eq with hcb
          subst hcb
          rcases hcmem with h1 | rfl
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem x hbxs)
      · rcases List.mem_cons.mp hp with rfl | hpxs
        · exact hbc.trans hcle_x
        · exact hxs p hpxs
    · intro hnone
      obtain ⟨hstep_none, _⟩ := hih.2 hnone
      cases init <;> simp [step] at hstep_none
      split_ifs at hstep_none

/-- Generic optimality theorem for `selectBestFeasible` paired with any sound & complete
single-guess search over a covering grid `grid`. -/
theorem selectBestFeasible_approx {N : ℕ} {errL errR : ℕ → ℝ} {grid : List ℝ}
    {search : ℝ → ℝ → Option ℕ}
    (hsound : ∀ zL zR j, search zL zR = some j →
      1 ≤ j ∧ j ≤ N ∧ errL j ≤ zL ∧ errR j ≤ zR)
    {zL0 zR0 : ℝ} (hzL0 : zL0 ∈ grid) (hzR0 : zR0 ∈ grid)
    (hcomplete : ∃ j0, search zL0 zR0 = some j0) :
    let jOut := selectBestFeasible grid search
    1 ≤ jOut ∧ jOut ≤ N ∧ errL jOut + errR jOut ≤ zL0 + zR0 := by
  intro jOut
  set candidates : List (ℕ × ℝ) :=
    grid.flatMap fun zL =>
      grid.filterMap fun zR =>
        (search zL zR).map fun j => (j, zL + zR)
  obtain ⟨j0, hj0⟩ := hcomplete
  have hmem0 : (j0, zL0 + zR0) ∈ candidates := by
    simp only [candidates, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff]
    exact ⟨zL0, hzL0, zR0, hzR0, j0, hj0, rfl⟩
  have hspec := foldl_min_snd_spec candidates none
  set res := candidates.foldl
    (fun acc p => match acc with
      | none => some p
      | some best => if p.2 < best.2 then some p else some best)
    none
  cases hres : res with
  | none =>
    have hempty := (hspec.2 hres).2
    rw [hempty] at hmem0
    cases hmem0
  | some best =>
    have hbest := hspec.1 best hres
    have hbest_mem : best ∈ candidates := by
      rcases hbest.1 with h | h
      · cases h
      · exact h
    simp only [candidates, List.mem_flatMap, List.mem_filterMap,
      Option.map_eq_some_iff] at hbest_mem
    obtain ⟨zL, _, zR, _, j, hj, hpair⟩ := hbest_mem
    have hj_sound := hsound zL zR j hj
    have hle0 : best.2 ≤ zL0 + zR0 := hbest.2.2 (j0, zL0 + zR0) hmem0
    have hjOut_eq : jOut = best.1 := by simp [jOut, selectBestFeasible, res, hres, candidates]
    rw [hjOut_eq, ← hpair] at *
    exact ⟨hj_sound.1, hj_sound.2.1, by linarith [hj_sound.2.2.1, hj_sound.2.2.2]⟩

/-- Multi-guess binary search optimizer (`O(log N)` passes) over a grid `grid`. -/
noncomputable def monotoneGridOptimize (N : ℕ) (errL errR : ℕ → ℝ) (grid : List ℝ) : ℕ :=
  selectBestFeasible grid (monotoneBinarySearch N errL errR)

/-- Multi-guess batched binary search optimizer (`O(1 / β)` rounds) over a grid `grid`. -/
noncomputable def monotoneBatchGridOptimize (N : ℕ) (errL errR : ℕ → ℝ) (grid : List ℝ)
    (r rounds : ℕ) : ℕ :=
  selectBestFeasible grid (fun zL zR => monotoneBatchSearch errL errR zL zR r rounds 1 N)

/-- `(1 + ε)`-multiplicative approximation theorem for `monotoneGridOptimize`. -/
theorem monotoneGridOptimize_approx {N : ℕ} (hN : 0 < N) {errL errR : ℕ → ℝ}
    (hL : ∀ a b, 1 ≤ a → a ≤ b → b ≤ N → errL a ≤ errL b)
    (hR : ∀ a b, 1 ≤ a → a ≤ b → b ≤ N → errR b ≤ errR a)
    {grid : List ℝ} {ε : ℝ} {jStar : ℕ} (hj1 : 1 ≤ jStar) (hjN : jStar ≤ N)
    (hcovL : ∃ zL ∈ grid, errL jStar ≤ zL ∧ zL ≤ (1 + ε) * errL jStar)
    (hcovR : ∃ zR ∈ grid, errR jStar ≤ zR ∧ zR ≤ (1 + ε) * errR jStar) :
    let jOut := monotoneGridOptimize N errL errR grid
    1 ≤ jOut ∧ jOut ≤ N ∧
      errL jOut + errR jOut ≤ (1 + ε) * (errL jStar + errR jStar) := by
  obtain ⟨zL0, hzL_mem, hzL_ge, hzL_le⟩ := hcovL
  obtain ⟨zR0, hzR_mem, hzR_ge, hzR_le⟩ := hcovR
  have hcomp := monotoneBinarySearch_complete hN hL hR hj1 hjN hzL_ge hzR_ge
  have hsel := selectBestFeasible_approx (N := N) (errL := errL) (errR := errR) (grid := grid)
    (search := monotoneBinarySearch N errL errR)
    (fun zL zR j h => monotoneBinarySearch_sound errL errR zL zR h)
    hzL_mem hzR_mem ⟨hcomp.choose, hcomp.choose_spec.1⟩
  refine ⟨hsel.1, hsel.2.1, ?_⟩
  have hsum : errL (monotoneGridOptimize N errL errR grid) +
      errR (monotoneGridOptimize N errL errR grid) ≤ zL0 + zR0 := hsel.2.2
  linarith

/-- `(1 + ε)`-multiplicative approximation theorem for `monotoneBatchGridOptimize` whenever
`N < 2 ^ (rounds * r)`. -/
theorem monotoneBatchGridOptimize_approx {N : ℕ} (hN : 0 < N) {errL errR : ℕ → ℝ}
    (hL : ∀ a b, 1 ≤ a → a ≤ b → b ≤ N → errL a ≤ errL b)
    (hR : ∀ a b, 1 ≤ a → a ≤ b → b ≤ N → errR b ≤ errR a)
    {grid : List ℝ} {ε : ℝ} {r rounds : ℕ} (hsteps : N < 2 ^ (rounds * r))
    {jStar : ℕ} (hj1 : 1 ≤ jStar) (hjN : jStar ≤ N)
    (hcovL : ∃ zL ∈ grid, errL jStar ≤ zL ∧ zL ≤ (1 + ε) * errL jStar)
    (hcovR : ∃ zR ∈ grid, errR jStar ≤ zR ∧ zR ≤ (1 + ε) * errR jStar) :
    let jOut := monotoneBatchGridOptimize N errL errR grid r rounds
    1 ≤ jOut ∧ jOut ≤ N ∧
      errL jOut + errR jOut ≤ (1 + ε) * (errL jStar + errR jStar) := by
  obtain ⟨zL0, hzL_mem, hzL_ge, hzL_le⟩ := hcovL
  obtain ⟨zR0, hzR_mem, hzR_ge, hzR_le⟩ := hcovR
  have hlen : N - 1 + 1 < 2 ^ (rounds * r) := by rwa [Nat.sub_add_cancel hN]
  have hcomp_loop := monotoneBinarySearchLoop_complete hL hR (rounds * r) 1 N jStar
    le_rfl le_rfl hj1 hjN hlen hzL_ge hzR_ge
  have hcomp : ∃ j0, monotoneBatchSearch errL errR zL0 zR0 r rounds 1 N = some j0 := by
    rw [monotoneBatchSearch_eq_loop]
    exact ⟨hcomp_loop.choose, hcomp_loop.choose_spec.1⟩
  have hsel := selectBestFeasible_approx (N := N) (errL := errL) (errR := errR) (grid := grid)
    (search := fun zL zR => monotoneBatchSearch errL errR zL zR r rounds 1 N)
    (fun zL zR j h => by
      rw [monotoneBatchSearch_eq_loop] at h
      exact monotoneBinarySearchLoop_sound errL errR zL zR (rounds * r) 1 N j h)
    hzL_mem hzR_mem hcomp
  refine ⟨hsel.1, hsel.2.1, ?_⟩
  have hsum : errL (monotoneBatchGridOptimize N errL errR grid r rounds) +
      errR (monotoneBatchGridOptimize N errL errR grid r rounds) ≤ zL0 + zR0 := hsel.2.2
  linarith

/-- Membership characterization for `intGeomGrid U ε`. -/
theorem mem_intGeomGrid_iff {U : ℕ} {ε g : ℝ} :
    g ∈ intGeomGrid U ε ↔
      g = 0 ∨ ∃ k < ⌈Real.logb (1 + ε) (U : ℝ)⌉₊ + 1, g = (1 + ε) ^ (k + 1) := by
  simp only [intGeomGrid, List.mem_cons, List.mem_map, List.mem_range]
  constructor
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨k, hk, rfl⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨k, hk, rfl⟩

/-- If no split `j ∈ [1, N]` satisfies `errL j ≤ zL ∧ errR j ≤ zR`, then `monotoneBinarySearch`
returns `none`. -/
theorem monotoneBinarySearch_eq_none_of_infeasible {N : ℕ} {errL errR : ℕ → ℝ} {zL zR : ℝ}
    (hinf : ∀ j, 1 ≤ j → j ≤ N → ¬(errL j ≤ zL ∧ errR j ≤ zR)) :
    monotoneBinarySearch N errL errR zL zR = none := by
  cases h : monotoneBinarySearch N errL errR zL zR with
  | none => rfl
  | some j =>
    have hs := monotoneBinarySearch_sound errL errR zL zR h
    exact (hinf j hs.1 hs.2.1 ⟨hs.2.2.1, hs.2.2.2⟩).elim

/-- If the initial midpoint `(1 + N) / 2` is already feasible for `(zL, zR)`, then
`monotoneBinarySearch` terminates on step 1 and returns `some ((1 + N) / 2)`. -/
theorem monotoneBinarySearch_eq_some_mid {N : ℕ} (hN : 1 ≤ N) {errL errR : ℕ → ℝ} {zL zR : ℝ}
    (hL : errL ((1 + N) / 2) ≤ zL) (hR : errR ((1 + N) / 2) ≤ zR) :
    monotoneBinarySearch N errL errR zL zR = some ((1 + N) / 2) := by
  unfold monotoneBinarySearch monotoneBinarySearchLoop
  rw [ite_eq_left hN]
  exact ite_eq_left ⟨hL, hR⟩

/-- If every feasible `(zL, zR)` pair in `grid × grid` returns the same split `j0` (and at least
one pair is feasible), then `monotoneGridOptimize` outputs `j0`. -/
theorem monotoneGridOptimize_eq_of_unique_hit {N : ℕ} {errL errR : ℕ → ℝ} {grid : List ℝ} {j0 : ℕ}
    (hex : ∃ zL ∈ grid, ∃ zR ∈ grid, monotoneBinarySearch N errL errR zL zR = some j0)
    (huniq : ∀ zL ∈ grid, ∀ zR ∈ grid, ∀ j,
      monotoneBinarySearch N errL errR zL zR = some j → j = j0) :
    monotoneGridOptimize N errL errR grid = j0 := by
  set candidates : List (ℕ × ℝ) :=
    grid.flatMap fun zL =>
      grid.filterMap fun zR =>
        (monotoneBinarySearch N errL errR zL zR).map fun j => (j, zL + zR)
  obtain ⟨zL0, hzL0, zR0, hzR0, hj0⟩ := hex
  have hmem0 : (j0, zL0 + zR0) ∈ candidates := by
    simp only [candidates, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff]
    exact ⟨zL0, hzL0, zR0, hzR0, j0, hj0, rfl⟩
  have hspec := foldl_min_snd_spec candidates none
  set res := candidates.foldl
    (fun acc p => match acc with
      | none => some p
      | some best => if p.2 < best.2 then some p else some best)
    none
  cases hres : res with
  | none =>
    have hempty := (hspec.2 hres).2
    rw [hempty] at hmem0
    cases hmem0
  | some best =>
    have hbest_mem : best ∈ candidates := by
      rcases (hspec.1 best hres).1 with h | h
      · cases h
      · exact h
    simp only [candidates, List.mem_flatMap, List.mem_filterMap,
      Option.map_eq_some_iff] at hbest_mem
    obtain ⟨zL, hzL, zR, hzR, j, hj, hpair⟩ := hbest_mem
    have hOut : monotoneGridOptimize N errL errR grid = best.1 := by
      simp [monotoneGridOptimize, selectBestFeasible, res, hres, candidates]
    rw [hOut, ← hpair]
    exact huniq zL hzL zR hzR j hj

end Papers.arxiv_2403_19867
