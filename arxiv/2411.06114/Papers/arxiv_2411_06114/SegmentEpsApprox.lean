module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Mashghdoust, Stephane Durocher,
   "Hyperplane Distance Depth", arXiv:2411.06114, https://arxiv.org/abs/2411.06114. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06114.Defs
public import Papers.arxiv_2411_06114.RealRAM
public import Papers.arxiv_2411_06114.DiscrepancyHalving
public import Papers.arxiv_2411_06114.CellSampling

import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Real-RAM Segment `(1 / (2 c'))`-Approximations via Block Discrepancy Halving

Combines `rHalvePairsAuto` (`DiscrepancyHalving.lean`) and `rCellSamples` (`CellSampling.lean`)
via `√N`-sized chunked halving into a deterministic `O_d(|H|^{d+1})` real-RAM algorithm
`rEpsApproxSegments d c' H` producing a constant-size `(1 / (2 c'))`-approximation for all
open-segment crossing ranges in `ℝ^d`.

## Main definitions

- `approxThreshold`: constant size threshold `M₀(d, c') = (800 (d + 1) (c' + 1))^8`.
- `roundStepConst`: per-round step-count constant for block discrepancy halving.
- `rEpsApproxSegments`: iterated block-halving `(1 / (2 c'))`-approximation.

## Main results

- `ramSteps_rEpsApproxSegments_le`: `ramSteps (rEpsApproxSegments d c' H) ≤ 2 * roundStepConst d *
  |H|^{d+1}`.
- `ramEval_rEpsApproxSegments_length_le`, `ramEval_rEpsApproxSegments_pos`,
  `ramEval_rEpsApproxSegments_subset`: size and subset invariants.
- `ramEval_rEpsApproxSegments_half_err`: uniform relative crossing-count error `≤ 1 / (2 c')` over
  all segments `pq` in `ℝ^d`.
-/

public section

namespace Papers.arxiv_2411_06114

/-! ### Pairing, Cartesian Products, and Balanced Chunk Partitioning -/

/-- Length of the list-based Cartesian product `xs × ys`. -/
public theorem length_cartesian {α β : Type} (xs : List α) (ys : List β) :
    (xs.flatMap (fun x => ys.map (fun y => (x, y)))).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
    ring

private def pairUp {α : Type} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: pairUp rest
  | _ => []

private lemma length_pairUp {α : Type} : ∀ xs : List α, (pairUp xs).length = xs.length / 2
  | [] => by simp [pairUp]
  | [_] => by simp [pairUp]
  | _ :: _ :: rest => by
      simp only [pairUp, List.length_cons, length_pairUp rest]
      omega

private def unpair {α : Type} (ps : List (α × α)) : List α :=
  ps.flatMap (fun p => [p.1, p.2])

private lemma length_unpair {α : Type} (ps : List (α × α)) :
    (unpair ps).length = 2 * ps.length := by
  induction ps with
  | nil => simp [unpair]
  | cons p rest ih =>
    simp only [unpair, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private lemma mem_of_mem_unpair_pairUp {α : Type} :
    ∀ {xs : List α} {x : α}, x ∈ unpair (pairUp xs) → x ∈ xs
  | [], _, h => by simp [pairUp, unpair] at h
  | [_], _, h => by simp [pairUp, unpair] at h
  | a :: b :: rest, x, h => by
      simp only [pairUp, unpair, List.flatMap_cons, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at h
      rcases h with (rfl | rfl) | hrest
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_of_mem_unpair_pairUp hrest))

private lemma crossCount_pairUp_diff {d : ℕ} (p q : Point d) :
    ∀ H : List (AffineFunc d),
      crossCount (unpair (pairUp H)) p q ≤ crossCount H p q ∧
      crossCount H p q ≤ crossCount (unpair (pairUp H)) p q + 1
  | [] => by simp [pairUp, unpair, crossCount_nil]
  | [a] => by
      simp only [pairUp, unpair, List.flatMap_nil, crossCount_nil, crossCount_cons]
      split_ifs <;> omega
  | a :: b :: rest => by
      have ih := crossCount_pairUp_diff p q rest
      simp only [pairUp, unpair, List.flatMap_cons, List.cons_append, List.nil_append,
        crossCount_cons] at ih ⊢
      omega

private def splitChunks {α : Type} (k : ℕ) (hk : 1 ≤ k) : List α → List (List α)
  | [] => []
  | a :: rest =>
    if (a :: rest).length < 2 * k then
      [a :: rest]
    else
      (a :: rest).take k :: splitChunks k hk ((a :: rest).drop k)
termination_by xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

private lemma splitChunks_flatten {α : Type} (k : ℕ) (hk : 1 ≤ k) :
    ∀ xs : List α, (splitChunks k hk xs).flatten = xs := by
  intro xs
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    subst hn
    cases xs with
    | nil => simp [splitChunks]
    | cons a rest =>
      rw [splitChunks]
      split_ifs with hlt
      · simp
      · simp only [List.flatten_cons]
        have hdrop_len : ((a :: rest).drop k).length < (a :: rest).length := by
          simp only [List.length_drop, List.length_cons]
          omega
        rw [ih _ hdrop_len _ rfl, List.take_append_drop]

private lemma mem_splitChunks_bounds {α : Type} (k : ℕ) (hk : 1 ≤ k) :
    ∀ xs : List α, k ≤ xs.length →
      ∀ ch ∈ splitChunks k hk xs, k ≤ ch.length ∧ ch.length < 2 * k := by
  intro xs
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    subst hn
    intro hge ch hch
    cases xs with
    | nil => simp at hge; omega
    | cons a rest =>
      rw [splitChunks] at hch
      split_ifs at hch with hlt
      · simp only [List.mem_singleton] at hch
        subst hch
        exact ⟨hge, hlt⟩
      · rw [List.mem_cons] at hch
        rcases hch with rfl | hrest
        · rw [List.length_take_of_le (by omega)]
          exact ⟨le_rfl, by omega⟩
        · have hdrop_lt : ((a :: rest).drop k).length < (a :: rest).length := by
            simp only [List.length_drop, List.length_cons]; omega
          have hdrop_ge : k ≤ ((a :: rest).drop k).length := by
            simp only [List.length_drop, List.length_cons] at hlt ⊢; omega
          exact ih _ hdrop_lt _ rfl hdrop_ge ch hrest

private lemma length_splitChunks_mul_le {α : Type} (k : ℕ) (hk : 1 ≤ k) {xs : List α}
    (hge : k ≤ xs.length) :
    (splitChunks k hk xs).length * k ≤ xs.length := by
  have hflat : (splitChunks k hk xs).flatten.length = xs.length := by
    rw [splitChunks_flatten]
  rw [List.length_flatten] at hflat
  rw [← hflat]
  have hsum : ∀ ls : List (List α), (∀ ch ∈ ls, k ≤ ch.length) →
      ls.length * k ≤ (ls.map List.length).sum := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons ch rest ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have h1 := hls ch (List.mem_cons_self ..)
      have h2 := ih (fun c hc => hls c (List.mem_cons_of_mem _ hc))
      have : (rest.length + 1) * k = rest.length * k + k := by ring
      omega
  exact hsum _ (fun ch hch => (mem_splitChunks_bounds k hk xs hge ch hch).1)

/-! ### Single-Chunk Segment Discrepancy Halving -/

/-- Halve a chunk `pairs` of `m` pairs of hyperplanes using `rCellSamples` + `rHalvePairsAuto`. -/
private def rHalveSegmentChunk (d : ℕ) (pairs : List (AffineFunc d × AffineFunc d)) :
    RealRAM (List (AffineFunc d)) := do
  let pts ← rCellSamples d (unpair pairs)
  let pairPts : List (Point d × Point d) := pts.flatMap (fun x => pts.map (fun y => (x, y)))
  let ranges ← rMap (fun xy : Point d × Point d =>
    rTabulate pairs.length (fun j : Fin pairs.length => do
      let b1 ← rStrictlyCrosses (pairs[j.1]'j.2).1 xy.1 xy.2
      let b2 ← rStrictlyCrosses (pairs[j.1]'j.2).2 xy.1 xy.2
      pure (b1, b2))) pairPts
  let ch ← rHalvePairsAuto ranges
  pure ((List.finRange pairs.length).map (fun j =>
    if ch j then (pairs[j.1]'j.2).1 else (pairs[j.1]'j.2).2))

private lemma ramEval_rHalveSegmentChunk_length (d : ℕ)
    (pairs : List (AffineFunc d × AffineFunc d)) :
    (ramEval (rHalveSegmentChunk d pairs)).length = pairs.length := by
  simp [rHalveSegmentChunk]

private lemma ramEval_rHalveSegmentChunk_subset (d : ℕ)
    (pairs : List (AffineFunc d × AffineFunc d)) :
    ∀ h ∈ ramEval (rHalveSegmentChunk d pairs), h ∈ unpair pairs := by
  intro h hh
  simp only [rHalveSegmentChunk, ramEval_bind, ramEval_pure, List.mem_map] at hh
  obtain ⟨j, _, rfl⟩ := hh
  simp only [unpair, List.mem_flatMap]
  refine ⟨pairs[j.1]'j.2, List.getElem_mem j.2, ?_⟩
  have hmem_pair : ∀ (b : Bool) (x y : AffineFunc d), (if b then x else y) ∈ [x, y] :=
    fun b x y => by cases b <;> simp
  exact hmem_pair _ _ _

private lemma list_map_sum_eq_fin_sum {α : Type} :
    ∀ (l : List α) (f : α → ℝ), (l.map f).sum = ∑ j : Fin l.length, f (l[j.1]'j.2)
  | [], _ => by simp
  | a :: rest, f => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
        Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [list_map_sum_eq_fin_sum rest f]

/-- Exact signed discrepancy identity linking `crossCount` of the kept half to `pairDelta`. -/
private lemma two_mul_crossCount_sub_unpair {d : ℕ} (pairs : List (AffineFunc d × AffineFunc d))
    (ch : Fin pairs.length → Bool) (p q : Point d) :
    2 * (crossCount ((List.finRange pairs.length).map (fun j =>
        if ch j then (pairs[j.1]'j.2).1 else (pairs[j.1]'j.2).2)) p q : ℝ) -
      (crossCount (unpair pairs) p q : ℝ) =
    ∑ j : Fin pairs.length,
      (if ch j then (1 : ℝ) else -1) *
        pairDelta (by classical exact
          (decide (strictlyCrosses (pairs[j.1]'j.2).1 p q),
           decide (strictlyCrosses (pairs[j.1]'j.2).2 p q))) := by
  classical
  have hkept : (crossCount ((List.finRange pairs.length).map (fun j =>
      if ch j then (pairs[j.1]'j.2).1 else (pairs[j.1]'j.2).2)) p q : ℝ) =
      ∑ j : Fin pairs.length,
        if strictlyCrosses (if ch j then (pairs[j.1]'j.2).1 else (pairs[j.1]'j.2).2) p q
        then (1 : ℝ) else 0 := by
    have hnat : ∀ (ls : List (Fin pairs.length)) (f : Fin pairs.length → AffineFunc d),
        (crossCount (ls.map f) p q : ℝ) =
          (ls.map (fun j => if strictlyCrosses (f j) p q then (1 : ℝ) else 0)).sum := by
      intro ls f
      induction ls with
      | nil => simp [crossCount_nil]
      | cons j rest ih =>
        simp only [List.map_cons, crossCount_cons, List.sum_cons, Nat.cast_add, ih]
        split_ifs <;> simp
    rw [hnat, ← Fin.sum_univ_def]
  have hunp : (crossCount (unpair pairs) p q : ℝ) =
      ∑ j : Fin pairs.length,
        ((if strictlyCrosses (pairs[j.1]'j.2).1 p q then (1 : ℝ) else 0) +
         (if strictlyCrosses (pairs[j.1]'j.2).2 p q then (1 : ℝ) else 0)) := by
    have hnat : ∀ ls : List (AffineFunc d × AffineFunc d),
        (crossCount (unpair ls) p q : ℝ) =
          (ls.map (fun e =>
            (if strictlyCrosses e.1 p q then (1 : ℝ) else 0) +
            (if strictlyCrosses e.2 p q then (1 : ℝ) else 0))).sum := by
      intro ls
      induction ls with
      | nil => simp [unpair, crossCount_nil]
      | cons e rest ih =>
        simp only [unpair, List.flatMap_cons, List.cons_append, List.nil_append, crossCount_cons,
          List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
        rw [ih]
        split_ifs <;> simp; ring
    rw [hnat pairs, list_map_sum_eq_fin_sum]
  rw [hkept, hunp, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [pairDelta_eq]
  cases ch j <;> simp only [↓reduceIte, Bool.false_eq_true]
  · by_cases h1 : strictlyCrosses (pairs[j.1]'j.2).1 p q <;>
    by_cases h2 : strictlyCrosses (pairs[j.1]'j.2).2 p q <;>
    simp [h1, h2] <;> ring
  · by_cases h1 : strictlyCrosses (pairs[j.1]'j.2).1 p q <;>
    by_cases h2 : strictlyCrosses (pairs[j.1]'j.2).2 p q <;>
    simp [h1, h2] <;> ring

private lemma ramEval_rHalveSegmentChunk_disc (d : ℕ)
    (pairs : List (AffineFunc d × AffineFunc d)) (p q : Point d) :
    |2 * (crossCount (ramEval (rHalveSegmentChunk d pairs)) p q : ℝ) -
      (crossCount (unpair pairs) p q : ℝ)| ≤
    3 * Real.sqrt ((pairs.length : ℝ) *
      ((Nat.clog 2 (2 * (4 * pairs.length + 1) ^ (2 * d) + 1) + 1 : ℕ) : ℝ)) := by
  classical
  set pts := ramEval (rCellSamples d (unpair pairs))
  set pairPts := pts.flatMap (fun x => pts.map (fun y => (x, y)))
  set ranges := ramEval (rMap (fun xy : Point d × Point d =>
    rTabulate pairs.length (fun j : Fin pairs.length => do
      let b1 ← rStrictlyCrosses (pairs[j.1]'j.2).1 xy.1 xy.2
      let b2 ← rStrictlyCrosses (pairs[j.1]'j.2).2 xy.1 xy.2
      pure (b1, b2))) pairPts)
  have hpts_le : pts.length ≤ (4 * pairs.length + 1) ^ d := by
    have h1 := ramEval_rCellSamples_length_le d (unpair pairs)
    rw [length_unpair, show 2 * (2 * pairs.length) + 1 = 4 * pairs.length + 1 by omega] at h1
    exact h1
  have hranges_le : ranges.length ≤ (4 * pairs.length + 1) ^ (2 * d) := by
    have hrlen : ranges.length = pts.length * pts.length := by
      dsimp [ranges, pairPts]
      rw [ramEval_rMap, List.length_map, length_cartesian]
    rw [hrlen]
    calc
      pts.length * pts.length ≤ (4 * pairs.length + 1) ^ d * (4 * pairs.length + 1) ^ d :=
        Nat.mul_le_mul hpts_le hpts_le
      _ = (4 * pairs.length + 1) ^ (2 * d) := by rw [← pow_add, show d + d = 2 * d by omega]
  obtain ⟨x, hx_mem, y, hy_mem, hxy_eq⟩ := ramEval_rCellSamples_segments (unpair pairs) p q
  let rTarget : Fin pairs.length → Bool × Bool := fun j =>
    (decide (strictlyCrosses (pairs[j.1]'j.2).1 p q),
     decide (strictlyCrosses (pairs[j.1]'j.2).2 p q))
  have hrTarget_mem : rTarget ∈ ranges := by
    dsimp [ranges]
    rw [ramEval_rMap, List.mem_map]
    refine ⟨(x, y), ?_, ?_⟩
    · dsimp [pairPts]
      rw [List.mem_flatMap]
      exact ⟨x, hx_mem, List.mem_map.mpr ⟨y, hy_mem, rfl⟩⟩
    · funext j
      simp only [ramEval_rTabulate, ramEval_bind, ramEval_pure, rTarget]
      have h1 : (pairs[j.1]'j.2).1 ∈ unpair pairs := by
        simp only [unpair, List.mem_flatMap]
        exact ⟨pairs[j.1]'j.2, List.getElem_mem j.2, by simp⟩
      have h2 : (pairs[j.1]'j.2).2 ∈ unpair pairs := by
        simp only [unpair, List.mem_flatMap]
        exact ⟨pairs[j.1]'j.2, List.getElem_mem j.2, by simp⟩
      have hb1 : ramEval (rStrictlyCrosses (pairs[j.1]'j.2).1 x y) =
          decide (strictlyCrosses (pairs[j.1]'j.2).1 p q) := by
        rw [Bool.eq_iff_iff, ramEval_rStrictlyCrosses, hxy_eq _ h1, decide_eq_true_eq]
      have hb2 : ramEval (rStrictlyCrosses (pairs[j.1]'j.2).2 x y) =
          decide (strictlyCrosses (pairs[j.1]'j.2).2 p q) := by
        rw [Bool.eq_iff_iff, ramEval_rStrictlyCrosses, hxy_eq _ h2, decide_eq_true_eq]
      rw [hb1, hb2]
  have hdisc := ramEval_rHalvePairsAuto_spec ranges hrTarget_mem
  have hout : ramEval (rHalveSegmentChunk d pairs) =
      (List.finRange pairs.length).map (fun j =>
        if ramEval (rHalvePairsAuto ranges) j then (pairs[j.1]'j.2).1
        else (pairs[j.1]'j.2).2) := by
    simp only [rHalveSegmentChunk, ramEval_bind, ramEval_pure]
    rfl
  rw [hout, two_mul_crossCount_sub_unpair]
  have hclog_mono : Nat.clog 2 (2 * ranges.length + 1) + 1 ≤
      Nat.clog 2 (2 * (4 * pairs.length + 1) ^ (2 * d) + 1) + 1 :=
    Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
  have hsqrt_mono : Real.sqrt ((pairs.length : ℝ) *
        ((Nat.clog 2 (2 * ranges.length + 1) + 1 : ℕ) : ℝ)) ≤
      Real.sqrt ((pairs.length : ℝ) *
        ((Nat.clog 2 (2 * (4 * pairs.length + 1) ^ (2 * d) + 1) + 1 : ℕ) : ℝ)) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hclog_mono) (Nat.cast_nonneg _)
  have hdisc' : |∑ j : Fin pairs.length,
      (if ramEval (rHalvePairsAuto ranges) j then (1 : ℝ) else -1) * pairDelta (rTarget j)| ≤
      3 * Real.sqrt ((pairs.length : ℝ) *
        ((Nat.clog 2 (2 * ranges.length + 1) + 1 : ℕ) : ℝ)) := hdisc
  exact le_trans hdisc' (by linarith)

private def chunkStepConst (d : ℕ) : ℕ :=
  cellSamplesConst d + 8 * d + 20

private lemma ramSteps_rHalveSegmentChunk_le (d : ℕ)
    (pairs : List (AffineFunc d × AffineFunc d)) :
    ramSteps (rHalveSegmentChunk d pairs) ≤
      chunkStepConst d * (4 * pairs.length + 1) ^ (2 * d + 1) := by
  simp only [rHalveSegmentChunk, ramSteps_bind, ramSteps_pure, add_zero]
  set a := 4 * pairs.length + 1
  have ha_pos : 1 ≤ a := by omega
  have hcs' : ramSteps (rCellSamples d (unpair pairs)) ≤ cellSamplesConst d * a ^ (d + 1) := by
    have hcs := ramSteps_rCellSamples_le d (unpair pairs)
    rw [length_unpair, show 2 * (2 * pairs.length) + 1 = a by dsimp [a]; omega] at hcs
    exact hcs
  set pts := ramEval (rCellSamples d (unpair pairs))
  have hpts_le : pts.length ≤ a ^ d := by
    have h1 := ramEval_rCellSamples_length_le d (unpair pairs)
    rw [length_unpair, show 2 * (2 * pairs.length) + 1 = a by dsimp [a]; omega] at h1
    exact h1
  set pairPts := pts.flatMap (fun x => pts.map (fun y => (x, y)))
  have hpairPts_le : pairPts.length ≤ a ^ (2 * d) := by
    rw [length_cartesian]
    calc
      pts.length * pts.length ≤ a ^ d * a ^ d := Nat.mul_le_mul hpts_le hpts_le
      _ = a ^ (2 * d) := by rw [← pow_add, show d + d = 2 * d by omega]
  have hmap : ramSteps (rMap (fun xy : Point d × Point d =>
      rTabulate pairs.length (fun j : Fin pairs.length => do
        let b1 ← rStrictlyCrosses (pairs[j.1]'j.2).1 xy.1 xy.2
        let b2 ← rStrictlyCrosses (pairs[j.1]'j.2).2 xy.1 xy.2
        pure (b1, b2))) pairPts) ≤
      pairPts.length * (pairs.length * (8 * d + 8)) := by
    apply ramSteps_rMap_le
    intro xy
    apply ramSteps_rTabulate_le
    intro j
    simp only [ramSteps_bind, ramSteps_pure, add_zero, ramSteps_rStrictlyCrosses]
    omega
  set ranges := ramEval (rMap (fun xy : Point d × Point d =>
      rTabulate pairs.length (fun j : Fin pairs.length => do
        let b1 ← rStrictlyCrosses (pairs[j.1]'j.2).1 xy.1 xy.2
        let b2 ← rStrictlyCrosses (pairs[j.1]'j.2).2 xy.1 xy.2
        pure (b1, b2))) pairPts)
  have hrlen : ranges.length = pairPts.length := by
    dsimp [ranges]; rw [ramEval_rMap, List.length_map]
  have hhalve := ramSteps_rHalvePairsAuto_le ranges
  rw [hrlen] at hhalve
  have hpow1 : a ^ (d + 1) ≤ a ^ (2 * d + 1) := Nat.pow_le_pow_right ha_pos (by omega)
  have hm_le : pairs.length ≤ a := by dsimp [a]; omega
  have hprod_le : pairPts.length * pairs.length ≤ a ^ (2 * d + 1) := by
    calc
      pairPts.length * pairs.length ≤ a ^ (2 * d) * a := Nat.mul_le_mul hpairPts_le hm_le
      _ = a ^ (2 * d + 1) := by rw [← pow_succ]
  have hmap' : ramSteps (rMap (fun xy : Point d × Point d =>
      rTabulate pairs.length (fun j : Fin pairs.length => do
        let b1 ← rStrictlyCrosses (pairs[j.1]'j.2).1 xy.1 xy.2
        let b2 ← rStrictlyCrosses (pairs[j.1]'j.2).2 xy.1 xy.2
        pure (b1, b2))) pairPts) ≤ (8 * d + 8) * a ^ (2 * d + 1) := by
    calc
      _ ≤ pairPts.length * (pairs.length * (8 * d + 8)) := hmap
      _ = (8 * d + 8) * (pairPts.length * pairs.length) := by ring
      _ ≤ (8 * d + 8) * a ^ (2 * d + 1) := Nat.mul_le_mul_left _ hprod_le
  have hhalve' : ramSteps (rHalvePairsAuto ranges) ≤ 10 * a ^ (2 * d + 1) := by
    have h1 : pairs.length * (6 * pairPts.length + 1) =
        6 * (pairPts.length * pairs.length) + pairs.length := by ring
    have h2 : pairs.length ≤ a ^ (2 * d + 1) := le_trans hm_le
      (Nat.le_self_pow (by omega) a)
    have h1_le : 1 ≤ a ^ (2 * d + 1) := Nat.one_le_pow _ _ ha_pos
    omega
  have hcs'' : ramSteps (rCellSamples d (unpair pairs)) ≤
      cellSamplesConst d * a ^ (2 * d + 1) :=
    le_trans hcs' (Nat.mul_le_mul_left _ hpow1)
  have htot : (cellSamplesConst d + (8 * d + 8) + 10) * a ^ (2 * d + 1) ≤
      chunkStepConst d * a ^ (2 * d + 1) := by
    apply Nat.mul_le_mul_right
    simp only [chunkStepConst]; omega
  have hexp : cellSamplesConst d * a ^ (2 * d + 1) + (8 * d + 8) * a ^ (2 * d + 1) +
      10 * a ^ (2 * d + 1) = (cellSamplesConst d + (8 * d + 8) + 10) * a ^ (2 * d + 1) := by ring
  omega

/-! ### Full Halving Round `rHalveRound` -/

private def rHalveChunks (d : ℕ) :
    List (List (AffineFunc d × AffineFunc d)) → RealRAM (List (List (AffineFunc d)))
  | [] => pure []
  | ch :: rest => do
    let hch ← rHalveSegmentChunk d ch
    let hrest ← rHalveChunks d rest
    pure (hch :: hrest)

private lemma ramEval_rHalveChunks (d : ℕ) :
    ∀ ls : List (List (AffineFunc d × AffineFunc d)),
      ramEval (rHalveChunks d ls) = ls.map (fun ch => ramEval (rHalveSegmentChunk d ch))
  | [] => by simp [rHalveChunks]
  | ch :: rest => by
      simp only [rHalveChunks, ramEval_bind, ramEval_pure, List.map_cons]
      rw [ramEval_rHalveChunks d rest]

private lemma ramSteps_rHalveChunks_le (d c : ℕ) :
    ∀ ls : List (List (AffineFunc d × AffineFunc d)),
      (∀ ch ∈ ls, ramSteps (rHalveSegmentChunk d ch) ≤ c) →
      ramSteps (rHalveChunks d ls) ≤ ls.length * c
  | [], _ => by simp [rHalveChunks]
  | ch :: rest, hls => by
      simp only [rHalveChunks, ramSteps_bind, ramSteps_pure, add_zero, List.length_cons]
      have h1 := hls ch (List.mem_cons_self ..)
      have h2 := ramSteps_rHalveChunks_le d c rest (fun x hx => hls x (List.mem_cons_of_mem _ hx))
      have : (rest.length + 1) * c = c + rest.length * c := by ring
      omega

private def rHalveRound (d : ℕ) (H : List (AffineFunc d)) : RealRAM (List (AffineFunc d)) := do
  let pairs := pairUp H
  let k := max 1 (Nat.sqrt H.length)
  let chunks := splitChunks k (le_max_left 1 _) pairs
  let halved ← rHalveChunks d chunks
  pure halved.flatten

private lemma ramEval_rHalveRound_length (d : ℕ) (H : List (AffineFunc d)) :
    (ramEval (rHalveRound d H)).length = H.length / 2 := by
  simp only [rHalveRound, ramEval_bind, ramEval_pure, ramEval_rHalveChunks, List.length_flatten,
    List.map_map]
  have hcongr : (splitChunks (max 1 (Nat.sqrt H.length)) (le_max_left 1 _) (pairUp H)).map
      (List.length ∘ fun x => ramEval (rHalveSegmentChunk d x)) =
      (splitChunks (max 1 (Nat.sqrt H.length)) (le_max_left 1 _) (pairUp H)).map List.length := by
    apply List.map_congr_left
    intro ch _
    exact ramEval_rHalveSegmentChunk_length d ch
  rw [hcongr, ← List.length_flatten, splitChunks_flatten, length_pairUp]

private lemma ramEval_rHalveRound_subset (d : ℕ) (H : List (AffineFunc d)) :
    ∀ h ∈ ramEval (rHalveRound d H), h ∈ H := by
  intro h hh
  simp only [rHalveRound, ramEval_bind, ramEval_pure, ramEval_rHalveChunks, List.mem_flatten,
    List.mem_map] at hh
  obtain ⟨ls, ⟨ch, hch, rfl⟩, hmem⟩ := hh
  have hin_ch := ramEval_rHalveSegmentChunk_subset d ch h hmem
  have hin_all : h ∈ unpair (pairUp H) := by
    rw [← splitChunks_flatten (max 1 (Nat.sqrt H.length)) (le_max_left 1 _) (pairUp H)]
    simp only [unpair, List.mem_flatMap, List.mem_flatten] at hin_ch ⊢
    obtain ⟨e, he, hpair⟩ := hin_ch
    exact ⟨e, ⟨ch, hch, he⟩, hpair⟩
  exact mem_of_mem_unpair_pairUp hin_all

/-- Per-round step-count constant for block discrepancy halving. -/
public def roundStepConst (d : ℕ) : ℕ :=
  chunkStepConst d * 9 ^ (2 * d + 1)

private lemma ramSteps_rHalveRound_le (d : ℕ) {H : List (AffineFunc d)} (hH : 16 ≤ H.length) :
    ramSteps (rHalveRound d H) ≤ roundStepConst d * H.length ^ (d + 1) := by
  simp only [rHalveRound, ramSteps_bind, ramSteps_pure, add_zero]
  set k := max 1 (Nat.sqrt H.length)
  have hk_eq : k = Nat.sqrt H.length := by
    have : 4 ≤ Nat.sqrt H.length := by rw [Nat.le_sqrt]; omega
    dsimp [k]; omega
  have hk_ge4 : 4 ≤ k := by rw [hk_eq, Nat.le_sqrt]; omega
  have hk_sq : k * k ≤ H.length := by rw [hk_eq]; exact Nat.sqrt_le H.length
  have hpairs_ge : k ≤ (pairUp H).length := by
    rw [length_pairUp]
    have : 4 * k ≤ k * k := Nat.mul_le_mul_right k hk_ge4
    omega
  set chunks := splitChunks k (le_max_left 1 _) (pairUp H)
  have hper : ∀ ch ∈ chunks,
      ramSteps (rHalveSegmentChunk d ch) ≤ chunkStepConst d * (9 * k) ^ (2 * d + 1) := by
    intro ch hch
    have hlt := (mem_splitChunks_bounds k (le_max_left 1 _) (pairUp H) hpairs_ge ch hch).2
    have h1 := ramSteps_rHalveSegmentChunk_le d ch
    have h4 : 4 * ch.length + 1 ≤ 9 * k := by omega
    exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 _))
  have hm := ramSteps_rHalveChunks_le d (chunkStepConst d * (9 * k) ^ (2 * d + 1)) chunks hper
  have hchunks_k : chunks.length * k ≤ H.length := by
    have h1 : chunks.length * k ≤ (pairUp H).length :=
      length_splitChunks_mul_le k (le_max_left 1 _) hpairs_ge
    rw [length_pairUp] at h1
    omega
  have hk2_pow : (k ^ 2) ^ d ≤ H.length ^ d := by
    have : k ^ 2 ≤ H.length := by rw [sq]; exact hk_sq
    exact Nat.pow_le_pow_left this d
  calc
    ramSteps (rHalveChunks d chunks)
        ≤ chunks.length * (chunkStepConst d * (9 * k) ^ (2 * d + 1)) := hm
    _ = roundStepConst d * ((chunks.length * k) * (k ^ 2) ^ d) := by
          dsimp [roundStepConst]
          rw [mul_pow, pow_succ, pow_mul]
          ring
    _ ≤ roundStepConst d * (H.length * H.length ^ d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hchunks_k hk2_pow)
    _ = roundStepConst d * H.length ^ (d + 1) := by rw [pow_succ']

/-- Elementary `8`-th root `N^{1/8}` expressed purely with `Real.sqrt`. -/
private noncomputable def eighthRoot (N : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (Real.sqrt (N : ℝ)))

private lemma eighthRoot_pos {N : ℕ} (hN : 1 ≤ N) : 0 < eighthRoot N := by
  unfold eighthRoot
  have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr this))

private lemma eighthRoot_mul_256 (N : ℕ) : eighthRoot (256 * N) = 2 * eighthRoot N := by
  unfold eighthRoot
  push_cast
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 256)]
  have h1 : Real.sqrt (256 : ℝ) = 16 := by
    rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
  have h2 : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have h3 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h3]

private lemma eighthRoot_pow_eight (m : ℕ) : eighthRoot (m ^ 8) = (m : ℝ) := by
  unfold eighthRoot
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  push_cast
  rw [show (m : ℝ) ^ 8 = ((m : ℝ) ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity),
    show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
    Real.sqrt_sq hm]

private lemma eighthRoot_mono {a b : ℕ} (h : a ≤ b) : eighthRoot a ≤ eighthRoot b := by
  unfold eighthRoot
  exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast h)))

private lemma clog_eight_mul_le_four_sqrt {k : ℕ} (hk : 4 ≤ k) :
    (Nat.clog 2 (8 * k + 2) : ℝ) ≤ 4 * Real.sqrt (k : ℝ) := by
  have hpow_gen : ∀ m : ℕ, 2 ≤ m → 8 * (m + 1) * (m + 1) ≤ 2 ^ (4 * m) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m' ih =>
      intro hm
      by_cases h1 : m' = 1
      · subst h1; norm_num
      · have hm'2 : 2 ≤ m' := by omega
        have ih' := ih hm'2
        have hstep : 8 * (m' + 1 + 1) * (m' + 1 + 1) ≤ 16 * (8 * (m' + 1) * (m' + 1)) := by
          nlinarith
        have hpow_step : 2 ^ (4 * (m' + 1)) = 16 * 2 ^ (4 * m') := by
          rw [mul_add, pow_add]; norm_num; ring
        omega
  set s := Nat.sqrt k
  have hs_ge2 : 2 ≤ s := by dsimp [s]; rw [Nat.le_sqrt]; omega
  have hk_lt : k < (s + 1) * (s + 1) := Nat.lt_succ_sqrt k
  have hpow : 8 * (s + 1) * (s + 1) ≤ 2 ^ (4 * s) := hpow_gen s hs_ge2
  have hclog : Nat.clog 2 (8 * k + 2) ≤ 4 * s := by
    apply Nat.clog_le_of_le_pow
    have : 8 * k + 2 ≤ 8 * (s + 1) * (s + 1) := by nlinarith
    omega
  have hs_le : (s : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg s) (Nat.cast_nonneg k)]
    have : s * s ≤ k := Nat.sqrt_le k
    have : (s : ℝ) * (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
    nlinarith
  have hcast : (Nat.clog 2 (8 * k + 2) : ℝ) ≤ 4 * (s : ℝ) := by exact_mod_cast hclog
  linarith

private lemma ramEval_rHalveRound_err (d : ℕ) {H : List (AffineFunc d)} (hH : 16 ≤ H.length)
    (p q : Point d) :
    |(crossCount (ramEval (rHalveRound d H)) p q : ℝ) / ((H.length / 2 : ℕ) : ℝ) -
      (crossCount H p q : ℝ) / (H.length : ℝ)| ≤
    25 * ((d + 1 : ℕ) : ℝ) / eighthRoot H.length := by
  set k := max 1 (Nat.sqrt H.length)
  have hk_eq : k = Nat.sqrt H.length := by
    have : 4 ≤ Nat.sqrt H.length := by rw [Nat.le_sqrt]; omega
    dsimp [k]; omega
  have hk_ge4 : 4 ≤ k := by rw [hk_eq, Nat.le_sqrt]; omega
  have hk_sq : k * k ≤ H.length := by rw [hk_eq]; exact Nat.sqrt_le H.length
  set M := H.length / 2
  have hM_ge : k ≤ M := by
    have : 4 * k ≤ k * k := Nat.mul_le_mul_right k hk_ge4
    omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH_pos : (0 : ℝ) < (H.length : ℝ) := Nat.cast_pos.mpr (by omega)
  set chunks := splitChunks k (le_max_left 1 _) (pairUp H)
  set Lmax : ℕ := Nat.clog 2 (2 * (8 * k + 1) ^ (2 * d) + 1) + 1
  have hchunk_sum :
      |2 * (crossCount (ramEval (rHalveRound d H)) p q : ℝ) -
        (crossCount (unpair (pairUp H)) p q : ℝ)| ≤
      (chunks.length : ℝ) * (3 * Real.sqrt ((2 * k : ℝ) * (Lmax : ℝ))) := by
    have hflat_out : ramEval (rHalveRound d H) =
        (chunks.map (fun ch => ramEval (rHalveSegmentChunk d ch))).flatten := by
      simp [rHalveRound, ramEval_rHalveChunks, chunks, k]
    rw [hflat_out]
    have hflat_in : unpair (pairUp H) = (chunks.map unpair).flatten := by
      rw [← splitChunks_flatten k (le_max_left 1 _) (pairUp H)]
      change unpair chunks.flatten = (chunks.map unpair).flatten
      have hunp_flat : ∀ ls : List (List (AffineFunc d × AffineFunc d)),
          unpair ls.flatten = (ls.map unpair).flatten := by
        intro ls
        induction ls with
        | nil => simp [unpair]
        | cons ch rest ih =>
          simp only [List.flatten_cons, List.map_cons, unpair, List.flatMap_append] at ih ⊢
          rw [ih]
      exact hunp_flat chunks
    rw [hflat_in]
    have hgen : ∀ ls : List (List (AffineFunc d × AffineFunc d)),
        (∀ ch ∈ ls, ch.length < 2 * k) →
        |2 * (crossCount (ls.map (fun ch => ramEval (rHalveSegmentChunk d ch))).flatten p q : ℝ) -
          (crossCount (ls.map unpair).flatten p q : ℝ)| ≤
        (ls.length : ℝ) * (3 * Real.sqrt ((2 * k : ℝ) * (Lmax : ℝ))) := by
      intro ls hls
      induction ls with
      | nil => simp [crossCount_nil]
      | cons ch rest ih =>
        simp only [List.map_cons, List.flatten_cons, crossCount_append, Nat.cast_add,
          List.length_cons, Nat.cast_one]
        have hch_lt := hls ch (List.mem_cons_self ..)
        have h1 := ramEval_rHalveSegmentChunk_disc d ch p q
        have hch_le : (ch.length : ℝ) ≤ (2 * k : ℝ) := by exact_mod_cast (le_of_lt hch_lt)
        have hL_le : Nat.clog 2 (2 * (4 * ch.length + 1) ^ (2 * d) + 1) + 1 ≤ Lmax := by
          apply Nat.add_le_add_right
          apply Nat.clog_mono_right
          have h4 : 4 * ch.length + 1 ≤ 8 * k + 1 := by omega
          have := Nat.pow_le_pow_left h4 (2 * d)
          omega
        have h1' : |2 * (crossCount (ramEval (rHalveSegmentChunk d ch)) p q : ℝ) -
            (crossCount (unpair ch) p q : ℝ)| ≤ 3 * Real.sqrt ((2 * k : ℝ) * (Lmax : ℝ)) := by
          refine le_trans h1 ?_
          have hmul : (ch.length : ℝ) *
              ((Nat.clog 2 (2 * (4 * ch.length + 1) ^ (2 * d) + 1) + 1 : ℕ) : ℝ) ≤
              (2 * k : ℝ) * (Lmax : ℝ) :=
            mul_le_mul hch_le (by exact_mod_cast hL_le) (Nat.cast_nonneg _) (by positivity)
          linarith [Real.sqrt_le_sqrt hmul]
        have h2 := ih (fun c hc => hls c (List.mem_cons_of_mem _ hc))
        have htri := abs_add_le
          (2 * (crossCount (ramEval (rHalveSegmentChunk d ch)) p q : ℝ) -
            (crossCount (unpair ch) p q : ℝ))
          (2 * (crossCount
            (rest.map (fun ch => ramEval (rHalveSegmentChunk d ch))).flatten p q : ℝ) -
            (crossCount (rest.map unpair).flatten p q : ℝ))
        have heq : 2 * ((crossCount (ramEval (rHalveSegmentChunk d ch)) p q : ℝ) +
              (crossCount
                (rest.map (fun ch => ramEval (rHalveSegmentChunk d ch))).flatten p q : ℝ)) -
            ((crossCount (unpair ch) p q : ℝ) + (crossCount (rest.map unpair).flatten p q : ℝ)) =
            (2 * (crossCount (ramEval (rHalveSegmentChunk d ch)) p q : ℝ) -
              (crossCount (unpair ch) p q : ℝ)) +
            (2 * (crossCount
              (rest.map (fun ch => ramEval (rHalveSegmentChunk d ch))).flatten p q : ℝ) -
              (crossCount (rest.map unpair).flatten p q : ℝ)) := by ring
        rw [heq]
        linarith
    exact hgen chunks (fun ch hch =>
      (mem_splitChunks_bounds k (le_max_left 1 _) (pairUp H) (by rwa [length_pairUp]) ch hch).2)
  have hLmax_le : (Lmax : ℝ) ≤ 10 * ((d + 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) := by
    have hclog_pow : Nat.clog 2 (2 * (8 * k + 1) ^ (2 * d) + 1) ≤
        2 * d * Nat.clog 2 (8 * k + 2) + 2 := by
      apply Nat.clog_le_of_le_pow
      have hbase : 8 * k + 1 ≤ 2 ^ Nat.clog 2 (8 * k + 2) :=
        le_trans (by omega) (Nat.le_pow_clog (b := 2) (by norm_num) (8 * k + 2))
      have hpow : (8 * k + 1) ^ (2 * d) ≤ 2 ^ (2 * d * Nat.clog 2 (8 * k + 2)) := by
        calc
          (8 * k + 1) ^ (2 * d) ≤ (2 ^ Nat.clog 2 (8 * k + 2)) ^ (2 * d) :=
            Nat.pow_le_pow_left hbase (2 * d)
          _ = 2 ^ (2 * d * Nat.clog 2 (8 * k + 2)) := by rw [← pow_mul, mul_comm]
      have h2 : 2 ^ (2 * d * Nat.clog 2 (8 * k + 2) + 2) =
          4 * 2 ^ (2 * d * Nat.clog 2 (8 * k + 2)) := by rw [pow_add]; norm_num; ring
      have hpos : 1 ≤ 2 ^ (2 * d * Nat.clog 2 (8 * k + 2)) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hL_nat : Lmax ≤ 2 * d * Nat.clog 2 (8 * k + 2) + 3 := by dsimp [Lmax]; omega
    have hL_real : (Lmax : ℝ) ≤ 2 * (d : ℝ) * (Nat.clog 2 (8 * k + 2) : ℝ) + 3 := by
      exact_mod_cast hL_nat
    have h4sq := clog_eight_mul_le_four_sqrt hk_ge4
    have hsqk_ge2 : (2 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg k)]
      have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge4
      nlinarith
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hchunks_le : (chunks.length : ℝ) * (k : ℝ) ≤ (M : ℝ) := by
    have h1 := length_splitChunks_mul_le k (le_max_left 1 _) (by rwa [length_pairUp])
    rw [length_pairUp] at h1
    exact_mod_cast h1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hdiff_le, hdiff_ge⟩ := crossCount_pairUp_diff p q H
  have h2M_diff : 2 * M ≤ H.length ∧ H.length ≤ 2 * M + 1 := by omega
  have hstep1 : |(crossCount (ramEval (rHalveRound d H)) p q : ℝ) / (M : ℝ) -
      (crossCount (unpair (pairUp H)) p q : ℝ) / (2 * (M : ℝ))| ≤
      (3 / 2) * Real.sqrt (2 * (Lmax : ℝ) / (k : ℝ)) := by
    have hrew : (crossCount (ramEval (rHalveRound d H)) p q : ℝ) / (M : ℝ) -
        (crossCount (unpair (pairUp H)) p q : ℝ) / (2 * (M : ℝ)) =
        (2 * (crossCount (ramEval (rHalveRound d H)) p q : ℝ) -
          (crossCount (unpair (pairUp H)) p q : ℝ)) / (2 * (M : ℝ)) := by
      field_simp [ne_of_gt hM_pos]
    rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (M : ℝ))]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (M : ℝ))]
    have hck : (chunks.length : ℝ) ≤ (M : ℝ) / (k : ℝ) :=
      (le_div_iff₀ hk_pos).mpr hchunks_le
    have hsqrt_id : (1 / (k : ℝ)) * Real.sqrt ((2 * (k : ℝ)) * (Lmax : ℝ)) =
        Real.sqrt (2 * (Lmax : ℝ) / (k : ℝ)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ)),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsqk_ne : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hk_pos)
      field_simp [ne_of_gt hk_pos, hsqk_ne]
      rw [Real.sq_sqrt (le_of_lt hk_pos)]
    calc
      |2 * (crossCount (ramEval (rHalveRound d H)) p q : ℝ) -
          (crossCount (unpair (pairUp H)) p q : ℝ)|
          ≤ (chunks.length : ℝ) * (3 * Real.sqrt ((2 * k : ℝ) * (Lmax : ℝ))) := hchunk_sum
      _ ≤ ((M : ℝ) / (k : ℝ)) * (3 * Real.sqrt ((2 * k : ℝ) * (Lmax : ℝ))) :=
            mul_le_mul_of_nonneg_right hck (by positivity)
      _ = 3 * (M : ℝ) * ((1 / (k : ℝ)) * Real.sqrt ((2 * k : ℝ) * (Lmax : ℝ))) := by ring
      _ = (3 / 2) * Real.sqrt (2 * (Lmax : ℝ) / (k : ℝ)) * (2 * (M : ℝ)) := by
            rw [hsqrt_id]; ring
  have hstep2 : |(crossCount (unpair (pairUp H)) p q : ℝ) / (2 * (M : ℝ)) -
      (crossCount H p q : ℝ) / (H.length : ℝ)| ≤ 1 / (H.length : ℝ) := by
    have hrew : (crossCount (unpair (pairUp H)) p q : ℝ) / (2 * (M : ℝ)) -
        (crossCount H p q : ℝ) / (H.length : ℝ) =
        ((crossCount (unpair (pairUp H)) p q : ℝ) * (H.length : ℝ) -
          (crossCount H p q : ℝ) * (2 * (M : ℝ))) / (2 * (M : ℝ) * (H.length : ℝ)) := by
      field_simp [ne_of_gt hM_pos, ne_of_gt hH_pos]
    rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (M : ℝ) * (H.length : ℝ)),
      div_le_div_iff₀ (by positivity) hH_pos]
    have hc_le : (crossCount (unpair (pairUp H)) p q : ℝ) ≤ 2 * (M : ℝ) := by
      have h1 := crossCount_le_length (unpair (pairUp H)) p q
      rw [length_unpair, length_pairUp] at h1
      exact_mod_cast h1
    have hdiff1 : (crossCount (unpair (pairUp H)) p q : ℝ) ≤ (crossCount H p q : ℝ) := by
      exact_mod_cast hdiff_le
    have hdiff2 : (crossCount H p q : ℝ) ≤ (crossCount (unpair (pairUp H)) p q : ℝ) + 1 := by
      exact_mod_cast hdiff_ge
    have h2M1 : 2 * (M : ℝ) ≤ (H.length : ℝ) := by exact_mod_cast h2M_diff.1
    have h2M2 : (H.length : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast h2M_diff.2
    have hnum : |(crossCount (unpair (pairUp H)) p q : ℝ) * (H.length : ℝ) -
        (crossCount H p q : ℝ) * (2 * (M : ℝ))| ≤ 2 * (M : ℝ) := by
      rw [abs_le]
      constructor <;> nlinarith
    nlinarith
  have h1_over_H : 1 / (H.length : ℝ) ≤ 1 / eighthRoot H.length := by
    apply div_le_div_of_nonneg_left (by norm_num) (eighthRoot_pos (by omega))
    have hH1 : (1 : ℝ) ≤ (H.length : ℝ) := by exact_mod_cast (show 1 ≤ H.length by omega)
    have h1 : Real.sqrt (H.length : ℝ) ≤ (H.length : ℝ) := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h2 : Real.sqrt (Real.sqrt (H.length : ℝ)) ≤ Real.sqrt (H.length : ℝ) := by
      rw [Real.sqrt_le_left (Real.sqrt_nonneg _)]
      have hge1 : (1 : ℝ) ≤ Real.sqrt (H.length : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      nlinarith
    have h3 : eighthRoot H.length ≤ Real.sqrt (Real.sqrt (H.length : ℝ)) := by
      unfold eighthRoot
      rw [Real.sqrt_le_left (Real.sqrt_nonneg _)]
      have hge1 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt (H.length : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _),
          Real.le_sqrt (by norm_num) (by linarith)]; linarith
      nlinarith
    linarith
  have hk_lb : Real.sqrt (H.length : ℝ) / 2 ≤ (k : ℝ) := by
    have hlt : H.length < (k + 1) * (k + 1) := by rw [hk_eq]; exact Nat.lt_succ_sqrt H.length
    have h2k : H.length ≤ (2 * k) * (2 * k) := by nlinarith
    have h2kr : (H.length : ℝ) ≤ (2 * (k : ℝ)) ^ 2 := by
      have : (H.length : ℝ) ≤ ((2 * k * (2 * k) : ℕ) : ℝ) := by exact_mod_cast h2k
      push_cast at this; linarith
    have := Real.sqrt_le_sqrt h2kr
    rw [Real.sqrt_sq (by positivity)] at this
    linarith
  have h8th_le : eighthRoot H.length / 2 ≤ Real.sqrt (Real.sqrt (k : ℝ)) := by
    have h1 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hk_lb)
    have hdiv : Real.sqrt (Real.sqrt (Real.sqrt (H.length : ℝ) / 2)) =
        eighthRoot H.length / Real.sqrt (Real.sqrt 2) := by
      unfold eighthRoot
      rw [Real.sqrt_div (Real.sqrt_nonneg _), Real.sqrt_div (Real.sqrt_nonneg _)]
    rw [hdiv] at h1
    have hsq2 : Real.sqrt (Real.sqrt 2) ≤ 2 := by
      have : Real.sqrt 2 ≤ 4 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have := Real.sqrt_le_sqrt this
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
      exact this
    have hdiv_ge : eighthRoot H.length / 2 ≤ eighthRoot H.length / Real.sqrt (Real.sqrt 2) :=
      div_le_div_of_nonneg_left (le_of_lt (eighthRoot_pos (by omega)))
        (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) hsq2
    exact le_trans hdiv_ge h1
  have hmain_bound : (3 / 2) * Real.sqrt (2 * (Lmax : ℝ) / (k : ℝ)) ≤
      24 * ((d + 1 : ℕ) : ℝ) / eighthRoot H.length := by
    have hnum : 2 * (Lmax : ℝ) / (k : ℝ) ≤
        20 * ((d + 1 : ℕ) : ℝ) / Real.sqrt (k : ℝ) := by
      have hk_eq_sq : (k : ℝ) = Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
        (Real.mul_self_sqrt (le_of_lt hk_pos)).symm
      rw [div_le_div_iff₀ hk_pos (Real.sqrt_pos.mpr hk_pos)]
      calc
        2 * (Lmax : ℝ) * Real.sqrt (k : ℝ)
            ≤ 2 * (10 * ((d + 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) := by
              nlinarith [Real.sqrt_nonneg (k : ℝ)]
        _ = 20 * ((d + 1 : ℕ) : ℝ) * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
        _ = 20 * ((d + 1 : ℕ) : ℝ) * (k : ℝ) := by rw [← hk_eq_sq]
    have hsq_step : Real.sqrt (2 * (Lmax : ℝ) / (k : ℝ)) ≤
        Real.sqrt (20 * ((d + 1 : ℕ) : ℝ)) / Real.sqrt (Real.sqrt (k : ℝ)) := by
      calc
        Real.sqrt (2 * (Lmax : ℝ) / (k : ℝ))
            ≤ Real.sqrt (20 * ((d + 1 : ℕ) : ℝ) / Real.sqrt (k : ℝ)) := Real.sqrt_le_sqrt hnum
        _ = Real.sqrt (20 * ((d + 1 : ℕ) : ℝ)) / Real.sqrt (Real.sqrt (k : ℝ)) :=
              Real.sqrt_div (by positivity) _
    have hsq20 : Real.sqrt (20 * ((d + 1 : ℕ) : ℝ)) ≤ 8 * ((d + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos d)
      nlinarith
    have hdiv_step : Real.sqrt (20 * ((d + 1 : ℕ) : ℝ)) / Real.sqrt (Real.sqrt (k : ℝ)) ≤
        8 * ((d + 1 : ℕ) : ℝ) / (eighthRoot H.length / 2) := by
      calc
        Real.sqrt (20 * ((d + 1 : ℕ) : ℝ)) / Real.sqrt (Real.sqrt (k : ℝ))
            ≤ 8 * ((d + 1 : ℕ) : ℝ) / Real.sqrt (Real.sqrt (k : ℝ)) :=
              div_le_div_of_nonneg_right hsq20 (Real.sqrt_nonneg _)
        _ ≤ 8 * ((d + 1 : ℕ) : ℝ) / (eighthRoot H.length / 2) :=
              div_le_div_of_nonneg_left (by positivity)
                (half_pos (eighthRoot_pos (by omega))) h8th_le
    have hclean : (3 / 2) * (8 * ((d + 1 : ℕ) : ℝ) / (eighthRoot H.length / 2)) =
        24 * ((d + 1 : ℕ) : ℝ) / eighthRoot H.length := by ring
    linarith
  have htri := abs_add_le
    ((crossCount (ramEval (rHalveRound d H)) p q : ℝ) / (M : ℝ) -
      (crossCount (unpair (pairUp H)) p q : ℝ) / (2 * (M : ℝ)))
    ((crossCount (unpair (pairUp H)) p q : ℝ) / (2 * (M : ℝ)) -
      (crossCount H p q : ℝ) / (H.length : ℝ))
  have hsub : (crossCount (ramEval (rHalveRound d H)) p q : ℝ) / (M : ℝ) -
      (crossCount H p q : ℝ) / (H.length : ℝ) =
      ((crossCount (ramEval (rHalveRound d H)) p q : ℝ) / (M : ℝ) -
        (crossCount (unpair (pairUp H)) p q : ℝ) / (2 * (M : ℝ))) +
      ((crossCount (unpair (pairUp H)) p q : ℝ) / (2 * (M : ℝ)) -
        (crossCount H p q : ℝ) / (H.length : ℝ)) := by ring
  rw [hsub]
  have h1_le_d1 : 1 / eighthRoot H.length ≤ ((d + 1 : ℕ) : ℝ) / eighthRoot H.length := by
    apply div_le_div_of_nonneg_right _ (le_of_lt (eighthRoot_pos (by omega)))
    exact_mod_cast (Nat.succ_pos d)
  have : 24 * ((d + 1 : ℕ) : ℝ) / eighthRoot H.length + ((d + 1 : ℕ) : ℝ) / eighthRoot H.length =
      25 * ((d + 1 : ℕ) : ℝ) / eighthRoot H.length := by ring
  linarith

/-! ### Iterated Halving `(1 / (2 c'))`-Approximation `rEpsApproxSegments` -/

/-- Constant size threshold `M₀(d, c') = (800 (d + 1) (c' + 1))^8` for iterated halving. -/
public def approxThreshold (d c' : ℕ) : ℕ :=
  (800 * (d + 1) * (c' + 1)) ^ 8

/-- Upper-bound transfer for `approxThreshold` from any upper bound on its base factor. -/
public theorem approxThreshold_le_pow {d c' m : ℕ} (h : 800 * (d + 1) * (c' + 1) ≤ m) :
    approxThreshold d c' ≤ m ^ 8 :=
  Nat.pow_le_pow_left h 8

private lemma approxThreshold_ge16 (d c' : ℕ) : 16 ≤ approxThreshold d c' := by
  unfold approxThreshold
  have h1 : 1 ≤ d + 1 := Nat.succ_pos d
  have h2 : 1 ≤ c' + 1 := Nat.succ_pos c'
  have hbase : 16 ≤ 800 * (d + 1) * (c' + 1) := by
    calc
      16 ≤ 800 * 1 * 1 := by norm_num
      _ ≤ 800 * (d + 1) * (c' + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left 800 h1) h2
  exact le_trans hbase (Nat.le_self_pow (by norm_num) _)

/-- Iterated block-halving `(1 / (2 c'))`-approximation for all segment ranges in `ℝ^d`. -/
public def rEpsApproxSegments (d c' : ℕ) (H : List (AffineFunc d)) :
    RealRAM (List (AffineFunc d)) :=
  if H.length ≤ approxThreshold d c' then
    pure H
  else do
    let H' ← rHalveRound d H
    if H'.length < H.length then
      rEpsApproxSegments d c' H'
    else
      pure H'
termination_by H.length

public theorem ramSteps_rEpsApproxSegments_le (d c' : ℕ) :
    ∀ H : List (AffineFunc d),
      ramSteps (rEpsApproxSegments d c' H) ≤ 2 * roundStepConst d * H.length ^ (d + 1) := by
  intro H
  induction hn : H.length using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    subst hn
    rw [rEpsApproxSegments]
    split_ifs with hle
    · simp
    · simp only [ramSteps_bind]
      have hM_ge16 : 16 ≤ approxThreshold d c' := approxThreshold_ge16 d c'
      have hH16 : 16 ≤ H.length := by omega
      have h1 := ramSteps_rHalveRound_le d hH16
      set H' := ramEval (rHalveRound d H)
      have hH'_len : H'.length = H.length / 2 := ramEval_rHalveRound_length d H
      have hlt : H'.length < H.length := by omega
      simp only [hlt, ↓reduceIte]
      have h2 := ih H'.length hlt H' rfl
      have hpow_half : 2 * (H.length / 2) ^ (d + 1) ≤ H.length ^ (d + 1) := by
        have h2mul : 2 * (H.length / 2) ≤ H.length := by omega
        have hpow : (2 * (H.length / 2)) ^ (d + 1) ≤ H.length ^ (d + 1) :=
          Nat.pow_le_pow_left h2mul (d + 1)
        rw [mul_pow] at hpow
        have h2p : 2 ≤ 2 ^ (d + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos d)
        exact le_trans (Nat.mul_le_mul_right ((H.length / 2) ^ (d + 1)) h2p) hpow
      rw [hH'_len] at h2
      have hcalc : roundStepConst d * H.length ^ (d + 1) +
          2 * roundStepConst d * (H.length / 2) ^ (d + 1) =
          roundStepConst d * (H.length ^ (d + 1) + 2 * (H.length / 2) ^ (d + 1)) := by ring
      have hcalc2 : roundStepConst d * (H.length ^ (d + 1) + H.length ^ (d + 1)) =
          2 * roundStepConst d * H.length ^ (d + 1) := by ring
      have hle2 := Nat.mul_le_mul_left (roundStepConst d)
        (Nat.add_le_add_left hpow_half (H.length ^ (d + 1)))
      omega

/-- Exact recursive sum of `1 / eighthRoot N` along the halving sequence `N → N / 2` stopping
at `N ≤ M₀`. -/
private noncomputable def halvingErrSum (M₀ : ℕ) : ℕ → ℝ
  | N =>
    if N ≤ M₀ then 0
    else 1 / eighthRoot N + halvingErrSum M₀ (N / 2)
termination_by N => N
decreasing_by omega

/-- Exact number of halving steps from `N` down to `≤ M₀`. -/
private def halvingDepth (M₀ : ℕ) : ℕ → ℕ
  | N =>
    if N ≤ M₀ then 0
    else 1 + halvingDepth M₀ (N / 2)
termination_by N => N
decreasing_by omega

private lemma halving_size_ge_pow (M₀ : ℕ) :
    ∀ N : ℕ, M₀ < N → 2 ^ (halvingDepth M₀ N - 1) * M₀ ≤ N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ n ih =>
    intro hgt
    rw [halvingDepth]
    have hnot : ¬ n ≤ M₀ := by omega
    simp only [hnot, ↓reduceIte]
    by_cases h2 : n / 2 ≤ M₀
    · rw [halvingDepth]
      simp only [h2, ↓reduceIte]
      simp; omega
    · have ih' := ih (n / 2) (by omega) (by omega)
      have hpos : 1 ≤ halvingDepth M₀ (n / 2) := by
        rw [halvingDepth]; simp only [h2, ↓reduceIte]; omega
      have hexp : 1 + halvingDepth M₀ (n / 2) - 1 = (halvingDepth M₀ (n / 2) - 1) + 1 := by omega
      rw [hexp, pow_succ', mul_assoc]
      omega

private lemma halvingErrSum_le (M₀ : ℕ) (hM₀ : 16 ≤ M₀) :
    ∀ N : ℕ, halvingErrSum M₀ N ≤ 16 / eighthRoot M₀ := by
  have hsum_pow : ∀ k : ℕ,
      (∑ i ∈ Finset.range k, (1 : ℝ) / eighthRoot (2 ^ i * M₀)) ≤ 16 / eighthRoot M₀ := by
    intro k
    have hM_pos : 0 < eighthRoot M₀ := eighthRoot_pos (by omega)
    have hterm : ∀ i : ℕ,
        (1 : ℝ) / eighthRoot (2 ^ i * M₀) ≤ ((1 / 2 : ℝ) ^ (i / 8)) / eighthRoot M₀ := by
      intro i
      have h256 : 256 ^ (i / 8) * M₀ ≤ 2 ^ i * M₀ := by
        apply Nat.mul_le_mul_right
        have : 256 ^ (i / 8) = 2 ^ (8 * (i / 8)) := by rw [pow_mul]; norm_num
        rw [this]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h8th_gen : ∀ q : ℕ, (2 : ℝ) ^ q * eighthRoot M₀ = eighthRoot (256 ^ q * M₀) := by
        intro q
        induction q with
        | zero => simp
        | succ q ihq =>
          calc
            (2 : ℝ) ^ (q + 1) * eighthRoot M₀ = 2 * ((2 : ℝ) ^ q * eighthRoot M₀) := by
              rw [pow_succ']; ring
            _ = 2 * eighthRoot (256 ^ q * M₀) := by rw [ihq]
            _ = eighthRoot (256 * (256 ^ q * M₀)) := (eighthRoot_mul_256 _).symm
            _ = eighthRoot (256 ^ (q + 1) * M₀) := by rw [← mul_assoc, ← pow_succ']
      have h8th := h8th_gen (i / 8)
      have hle := eighthRoot_mono h256
      rw [← h8th] at hle
      have hpos_l : 0 < (2 : ℝ) ^ (i / 8) * eighthRoot M₀ := by positivity
      calc
        1 / eighthRoot (2 ^ i * M₀) ≤ 1 / ((2 : ℝ) ^ (i / 8) * eighthRoot M₀) :=
          div_le_div_of_nonneg_left (by norm_num) hpos_l hle
        _ = (1 / 2 : ℝ) ^ (i / 8) / eighthRoot M₀ := by rw [one_div_pow]; ring
    have hexact : ∀ m : ℕ, ∑ q ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ q = 2 - (1 / 2 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => simp; norm_num
      | succ m' ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    have hgeom : ∀ m : ℕ, (∑ q ∈ Finset.range m, (1 / 2 : ℝ) ^ q) ≤ 2 := by
      intro m
      cases m with
      | zero => simp
      | succ m' =>
        rw [hexact m']
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m' := by positivity
        linarith
    have hgroup : (∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i / 8)) ≤ 16 := by
      have hsub : ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i / 8) ≤
          ∑ i ∈ Finset.range (8 * (k / 8 + 1)), (1 / 2 : ℝ) ^ (i / 8) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
        · intro _ _ _; positivity
      have hblock : ∀ m : ℕ, ∑ i ∈ Finset.range (8 * m), (1 / 2 : ℝ) ^ (i / 8) =
          8 * ∑ q ∈ Finset.range m, (1 / 2 : ℝ) ^ q := by
        intro m
        induction m with
        | zero => simp
        | succ m' ihm =>
          rw [show 8 * (m' + 1) = 8 * m' + 8 by omega, Finset.sum_range_add, ihm]
          conv_rhs => rw [Finset.sum_range_succ, mul_add]
          congr 1
          have h8 : ∑ x ∈ Finset.range 8, (1 / 2 : ℝ) ^ ((8 * m' + x) / 8) =
              ∑ _x ∈ Finset.range 8, (1 / 2 : ℝ) ^ m' := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [Finset.mem_range] at hx
            have : (8 * m' + x) / 8 = m' := by omega
            rw [this]
          rw [h8, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          norm_num
      rw [hblock] at hsub
      linarith [hgeom (k / 8 + 1)]
    calc
      ∑ i ∈ Finset.range k, (1 : ℝ) / eighthRoot (2 ^ i * M₀)
          ≤ ∑ i ∈ Finset.range k, ((1 / 2 : ℝ) ^ (i / 8)) / eighthRoot M₀ :=
            Finset.sum_le_sum (fun i _ => hterm i)
      _ = (∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i / 8)) / eighthRoot M₀ := by
            rw [Finset.sum_div]
      _ ≤ 16 / eighthRoot M₀ := div_le_div_of_nonneg_right hgroup (le_of_lt hM_pos)
  have hle_sum : ∀ N : ℕ,
      halvingErrSum M₀ N ≤ ∑ i ∈ Finset.range (halvingDepth M₀ N),
        (1 : ℝ) / eighthRoot (2 ^ i * M₀) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ n ih =>
      rw [halvingErrSum, halvingDepth]
      split_ifs with hle
      · simp
      · have ih' := ih (n / 2) (by omega)
        have hgt : M₀ < n := by omega
        have hsize := halving_size_ge_pow M₀ n hgt
        have hdep_eq : halvingDepth M₀ n = 1 + halvingDepth M₀ (n / 2) := by
          rw [halvingDepth]; simp only [hle, ↓reduceIte]
        rw [hdep_eq] at hsize
        have hpow_le : 2 ^ (halvingDepth M₀ (n / 2)) * M₀ ≤ n := by simpa using hsize
        have hterm_le : 1 / eighthRoot n ≤ 1 / eighthRoot (2 ^ (halvingDepth M₀ (n / 2)) * M₀) :=
          div_le_div_of_nonneg_left (by norm_num)
            (eighthRoot_pos (Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) (by omega)))
            (eighthRoot_mono hpow_le)
        rw [add_comm 1 _, Finset.sum_range_succ]
        linarith
  intro N
  exact le_trans (hle_sum N) (hsum_pow (halvingDepth M₀ N))

private lemma ramEval_rEpsApproxSegments_spec (d c' : ℕ) :
    ∀ H : List (AffineFunc d),
      let A := ramEval (rEpsApproxSegments d c' H)
      A.length ≤ approxThreshold d c' ∧
      (1 ≤ H.length → 1 ≤ A.length) ∧
      (∀ h ∈ A, h ∈ H) ∧
      (1 ≤ H.length → ∀ p q : Point d,
        |(crossCount A p q : ℝ) / (A.length : ℝ) - (crossCount H p q : ℝ) / (H.length : ℝ)| ≤
          25 * ((d + 1 : ℕ) : ℝ) * halvingErrSum (approxThreshold d c') H.length) := by
  intro H
  induction hn : H.length using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    subst hn
    rw [rEpsApproxSegments]
    split_ifs with hle
    · simp only [ramEval_pure]
      refine ⟨hle, fun h => h, fun _ h => h, fun _ p q => ?_⟩
      rw [halvingErrSum]
      simp [hle]
    · simp only [ramEval_bind]
      set H' := ramEval (rHalveRound d H)
      have hH'_len : H'.length = H.length / 2 := ramEval_rHalveRound_length d H
      have hM_ge16 : 16 ≤ approxThreshold d c' := approxThreshold_ge16 d c'
      have hH16 : 16 ≤ H.length := by omega
      have hlt : H'.length < H.length := by omega
      simp only [hlt, ↓reduceIte]
      have hH'_pos : 1 ≤ H'.length := by omega
      obtain ⟨hlenA, hposA, hsubA, herrA⟩ := ih H'.length hlt H' rfl
      refine ⟨hlenA, fun _ => hposA hH'_pos,
        fun h hh => ramEval_rHalveRound_subset d H h (hsubA h hh), fun _ p q => ?_⟩
      have h1 := herrA hH'_pos p q
      have h2 := ramEval_rHalveRound_err d hH16 p q
      rw [← hH'_len] at h2
      rw [halvingErrSum]
      simp only [hle, ↓reduceIte, ← hH'_len]
      have htri := abs_add_le
        ((crossCount (ramEval (rEpsApproxSegments d c' H')) p q : ℝ) /
          ((ramEval (rEpsApproxSegments d c' H')).length : ℝ) -
          (crossCount H' p q : ℝ) / (H'.length : ℝ))
        ((crossCount H' p q : ℝ) / (H'.length : ℝ) -
          (crossCount H p q : ℝ) / (H.length : ℝ))
      have heq : (crossCount (ramEval (rEpsApproxSegments d c' H')) p q : ℝ) /
          ((ramEval (rEpsApproxSegments d c' H')).length : ℝ) -
          (crossCount H p q : ℝ) / (H.length : ℝ) =
          ((crossCount (ramEval (rEpsApproxSegments d c' H')) p q : ℝ) /
            ((ramEval (rEpsApproxSegments d c' H')).length : ℝ) -
            (crossCount H' p q : ℝ) / (H'.length : ℝ)) +
          ((crossCount H' p q : ℝ) / (H'.length : ℝ) -
            (crossCount H p q : ℝ) / (H.length : ℝ)) := by ring
      rw [heq]
      have hmul : 25 * ((d + 1 : ℕ) : ℝ) * (1 / eighthRoot H.length +
          halvingErrSum (approxThreshold d c') H'.length) =
          25 * ((d + 1 : ℕ) : ℝ) / eighthRoot H.length +
          25 * ((d + 1 : ℕ) : ℝ) * halvingErrSum (approxThreshold d c') H'.length := by ring
      linarith

public theorem ramEval_rEpsApproxSegments_length_le (d c' : ℕ) (H : List (AffineFunc d)) :
    (ramEval (rEpsApproxSegments d c' H)).length ≤ approxThreshold d c' :=
  (ramEval_rEpsApproxSegments_spec d c' H).1

public theorem ramEval_rEpsApproxSegments_pos (d c' : ℕ) {H : List (AffineFunc d)}
    (hH : 1 ≤ H.length) :
    1 ≤ (ramEval (rEpsApproxSegments d c' H)).length :=
  (ramEval_rEpsApproxSegments_spec d c' H).2.1 hH

public theorem ramEval_rEpsApproxSegments_subset (d c' : ℕ) (H : List (AffineFunc d)) :
    ∀ h ∈ ramEval (rEpsApproxSegments d c' H), h ∈ H :=
  (ramEval_rEpsApproxSegments_spec d c' H).2.2.1

public theorem ramEval_rEpsApproxSegments_half_err (d c' : ℕ) (hc' : 1 ≤ c')
    {H : List (AffineFunc d)} (hH : 1 ≤ H.length) (p q : Point d) :
    let A := ramEval (rEpsApproxSegments d c' H)
    |(crossCount A p q : ℝ) / (A.length : ℝ) - (crossCount H p q : ℝ) / (H.length : ℝ)| ≤
      1 / (2 * (c' : ℝ)) := by
  have h1 := (ramEval_rEpsApproxSegments_spec d c' H).2.2.2 hH p q
  have hM_ge16 : 16 ≤ approxThreshold d c' := approxThreshold_ge16 d c'
  have h2 := halvingErrSum_le (approxThreshold d c') hM_ge16 H.length
  have h8th : eighthRoot (approxThreshold d c') = (800 * (d + 1) * (c' + 1) : ℕ) :=
    eighthRoot_pow_eight (800 * (d + 1) * (c' + 1))
  have hc'_pos : (0 : ℝ) < (c' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  have hbound : 25 * ((d + 1 : ℕ) : ℝ) * (16 / eighthRoot (approxThreshold d c')) ≤
      1 / (2 * (c' : ℝ)) := by
    rw [h8th]
    push_cast
    rw [show 25 * ((d : ℝ) + 1) * (16 / (800 * ((d : ℝ) + 1) * ((c' : ℝ) + 1))) =
        1 / (2 * ((c' : ℝ) + 1)) by field_simp; ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) hbound)

end Papers.arxiv_2411_06114
