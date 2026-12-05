module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinghao Ma, Jiaxi Su, Dong-Ling Deng,
   "Classical Verification of Quantum Learning Advantages with Noises", arXiv:2411.09210,
   https://arxiv.org/abs/2411.09210. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Probability.IID
public import Papers.arxiv_2411_09210.Concentration

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error-Rectification Algorithm, Complexity, and Probabilistic Helpers

This module defines the iterative prefix-extension error-rectification algorithm of Theorem 1
(`main.tex:159-171`), both as a probabilistic process (`errorRectificationPMF`) and as an
executable computation tracked in `Cslib.Algorithms.Lean.TimeM ℕ` (`errorRectRunM`), together with
its sample, time (`Õ(n² log(n/δ) / θ³)`), and space (`O(n log(n/δ) / θ²)`) complexity bounds and
probabilistic coupling/counting lemmas used in the proof of Theorem 1.

## Main definitions

* `Papers.arxiv_2411_09210.selectTopCapFinset`: selects up to `cap` highest-count candidates.
* `Papers.arxiv_2411_09210.errorRectSampleCount`: sample count `k = O(log(n/δ) / θ²)`.
* `Papers.arxiv_2411_09210.errorRectIterPMF`, `Papers.arxiv_2411_09210.errorRectificationPMF`:
  probabilistic semantics of the iterative error-rectification algorithm.
* `Papers.arxiv_2411_09210.errorRectRunM`, `Papers.arxiv_2411_09210.errorRectPeakSpace`:
  executable `TimeM ℕ` implementation and peak bit-space usage.

## Main results

* `Papers.arxiv_2411_09210.mem_selectTopCapFinset_of_heavy_count`: any candidate receiving at
  least `(1/2) θ k` of `k` total votes is retained among the top `⌊2 / θ⌋` candidates.
* `Papers.arxiv_2411_09210.errorRectSampleCount_le`: `k ≤ 200004 * log(n / δ) / θ²`.
* `Papers.arxiv_2411_09210.errorRectRunM_time_le` and
  `Papers.arxiv_2411_09210.errorRectPeakSpace_le`: `Õ(n² log(n/δ) / θ³)` time and
  `O(n log(n/δ) / θ²)` space bounds.
* `Papers.arxiv_2411_09210.iid_bitFlipNoiseDist_eq_bind`: independent signal/noise coupling.
* `Papers.arxiv_2411_09210.toOuterMeasure_map_apply_toReal`: real-valued pushforward event
  probability helper reused across the error-rectification and verification modules.
-/

public section

namespace Papers.arxiv_2411_09210

open Cslib Cslib.Algorithms.Lean Cslib.BitString Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Top-`cap` empirical candidate selection -/

/-- Select up to `cap` elements of `L'` with the largest vote counts under `counts`. -/
noncomputable def selectTopCapFinset {α : Type*} [DecidableEq α] (L' : Finset α)
    (counts : α → ℕ) (cap : ℕ) : Finset α :=
  ((L'.toList.mergeSort fun a b => decide (counts b ≤ counts a)).take cap).toFinset

private theorem selectTopCap_sorted_perm {α : Type*} (L' : Finset α)
    (counts : α → ℕ) :
    (L'.toList.mergeSort fun a b => decide (counts b ≤ counts a)).Perm L'.toList :=
  List.mergeSort_perm L'.toList (fun a b => decide (counts b ≤ counts a))

private theorem selectTopCap_sorted_pairwise {α : Type*} (L' : Finset α)
    (counts : α → ℕ) :
    (L'.toList.mergeSort fun a b => decide (counts b ≤ counts a)).Pairwise
      (fun a b => counts b ≤ counts a) := by
  have hpw := List.pairwise_mergeSort
    (l := L'.toList)
    (le := fun a b => decide (counts b ≤ counts a))
    (by
      intro a b c hab hbc
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hbc hab)
    (by
      intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (counts b) (counts a))
  exact hpw.imp (by intro a b h; exact decide_eq_true_eq.mp h)

theorem selectTopCapFinset_subset {α : Type*} [DecidableEq α] (L' : Finset α)
    (counts : α → ℕ) (cap : ℕ) :
    selectTopCapFinset L' counts cap ⊆ L' := by
  intro u hu
  rw [selectTopCapFinset, List.mem_toFinset] at hu
  have hmem := List.mem_of_mem_take hu
  have hperm := selectTopCap_sorted_perm L' counts
  exact Finset.mem_toList.mp (hperm.subset hmem)

theorem card_selectTopCapFinset_le {α : Type*} [DecidableEq α] (L' : Finset α)
    (counts : α → ℕ) (cap : ℕ) :
    (selectTopCapFinset L' counts cap).card ≤ cap := by
  rw [selectTopCapFinset]
  exact (List.toFinset_card_le _).trans (List.length_take_le cap _)

theorem selectTopCapFinset_nonempty {α : Type*} [DecidableEq α] {L' : Finset α}
    (hL : L'.Nonempty) (counts : α → ℕ) {cap : ℕ} (hcap : 1 ≤ cap) :
    (selectTopCapFinset L' counts cap).Nonempty := by
  let xs := L'.toList.mergeSort fun a b => decide (counts b ≤ counts a)
  have hlen : 0 < xs.length := by
    rw [(selectTopCap_sorted_perm L' counts).length_eq, Finset.length_toList]
    exact hL.card_pos
  have htake_pos : 0 < (xs.take cap).length := by
    rw [List.length_take]
    omega
  obtain ⟨u, hu⟩ := List.exists_mem_of_length_pos htake_pos
  exact ⟨u, List.mem_toFinset.mpr hu⟩

theorem selectTopCapFinset_eq_self_of_card_le {α : Type*} [DecidableEq α] {L' : Finset α}
    (counts : α → ℕ) {cap : ℕ} (hcard : L'.card ≤ cap) :
    selectTopCapFinset L' counts cap = L' := by
  let xs := L'.toList.mergeSort fun a b => decide (counts b ≤ counts a)
  have hperm := selectTopCap_sorted_perm L' counts
  have hlen : xs.length ≤ cap := by
    rw [hperm.length_eq, Finset.length_toList]
    exact hcard
  ext u
  rw [selectTopCapFinset, List.take_of_length_le hlen, List.mem_toFinset]
  exact hperm.mem_iff.trans Finset.mem_toList

/-- If total votes on `L'` equal `k > 0`, `θ > 0`, `cap = ⌊2 / θ⌋`, and `s ∈ L'` gets at least
`(1 / 2) θ k` votes, then `s ∈ selectTopCapFinset L' counts cap`. -/
theorem mem_selectTopCapFinset_of_heavy_count {α : Type*} [DecidableEq α] {L' : Finset α}
    {counts : α → ℕ} {k : ℕ} (hk : 0 < k) (htotal : ∑ u ∈ L', counts u = k)
    {θ : ℝ} (hθ : 0 < θ) {s : α} (hs : s ∈ L')
    (hcnt : (1 / 2 : ℝ) * θ * k ≤ (counts s : ℝ)) :
    s ∈ selectTopCapFinset L' counts (Nat.floor (2 / θ)) := by
  by_contra hnot
  set cap := Nat.floor (2 / θ)
  let xs := L'.toList.mergeSort fun a b => decide (counts b ≤ counts a)
  have hperm := selectTopCap_sorted_perm L' counts
  have hpw := selectTopCap_sorted_pairwise L' counts
  have hnodup : xs.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList L')
  have hs_xs : s ∈ xs := hperm.mem_iff.mpr (Finset.mem_toList.mpr hs)
  have hs_not_take : s ∉ xs.take cap := by
    intro h
    exact hnot (List.mem_toFinset.mpr h)
  have hcap_lt : cap < xs.length := by
    by_contra hle
    push Not at hle
    rw [List.take_of_length_le hle] at hs_not_take
    exact hs_not_take hs_xs
  have htake_nodup : (xs.take cap).Nodup := hnodup.take
  have hT_card : (selectTopCapFinset L' counts cap).card = cap := by
    rw [selectTopCapFinset, List.toFinset_card_of_nodup htake_nodup, List.length_take]
    omega
  have hs_drop : s ∈ xs.drop cap := by
    have hmem := List.take_append_drop cap xs ▸ hs_xs
    rcases List.mem_append.mp hmem with h1 | h2
    · exact absurd h1 hs_not_take
    · exact h2
  have hpw_app : (xs.take cap ++ xs.drop cap).Pairwise (fun a b => counts b ≤ counts a) := by
    simpa [List.take_append_drop] using hpw
  have hge : ∀ u ∈ selectTopCapFinset L' counts cap, counts s ≤ counts u := by
    intro u hu
    have hu' : u ∈ xs.take cap := List.mem_toFinset.mp hu
    exact (List.pairwise_append.mp hpw_app).2.2 u hu' s hs_drop
  let T := selectTopCapFinset L' counts cap
  have hsub : insert s T ⊆ L' := Finset.insert_subset hs (selectTopCapFinset_subset L' counts cap)
  have hsum_le : ∑ u ∈ insert s T, counts u ≤ k := by
    rw [← htotal]
    exact Finset.sum_le_sum_of_subset hsub
  have hsum_ge : (cap + 1) * counts s ≤ ∑ u ∈ insert s T, counts u := by
    calc
      (cap + 1) * counts s = (insert s T).card * counts s := by
            rw [Finset.card_insert_of_notMem hnot, hT_card]
      _ = ∑ _u ∈ insert s T, counts s := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ insert s T, counts u := by
            refine Finset.sum_le_sum fun u hu => ?_
            rcases Finset.mem_insert.mp hu with rfl | huT
            · exact le_rfl
            · exact hge u huT
  have hnat : (cap + 1) * counts s ≤ k := hsum_ge.trans hsum_le
  have hreal : ((cap : ℝ) + 1) * (counts s : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnat
  have hfloor : 2 / θ < (cap : ℝ) + 1 := Nat.lt_floor_add_one (2 / θ)
  have hcnt_pos : (0 : ℝ) < counts s := by
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) * θ * k by positivity]
  have hstrict : (k : ℝ) < ((cap : ℝ) + 1) * (counts s : ℝ) := by
    calc
      (k : ℝ) = (2 / θ) * ((1 / 2 : ℝ) * θ * k) := by field_simp
      _ ≤ (2 / θ) * (counts s : ℝ) := mul_le_mul_of_nonneg_left hcnt (by positivity)
      _ < ((cap : ℝ) + 1) * (counts s : ℝ) := mul_lt_mul_of_pos_right hfloor hcnt_pos
  linarith

/-! ### Iterative error-rectification probabilistic semantics -/

/-- Sample complexity `k = O(log(n / δ) / θ²)` for Theorem 1 (`main.tex:160`). For `n ≤ 1`,
`0` noisy samples suffice since `|BitString n| ≤ 2 ≤ ⌊2 / θ⌋`. -/
noncomputable def errorRectSampleCount (n : ℕ) (θ δ : ℝ) : ℕ :=
  if n ≤ 1 then 0 else Nat.ceil (200000 * Real.log ((n : ℝ) / δ) / θ ^ 2)

theorem errorRectSampleCount_ge {n : ℕ} (hn : 2 ≤ n) (θ δ : ℝ) :
    200000 * Real.log ((n : ℝ) / δ) / θ ^ 2 ≤ (errorRectSampleCount n θ δ : ℝ) := by
  have hnot : ¬(n ≤ 1) := by omega
  simp only [errorRectSampleCount, hnot, ite_false]
  exact Nat.le_ceil _

theorem errorRectSampleCount_le (n : ℕ) {θ δ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (errorRectSampleCount n θ δ : ℝ) ≤ 200004 * Real.log ((n : ℝ) / δ) / θ ^ 2 := by
  unfold errorRectSampleCount
  split_ifs with hn
  · simp only [Nat.cast_zero]
    have hlog0 : 0 ≤ Real.log ((n : ℝ) / δ) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
      · simp
      · exact Real.log_nonneg (by rw [Nat.cast_one, one_le_div hδ0]; exact hδ1.le)
    positivity
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hnd : (2 : ℝ) ≤ (n : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]
      nlinarith
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hlog : (1 / 2 : ℝ) < Real.log ((n : ℝ) / δ) :=
      lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hnd)
    have hθsq : θ ^ 2 ≤ 1 := by nlinarith
    have hX : (1 / 2 : ℝ) ≤ Real.log ((n : ℝ) / δ) / θ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hceil := Nat.ceil_lt_add_one (a := 200000 * Real.log ((n : ℝ) / δ) / θ ^ 2)
      (by positivity)
    have hsplit : 200004 * Real.log ((n : ℝ) / δ) / θ ^ 2 =
        200000 * Real.log ((n : ℝ) / δ) / θ ^ 2 + 4 * (Real.log ((n : ℝ) / δ) / θ ^ 2) := by
      ring
    linarith

/-- Extending a nonempty prefix set produces a nonempty set. -/
theorem extendFinset_nonempty {m : ℕ} {L : Finset (BitString m)} (hL : L.Nonempty) :
    (extendFinset L).Nonempty := by
  obtain ⟨s, hs⟩ := hL
  exact ⟨snocBit s false, (mem_extendFinset_iff L _).mpr (by rwa [prefixBits_le_succ_snocBit])⟩

/-- One iteration of the error-rectification algorithm at prefix length `m + 1`: extend `L_m` to
`L'_{m+1}`, match each of the `k` noisy samples to its Hamming-nearest element(s) in `L'_{m+1}`
with uniform tie-breaking, and retain the top `cap` elements by empirical vote count. -/
noncomputable def errorRectStepPMF {n k m : ℕ} (hm : m + 1 ≤ n)
    (T : Fin k → BitString n) (cap : ℕ) (L_m : Finset (BitString m)) :
    PMF (Finset (BitString (m + 1))) :=
  if hL : L_m.Nonempty then
    let L' := extendFinset L_m
    let hL' : L'.Nonempty := extendFinset_nonempty hL
    (Probability.PMF.pi fun j : Fin k =>
      nearestMatchPMF L' hL' (prefixBits hm (T j))).map fun matched =>
      selectTopCapFinset L'
        (fun u => (Finset.univ.filter fun j : Fin k => matched j = u).card) cap
  else
    PMF.pure ∅

/-- Iterative execution of the first `m` steps (`0 ≤ m ≤ n`) of the error-rectification algorithm
starting from `L₀ = {Fin.elim0}` (`main.tex:168`). -/
noncomputable def errorRectIterPMF {n k : ℕ} (T : Fin k → BitString n) (cap : ℕ) :
    (m : ℕ) → m ≤ n → PMF (Finset (BitString m))
  | 0, _ => PMF.pure {Fin.elim0}
  | m + 1, hm =>
      (errorRectIterPMF T cap m (Nat.le_of_succ_le hm)).bind fun L_m =>
        errorRectStepPMF hm T cap L_m

/-- Full probabilistic error-rectification algorithm taking `k` noisy samples `T` and parameter
`cap = ⌊2 / θ⌋`, outputting `L_n` (`main.tex:168`). -/
noncomputable def errorRectificationPMF {n k : ℕ} (T : Fin k → BitString n) (θ : ℝ) :
    PMF (Finset (BitString n)) :=
  errorRectIterPMF T (Nat.floor (2 / θ)) n le_rfl

theorem errorRectStepPMF_of_nonempty {n k m : ℕ} (hm : m + 1 ≤ n)
    (T : Fin k → BitString n) (cap : ℕ) {L_m : Finset (BitString m)} (hL : L_m.Nonempty) :
    errorRectStepPMF hm T cap L_m =
      (Probability.PMF.pi fun j : Fin k =>
        nearestMatchPMF (extendFinset L_m) (extendFinset_nonempty hL)
          (prefixBits hm (T j))).map fun matched =>
        selectTopCapFinset (extendFinset L_m)
          (fun u => (Finset.univ.filter fun j : Fin k => matched j = u).card) cap := by
  rw [errorRectStepPMF, dite_eq_left hL]

theorem errorRectIterPMF_zero {n k : ℕ} (T : Fin k → BitString n) (cap : ℕ) (h0 : 0 ≤ n) :
    errorRectIterPMF T cap 0 h0 = PMF.pure {Fin.elim0} := by
  rfl

theorem errorRectIterPMF_succ {n k m : ℕ} (T : Fin k → BitString n) (cap : ℕ) (hm : m + 1 ≤ n) :
    errorRectIterPMF T cap (m + 1) hm =
      (errorRectIterPMF T cap m (Nat.le_of_succ_le hm)).bind fun L_m =>
        errorRectStepPMF hm T cap L_m := by
  rfl

theorem errorRectificationPMF_eq_iter {n k : ℕ} (T : Fin k → BitString n) (θ : ℝ) :
    errorRectificationPMF T θ = errorRectIterPMF T (Nat.floor (2 / θ)) n le_rfl := by
  rfl

theorem errorRectStepPMF_support {n k m : ℕ} (hm : m + 1 ≤ n)
    (T : Fin k → BitString n) {cap : ℕ} (hcap : 1 ≤ cap) {L_m : Finset (BitString m)}
    (hL : L_m.Nonempty) {L_next : Finset (BitString (m + 1))}
    (hmem : L_next ∈ (errorRectStepPMF hm T cap L_m).support) :
    L_next.Nonempty ∧ L_next.card ≤ cap := by
  rw [errorRectStepPMF, dite_eq_left hL, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨matched, _, rfl⟩
  exact ⟨selectTopCapFinset_nonempty (extendFinset_nonempty hL) _ hcap,
    card_selectTopCapFinset_le _ _ _⟩

theorem errorRectIterPMF_support {n k : ℕ} (T : Fin k → BitString n) {cap : ℕ}
    (hcap : 1 ≤ cap) :
    ∀ (m : ℕ) (hm : m ≤ n) {L_m : Finset (BitString m)},
      L_m ∈ (errorRectIterPMF T cap m hm).support → L_m.Nonempty ∧ L_m.card ≤ cap
  | 0, _, L, hmem => by
      rw [errorRectIterPMF, PMF.mem_support_pure_iff] at hmem
      subst hmem
      exact ⟨Finset.singleton_nonempty _, by simpa using hcap⟩
  | m + 1, hm, L, hmem => by
      rw [errorRectIterPMF, PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨L_m, hLm_supp, hL_step⟩
      have hLm := errorRectIterPMF_support T hcap m (Nat.le_of_succ_le hm) hLm_supp
      exact errorRectStepPMF_support hm T hcap hLm.1 hL_step

/-- For `n ≤ 1` and `cap ≥ 2`, `errorRectIterPMF` deterministically outputs `Finset.univ`. -/
theorem errorRectIterPMF_eq_univ_of_le_one {n k : ℕ} (hn : n ≤ 1) (T : Fin k → BitString n)
    {cap : ℕ} (hcap : 2 ≤ cap) {L : Finset (BitString n)}
    (hmem : L ∈ (errorRectIterPMF T cap n le_rfl).support) :
    L = Finset.univ := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · rw [errorRectIterPMF, PMF.mem_support_pure_iff] at hmem
    subst hmem
    ext s
    simp only [Finset.mem_singleton, Finset.mem_univ, iff_true]
    exact Subsingleton.elim s Fin.elim0
  · rw [errorRectIterPMF, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨L0, hL0, hL1⟩
    rw [errorRectIterPMF, PMF.mem_support_pure_iff] at hL0
    subst hL0
    have hne : ({Fin.elim0} : Finset (BitString 0)).Nonempty := Finset.singleton_nonempty _
    rw [errorRectStepPMF, dite_eq_left hne, PMF.mem_support_map_iff] at hL1
    rcases hL1 with ⟨matched, _, rfl⟩
    have hcard : (extendFinset ({Fin.elim0} : Finset (BitString 0))).card ≤ cap := by
      rw [card_extendFinset, Finset.card_singleton]
      omega
    rw [selectTopCapFinset_eq_self_of_card_le _ hcard]
    ext s
    simp only [Finset.mem_univ, iff_true]
    refine (mem_extendFinset_iff _ s).mpr ?_
    rw [Subsingleton.elim (prefixBits (Nat.zero_le 1) s) Fin.elim0]
    exact Finset.mem_singleton_self _

/-! ### Executable `TimeM ℕ` implementation and time/space complexity -/

/-- List-based candidate extension `L_m ↦ L_m × {false, true}` (`main.tex:168`). -/
def extendList {m : ℕ} (L : List (BitString m)) : List (BitString (m + 1)) :=
  L.flatMap fun s => [snocBit s false, snocBit s true]

theorem length_extendList {m : ℕ} (L : List (BitString m)) :
    (extendList L).length = 2 * L.length := by
  induction L with
  | nil => simp [extendList]
  | cons a t ih =>
      simp only [extendList, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      omega

/-- Computable nearest-neighbor candidate list in `L'` to `t`. -/
def nearestList {m : ℕ} (L' : List (BitString m)) (t : BitString m) : List (BitString m) :=
  match L' with
  | [] => []
  | a :: rest =>
      let dmin := rest.foldl (fun acc u => min acc (hammingDist t u)) (hammingDist t a)
      (a :: rest).filter fun u => decide (hammingDist t u = dmin)

/-- One executable iteration of the error-rectification algorithm in `TimeM ℕ`, charging explicit
bit-operation ticks for extension, Hamming-distance matching, vote tallying, and sorting. -/
def errorRectStepM {n k m : ℕ} (hm : m + 1 ≤ n) (T : Fin k → BitString n) (cap : ℕ)
    (tie : Fin k → List (BitString (m + 1)) → BitString (m + 1))
    (L : List (BitString m)) : TimeM ℕ (List (BitString (m + 1))) := do
  let L' := extendList L
  TimeM.tick ((m + 1) * L'.length)
  let matched : Fin k → BitString (m + 1) :=
    fun j => tie j (nearestList L' (prefixBits hm (T j)))
  TimeM.tick (k * (L'.length * (m + 1) + L'.length + 1))
  let counts : BitString (m + 1) → ℕ :=
    fun u => (Finset.univ.filter fun j : Fin k => matched j = u).card
  let logK := Nat.log 2 (k + 1) + 1
  TimeM.tick (k * (L'.length * (m + 1) + logK) +
    L'.length * (Nat.log 2 (L'.length + 2) + 1) * logK)
  let sorted := L'.mergeSort fun a b => decide (counts b ≤ counts a)
  pure (sorted.take cap)

theorem length_errorRectStepM_le {n k m : ℕ} (hm : m + 1 ≤ n) (T : Fin k → BitString n)
    (cap : ℕ) (tie : Fin k → List (BitString (m + 1)) → BitString (m + 1))
    (L : List (BitString m)) :
    (errorRectStepM hm T cap tie L).ret.length ≤ cap := by
  simp only [errorRectStepM, TimeM.ret_bind, TimeM.ret_pure]
  exact List.length_take_le cap _

/-- Full executable `TimeM ℕ` prefix-extension loop (`m = 0, ..., n`) of Theorem 1. -/
def errorRectIterM {n k : ℕ} (T : Fin k → BitString n) (cap : ℕ)
    (tie : (m : ℕ) → m + 1 ≤ n → Fin k → List (BitString (m + 1)) → BitString (m + 1)) :
    (m : ℕ) → m ≤ n → TimeM ℕ (List (BitString m))
  | 0, _ => pure [Fin.elim0]
  | m + 1, hm => do
      let L_m ← errorRectIterM T cap tie m (Nat.le_of_succ_le hm)
      errorRectStepM hm T cap (tie m hm) L_m

/-- Full timed execution of the error-rectification algorithm on `k` noisy samples `T` with
threshold `cap = ⌊2 / θ⌋`. -/
noncomputable def errorRectRunM {n k : ℕ} (T : Fin k → BitString n) (θ : ℝ)
    (tie : (m : ℕ) → m + 1 ≤ n → Fin k → List (BitString (m + 1)) → BitString (m + 1)) :
    TimeM ℕ (List (BitString n)) :=
  errorRectIterM T (Nat.floor (2 / θ)) tie n le_rfl

/-- Peak bit-space usage of the error-rectification algorithm: storing `k` noisy `n`-bit samples,
up to `2 * cap` candidate bitstrings of length `≤ n`, and `2 * cap` vote counters of width
`⌊log₂(k + 1)⌋ + 1` bits (`main.tex:161`). -/
def errorRectPeakSpace (n cap k : ℕ) : ℕ :=
  k * n + 2 * cap * n + 2 * cap * (Nat.log 2 (k + 1) + 1)

private theorem nat_log_two_le_two_mul_real_log (m : ℕ) :
    (Nat.log 2 (m + 1) : ℝ) ≤ 2 * Real.log ((m : ℝ) + 2) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 (m + 1) ≤ (m : ℝ) + 1 := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)
  have hlog := Real.log_le_log (by positivity) (hpow.trans (by linarith : (m : ℝ) + 1 ≤ m + 2))
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  nlinarith

private theorem nat_log_two_succ_sq_le (m : ℕ) :
    (Nat.log 2 (m + 1) + 1) ^ 2 ≤ 16 * (m + 1) := by
  have hpow2 : ∀ r : ℕ, (r + 1) ^ 2 ≤ 16 * 2 ^ r := by
    intro r
    induction r with
    | zero => norm_num
    | succ r ih =>
        have hstep : (r + 2) ^ 2 ≤ 2 * (r + 1) ^ 2 + 16 := by
          rcases Nat.eq_zero_or_pos r with rfl | hr
          · norm_num
          · nlinarith
        rcases lt_or_ge r 3 with hr | hr
        · interval_cases r <;> norm_num
        · have h2 : (r + 2) ^ 2 ≤ 2 * (r + 1) ^ 2 := by nlinarith
          calc
            (r + 2) ^ 2 ≤ 2 * (r + 1) ^ 2 := h2
            _ ≤ 2 * (16 * 2 ^ r) := Nat.mul_le_mul_left 2 ih
            _ = 16 * 2 ^ (r + 1) := by ring
  have h1 := hpow2 (Nat.log 2 (m + 1))
  have h2 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)
  exact h1.trans (Nat.mul_le_mul_left 16 h2)

theorem length_errorRectIterM_le {n k : ℕ} (T : Fin k → BitString n) {cap : ℕ} (hcap : 1 ≤ cap)
    (tie : (m : ℕ) → m + 1 ≤ n → Fin k → List (BitString (m + 1)) → BitString (m + 1)) :
    ∀ (m : ℕ) (hm : m ≤ n), (errorRectIterM T cap tie m hm).ret.length ≤ cap
  | 0, _ => by simpa [errorRectIterM] using hcap
  | m + 1, hm => by
      simpa [errorRectIterM] using
        length_errorRectStepM_le hm T cap (tie m hm)
          (errorRectIterM T cap tie m (Nat.le_of_succ_le hm)).ret

theorem length_errorRectRunM_le {n k : ℕ} (T : Fin k → BitString n) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (tie : (m : ℕ) → m + 1 ≤ n → Fin k → List (BitString (m + 1)) → BitString (m + 1)) :
    (errorRectRunM T θ tie).ret.length ≤ Nat.floor (2 / θ) := by
  have hcap1 : 1 ≤ Nat.floor (2 / θ) :=
    Nat.le_floor (by rw [le_div_iff₀ hθ0]; push_cast; linarith)
  exact length_errorRectIterM_le T hcap1 tie n le_rfl

/-- **Time complexity bound of Theorem 1 (`main.tex:161`)**:
`time = Õ(n² log(n / δ) / θ³)`, with the explicit logarithmic factor `Real.log (k + 2) + 1`. -/
theorem errorRectRunM_time_le {n : ℕ} (hn : 2 ≤ n) {θ δ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (T : Fin (errorRectSampleCount n θ δ) → BitString n)
    (tie : (m : ℕ) → m + 1 ≤ n → Fin (errorRectSampleCount n θ δ) →
      List (BitString (m + 1)) → BitString (m + 1)) :
    ((errorRectRunM T θ tie).time : ℝ) ≤
      12000000 * ((n : ℝ) ^ 2 * Real.log ((n : ℝ) / δ) / θ ^ 3) *
        (Real.log ((errorRectSampleCount n θ δ : ℝ) + 2) + 1) := by
  let k := errorRectSampleCount n θ δ
  let cap := Nat.floor (2 / θ)
  have hcap2 : 2 ≤ cap := Nat.le_floor (by rw [le_div_iff₀ hθ0]; norm_num; linarith)
  have hcap1 : 1 ≤ cap := by omega
  have hcap_le : (cap : ℝ) ≤ 2 / θ := Nat.floor_le (by positivity)
  have hk_le : (k : ℝ) ≤ 200004 * Real.log ((n : ℝ) / δ) / θ ^ 2 :=
    errorRectSampleCount_le n hθ0 hθ1 hδ0 hδ1
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_gt : (1 / 2 : ℝ) < Real.log ((n : ℝ) / δ) := by
    have hnd : (2 : ℝ) ≤ (n : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact lt_of_lt_of_le h2 (Real.log_le_log (by norm_num) hnd)
  have hk_ge : 100000 / θ ^ 2 ≤ (k : ℝ) := by
    have hnot : ¬(n ≤ 1) := by omega
    have hceil : 200000 * Real.log ((n : ℝ) / δ) / θ ^ 2 ≤ (k : ℝ) := by
      simp only [k, errorRectSampleCount, hnot, ite_false]
      exact Nat.le_ceil _
    have h1 : 100000 / θ ^ 2 ≤ 200000 * Real.log ((n : ℝ) / δ) / θ ^ 2 := by
      rw [div_le_div_iff_of_pos_right (by positivity)]
      linarith
    exact h1.trans hceil
  have h2cap_le_k : 2 * cap + 2 ≤ k := by
    have hreal : (2 * cap + 2 : ℝ) ≤ (k : ℝ) := by
      have h1 : (2 : ℝ) / θ ≤ 2 / θ ^ 2 := by
        rw [div_le_div_iff₀ hθ0 (by positivity)]
        nlinarith
      have h2 : (2 : ℝ) ≤ 2 / θ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h3 : (2 : ℝ) * (2 / θ ^ 2) + 2 / θ ^ 2 ≤ 100000 / θ ^ 2 := by
        have hpos : (0 : ℝ) ≤ 1 / θ ^ 2 := by positivity
        have heq1 : (2 : ℝ) * (2 / θ ^ 2) + 2 / θ ^ 2 = 6 * (1 / θ ^ 2) := by ring
        have heq2 : (100000 : ℝ) / θ ^ 2 = 100000 * (1 / θ ^ 2) := by ring
        linarith
      linarith
    exact_mod_cast hreal
  have hstep_time : ∀ (m : ℕ) (hm : m + 1 ≤ n) (L : List (BitString m)),
      L.length ≤ cap →
      ((errorRectStepM hm T cap (tie m hm) L).time : ℝ) ≤
        20 * (n : ℝ) * (cap : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 2) + 1) := by
    intro m hm L hLlen
    simp only [errorRectStepM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    set L' := extendList L
    have hL'len : L'.length ≤ 2 * cap := by
      rw [length_extendList]
      omega
    have hL'R : (L'.length : ℝ) ≤ 2 * cap := by exact_mod_cast hL'len
    have hmR : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
    have hcapR : (1 : ℝ) ≤ cap := by exact_mod_cast hcap1
    have hkR : (1 : ℝ) ≤ k := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
      linarith
    have hlogK : (Nat.log 2 (k + 1) : ℝ) + 1 ≤ 2 * (Real.log ((k : ℝ) + 2) + 1) := by
      linarith [nat_log_two_le_two_mul_real_log k]
    have hlogL' : (Nat.log 2 (L'.length + 2) : ℝ) + 1 ≤ (k : ℝ) := by
      have h2 : L'.length + 2 ≤ 2 * cap + 2 := by omega
      have hlt : Nat.log 2 (L'.length + 2) < L'.length + 2 :=
        Nat.log_lt_self 2 (by omega)
      have h3 : Nat.log 2 (L'.length + 2) + 1 ≤ k := by omega
      exact_mod_cast h3
    have hlog_pos : (1 : ℝ) ≤ Real.log ((k : ℝ) + 2) + 1 := by
      have : (0 : ℝ) ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith)
      linarith
    have hLm : (L'.length : ℝ) * ((m : ℝ) + 1) ≤ 2 * (cap : ℝ) * (n : ℝ) := by
      calc
        (L'.length : ℝ) * ((m : ℝ) + 1) ≤ (2 * (cap : ℝ)) * (n : ℝ) :=
          mul_le_mul hL'R hmR (by positivity) (by positivity)
        _ = 2 * (cap : ℝ) * (n : ℝ) := by ring
    have hcn : (1 : ℝ) ≤ (cap : ℝ) * (n : ℝ) := by nlinarith
    have hLcn : (L'.length : ℝ) ≤ (cap : ℝ) * (n : ℝ) := by nlinarith
    push_cast
    have h1 : ((m : ℝ) + 1) * (L'.length : ℝ) ≤ 2 * (n : ℝ) * (cap : ℝ) * (k : ℝ) := by
      calc
        ((m : ℝ) + 1) * (L'.length : ℝ) = (L'.length : ℝ) * ((m : ℝ) + 1) := mul_comm _ _
        _ ≤ 2 * (cap : ℝ) * (n : ℝ) := hLm
        _ ≤ 2 * (cap : ℝ) * (n : ℝ) * (k : ℝ) :=
          le_mul_of_one_le_right (by positivity) hkR
        _ = 2 * (n : ℝ) * (cap : ℝ) * (k : ℝ) := by ring
    have h2 : (k : ℝ) * ((L'.length : ℝ) * ((m : ℝ) + 1) + (L'.length : ℝ) + 1) ≤
        4 * (n : ℝ) * (cap : ℝ) * (k : ℝ) := by
      have hsum : (L'.length : ℝ) * ((m : ℝ) + 1) + (L'.length : ℝ) + 1 ≤
          4 * (cap : ℝ) * (n : ℝ) := by linarith
      calc
        (k : ℝ) * ((L'.length : ℝ) * ((m : ℝ) + 1) + (L'.length : ℝ) + 1)
            ≤ (k : ℝ) * (4 * (cap : ℝ) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
        _ = 4 * (n : ℝ) * (cap : ℝ) * (k : ℝ) := by ring
    have h3 : (k : ℝ) * ((L'.length : ℝ) * ((m : ℝ) + 1) + ((Nat.log 2 (k + 1) : ℝ) + 1)) ≤
        4 * (n : ℝ) * (cap : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 2) + 1) := by
      have ha : (L'.length : ℝ) * ((m : ℝ) + 1) ≤
          2 * (cap : ℝ) * (n : ℝ) * (Real.log ((k : ℝ) + 2) + 1) :=
        hLm.trans (le_mul_of_one_le_right (by positivity) hlog_pos)
      have hb : (Nat.log 2 (k + 1) : ℝ) + 1 ≤
          2 * (cap : ℝ) * (n : ℝ) * (Real.log ((k : ℝ) + 2) + 1) := by
        calc
          (Nat.log 2 (k + 1) : ℝ) + 1 ≤ 2 * (Real.log ((k : ℝ) + 2) + 1) := hlogK
          _ = 2 * 1 * (Real.log ((k : ℝ) + 2) + 1) := by ring
          _ ≤ 2 * ((cap : ℝ) * (n : ℝ)) * (Real.log ((k : ℝ) + 2) + 1) := by gcongr
          _ = 2 * (cap : ℝ) * (n : ℝ) * (Real.log ((k : ℝ) + 2) + 1) := by ring
      calc
        (k : ℝ) * ((L'.length : ℝ) * ((m : ℝ) + 1) + ((Nat.log 2 (k + 1) : ℝ) + 1))
            ≤ (k : ℝ) * (4 * (cap : ℝ) * (n : ℝ) * (Real.log ((k : ℝ) + 2) + 1)) :=
              mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        _ = 4 * (n : ℝ) * (cap : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 2) + 1) := by ring
    have h4 : (L'.length : ℝ) * ((Nat.log 2 (L'.length + 2) : ℝ) + 1) *
        ((Nat.log 2 (k + 1) : ℝ) + 1) ≤
        4 * (n : ℝ) * (cap : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 2) + 1) := by
      have ha : (L'.length : ℝ) * ((Nat.log 2 (L'.length + 2) : ℝ) + 1) ≤
          2 * (cap : ℝ) * (k : ℝ) := by
        calc
          (L'.length : ℝ) * ((Nat.log 2 (L'.length + 2) : ℝ) + 1)
              ≤ (2 * (cap : ℝ)) * (k : ℝ) :=
                mul_le_mul hL'R hlogL' (by positivity) (by positivity)
          _ = 2 * (cap : ℝ) * (k : ℝ) := by ring
      calc
        (L'.length : ℝ) * ((Nat.log 2 (L'.length + 2) : ℝ) + 1) *
            ((Nat.log 2 (k + 1) : ℝ) + 1)
            ≤ (2 * (cap : ℝ) * (k : ℝ)) * (2 * (Real.log ((k : ℝ) + 2) + 1)) :=
              mul_le_mul ha hlogK (by positivity) (by positivity)
        _ = 1 * (4 * (cap : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 2) + 1)) := by ring
        _ ≤ (n : ℝ) * (4 * (cap : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 2) + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 4 * (n : ℝ) * (cap : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 2) + 1) := by ring
    have h12 : (2 * (n : ℝ) * (cap : ℝ) * (k : ℝ)) + (4 * (n : ℝ) * (cap : ℝ) * (k : ℝ)) ≤
        6 * (n : ℝ) * (cap : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 2) + 1) := by
      calc
        (2 * (n : ℝ) * (cap : ℝ) * (k : ℝ)) + (4 * (n : ℝ) * (cap : ℝ) * (k : ℝ))
            = 6 * (n : ℝ) * (cap : ℝ) * (k : ℝ) := by ring
        _ ≤ 6 * (n : ℝ) * (cap : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 2) + 1) :=
              le_mul_of_one_le_right (by positivity) hlog_pos
    linarith [show (0 : ℝ) ≤ (n : ℝ) * (cap : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 2) + 1) by
      positivity]
  have hiter : ∀ (m : ℕ) (hm : m ≤ n),
      ((errorRectIterM T cap tie m hm).time : ℝ) ≤
        (m : ℝ) * (20 * (n : ℝ) * (cap : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 2) + 1)) := by
    intro m hm
    induction m with
    | zero => simp [errorRectIterM]
    | succ m ih =>
        have hm' : m ≤ n := Nat.le_of_succ_le hm
        have hlen := length_errorRectIterM_le T hcap1 tie m hm'
        have hs := hstep_time m hm (errorRectIterM T cap tie m hm').ret hlen
        have hih := ih hm'
        simp only [errorRectIterM, TimeM.time_bind, Nat.cast_add, Nat.cast_one]
        linarith
  have htotal := hiter n le_rfl
  have hlog_pos : (0 : ℝ) ≤ Real.log ((k : ℝ) + 2) + 1 := by
    have : (0 : ℝ) ≤ Real.log ((k : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  have hcap_k : (cap : ℝ) * (k : ℝ) ≤ 400008 * Real.log ((n : ℝ) / δ) / θ ^ 3 := by
    calc
      (cap : ℝ) * (k : ℝ) ≤ (2 / θ) * (200004 * Real.log ((n : ℝ) / δ) / θ ^ 2) :=
        mul_le_mul hcap_le hk_le (Nat.cast_nonneg _) (by positivity)
      _ = 400008 * Real.log ((n : ℝ) / δ) / θ ^ 3 := by ring
  change ((errorRectIterM T cap tie n le_rfl).time : ℝ) ≤ _
  calc
    ((errorRectIterM T cap tie n le_rfl).time : ℝ)
        ≤ (n : ℝ) * (20 * (n : ℝ) * (cap : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 2) + 1)) := htotal
    _ = 20 * (n : ℝ) ^ 2 * ((cap : ℝ) * (k : ℝ)) * (Real.log ((k : ℝ) + 2) + 1) := by ring
    _ ≤ 20 * (n : ℝ) ^ 2 * (400008 * Real.log ((n : ℝ) / δ) / θ ^ 3) *
          (Real.log ((k : ℝ) + 2) + 1) := by
        gcongr
    _ = 8000160 * ((n : ℝ) ^ 2 * Real.log ((n : ℝ) / δ) / θ ^ 3) *
          (Real.log ((k : ℝ) + 2) + 1) := by ring
    _ ≤ 12000000 * ((n : ℝ) ^ 2 * Real.log ((n : ℝ) / δ) / θ ^ 3) *
          (Real.log ((k : ℝ) + 2) + 1) := by
        have hbase : (0 : ℝ) ≤ ((n : ℝ) ^ 2 * Real.log ((n : ℝ) / δ) / θ ^ 3) *
            (Real.log ((k : ℝ) + 2) + 1) := by positivity
        nlinarith

/-- **Space complexity bound of Theorem 1 (`main.tex:161`)**:
`space = O(n log(n / δ) / θ²)`, with no extra logarithmic factors. -/
theorem errorRectPeakSpace_le {n : ℕ} (hn : 2 ≤ n) {θ δ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (errorRectPeakSpace n (Nat.floor (2 / θ)) (errorRectSampleCount n θ δ) : ℝ) ≤
      600012 * ((n : ℝ) * Real.log ((n : ℝ) / δ) / θ ^ 2) := by
  set k := errorRectSampleCount n θ δ
  set cap := Nat.floor (2 / θ)
  have hcap_le : (cap : ℝ) ≤ 2 / θ := Nat.floor_le (by positivity)
  have hk_le : (k : ℝ) ≤ 200004 * Real.log ((n : ℝ) / δ) / θ ^ 2 :=
    errorRectSampleCount_le n hθ0 hθ1 hδ0 hδ1
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_gt : (1 / 2 : ℝ) < Real.log ((n : ℝ) / δ) := by
    have hnd : (2 : ℝ) ≤ (n : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact lt_of_lt_of_le h2 (Real.log_le_log (by norm_num) hnd)
  have hk_ge : 100000 / θ ^ 2 ≤ (k : ℝ) := by
    have hnot : ¬(n ≤ 1) := by omega
    have hceil : 200000 * Real.log ((n : ℝ) / δ) / θ ^ 2 ≤ (k : ℝ) := by
      simp only [k, errorRectSampleCount, hnot, ite_false]
      exact Nat.le_ceil _
    have h1 : 100000 / θ ^ 2 ≤ 200000 * Real.log ((n : ℝ) / δ) / θ ^ 2 := by
      rw [div_le_div_iff_of_pos_right (by positivity)]
      linarith
    exact h1.trans hceil
  have h2cap_le_4 : 2 * (cap : ℝ) ≤ 4 / θ := by
    have : 2 * (2 / θ) = 4 / θ := by ring
    linarith
  have h2cap_le_k : 2 * (cap : ℝ) ≤ (k : ℝ) := by
    have h1 : 4 / θ ≤ 4 / θ ^ 2 := by
      rw [div_le_div_iff₀ hθ0 (by positivity)]
      nlinarith
    have h2 : 4 / θ ^ 2 ≤ 100000 / θ ^ 2 := by
      rw [div_le_div_iff_of_pos_right (by positivity)]
      norm_num
    linarith
  have hcnt_le_kn : 2 * (cap : ℝ) * ((Nat.log 2 (k + 1) : ℝ) + 1) ≤ (k : ℝ) * (n : ℝ) := by
    have hsq : ((Nat.log 2 (k + 1) : ℝ) + 1) ^ 2 ≤ 16 * ((k : ℝ) + 1) := by
      exact_mod_cast nat_log_two_succ_sq_le k
    have hcap_sq : (2 * (cap : ℝ)) ^ 2 ≤ 16 / θ ^ 2 := by
      have : (2 * (cap : ℝ)) ^ 2 ≤ (4 / θ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2cap_le_4 2
      linarith [show (4 / θ) ^ 2 = 16 / θ ^ 2 by ring]
    have hk1 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
      have : (1 : ℝ) ≤ 100000 / θ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      linarith
    have hprod_sq : (2 * (cap : ℝ) * ((Nat.log 2 (k + 1) : ℝ) + 1)) ^ 2 ≤ ((k : ℝ) * 2) ^ 2 := by
      calc
        (2 * (cap : ℝ) * ((Nat.log 2 (k + 1) : ℝ) + 1)) ^ 2
            = (2 * (cap : ℝ)) ^ 2 * ((Nat.log 2 (k + 1) : ℝ) + 1) ^ 2 := by ring
        _ ≤ (16 / θ ^ 2) * (16 * ((k : ℝ) + 1)) :=
              mul_le_mul hcap_sq hsq (by positivity) (by positivity)
        _ ≤ (16 / θ ^ 2) * (32 * (k : ℝ)) := by nlinarith [show (0 : ℝ) ≤ 16 / θ ^ 2 by positivity]
        _ = (512 / θ ^ 2) * (k : ℝ) := by ring
        _ ≤ (k : ℝ) * (k : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
              have : 512 / θ ^ 2 ≤ 100000 / θ ^ 2 := by
                rw [div_le_div_iff_of_pos_right (by positivity)]
                norm_num
              exact this.trans hk_ge
        _ ≤ ((k : ℝ) * 2) ^ 2 := by nlinarith
    have hle2k : 2 * (cap : ℝ) * ((Nat.log 2 (k + 1) : ℝ) + 1) ≤ (k : ℝ) * 2 := by
      nlinarith [show (0 : ℝ) ≤ 2 * (cap : ℝ) * ((Nat.log 2 (k + 1) : ℝ) + 1) by positivity,
        show (0 : ℝ) ≤ (k : ℝ) * 2 by positivity]
    exact hle2k.trans (mul_le_mul_of_nonneg_left hn2 (Nat.cast_nonneg _))
  unfold errorRectPeakSpace
  push_cast
  have h3kn : (k : ℝ) * (n : ℝ) + 2 * (cap : ℝ) * (n : ℝ) +
      2 * (cap : ℝ) * ((Nat.log 2 (k + 1) : ℝ) + 1) ≤ 3 * (k : ℝ) * (n : ℝ) := by
    nlinarith
  calc
    _ ≤ 3 * (k : ℝ) * (n : ℝ) := h3kn
    _ ≤ 3 * (200004 * Real.log ((n : ℝ) / δ) / θ ^ 2) * (n : ℝ) := by gcongr
    _ = 600012 * ((n : ℝ) * Real.log ((n : ℝ) / δ) / θ ^ 2) := by ring

/-! ### Coupling, marginal, and subset-counting lemmas for Theorem 1 -/

/-- Independent coupling of `k` noisy samples from `bitFlipNoiseDist p₀ η` as `S + E`, where
`S ~ iid p₀ k` and `E ~ iid (bitFlipVec n η) k` are independent. -/
theorem iid_bitFlipNoiseDist_eq_bind {n k : ℕ} (p₀ : PMF (BitString n)) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Probability.PMF.iid (bitFlipNoiseDist p₀ η hη0 hη1) k =
      (Probability.PMF.iid p₀ k).bind fun S =>
        (Probability.PMF.iid (bitFlipVec n η hη0 hη1) k).map fun E j => S j + E j := by
  have hnoise_eq : bitFlipNoiseDist p₀ η hη0 hη1 =
      p₀.bind fun s' => (bitFlipVec n η hη0 hη1).map fun e => s' + e := by
    classical
    ext s
    refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
    rw [bitFlipNoiseDist_apply_toReal, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun s' _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype]
    have huniq :
        (∑ e : BitString n,
          @ite ℝ≥0∞ (s = s' + e) (Classical.propDecidable _) (bitFlipVec n η hη0 hη1 e) 0) =
        bitFlipVec n η hη0 hη1 (s + s') := by
      rw [Finset.sum_eq_single (s + s')]
      · have hadd : s = s' + (s + s') := by
          funext i; simp only [Pi.add_apply, Bool.add_eq_xor]; cases s i <;> cases s' i <;> decide
        split_ifs
        rfl
      · intro e _ he
        have hne : s ≠ s' + e := by
          intro h
          apply he
          funext i
          have hi := congrFun h i
          simp only [Pi.add_apply, Bool.add_eq_xor] at hi ⊢
          rw [hi]; cases s' i <;> cases e i <;> decide
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [huniq, bitFlipVec_apply_toReal, ← hammingDist_add_eq_hammingWeight]
    ring
  rw [hnoise_eq, Probability.PMF.iid_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun S _ => ?_
  rw [← Probability.PMF.piFin_const]
  ext T
  simp only [Probability.PMF.pi_apply]
  rw [PMF.map_apply, tsum_fintype]
  have h1 : ∀ e : Fin k → BitString n,
      (T = fun j => S j + e j) ↔ (e = fun j => S j + T j) := by
    intro e
    constructor
    · intro h
      funext j
      have hj := congrFun h j
      rw [hj]
      funext i
      simp only [Pi.add_apply, Bool.add_eq_xor]
      cases S j i <;> cases e j i <;> decide
    · intro h
      funext j
      have hj := congrFun h j
      rw [hj]
      funext i
      simp only [Pi.add_apply, Bool.add_eq_xor]
      cases S j i <;> cases T j i <;> decide
  have hmap_single : ∀ j : Fin k,
      (bitFlipVec n η hη0 hη1).map (fun e => S j + e) (T j) =
        bitFlipVec n η hη0 hη1 (S j + T j) := by
    intro j
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (S j + T j)]
    · have hadd : T j = S j + (S j + T j) := by
        funext i; simp only [Pi.add_apply, Bool.add_eq_xor]; cases S j i <;> cases T j i <;> decide
      split_ifs
      rfl
    · intro e _ he
      have hne : T j ≠ S j + e := by
        intro h
        apply he
        funext i
        have hi := congrFun h i
        simp only [Pi.add_apply, Bool.add_eq_xor] at hi ⊢
        rw [hi]; cases S j i <;> cases e i <;> decide
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hmap_single]
  rw [Finset.sum_eq_single (fun j => S j + T j)]
  · have hT : T = fun j => S j + (S j + T j) := (h1 (fun j => S j + T j)).mpr rfl
    split_ifs with hc
    · rw [Probability.PMF.piFin_apply]
    · exact absurd hT hc
  · intro e _ he
    have hne : T ≠ fun j => S j + e j := mt (h1 e).mp he
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Marginal of a product `PMF.pi p` on a deterministic subset `J : Finset ι` of coordinates. -/
theorem pi_map_restrict_finset {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Finite (α i)] (p : ∀ i, PMF (α i)) (J : Finset ι) :
    (Probability.PMF.pi p).map (fun ω (j : J) => ω j.1) =
      Probability.PMF.pi (fun j : J => p j.1) := by
  classical
  let _ : ∀ i, Fintype (α i) := fun i => Fintype.ofFinite (α i)
  ext v
  rw [PMF.map_apply, tsum_fintype, Probability.PMF.pi_apply]
  let Jc : Finset ι := Jᶜ
  let equivDom : (∀ i : ι, α i) ≃ ((∀ j : J, α j.1) × (∀ j : Jc, α j.1)) :=
    { toFun := fun ω => (fun j => ω j.1, fun j => ω j.1)
      invFun := fun q i => if h : i ∈ J then q.1 ⟨i, h⟩ else q.2 ⟨i, Finset.mem_compl.mpr h⟩
      left_inv := fun ω => by funext i; by_cases h : i ∈ J <;> simp [h]
      right_inv := fun ⟨a, b⟩ => Prod.ext
        (funext fun ⟨i, hi⟩ => by simp [hi])
        (funext fun ⟨i, hi⟩ => by
          have hnot : i ∉ J := Finset.mem_compl.mp hi
          simp [hnot]) }
  have hsplit : ∀ ω : ∀ i : ι, α i,
      Probability.PMF.pi p ω =
        (∏ j : J, p j.1 (ω j.1)) * (∏ j : Jc, p j.1 (ω j.1)) := by
    intro ω
    rw [Probability.PMF.pi_apply, ← Finset.prod_mul_prod_compl J (fun i => p i (ω i)),
      ← Finset.prod_coe_sort J]
    congr 1
    exact (Finset.prod_coe_sort Jc (fun i => p i (ω i))).symm
  have hsum_eq := Fintype.sum_equiv equivDom
    (fun ω => if v = fun j : J => ω j.1 then Probability.PMF.pi p ω else 0)
    (fun q => if v = q.1 then (∏ j : J, p j.1 (q.1 j)) * (∏ j : Jc, p j.1 (q.2 j)) else 0)
    (fun ω => by
      have h1 : (equivDom ω).1 = fun j : J => ω j.1 := rfl
      have h2 : (equivDom ω).2 = fun j : Jc => ω j.1 := rfl
      rw [h1, h2, hsplit ω])
  have hcongr :
      (∑ ω : ∀ i : ι, α i,
        @ite ℝ≥0∞ (v = fun j : J => ω j.1) (Classical.propDecidable _)
          (Probability.PMF.pi p ω) 0) =
      ∑ q : (∀ j : J, α j.1) × (∀ j : Jc, α j.1),
        if v = q.1 then (∏ j : J, p j.1 (q.1 j)) * (∏ j : Jc, p j.1 (q.2 j)) else 0 := by
    refine (Finset.sum_congr rfl fun ω _ => ?_).trans hsum_eq
    split_ifs <;> rfl
  rw [hcongr, Fintype.sum_prod_type, Finset.sum_eq_single v]
  · simp only [ite_true, ← Finset.mul_sum]
    have hsum_c : (∑ y : ∀ j : Jc, α j.1, ∏ j : Jc, p j.1 (y j)) = 1 := by
      rw [← Fintype.prod_sum (fun (j : Jc) (a : α j.1) => p j.1 a)]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [← tsum_fintype (L := SummationFilter.unconditional _)]
      exact (p j.1).tsum_coe
    rw [hsum_c, mul_one]
  · intro x _ hxv
    have hne : v ≠ x := hxv.symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ v) h

/-- Event probability under a mapped `PMF` equals the preimage event probability. -/
theorem toOuterMeasure_map_apply_toReal {α β : Type*} (p : PMF α) (f : α → β) (s : Set β) :
    ((p.map f).toOuterMeasure s).toReal = (p.toOuterMeasure (f ⁻¹' s)).toReal := by
  rw [PMF.toOuterMeasure_map_apply]

/-- Elementary union bound over a finset of events in real-valued probabilities. -/
theorem toOuterMeasure_biUnion_finset_toReal_le {α ι : Type*} (p : PMF α) (S : Finset ι)
    (E : ι → Set α) :
    (p.toOuterMeasure (⋃ i ∈ S, E i)).toReal ≤ ∑ i ∈ S, (p.toOuterMeasure (E i)).toReal := by
  have hle : p.toOuterMeasure (⋃ i ∈ S, E i) ≤ ∑ i ∈ S, p.toOuterMeasure (E i) :=
    MeasureTheory.measure_biUnion_finset_le S E
  have hfin : ∑ i ∈ S, p.toOuterMeasure (E i) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => Probability.PMF.toOuterMeasure_ne_top p (E i)
  calc
    (p.toOuterMeasure (⋃ i ∈ S, E i)).toReal
        ≤ (∑ i ∈ S, p.toOuterMeasure (E i)).toReal := ENNReal.toReal_mono hfin hle
    _ = ∑ i ∈ S, (p.toOuterMeasure (E i)).toReal :=
        ENNReal.toReal_sum fun i _ => Probability.PMF.toOuterMeasure_ne_top p (E i)

/-- The number of subsets of `U` of cardinality at most `M` is at most `(U.card + 1) ^ M`. -/
theorem card_powerset_le_card_le {α : Type*} (U : Finset α) (M : ℕ) :
    (U.powerset.filter fun A => A.card ≤ M).card ≤ (U.card + 1) ^ M := by
  classical
  let decode : (Fin M → Option U) → Finset α :=
    fun f => (Finset.univ.image f).biUnion fun o =>
      match o with
      | none => ∅
      | some x => {x.1}
  have hsurj : (U.powerset.filter fun A => A.card ≤ M) ⊆ Finset.univ.image decode := by
    intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    rcases hA with ⟨hAU, hAcard⟩
    let xs := A.toList
    have hxlen : xs.length ≤ M := by rwa [Finset.length_toList]
    let f : Fin M → Option U := fun j =>
      if h : j.1 < xs.length then
        some ⟨xs.get ⟨j.1, h⟩, hAU (Finset.mem_toList.mp (List.get_mem xs ⟨j.1, h⟩))⟩
      else none
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
    ext a
    simp only [decode, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨o, ⟨j, rfl⟩, ha⟩
      dsimp only [f] at ha
      split_ifs at ha with hj
      · rw [Finset.mem_singleton] at ha
        rw [ha]
        exact Finset.mem_toList.mp (List.get_mem xs ⟨j.1, hj⟩)
      · exact absurd ha (Finset.notMem_empty a)
    · intro ha
      have ha' : a ∈ xs := Finset.mem_toList.mpr ha
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp ha'
      refine ⟨some ⟨a, hAU ha⟩, ⟨⟨idx.1, lt_of_lt_of_le idx.2 hxlen⟩, ?_⟩,
        Finset.mem_singleton_self a⟩
      simp only [f, idx.2, dite_true]
      congr 1
      exact Subtype.ext hidx
  calc
    (U.powerset.filter fun A => A.card ≤ M).card
        ≤ (Finset.univ.image decode).card := Finset.card_le_card hsurj
    _ ≤ (Finset.univ : Finset (Fin M → Option U)).card := Finset.card_image_le
    _ = (U.card + 1) ^ M := by
        simp [Fintype.card_option, Fintype.card_coe]

/-- The number of length-`m` bitstrings of Hamming weight `d` is `m.choose d`. -/
theorem card_filter_hammingWeight_eq (m d : ℕ) :
    (Finset.univ.filter fun u : BitString m => hammingWeight u = d).card = m.choose d := by
  have hbij :
      (Finset.univ.filter fun u : BitString m => hammingWeight u = d).card =
        (Finset.powersetCard d (Finset.univ : Finset (Fin m))).card := by
    refine Finset.card_bij (fun u _ => supportFinset u) ?_ ?_ ?_
    · intro u hu
      have hd : hammingWeight u = d := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_powersetCard, card_supportFinset_eq_hammingWeight]
      exact ⟨Finset.subset_univ _, hd⟩
    · intro u _ v _ huv
      funext i
      have hi : i ∈ supportFinset u ↔ i ∈ supportFinset v := by rw [huv]
      simp only [mem_supportFinset] at hi
      exact Bool.eq_iff_iff.mpr hi
    · intro S hS
      have hsupp : supportFinset (ofFinset S) = S := by
        ext i
        simp [mem_supportFinset, ofFinset_apply]
      refine ⟨ofFinset S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hsupp⟩
      rw [← card_supportFinset_eq_hammingWeight, hsupp]
      exact (Finset.mem_powersetCard.mp hS).2
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end Papers.arxiv_2411_09210
