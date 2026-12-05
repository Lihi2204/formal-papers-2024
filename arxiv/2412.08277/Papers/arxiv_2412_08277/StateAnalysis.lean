module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengchuan Chen, Yi Qu, Nikolaos Pappas,
   Chaowei Tang, Min Wang, Tony Q. S. Quek, "Analysis of Age of Information for A Discrete-Time
   hybrid Dual-Queue System", arXiv:2412.08277 (v1), https://arxiv.org/abs/2412.08277. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2412_08277.Combinatorics
public import Papers.arxiv_2412_08277.SystemModel

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Period State Classification and Conditional AoI/PAoI Expectations for `Geo-D`

Formalizes the six-regime state classification, pathwise staircase AoI decomposition, and per-state
conditional expectations of AoI area `Q`, valid update count `V`, and peak AoI sum `A` in Section
3.1–3.2 and Table II of Chen et al. (`arXiv:2412.08277v1`), under standard Lean axioms.

## Main declarations

* `blockArea`, `blockValidCount`, `blockPeakSum`: single-period AoI area `Q`, valid count `V`, and
  peak sum `A`, bridged via `geoDAoI_period_sum_eq_blockArea`,
  `geoDIsValid_period_sum_eq_blockValidCount`, and `geoDPeak_period_sum_eq_blockPeakSum`.
* `geoDState_twoPeriodSeq_T_of_zero`, `geoDState_twoPeriodSeq_T_of_pos`, `blockValidCount_*`,
  `blockPeakSum_*`, `blockArea_*`: period-boundary state and pathwise `V`, `A`, `Q` across all six
  `(k, n)` regimes (`(0, 0)`, `(0, 1)`, `(0, n)`, `(k, 0)`, `(k, 1)`, `(k, n)`).
* `stateEvent`, `stateCondExp`, `setIntegral_stateEvent_comp`,
  `integral_prod_blockMeasure_eq_sum_stateEvent`, `setIntegral_block*`, `stateCondExp_block*`,
  `compSimplex_avg_trapezoid`: set integrals (`p ∈ [0, 1]`), conditional expectations (`0 < p < 1`)
  for all `18` cells of Table II, trapezoid expectation, and `T = 3` discrepancy counterexamples.

## Source correspondence

* Section III-A: `stateEvent`, `blockValidCount_*`.
* Section III-B (`\label{calculation}`, `\eqref{EAkn}`–`\eqref{PAoI}`, Theorem 1 `\label{Pro1}`,
  Table II `\label{tablepaoi}`): `blockArea`, `blockPeakSum`, `stateCondExp`,
  `stateCondExp_blockArea_*`, `stateCondExp_blockValidCount_*`, `stateCondExp_blockPeakSum_*`,
  `compSimplex_avg_trapezoid`.

## Formalization Notes

* **State `(k, 1)` (`1 ≤ k ≤ T`, Section III-A & Table II `\label{tablepaoi}`)**: When `Y_{k+1} = 0`
  and `X_1 < T`, Sensor A's period-1 update shares timestamp `T` with Sensor B's packet, giving
  `V = 1` instead of `2`; thus `E[V | (k, 1)] = 2 - 1/T - k(T - 1)/T^2` (`13/9 ≠ 5/3` at
  `T = 3, k = 1`) and `E[A | (k, 1)] = 7 ≠ 8` at `T = 3, k = 1`.
* **Trapezoid `E[Q_i]` (`3 ≤ i ≤ n`) & Eq. `\eqref{Q0N}`**: `compSimplex_avg_trapezoid` has factor
  `2` (`2 ≠ 1` at `T = 3, n = 3`); exact Table II `41/3` differs from prose `\eqref{Q0N}` `83/6`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2412_08277

/-! ### 1. Period-1 Block Observables and Pathwise Coupling Bridges -/

/-- Total AoI waveform area `Q` over one `T`-slot period for consecutive blocks `bPrev`, `bCur`. -/
def blockArea (T : ℕ) (bPrev bCur : Fin T → Bool) : ℝ :=
  ∑ s : Fin T, ((blockTrajectory T bPrev bCur s).1 : ℝ)

theorem blockArea_def (T : ℕ) (bPrev bCur : Fin T → Bool) :
    blockArea T bPrev bCur = ∑ s : Fin T, ((blockTrajectory T bPrev bCur s).1 : ℝ) := by rfl

/-- Number of valid updates `V` over one `T`-slot period for consecutive blocks `bPrev`, `bCur`. -/
def blockValidCount (T : ℕ) (bPrev bCur : Fin T → Bool) : ℝ :=
  ∑ s : Fin T, if (blockTrajectory T bPrev bCur s).2 then 1 else 0

theorem blockValidCount_def (T : ℕ) (bPrev bCur : Fin T → Bool) :
    blockValidCount T bPrev bCur =
      ∑ s : Fin T, if (blockTrajectory T bPrev bCur s).2 then 1 else 0 := by rfl

/-- Sum of peak AoI values `A` over one `T`-slot period for consecutive blocks `bPrev`, `bCur`. -/
def blockPeakSum (T : ℕ) (bPrev bCur : Fin T → Bool) : ℝ :=
  ∑ s : Fin T,
    if (blockTrajectory T bPrev bCur s).2 then ((blockTrajectory T bPrev bCur s).1 : ℝ) else 0

theorem blockPeakSum_def (T : ℕ) (bPrev bCur : Fin T → Bool) :
    blockPeakSum T bPrev bCur = ∑ s : Fin T,
      if (blockTrajectory T bPrev bCur s).2 then ((blockTrajectory T bPrev bCur s).1 : ℝ)
      else 0 := by rfl

/-- Period-`m` AoI sum (`m ≥ 1`) equals `blockArea` on `periodBlock (m - 1)` and `periodBlock m`. -/
theorem geoDAoI_period_sum_eq_blockArea {T : ℕ} (hT : 0 < T) (finishA : ℕ → Bool)
    {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∑ s : Fin T, (geoDAoI T finishA st₀ (m * T + s.1) : ℝ) =
      blockArea T (periodBlock T finishA (m - 1)) (periodBlock T finishA m) := by
  rw [blockArea_def]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [geoDAoI_period_coupling hT finishA h1 h2 hm s]

/-- Period-`m` valid update count (`m ≥ 1`) equals `blockValidCount` on consecutive blocks. -/
theorem geoDIsValid_period_sum_eq_blockValidCount {T : ℕ} (hT : 0 < T) (finishA : ℕ → Bool)
    {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∑ s : Fin T, (if geoDIsValid T finishA st₀ (m * T + s.1) then (1 : ℝ) else 0) =
      blockValidCount T (periodBlock T finishA (m - 1)) (periodBlock T finishA m) := by
  rw [blockValidCount_def]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [geoDIsValid_period_coupling hT finishA h1 h2 hm s]

/-- Period-`m` peak AoI sum (`m ≥ 1`) equals `blockPeakSum` on consecutive blocks. -/
theorem geoDPeak_period_sum_eq_blockPeakSum {T : ℕ} (hT : 0 < T) (finishA : ℕ → Bool)
    {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∑ s : Fin T, (geoDPeak T finishA st₀ (m * T + s.1) : ℝ) =
      blockPeakSum T (periodBlock T finishA (m - 1)) (periodBlock T finishA m) := by
  rw [blockPeakSum_def]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [geoDPeak_def, geoDIsValid_period_coupling hT finishA h1 h2 hm s,
    geoDAoI_period_coupling hT finishA h1 h2 hm s]
  cases (blockTrajectory T (periodBlock T finishA (m - 1)) (periodBlock T finishA m) s).2 <;> simp

/-! ### 2. Unified Pathwise Trajectory Decomposition -/

private def blockSeq {T : ℕ} (b : Fin T → Bool) (k : ℕ) : Bool :=
  if hk : k < T then b ⟨k, hk⟩ else false
@[reducible] private def blockComp {n T : ℕ} (hnT : n ≤ T) (bVec : Fin T → Bool)
    (hb : blockCount bVec = n) : Fin n → ℕ := (blockEquivComp n T hnT ⟨bVec, hb⟩).1
private lemma blockComp_mem {n T : ℕ} (hnT : n ≤ T) (bVec : Fin T → Bool)
    (hb : blockCount bVec = n) : blockComp hnT bVec hb ∈ compSimplex n T :=
  (blockEquivComp n T hnT ⟨bVec, hb⟩).2
private lemma geoDState_twoPeriodSeq_period0 {T : ℕ} (bPrev bCur : Fin T → Bool) {k : ℕ}
    (hk : k ≤ T) :
    geoDState T (twoPeriodSeq T bPrev bCur) (0, 0) k = geoDState T (blockSeq bPrev) (0, 0) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < T := Nat.lt_of_succ_le hk
    rw [geoDState_succ, geoDState_succ, ih hlt.le, twoPeriodSeq_fst bPrev bCur hlt]
    simp only [blockSeq, dite_eq_left hlt]
private lemma geoDStep_add_T (T k : ℕ) (st : ℤ × ℤ) (b : Bool) :
    geoDStep T (T + k) (st.1 + T, st.2 + T) b =
      ((geoDStep T k st b).1 + T, (geoDStep T k st b).2 + T) := by
  have hmod : (T + k + 1) % T = (k + 1) % T := by rw [add_assoc, Nat.add_mod_left]
  simp only [geoDStep_def, hmod]; cases b <;> split_ifs <;> ext <;> simp <;> omega
private lemma geoDState_twoPeriodSeq_period1 {T : ℕ} (bPrev bCur : Fin T → Bool) {k : ℕ}
    (hk : k ≤ T) :
    let stT := geoDState T (twoPeriodSeq T bPrev bCur) (0, 0) T
    geoDState T (twoPeriodSeq T bPrev bCur) (0, 0) (T + k) =
      ((geoDState T (blockSeq bCur) (stT.1 - T, stT.2 - T) k).1 + T,
        (geoDState T (blockSeq bCur) (stT.1 - T, stT.2 - T) k).2 + T) := by
  dsimp only; induction k with
  | zero => ext <;> simp
  | succ k ih =>
    have hlt : k < T := Nat.lt_of_succ_le hk
    have hseq : twoPeriodSeq T bPrev bCur (T + k) = blockSeq bCur k := by
      simpa [blockSeq, dite_eq_left hlt] using twoPeriodSeq_snd bPrev bCur ⟨k, hlt⟩
    rw [← add_assoc, geoDState_succ, ih hlt.le, hseq, geoDStep_add_T, geoDState_succ]
private lemma blockTrajectory_eq_blockSeq {T : ℕ} (bPrev bCur : Fin T → Bool) {a b : ℕ}
    (hst : geoDState T (twoPeriodSeq T bPrev bCur) (0, 0) T = ((T : ℤ) - a, (T : ℤ) - b))
    (s : Fin T) :
    blockTrajectory T bPrev bCur s = (geoDAoI T (blockSeq bCur) (-(a : ℤ), -(b : ℤ)) s.1,
      geoDIsValid T (blockSeq bCur) (-(a : ℤ), -(b : ℤ)) s.1) := by
  have h0 := geoDState_twoPeriodSeq_period1 bPrev bCur s.2.le
  have h1 := geoDState_twoPeriodSeq_period1 bPrev bCur (k := s.1 + 1) s.2
  dsimp only at h0 h1; rw [hst] at h0 h1; simp only [sub_sub_cancel_left] at h0 h1
  ext
  · rw [blockTrajectory_def, geoDAoI_def, geoDAoI_def, h0]; push_cast; ring
  · rw [blockTrajectory_def, geoDIsValid_def, geoDIsValid_def, h0, add_assoc, h1]
    simp only [add_lt_add_iff_right]
private def prefSum {n : ℕ} (x : Fin n → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), x i
private lemma prefSum_zero {n : ℕ} (x : Fin n → ℕ) : prefSum x 0 = 0 := by simp [prefSum]
private lemma prefSum_succ {n : ℕ} (x : Fin n → ℕ) {m : ℕ} (hm : m < n) :
    prefSum x (m + 1) = prefSum x m + x ⟨m, hm⟩ := by
  have hset : Finset.univ.filter (fun i : Fin n ↦ i.1 < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin n ↦ i.1 < m)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [prefSum, prefSum, hset, Finset.sum_insert (by simp), add_comm]
private lemma prefSum_self {n : ℕ} (x : Fin n → ℕ) : prefSum x n = ∑ i : Fin n, x i := by
  rw [prefSum, show Finset.univ.filter (fun i : Fin n ↦ i.1 < n) = Finset.univ by ext i; simp]
private lemma prefSum_eq_sum_Iic {n : ℕ} (x : Fin n → ℕ) (i : Fin n) :
    prefSum x (i.1 + 1) = ∑ j ∈ Finset.Iic i, x j := by
  rw [prefSum, show Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1 + 1) = Finset.Iic i by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
    omega]
private lemma prefSum_mono {n : ℕ} (x : Fin n → ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    prefSum x m₁ ≤ prefSum x m₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 h⟩) fun _ _ _ ↦ Nat.zero_le _
private lemma prefSum_strictMono {n T : ℕ} {x : Fin n → ℕ} (hx : x ∈ compSimplex n T)
    {m : ℕ} (hm : m < n) : prefSum x m < prefSum x (m + 1) := by
  have h1 : 1 ≤ x ⟨m, hm⟩ := (mem_compSimplex.mp hx).1 ⟨m, hm⟩; rw [prefSum_succ x hm]; omega
private lemma prefSum_strictMono_le {n T : ℕ} {x : Fin n → ℕ} (hx : x ∈ compSimplex n T)
    {m₁ m₂ : ℕ} (h12 : m₁ < m₂) (hm₂ : m₂ ≤ n) : prefSum x m₁ < prefSum x m₂ :=
  lt_of_lt_of_le (prefSum_strictMono hx (lt_of_lt_of_le h12 hm₂)) (prefSum_mono x h12)
private lemma prefSum_le_T {n T : ℕ} {x : Fin n → ℕ} (hx : x ∈ compSimplex n T) (m : ℕ) :
    prefSum x m ≤ T :=
  le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _) (mem_compSimplex.mp hx).2
private lemma compToBlockFun_apply {n T : ℕ} (x : Fin n → ℕ) (hx : x ∈ compSimplex n T)
    (t : Fin T) : compToBlockFun x hx t = decide (t ∈ Finset.univ.image (compSlot x hx)) := rfl
private lemma compSlot_val {n T : ℕ} (x : Fin n → ℕ) (hx : x ∈ compSimplex n T) (i : Fin n) :
    (compSlot x hx i).1 = (∑ j ∈ Finset.Iic i, x j) - 1 := rfl
private lemma blockEquivComp_symm_val {n T : ℕ} (hn : n ≤ T) (x : compSimplex n T) :
    ((blockEquivComp n T hn).symm x).1 = compToBlockFun x.1 x.2 := rfl
private lemma blockSeq_eq_true_iff {n T : ℕ} (hnT : n ≤ T) {bVec : Fin T → Bool}
    (hb : blockCount bVec = n) {k : ℕ} (hk : k < T) :
    blockSeq bVec k = true ↔ ∃ i : Fin n, prefSum (blockComp hnT bVec hb) (i.1 + 1) - 1 = k := by
  let xSub := blockEquivComp n T hnT ⟨bVec, hb⟩
  have hbAt : bVec ⟨k, hk⟩ = compToBlockFun xSub.1 xSub.2 ⟨k, hk⟩ :=
    congrFun ((congrArg Subtype.val
      ((blockEquivComp n T hnT).symm_apply_apply ⟨bVec, hb⟩)).symm.trans
      (blockEquivComp_symm_val hnT xSub)) ⟨k, hk⟩
  simp only [blockSeq, dite_eq_left hk]; rw [hbAt, compToBlockFun_apply, decide_eq_true_eq]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, compSlot_val]
  exact exists_congr fun i ↦ by rw [← prefSum_eq_sum_Iic]
private lemma blockSeq_interior_eq_false {n T : ℕ} (hnT : n ≤ T) {bVec : Fin T → Bool}
    (hb : blockCount bVec = n) (m : Fin n) {k : ℕ} (hlo : prefSum (blockComp hnT bVec hb) m.1 ≤ k)
    (hhi : k + 1 < prefSum (blockComp hnT bVec hb) (m.1 + 1)) : blockSeq bVec k = false := by
  have hx := blockComp_mem hnT bVec hb
  have hk : k < T := lt_of_lt_of_le (by omega) (prefSum_le_T hx (m.1 + 1))
  rw [Bool.eq_false_iff]; intro htrue; rcases (blockSeq_eq_true_iff hnT hb hk).mp htrue with ⟨i, hi⟩
  have hpos := prefSum_strictMono hx i.2
  rcases lt_trichotomy i.1 m.1 with hlt | heq | hgt
  · have hle := prefSum_mono (blockComp hnT bVec hb) (by omega : i.1 + 1 ≤ m.1); omega
  · rw [heq] at hi; omega
  · have hlt' := prefSum_strictMono_le hx (by omega : m.1 + 1 < i.1 + 1) (by omega); omega
private lemma blockSeq_boundary_eq_true {n T : ℕ} (hnT : n ≤ T) {bVec : Fin T → Bool}
    (hb : blockCount bVec = n) (m : Fin n) {k : ℕ}
    (hk_eq : k + 1 = prefSum (blockComp hnT bVec hb) (m.1 + 1)) : blockSeq bVec k = true :=
  (blockSeq_eq_true_iff hnT hb
    (lt_of_lt_of_le (by omega) (prefSum_le_T (blockComp_mem hnT bVec hb) (m.1 + 1)))).mpr
    ⟨m, by omega⟩
private lemma blockSeq_rem_eq_false {n T : ℕ} (hnT : n ≤ T) {bVec : Fin T → Bool}
    (hb : blockCount bVec = n) {k : ℕ}
    (hlo : prefSum (blockComp hnT bVec hb) n ≤ k) : blockSeq bVec k = false := by
  by_cases hk : k < T
  · have hx := blockComp_mem hnT bVec hb; rw [Bool.eq_false_iff]; intro htrue
    rcases (blockSeq_eq_true_iff hnT hb hk).mp htrue with ⟨i, hi⟩
    have hpos := prefSum_strictMono hx i.2
    have hle := prefSum_mono (blockComp hnT bVec hb) (by omega : i.1 + 1 ≤ n); omega
  · simp [blockSeq, dite_eq_right hk]
private def tsSeq (a b : ℕ) {n : ℕ} (x : Fin n → ℕ) : ℕ → ℤ
  | 0 => -(a : ℤ) | 1 => -(b : ℤ) | m + 2 => (prefSum x (m + 1) : ℤ)
private lemma tsSeq_mono {a b n : ℕ} (hba : b ≤ a) (x : Fin n → ℕ) (m : ℕ) :
    tsSeq a b x m ≤ tsSeq a b x (m + 1) := by
  match m with
  | 0 | 1 => dsimp only [tsSeq]; omega
  | m + 2 => exact Int.ofNat_le.mpr (prefSum_mono x (Nat.le_succ (m + 1)))
private lemma geoDState_const_of_false {T : ℕ} {f : ℕ → Bool} (st₀ : ℤ × ℤ) {L R : ℕ}
    (hLR : L ≤ R) (hR : R < T) (hf : ∀ t, L ≤ t → t < R → f t = false) :
    geoDState T f st₀ R = geoDState T f st₀ L := by
  obtain ⟨d, rfl⟩ : ∃ d, R = L + d := ⟨R - L, (Nat.add_sub_cancel' hLR).symm⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have hmod : (L + d + 1) % T ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [← add_assoc, geoDState_succ, hf (L + d) (by omega) (by omega), geoDStep_def]
    simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right hmod]
    exact ih (Nat.le_add_right L d) (by omega) fun t ht1 ht2 ↦ hf t ht1 (by omega)
private lemma geoDState_at_prefSum {n T a b : ℕ} (hnT : n ≤ T) (hba : b ≤ a)
    {bVec : Fin T → Bool} (hb : blockCount bVec = n) {m : ℕ} (hm : m ≤ n)
    (hmT : prefSum (blockComp hnT bVec hb) m < T) :
    geoDState T (blockSeq bVec) (-(a : ℤ), -(b : ℤ)) (prefSum (blockComp hnT bVec hb) m) =
      (tsSeq a b (blockComp hnT bVec hb) m, tsSeq a b (blockComp hnT bVec hb) (m + 1)) := by
  induction m with
  | zero => rw [prefSum_zero, geoDState_zero]; rfl
  | succ m ih =>
    have hmn : m < n := Nat.lt_of_succ_le hm
    have hlt := prefSum_strictMono (blockComp_mem hnT bVec hb) hmn
    let r := prefSum (blockComp hnT bVec hb) (m + 1) - 1
    have hr1 : r + 1 = prefSum (blockComp hnT bVec hb) (m + 1) := by omega
    have hconst : geoDState T (blockSeq bVec) (-(a : ℤ), -(b : ℤ)) r =
        geoDState T (blockSeq bVec) (-(a : ℤ), -(b : ℤ)) (prefSum (blockComp hnT bVec hb) m) :=
      geoDState_const_of_false _ (by omega) (by omega) fun t ht1 ht2 ↦
        blockSeq_interior_eq_false hnT hb ⟨m, hmn⟩ ht1 (by dsimp only; omega)
    have hmod : (r + 1) % T ≠ 0 := by rw [hr1, Nat.mod_eq_of_lt hmT]; omega
    have htrue := blockSeq_boundary_eq_true hnT hb ⟨m, hmn⟩ (by dsimp only; exact hr1)
    rw [← hr1, geoDState_succ, hconst, ih hmn.le (lt_trans hlt hmT), htrue, geoDStep_def]
    simp only [↓reduceIte, ite_eq_right hmod,
      max_eq_right (tsSeq_mono hba (blockComp hnT bVec hb) m)]
    ext; · rfl
    · dsimp only [tsSeq]; exact_mod_cast hr1
private lemma geoDState_on_interval {n T a b : ℕ} (hnT : n ≤ T) (hba : b ≤ a)
    {bVec : Fin T → Bool} (hb : blockCount bVec = n) (m : Fin n) {k : ℕ}
    (hlo : prefSum (blockComp hnT bVec hb) m.1 ≤ k)
    (hhi : k < prefSum (blockComp hnT bVec hb) (m.1 + 1)) :
    geoDState T (blockSeq bVec) (-(a : ℤ), -(b : ℤ)) k =
      (tsSeq a b (blockComp hnT bVec hb) m.1, tsSeq a b (blockComp hnT bVec hb) (m.1 + 1)) := by
  have hkT : k < T := lt_of_lt_of_le hhi (prefSum_le_T (blockComp_mem hnT bVec hb) (m.1 + 1))
  rw [geoDState_const_of_false _ hlo hkT fun t ht1 ht2 ↦
    blockSeq_interior_eq_false hnT hb m ht1 (lt_of_lt_of_le (Nat.succ_lt_succ ht2) hhi)]
  exact geoDState_at_prefSum hnT hba hb m.2.le (lt_of_le_of_lt hlo hkT)
private lemma geoDState_on_rem {n T a b : ℕ} (hnT : n ≤ T) (hba : b ≤ a)
    {bVec : Fin T → Bool} (hb : blockCount bVec = n) {k : ℕ}
    (hlo : prefSum (blockComp hnT bVec hb) n ≤ k) (hkT : k < T) :
    geoDState T (blockSeq bVec) (-(a : ℤ), -(b : ℤ)) k =
      (tsSeq a b (blockComp hnT bVec hb) n, tsSeq a b (blockComp hnT bVec hb) (n + 1)) := by
  rw [geoDState_const_of_false _ hlo hkT fun t ht1 _ ↦ blockSeq_rem_eq_false hnT hb ht1]
  exact geoDState_at_prefSum hnT hba hb le_rfl (lt_of_le_of_lt hlo hkT)
private lemma geoDState_at_T {n T a b : ℕ} (hT : 0 < T) (hnT : n ≤ T) (hba : b ≤ a)
    {bVec : Fin T → Bool} (hb : blockCount bVec = n) :
    geoDState T (blockSeq bVec) (-(a : ℤ), -(b : ℤ)) T =
      (max (tsSeq a b (blockComp hnT bVec hb) n) 0,
        tsSeq a b (blockComp hnT bVec hb) (n + 1)) := by
  obtain ⟨r, rfl⟩ : ∃ r, T = r + 1 := ⟨T - 1, (Nat.sub_add_cancel hT).symm⟩
  have hx := blockComp_mem hnT bVec hb
  rcases lt_or_eq_of_le (prefSum_le_T hx n) with hlt | heq
  · rw [geoDState_succ, geoDState_on_rem hnT hba hb (k := r) (by omega) (by omega),
      blockSeq_rem_eq_false hnT hb (by omega), geoDStep_def]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_self]; ext <;> [omega; rfl]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
      refine ⟨n - 1, ?_⟩
      rcases eq_or_ne n 0 with rfl | _ <;> [rw [prefSum_zero] at heq; skip] <;> omega
    have hlt_m := prefSum_strictMono hx (Nat.lt_succ_self m)
    rw [geoDState_succ, geoDState_on_interval hnT hba hb ⟨m, Nat.lt_succ_self m⟩ (k := r)
        (by dsimp only; omega) (by dsimp only; omega),
      blockSeq_boundary_eq_true hnT hb ⟨m, Nat.lt_succ_self m⟩ (by dsimp only; omega), geoDStep_def]
    dsimp only
    simp only [↓reduceIte, Nat.mod_self, max_eq_right (tsSeq_mono hba (blockComp hnT bVec hb) m)]
    ext; · omega
    · dsimp only [tsSeq]; exact_mod_cast heq.symm

/-- End of period `0` when Sensor A completes `0` updates: state at `t = T` is `(0, 0)`. -/
theorem geoDState_twoPeriodSeq_T_of_zero {T : ℕ} (hT : 0 < T) {bPrev : Fin T → Bool}
    (hb : blockCount bPrev = 0) (bCur : Fin T → Bool) :
    geoDState T (twoPeriodSeq T bPrev bCur) (0, 0) T = (0, 0) := by
  rw [geoDState_twoPeriodSeq_period0 bPrev bCur le_rfl]
  simpa [tsSeq] using geoDState_at_T hT (Nat.zero_le T) (le_rfl : 0 ≤ 0) hb

/-- End of period `0` when Sensor A completes `k` updates (`1 ≤ k ≤ T`). -/
theorem geoDState_twoPeriodSeq_T_of_pos {T k : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    {bPrev : Fin T → Bool} (hb : blockCount bPrev = k) (bCur : Fin T → Bool) :
    let y := (blockEquivComp k T hkT ⟨bPrev, hb⟩).1
    geoDState T (twoPeriodSeq T bPrev bCur) (0, 0) T =
      ((T : ℤ) - y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ - remTime T y,
        (T : ℤ) - remTime T y) := by
  dsimp only; have hT : 0 < T := lt_of_lt_of_le hk hkT
  have hsum : prefSum (blockComp hkT bPrev hb) k + remTime T (blockComp hkT bPrev hb) = T := by
    rw [prefSum_self]; exact sum_add_remTime (blockComp_mem hkT bPrev hb)
  rw [geoDState_twoPeriodSeq_period0 bPrev bCur le_rfl]
  have hat := geoDState_at_T hT hkT (le_rfl : 0 ≤ 0) hb
  simp only [Nat.cast_zero, neg_zero] at hat; rw [hat]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  have hsucc := prefSum_succ (blockComp hkT bPrev hb) (Nat.lt_succ_self m)
  cases m with
  | zero =>
    have hidx : (blockEquivComp (0 + 1) T hkT ⟨bPrev, hb⟩).1
        ⟨0 + 1 - 1, Nat.sub_lt hk Nat.one_pos⟩ = blockComp hkT bPrev hb ⟨0, Nat.one_pos⟩ := rfl
    have h01 : prefSum (blockComp hkT bPrev hb) (0 + 1) =
        blockComp hkT bPrev hb ⟨0, Nat.one_pos⟩ := by rw [hsucc, prefSum_zero, zero_add]
    dsimp only [tsSeq]; rw [h01] at hsum ⊢; rw [hidx]; unfold blockComp at hsum ⊢; ext <;> omega
  | succ m' =>
    have hidx : (blockEquivComp (m' + 1 + 1) T hkT ⟨bPrev, hb⟩).1 ⟨m' + 1 + 1 - 1, _⟩ =
        blockComp hkT bPrev hb ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩ := rfl
    dsimp only [tsSeq]; rw [max_eq_left (Int.natCast_nonneg _), hidx]
    unfold blockComp at hsucc hsum ⊢; ext <;> omega

private lemma sum_fin_split_comp {n T : ℕ} {x : Fin n → ℕ} (hx : x ∈ compSimplex n T)
    (g : ℕ → ℝ) : ∑ s : Fin T, g s.1 =
      (∑ m : Fin n, ∑ k ∈ Finset.Ico (prefSum x m.1) (prefSum x (m.1 + 1)), g k) +
        ∑ k ∈ Finset.Ico (prefSum x n) T, g k := by
  have hpref : ∀ m ≤ n, ∑ k ∈ Finset.Ico 0 (prefSum x m), g k =
      ∑ i ∈ Finset.range m, ∑ k ∈ Finset.Ico (prefSum x i) (prefSum x (i + 1)), g k := by
    intro m hm; induction m with
    | zero => simp [prefSum_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm),
        Finset.sum_Ico_consecutive g (Nat.zero_le _) (prefSum_mono x (Nat.le_succ m))]
  rw [Fin.sum_univ_eq_sum_range, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive g (Nat.zero_le _) (prefSum_le_T hx n), hpref n le_rfl,
    ← Fin.sum_univ_eq_sum_range]
private lemma sum_Ico_aoi (L d : ℕ) (u : ℤ) :
    ∑ k ∈ Finset.Ico L (L + d), (((k + 1 : ℤ) - u : ℤ) : ℝ) =
      (d : ℝ) * (2 * ((L : ℝ) - (u : ℝ)) + 1 + (d : ℝ)) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right L d), ih]; push_cast; ring
private lemma area_blockSeq_eq {n T a b : ℕ} (hnT : n ≤ T) (hba : b ≤ a)
    {bVec : Fin T → Bool} (hb : blockCount bVec = n) :
    let x := blockComp hnT bVec hb
    ∑ s : Fin T, (geoDAoI T (blockSeq bVec) (-(a : ℤ), -(b : ℤ)) s.1 : ℝ) =
      (∑ m : Fin n, (x m : ℝ) * (2 * ((prefSum x m.1 : ℝ) - (tsSeq a b x m.1 : ℝ)) + 1 + (x m : ℝ))
          / 2) +
        (remTime T x : ℝ) * (2 * ((prefSum x n : ℝ) - (tsSeq a b x n : ℝ)) + 1 + (remTime T x : ℝ))
          / 2 := by
  dsimp only; set x := blockComp hnT bVec hb; have hx := blockComp_mem hnT bVec hb
  rw [sum_fin_split_comp hx (fun k ↦ (geoDAoI T (blockSeq bVec) (-(a : ℤ), -(b : ℤ)) k : ℝ))]
  congr 1
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [prefSum_succ x m.2, ← sum_Ico_aoi]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico, ← prefSum_succ x m.2] at hk
    rw [geoDAoI_def, geoDState_on_interval hnT hba hb m hk.1 hk.2]
  · have hrem : T = prefSum x n + remTime T x := by
      rw [prefSum_self]; exact (sum_add_remTime hx).symm
    rw [congrArg (Finset.Ico (prefSum x n)) hrem, ← sum_Ico_aoi]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk; rw [geoDAoI_def, geoDState_on_rem hnT hba hb hk.1 (by omega)]
private lemma fst_at_prefSum_succ {n T a b : ℕ} (hT : 0 < T) (hnT : n ≤ T) (hba : b ≤ a)
    {bVec : Fin T → Bool} (hb : blockCount bVec = n) (m : Fin n) :
    let x := blockComp hnT bVec hb
    (geoDState T (blockSeq bVec) (-(a : ℤ), -(b : ℤ)) (prefSum x (m.1 + 1))).1 =
      if prefSum x (m.1 + 1) = T then max (tsSeq a b x n) 0 else tsSeq a b x (m.1 + 1) := by
  dsimp only
  rcases eq_or_lt_of_le (prefSum_le_T (blockComp_mem hnT bVec hb) (m.1 + 1)) with heq | hlt
  · rw [ite_eq_left heq, heq, geoDState_at_T hT hnT hba hb]
  · rw [ite_eq_right hlt.ne, geoDState_at_prefSum hnT hba hb m.2 hlt]
private lemma validWeight_blockSeq_eq {n T a b : ℕ} (hT : 0 < T) (hnT : n ≤ T) (hba : b ≤ a)
    {bVec : Fin T → Bool} (hb : blockCount bVec = n) (w : ℕ → ℝ) :
    let x := blockComp hnT bVec hb
    (∑ s : Fin T, if geoDIsValid T (blockSeq bVec) (-(a : ℤ), -(b : ℤ)) s.1 then w s.1 else 0) =
      (∑ m : Fin n, if tsSeq a b x m.1 <
          (if prefSum x (m.1 + 1) = T then max (tsSeq a b x n) 0 else tsSeq a b x (m.1 + 1))
          then w (prefSum x (m.1 + 1) - 1) else 0) +
        if prefSum x n < T ∧ tsSeq a b x n < 0 then w (T - 1) else 0 := by
  dsimp only; have hx := blockComp_mem hnT bVec hb
  rw [sum_fin_split_comp hx
    (fun k ↦ if geoDIsValid T (blockSeq bVec) (-(a : ℤ), -(b : ℤ)) k then w k else 0)]; congr 1
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hlt_m := prefSum_strictMono hx m.2
    let r := prefSum (blockComp hnT bVec hb) (m.1 + 1) - 1
    have hr_eq : prefSum (blockComp hnT bVec hb) (m.1 + 1) = r + 1 := by omega
    rw [hr_eq, Finset.sum_Ico_succ_top (by omega : prefSum (blockComp hnT bVec hb) m.1 ≤ r)]
    have hzero : ∑ k ∈ Finset.Ico (prefSum (blockComp hnT bVec hb) m.1) r,
        (if geoDIsValid T (blockSeq bVec) (-(a : ℤ), -(b : ℤ)) k then w k else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_; rw [Finset.mem_Ico] at hk
      rw [geoDIsValid_def, geoDState_on_interval hnT hba hb m hk.1 (by omega),
        geoDState_on_interval hnT hba hb m (by omega) (by omega : k + 1 < _)]; simp
    rw [hzero, zero_add, ← hr_eq, geoDIsValid_def,
      geoDState_on_interval hnT hba hb m (k := r) (by omega) (by omega),
      show r + 1 = prefSum (blockComp hnT bVec hb) (m.1 + 1) from hr_eq.symm,
      fst_at_prefSum_succ hT hnT hba hb m]; simp only [decide_eq_true_eq, r]
  · rcases eq_or_lt_of_le (prefSum_le_T hx n) with heq | hlt
    · rw [heq]; simp
    · let r := T - 1
      rw [show Finset.Ico (prefSum (blockComp hnT bVec hb) n) T =
            Finset.Ico (prefSum (blockComp hnT bVec hb) n) (r + 1) by rw [Nat.sub_add_cancel hT],
        Finset.sum_Ico_succ_top (by omega : prefSum (blockComp hnT bVec hb) n ≤ r)]
      have hzero : ∑ k ∈ Finset.Ico (prefSum (blockComp hnT bVec hb) n) r,
          (if geoDIsValid T (blockSeq bVec) (-(a : ℤ), -(b : ℤ)) k then w k else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_; rw [Finset.mem_Ico] at hk
        rw [geoDIsValid_def, geoDState_on_rem hnT hba hb hk.1 (by omega),
          geoDState_on_rem hnT hba hb (by omega) (by omega : k + 1 < T)]; simp
      rw [hzero, zero_add, geoDIsValid_def,
        geoDState_on_rem hnT hba hb (k := r) (by omega) (by omega),
        show r + 1 = T by omega, geoDState_at_T hT hnT hba hb]
      have hiff : (tsSeq a b (blockComp hnT bVec hb) n <
          max (tsSeq a b (blockComp hnT bVec hb) n) 0) ↔
          prefSum (blockComp hnT bVec hb) n < T ∧ tsSeq a b (blockComp hnT bVec hb) n < 0 := by
        omega
      simp only [decide_eq_true_eq, hiff, r]
private lemma aoi_at_boundary {n T a b : ℕ} (hnT : n ≤ T) (hba : b ≤ a)
    {bVec : Fin T → Bool} (hb : blockCount bVec = n) (m : Fin n) :
    let x := blockComp hnT bVec hb
    (geoDAoI T (blockSeq bVec) (-(a : ℤ), -(b : ℤ)) (prefSum x (m.1 + 1) - 1) : ℝ) =
      (prefSum x (m.1 + 1) : ℝ) - (tsSeq a b x m.1 : ℝ) := by
  dsimp only; have hlt := prefSum_strictMono (blockComp_mem hnT bVec hb) m.2
  rw [geoDAoI_def, geoDState_on_interval hnT hba hb m (by omega) (by omega)]
  have hr : (((prefSum (blockComp hnT bVec hb) (m.1 + 1) - 1 : ℕ) : ℝ) + 1) =
      (prefSum (blockComp hnT bVec hb) (m.1 + 1) : ℝ) := by
    exact_mod_cast (by omega : (prefSum (blockComp hnT bVec hb) (m.1 + 1) - 1) + 1 = _)
  push_cast; linarith
private lemma aoi_at_rem_last {n T a b : ℕ} (hT : 0 < T) (hnT : n ≤ T) (hba : b ≤ a)
    {bVec : Fin T → Bool} (hb : blockCount bVec = n)
    (hlt : prefSum (blockComp hnT bVec hb) n < T) :
    (geoDAoI T (blockSeq bVec) (-(a : ℤ), -(b : ℤ)) (T - 1) : ℝ) =
      (T : ℝ) - (tsSeq a b (blockComp hnT bVec hb) n : ℝ) := by
  rw [geoDAoI_def, geoDState_on_rem hnT hba hb (k := T - 1) (by omega) (by omega)]
  have hr : ((T - 1 : ℕ) : ℝ) + 1 = (T : ℝ) := by exact_mod_cast Nat.sub_add_cancel hT
  push_cast; linarith
private lemma period1_obs_of_state {T a b : ℕ} {bPrev bCur : Fin T → Bool}
    (hst : geoDState T (twoPeriodSeq T bPrev bCur) (0, 0) T = ((T : ℤ) - a, (T : ℤ) - b)) :
    blockArea T bPrev bCur =
        (∑ s : Fin T, (geoDAoI T (blockSeq bCur) (-(a : ℤ), -(b : ℤ)) s.1 : ℝ)) ∧
      blockValidCount T bPrev bCur =
        (∑ s : Fin T, if geoDIsValid T (blockSeq bCur) (-(a : ℤ), -(b : ℤ)) s.1 then 1 else 0) ∧
      blockPeakSum T bPrev bCur = (∑ s : Fin T,
        if geoDIsValid T (blockSeq bCur) (-(a : ℤ), -(b : ℤ)) s.1 then
          (geoDAoI T (blockSeq bCur) (-(a : ℤ), -(b : ℤ)) s.1 : ℝ) else 0) :=
  ⟨by rw [blockArea_def]; exact sum_congr rfl fun s _ ↦ by
        rw [blockTrajectory_eq_blockSeq bPrev bCur hst s],
   by rw [blockValidCount_def]; exact sum_congr rfl fun s _ ↦ by
        rw [blockTrajectory_eq_blockSeq bPrev bCur hst s],
   by rw [blockPeakSum_def]; exact sum_congr rfl fun s _ ↦ by
        rw [blockTrajectory_eq_blockSeq bPrev bCur hst s]⟩
private lemma period1_n_zero {T a b : ℕ} (hT : 0 < T) (hba : b ≤ a) (ha : 1 ≤ a)
    {bPrev bCur : Fin T → Bool}
    (hst : geoDState T (twoPeriodSeq T bPrev bCur) (0, 0) T = ((T : ℤ) - a, (T : ℤ) - b))
    (hbCur : blockCount bCur = 0) :
    blockValidCount T bPrev bCur = 1 ∧ blockPeakSum T bPrev bCur = (T : ℝ) + (a : ℝ) ∧
      blockArea T bPrev bCur = (T : ℝ) * (2 * (a : ℝ) + (T : ℝ) + 1) / 2 := by
  rcases period1_obs_of_state hst with ⟨hQ, hV, hA⟩
  have hlt0 : prefSum (blockComp (Nat.zero_le T) bCur hbCur) 0 < T := by simpa [prefSum_zero]
  have hts0 : tsSeq a b (blockComp (Nat.zero_le T) bCur hbCur) 0 < 0 := by dsimp [tsSeq]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hV, validWeight_blockSeq_eq hT (Nat.zero_le T) hba hbCur (fun _ ↦ 1)]; simp [hlt0, hts0]
  · rw [hA, validWeight_blockSeq_eq hT (Nat.zero_le T) hba hbCur
      (fun k ↦ (geoDAoI T (blockSeq bCur) (-(a : ℤ), -(b : ℤ)) k : ℝ))]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, hlt0, hts0, and_self, ↓reduceIte]
    rw [aoi_at_rem_last hT (Nat.zero_le T) hba hbCur hlt0]; dsimp only [tsSeq]; push_cast; ring
  · rw [hQ, area_blockSeq_eq (Nat.zero_le T) hba hbCur]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, prefSum_zero, Nat.cast_zero,
      tsSeq, remTime_def, Nat.sub_zero]; push_cast; ring
private lemma period1_n_one {T a b : ℕ} (hT : 1 ≤ T) (hba : b ≤ a) (ha : 1 ≤ a)
    {bPrev bCur : Fin T → Bool}
    (hst : geoDState T (twoPeriodSeq T bPrev bCur) (0, 0) T = ((T : ℤ) - a, (T : ℤ) - b))
    (hbCur : blockCount bCur = 1) :
    let X₁ := (blockEquivComp 1 T hT ⟨bCur, hbCur⟩).1 0
    blockValidCount T bPrev bCur =
        (if X₁ = T ∨ b < a then (1 : ℝ) else 0) + (if X₁ < T ∧ b ≠ 0 then 1 else 0) ∧
      blockPeakSum T bPrev bCur =
        (if X₁ = T ∨ b < a then (a : ℝ) + (X₁ : ℝ) else 0) +
          (if X₁ < T ∧ b ≠ 0 then (b : ℝ) + (T : ℝ) else 0) ∧
      blockArea T bPrev bCur = (X₁ : ℝ) * (2 * (a : ℝ) + 1 + (X₁ : ℝ)) / 2 +
        ((T : ℝ) - (X₁ : ℝ)) * (2 * (b : ℝ) + (X₁ : ℝ) + 1 + (T : ℝ)) / 2 := by
  dsimp only
  rw [show (blockEquivComp 1 T hT ⟨bCur, hbCur⟩).1 = blockComp hT bCur hbCur from rfl]
  have hx := blockComp_mem hT bCur hbCur
  set x := blockComp hT bCur hbCur with ← hx_def
  rcases period1_obs_of_state hst with ⟨hQ, hV, hA⟩
  have hXle : x 0 ≤ T := le_of_mem_compSimplex hx 0
  have hp1 : prefSum x 1 = x 0 := by rw [prefSum_succ _ Nat.one_pos, prefSum_zero, zero_add]; rfl
  have hcond0 : (tsSeq a b x 0 < if prefSum x 1 = T then max (tsSeq a b x 1) 0 else tsSeq a b x 1)
      ↔ x 0 = T ∨ b < a := by rw [hp1]; dsimp only [tsSeq]; split_ifs with h <;> omega
  have hcond_rem : (prefSum x 1 < T ∧ tsSeq a b x 1 < 0) ↔ x 0 < T ∧ b ≠ 0 := by
    rw [hp1]; dsimp only [tsSeq]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hV, validWeight_blockSeq_eq hT hT hba hbCur (fun _ ↦ 1), Fin.sum_univ_one, hx_def]
    simp only [Fin.val_zero, Nat.zero_add, hcond0, hcond_rem]
  · rw [hA, validWeight_blockSeq_eq hT hT hba hbCur
      (fun k ↦ (geoDAoI T (blockSeq bCur) (-(a : ℤ), -(b : ℤ)) k : ℝ)), Fin.sum_univ_one]
    have haoi0 := aoi_at_boundary hT hba hbCur 0
    dsimp only at haoi0; rw [hx_def] at haoi0 ⊢
    simp only [Fin.val_zero, Nat.zero_add, hcond0, hcond_rem] at haoi0 ⊢; congr 1
    · by_cases hc : x 0 = T ∨ b < a
      · rw [ite_eq_left hc, ite_eq_left hc, haoi0, hp1]; dsimp [tsSeq]; push_cast; ring
      · rw [ite_eq_right hc, ite_eq_right hc]
    · by_cases hr : x 0 < T ∧ b ≠ 0
      · have hlt1 : prefSum (blockComp hT bCur hbCur) 1 < T := by rw [hx_def, hp1]; exact hr.1
        rw [ite_eq_left hr, ite_eq_left hr, aoi_at_rem_last hT hT hba hbCur hlt1, hx_def]
        dsimp [tsSeq]; push_cast; ring
      · rw [ite_eq_right hr, ite_eq_right hr]
  · have hrem : remTime T x = T - x 0 := by rw [remTime_def, Fin.sum_univ_one]
    rw [hQ, area_blockSeq_eq hT hba hbCur, Fin.sum_univ_one, hx_def]
    simp only [Fin.val_zero]; rw [prefSum_zero, hp1, hrem]; dsimp only [tsSeq]
    push_cast; rw [Nat.cast_sub hXle]; ring
private lemma sum_fin_ge_two {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) :
    ∑ m : Fin n, f m =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ∑ j : Fin (n - 2), f ⟨j.1 + 2, by omega⟩ := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp only [add_assoc]; rfl
private lemma period1_ge_two {n T a b : ℕ} (hn : 2 ≤ n) (hnT : n ≤ T) (hba : b ≤ a)
    {bPrev bCur : Fin T → Bool}
    (hst : geoDState T (twoPeriodSeq T bPrev bCur) (0, 0) T = ((T : ℤ) - a, (T : ℤ) - b))
    (hbCur : blockCount bCur = n) :
    let x := (blockEquivComp n T hnT ⟨bCur, hbCur⟩).1
    blockValidCount T bPrev bCur = (if b < a then (1 : ℝ) else 0) + ((n : ℝ) - 1) ∧
      blockPeakSum T bPrev bCur =
        (if b < a then (a : ℝ) + (x ⟨0, by omega⟩ : ℝ) else 0) +
          ((b : ℝ) + (x ⟨0, by omega⟩ : ℝ) + (x ⟨1, by omega⟩ : ℝ)) +
          (∑ j : Fin (n - 2), ((x ⟨j.1 + 1, by omega⟩ : ℝ) + (x ⟨j.1 + 2, by omega⟩ : ℝ))) ∧
      blockArea T bPrev bCur =
        (x ⟨0, by omega⟩ : ℝ) * (2 * (a : ℝ) + 1 + (x ⟨0, by omega⟩ : ℝ)) / 2 +
          (x ⟨1, by omega⟩ : ℝ) *
            (2 * (b : ℝ) + 2 * (x ⟨0, by omega⟩ : ℝ) + 1 + (x ⟨1, by omega⟩ : ℝ)) / 2 +
          (∑ j : Fin (n - 2), (x ⟨j.1 + 2, by omega⟩ : ℝ) *
            (2 * (x ⟨j.1 + 1, by omega⟩ : ℝ) + 1 + (x ⟨j.1 + 2, by omega⟩ : ℝ)) / 2) +
          (remTime T x : ℝ) * (2 * (x ⟨n - 1, by omega⟩ : ℝ) + 1 + (remTime T x : ℝ)) / 2 := by
  dsimp only
  rw [show (blockEquivComp n T hnT ⟨bCur, hbCur⟩).1 = blockComp hnT bCur hbCur from rfl]
  have hx := blockComp_mem hnT bCur hbCur
  set x := blockComp hnT bCur hbCur with ← hx_def
  have hT : 0 < T := lt_of_lt_of_le (by omega) hnT
  rcases period1_obs_of_state hst with ⟨hQ, hV, hA⟩
  have hp1_lt_T : prefSum x 1 < T :=
    lt_of_lt_of_le (prefSum_strictMono_le hx (by omega : 1 < 2) hn) (prefSum_le_T hx 2)
  have hts_n_eq : tsSeq a b x n = (prefSum x (n - 1) : ℤ) := by
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩; rfl
  have hmax_n : max (tsSeq a b x n) 0 = tsSeq a b x n := by
    rw [hts_n_eq]; exact max_eq_left (by positivity)
  have hcond0 : (tsSeq a b x 0 < if prefSum x 1 = T then max (tsSeq a b x n) 0 else tsSeq a b x 1)
      ↔ b < a := by rw [ite_eq_right hp1_lt_T.ne]; change (-(a : ℤ) < -(b : ℤ)) ↔ b < a; omega
  have hcond1 : tsSeq a b x 1 <
      if prefSum x 2 = T then max (tsSeq a b x n) 0 else tsSeq a b x 2 := by
    have h01 : 0 < prefSum x 1 := by
      simpa [prefSum_zero] using prefSum_strictMono hx (m := 0) (by omega)
    have hle2 := prefSum_mono x (m₁ := 1) (m₂ := n - 1) (by omega)
    rw [hmax_n, hts_n_eq]
    change -(b : ℤ) < if prefSum x 2 = T then (prefSum x (n - 1) : ℤ) else (prefSum x 1 : ℤ)
    by_cases h2 : prefSum x 2 = T <;> simp only [h2, ↓reduceIte] <;> omega
  have hcond_j : ∀ j : Fin (n - 2), tsSeq a b x (j.1 + 2) <
      if prefSum x (j.1 + 2 + 1) = T then max (tsSeq a b x n) 0 else tsSeq a b x (j.1 + 2 + 1) :=
    fun j ↦ by
      have hlt_j : prefSum x (j.1 + 1) < prefSum x (j.1 + 2) :=
        prefSum_strictMono hx (m := j.1 + 1) (by omega)
      have hle_jn := prefSum_mono x (m₁ := j.1 + 2) (m₂ := n - 1) (by omega)
      rw [hmax_n, hts_n_eq]
      change (prefSum x (j.1 + 1) : ℤ) <
        if prefSum x (j.1 + 2 + 1) = T then (prefSum x (n - 1) : ℤ) else (prefSum x (j.1 + 2) : ℤ)
      by_cases hjT : prefSum x (j.1 + 2 + 1) = T <;> simp only [hjT, ↓reduceIte] <;> omega
  have hrem_false : ¬ (prefSum x n < T ∧ tsSeq a b x n < 0) := by rw [hts_n_eq]; intro h; omega
  have hp1 : prefSum x 1 = x ⟨0, by omega⟩ := by
    rw [prefSum_succ _ (by omega), prefSum_zero, zero_add]
  have hp2 : prefSum x 2 = x ⟨0, by omega⟩ + x ⟨1, by omega⟩ := by
    rw [prefSum_succ _ (by omega), hp1]
  refine ⟨?_, ?_, ?_⟩
  · rw [hV, validWeight_blockSeq_eq hT hnT hba hbCur (fun _ ↦ 1), sum_fin_ge_two hn]
    dsimp only; rw [hx_def]
    simp only [Nat.zero_add, hcond0, hcond1, hcond_j, hrem_false, ↓reduceIte, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hn]
    ring
  · rw [hA, validWeight_blockSeq_eq hT hnT hba hbCur
      (fun k ↦ (geoDAoI T (blockSeq bCur) (-(a : ℤ), -(b : ℤ)) k : ℝ)), sum_fin_ge_two hn]
    have haoi0 := aoi_at_boundary hnT hba hbCur ⟨0, by omega⟩
    have haoi1 := aoi_at_boundary hnT hba hbCur ⟨1, by omega⟩
    dsimp only at haoi0 haoi1 ⊢; rw [hx_def] at haoi0 haoi1 ⊢
    simp only [Nat.zero_add] at haoi0 ⊢
    rw [ite_eq_right hrem_false, add_zero, ite_eq_left hcond1, haoi1, hp2]
    have hsum_j : ∑ j : Fin (n - 2), (if tsSeq a b x (j.1 + 2) <
            (if prefSum x (j.1 + 2 + 1) = T then max (tsSeq a b x n) 0
              else tsSeq a b x (j.1 + 2 + 1))
          then (geoDAoI T (blockSeq bCur) (-(a : ℤ), -(b : ℤ)) (prefSum x (j.1 + 2 + 1) - 1) : ℝ)
          else 0) =
        ∑ j : Fin (n - 2), ((x ⟨j.1 + 1, by omega⟩ : ℝ) + (x ⟨j.1 + 2, by omega⟩ : ℝ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [ite_eq_left (hcond_j j)]
      have haoij := aoi_at_boundary hnT hba hbCur ⟨j.1 + 2, by omega⟩
      dsimp only at haoij; rw [hx_def] at haoij; rw [haoij]
      have hps1 : (prefSum x (j.1 + 2) : ℝ) =
          (prefSum x (j.1 + 1) : ℝ) + (x ⟨j.1 + 1, by omega⟩ : ℝ) := by
        exact_mod_cast prefSum_succ x (m := j.1 + 1) (by omega)
      have hps2 : (prefSum x (j.1 + 2 + 1) : ℝ) =
          (prefSum x (j.1 + 2) : ℝ) + (x ⟨j.1 + 2, by omega⟩ : ℝ) := by
        exact_mod_cast prefSum_succ x (m := j.1 + 2) (by omega)
      dsimp only [tsSeq]; push_cast; linarith
    rw [hsum_j]; by_cases hba' : b < a
    · rw [ite_eq_left (hcond0.mpr hba'), ite_eq_left hba', haoi0, hp1]
      dsimp [tsSeq]; push_cast; ring
    · rw [ite_eq_right (mt hcond0.mp hba'), ite_eq_right hba']; dsimp [tsSeq]; push_cast; ring
  · rw [hQ, area_blockSeq_eq hnT hba hbCur, sum_fin_ge_two hn]; dsimp only; rw [hx_def]
    have hmid : ∑ j : Fin (n - 2), (x ⟨j.1 + 2, by omega⟩ : ℝ) *
          (2 * ((prefSum x (j.1 + 2) : ℝ) - (tsSeq a b x (j.1 + 2) : ℝ)) + 1 +
            (x ⟨j.1 + 2, by omega⟩ : ℝ)) / 2 =
        ∑ j : Fin (n - 2), (x ⟨j.1 + 2, by omega⟩ : ℝ) *
          (2 * (x ⟨j.1 + 1, by omega⟩ : ℝ) + 1 + (x ⟨j.1 + 2, by omega⟩ : ℝ)) / 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpsR : (prefSum x (j.1 + 2) : ℝ) =
          (prefSum x (j.1 + 1) : ℝ) + (x ⟨j.1 + 1, by omega⟩ : ℝ) := by
        exact_mod_cast prefSum_succ x (m := j.1 + 1) (by omega)
      dsimp only [tsSeq]; push_cast; rw [hpsR]; ring
    have hlast : (prefSum x n : ℝ) - (tsSeq a b x n : ℝ) = (x ⟨n - 1, by omega⟩ : ℝ) := by
      have hps := prefSum_succ x (m := n - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hps
      have hpsR : (prefSum x n : ℝ) = (prefSum x (n - 1) : ℝ) + (x ⟨n - 1, by omega⟩ : ℝ) := by
        exact_mod_cast hps
      rw [hts_n_eq]; push_cast; linarith
    rw [hmid, hlast, prefSum_zero, hp1]; dsimp only [tsSeq]; push_cast; ring
private lemma state_zero_T {T : ℕ} (hT : 0 < T) {bPrev : Fin T → Bool}
    (hbPrev : blockCount bPrev = 0) (bCur : Fin T → Bool) :
    geoDState T (twoPeriodSeq T bPrev bCur) (0, 0) T = ((T : ℤ) - T, (T : ℤ) - T) := by
  simpa using geoDState_twoPeriodSeq_T_of_zero hT hbPrev bCur

/-- Pathwise valid update count `V = 1` in state `(0, 0)`. -/
theorem blockValidCount_zero_zero {T : ℕ} (hT : 0 < T) {bPrev bCur : Fin T → Bool}
    (hbPrev : blockCount bPrev = 0) (hbCur : blockCount bCur = 0) :
    blockValidCount T bPrev bCur = 1 :=
  (period1_n_zero hT le_rfl hT (state_zero_T hT hbPrev bCur) hbCur).1
/-- Pathwise peak AoI sum `A = 2 * T` in state `(0, 0)`. -/
theorem blockPeakSum_zero_zero {T : ℕ} (hT : 0 < T) {bPrev bCur : Fin T → Bool}
    (hbPrev : blockCount bPrev = 0) (hbCur : blockCount bCur = 0) :
    blockPeakSum T bPrev bCur = 2 * (T : ℝ) := by
  rw [(period1_n_zero hT le_rfl hT (state_zero_T hT hbPrev bCur) hbCur).2.1]; ring
/-- Pathwise AoI area `Q = T * (3 * T + 1) / 2` in state `(0, 0)`. -/
theorem blockArea_zero_zero {T : ℕ} (hT : 0 < T) {bPrev bCur : Fin T → Bool}
    (hbPrev : blockCount bPrev = 0) (hbCur : blockCount bCur = 0) :
    blockArea T bPrev bCur = (T : ℝ) * (3 * (T : ℝ) + 1) / 2 := by
  rw [(period1_n_zero hT le_rfl hT (state_zero_T hT hbPrev bCur) hbCur).2.2]; ring
/-- Pathwise valid update count `V = 1` in state `(0, 1)`. -/
theorem blockValidCount_zero_one {T : ℕ} (hT : 1 ≤ T) {bPrev bCur : Fin T → Bool}
    (hbPrev : blockCount bPrev = 0) (hbCur : blockCount bCur = 1) :
    blockValidCount T bPrev bCur = 1 := by
  rw [(period1_n_one hT le_rfl hT (state_zero_T hT hbPrev bCur) hbCur).1]
  rcases eq_or_lt_of_le (le_of_mem_compSimplex (blockEquivComp 1 T hT ⟨bCur, hbCur⟩).2 0) with h | h
  · simp [h]
  · rw [ite_eq_right (by omega), ite_eq_left ⟨h, by omega⟩, zero_add]
/-- Pathwise peak AoI sum `A = 2 * T` in state `(0, 1)`. -/
theorem blockPeakSum_zero_one {T : ℕ} (hT : 1 ≤ T) {bPrev bCur : Fin T → Bool}
    (hbPrev : blockCount bPrev = 0) (hbCur : blockCount bCur = 1) :
    blockPeakSum T bPrev bCur = 2 * (T : ℝ) := by
  rw [(period1_n_one hT le_rfl hT (state_zero_T hT hbPrev bCur) hbCur).2.1]
  rcases eq_or_lt_of_le (le_of_mem_compSimplex (blockEquivComp 1 T hT ⟨bCur, hbCur⟩).2 0) with h | h
  · simp only [h, true_or, ↓reduceIte, lt_irrefl, false_and, add_zero]; ring
  · rw [ite_eq_right (by omega), ite_eq_left ⟨h, by omega⟩]; ring
/-- Pathwise AoI area `Q = T * (3 * T + 1) / 2` in state `(0, 1)`. -/
theorem blockArea_zero_one {T : ℕ} (hT : 1 ≤ T) {bPrev bCur : Fin T → Bool}
    (hbPrev : blockCount bPrev = 0) (hbCur : blockCount bCur = 1) :
    blockArea T bPrev bCur = (T : ℝ) * (3 * (T : ℝ) + 1) / 2 := by
  rw [(period1_n_one hT le_rfl hT (state_zero_T hT hbPrev bCur) hbCur).2.2]; ring
/-- Pathwise valid update count `V = n - 1` in state `(0, n)` (`2 ≤ n ≤ T`). -/
theorem blockValidCount_zero_ge_two {n T : ℕ} (hn : 2 ≤ n) (hnT : n ≤ T)
    {bPrev bCur : Fin T → Bool} (hbPrev : blockCount bPrev = 0) (hbCur : blockCount bCur = n) :
    blockValidCount T bPrev bCur = (n : ℝ) - 1 := by
  simpa using (period1_ge_two hn hnT le_rfl (state_zero_T (by omega) hbPrev bCur) hbCur).1
/-- Pathwise peak AoI sum in state `(0, n)` (`2 ≤ n ≤ T`). -/
theorem blockPeakSum_zero_ge_two {n T : ℕ} (hn : 2 ≤ n) (hnT : n ≤ T)
    {bPrev bCur : Fin T → Bool} (hbPrev : blockCount bPrev = 0) (hbCur : blockCount bCur = n) :
    let x := (blockEquivComp n T hnT ⟨bCur, hbCur⟩).1
    blockPeakSum T bPrev bCur = ((T : ℝ) + (x ⟨0, by omega⟩ : ℝ) + (x ⟨1, by omega⟩ : ℝ)) +
      ∑ j : Fin (n - 2), ((x ⟨j.1 + 1, by omega⟩ : ℝ) + (x ⟨j.1 + 2, by omega⟩ : ℝ)) := by
  simpa using (period1_ge_two hn hnT le_rfl (state_zero_T (by omega) hbPrev bCur) hbCur).2.1
/-- Pathwise AoI area decomposition in state `(0, n)` (`2 ≤ n ≤ T`). -/
theorem blockArea_zero_ge_two {n T : ℕ} (hn : 2 ≤ n) (hnT : n ≤ T)
    {bPrev bCur : Fin T → Bool} (hbPrev : blockCount bPrev = 0) (hbCur : blockCount bCur = n) :
    let x := (blockEquivComp n T hnT ⟨bCur, hbCur⟩).1
    blockArea T bPrev bCur = (x ⟨0, by omega⟩ : ℝ) * (2 * (T : ℝ) + 1 + (x ⟨0, by omega⟩ : ℝ)) / 2 +
      (x ⟨1, by omega⟩ : ℝ) * (2 * (T : ℝ) + 2 * (x ⟨0, by omega⟩ : ℝ) + 1 + (x ⟨1, by omega⟩ : ℝ))
        / 2 +
      (∑ j : Fin (n - 2), (x ⟨j.1 + 2, by omega⟩ : ℝ) *
        (2 * (x ⟨j.1 + 1, by omega⟩ : ℝ) + 1 + (x ⟨j.1 + 2, by omega⟩ : ℝ)) / 2) +
      (remTime T x : ℝ) * (2 * (x ⟨n - 1, by omega⟩ : ℝ) + 1 + (remTime T x : ℝ)) / 2 :=
  (period1_ge_two hn hnT le_rfl (state_zero_T (by omega) hbPrev bCur) hbCur).2.2
private lemma prev_ab_spec {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) {bPrev : Fin T → Bool}
    (hbPrev : blockCount bPrev = k) (bCur : Fin T → Bool) :
    let y := (blockEquivComp k T hkT ⟨bPrev, hbPrev⟩).1
    let a := y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ + remTime T y
    let b := remTime T y
    b < a ∧ geoDState T (twoPeriodSeq T bPrev bCur) (0, 0) T = ((T : ℤ) - a, (T : ℤ) - b) := by
  dsimp only
  have hpos : 1 ≤ (blockEquivComp k T hkT ⟨bPrev, hbPrev⟩).1 ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ :=
    (mem_compSimplex.mp (blockEquivComp k T hkT ⟨bPrev, hbPrev⟩).2).1 _
  refine ⟨by omega, ?_⟩; rw [geoDState_twoPeriodSeq_T_of_pos hk hkT hbPrev bCur]
  ext <;> (push_cast; ring)
/-- Pathwise valid update count `V = 1` in state `(k, 0)` (`1 ≤ k ≤ T`). -/
theorem blockValidCount_pos_zero {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    {bPrev bCur : Fin T → Bool} (hbPrev : blockCount bPrev = k) (hbCur : blockCount bCur = 0) :
    blockValidCount T bPrev bCur = 1 := by
  rcases prev_ab_spec hk hkT hbPrev bCur with ⟨hba, hst⟩
  exact (period1_n_zero (lt_of_lt_of_le hk hkT) hba.le (by omega) hst hbCur).1

/-- Pathwise peak AoI sum `A = T + Y_k + Y_{k+1}` in state `(k, 0)` (`1 ≤ k ≤ T`). -/
theorem blockPeakSum_pos_zero {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    {bPrev bCur : Fin T → Bool} (hbPrev : blockCount bPrev = k) (hbCur : blockCount bCur = 0) :
    let y := (blockEquivComp k T hkT ⟨bPrev, hbPrev⟩).1
    blockPeakSum T bPrev bCur =
      (T : ℝ) + (y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ) := by
  dsimp only; rcases prev_ab_spec hk hkT hbPrev bCur with ⟨hba, hst⟩
  rw [(period1_n_zero (lt_of_lt_of_le hk hkT) hba.le (by omega) hst hbCur).2.1]; push_cast; ring

/-- Pathwise AoI area `Q = T * (2 * (Y_k + Y_{k+1}) + T + 1) / 2` in state `(k, 0)`. -/
theorem blockArea_pos_zero {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    {bPrev bCur : Fin T → Bool} (hbPrev : blockCount bPrev = k) (hbCur : blockCount bCur = 0) :
    let y := (blockEquivComp k T hkT ⟨bPrev, hbPrev⟩).1
    blockArea T bPrev bCur = (T : ℝ) *
      (2 * ((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ)) + (T : ℝ) + 1) / 2 := by
  dsimp only; rcases prev_ab_spec hk hkT hbPrev bCur with ⟨hba, hst⟩
  rw [(period1_n_zero (lt_of_lt_of_le hk hkT) hba.le (by omega) hst hbCur).2.2]; push_cast; ring

/-- Pathwise valid update count in state `(k, 1)` (`1 ≤ k ≤ T`). -/
theorem blockValidCount_pos_one {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    {bPrev bCur : Fin T → Bool} (hbPrev : blockCount bPrev = k) (hbCur : blockCount bCur = 1) :
    let y := (blockEquivComp k T hkT ⟨bPrev, hbPrev⟩).1
    let X₁ := (blockEquivComp 1 T (le_trans hk hkT) ⟨bCur, hbCur⟩).1 0
    blockValidCount T bPrev bCur = 1 + if X₁ < T ∧ remTime T y ≠ 0 then 1 else 0 := by
  dsimp only; rcases prev_ab_spec hk hkT hbPrev bCur with ⟨hba, hst⟩
  rw [(period1_n_one (le_trans hk hkT) hba.le (by omega) hst hbCur).1, ite_eq_left (Or.inr hba)]

/-- Pathwise peak AoI sum in state `(k, 1)` (`1 ≤ k ≤ T`). -/
theorem blockPeakSum_pos_one {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    {bPrev bCur : Fin T → Bool} (hbPrev : blockCount bPrev = k) (hbCur : blockCount bCur = 1) :
    let y := (blockEquivComp k T hkT ⟨bPrev, hbPrev⟩).1
    let X₁ := (blockEquivComp 1 T (le_trans hk hkT) ⟨bCur, hbCur⟩).1 0
    blockPeakSum T bPrev bCur = ((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ) +
      (X₁ : ℝ)) + if X₁ < T ∧ remTime T y ≠ 0 then (remTime T y : ℝ) + (T : ℝ) else 0 := by
  dsimp only; rcases prev_ab_spec hk hkT hbPrev bCur with ⟨hba, hst⟩
  rw [(period1_n_one (le_trans hk hkT) hba.le (by omega) hst hbCur).2.1, ite_eq_left (Or.inr hba)]
  push_cast; ring

/-- Pathwise AoI area decomposition in state `(k, 1)` (`1 ≤ k ≤ T`). -/
theorem blockArea_pos_one {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    {bPrev bCur : Fin T → Bool} (hbPrev : blockCount bPrev = k) (hbCur : blockCount bCur = 1) :
    let y := (blockEquivComp k T hkT ⟨bPrev, hbPrev⟩).1
    let X₁ := (blockEquivComp 1 T (le_trans hk hkT) ⟨bCur, hbCur⟩).1 0
    blockArea T bPrev bCur = (X₁ : ℝ) *
        (2 * ((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ)) + 1 + (X₁ : ℝ)) / 2 +
      ((T : ℝ) - (X₁ : ℝ)) * (2 * (remTime T y : ℝ) + (X₁ : ℝ) + 1 + (T : ℝ)) / 2 := by
  dsimp only; rcases prev_ab_spec hk hkT hbPrev bCur with ⟨hba, hst⟩
  rw [(period1_n_one (le_trans hk hkT) hba.le (by omega) hst hbCur).2.2]; push_cast; rfl

/-- Pathwise valid update count `V = n` in state `(k, n)` (`1 ≤ k ≤ T`, `2 ≤ n ≤ T`). -/
theorem blockValidCount_pos_ge_two {k n T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) (hn : 2 ≤ n)
    (hnT : n ≤ T) {bPrev bCur : Fin T → Bool} (hbPrev : blockCount bPrev = k)
    (hbCur : blockCount bCur = n) : blockValidCount T bPrev bCur = (n : ℝ) := by
  rcases prev_ab_spec hk hkT hbPrev bCur with ⟨hba, hst⟩
  rw [(period1_ge_two hn hnT hba.le hst hbCur).1, ite_eq_left hba]; ring

/-- Pathwise peak AoI sum in state `(k, n)` (`1 ≤ k ≤ T`, `2 ≤ n ≤ T`). -/
theorem blockPeakSum_pos_ge_two {k n T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) (hn : 2 ≤ n)
    (hnT : n ≤ T) {bPrev bCur : Fin T → Bool} (hbPrev : blockCount bPrev = k)
    (hbCur : blockCount bCur = n) :
    let y := (blockEquivComp k T hkT ⟨bPrev, hbPrev⟩).1
    let x := (blockEquivComp n T hnT ⟨bCur, hbCur⟩).1
    blockPeakSum T bPrev bCur =
      ((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ) + (x ⟨0, by omega⟩ : ℝ)) +
        ((remTime T y : ℝ) + (x ⟨0, by omega⟩ : ℝ) + (x ⟨1, by omega⟩ : ℝ)) +
        ∑ j : Fin (n - 2), ((x ⟨j.1 + 1, by omega⟩ : ℝ) + (x ⟨j.1 + 2, by omega⟩ : ℝ)) := by
  dsimp only; rcases prev_ab_spec hk hkT hbPrev bCur with ⟨hba, hst⟩
  rw [(period1_ge_two hn hnT hba.le hst hbCur).2.1, ite_eq_left hba]; push_cast; ring

/-- Pathwise AoI area decomposition in state `(k, n)` (`1 ≤ k ≤ T`, `2 ≤ n ≤ T`). -/
theorem blockArea_pos_ge_two {k n T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) (hn : 2 ≤ n)
    (hnT : n ≤ T) {bPrev bCur : Fin T → Bool} (hbPrev : blockCount bPrev = k)
    (hbCur : blockCount bCur = n) :
    let y := (blockEquivComp k T hkT ⟨bPrev, hbPrev⟩).1
    let x := (blockEquivComp n T hnT ⟨bCur, hbCur⟩).1
    blockArea T bPrev bCur =
      (x ⟨0, by omega⟩ : ℝ) * (2 * ((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ))
        + 1 + (x ⟨0, by omega⟩ : ℝ)) / 2 +
      (x ⟨1, by omega⟩ : ℝ) *
        (2 * (remTime T y : ℝ) + 2 * (x ⟨0, by omega⟩ : ℝ) + 1 + (x ⟨1, by omega⟩ : ℝ)) / 2 +
      (∑ j : Fin (n - 2), (x ⟨j.1 + 2, by omega⟩ : ℝ) *
        (2 * (x ⟨j.1 + 1, by omega⟩ : ℝ) + 1 + (x ⟨j.1 + 2, by omega⟩ : ℝ)) / 2) +
      (remTime T x : ℝ) * (2 * (x ⟨n - 1, by omega⟩ : ℝ) + 1 + (remTime T x : ℝ)) / 2 := by
  dsimp only; rcases prev_ab_spec hk hkT hbPrev bCur with ⟨hba, hst⟩
  rw [(period1_ge_two hn hnT hba.le hst hbCur).2.2]; push_cast; rfl

/-! ### 3. Conditional Expectations Across All Six States and Counterexamples -/

/-- Event that Sensor A completes `k` updates in period 0 and `n` updates in period 1. -/
def stateEvent (T k n : ℕ) : Set ((Fin T → Bool) × (Fin T → Bool)) :=
  {pair | blockCount pair.1 = k ∧ blockCount pair.2 = n}

theorem stateEvent_def (T k n : ℕ) :
    stateEvent T k n = {pair | blockCount pair.1 = k ∧ blockCount pair.2 = n} := by rfl

@[simp] theorem mem_stateEvent {T k n : ℕ} {pair : (Fin T → Bool) × (Fin T → Bool)} :
    pair ∈ stateEvent T k n ↔ blockCount pair.1 = k ∧ blockCount pair.2 = n := by
  rw [stateEvent_def]; rfl

/-- Conditional expectation of `F` given `stateEvent T k n` under the product Bernoulli measure. -/
noncomputable def stateCondExp (T k n : ℕ) (p : unitInterval)
    (F : (Fin T → Bool) → (Fin T → Bool) → ℝ) : ℝ :=
  (∫ pair in stateEvent T k n, F pair.1 pair.2 ∂((blockMeasure T p).prod (blockMeasure T p))) /
    ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T k n)

theorem stateCondExp_def (T k n : ℕ) (p : unitInterval)
    (F : (Fin T → Bool) → (Fin T → Bool) → ℝ) : stateCondExp T k n p F =
      (∫ pair in stateEvent T k n, F pair.1 pair.2 ∂((blockMeasure T p).prod (blockMeasure T p))) /
        ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T k n) := by rfl

/-- Product-binomial probability mass of `stateEvent T k n`. -/
theorem stateEvent_measureReal_eq (T k n : ℕ) (p : unitInterval) :
    ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T k n) =
      (Nat.choose T k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (T - k) *
        ((Nat.choose T n : ℝ) * (p : ℝ) ^ n * (1 - (p : ℝ)) ^ (T - n)) := by
  rw [stateEvent_def]; exact prod_blockMeasure_blockCount_eq T k n p

/-- Strictly positive probability mass of `stateEvent T k n` for `k, n ≤ T` and `0 < p < 1`. -/
theorem stateEvent_measureReal_pos {T k n : ℕ} (hkT : k ≤ T) (hnT : n ≤ T)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    0 < ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T k n) := by
  rw [stateEvent_measureReal_eq]
  have hck : (0 : ℝ) < Nat.choose T k := Nat.cast_pos.mpr (Nat.choose_pos hkT)
  have hcn : (0 : ℝ) < Nat.choose T n := Nat.cast_pos.mpr (Nat.choose_pos hnT)
  have hq : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1; positivity

@[reducible] private noncomputable def prodBlockMeasure (T : ℕ) (p : unitInterval) :=
  (blockMeasure T p).prod (blockMeasure T p)
private lemma stateCondExp_of_setIntegral {T k n : ℕ} {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {F : (Fin T → Bool) → (Fin T → Bool) → ℝ} {c : ℝ}
    (h : ∫ pair in stateEvent T k n, F pair.1 pair.2 ∂(prodBlockMeasure T p) =
      (prodBlockMeasure T p).real (stateEvent T k n) * c)
    (hkT : k ≤ T := by omega) (hnT : n ≤ T := by omega) : stateCondExp T k n p F = c := by
  rw [stateCondExp_def, h, mul_div_cancel_left₀ c (stateEvent_measureReal_pos hkT hnT hp0 hp1).ne']

/-- Finite state-space partition of any two-period expectation over `0 ≤ k, n ≤ T`. -/
theorem integral_prod_blockMeasure_eq_sum_stateEvent (T : ℕ) (p : unitInterval)
    (F : (Fin T → Bool) → (Fin T → Bool) → ℝ) :
    ∫ pair, F pair.1 pair.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      ∑ k ∈ Finset.Iic T, ∑ n ∈ Finset.Iic T,
        ∫ pair in stateEvent T k n, F pair.1 pair.2
          ∂((blockMeasure T p).prod (blockMeasure T p)) := by
  set μ₂ := (blockMeasure T p).prod (blockMeasure T p)
  rw [integral_fintype Integrable.of_finite]
  have hterm : ∀ k n, ∫ pair in stateEvent T k n, F pair.1 pair.2 ∂μ₂ =
      ∑ pair : (Fin T → Bool) × (Fin T → Bool), if blockCount pair.1 = k ∧ blockCount pair.2 = n
        then μ₂.real {pair} • F pair.1 pair.2 else 0 := fun k n ↦ by
    let S := Finset.univ.filter fun pair : (Fin T → Bool) × (Fin T → Bool) ↦
      blockCount pair.1 = k ∧ blockCount pair.2 = n
    have hset : stateEvent T k n = (S : Set _) := by ext pair; simp [S, stateEvent_def]
    rw [hset, setIntegral_finset S Integrable.of_finite.integrableOn, Finset.sum_filter]
  simp_rw [hterm, Finset.sum_comm (s := Finset.Iic T) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun pair _ ↦ ?_
  have hk : blockCount pair.1 ∈ Finset.Iic T := Finset.mem_Iic.mpr (blockCount_le pair.1)
  have hn : blockCount pair.2 ∈ Finset.Iic T := Finset.mem_Iic.mpr (blockCount_le pair.2)
  have hsplit : ∀ k n, (if blockCount pair.1 = k ∧ blockCount pair.2 = n then
        μ₂.real {pair} • F pair.1 pair.2 else 0) = if blockCount pair.1 = k then
        if blockCount pair.2 = n then μ₂.real {pair} • F pair.1 pair.2 else 0 else 0 :=
    fun k n ↦ by by_cases h1 : blockCount pair.1 = k <;> simp [h1]
  simp_rw [hsplit, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_ite_eq, ite_eq_left hk, Finset.sum_ite_eq, ite_eq_left hn]

/-- Factorization of the unnormalized integral over `stateEvent T k n` into state probability times
uniform double average over `compSimplex k T` and `compSimplex n T`, valid for all `p ∈ [0, 1]`. -/
theorem setIntegral_stateEvent_comp {T k n : ℕ} (hkT : k ≤ T) (hnT : n ≤ T) (p : unitInterval)
    (F : (Fin T → Bool) → (Fin T → Bool) → ℝ) (G : (Fin k → ℕ) → (Fin n → ℕ) → ℝ)
    (hFG : ∀ b₁ (hb₁ : blockCount b₁ = k) b₂ (hb₂ : blockCount b₂ = n),
      F b₁ b₂ = G (blockEquivComp k T hkT ⟨b₁, hb₁⟩).1 (blockEquivComp n T hnT ⟨b₂, hb₂⟩).1) :
    ∫ pair in stateEvent T k n, F pair.1 pair.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T k n) *
        ((∑ y ∈ compSimplex k T, ∑ x ∈ compSimplex n T, G y x) /
          ((Nat.choose T k : ℝ) * (Nat.choose T n : ℝ))) := by
  let μ := blockMeasure T p; let μ₂ := μ.prod μ
  let S₁ : Finset (Fin T → Bool) := Finset.univ.filter fun b ↦ blockCount b = k
  let S₂ : Finset (Fin T → Bool) := Finset.univ.filter fun b ↦ blockCount b = n
  have hset : stateEvent T k n =
      ((S₁ ×ˢ S₂ : Finset ((Fin T → Bool) × (Fin T → Bool))) : Set _) := by
    ext ⟨b₁, b₂⟩; simp [S₁, S₂, stateEvent_def]
  nth_rw 1 [hset]
  rw [setIntegral_finset (S₁ ×ˢ S₂) Integrable.of_finite.integrableOn, Finset.sum_product]
  have hprod_sing : ∀ b₁ b₂ : Fin T → Bool, μ₂.real {(b₁, b₂)} = μ.real {b₁} * μ.real {b₂} :=
    fun b₁ b₂ ↦ by rw [show ({(b₁, b₂)} : Set _) = {b₁} ×ˢ {b₂} from
      Set.singleton_prod_singleton.symm, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def]
  have h1 : ∑ b₁ ∈ S₁, ∑ b₂ ∈ S₂, μ₂.real {(b₁, b₂)} • F b₁ b₂ =
      ∑ b₁ : {b : Fin T → Bool // blockCount b = k}, (blockMeasure T p).real {b₁.1} *
        ∑ b₂ : {b : Fin T → Bool // blockCount b = n}, (blockMeasure T p).real {b₂.1} *
          G (blockEquivComp k T hkT b₁).1 (blockEquivComp n T hnT b₂).1 := by
    rw [Finset.sum_subtype S₁ (p := fun b ↦ blockCount b = k) (by simp [S₁])]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.sum_subtype S₂ (p := fun b ↦ blockCount b = n) (by simp [S₂]), Finset.mul_sum]
    exact Finset.sum_congr rfl fun b₂ _ ↦ by
      rw [smul_eq_mul, hprod_sing, hFG b₁.1 b₁.2 b₂.1 b₂.2, mul_assoc]
  rw [h1]; simp_rw [fun b₁ : {b : Fin T → Bool // blockCount b = k} ↦
    sum_blockMeasure_comp hnT p fun x ↦ G (blockEquivComp k T hkT b₁).1 x.1]
  rw [sum_blockMeasure_comp hkT p fun y ↦
      (Nat.choose T n : ℝ) * (p : ℝ) ^ n * (1 - (p : ℝ)) ^ (T - n) *
        ((∑ x : compSimplex n T, G y.1 x.1) / (Nat.choose T n : ℝ)), stateEvent_measureReal_eq]
  have hsub : (∑ y : compSimplex k T, (Nat.choose T n : ℝ) * (p : ℝ) ^ n * (1 - (p : ℝ)) ^ (T - n)
        * ((∑ x : compSimplex n T, G y.1 x.1) / (Nat.choose T n : ℝ))) =
      (Nat.choose T n : ℝ) * (p : ℝ) ^ n * (1 - (p : ℝ)) ^ (T - n) *
        ((∑ y ∈ compSimplex k T, ∑ x ∈ compSimplex n T, G y x) / (Nat.choose T n : ℝ)) := by
    rw [← Finset.mul_sum, ← Finset.sum_div]; congr 2; rw [← Finset.sum_coe_sort (compSimplex k T)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_coe_sort (compSimplex n T) _
  have hck : (0 : ℝ) < Nat.choose T k := Nat.cast_pos.mpr (Nat.choose_pos hkT)
  have hcn : (0 : ℝ) < Nat.choose T n := Nat.cast_pos.mpr (Nat.choose_pos hnT)
  rw [hsub]; field_simp [hck.ne', hcn.ne']

private lemma setIntegral_stateEvent_const {T k n : ℕ} (p : unitInterval)
    {F : (Fin T → Bool) → (Fin T → Bool) → ℝ} {c : ℝ}
    (hF : ∀ b₁ b₂, blockCount b₁ = k → blockCount b₂ = n → F b₁ b₂ = c)
    (hkT : k ≤ T := by omega) (hnT : n ≤ T := by omega) :
    ∫ pair in stateEvent T k n, F pair.1 pair.2 ∂(prodBlockMeasure T p) =
      (prodBlockMeasure T p).real (stateEvent T k n) * c := by
  rw [setIntegral_stateEvent_comp hkT hnT p F (fun _ _ ↦ c) fun b₁ hb₁ b₂ hb₂ ↦ hF b₁ b₂ hb₁ hb₂]
  simp only [Finset.sum_const, compSimplex_card, nsmul_eq_mul]
  have hck : (0 : ℝ) < Nat.choose T k := Nat.cast_pos.mpr (Nat.choose_pos hkT)
  have hcn : (0 : ℝ) < Nat.choose T n := Nat.cast_pos.mpr (Nat.choose_pos hnT)
  field_simp [hck.ne', hcn.ne']
private lemma setIntegral_stateEvent_zero_left {T n : ℕ} (hnT : n ≤ T) (p : unitInterval)
    {F : (Fin T → Bool) → (Fin T → Bool) → ℝ} (G : (Fin n → ℕ) → ℝ)
    (hF : ∀ b₁, blockCount b₁ = 0 → ∀ b₂ (hb₂ : blockCount b₂ = n),
      F b₁ b₂ = G (blockEquivComp n T hnT ⟨b₂, hb₂⟩).1) :
    ∫ pair in stateEvent T 0 n, F pair.1 pair.2 ∂(prodBlockMeasure T p) =
      (prodBlockMeasure T p).real (stateEvent T 0 n) *
        ((∑ x ∈ compSimplex n T, G x) / (Nat.choose T n : ℝ)) := by
  rw [setIntegral_stateEvent_comp (Nat.zero_le T) hnT p F (fun _ x ↦ G x)
    fun b₁ hb₁ b₂ hb₂ ↦ hF b₁ hb₁ b₂ hb₂]; simp [compSimplex_zero]
private lemma setIntegral_stateEvent_zero_right {T k : ℕ} (hkT : k ≤ T) (p : unitInterval)
    {F : (Fin T → Bool) → (Fin T → Bool) → ℝ} (G : (Fin k → ℕ) → ℝ)
    (hF : ∀ b₁ (hb₁ : blockCount b₁ = k) b₂, blockCount b₂ = 0 →
      F b₁ b₂ = G (blockEquivComp k T hkT ⟨b₁, hb₁⟩).1) :
    ∫ pair in stateEvent T k 0, F pair.1 pair.2 ∂(prodBlockMeasure T p) =
      (prodBlockMeasure T p).real (stateEvent T k 0) *
        ((∑ y ∈ compSimplex k T, G y) / (Nat.choose T k : ℝ)) := by
  rw [setIntegral_stateEvent_comp hkT (Nat.zero_le T) p F (fun y _ ↦ G y)
    fun b₁ hb₁ b₂ hb₂ ↦ hF b₁ hb₁ b₂ hb₂]; simp [compSimplex_zero]
private lemma compSimplex_avg_prev_a {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) :
    (∑ y ∈ compSimplex k T, ((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ))) /
        (Nat.choose T k : ℝ) = (2 * (T : ℝ) - (k : ℝ) + 1) / ((k : ℝ) + 1) := by
  rw [Finset.sum_add_distrib, add_div, compSimplex_avg_coord hkT, compSimplex_avg_remTime hkT]
  field_simp; ring
private lemma compSimplex_avg_affine_prev {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) (c₁ c₂ c₀ : ℝ) :
    (∑ y ∈ compSimplex k T,
        (c₁ * ((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ)) +
          c₂ * (remTime T y : ℝ) + c₀)) / (Nat.choose T k : ℝ) =
      c₁ * ((2 * (T : ℝ) - (k : ℝ) + 1) / ((k : ℝ) + 1)) +
        c₂ * (((T : ℝ) - (k : ℝ)) / ((k : ℝ) + 1)) + c₀ := by
  have hck : (0 : ℝ) < Nat.choose T k := Nat.cast_pos.mpr (Nat.choose_pos hkT)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, compSimplex_card, nsmul_eq_mul, add_div, add_div, mul_div_assoc,
    mul_div_assoc, compSimplex_avg_prev_a hk hkT, compSimplex_avg_remTime hkT,
    mul_div_cancel_left₀ c₀ hck.ne']
private lemma compSimplex_avg_remTime_ne_zero {n T : ℕ} (hn : 1 ≤ n) (hnT : n ≤ T) :
    (∑ x ∈ compSimplex n T, if remTime T x ≠ 0 then (1 : ℝ) else 0) / (Nat.choose T n : ℝ) =
      ((T : ℝ) - (n : ℝ)) / (T : ℝ) := by
  have hT : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le hn hnT)
  have hposC : (0 : ℝ) < Nat.choose T n := Nat.cast_pos.mpr (Nat.choose_pos hnT)
  have hpart : (∑ x ∈ compSimplex n T, if remTime T x ≠ 0 then (1 : ℝ) else 0) =
      (Nat.choose T n : ℝ) - (((compSimplex n T).filter fun x ↦ remTime T x = 0).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum, ← compSimplex_card n T, Finset.card_eq_sum_ones,
      Nat.cast_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : remTime T x = 0 <;>
      [rw [ite_eq_right (not_not.mpr h), ite_eq_left h]; rw [ite_eq_left h, ite_eq_right h]] <;>
      norm_num
  rw [hpart, sub_div, div_self hposC.ne', compSimplex_prob_remTime_zero hn hnT]; field_simp [hT.ne']
private lemma compSimplex_double_avg_add {k n T : ℕ} (A B : (Fin k → ℕ) → (Fin n → ℕ) → ℝ) :
    (∑ y ∈ compSimplex k T, ∑ x ∈ compSimplex n T, (A y x + B y x)) /
        ((Nat.choose T k : ℝ) * (Nat.choose T n : ℝ)) =
      (∑ y ∈ compSimplex k T, ∑ x ∈ compSimplex n T, A y x) /
        ((Nat.choose T k : ℝ) * (Nat.choose T n : ℝ)) +
      (∑ y ∈ compSimplex k T, ∑ x ∈ compSimplex n T, B y x) /
        ((Nat.choose T k : ℝ) * (Nat.choose T n : ℝ)) := by
  rw [← add_div, ← Finset.sum_add_distrib]
  exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib)
private lemma compSimplex_avg_ite_remTime {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    (f : (Fin k → ℕ) → ℝ) :
    (∑ y ∈ compSimplex k T, ∑ x ∈ compSimplex 1 T,
        if x 0 < T ∧ remTime T y ≠ 0 then f y else 0) /
        ((Nat.choose T k : ℝ) * (Nat.choose T 1 : ℝ)) =
      (((T : ℝ) - 1) / (T : ℝ)) *
        ((∑ y ∈ compSimplex k T, if remTime T y ≠ 0 then f y else 0) / (Nat.choose T k : ℝ)) := by
  have hfac : (∑ y ∈ compSimplex k T, ∑ x ∈ compSimplex 1 T,
        if x 0 < T ∧ remTime T y ≠ 0 then f y else 0) =
      (∑ x ∈ compSimplex 1 T, if remTime T x ≠ 0 then (1 : ℝ) else 0) *
        (∑ y ∈ compSimplex k T, if remTime T y ≠ 0 then f y else 0) := by
    rw [Finset.sum_comm, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hlt : x 0 < T ↔ remTime T x ≠ 0 := by
      have hle := le_of_mem_compSimplex hx 0; rw [remTime_def, Fin.sum_univ_one]; omega
    by_cases hx0 : remTime T x ≠ 0
    · by_cases hy0 : remTime T y ≠ 0
      · rw [ite_eq_left ⟨hlt.mpr hx0, hy0⟩, ite_eq_left hx0, ite_eq_left hy0, one_mul]
      · rw [ite_eq_right fun h ↦ hy0 h.2, ite_eq_right hy0, mul_zero]
    · rw [ite_eq_right fun h ↦ hx0 (hlt.mp h.1), ite_eq_right hx0, zero_mul]
  rw [hfac, mul_comm (Nat.choose T k : ℝ), mul_div_mul_comm,
    compSimplex_avg_remTime_ne_zero le_rfl (le_trans hk hkT), Nat.cast_one]

/-- Exact conditional expectation of an interior trapezoid `Q_i` (`3 ≤ i ≤ n`) over
`compSimplex n T`. -/
theorem compSimplex_avg_trapezoid {n T : ℕ} (hn : 2 ≤ n) (hnT : n ≤ T) (j : Fin (n - 2)) :
    (∑ x ∈ compSimplex n T, (x ⟨j.1 + 2, by omega⟩ : ℝ) *
        (2 * (x ⟨j.1 + 1, by omega⟩ : ℝ) + 1 + (x ⟨j.1 + 2, by omega⟩ : ℝ)) / 2) /
        (Nat.choose T n : ℝ) =
      2 * ((T : ℝ) + 1) * ((T : ℝ) + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hne : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ ⟨j.1 + 2, by omega⟩ := by simp [Fin.ext_iff]
  have hexp : ∑ x ∈ compSimplex n T, (x ⟨j.1 + 2, by omega⟩ : ℝ) *
        (2 * (x ⟨j.1 + 1, by omega⟩ : ℝ) + 1 + (x ⟨j.1 + 2, by omega⟩ : ℝ)) / 2 =
      (∑ x ∈ compSimplex n T, (x ⟨j.1 + 1, by omega⟩ : ℝ) * (x ⟨j.1 + 2, by omega⟩ : ℝ)) +
        (1 / 2 : ℝ) * (∑ x ∈ compSimplex n T, (x ⟨j.1 + 2, by omega⟩ : ℝ)) +
        (1 / 2 : ℝ) * (∑ x ∈ compSimplex n T, (x ⟨j.1 + 2, by omega⟩ : ℝ) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, add_div, add_div, mul_div_assoc, mul_div_assoc, compSimplex_avg_mul hnT hne,
    compSimplex_avg_coord hnT, compSimplex_avg_sq hnT]; field_simp; ring

private lemma compSimplex_avg_quad_coord {n T : ℕ} (hnT : n ≤ T) (i : Fin n) (c : ℝ) :
    (∑ x ∈ compSimplex n T, (x i : ℝ) * (2 * c + 1 + (x i : ℝ)) / 2) / (Nat.choose T n : ℝ) =
      ((T : ℝ) + 1) * (c * ((n : ℝ) + 2) + (T : ℝ) + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hexp : ∑ x ∈ compSimplex n T, (x i : ℝ) * (2 * c + 1 + (x i : ℝ)) / 2 =
      (c + 1 / 2) * (∑ x ∈ compSimplex n T, (x i : ℝ)) +
        (1 / 2 : ℝ) * (∑ x ∈ compSimplex n T, (x i : ℝ) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, add_div, mul_div_assoc, mul_div_assoc, compSimplex_avg_coord hnT,
    compSimplex_avg_sq hnT]; field_simp; ring
@[reducible] private noncomputable def areaGeTwoFun {n : ℕ} (hn : 2 ≤ n) (T : ℕ) (a b : ℝ)
    (x : Fin n → ℕ) : ℝ :=
  (x ⟨0, by omega⟩ : ℝ) * (2 * a + 1 + (x ⟨0, by omega⟩ : ℝ)) / 2 +
    (x ⟨1, by omega⟩ : ℝ) * (2 * b + 2 * (x ⟨0, by omega⟩ : ℝ) + 1 + (x ⟨1, by omega⟩ : ℝ)) / 2 +
    (∑ j : Fin (n - 2), (x ⟨j.1 + 2, by omega⟩ : ℝ) *
      (2 * (x ⟨j.1 + 1, by omega⟩ : ℝ) + 1 + (x ⟨j.1 + 2, by omega⟩ : ℝ)) / 2) +
    (remTime T x : ℝ) * (2 * (x ⟨n - 1, by omega⟩ : ℝ) + 1 + (remTime T x : ℝ)) / 2
private lemma compSimplex_avg_area_ge_two {n T : ℕ} (hn : 2 ≤ n) (hnT : n ≤ T) (a b : ℝ) :
    (∑ x ∈ compSimplex n T, areaGeTwoFun hn T a b x) / (Nat.choose T n : ℝ) =
      ((T : ℝ) + 1) *
          ((a + b) * ((n : ℝ) + 2) + 2 * (n : ℝ) * (T : ℝ) + 2 * (n : ℝ) + (T : ℝ) - 2) /
        (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  set d := ((n : ℝ) + 1) * ((n : ℝ) + 2)
  have h2 : (∑ x ∈ compSimplex n T, (x ⟨1, by omega⟩ : ℝ) *
        (2 * b + 2 * (x ⟨0, by omega⟩ : ℝ) + 1 + (x ⟨1, by omega⟩ : ℝ)) / 2) /
      (Nat.choose T n : ℝ) = ((T : ℝ) + 1) * (b * ((n : ℝ) + 2) + 2 * (T : ℝ) + 4) / d := by
    have hsplit : ∑ x ∈ compSimplex n T, (x ⟨1, by omega⟩ : ℝ) *
          (2 * b + 2 * (x ⟨0, by omega⟩ : ℝ) + 1 + (x ⟨1, by omega⟩ : ℝ)) / 2 =
        (∑ x ∈ compSimplex n T, (x ⟨0, by omega⟩ : ℝ) * (x ⟨1, by omega⟩ : ℝ)) +
          ∑ x ∈ compSimplex n T,
            (x ⟨1, by omega⟩ : ℝ) * (2 * b + 1 + (x ⟨1, by omega⟩ : ℝ)) / 2 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, add_div, compSimplex_avg_mul hnT hne01, compSimplex_avg_quad_coord hnT]
    dsimp only [d]; field_simp; ring
  have h3 : (∑ x ∈ compSimplex n T, ∑ j : Fin (n - 2), (x ⟨j.1 + 2, by omega⟩ : ℝ) *
        (2 * (x ⟨j.1 + 1, by omega⟩ : ℝ) + 1 + (x ⟨j.1 + 2, by omega⟩ : ℝ)) / 2) /
      (Nat.choose T n : ℝ) = 2 * ((n : ℝ) - 2) * ((T : ℝ) + 1) * ((T : ℝ) + 2) / d := by
    rw [Finset.sum_comm, Finset.sum_div]; simp_rw [compSimplex_avg_trapezoid hn hnT]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn]
    dsimp only [d]; field_simp; ring
  have h4 : (∑ x ∈ compSimplex n T,
        (remTime T x : ℝ) * (2 * (x ⟨n - 1, by omega⟩ : ℝ) + 1 + (remTime T x : ℝ)) / 2) /
      (Nat.choose T n : ℝ) = 2 * ((T : ℝ) + 1) * ((T : ℝ) - (n : ℝ)) / d := by
    have hexp : ∑ x ∈ compSimplex n T,
          (remTime T x : ℝ) * (2 * (x ⟨n - 1, by omega⟩ : ℝ) + 1 + (remTime T x : ℝ)) / 2 =
        (∑ x ∈ compSimplex n T, (x ⟨n - 1, by omega⟩ : ℝ) * (remTime T x : ℝ)) +
          (1 / 2 : ℝ) * (∑ x ∈ compSimplex n T, (remTime T x : ℝ)) +
          (1 / 2 : ℝ) * (∑ x ∈ compSimplex n T, (remTime T x : ℝ) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, add_div, add_div, mul_div_assoc, mul_div_assoc,
      compSimplex_avg_last_mul_remTime (by omega) hnT, compSimplex_avg_remTime hnT,
      compSimplex_avg_remTime_sq hnT]; dsimp only [d]; field_simp; ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    add_div, add_div, add_div, compSimplex_avg_quad_coord hnT, h2, h3, h4]
  dsimp only [d]; field_simp; ring
@[reducible] private noncomputable def peakGeTwoFun {n : ℕ} (hn : 2 ≤ n) (c₀ c₁ : ℝ)
    (x : Fin n → ℕ) : ℝ :=
  c₀ + c₁ * (x ⟨0, by omega⟩ : ℝ) + (x ⟨1, by omega⟩ : ℝ) +
    ∑ j : Fin (n - 2), ((x ⟨j.1 + 1, by omega⟩ : ℝ) + (x ⟨j.1 + 2, by omega⟩ : ℝ))
private lemma compSimplex_avg_peak_ge_two {n T : ℕ} (hn : 2 ≤ n) (hnT : n ≤ T) (c₀ c₁ : ℝ) :
    (∑ x ∈ compSimplex n T, peakGeTwoFun hn c₀ c₁ x) / (Nat.choose T n : ℝ) =
      c₀ + (c₁ + 2 * (n : ℝ) - 3) * ((T : ℝ) + 1) / ((n : ℝ) + 1) := by
  have hcn : (0 : ℝ) < Nat.choose T n := Nat.cast_pos.mpr (Nat.choose_pos hnT)
  have htail : (∑ x ∈ compSimplex n T, ∑ j : Fin (n - 2),
      ((x ⟨j.1 + 1, by omega⟩ : ℝ) + (x ⟨j.1 + 2, by omega⟩ : ℝ))) / (Nat.choose T n : ℝ) =
      2 * ((n : ℝ) - 2) * ((T : ℝ) + 1) / ((n : ℝ) + 1) := by
    rw [Finset.sum_comm, Finset.sum_div]
    simp_rw [Finset.sum_add_distrib, add_div, compSimplex_avg_coord hnT]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn]
    ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, compSimplex_card, nsmul_eq_mul,
    add_div, add_div, add_div, mul_div_cancel_left₀ c₀ hcn.ne', mul_div_assoc,
    compSimplex_avg_coord hnT, compSimplex_avg_coord hnT, htail]; field_simp; ring

/-! #### 3A. Unnormalized Set Integrals and Conditional Expectations for AoI Area `Q` -/

/-- Unnormalized set integral of `blockArea` on `stateEvent T 0 0`. -/
theorem setIntegral_blockArea_zero_zero {T : ℕ} (hT : 0 < T) (p : unitInterval) :
    ∫ z in stateEvent T 0 0, blockArea T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T 0 0) *
        ((T : ℝ) * (3 * (T : ℝ) + 1) / 2) :=
  setIntegral_stateEvent_const p fun _ _ hb₁ hb₂ ↦ blockArea_zero_zero hT hb₁ hb₂

/-- Conditional expectation `E[Q | (0, 0)] = T * (3 * T + 1) / 2`. -/
theorem stateCondExp_blockArea_zero_zero {T : ℕ} (hT : 0 < T) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    stateCondExp T 0 0 p (blockArea T) = (T : ℝ) * (3 * (T : ℝ) + 1) / 2 :=
  stateCondExp_of_setIntegral hp0 hp1 (setIntegral_blockArea_zero_zero hT p)

/-- Unnormalized set integral of `blockArea` on `stateEvent T 0 1`. -/
theorem setIntegral_blockArea_zero_one {T : ℕ} (hT : 1 ≤ T) (p : unitInterval) :
    ∫ z in stateEvent T 0 1, blockArea T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T 0 1) *
        ((T : ℝ) * (3 * (T : ℝ) + 1) / 2) :=
  setIntegral_stateEvent_const p fun _ _ hb₁ hb₂ ↦ blockArea_zero_one hT hb₁ hb₂

/-- Conditional expectation `E[Q | (0, 1)] = T * (3 * T + 1) / 2`. -/
theorem stateCondExp_blockArea_zero_one {T : ℕ} (hT : 1 ≤ T) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    stateCondExp T 0 1 p (blockArea T) = (T : ℝ) * (3 * (T : ℝ) + 1) / 2 :=
  stateCondExp_of_setIntegral hp0 hp1 (setIntegral_blockArea_zero_one hT p)

/-- Unnormalized set integral of `blockArea` on `stateEvent T 0 n` (`2 ≤ n ≤ T`). -/
theorem setIntegral_blockArea_zero_ge_two {n T : ℕ} (hn : 2 ≤ n) (hnT : n ≤ T) (p : unitInterval) :
    ∫ z in stateEvent T 0 n, blockArea T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T 0 n) *
        (((T : ℝ) + 1) * (-2 + 5 * (T : ℝ) + (n : ℝ) * (2 + 4 * (T : ℝ))) /
          (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
  rw [setIntegral_stateEvent_zero_left hnT p (areaGeTwoFun hn T (T : ℝ) (T : ℝ))
      (fun _ hb₁ _ hb₂ ↦ blockArea_zero_ge_two hn hnT hb₁ hb₂),
    compSimplex_avg_area_ge_two hn hnT (T : ℝ) (T : ℝ)]; congr 1; field_simp; ring

/-- Conditional expectation `E[Q | (0, n)]` for `2 ≤ n ≤ T`. -/
theorem stateCondExp_blockArea_zero_ge_two {n T : ℕ} (hn : 2 ≤ n) (hnT : n ≤ T)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    stateCondExp T 0 n p (blockArea T) =
      ((T : ℝ) + 1) * (-2 + 5 * (T : ℝ) + (n : ℝ) * (2 + 4 * (T : ℝ))) /
        (((n : ℝ) + 1) * ((n : ℝ) + 2)) :=
  stateCondExp_of_setIntegral hp0 hp1 (setIntegral_blockArea_zero_ge_two hn hnT p)

/-- Unnormalized set integral of `blockArea` on `stateEvent T k 0` (`1 ≤ k ≤ T`). -/
theorem setIntegral_blockArea_pos_zero {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) (p : unitInterval) :
    ∫ z in stateEvent T k 0, blockArea T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T k 0) *
        ((T : ℝ) * (3 + 5 * (T : ℝ) + (k : ℝ) * ((T : ℝ) - 1)) / (2 * ((k : ℝ) + 1))) := by
  rw [setIntegral_stateEvent_zero_right hkT p
    (fun y ↦ (T : ℝ) * ((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ)) +
      0 * (remTime T y : ℝ) + (T : ℝ) * ((T : ℝ) + 1) / 2)
    (fun b₁ hb₁ b₂ hb₂ ↦ by rw [blockArea_pos_zero hk hkT hb₁ hb₂]; ring),
    compSimplex_avg_affine_prev hk hkT]; congr 1; field_simp; ring

/-- Conditional expectation `E[Q | (k, 0)]` for `1 ≤ k ≤ T`. -/
theorem stateCondExp_blockArea_pos_zero {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    stateCondExp T k 0 p (blockArea T) =
      (T : ℝ) * (3 + 5 * (T : ℝ) + (k : ℝ) * ((T : ℝ) - 1)) / (2 * ((k : ℝ) + 1)) :=
  stateCondExp_of_setIntegral hp0 hp1 (setIntegral_blockArea_pos_zero hk hkT p)

/-- Unnormalized set integral of `blockArea` on `stateEvent T k 1` (`1 ≤ k ≤ T`). -/
theorem setIntegral_blockArea_pos_one {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) (p : unitInterval) :
    ∫ z in stateEvent T k 1, blockArea T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T k 1) *
        (((4 + (k : ℝ)) * (T : ℝ) ^ 2 - ((k : ℝ) - 3) * (T : ℝ) + 1) /
          (2 * ((k : ℝ) + 1))) := by
  have hT1 : 1 ≤ T := le_trans hk hkT
  have hc1 : (0 : ℝ) < Nat.choose T 1 := Nat.cast_pos.mpr (Nat.choose_pos hT1)
  rw [setIntegral_stateEvent_comp hkT hT1 p (blockArea T)
    (fun y x ↦ (y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) * (x 0 : ℝ) +
      ((T : ℝ) * (remTime T y : ℝ) + (T : ℝ) * ((T : ℝ) + 1) / 2))
    fun b₁ hb₁ b₂ hb₂ ↦ by rw [blockArea_pos_one hk hkT hb₁ hb₂]; ring]
  congr 1; rw [mul_comm (Nat.choose T k : ℝ), ← div_div, Finset.sum_div]
  have hinner : ∀ y : Fin k → ℕ,
      (∑ x ∈ compSimplex 1 T, ((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) * (x 0 : ℝ) +
        ((T : ℝ) * (remTime T y : ℝ) + (T : ℝ) * ((T : ℝ) + 1) / 2))) / (Nat.choose T 1 : ℝ) =
      (((T : ℝ) + 1) / 2) * ((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ)) +
        (((T : ℝ) - 1) / 2) * (remTime T y : ℝ) + (T : ℝ) * ((T : ℝ) + 1) / 2 := fun y ↦ by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, compSimplex_card,
      nsmul_eq_mul, add_div, mul_div_assoc, compSimplex_avg_coord hT1 0,
      mul_div_cancel_left₀ _ hc1.ne']; ring
  simp_rw [hinner]; rw [compSimplex_avg_affine_prev hk hkT]; field_simp; ring

/-- Conditional expectation `E[Q | (k, 1)]` for `1 ≤ k ≤ T`. -/
theorem stateCondExp_blockArea_pos_one {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    stateCondExp T k 1 p (blockArea T) =
      ((4 + (k : ℝ)) * (T : ℝ) ^ 2 - ((k : ℝ) - 3) * (T : ℝ) + 1) / (2 * ((k : ℝ) + 1)) :=
  stateCondExp_of_setIntegral hp0 hp1 (setIntegral_blockArea_pos_one hk hkT p)

/-- Unnormalized set integral of `blockArea` on `stateEvent T k n` (`1 ≤ k ≤ T`, `2 ≤ n ≤ T`). -/
theorem setIntegral_blockArea_pos_ge_two {k n T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    (hn : 2 ≤ n) (hnT : n ≤ T) (p : unitInterval) :
    ∫ z in stateEvent T k n, blockArea T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T k n) *
        (((T : ℝ) + 1) * ((k : ℝ) * (2 * (n : ℝ) * (T : ℝ) + (T : ℝ) - 6) +
            (n : ℝ) * (5 * (T : ℝ) + 3) + 7 * (T : ℝ)) /
          (((k : ℝ) + 1) * ((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
  rw [setIntegral_stateEvent_comp hkT hnT p (blockArea T)
    (fun y ↦ areaGeTwoFun hn T ((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ))
      (remTime T y : ℝ)) fun _ hb₁ _ hb₂ ↦ blockArea_pos_ge_two hk hkT hn hnT hb₁ hb₂]
  congr 1; rw [mul_comm (Nat.choose T k : ℝ), ← div_div, Finset.sum_div]
  simp_rw [compSimplex_avg_area_ge_two hn hnT]; set d := ((n : ℝ) + 1) * ((n : ℝ) + 2)
  have hlin : ∀ a r : ℝ, ((T : ℝ) + 1) *
        ((a + r) * ((n : ℝ) + 2) + 2 * (n : ℝ) * (T : ℝ) + 2 * (n : ℝ) + (T : ℝ) - 2) / d =
      (((T : ℝ) + 1) * ((n : ℝ) + 2) / d) * a + (((T : ℝ) + 1) * ((n : ℝ) + 2) / d) * r +
        ((T : ℝ) + 1) * (2 * (n : ℝ) * (T : ℝ) + 2 * (n : ℝ) + (T : ℝ) - 2) / d :=
    fun _ _ ↦ by ring
  simp_rw [hlin]; rw [compSimplex_avg_affine_prev hk hkT]; dsimp only [d]; field_simp; ring

/-- Conditional expectation `E[Q | (k, n)]` for `1 ≤ k ≤ T` and `2 ≤ n ≤ T`. -/
theorem stateCondExp_blockArea_pos_ge_two {k n T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    (hn : 2 ≤ n) (hnT : n ≤ T) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    stateCondExp T k n p (blockArea T) =
      ((T : ℝ) + 1) * ((k : ℝ) * (2 * (n : ℝ) * (T : ℝ) + (T : ℝ) - 6) +
          (n : ℝ) * (5 * (T : ℝ) + 3) + 7 * (T : ℝ)) /
        (((k : ℝ) + 1) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) :=
  stateCondExp_of_setIntegral hp0 hp1 (setIntegral_blockArea_pos_ge_two hk hkT hn hnT p)

/-! #### 3B. Unnormalized Set Integrals and Conditional Expectations for Valid Count `V` -/

/-- Unnormalized set integral of `blockValidCount` on `stateEvent T 0 0`. -/
theorem setIntegral_blockValidCount_zero_zero {T : ℕ} (hT : 0 < T) (p : unitInterval) :
    ∫ z in stateEvent T 0 0, blockValidCount T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p))
      = ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T 0 0) * 1 :=
  setIntegral_stateEvent_const p fun _ _ hb₁ hb₂ ↦ blockValidCount_zero_zero hT hb₁ hb₂
/-- Conditional expectation `E[V | (0, 0)] = 1`. -/
theorem stateCondExp_blockValidCount_zero_zero {T : ℕ} (hT : 0 < T) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) : stateCondExp T 0 0 p (blockValidCount T) = 1 :=
  stateCondExp_of_setIntegral hp0 hp1 (setIntegral_blockValidCount_zero_zero hT p)
/-- Unnormalized set integral of `blockValidCount` on `stateEvent T 0 1`. -/
theorem setIntegral_blockValidCount_zero_one {T : ℕ} (hT : 1 ≤ T) (p : unitInterval) :
    ∫ z in stateEvent T 0 1, blockValidCount T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p))
      = ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T 0 1) * 1 :=
  setIntegral_stateEvent_const p fun _ _ hb₁ hb₂ ↦ blockValidCount_zero_one hT hb₁ hb₂
/-- Conditional expectation `E[V | (0, 1)] = 1`. -/
theorem stateCondExp_blockValidCount_zero_one {T : ℕ} (hT : 1 ≤ T) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) : stateCondExp T 0 1 p (blockValidCount T) = 1 :=
  stateCondExp_of_setIntegral hp0 hp1 (setIntegral_blockValidCount_zero_one hT p)
/-- Unnormalized set integral of `blockValidCount` on `stateEvent T 0 n` (`2 ≤ n ≤ T`). -/
theorem setIntegral_blockValidCount_zero_ge_two {n T : ℕ} (hn : 2 ≤ n) (hnT : n ≤ T)
    (p : unitInterval) :
    ∫ z in stateEvent T 0 n, blockValidCount T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p))
      = ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T 0 n) * ((n : ℝ) - 1) :=
  setIntegral_stateEvent_const p fun _ _ hb₁ hb₂ ↦ blockValidCount_zero_ge_two hn hnT hb₁ hb₂
/-- Conditional expectation `E[V | (0, n)] = n - 1` for `2 ≤ n ≤ T`. -/
theorem stateCondExp_blockValidCount_zero_ge_two {n T : ℕ} (hn : 2 ≤ n) (hnT : n ≤ T)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    stateCondExp T 0 n p (blockValidCount T) = (n : ℝ) - 1 :=
  stateCondExp_of_setIntegral hp0 hp1 (setIntegral_blockValidCount_zero_ge_two hn hnT p)
/-- Unnormalized set integral of `blockValidCount` on `stateEvent T k 0` (`1 ≤ k ≤ T`). -/
theorem setIntegral_blockValidCount_pos_zero {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    (p : unitInterval) :
    ∫ z in stateEvent T k 0, blockValidCount T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p))
      = ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T k 0) * 1 :=
  setIntegral_stateEvent_const p fun _ _ hb₁ hb₂ ↦ blockValidCount_pos_zero hk hkT hb₁ hb₂
/-- Conditional expectation `E[V | (k, 0)] = 1` for `1 ≤ k ≤ T`. -/
theorem stateCondExp_blockValidCount_pos_zero {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    stateCondExp T k 0 p (blockValidCount T) = 1 :=
  stateCondExp_of_setIntegral hp0 hp1 (setIntegral_blockValidCount_pos_zero hk hkT p)
/-- Unnormalized set integral of `blockValidCount` on `stateEvent T k 1` (`1 ≤ k ≤ T`). -/
theorem setIntegral_blockValidCount_pos_one {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    (p : unitInterval) :
    ∫ z in stateEvent T k 1, blockValidCount T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p))
      = ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T k 1) *
        (2 - 1 / (T : ℝ) - (k : ℝ) * ((T : ℝ) - 1) / (T : ℝ) ^ 2) := by
  have hT1 : 1 ≤ T := le_trans hk hkT
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hck : (0 : ℝ) < Nat.choose T k := Nat.cast_pos.mpr (Nat.choose_pos hkT)
  have hc1 : (0 : ℝ) < Nat.choose T 1 := Nat.cast_pos.mpr (Nat.choose_pos hT1)
  rw [setIntegral_stateEvent_comp hkT hT1 p (blockValidCount T)
    (fun y x ↦ 1 + if x 0 < T ∧ remTime T y ≠ 0 then (1 : ℝ) else 0)
    fun _ hb₁ _ hb₂ ↦ blockValidCount_pos_one hk hkT hb₁ hb₂]
  congr 1; rw [compSimplex_double_avg_add, compSimplex_avg_ite_remTime hk hkT,
    compSimplex_avg_remTime_ne_zero hk hkT]
  simp only [Finset.sum_const, compSimplex_card, nsmul_eq_mul, mul_one,
    div_self (mul_ne_zero hck.ne' hc1.ne')]; field_simp [hTne]; ring
/-- Exact conditional expectation `E[V | (k, 1)] = 2 - 1 / T - k * (T - 1) / T ^ 2`. -/
theorem stateCondExp_blockValidCount_pos_one {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    stateCondExp T k 1 p (blockValidCount T) =
      2 - 1 / (T : ℝ) - (k : ℝ) * ((T : ℝ) - 1) / (T : ℝ) ^ 2 :=
  stateCondExp_of_setIntegral hp0 hp1 (setIntegral_blockValidCount_pos_one hk hkT p)
/-- Unnormalized set integral of `blockValidCount` on `stateEvent T k n` (`1 ≤ k, 2 ≤ n ≤ T`). -/
theorem setIntegral_blockValidCount_pos_ge_two {k n T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    (hn : 2 ≤ n) (hnT : n ≤ T) (p : unitInterval) :
    ∫ z in stateEvent T k n, blockValidCount T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p))
      = ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T k n) * (n : ℝ) :=
  setIntegral_stateEvent_const p fun _ _ hb₁ hb₂ ↦ blockValidCount_pos_ge_two hk hkT hn hnT hb₁ hb₂
/-- Conditional expectation `E[V | (k, n)] = n` for `1 ≤ k ≤ T` and `2 ≤ n ≤ T`. -/
theorem stateCondExp_blockValidCount_pos_ge_two {k n T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    (hn : 2 ≤ n) (hnT : n ≤ T) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    stateCondExp T k n p (blockValidCount T) = (n : ℝ) :=
  stateCondExp_of_setIntegral hp0 hp1 (setIntegral_blockValidCount_pos_ge_two hk hkT hn hnT p)

/-! #### 3C. Unnormalized Set Integrals and Conditional Expectations for Peak AoI Sum `A` -/

/-- Unnormalized set integral of `blockPeakSum` on `stateEvent T 0 0`. -/
theorem setIntegral_blockPeakSum_zero_zero {T : ℕ} (hT : 0 < T) (p : unitInterval) :
    ∫ z in stateEvent T 0 0, blockPeakSum T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T 0 0) * (2 * (T : ℝ)) :=
  setIntegral_stateEvent_const p fun _ _ hb₁ hb₂ ↦ blockPeakSum_zero_zero hT hb₁ hb₂
/-- Conditional expectation `E[A | (0, 0)] = 2 * T`. -/
theorem stateCondExp_blockPeakSum_zero_zero {T : ℕ} (hT : 0 < T) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) : stateCondExp T 0 0 p (blockPeakSum T) = 2 * (T : ℝ) :=
  stateCondExp_of_setIntegral hp0 hp1 (setIntegral_blockPeakSum_zero_zero hT p)
/-- Unnormalized set integral of `blockPeakSum` on `stateEvent T 0 1`. -/
theorem setIntegral_blockPeakSum_zero_one {T : ℕ} (hT : 1 ≤ T) (p : unitInterval) :
    ∫ z in stateEvent T 0 1, blockPeakSum T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T 0 1) * (2 * (T : ℝ)) :=
  setIntegral_stateEvent_const p fun _ _ hb₁ hb₂ ↦ blockPeakSum_zero_one hT hb₁ hb₂
/-- Conditional expectation `E[A | (0, 1)] = 2 * T`. -/
theorem stateCondExp_blockPeakSum_zero_one {T : ℕ} (hT : 1 ≤ T) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) : stateCondExp T 0 1 p (blockPeakSum T) = 2 * (T : ℝ) :=
  stateCondExp_of_setIntegral hp0 hp1 (setIntegral_blockPeakSum_zero_one hT p)
/-- Unnormalized set integral of `blockPeakSum` on `stateEvent T 0 n` (`2 ≤ n ≤ T`). -/
theorem setIntegral_blockPeakSum_zero_ge_two {n T : ℕ} (hn : 2 ≤ n) (hnT : n ≤ T)
    (p : unitInterval) :
    ∫ z in stateEvent T 0 n, blockPeakSum T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T 0 n) *
        ((T : ℝ) + 2 * ((n : ℝ) - 1) * ((T : ℝ) + 1) / ((n : ℝ) + 1)) := by
  rw [setIntegral_stateEvent_zero_left hnT p (peakGeTwoFun hn (T : ℝ) 1)
      (fun _ hb₁ _ hb₂ ↦ by rw [blockPeakSum_zero_ge_two hn hnT hb₁ hb₂]; ring),
    compSimplex_avg_peak_ge_two hn hnT]; congr 1; field_simp; ring
/-- Conditional expectation `E[A | (0, n)] = T + 2 * (n - 1) * (T + 1) / (n + 1)` (`2 ≤ n ≤ T`). -/
theorem stateCondExp_blockPeakSum_zero_ge_two {n T : ℕ} (hn : 2 ≤ n) (hnT : n ≤ T)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    stateCondExp T 0 n p (blockPeakSum T) =
      (T : ℝ) + 2 * ((n : ℝ) - 1) * ((T : ℝ) + 1) / ((n : ℝ) + 1) :=
  stateCondExp_of_setIntegral hp0 hp1 (setIntegral_blockPeakSum_zero_ge_two hn hnT p)
/-- Unnormalized set integral of `blockPeakSum` on `stateEvent T k 0` (`1 ≤ k ≤ T`). -/
theorem setIntegral_blockPeakSum_pos_zero {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    (p : unitInterval) :
    ∫ z in stateEvent T k 0, blockPeakSum T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T k 0) *
        (((k : ℝ) * ((T : ℝ) - 1) + 3 * (T : ℝ) + 1) / ((k : ℝ) + 1)) := by
  rw [setIntegral_stateEvent_zero_right hkT p
    (fun y ↦ 1 * ((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ)) +
      0 * (remTime T y : ℝ) + (T : ℝ))
    (fun _ hb₁ _ hb₂ ↦ by rw [blockPeakSum_pos_zero hk hkT hb₁ hb₂]; ring),
    compSimplex_avg_affine_prev hk hkT]; congr 1; field_simp; ring
/-- Conditional expectation `E[A | (k, 0)]` for `1 ≤ k ≤ T`. -/
theorem stateCondExp_blockPeakSum_pos_zero {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    stateCondExp T k 0 p (blockPeakSum T) =
      ((k : ℝ) * ((T : ℝ) - 1) + 3 * (T : ℝ) + 1) / ((k : ℝ) + 1) :=
  stateCondExp_of_setIntegral hp0 hp1 (setIntegral_blockPeakSum_pos_zero hk hkT p)
/-- Unnormalized set integral of `blockPeakSum` on `stateEvent T k 1` (`1 ≤ k ≤ T`). -/
theorem setIntegral_blockPeakSum_pos_one {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    (p : unitInterval) :
    ∫ z in stateEvent T k 1, blockPeakSum T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T k 1) *
        (((3 * (T : ℝ) - 1) * (3 * (T : ℝ) + 1 + (k : ℝ) * ((T : ℝ) - 1))) /
            (2 * (T : ℝ) * ((k : ℝ) + 1)) -
          ((T : ℝ) - 1) / (2 * (T : ℝ)) - (k : ℝ) * ((T : ℝ) - 1) / (T : ℝ)) := by
  have hT1 : 1 ≤ T := le_trans hk hkT
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hck : (0 : ℝ) < Nat.choose T k := Nat.cast_pos.mpr (Nat.choose_pos hkT)
  have hc1 : (0 : ℝ) < Nat.choose T 1 := Nat.cast_pos.mpr (Nat.choose_pos hT1)
  rw [setIntegral_stateEvent_comp hkT hT1 p (blockPeakSum T)
    (fun y x ↦ (((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ)) + (x 0 : ℝ)) +
      if x 0 < T ∧ remTime T y ≠ 0 then (remTime T y : ℝ) + (T : ℝ) else 0)
    fun _ hb₁ _ hb₂ ↦ blockPeakSum_pos_one hk hkT hb₁ hb₂]
  congr 1
  rw [compSimplex_double_avg_add, compSimplex_double_avg_add, compSimplex_avg_ite_remTime hk hkT]
  have hy_sum : (∑ y ∈ compSimplex k T,
      if remTime T y ≠ 0 then (remTime T y : ℝ) + (T : ℝ) else 0) =
      (∑ y ∈ compSimplex k T, (remTime T y : ℝ)) +
        (T : ℝ) * ∑ y ∈ compSimplex k T, if remTime T y ≠ 0 then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy0 : remTime T y = 0
    · rw [ite_eq_right (not_not.mpr hy0), ite_eq_right (not_not.mpr hy0), hy0]; simp
    · rw [ite_eq_left hy0, ite_eq_left hy0, mul_one]
  simp_rw [Finset.sum_const, compSimplex_card, nsmul_eq_mul]
  have h1 : (∑ y ∈ compSimplex k T, (Nat.choose T 1 : ℝ) *
      ((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ))) /
      ((Nat.choose T k : ℝ) * (Nat.choose T 1 : ℝ)) =
      (2 * (T : ℝ) - (k : ℝ) + 1) / ((k : ℝ) + 1) := by
    rw [← Finset.mul_sum, mul_comm (Nat.choose T k : ℝ), mul_div_mul_left _ _ hc1.ne',
      compSimplex_avg_prev_a hk hkT]
  rw [h1, mul_div_mul_left _ _ hck.ne', compSimplex_avg_coord hT1 0, hy_sum,
    add_div (∑ y ∈ compSimplex k T, (remTime T y : ℝ)), mul_div_assoc, compSimplex_avg_remTime hkT,
    compSimplex_avg_remTime_ne_zero hk hkT]; simp only [Nat.cast_one]; field_simp [hTne]; ring
/-- Exact conditional expectation `E[A | (k, 1)]` for `1 ≤ k ≤ T`. -/
theorem stateCondExp_blockPeakSum_pos_one {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    stateCondExp T k 1 p (blockPeakSum T) =
      ((3 * (T : ℝ) - 1) * (3 * (T : ℝ) + 1 + (k : ℝ) * ((T : ℝ) - 1))) /
          (2 * (T : ℝ) * ((k : ℝ) + 1)) -
        ((T : ℝ) - 1) / (2 * (T : ℝ)) - (k : ℝ) * ((T : ℝ) - 1) / (T : ℝ) :=
  stateCondExp_of_setIntegral hp0 hp1 (setIntegral_blockPeakSum_pos_one hk hkT p)

/-- Unnormalized set integral of `blockPeakSum` on `stateEvent T k n` (`1 ≤ k, 2 ≤ n ≤ T`). -/
theorem setIntegral_blockPeakSum_pos_ge_two {k n T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    (hn : 2 ≤ n) (hnT : n ≤ T) (p : unitInterval) :
    ∫ z in stateEvent T k n, blockPeakSum T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      ((blockMeasure T p).prod (blockMeasure T p)).real (stateEvent T k n) *
        (((k : ℝ) * ((2 * (n : ℝ) - 1) * (T : ℝ) - 3) + (n : ℝ) * (5 * (T : ℝ) + 3) +
          2 * (T : ℝ)) / (((k : ℝ) + 1) * ((n : ℝ) + 1))) := by
  rw [setIntegral_stateEvent_comp hkT hnT p (blockPeakSum T)
    (fun y ↦ peakGeTwoFun hn (((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ)) +
        (remTime T y : ℝ)) 2)
    fun _ hb₁ _ hb₂ ↦ by rw [blockPeakSum_pos_ge_two hk hkT hn hnT hb₁ hb₂]; ring]
  congr 1; rw [mul_comm (Nat.choose T k : ℝ), ← div_div, Finset.sum_div]
  simp_rw [compSimplex_avg_peak_ge_two hn hnT]
  have hlin : ∀ a r : ℝ, (a + r) + (2 + 2 * (n : ℝ) - 3) * ((T : ℝ) + 1) / ((n : ℝ) + 1) =
      1 * a + 1 * r + (2 * (n : ℝ) - 1) * ((T : ℝ) + 1) / ((n : ℝ) + 1) := fun _ _ ↦ by ring
  simp_rw [hlin]; rw [compSimplex_avg_affine_prev hk hkT]; field_simp; ring

/-- Conditional expectation `E[A | (k, n)]` for `1 ≤ k ≤ T` and `2 ≤ n ≤ T`. -/
theorem stateCondExp_blockPeakSum_pos_ge_two {k n T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    (hn : 2 ≤ n) (hnT : n ≤ T) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    stateCondExp T k n p (blockPeakSum T) =
      ((k : ℝ) * ((2 * (n : ℝ) - 1) * (T : ℝ) - 3) + (n : ℝ) * (5 * (T : ℝ) + 3) +
        2 * (T : ℝ)) / (((k : ℝ) + 1) * ((n : ℝ) + 1)) :=
  stateCondExp_of_setIntegral hp0 hp1 (setIntegral_blockPeakSum_pos_ge_two hk hkT hn hnT p)

/-! #### 3D. Concrete Counterexamples Witnessing Statement Discrepancies -/

/-- At `T = 3, k = 1, p = 1/2`, `E[V | (1, 1)] = 13 / 9`, refuting `2 - 1 / T = 5 / 3`. -/
theorem stateCondExp_blockValidCount_pos_one_counterexample :
    stateCondExp 3 1 1 ⟨1 / 2, by norm_num⟩ (blockValidCount 3) = 13 / 9 ∧
      (13 / 9 : ℝ) ≠ 2 - 1 / (3 : ℝ) := by
  rw [stateCondExp_blockValidCount_pos_one le_rfl (by decide) (by norm_num) (by norm_num)]; norm_num

/-- At `T = 3, k = 1, p = 1/2`, `E[A | (1, 1)] = 7`, refuting `8`. -/
theorem stateCondExp_blockPeakSum_pos_one_counterexample :
    stateCondExp 3 1 1 ⟨1 / 2, by norm_num⟩ (blockPeakSum 3) = 7 ∧ (7 : ℝ) ≠ 8 := by
  rw [stateCondExp_blockPeakSum_pos_one le_rfl (by decide) (by norm_num) (by norm_num)]; norm_num

/-- Concrete `T = 3` witnesses for the intermediate `Q_i` (`2 ≠ 1`) and `(0, 2)` (`41 / 3 ≠ 83 / 6`)
area displays. -/
theorem compSimplex_avg_trapezoid_counterexample :
    ((∑ x ∈ compSimplex 3 3, (x 2 : ℝ) * (2 * (x 1 : ℝ) + 1 + (x 2 : ℝ)) / 2) /
        (Nat.choose 3 3 : ℝ) = 2 ∧
      (2 : ℝ) ≠ ((3 : ℝ) + 1) * ((3 : ℝ) + 2) / (((3 : ℝ) + 1) * ((3 : ℝ) + 2))) ∧
    (stateCondExp 3 0 2 ⟨1 / 2, by norm_num⟩ (blockArea 3) = 41 / 3 ∧ (41 / 3 : ℝ) ≠
      (-(2 : ℝ) ^ 2 + 2 * (8 * (3 : ℝ) ^ 2 + 13 * 3 + 2) + 10 * (3 : ℝ) ^ 2 + 8 * 3 - 4) /
        (2 * (2 + 1) * (2 + 2))) := by
  have htrap := compSimplex_avg_trapezoid (n := 3) (T := 3) (by decide) le_rfl ⟨0, by decide⟩
  have harea := stateCondExp_blockArea_zero_ge_two (n := 2) (T := 3) le_rfl (by decide)
    (p := ⟨1 / 2, by norm_num⟩) (by norm_num) (by norm_num)
  refine ⟨⟨?_, by norm_num⟩, ⟨?_, by norm_num⟩⟩
  · exact (congrArg (· / _) (Finset.sum_congr rfl fun x _ ↦ rfl)).trans (htrap.trans (by norm_num))
  · rw [harea]; norm_num

end Papers.arxiv_2412_08277
