module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghada Almashaqbeh, Sixia Chen, Alexander
   Russell, "Competitive Policies for Online Collateral Maintenance", arXiv:2406.17121,
   https://arxiv.org/abs/2406.17121. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2406_17121.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Threshold Algorithm `A_η` in the General Collateral Model

Formalizes Section 4 (*The General Collateral Model*) of Ghada Almashaqbeh, Sixia Chen, and
Alexander Russell, *"Competitive Policies for Online Collateral Maintenance"* (`arXiv:2406.17121`).

## Main definitions

- `thresholdSchedule`, `thresholdAlg`: the online threshold policy `A_η` (`main.tex:876-886`),
  which settles every arriving transaction that fits in currently available collateral and flushes
  committed collateral in complete `η * C` chunks whenever committed collateral reaches `η * C`
  (coinciding identically with single `η * C` flushes whenever `T ≤ η * C`).
- `etaRatio`: the competitive-ratio function of `A_η` in `Gen^{C;τ}_{T;p}`.
- `optimalEta`: the optimal threshold `η* = √((τ / (p * C)) * (1 - T / C))` (`main.tex:1006`).

## Main results

- `thresholdSchedule_flushAmt_eq_of_le`: on the paper's domain `T ≤ η * C`, `thresholdAlg` flushes
  literally `η * C` whenever committed collateral reaches `η * C` and `0` otherwise.
- `thresholdAlg_value_bound` (**Lemma 1**, `main.tex:893-896`): `OPT ≤ (C / (C - ηC - T)) · A_η`
  in `Gen^C_T` for `0 < η < 1 - T / C`.
- `thresholdAlg_profit_competitive` (**Theorem 6**, `main.tex:958-965`): `A_η` is
  `etaRatio C T p τ η`-competitive in `Gen^{C;τ}_{T;p}` for `τ / (p * C) < η < 1 - T / C`.
- `hasDerivAt_etaRatio_optimal`, `etaRatio_optimal_min`, `etaRatio_optimal_eq`,
  `thresholdAlg_optimal_eta_competitive` (**Theorem 7**, `main.tex:999-1017`): `η*` is the unique
  minimizer of `etaRatio` on `(β, 1 - T / C)` and achieves competitive ratio
  `(1 - β) / (√(1 - T / C) - √β)^2` whenever `β = τ / (p * C) < 1 - T / C`.
- `thresholdAlg_not_profit_competitive_at_beta`,
  `thresholdAlg_not_profit_competitive_of_gt_one_sub`,
  `thresholdAlg_optimal_eta_not_competitive`: Formalization-Notes counterexamples showing the
  necessity of the domain conditions `β < η < 1 - T / C` in Theorem 6 and `β < 1 - T / C` in
  Theorem 7.
-/

public section

namespace Papers.arxiv_2406_17121

/-! ### Construction of the Online Threshold Policy `A_η` -/

section ThresholdAlg

private noncomputable def thresholdHist (C η : ℝ) (F : ℕ) (tx : List ℝ) :
    ℕ → (ℕ → Bool) × (ℕ → ℝ)
  | 0 => (fun _ => false, fun _ => 0)
  | t + 1 =>
    let prev := thresholdHist C η F tx t
    if h : t < tx.length then
      let v := tx[t]
      let settledBefore :=
        ∑ i ∈ Finset.range t, if prev.1 i then (if hi : i < tx.length then tx[i] else 0) else 0
      let flushedBefore := ∑ i ∈ Finset.range t, prev.2 i
      let returnedBefore := ∑ i ∈ Finset.range t with i + F < t, prev.2 i
      let avail := C - settledBefore + returnedBefore
      let comm := settledBefore - flushedBefore
      let doSettle : Bool := decide (v ≤ avail)
      let comm' := comm + if doSettle then v else 0
      let amt : ℝ :=
        if 0 < η * C ∧ η * C ≤ comm' then
          (Nat.floor (comm' / (η * C)) : ℝ) * (η * C)
        else 0
      (Function.update prev.1 t doSettle, Function.update prev.2 t amt)
    else prev

private theorem thresholdHist_stable (C η : ℝ) (F : ℕ) (tx : List ℝ) {m n i : ℕ}
    (him : i < m) (hmn : m ≤ n) :
    (thresholdHist C η F tx n).1 i = (thresholdHist C η F tx m).1 i ∧
    (thresholdHist C η F tx n).2 i = (thresholdHist C η F tx m).2 i := by
  induction hmn with
  | refl => exact ⟨rfl, rfl⟩
  | @step k hmk ih =>
    have hle : m ≤ k := hmk
    have hne : i ≠ k := by omega
    simp only [thresholdHist]
    by_cases hk : k < tx.length
    · rw [dite_eq_left hk]
      simp only [Function.update_of_ne hne]
      exact ih
    · rw [dite_eq_right hk]
      exact ih

private theorem thresholdHist_take_congr (C η : ℝ) (F : ℕ) {tx₁ tx₂ : List ℝ} {m : ℕ}
    (h₁ : m ≤ tx₁.length) (h₂ : m ≤ tx₂.length) (htake : tx₁.take m = tx₂.take m) :
    ∀ t ≤ m, thresholdHist C η F tx₁ t = thresholdHist C η F tx₂ t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro htm
    have hprev := ih (by omega)
    have ht1 : t < tx₁.length := by omega
    have ht2 : t < tx₂.length := by omega
    have hget : ∀ i : ℕ, (hi : i < m) → tx₁[i]'(by omega) = tx₂[i]'(by omega) := by
      intro i hi
      have h1 : (tx₁.take m)[i]'(by simp [List.length_take]; omega) = tx₁[i]'(by omega) :=
        List.getElem_take
      have h2 : (tx₂.take m)[i]'(by simp [List.length_take]; omega) = tx₂[i]'(by omega) :=
        List.getElem_take
      rw [← h1, ← h2]
      simp only [htake]
    simp only [thresholdHist, ht1, ht2, ↓reduceDIte]
    rw [hprev]
    have hv : tx₁[t]'ht1 = tx₂[t]'ht2 := hget t (by omega)
    have hset : (∑ i ∈ Finset.range t,
          if (thresholdHist C η F tx₂ t).1 i then
            (if hi : i < tx₁.length then tx₁[i]'hi else 0) else 0) =
        ∑ i ∈ Finset.range t,
          if (thresholdHist C η F tx₂ t).1 i then
            (if hi : i < tx₂.length then tx₂[i]'hi else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      have hi1 : i < tx₁.length := by omega
      have hi2 : i < tx₂.length := by omega
      simp only [hi1, hi2, ↓reduceDIte, hget i (by omega)]
    rw [hv, hset]

/-- The general collateral schedule produced by the threshold algorithm `A_η` (`main.tex:876-886`)
on transaction sequence `tx`. At each slot `t`, `A_η` settles `tx[t]` iff `tx[t] ≤ available`,
and then if committed collateral `R'` reaches `η * C`, flushes `⌊R' / (η * C)⌋ * (η * C)` in a
single flush (which equals `η * C` identically whenever `T ≤ η * C`). -/
noncomputable def thresholdSchedule (C η : ℝ) (F : ℕ) (tx : List ℝ) : GenSchedule tx.length where
  settled t := (thresholdHist C η F tx tx.length).1 t.val
  flushAmt t := (thresholdHist C η F tx tx.length).2 t.val

private theorem thresholdSchedule_settled_eq_hist (C η : ℝ) (F : ℕ) (tx : List ℝ)
    {t m : ℕ} (ht : t < m) (hm : m ≤ tx.length) :
    (thresholdSchedule C η F tx).settled ⟨t, by omega⟩ = (thresholdHist C η F tx m).1 t :=
  (thresholdHist_stable C η F tx ht hm).1

private theorem thresholdSchedule_flushAmt_eq_hist (C η : ℝ) (F : ℕ) (tx : List ℝ)
    {t m : ℕ} (ht : t < m) (hm : m ≤ tx.length) :
    (thresholdSchedule C η F tx).flushAmt ⟨t, by omega⟩ = (thresholdHist C η F tx m).2 t :=
  (thresholdHist_stable C η F tx ht hm).2

private theorem genSettledBefore_eq_sum (tx : List ℝ) (s : GenSchedule tx.length) (t : ℕ) :
    genSettledBefore tx s t = ∑ i : Fin tx.length with i.val < t, genStepVal tx s i := by
  have h := genSettledBefore_sub_eq_sum tx s (Nat.zero_le t)
  simp only [genSettledBefore_zero, sub_zero, Nat.zero_le, true_and] at h
  exact h

private theorem genFlushedBefore_eq_sum (tx : List ℝ) (s : GenSchedule tx.length) (t : ℕ) :
    genFlushedBefore tx s t = ∑ i : Fin tx.length with i.val < t, s.flushAmt i := by
  have h := genFlushedBefore_sub_eq_sum tx s (Nat.zero_le t)
  simp only [genFlushedBefore_zero, sub_zero, Nat.zero_le, true_and] at h
  exact h

private theorem genReturnedBefore_eq_sum (F : ℕ) (tx : List ℝ) (s : GenSchedule tx.length)
    (t : ℕ) :
    genReturnedBefore F tx s t = ∑ i : Fin tx.length with i.val + F < t, s.flushAmt i := by
  have h1 := genReturnedBefore_add_genInFlight F tx s t
  rw [genFlushedBefore_eq_sum, genInFlight_eq_sum] at h1
  have h2 : (∑ i : Fin tx.length with i.val + F < t, s.flushAmt i) +
      (∑ i : Fin tx.length with i.val < t ∧ t ≤ i.val + F, s.flushAmt i) =
      ∑ i : Fin tx.length with i.val < t, s.flushAmt i := by
    have hret : (Finset.univ.filter fun i : Fin tx.length => i.val + F < t) =
        (Finset.univ.filter fun i : Fin tx.length => i.val < t).filter
          (fun i : Fin tx.length => i.val + F < t) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hinf : (Finset.univ.filter fun i : Fin tx.length => i.val < t ∧ t ≤ i.val + F) =
        (Finset.univ.filter fun i : Fin tx.length => i.val < t).filter
          (fun i : Fin tx.length => ¬(i.val + F < t)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rw [hret, hinf]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  linarith

private theorem genReturnedBefore_zero_delay (tx : List ℝ) (s : GenSchedule tx.length) (t : ℕ) :
    genReturnedBefore 0 tx s t = genFlushedBefore tx s t := by
  rw [genReturnedBefore_eq_sum, genFlushedBefore_eq_sum]
  simp only [add_zero]

private theorem threshold_sum_congr_settled (C η : ℝ) (F : ℕ) (tx : List ℝ) {t : ℕ}
    (ht : t ≤ tx.length) :
    (∑ i ∈ Finset.range t,
      if (thresholdHist C η F tx t).1 i then
        (if hi : i < tx.length then tx[i]'hi else 0) else 0) =
      genSettledBefore tx (thresholdSchedule C η F tx) t := by
  rw [genSettledBefore_eq_sum]
  symm
  refine Finset.sum_nbij Fin.val
    (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi)
    (fun a _ b _ hab => Fin.ext hab)
    (fun j hj => by
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      refine ⟨⟨j, by omega⟩, ?_, rfl⟩
      simp [hj])
    (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [i.isLt, ↓reduceDIte, genStepVal_eq, Fin.getElem_fin]
      rw [thresholdSchedule_settled_eq_hist C η F tx hi ht])

private theorem threshold_sum_congr_flushed (C η : ℝ) (F : ℕ) (tx : List ℝ) {t : ℕ}
    (ht : t ≤ tx.length) :
    (∑ i ∈ Finset.range t, (thresholdHist C η F tx t).2 i) =
      genFlushedBefore tx (thresholdSchedule C η F tx) t := by
  rw [genFlushedBefore_eq_sum]
  symm
  refine Finset.sum_nbij Fin.val
    (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi)
    (fun a _ b _ hab => Fin.ext hab)
    (fun j hj => by
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      refine ⟨⟨j, by omega⟩, ?_, rfl⟩
      simp [hj])
    (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact thresholdSchedule_flushAmt_eq_hist C η F tx hi ht)

private theorem threshold_sum_congr_returned (C η : ℝ) (F : ℕ) (tx : List ℝ) {t : ℕ}
    (ht : t ≤ tx.length) :
    (∑ i ∈ Finset.range t with i + F < t, (thresholdHist C η F tx t).2 i) =
      genReturnedBefore F tx (thresholdSchedule C η F tx) t := by
  rw [genReturnedBefore_eq_sum]
  symm
  refine Finset.sum_nbij Fin.val
    (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi⟩)
    (fun a _ b _ hab => Fin.ext hab)
    (fun j hj => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨⟨j, by omega⟩, ?_, rfl⟩
      simp [hj.2])
    (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact thresholdSchedule_flushAmt_eq_hist C η F tx (by omega) ht)

/-- Settlement rule of `thresholdSchedule`: `A_η` settles slot `t` iff `tx[t]` fits in currently
available collateral (`main.tex:881-883`). -/
theorem thresholdSchedule_settled (C η : ℝ) (F : ℕ) (tx : List ℝ) (t : Fin tx.length) :
    (thresholdSchedule C η F tx).settled t =
      decide (tx[t] ≤ genAvailable C F tx (thresholdSchedule C η F tx) t.val) := by
  have h1 := thresholdSchedule_settled_eq_hist C η F tx (Nat.lt_succ_self t.val) t.isLt
  rw [show (⟨t.val, _⟩ : Fin tx.length) = t from Fin.ext rfl] at h1
  rw [h1]
  simp only [thresholdHist, t.isLt, ↓reduceDIte, Function.update_self]
  rw [threshold_sum_congr_settled C η F tx t.isLt.le,
    threshold_sum_congr_returned C η F tx t.isLt.le, genAvailable_eq]
  rfl

/-- Flush rule of `thresholdSchedule`: immediately after the settlement step at slot `t`, if
`0 < η * C` and committed collateral `R'` reaches `η * C`, `A_η` flushes
`⌊R' / (η * C)⌋ * (η * C)` (otherwise `0`). -/
theorem thresholdSchedule_flushAmt (C η : ℝ) (F : ℕ) (tx : List ℝ) (t : Fin tx.length) :
    (thresholdSchedule C η F tx).flushAmt t =
      if 0 < η * C ∧
          η * C ≤ genCommitted tx (thresholdSchedule C η F tx) t.val +
            genStepVal tx (thresholdSchedule C η F tx) t then
        (Nat.floor ((genCommitted tx (thresholdSchedule C η F tx) t.val +
            genStepVal tx (thresholdSchedule C η F tx) t) / (η * C)) : ℝ) * (η * C)
      else 0 := by
  have h1 := thresholdSchedule_flushAmt_eq_hist C η F tx (Nat.lt_succ_self t.val) t.isLt
  rw [show (⟨t.val, _⟩ : Fin tx.length) = t from Fin.ext rfl] at h1
  rw [h1]
  simp only [thresholdHist, t.isLt, ↓reduceDIte, Function.update_self]
  rw [threshold_sum_congr_settled C η F tx t.isLt.le,
    threshold_sum_congr_flushed C η F tx t.isLt.le,
    threshold_sum_congr_returned C η F tx t.isLt.le]
  have hset : decide (tx[t.val] ≤
        C - genSettledBefore tx (thresholdSchedule C η F tx) t.val +
          genReturnedBefore F tx (thresholdSchedule C η F tx) t.val) =
      (thresholdSchedule C η F tx).settled t := by
    rw [thresholdSchedule_settled, genAvailable_eq]
    rfl
  rw [hset, genCommitted_eq, genStepVal_eq]
  rfl

/-- `thresholdSchedule` produces a valid schedule on every valid transaction sequence. -/
theorem thresholdSchedule_valid {C T η : ℝ} {F : ℕ} {tx : List ℝ} (htx : IsValidTxSeq T tx) :
    ValidGenSchedule C F tx (thresholdSchedule C η F tx) := by
  have hcomm_nonneg : ∀ n : ℕ, n ≤ tx.length →
      0 ≤ genCommitted tx (thresholdSchedule C η F tx) n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ m ihm =>
      intro hm
      have hmlt : m < tx.length := by omega
      rw [genCommitted_succ_of_lt _ hmlt, thresholdSchedule_flushAmt]
      split_ifs with h
      · have hq0 : 0 ≤ (genCommitted tx (thresholdSchedule C η F tx) m +
            genStepVal tx (thresholdSchedule C η F tx) ⟨m, hmlt⟩) / (η * C) :=
          div_nonneg (h.1.le.trans h.2) h.1.le
        have hle := (le_div_iff₀ h.1).mp (Nat.floor_le hq0)
        linarith
      · have hih := ihm (by omega)
        have hstep := genStepVal_nonneg htx (thresholdSchedule C η F tx) ⟨m, hmlt⟩
        linarith
  rw [validGenSchedule_iff]
  refine ⟨fun t ht => ?_, fun t => ?_, fun t => ?_⟩
  · rw [thresholdSchedule_settled] at ht
    exact of_decide_eq_true ht
  · rw [thresholdSchedule_flushAmt]
    split_ifs with h
    · exact mul_nonneg (Nat.cast_nonneg _) h.1.le
    · exact le_rfl
  · rw [thresholdSchedule_flushAmt]
    split_ifs with h
    · have hq0 : 0 ≤ (genCommitted tx (thresholdSchedule C η F tx) t.val +
          genStepVal tx (thresholdSchedule C η F tx) t) / (η * C) :=
        div_nonneg (h.1.le.trans h.2) h.1.le
      exact (le_div_iff₀ h.1).mp (Nat.floor_le hq0)
    · have h1 := hcomm_nonneg t.val t.isLt.le
      have h2 := genStepVal_nonneg htx (thresholdSchedule C η F tx) t
      linarith

/-- The online threshold algorithm `A_η` in the general collateral model (`main.tex:876-886`). -/
noncomputable def thresholdAlg (C T : ℝ) (F : ℕ) (η : ℝ) : OnlineGenAlg C T F where
  run := thresholdSchedule C η F
  valid := fun _ htx => thresholdSchedule_valid htx
  online := fun tx₁ tx₂ t h₁ h₂ _ _ htake => by
    have h1s := thresholdSchedule_settled_eq_hist C η F tx₁ (Nat.lt_succ_self t) h₁
    have h2s := thresholdSchedule_settled_eq_hist C η F tx₂ (Nat.lt_succ_self t) h₂
    have h1f := thresholdSchedule_flushAmt_eq_hist C η F tx₁ (Nat.lt_succ_self t) h₁
    have h2f := thresholdSchedule_flushAmt_eq_hist C η F tx₂ (Nat.lt_succ_self t) h₂
    have hhist := thresholdHist_take_congr C η F h₁ h₂ htake (t + 1) le_rfl
    exact ⟨by rw [h1s, h2s, hhist], by rw [h1f, h2f, hhist]⟩

/-- Execution formula for `thresholdAlg`. -/
theorem thresholdAlg_run (C T : ℝ) (F : ℕ) (η : ℝ) (tx : List ℝ) :
    (thresholdAlg C T F η).run tx = thresholdSchedule C η F tx := by
  rfl

/-- Whenever `0 < η * C`, committed (unflushed) collateral under `thresholdSchedule` stays
strictly below `η * C` at the start of every slot. -/
theorem thresholdSchedule_committed_lt {C η : ℝ} (hηC : 0 < η * C) (F : ℕ) (tx : List ℝ)
    (t : ℕ) : genCommitted tx (thresholdSchedule C η F tx) t < η * C := by
  induction t with
  | zero => simpa using hηC
  | succ t ih =>
    by_cases ht : t < tx.length
    · rw [genCommitted_succ_of_lt _ ht, thresholdSchedule_flushAmt]
      split_ifs with h
      · set R' := genCommitted tx (thresholdSchedule C η F tx) t +
          genStepVal tx (thresholdSchedule C η F tx) ⟨t, ht⟩
        have hlt : R' / (η * C) < (Nat.floor (R' / (η * C)) : ℝ) + 1 :=
          Nat.lt_floor_add_one (R' / (η * C))
        have hmul := (div_lt_iff₀ hηC).mp hlt
        linarith
      · push Not at h
        linarith [h hηC]
    · rw [genCommitted_eq, genSettledBefore_succ, genFlushedBefore_succ,
        dite_eq_right ht, dite_eq_right ht, add_zero, add_zero, ← genCommitted_eq]
      exact ih

/-- On the paper's threshold domain `T ≤ η * C` (`main.tex:878-886`), `thresholdSchedule` flushes
literally `η * C` whenever post-settlement committed collateral reaches `η * C` and `0`
otherwise. -/
theorem thresholdSchedule_flushAmt_eq_of_le {C T η : ℝ} (hηC : 0 < η * C) (hT : T ≤ η * C)
    (F : ℕ) {tx : List ℝ} (htx : IsValidTxSeq T tx) (t : Fin tx.length) :
    (thresholdSchedule C η F tx).flushAmt t =
      if η * C ≤ genCommitted tx (thresholdSchedule C η F tx) t.val +
          genStepVal tx (thresholdSchedule C η F tx) t then
        η * C
      else 0 := by
  rw [thresholdSchedule_flushAmt]
  set R' := genCommitted tx (thresholdSchedule C η F tx) t.val +
    genStepVal tx (thresholdSchedule C η F tx) t
  by_cases hR : η * C ≤ R'
  · rw [ite_eq_left ⟨hηC, hR⟩, ite_eq_left hR]
    have hcomm := thresholdSchedule_committed_lt hηC F tx t.val
    have hstep : genStepVal tx (thresholdSchedule C η F tx) t ≤ T :=
      (genStepVal_le_tx htx _ t).trans (htx.le_max_get t)
    have hq_ge : (1 : ℝ) ≤ R' / (η * C) := (one_le_div hηC).mpr hR
    have hq_lt : R' / (η * C) < 2 := by
      rw [div_lt_iff₀ hηC]
      linarith
    have hfl : Nat.floor (R' / (η * C)) = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      norm_num
      exact ⟨hq_ge, hq_lt⟩
    rw [hfl]
    simp
  · rw [ite_eq_right (fun h => hR h.2), ite_eq_right hR]

/-- Every positive flush of `thresholdSchedule` flushes at least `η * C`, so
`genFlushes * (η * C) ≤ genValue`. -/
theorem thresholdSchedule_flushes_mul_le_value {C T η : ℝ} (hηC : 0 < η * C) (F : ℕ)
    {tx : List ℝ} (htx : IsValidTxSeq T tx) :
    (genFlushes (thresholdSchedule C η F tx) : ℝ) * (η * C) ≤
      genValue tx (thresholdSchedule C η F tx) := by
  classical
  set s := thresholdSchedule C η F tx
  have hvalid : ValidGenSchedule C F tx s := thresholdSchedule_valid htx
  have hfl_ge : ∀ t : Fin tx.length, 0 < s.flushAmt t → η * C ≤ s.flushAmt t := by
    intro t ht
    rw [thresholdSchedule_flushAmt] at ht ⊢
    split_ifs at ht ⊢ with h
    · have hq1 : (1 : ℝ) ≤ (genCommitted tx s t.val + genStepVal tx s t) / (η * C) :=
        (one_le_div h.1).mpr h.2
      have hnat1 : 1 ≤ Nat.floor ((genCommitted tx s t.val + genStepVal tx s t) / (η * C)) :=
        Nat.le_floor (by simpa using hq1)
      have hcast1 : (1 : ℝ) ≤
          (Nat.floor ((genCommitted tx s t.val + genStepVal tx s t) / (η * C)) : ℝ) := by
        exact_mod_cast hnat1
      nlinarith
    · exact absurd ht (lt_irrefl 0)
  have hsum_fl : (genFlushes s : ℝ) * (η * C) ≤ genFlushedBefore tx s tx.length := by
    rw [genFlushedBefore_length, genFlushes_eq_card]
    calc
      ((Finset.univ.filter fun t : Fin tx.length => 0 < s.flushAmt t).card : ℝ) * (η * C)
        = ∑ _t : Fin tx.length with 0 < s.flushAmt _t, (η * C) := by simp
      _ ≤ ∑ t : Fin tx.length with 0 < s.flushAmt t, s.flushAmt t :=
          Finset.sum_le_sum fun t ht => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            exact hfl_ge t ht
      _ ≤ ∑ t : Fin tx.length, s.flushAmt t :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun t _ _ => hvalid.flush_nonneg t
  have hcomm := hvalid.genCommitted_nonneg tx.length
  rw [genCommitted_eq, genSettledBefore_length] at hcomm
  linarith

end ThresholdAlg

/-! ### Lemma 1: Settled Value Bound for `A_η` in `Gen^C_T` -/

section Lemma1

private theorem genInFlight_eq_flushed_sub (F : ℕ) (tx : List ℝ) (s : GenSchedule tx.length)
    (t : ℕ) :
    genInFlight F tx s t = genFlushedBefore tx s t - genFlushedBefore tx s (t - F) := by
  rw [genFlushedBefore_sub_eq_sum tx s (Nat.sub_le t F), genInFlight_eq_sum]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- **Lemma 1** (`lemma: transaction value for eta alg`, `main.tex:893-896`):
for `0 < C`, `0 < η`, and `η < 1 - T / C`, on every valid transaction sequence `tx`,
`OPT[Gen^C_T; tx] ≤ (C / (C - η * C - T)) * A_η[Gen^C_T; tx]`. -/
theorem thresholdAlg_value_bound {C T η : ℝ} {F : ℕ} (hC : 0 < C) (hη : 0 < η)
    (hηlt : η < 1 - T / C) {tx : List ℝ} (htx : IsValidTxSeq T tx) :
    genOpt C F tx ≤
      (C / (C - η * C - T)) * genValue tx ((thresholdAlg C T F η).run tx) := by
  cases htx_nil : tx with
  | nil =>
    rw [genValue_eq_sum]
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    apply genOpt_le
    intro g _
    rw [genValue_eq_sum]
    simp
  | cons v vs =>
    rw [← htx_nil]
    have hT0 : 0 ≤ T := by
      have hlen : 0 < tx.length := by simp [htx_nil]
      exact (htx.nonneg_get ⟨0, hlen⟩).trans (htx.le_max_get ⟨0, hlen⟩)
    have hηC : 0 < η * C := mul_pos hη hC
    have hdenom : 0 < C - η * C - T := by
      have h1 : η * C < (1 - T / C) * C := mul_lt_mul_of_pos_right hηlt hC
      have h2 : (1 - T / C) * C = C - T := by field_simp
      linarith
    set α : ℝ := C / (C - η * C - T)
    have hα_ge : 1 ≤ α := (one_le_div hdenom).mpr (by linarith)
    set s := thresholdSchedule C η F tx
    rw [thresholdAlg_run]
    apply genOpt_le
    intro g hg
    have hpref : ∀ t : ℕ, t ≤ tx.length →
        genSettledBefore tx g t ≤ α * genSettledBefore tx s t := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht
        cases t with
        | zero => simp
        | succ te =>
          have hte : te < tx.length := by omega
          by_cases hset : s.settled ⟨te, hte⟩ = true
          · have hih := ih te (Nat.lt_succ_self te) (by omega)
            rw [genSettledBefore_succ, genSettledBefore_succ, dite_eq_left hte, dite_eq_left hte]
            have hs_step : genStepVal tx s ⟨te, hte⟩ = tx[te] := by
              rw [genStepVal_eq, hset]; simp
            have hg_step : genStepVal tx g ⟨te, hte⟩ ≤ tx[te] := genStepVal_le_tx htx g ⟨te, hte⟩
            have htx_nn : 0 ≤ tx[te] := htx.nonneg_get ⟨te, hte⟩
            have hmul : tx[te] ≤ α * tx[te] := by nlinarith
            nlinarith
          · have hset_f : s.settled ⟨te, hte⟩ = false := Bool.eq_false_iff.mpr hset
            have hav_lt : genAvailable C F tx s te < tx[te] := by
              have hdec := thresholdSchedule_settled C η F tx ⟨te, hte⟩
              rw [hset_f] at hdec
              exact lt_of_not_ge (of_decide_eq_false hdec.symm)
            have htx_le : tx[te] ≤ T := htx.le_max_get ⟨te, hte⟩
            let a := te - F
            have ha_lt : a < te + 1 := by omega
            have hih := ih a ha_lt (by omega)
            have hcons := genAvailable_add_genCommitted_add_genInFlight C F tx s te
            rw [genInFlight_eq_flushed_sub F tx s te] at hcons
            have htele := genSettledBefore_sub_eq_flushed_add_committed tx s a te
            have hcomm_a := thresholdSchedule_committed_lt hηC F tx a
            have hs_step0 : genStepVal tx s ⟨te, hte⟩ = 0 := by
              rw [genStepVal_eq, hset_f]; simp
            have hs_succ : genSettledBefore tx s (te + 1) = genSettledBefore tx s te := by
              rw [genSettledBefore_succ, dite_eq_left hte, hs_step0, add_zero]
            have hs_tail : C - η * C - T ≤
                genSettledBefore tx s (te + 1) - genSettledBefore tx s a := by
              linarith
            have hα_mul : C = α * (C - η * C - T) := by
              simp only [α]
              rw [div_mul_cancel₀ _ hdenom.ne']
            have hg_tail : genSettledBefore tx g (te + 1) - genSettledBefore tx g a ≤ C :=
              hg.genValue_interval_le_collateral hC.le (a := a) (b := te) (Nat.sub_le te F)
                (by omega)
            have hα_pos : 0 < α := div_pos hC hdenom
            nlinarith
    simpa only [genSettledBefore_length] using hpref tx.length le_rfl

/-- Corollary of Lemma 1: `A_η` is `C / (C - η * C - T)`-competitive in `Gen^C_T` (with additive
constant `0`). -/
theorem thresholdAlg_competitive {C T η : ℝ} {F : ℕ} (hC : 0 < C) (hη : 0 < η)
    (hηlt : η < 1 - T / C) :
    IsGenCompetitive (thresholdAlg C T F η) (C / (C - η * C - T)) := by
  rw [isGenCompetitive_iff]
  refine ⟨0, fun tx htx => ?_⟩
  rw [add_zero]
  exact thresholdAlg_value_bound hC hη hηlt htx

end Lemma1

/-! ### Theorem 6: Profit-Margin Competitive Ratio of `A_η` in `Gen^{C;τ}_{T;p}` -/

section Theorem6

/-- The competitive-ratio function of `A_η` in `Gen^{C;τ}_{T;p}` (`main.tex:963`). -/
noncomputable def etaRatio (C T p τ η : ℝ) : ℝ :=
  (1 / (1 - η - T / C)) * ((p / τ - 1 / C) / (p / τ - 1 / (η * C)))

/-- Expansion of `etaRatio`. -/
theorem etaRatio_eq (C T p τ η : ℝ) :
    etaRatio C T p τ η = (1 / (1 - η - T / C)) * ((p / τ - 1 / C) / (p / τ - 1 / (η * C))) := by
  rfl

/-- Algebraic rewrite of `etaRatio` in terms of `β = τ / (p * C)` (`main.tex:1004-1009`). -/
theorem etaRatio_eq_beta_form {C T p τ η : ℝ} (hC : C ≠ 0) (hp : p ≠ 0) (hτ : τ ≠ 0)
    (hη : η ≠ 0) :
    etaRatio C T p τ η =
      (1 - τ / (p * C)) / ((1 - η - T / C) * (1 - (τ / (p * C)) / η)) := by
  unfold etaRatio
  field_simp

/-- **Theorem 6** (`main.tex:958-965`):
for `0 < C`, `0 < p`, `0 < τ`, and `τ / (p * C) < η < 1 - T / C`, the threshold algorithm `A_η`
is `etaRatio C T p τ η`-competitive in `Gen^{C;τ}_{T;p}` (with additive constant `τ`). -/
theorem thresholdAlg_profit_competitive {C T p τ η : ℝ} {F : ℕ} (hC : 0 < C) (hp : 0 < p)
    (hτ : 0 < τ) (hβlt : τ / (p * C) < η) (hηlt : η < 1 - T / C) :
    IsGenProfitCompetitive p τ (thresholdAlg C T F η)
      ((1 / (1 - η - T / C)) * ((p / τ - 1 / C) / (p / τ - 1 / (η * C)))) := by
  have hβpos : 0 < τ / (p * C) := div_pos hτ (mul_pos hp hC)
  have hη : 0 < η := hβpos.trans hβlt
  have hηC : 0 < η * C := mul_pos hη hC
  have hmargin_alg : 0 < p - τ / (η * C) := by
    have h1 : τ < η * (p * C) := (div_lt_iff₀ (mul_pos hp hC)).mp hβlt
    have h2 : τ / (η * C) < p := (div_lt_iff₀ hηC).mpr (by linarith)
    linarith
  have hdenom : 0 < C - η * C - T := by
    have h1 : η * C < (1 - T / C) * C := mul_lt_mul_of_pos_right hηlt hC
    have h2 : (1 - T / C) * C = C - T := by field_simp
    linarith
  rw [isGenProfitCompetitive_iff]
  refine ⟨τ, fun tx htx => ?_⟩
  cases htx_nil : tx with
  | nil =>
    have hprof0 : genProfit p τ [] ((thresholdAlg C T F η).run []) = 0 := by
      rw [genProfit_eq, genValue_eq_sum, genFlushes_eq_card]
      simp
    rw [hprof0, mul_zero, zero_add]
    apply genProfitOpt_le
    intro g _
    have hg0 : genProfit p τ [] g = 0 := by
      rw [genProfit_eq, genValue_eq_sum, genFlushes_eq_card]
      simp
    linarith
  | cons v vs =>
    rw [← htx_nil]
    have hT0 : 0 ≤ T := by
      have hlen : 0 < tx.length := by simp [htx_nil]
      exact (htx.nonneg_get ⟨0, hlen⟩).trans (htx.le_max_get ⟨0, hlen⟩)
    have hη_lt1 : η < 1 := by
      have hTC0 : 0 ≤ T / C := div_nonneg hT0 hC.le
      linarith
    have hmargin_opt : 0 < p - τ / C := by
      have h1 : τ / (p * C) < 1 := hβlt.trans hη_lt1
      have h2 : τ < p * C := (div_lt_one (mul_pos hp hC)).mp h1
      have h3 : τ / C < p := (div_lt_iff₀ hC).mpr (by linarith)
      linarith
    set s := thresholdSchedule C η F tx
    have hfl_bound : (genFlushes s : ℝ) * (η * C) ≤ genValue tx s :=
      thresholdSchedule_flushes_mul_le_value hηC F htx
    have halg_lb : genValue tx s * (p - τ / (η * C)) ≤ genProfit p τ tx s := by
      rw [genProfit_eq]
      have hfl_div : (genFlushes s : ℝ) ≤ genValue tx s / (η * C) :=
        (le_div_iff₀ hηC).mpr hfl_bound
      have hmul := mul_le_mul_of_nonneg_left hfl_div hτ.le
      have heq : genValue tx s * (p - τ / (η * C)) =
          p * genValue tx s - τ * (genValue tx s / (η * C)) := by ring
      linarith
    have hval_le : genValue tx s ≤ genProfit p τ tx s / (p - τ / (η * C)) :=
      (le_div_iff₀ hmargin_alg).mpr halg_lb
    have hlem1 : genOpt C F tx ≤ (C / (C - η * C - T)) * genValue tx s := by
      simpa [thresholdAlg_run] using thresholdAlg_value_bound (F := F) hC hη hηlt htx
    have hratio_eq :
        (C / (C - η * C - T)) * (p - τ / C) / (p - τ / (η * C)) =
          (1 / (1 - η - T / C)) * ((p / τ - 1 / C) / (p / τ - 1 / (η * C))) := by
      have h1 : 1 - η - T / C ≠ 0 := by
        have : 1 - η - T / C = (C - η * C - T) / C := by field_simp
        rw [this]
        exact (div_pos hdenom hC).ne'
      have h2 : p / τ - 1 / (η * C) ≠ 0 := by
        have : p / τ - 1 / (η * C) = (p - τ / (η * C)) / τ := by field_simp
        rw [this]
        exact (div_pos hmargin_alg hτ).ne'
      field_simp [hC.ne', hτ.ne', hη.ne', hdenom.ne', hmargin_alg.ne', h1, h2]
    rw [thresholdAlg_run]
    apply genProfitOpt_le
    intro g hg
    have hg_prof := hg.genProfit_le_value_bound (p := p) hC hτ.le
    have hg_val : genValue tx g ≤ genOpt C F tx := genValue_le_genOpt hg
    have hstep1 : genValue tx g * (p - τ / C) ≤
        ((C / (C - η * C - T)) * genValue tx s) * (p - τ / C) :=
      mul_le_mul_of_nonneg_right (hg_val.trans hlem1) hmargin_opt.le
    have hcoeff_nn : 0 ≤ (C / (C - η * C - T)) * (p - τ / C) :=
      mul_nonneg (div_nonneg hC.le hdenom.le) hmargin_opt.le
    have hstep2 : ((C / (C - η * C - T)) * (p - τ / C)) * genValue tx s ≤
        ((C / (C - η * C - T)) * (p - τ / C)) * (genProfit p τ tx s / (p - τ / (η * C))) :=
      mul_le_mul_of_nonneg_left hval_le hcoeff_nn
    have halg_eq :
        ((C / (C - η * C - T)) * (p - τ / C)) * (genProfit p τ tx s / (p - τ / (η * C))) =
          ((C / (C - η * C - T)) * (p - τ / C) / (p - τ / (η * C))) * genProfit p τ tx s := by
      ring
    rw [← hratio_eq]
    linarith

end Theorem6

/-! ### Optimal Threshold `η*` and Theorem 7 -/

section Theorem7

/-- Optimal threshold `η* = √((τ / (p * C)) * (1 - T / C))` (`main.tex:1006`). -/
noncomputable def optimalEta (C T p τ : ℝ) : ℝ :=
  Real.sqrt ((τ / (p * C)) * (1 - T / C))

/-- Expansion of `optimalEta`. -/
theorem optimalEta_eq (C T p τ : ℝ) :
    optimalEta C T p τ = Real.sqrt ((τ / (p * C)) * (1 - T / C)) := by
  rfl

/-- Whenever `0 < β < 1 - T / C` (where `β = τ / (p * C)`), the optimal threshold `η*` lies
strictly in `(β, 1 - T / C)`. -/
theorem optimalEta_mem_Ioo {C T p τ : ℝ} (hC : 0 < C) (hp : 0 < p) (hτ : 0 < τ)
    (hβlt : τ / (p * C) < 1 - T / C) :
    τ / (p * C) < optimalEta C T p τ ∧ optimalEta C T p τ < 1 - T / C := by
  set β := τ / (p * C)
  set u := 1 - T / C
  have hβ0 : 0 < β := div_pos hτ (mul_pos hp hC)
  have hu0 : 0 < u := hβ0.trans hβlt
  unfold optimalEta
  constructor
  · rw [← Real.sqrt_mul_self hβ0.le]
    exact Real.sqrt_lt_sqrt (mul_nonneg hβ0.le hβ0.le) (mul_lt_mul_of_pos_left hβlt hβ0)
  · rw [← Real.sqrt_mul_self hu0.le]
    exact Real.sqrt_lt_sqrt (mul_nonneg hβ0.le hu0.le) (mul_lt_mul_of_pos_right hβlt hu0)

/-- Value of `etaRatio` at `η* = √(β * (1 - T / C))` (`main.tex:1009, 1015`). -/
theorem etaRatio_optimal_eq {C T p τ : ℝ} (hC : 0 < C) (hp : 0 < p) (hτ : 0 < τ)
    (hβlt : τ / (p * C) < 1 - T / C) :
    etaRatio C T p τ (optimalEta C T p τ) =
      (1 - τ / (p * C)) / (Real.sqrt (1 - T / C) - Real.sqrt (τ / (p * C))) ^ 2 := by
  set β := τ / (p * C)
  set u := 1 - T / C
  have hβ0 : 0 < β := div_pos hτ (mul_pos hp hC)
  have hu0 : 0 < u := hβ0.trans hβlt
  have hη_mem := optimalEta_mem_Ioo hC hp hτ hβlt
  have hη0 : 0 < optimalEta C T p τ := hβ0.trans hη_mem.1
  rw [etaRatio_eq_beta_form hC.ne' hp.ne' hτ.ne' hη0.ne']
  congr 1
  have hη_sq : (optimalEta C T p τ) ^ 2 = β * u :=
    Real.sq_sqrt (mul_nonneg hβ0.le hu0.le)
  have hsqrt_prod : optimalEta C T p τ = Real.sqrt β * Real.sqrt u := by
    rw [optimalEta_eq, Real.sqrt_mul hβ0.le]
  have hbu : β * u / optimalEta C T p τ = optimalEta C T p τ := by
    rw [div_eq_iff hη0.ne', ← sq, hη_sq]
  have hden : (1 - optimalEta C T p τ - T / C) * (1 - β / optimalEta C T p τ) =
      u + β - optimalEta C T p τ - β * u / optimalEta C T p τ := by
    have : 1 - optimalEta C T p τ - T / C = u - optimalEta C T p τ := by simp only [u]; ring
    rw [this]
    field_simp [hη0.ne']
    ring
  rw [hden, hbu, hsqrt_prod]
  have hsu : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu0.le
  have hsβ : (Real.sqrt β) ^ 2 = β := Real.sq_sqrt hβ0.le
  nlinarith

/-- First-order optimality condition (`main.tex:1001-1007`): the derivative of
`η ↦ etaRatio C T p τ η` vanishes at `η* = √(β * (1 - T / C))`. -/
theorem hasDerivAt_etaRatio_optimal {C T p τ : ℝ} (hC : 0 < C) (hp : 0 < p) (hτ : 0 < τ)
    (hβlt : τ / (p * C) < 1 - T / C) :
    HasDerivAt (etaRatio C T p τ) 0 (optimalEta C T p τ) := by
  set β := τ / (p * C)
  set u := 1 - T / C
  set η₀ := optimalEta C T p τ
  have hβ0 : 0 < β := div_pos hτ (mul_pos hp hC)
  have hu0 : 0 < u := hβ0.trans hβlt
  have hη_mem := optimalEta_mem_Ioo hC hp hτ hβlt
  have hη0 : 0 < η₀ := hβ0.trans hη_mem.1
  let d : ℝ → ℝ := fun η => (u - η) * (1 - β / η)
  have heq : etaRatio C T p τ =ᶠ[nhds η₀] fun η => (1 - β) / d η := by
    filter_upwards [Ioi_mem_nhds hη0] with η hη
    have hη_ne : η ≠ 0 := (Set.mem_Ioi.mp hη).ne'
    rw [etaRatio_eq_beta_form hC.ne' hp.ne' hτ.ne' hη_ne]
    simp only [d, u, β]
    congr 1
    ring
  rw [heq.hasDerivAt_iff]
  have hd1 : HasDerivAt (fun η : ℝ => u - η) (-1) η₀ := by
    convert (hasDerivAt_const η₀ u).sub (hasDerivAt_id η₀) using 1
    · rfl
    · ring
  have hd2 : HasDerivAt (fun η => 1 - β / η) (β / η₀ ^ 2) η₀ := by
    have hinv : HasDerivAt (fun η : ℝ => η⁻¹) (-(η₀ ^ 2)⁻¹) η₀ := hasDerivAt_inv hη0.ne'
    have hmul : HasDerivAt (fun η : ℝ => β * η⁻¹) (β * -(η₀ ^ 2)⁻¹) η₀ := hinv.const_mul β
    have hsub : HasDerivAt (fun η : ℝ => 1 - β * η⁻¹) (0 - β * -(η₀ ^ 2)⁻¹) η₀ :=
      (hasDerivAt_const η₀ (1 : ℝ)).sub hmul
    convert hsub using 1
    · ext η; simp [div_eq_mul_inv]
    · ring
  have hd_mul : HasDerivAt d ((-1) * (1 - β / η₀) + (u - η₀) * (β / η₀ ^ 2)) η₀ :=
    hd1.mul hd2
  have hη_sq : η₀ ^ 2 = β * u := Real.sq_sqrt (mul_nonneg hβ0.le hu0.le)
  have hd_val : (-1) * (1 - β / η₀) + (u - η₀) * (β / η₀ ^ 2) = 0 := by
    have hsq_ne : η₀ ^ 2 ≠ 0 := pow_ne_zero 2 hη0.ne'
    field_simp [hη0.ne', hsq_ne]
    nlinarith [hη_sq]
  rw [hd_val] at hd_mul
  have hd_ne : d η₀ ≠ 0 := by
    have h1 : 0 < u - η₀ := by linarith [hη_mem.2]
    have h2 : 0 < 1 - β / η₀ := by
      have : β / η₀ < 1 := (div_lt_one hη0).mpr hη_mem.1
      linarith
    exact (mul_pos h1 h2).ne'
  have hquot : HasDerivAt (fun η => (1 - β) / d η)
      ((0 * d η₀ - (1 - β) * 0) / d η₀ ^ 2) η₀ :=
    (hasDerivAt_const η₀ (1 - β)).div hd_mul hd_ne
  simpa using hquot

/-- Global optimality of `η*` on `(β, 1 - T / C)` (`main.tex:999-1009`): for every
`η ∈ (τ / (p * C), 1 - T / C)`, `etaRatio C T p τ (optimalEta C T p τ) ≤ etaRatio C T p τ η`. -/
theorem etaRatio_optimal_min {C T p τ η : ℝ} (hC : 0 < C) (hT : 0 ≤ T) (hp : 0 < p) (hτ : 0 < τ)
    (hβlt : τ / (p * C) < η) (hηlt : η < 1 - T / C) :
    etaRatio C T p τ (optimalEta C T p τ) ≤ etaRatio C T p τ η := by
  set β := τ / (p * C)
  set u := 1 - T / C
  have hβ0 : 0 < β := div_pos hτ (mul_pos hp hC)
  have hη0 : 0 < η := hβ0.trans hβlt
  have hβ_lt_u : β < u := hβlt.trans hηlt
  have hu0 : 0 < u := hβ0.trans hβ_lt_u
  have h1β : 0 < 1 - β := by
    have hTC0 : 0 ≤ T / C := div_nonneg hT hC.le
    linarith
  rw [etaRatio_optimal_eq hC hp hτ hβ_lt_u,
    etaRatio_eq_beta_form hC.ne' hp.ne' hτ.ne' hη0.ne']
  have hden_pos : 0 < (1 - η - T / C) * (1 - β / η) := by
    have h1 : 0 < 1 - η - T / C := by linarith
    have h2 : 0 < 1 - β / η := by
      have : β / η < 1 := (div_lt_one hη0).mpr hβlt
      linarith
    exact mul_pos h1 h2
  have hden_le : (1 - η - T / C) * (1 - β / η) ≤ (Real.sqrt u - Real.sqrt β) ^ 2 := by
    have hsq_nonneg : 0 ≤ (Real.sqrt η - Real.sqrt (β * u) / Real.sqrt η) ^ 2 := sq_nonneg _
    have hsη : (Real.sqrt η) ^ 2 = η := Real.sq_sqrt hη0.le
    have hsβu : (Real.sqrt (β * u)) ^ 2 = β * u := Real.sq_sqrt (mul_nonneg hβ0.le hu0.le)
    have hsu : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu0.le
    have hsβ : (Real.sqrt β) ^ 2 = β := Real.sq_sqrt hβ0.le
    have hprod : Real.sqrt (β * u) = Real.sqrt β * Real.sqrt u := Real.sqrt_mul hβ0.le u
    have hsη_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη0
    have hexpand : (Real.sqrt η - Real.sqrt (β * u) / Real.sqrt η) ^ 2 =
        η - 2 * Real.sqrt (β * u) + β * u / η := by
      have h1 : (Real.sqrt η - Real.sqrt (β * u) / Real.sqrt η) ^ 2 =
          (Real.sqrt η) ^ 2 - 2 * (Real.sqrt η * (Real.sqrt (β * u) / Real.sqrt η)) +
            (Real.sqrt (β * u)) ^ 2 / (Real.sqrt η) ^ 2 := by ring
      rw [h1, hsη, hsβu, mul_div_cancel₀ _ hsη_pos.ne']
    have hdiff : (Real.sqrt u - Real.sqrt β) ^ 2 - (1 - η - T / C) * (1 - β / η) =
        η - 2 * Real.sqrt (β * u) + β * u / η := by
      have hlhs : (Real.sqrt u - Real.sqrt β) ^ 2 = u + β - 2 * Real.sqrt (β * u) := by
        rw [hprod]; nlinarith [hsu, hsβ]
      have hrhs : (1 - η - T / C) * (1 - β / η) = u + β - η - β * u / η := by
        have : 1 - η - T / C = u - η := by simp only [u]; ring
        rw [this]
        field_simp [hη0.ne']
        ring
      linarith
    linarith
  exact div_le_div_of_nonneg_left h1β.le hden_pos hden_le

/-- **Theorem 7** (`theorem: eta alg competitive ratio`, `main.tex:1011-1017`):
for `0 < C`, `0 < p`, `0 < τ`, and `β := τ / (p * C) < 1 - T / C`, choosing
`η* = √(β * (1 - T / C))` makes `A_{η*}` competitive in `Gen^{C;τ}_{T;p}` with ratio
`(1 - β) / (√(1 - T / C) - √β)^2`. -/
theorem thresholdAlg_optimal_eta_competitive {C T p τ : ℝ} {F : ℕ} (hC : 0 < C) (hp : 0 < p)
    (hτ : 0 < τ) (hβlt : τ / (p * C) < 1 - T / C) :
    IsGenProfitCompetitive p τ (thresholdAlg C T F (optimalEta C T p τ))
      ((1 - τ / (p * C)) / (Real.sqrt (1 - T / C) - Real.sqrt (τ / (p * C))) ^ 2) := by
  have hmem := optimalEta_mem_Ioo hC hp hτ hβlt
  rw [← etaRatio_optimal_eq hC hp hτ hβlt, etaRatio_eq]
  exact thresholdAlg_profit_competitive hC hp hτ hmem.1 hmem.2

end Theorem7

/-! ### Formalization-Notes Counterexamples for Theorems 6 and 7 -/

section Counterexamples

/-- If every flush in a schedule is either `0` or a fixed constant `c` (and nonnegative), then the
total flushed collateral equals `genFlushes s * c`. -/
private theorem genFlushedBefore_length_eq_flushes_mul {tx : List ℝ} {s : GenSchedule tx.length}
    {c : ℝ} (hnn : ∀ i : Fin tx.length, 0 ≤ s.flushAmt i)
    (hconst : ∀ i : Fin tx.length, 0 < s.flushAmt i → s.flushAmt i = c) :
    genFlushedBefore tx s tx.length = (genFlushes s : ℝ) * c := by
  classical
  rw [genFlushedBefore_length, genFlushes_eq_card]
  calc
    ∑ i : Fin tx.length, s.flushAmt i
      = ∑ i : Fin tx.length with 0 < s.flushAmt i, s.flushAmt i := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact le_antisymm hi (hnn i)
    _ = ∑ _i : Fin tx.length with 0 < s.flushAmt _i, c :=
        Finset.sum_congr rfl fun i hi =>
          hconst i (Finset.mem_filter.mp hi).2
    _ = ((Finset.univ.filter fun i : Fin tx.length => 0 < s.flushAmt i).card : ℝ) * c := by
        simp

/-- Helper offline lower bound for `C = 1`, `F = 0`, `tx = List.replicate (m * N) (1 / m)`:
settling every transaction and flushing `1` at the end of every block of `m` slots achieves
value `N` and `N` flushes. -/
private theorem genProfitOpt_replicate_unit_block {m : ℕ} (hm : 0 < m) (p τ : ℝ) (N : ℕ) :
    (p - τ) * (N : ℝ) ≤ genProfitOpt 1 0 p τ (List.replicate (m * N) (1 / (m : ℝ))) := by
  classical
  set tx := List.replicate (m * N) (1 / (m : ℝ))
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlen : tx.length = m * N := List.length_replicate
  let s : GenSchedule tx.length :=
    { settled := fun _ => true
      flushAmt := fun i => if i.val % m = m - 1 then 1 else 0 }
  have hset_before : ∀ t : ℕ, t ≤ tx.length →
      genSettledBefore tx s t = (t : ℝ) / (m : ℝ) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      rw [genSettledBefore_succ, dite_eq_left (by omega : t < tx.length), ih (by omega)]
      have hstep : genStepVal tx s ⟨t, by omega⟩ = 1 / (m : ℝ) := by
        simp [genStepVal_eq, s, tx]
      rw [hstep, Nat.cast_succ]
      ring
  have hfl_before : ∀ t : ℕ, t ≤ tx.length →
      genFlushedBefore tx s t = ((t / m : ℕ) : ℝ) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      rw [genFlushedBefore_succ, dite_eq_left (by omega : t < tx.length), ih (by omega)]
      simp only [s]
      by_cases hmod : t % m = m - 1
      · rw [ite_eq_left hmod]
        have hdiv : (t + 1) / m = t / m + 1 := by
          have h1 : t + 1 = (t / m + 1) * m := by
            have hdm := Nat.div_add_mod t m
            have hm1 : m - 1 + 1 = m := by omega
            calc
              t + 1 = m * (t / m) + t % m + 1 := by rw [hdm]
              _ = m * (t / m) + m := by rw [hmod, add_assoc, hm1]
              _ = (t / m + 1) * m := by ring
          rw [h1, Nat.mul_div_cancel _ hm]
        rw [hdiv, Nat.cast_add, Nat.cast_one]
      · rw [ite_eq_right hmod, add_zero]
        have hlt : t % m + 1 < m := by have := Nat.mod_lt t hm; omega
        have hdiv : (t + 1) / m = t / m := by
          have := Nat.div_add_mod t m
          have h1 : t + 1 = m * (t / m) + (t % m + 1) := by omega
          rw [h1, Nat.mul_add_div hm, Nat.div_eq_of_lt hlt, add_zero]
        rw [hdiv]
  have hvalid : ValidGenSchedule 1 0 tx s := by
    rw [validGenSchedule_iff]
    refine ⟨fun t _ => ?_, fun t => ?_, fun t => ?_⟩
    · rw [genAvailable_eq, genReturnedBefore_zero_delay, hset_before t.val t.isLt.le,
        hfl_before t.val t.isLt.le]
      have hget : tx[t] = 1 / (m : ℝ) := by simp [tx]
      rw [hget]
      have hmod_le : ((t.val % m : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
        have : t.val % m + 1 ≤ m := Nat.mod_lt t.val hm
        have hcast : ((t.val % m : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
        linarith
      have hdiv_mod : (t.val : ℝ) = (m : ℝ) * ((t.val / m : ℕ) : ℝ) + ((t.val % m : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod t.val m).symm
      have h1 : 1 - (t.val : ℝ) / (m : ℝ) + ((t.val / m : ℕ) : ℝ) =
          1 - ((t.val % m : ℕ) : ℝ) / (m : ℝ) := by
        rw [hdiv_mod]
        field_simp [hmR.ne']
        ring
      rw [h1]
      have h2 : ((t.val % m : ℕ) : ℝ) / (m : ℝ) ≤ 1 - 1 / (m : ℝ) := by
        rw [div_le_iff₀ hmR]
        have : (1 - 1 / (m : ℝ)) * (m : ℝ) = (m : ℝ) - 1 := by field_simp [hmR.ne']
        linarith
      linarith
    · simp only [s]; split_ifs <;> norm_num
    · rw [genCommitted_eq, hset_before t.val t.isLt.le, hfl_before t.val t.isLt.le]
      have hstep : genStepVal tx s t = 1 / (m : ℝ) := by simp [genStepVal_eq, s, tx]
      rw [hstep]
      simp only [s]
      have hdiv_mod : (t.val : ℝ) = (m : ℝ) * ((t.val / m : ℕ) : ℝ) + ((t.val % m : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod t.val m).symm
      have hrew : (t.val : ℝ) / (m : ℝ) - ((t.val / m : ℕ) : ℝ) + 1 / (m : ℝ) =
          (((t.val % m : ℕ) : ℝ) + 1) / (m : ℝ) := by
        rw [hdiv_mod]
        field_simp [hmR.ne']
        ring
      rw [hrew]
      split_ifs with hmod
      · have heq : ((t.val % m : ℕ) : ℝ) + 1 = (m : ℝ) := by
          have : t.val % m + 1 = m := by omega
          exact_mod_cast this
        rw [heq, div_self hmR.ne']
      · positivity
  have hval : genValue tx s = (N : ℝ) := by
    rw [← genSettledBefore_length, hset_before tx.length le_rfl, hlen, Nat.cast_mul,
      mul_div_cancel_left₀ _ hmR.ne']
  have hfl : (genFlushes s : ℝ) = (N : ℝ) := by
    have hsum_eq : genFlushedBefore tx s tx.length = (genFlushes s : ℝ) := by
      simpa [mul_one] using genFlushedBefore_length_eq_flushes_mul (c := 1) hvalid.flush_nonneg
        fun i hi => by
          simp only [s] at hi ⊢
          split_ifs at hi ⊢ with h
          · rfl
          · exact absurd hi (lt_irrefl 0)
    have hfl_len := hfl_before tx.length le_rfl
    have hdiv_len : tx.length / m = N := by rw [hlen, Nat.mul_div_right _ hm]
    rw [hsum_eq, hdiv_len] at hfl_len
    exact hfl_len
  have hprof : genProfit p τ tx s = (p - τ) * (N : ℝ) := by
    rw [genProfit_eq, hval, hfl]
    ring
  rw [← hprof]
  exact genProfit_le_genProfitOpt hvalid

/-- Formalization-Notes counterexample for Theorem 6 (`main.tex:958-965`) at `η = β = τ / (p * C)`:
for `C = 1`, `T = 1 / 10`, `F = 0`, `p = 1 / 2`, `τ = 2 / 5`, `η = 4 / 5` (satisfying
`p ∈ (0, 1)`, `τ > 0`, and `T / C ≤ η < 1 - T / C ≤ 1`, but `η = β`), `A_η` earns profit in
`[0, 2/5]` on every valid sequence while `OPT` earns unbounded profit, refuting
`α`-profit-competitiveness for every `α : ℝ`. -/
theorem thresholdAlg_not_profit_competitive_at_beta (α : ℝ) :
    ¬ IsGenProfitCompetitive (1 / 2) (2 / 5) (thresholdAlg 1 (1 / 10) 0 (4 / 5)) α := by
  intro hcomp
  rw [isGenProfitCompetitive_iff] at hcomp
  rcases hcomp with ⟨B, hB⟩
  rcases exists_nat_gt (10 * (max α 0 * (2 / 5) + B) + 1) with ⟨N, hN⟩
  set tx := List.replicate (10 * N) (1 / 10 : ℝ)
  have htx : IsValidTxSeq (1 / 10) tx :=
    isValidTxSeq_replicate (10 * N) (by norm_num) le_rfl
  have h1 := hB tx htx
  have h2 : ((1 / 2 : ℝ) - 2 / 5) * (N : ℝ) ≤ genProfitOpt 1 0 (1 / 2) (2 / 5) tx := by
    simpa [tx] using genProfitOpt_replicate_unit_block (m := 10) (by omega) (1 / 2) (2 / 5) N
  set s := thresholdSchedule 1 (4 / 5) 0 tx
  have hvalid : ValidGenSchedule 1 0 tx s := thresholdSchedule_valid htx
  have hfl_eq : genFlushedBefore tx s tx.length = (genFlushes s : ℝ) * (4 / 5) :=
    genFlushedBefore_length_eq_flushes_mul hvalid.flush_nonneg fun i hi => by
      have hfl := thresholdSchedule_flushAmt_eq_of_le (C := 1) (T := 1 / 10) (η := 4 / 5)
        (by norm_num) (by norm_num) 0 htx i
      change s.flushAmt i = _ at hfl
      rw [hfl] at hi ⊢
      split_ifs at hi ⊢ with h
      · norm_num
      · exact absurd hi (lt_irrefl 0)
  have hcomm_nn : 0 ≤ genCommitted tx s tx.length := hvalid.genCommitted_nonneg tx.length
  have hcomm_lt : genCommitted tx s tx.length < 4 / 5 := by
    simpa using thresholdSchedule_committed_lt (C := 1) (η := 4 / 5) (by norm_num) 0 tx tx.length
  have hprof_eq : genProfit (1 / 2) (2 / 5) tx s = (1 / 2) * genCommitted tx s tx.length := by
    rw [genProfit_eq, genCommitted_eq, genSettledBefore_length, hfl_eq]
    ring
  rw [thresholdAlg_run] at h1
  have hprof_nn : 0 ≤ genProfit (1 / 2) (2 / 5) tx s := by linarith
  have hprof_le : genProfit (1 / 2) (2 / 5) tx s ≤ 2 / 5 := by linarith
  have hα_bound : α * genProfit (1 / 2) (2 / 5) tx s ≤ max α 0 * (2 / 5) := by
    have ha := mul_le_mul_of_nonneg_right (le_max_left α 0) hprof_nn
    have hb := mul_le_mul_of_nonneg_left hprof_le (le_max_right α 0)
    linarith
  linarith

/-- Formalization-Notes counterexample for Theorem 6 (`main.tex:958-965`) when `η > 1 - T / C`:
for `C = 1`, `T = 2 / 5`, `F = 0`, `p = 1 / 2`, `τ = 1 / 10`, `η = 7 / 10` (satisfying
`p ∈ (0, 1)`, `τ > 0`, `β = 1 / 5 < η`, and `T / C ≤ η ≤ 1`, but `η > 3 / 5 = 1 - T / C`), `A_η`
deadlocks after `[7/20, 3/10]` with constant profit `13/40` on
`[7/20, 3/10] ++ List.replicate (2 * N) (2/5)`, while `OPT` earns at least `(3/10) * N`, refuting
`α`-profit-competitiveness for every `α : ℝ`. -/
theorem thresholdAlg_not_profit_competitive_of_gt_one_sub (α : ℝ) :
    ¬ IsGenProfitCompetitive (1 / 2) (1 / 10) (thresholdAlg 1 (2 / 5) 0 (7 / 10)) α := by
  intro hcomp
  rw [isGenProfitCompetitive_iff] at hcomp
  rcases hcomp with ⟨B, hB⟩
  rcases exists_nat_gt (10 * (α * (13 / 40) + B) + 1) with ⟨N, hN⟩
  set tx : List ℝ := [7 / 20, 3 / 10] ++ List.replicate (2 * N) (2 / 5)
  have hlen : tx.length = 2 + 2 * N := by simp [tx]; omega
  have htx : IsValidTxSeq (2 / 5) tx :=
    isValidTxSeq_append.mpr
      ⟨isValidTxSeq_cons.mpr ⟨⟨by norm_num, by norm_num⟩,
        isValidTxSeq_cons.mpr ⟨⟨by norm_num, by norm_num⟩, isValidTxSeq_nil _⟩⟩,
        isValidTxSeq_replicate (2 * N) (by norm_num) le_rfl⟩
  have hget0 : tx[0]'(by omega) = 7 / 20 := rfl
  have hget1 : tx[1]'(by omega) = 3 / 10 := rfl
  have hget_ge2 : ∀ i : ℕ, (hi : i < tx.length) → 2 ≤ i → tx[i]'hi = 2 / 5 := by
    intro i hi h2
    simp only [tx]
    rw [List.getElem_append_right (by simp; omega)]
    simp
  -- Offline schedule ignores slots 0, 1 and settles pairs of `2/5`, flushing `4/5` every odd offset
  have hopt_lb : (3 / 10 : ℝ) * (N : ℝ) ≤ genProfitOpt 1 0 (1 / 2) (1 / 10) tx := by
    classical
    let g : GenSchedule tx.length :=
      { settled := fun i => decide (2 ≤ i.val)
        flushAmt := fun i => if 2 ≤ i.val ∧ (i.val - 2) % 2 = 1 then 4 / 5 else 0 }
    have hset_b : ∀ t : ℕ, t ≤ tx.length →
        genSettledBefore tx g t = if t ≤ 2 then 0 else ((t - 2 : ℕ) : ℝ) * (2 / 5) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        rw [genSettledBefore_succ, dite_eq_left (by omega : t < tx.length), ih (by omega)]
        by_cases h2 : t < 2
        · have hnot : ¬(2 ≤ t) := by omega
          have hstep : genStepVal tx g ⟨t, by omega⟩ = 0 := by
            simp only [genStepVal_eq, g, decide_eq_true_eq, hnot, ↓reduceIte]
          rw [hstep, add_zero, ite_eq_left (by omega : t ≤ 2), ite_eq_left (by omega : t + 1 ≤ 2)]
        · have hge2 : 2 ≤ t := by omega
          have hstep : genStepVal tx g ⟨t, by omega⟩ = 2 / 5 := by
            simp only [genStepVal_eq, g, decide_eq_true_eq, hge2, ↓reduceIte, Fin.getElem_fin,
              hget_ge2 t (by omega) hge2]
          rw [hstep]
          by_cases ht2 : t = 2
          · subst ht2; norm_num
          · rw [ite_eq_right (by omega : ¬(t ≤ 2)), ite_eq_right (by omega : ¬(t + 1 ≤ 2))]
            have hsub : t + 1 - 2 = (t - 2) + 1 := by omega
            rw [hsub, Nat.cast_add, Nat.cast_one]
            ring
    have hfl_b : ∀ t : ℕ, t ≤ tx.length →
        genFlushedBefore tx g t = if t ≤ 2 then 0 else (((t - 2) / 2 : ℕ) : ℝ) * (4 / 5) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        rw [genFlushedBefore_succ, dite_eq_left (by omega : t < tx.length), ih (by omega)]
        by_cases h2 : t < 2
        · have hnot : ¬(2 ≤ t) := by omega
          have hf0 : g.flushAmt ⟨t, by omega⟩ = 0 := by
            simp only [g, hnot, false_and, ↓reduceIte]
          rw [hf0, add_zero, ite_eq_left (by omega : t ≤ 2), ite_eq_left (by omega : t + 1 ≤ 2)]
        · have hge2 : 2 ≤ t := by omega
          by_cases ht2 : t = 2
          · subst ht2; simp [g]
          · rw [ite_eq_right (by omega : ¬(t ≤ 2)), ite_eq_right (by omega : ¬(t + 1 ≤ 2))]
            simp only [g, hge2, true_and]
            by_cases hodd : (t - 2) % 2 = 1
            · rw [ite_eq_left hodd]
              have hdiv : (t + 1 - 2) / 2 = (t - 2) / 2 + 1 := by omega
              rw [hdiv, Nat.cast_add, Nat.cast_one]; ring
            · rw [ite_eq_right hodd, add_zero]
              have hdiv : (t + 1 - 2) / 2 = (t - 2) / 2 := by omega
              rw [hdiv]
    have hvalid : ValidGenSchedule 1 0 tx g := by
      rw [validGenSchedule_iff]
      refine ⟨fun t ht => ?_, fun t => ?_, fun t => ?_⟩
      · have hge2 : 2 ≤ t.val := by simpa [g] using ht
        rw [genAvailable_eq, genReturnedBefore_zero_delay, hset_b t.val t.isLt.le,
          hfl_b t.val t.isLt.le, Fin.getElem_fin, hget_ge2 t.val t.isLt hge2]
        by_cases ht2 : t.val = 2
        · simp [ht2]; norm_num
        · have hnotle : ¬(t.val ≤ 2) := by omega
          simp only [hnotle, ↓reduceIte]
          have hdm : ((t.val - 2 : ℕ) : ℝ) =
              2 * (((t.val - 2) / 2 : ℕ) : ℝ) + (((t.val - 2) % 2 : ℕ) : ℝ) := by
            exact_mod_cast (Nat.div_add_mod (t.val - 2) 2).symm
          have hmod_le : (((t.val - 2) % 2 : ℕ) : ℝ) ≤ 1 := by
            have : (t.val - 2) % 2 ≤ 1 := by omega
            exact_mod_cast this
          linarith
      · simp only [g]; split_ifs <;> norm_num
      · rw [genCommitted_eq, hset_b t.val t.isLt.le, hfl_b t.val t.isLt.le]
        by_cases h2 : t.val < 2
        · have hnot : ¬(2 ≤ t.val) := by omega
          have hle2 : t.val ≤ 2 := by omega
          have hf0 : g.flushAmt t = 0 := by simp only [g, hnot, false_and, ↓reduceIte]
          have hs0 : genStepVal tx g t = 0 := by
            simp only [genStepVal_eq, g, decide_eq_true_eq, hnot, ↓reduceIte]
          simp only [hf0, hs0, hle2, ↓reduceIte]; norm_num
        · have hge2 : 2 ≤ t.val := by omega
          have hstep : genStepVal tx g t = 2 / 5 := by
            simp only [genStepVal_eq, g, decide_eq_true_eq, hge2, ↓reduceIte, Fin.getElem_fin,
              hget_ge2 t.val t.isLt hge2]
          rw [hstep]
          by_cases ht2 : t.val = 2
          · simp [g, ht2]; norm_num
          · have hnotle : ¬(t.val ≤ 2) := by omega
            simp only [hnotle, ↓reduceIte]
            have hdm : ((t.val - 2 : ℕ) : ℝ) =
                2 * (((t.val - 2) / 2 : ℕ) : ℝ) + (((t.val - 2) % 2 : ℕ) : ℝ) := by
              exact_mod_cast (Nat.div_add_mod (t.val - 2) 2).symm
            simp only [g, hge2, true_and]
            split_ifs with hodd
            · have hm1 : (((t.val - 2) % 2 : ℕ) : ℝ) = 1 := by exact_mod_cast hodd
              linarith
            · have hm0 : (0 : ℝ) ≤ (((t.val - 2) % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
              linarith
    have hval : genValue tx g = (4 / 5 : ℝ) * (N : ℝ) := by
      rw [← genSettledBefore_length, hset_b tx.length le_rfl, hlen]
      by_cases hN0 : N = 0
      · subst hN0; simp
      · rw [ite_eq_right (by omega : ¬(2 + 2 * N ≤ 2))]
        have hsub : 2 + 2 * N - 2 = 2 * N := by omega
        rw [hsub, Nat.cast_mul, Nat.cast_ofNat]; ring
    have hfl : (genFlushes g : ℝ) = (N : ℝ) := by
      have hsum_eq : genFlushedBefore tx g tx.length = (genFlushes g : ℝ) * (4 / 5) :=
        genFlushedBefore_length_eq_flushes_mul hvalid.flush_nonneg fun i hi => by
          simp only [g] at hi ⊢
          split_ifs at hi ⊢ with h
          · rfl
          · exact absurd hi (lt_irrefl 0)
      have hfl_len := hfl_b tx.length le_rfl
      rw [hsum_eq] at hfl_len
      have hright : (if tx.length ≤ 2 then (0 : ℝ) else (((tx.length - 2) / 2 : ℕ) : ℝ) * (4 / 5)) =
          (N : ℝ) * (4 / 5) := by
        rw [hlen]
        by_cases hN0 : N = 0
        · subst hN0; simp
        · rw [ite_eq_right (by omega : ¬(2 + 2 * N ≤ 2))]
          have hdiv : (2 + 2 * N - 2) / 2 = N := by omega
          rw [hdiv]
      rw [hright] at hfl_len
      linarith
    have hprof : genProfit (1 / 2) (1 / 10) tx g = (3 / 10 : ℝ) * (N : ℝ) := by
      rw [genProfit_eq, hval, hfl]; ring
    rw [← hprof]
    exact genProfit_le_genProfitOpt hvalid
  -- Online `A_{7/10}` settles slots 0 and 1 and then deadlocks on all remaining slots
  set s := thresholdSchedule 1 (7 / 10) 0 tx
  have hs0_set : s.settled ⟨0, by omega⟩ = true := by
    change (thresholdSchedule 1 (7 / 10) 0 tx).settled ⟨0, by omega⟩ = true
    rw [thresholdSchedule_settled]
    simp only [Fin.getElem_fin, hget0, genAvailable_zero]
    norm_num
  have hs0_fl : s.flushAmt ⟨0, by omega⟩ = 0 := by
    change (thresholdSchedule 1 (7 / 10) 0 tx).flushAmt ⟨0, by omega⟩ = 0
    rw [thresholdSchedule_flushAmt]
    change (if 0 < (7 / 10 : ℝ) * 1 ∧
        (7 / 10 : ℝ) * 1 ≤ genCommitted tx s 0 + genStepVal tx s ⟨0, by omega⟩ then _ else 0) = 0
    rw [genCommitted_zero, genStepVal_eq, hs0_set]
    simp only [↓reduceIte, Fin.getElem_fin, hget0, zero_add]
    rw [ite_eq_right (by norm_num)]
  have hst1_set : genSettledBefore tx s 1 = 7 / 20 := by
    rw [genSettledBefore_succ, genSettledBefore_zero, dite_eq_left (by omega : 0 < tx.length),
      genStepVal_eq, hs0_set]; simp [hget0]
  have hst1_fl : genFlushedBefore tx s 1 = 0 := by
    rw [genFlushedBefore_succ, genFlushedBefore_zero, dite_eq_left (by omega : 0 < tx.length),
      hs0_fl, add_zero]
  have hs1_set : s.settled ⟨1, by omega⟩ = true := by
    change (thresholdSchedule 1 (7 / 10) 0 tx).settled ⟨1, by omega⟩ = true
    rw [thresholdSchedule_settled]
    change decide (tx[1]'(by omega) ≤ genAvailable 1 0 tx s 1) = true
    rw [hget1, genAvailable_eq, genReturnedBefore_zero_delay, hst1_set, hst1_fl]
    norm_num
  have hs1_fl : s.flushAmt ⟨1, by omega⟩ = 0 := by
    change (thresholdSchedule 1 (7 / 10) 0 tx).flushAmt ⟨1, by omega⟩ = 0
    rw [thresholdSchedule_flushAmt]
    change (if 0 < (7 / 10 : ℝ) * 1 ∧
        (7 / 10 : ℝ) * 1 ≤ genCommitted tx s 1 + genStepVal tx s ⟨1, by omega⟩ then _ else 0) = 0
    rw [genCommitted_eq, hst1_set, hst1_fl, sub_zero, genStepVal_eq, hs1_set]
    simp only [↓reduceIte, Fin.getElem_fin, hget1]
    rw [ite_eq_right (by norm_num)]
  have hdead : ∀ t : ℕ, 2 ≤ t → t ≤ tx.length →
      genSettledBefore tx s t = 13 / 20 ∧ genFlushedBefore tx s t = 0 := by
    intro t ht2
    induction t with
    | zero => omega
    | succ t ih =>
      intro ht
      by_cases h2 : t = 1
      · subst h2
        constructor
        · rw [genSettledBefore_succ, hst1_set, dite_eq_left (by omega : 1 < tx.length),
            genStepVal_eq, hs1_set]
          simp only [↓reduceIte, Fin.getElem_fin, hget1]; norm_num
        · rw [genFlushedBefore_succ, hst1_fl, dite_eq_left (by omega : 1 < tx.length),
            hs1_fl, add_zero]
      · rcases ih (by omega) (by omega) with ⟨hset_t, hfl_t⟩
        have hlt : t < tx.length := by omega
        have hset_f : s.settled ⟨t, hlt⟩ = false := by
          change (thresholdSchedule 1 (7 / 10) 0 tx).settled ⟨t, hlt⟩ = false
          rw [thresholdSchedule_settled]
          change decide (tx[t]'hlt ≤ genAvailable 1 0 tx s t) = false
          rw [hget_ge2 t hlt (by omega), genAvailable_eq, genReturnedBefore_zero_delay,
            hset_t, hfl_t]
          norm_num
        have hfl_0 : s.flushAmt ⟨t, hlt⟩ = 0 := by
          change (thresholdSchedule 1 (7 / 10) 0 tx).flushAmt ⟨t, hlt⟩ = 0
          rw [thresholdSchedule_flushAmt]
          change (if 0 < (7 / 10 : ℝ) * 1 ∧
              (7 / 10 : ℝ) * 1 ≤ genCommitted tx s t + genStepVal tx s ⟨t, hlt⟩ then _ else 0) = 0
          rw [genCommitted_eq, hset_t, hfl_t, sub_zero, genStepVal_eq, hset_f]
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          rw [ite_eq_right (by norm_num)]
        constructor
        · rw [genSettledBefore_succ, hset_t, dite_eq_left hlt, genStepVal_eq, hset_f]; simp
        · rw [genFlushedBefore_succ, hfl_t, dite_eq_left hlt, hfl_0, add_zero]
  have hval_alg : genValue tx s = 13 / 20 := by
    rw [← genSettledBefore_length]
    exact (hdead tx.length (by omega) le_rfl).1
  have hfl_alg : genFlushes s = 0 := by
    classical
    have hvalid : ValidGenSchedule 1 0 tx s := thresholdSchedule_valid htx
    have hsum0 : ∑ i : Fin tx.length, s.flushAmt i = 0 := by
      rw [← genFlushedBefore_length]
      exact (hdead tx.length (by omega) le_rfl).2
    rw [genFlushes_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hpos
    have hle : s.flushAmt i ≤ ∑ j : Fin tx.length, s.flushAmt j :=
      Finset.single_le_sum (fun j _ => hvalid.flush_nonneg j) (Finset.mem_univ i)
    linarith
  have hprof_alg : genProfit (1 / 2) (1 / 10) tx s = 13 / 40 := by
    rw [genProfit_eq, hval_alg, hfl_alg]; norm_num
  have h1 := hB tx htx
  rw [thresholdAlg_run] at h1
  change genProfitOpt 1 0 (1 / 2) (1 / 10) tx ≤ α * genProfit (1 / 2) (1 / 10) tx s + B at h1
  rw [hprof_alg] at h1
  linarith

/-- Formalization-Notes counterexample for Theorem 7 (`main.tex:1011-1017`) when
`1 - T / C < β < 1`: for `C = 1`, `T = 3 / 5`, `F = 0`, `p = 1 / 2`, `τ = 9 / 20`, we have
`p ∈ (0, 1)`, `τ > 0`, `p * C > τ`, `β = 9 / 10`, `1 - T / C = 2 / 5 < β`, and
`η* = √((9/10) * (2/5)) = 3 / 5 = T / C ∈ [T / C, 1]`. Yet `A_{η*}` earns profit at most `9 / 20`
on every valid sequence while `OPT` earns at least `(1 / 20) * N`, refuting the stated positive
competitive ratio `(1 - β) / (√(1 - T / C) - √β)^2`. -/
theorem thresholdAlg_optimal_eta_not_competitive :
    ¬ IsGenProfitCompetitive (1 / 2) (9 / 20)
        (thresholdAlg 1 (3 / 5) 0 (optimalEta 1 (3 / 5) (1 / 2) (9 / 20)))
        ((1 - (9 / 20) / ((1 / 2) * 1)) /
          (Real.sqrt (1 - (3 / 5) / 1) - Real.sqrt ((9 / 20) / ((1 / 2) * 1))) ^ 2) := by
  have hη_eq : optimalEta 1 (3 / 5) (1 / 2) (9 / 20) = 3 / 5 := by
    rw [optimalEta_eq]
    have h1 : (9 / 20 : ℝ) / ((1 / 2) * 1) * (1 - 3 / 5 / 1) = (3 / 5) ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
  set α : ℝ := (1 - (9 / 20) / ((1 / 2) * 1)) /
    (Real.sqrt (1 - (3 / 5) / 1) - Real.sqrt ((9 / 20) / ((1 / 2) * 1))) ^ 2
  have hα_pos : 0 < α := by
    have hnum : (0 : ℝ) < 1 - (9 / 20) / ((1 / 2) * 1) := by norm_num
    have hlt : Real.sqrt (1 - (3 / 5) / 1) < Real.sqrt ((9 / 20) / ((1 / 2) * 1)) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hden : 0 < (Real.sqrt (1 - (3 / 5) / 1) - Real.sqrt ((9 / 20) / ((1 / 2) * 1))) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne)
    exact div_pos hnum hden
  intro hcomp
  rw [hη_eq, isGenProfitCompetitive_iff] at hcomp
  rcases hcomp with ⟨B, hB⟩
  rcases exists_nat_gt (20 * (α * (9 / 20) + B) + 1) with ⟨N, hN⟩
  set tx := List.replicate (2 * N) (1 / 2 : ℝ)
  have htx : IsValidTxSeq (3 / 5) tx :=
    isValidTxSeq_replicate (2 * N) (by norm_num) (by norm_num)
  have h1 := hB tx htx
  have h2 : ((1 / 2 : ℝ) - 9 / 20) * (N : ℝ) ≤ genProfitOpt 1 0 (1 / 2) (9 / 20) tx := by
    simpa [tx] using genProfitOpt_replicate_unit_block (m := 2) (by omega) (1 / 2) (9 / 20) N
  set s := thresholdSchedule 1 (3 / 5) 0 tx
  have hvalid : ValidGenSchedule 1 0 tx s := thresholdSchedule_valid htx
  have hfl_eq : genFlushedBefore tx s tx.length = (genFlushes s : ℝ) * (3 / 5) :=
    genFlushedBefore_length_eq_flushes_mul hvalid.flush_nonneg fun i hi => by
      have hfl := thresholdSchedule_flushAmt_eq_of_le (C := 1) (T := 3 / 5) (η := 3 / 5)
        (by norm_num) (by norm_num) 0 htx i
      change s.flushAmt i = _ at hfl
      rw [hfl] at hi ⊢
      split_ifs at hi ⊢ with h
      · norm_num
      · exact absurd hi (lt_irrefl 0)
  have hcomm_lt : genCommitted tx s tx.length < 3 / 5 := by
    simpa using thresholdSchedule_committed_lt (C := 1) (η := 3 / 5) (by norm_num) 0 tx tx.length
  rw [genCommitted_eq, genSettledBefore_length, hfl_eq] at hcomm_lt
  have hval_nn : 0 ≤ genValue tx s := genValue_nonneg htx s
  have hprof_le : genProfit (1 / 2) (9 / 20) tx s ≤ 9 / 20 := by
    rw [genProfit_eq]
    linarith
  rw [thresholdAlg_run] at h1
  have hα_mul : α * genProfit (1 / 2) (9 / 20) tx s ≤ α * (9 / 20) :=
    mul_le_mul_of_nonneg_left hprof_le hα_pos.le
  linarith

end Counterexamples

/-! ### Non-Degenerate Intended-Domain Witness for Section 4 Theorems -/

section Nonvacuity

/-- Non-degenerate intended-domain instantiation of Lemma 1, Theorem 6, and Theorem 7
(`C = 10`, `T = 1`, `F = 3`, `p = 1 / 2`, `τ = 1 / 2`, `η = 1 / 2`, `β = 1 / 10`,
`η* = √(9 / 100) = 3 / 10`). -/
theorem thresholdAlg_intended_domain_witness :
    IsGenCompetitive (thresholdAlg 10 1 3 (1 / 2)) (10 / (10 - (1 / 2) * 10 - 1)) ∧
    IsGenProfitCompetitive (1 / 2) (1 / 2) (thresholdAlg 10 1 3 (1 / 2))
      (etaRatio 10 1 (1 / 2) (1 / 2) (1 / 2)) ∧
    IsGenProfitCompetitive (1 / 2) (1 / 2)
      (thresholdAlg 10 1 3 (optimalEta 10 1 (1 / 2) (1 / 2)))
      ((1 - (1 / 2) / ((1 / 2) * 10)) /
        (Real.sqrt (1 - 1 / 10) - Real.sqrt ((1 / 2) / ((1 / 2) * 10))) ^ 2) :=
  ⟨thresholdAlg_competitive (by norm_num) (by norm_num) (by norm_num),
    thresholdAlg_profit_competitive (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    thresholdAlg_optimal_eta_competitive (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Nonvacuity

end Papers.arxiv_2406_17121

end
