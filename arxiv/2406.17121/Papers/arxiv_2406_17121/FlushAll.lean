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

public import Papers.arxiv_2406_17121.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2406_17121.Embedding

/-!
# The `FlushAll` Policy

Formalizes the `FlushAll` (`\FA`) online `k`-wallet policy and its competitive analysis from
Section 3 (`sec:fixed`) of Ghada Almashaqbeh, Sixia Chen, and Alexander Russell,
*"Competitive Policies for Online Collateral Maintenance"* (`arXiv:2406.17121`).

## Main definitions

- `firstFitWallet`: first-fit wallet selector returning the least wallet index with sufficient
  remaining collateral.
- `flushAllAlg`: the deterministic online `k`-wallet policy `FlushAll` (`main.tex:558-564`).

## Main results

- `flushAll_competitive`, `flushAll_competitive_general`: Theorem 1
  (`theorem: FA in general case`, `main.tex:571-575`) — `FlushAll` is `(2 - r) / (1 - r)`-
  competitive in `Disc^{C,k}_T` (and against `OPT[Gen^C_T]`) for `r = k * T / C < 1`.
- `flushAll_profit_competitive`: `k`-wallet profit-margin / flush-cost bound for `FlushAll`
  (`main.tex:729`).
- `flushAll_extreme_competitive`, `flushAll_extreme_competitive_general`: Theorem 4
  (`theorem: FA in extreme case`, `main.tex:786-789`) — for `k > 1` and `r ≤ 1`, `FlushAll` is
  `3`-competitive.
- `flushAll_two_wallet_two_competitive`: first half of Remark 2 (`main.tex:764-772`) — 2-wallet
  `FlushAll` (collateral `2 * C`) is `2`-competitive against 1-wallet `OPT` (collateral `C`).
-/

public section

namespace Papers.arxiv_2406_17121

/-! ### First-Fit Wallet Selection and `FlushAll` Definition -/

/-- Selects the wallet of smallest index with remaining collateral at least `v`, or `none` if
no wallet can fit `v`. -/
noncomputable def firstFitWallet {k : ℕ} (rem : Fin k → ℝ) (v : ℝ) : Option (Fin k) := by
  classical
  exact (List.finRange k).find? fun w => decide (v ≤ rem w)

/-- Characterization of `firstFitWallet rem v = some w`. -/
theorem firstFitWallet_eq_some_iff {k : ℕ} {rem : Fin k → ℝ} {v : ℝ} {w : Fin k} :
    firstFitWallet rem v = some w ↔
      v ≤ rem w ∧ ∀ w' : Fin k, w'.val < w.val → rem w' < v := by
  classical
  unfold firstFitWallet
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hw, ⟨i, hi, hget, hlt⟩⟩
    have hi_eq : i = w.val := by
      have := congrArg Fin.val hget
      simpa using this
    refine ⟨of_decide_eq_true hw, fun w' hw' => ?_⟩
    have hj : w'.val < i := by omega
    have hnot := hlt w'.val hj
    simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta, Bool.not_eq_true',
      decide_eq_false_iff_not, not_le] at hnot
    exact hnot
  · rintro ⟨hw, hlt⟩
    refine ⟨decide_eq_true hw, w.val, by simp, by simp, fun j hj => ?_⟩
    simp only [List.getElem_finRange, Fin.cast_mk, Bool.not_eq_true',
      decide_eq_false_iff_not, not_le]
    exact hlt ⟨j, by omega⟩ hj

/-- Characterization of `firstFitWallet rem v = none`. -/
theorem firstFitWallet_eq_none_iff {k : ℕ} {rem : Fin k → ℝ} {v : ℝ} :
    firstFitWallet rem v = none ↔ ∀ w : Fin k, rem w < v := by
  classical
  unfold firstFitWallet
  rw [List.find?_eq_none]
  constructor
  · intro h w
    have := h w (List.mem_finRange w)
    simpa [not_le] using this
  · intro h w _
    simpa [not_le] using h w

/-- Single-slot action of `FlushAll` given current wallet state `st` and transaction value `v`. -/
noncomputable def flushAllAction {k : ℕ} (hk : 0 < k) (st : DiscState k) (v : ℝ) :
    DiscAction k :=
  if st.cooldown ⟨0, hk⟩ = 0 then
    match firstFitWallet st.rem v with
    | some w => ⟨some w, fun _ => false⟩
    | none => ⟨none, fun _ => true⟩
  else
    DiscAction.idle k

/-- Action of `FlushAll` when online and `firstFitWallet` finds wallet `w`. -/
theorem flushAllAction_of_online_some {k : ℕ} (hk : 0 < k) {st : DiscState k} {v : ℝ} {w : Fin k}
    (hon : st.cooldown ⟨0, hk⟩ = 0) (hff : firstFitWallet st.rem v = some w) :
    flushAllAction hk st v = ⟨some w, fun _ => false⟩ := by
  unfold flushAllAction
  rw [ite_eq_left hon, hff]

/-- Action of `FlushAll` when online and `firstFitWallet` finds no wallet. -/
theorem flushAllAction_of_online_none {k : ℕ} (hk : 0 < k) {st : DiscState k} {v : ℝ}
    (hon : st.cooldown ⟨0, hk⟩ = 0) (hff : firstFitWallet st.rem v = none) :
    flushAllAction hk st v = ⟨none, fun _ => true⟩ := by
  unfold flushAllAction
  rw [ite_eq_left hon, hff]

/-- Action of `FlushAll` when offline. -/
theorem flushAllAction_of_offline {k : ℕ} (hk : 0 < k) {st : DiscState k} {v : ℝ}
    (hoff : st.cooldown ⟨0, hk⟩ ≠ 0) :
    flushAllAction hk st v = DiscAction.idle k := by
  unfold flushAllAction
  rw [ite_eq_right hoff]

/-- All wallets receive the same flush decision in `flushAllAction`. -/
theorem flushAllAction_flush_uniform {k : ℕ} (hk : 0 < k) (st : DiscState k) (v : ℝ)
    (w : Fin k) :
    (flushAllAction hk st v).flush w = (flushAllAction hk st v).flush ⟨0, hk⟩ := by
  unfold flushAllAction
  split_ifs with h0
  · cases firstFitWallet st.rem v <;> rfl
  · simp

/-- Running state of `FlushAll` at the start of time slot `t`. -/
noncomputable def flushAllState (C : ℝ) (k F : ℕ) (hk : 0 < k) (tx : List ℝ) : ℕ → DiscState k
  | 0 => discInit C k
  | t + 1 =>
    if h : t < tx.length then
      discStep C k F (flushAllState C k F hk tx t) tx[t]
        (flushAllAction hk (flushAllState C k F hk tx t) tx[t])
    else
      flushAllState C k F hk tx t

@[simp]
theorem flushAllState_zero (C : ℝ) (k F : ℕ) (hk : 0 < k) (tx : List ℝ) :
    flushAllState C k F hk tx 0 = discInit C k := by
  rfl

/-- Step equation for `flushAllState` at an in-bounds slot `t`. -/
theorem flushAllState_succ_of_lt (C : ℝ) (k F : ℕ) (hk : 0 < k) {tx : List ℝ} {t : ℕ}
    (ht : t < tx.length) :
    flushAllState C k F hk tx (t + 1) =
      discStep C k F (flushAllState C k F hk tx t) tx[t]
        (flushAllAction hk (flushAllState C k F hk tx t) tx[t]) := by
  simp [flushAllState, ht]

/-- The discrete schedule produced by `FlushAll` on transaction sequence `tx`. -/
noncomputable def flushAllSchedule (C : ℝ) (k F : ℕ) (hk : 0 < k) (tx : List ℝ) :
    DiscSchedule k tx.length :=
  fun t => flushAllAction hk (flushAllState C k F hk tx t.val) tx[t]

/-- Expansion of `flushAllSchedule` at slot `t`. -/
theorem flushAllSchedule_apply (C : ℝ) (k F : ℕ) (hk : 0 < k) (tx : List ℝ) (t : Fin tx.length) :
    flushAllSchedule C k F hk tx t = flushAllAction hk (flushAllState C k F hk tx t.val) tx[t] := by
  rfl

/-- All wallets receive the same flush bit in `flushAllSchedule`. -/
theorem flushAllSchedule_flush_uniform (C : ℝ) (k F : ℕ) (hk : 0 < k) (tx : List ℝ)
    (t : Fin tx.length) (w : Fin k) :
    (flushAllSchedule C k F hk tx t).flush w =
      (flushAllSchedule C k F hk tx t).flush ⟨0, hk⟩ :=
  flushAllAction_flush_uniform hk _ _ w

/-- On every in-bounds slot `t ≤ tx.length`, `discStateAt` of `flushAllSchedule` matches
`flushAllState`. -/
theorem flushAllState_eq_discStateAt (C : ℝ) (k F : ℕ) (hk : 0 < k) (tx : List ℝ)
    {t : ℕ} (htlen : t ≤ tx.length) :
    discStateAt C k F tx (flushAllSchedule C k F hk tx) t = flushAllState C k F hk tx t := by
  induction t with
  | zero => rw [discStateAt_zero, flushAllState_zero]
  | succ t ih =>
    have ht : t < tx.length := by omega
    rw [discStateAt_succ_of_lt C k F _ ht, flushAllState_succ_of_lt C k F hk ht,
      ih (by omega)]
    rfl

/-- All wallets share the same cooldown value in `flushAllState`. -/
theorem flushAllState_cooldown_uniform (C : ℝ) (k F : ℕ) (hk : 0 < k) (tx : List ℝ)
    (t : ℕ) (w : Fin k) :
    (flushAllState C k F hk tx t).cooldown w =
      (flushAllState C k F hk tx t).cooldown ⟨0, hk⟩ := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases ht : t < tx.length
    · rw [flushAllState_succ_of_lt C k F hk ht, discStep_cooldown, discStep_cooldown,
        flushAllAction_flush_uniform hk _ _ w, ih]
    · simp [flushAllState, ht, ih]

/-- `flushAllSchedule` is always a valid discrete `k`-wallet schedule. -/
theorem flushAllSchedule_valid (C : ℝ) (k F : ℕ) (hk : 0 < k) (tx : List ℝ) :
    ValidDiscSchedule C k F tx (flushAllSchedule C k F hk tx) := by
  rw [validDiscSchedule_iff]
  intro t
  rw [flushAllState_eq_discStateAt C k F hk tx t.isLt.le, validDiscAction_iff]
  have huni := flushAllState_cooldown_uniform C k F hk tx t.val
  unfold flushAllSchedule flushAllAction
  split_ifs with h0
  · cases hff : firstFitWallet (flushAllState C k F hk tx t.val).rem tx[t] with
    | some w₀ =>
      refine ⟨fun w hw => ?_, fun w hw => by simp at hw⟩
      simp only [Option.some.injEq] at hw
      subst hw
      exact ⟨by rw [huni, h0], (firstFitWallet_eq_some_iff.mp hff).1⟩
    | none =>
      refine ⟨fun w hw => by simp at hw, fun w _ => by rw [huni, h0]⟩
  · refine ⟨fun w hw => by simp at hw, fun w hw => by simp at hw⟩

/-- Prefix congruence of `flushAllState` (causality). -/
theorem flushAllState_take_congr (C : ℝ) (k F : ℕ) (hk : 0 < k)
    {tx₁ tx₂ : List ℝ} (t : ℕ) (h₁ : t ≤ tx₁.length) (h₂ : t ≤ tx₂.length)
    (htake : tx₁.take t = tx₂.take t) :
    flushAllState C k F hk tx₁ t = flushAllState C k F hk tx₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have htake_t : tx₁.take t = tx₂.take t := by
      have := congrArg (List.take t) htake
      simpa [List.take_take, Nat.min_eq_left (Nat.le_succ t)] using this
    have ih' := ih (by omega) (by omega) htake_t
    have hget : tx₁[t]'(by omega) = tx₂[t]'(by omega) := by
      have h1 : (tx₁.take (t + 1))[t]'(by simp; omega) = tx₁[t]'(by omega) := by simp
      have h2 : (tx₂.take (t + 1))[t]'(by simp; omega) = tx₂[t]'(by omega) := by simp
      rw [← h1, ← h2]
      simp [htake]
    have ht₁ : t < tx₁.length := by omega
    have ht₂ : t < tx₂.length := by omega
    rw [flushAllState_succ_of_lt C k F hk ht₁, flushAllState_succ_of_lt C k F hk ht₂, ih', hget]

/-- The deterministic online `k`-wallet policy `FlushAll` (`main.tex:558-564`). -/
noncomputable def flushAllAlg (C : ℝ) (k : ℕ) (hk : 0 < k) (T : ℝ) (F : ℕ) :
    OnlineDiscAlg C k T F where
  run := flushAllSchedule C k F hk
  valid := fun tx _ => flushAllSchedule_valid C k F hk tx
  online := fun tx₁ tx₂ t h₁ h₂ _ _ htake => by
    have htake_t : tx₁.take t = tx₂.take t := by
      have := congrArg (List.take t) htake
      simpa [List.take_take, Nat.min_eq_left (Nat.le_succ t)] using this
    have hst := flushAllState_take_congr C k F hk t (by omega) (by omega) htake_t
    have hget : tx₁[t]'h₁ = tx₂[t]'h₂ := by
      have ha : (tx₁.take (t + 1))[t]'(by simp; omega) = tx₁[t]'h₁ := by simp
      have hb : (tx₂.take (t + 1))[t]'(by simp; omega) = tx₂[t]'h₂ := by simp
      rw [← ha, ← hb]
      simp [htake]
    unfold flushAllSchedule
    simp only [Fin.getElem_fin]
    rw [hst, hget]

/-- `flushAllAlg`'s schedule equals `flushAllSchedule`. -/
theorem flushAllAlg_run (C : ℝ) (k : ℕ) (hk : 0 < k) (T : ℝ) (F : ℕ) (tx : List ℝ) :
    (flushAllAlg C k hk T F).run tx = flushAllSchedule C k F hk tx := by
  rfl

/-! ### Epoch Structure of `FlushAll` -/

private def IsFreshState {k : ℕ} (C : ℝ) (st : DiscState k) : Prop :=
  ∀ w : Fin k, st.cooldown w = 0 ∧ st.rem w = C / k

private theorem isFreshState_init (C : ℝ) (k : ℕ) : IsFreshState C (discInit C k) :=
  fun w => ⟨discInit_cooldown C k w, discInit_rem C k w⟩

private theorem flushAll_accum_invariants {C : ℝ} {k F : ℕ} (hk : 0 < k) {tx : List ℝ}
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ tx.length)
    (hfresh : IsFreshState C (flushAllState C k F hk tx a))
    (hnofl : ∀ i : Fin tx.length, a ≤ i.val → i.val < b →
      (flushAllSchedule C k F hk tx i).flush ⟨0, hk⟩ = false) :
    (∀ w : Fin k, (flushAllState C k F hk tx b).cooldown w = 0) ∧
    (∀ i : Fin tx.length, a ≤ i.val → i.val < b →
      ∃ w : Fin k, (flushAllSchedule C k F hk tx i).settle = some w) ∧
    (∀ w : Fin k,
      C / k - (flushAllState C k F hk tx b).rem w =
        ∑ i : Fin tx.length with
          a ≤ i.val ∧ i.val < b ∧ (flushAllSchedule C k F hk tx i).settle = some w, tx[i]) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    refine ⟨fun w => (hfresh w).1, fun i _ hi => by omega, fun w => ?_⟩
    rw [(hfresh w).2, sub_self]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    omega
  | succ b ih =>
    by_cases hab' : a = b + 1
    · subst hab'
      refine ⟨fun w => (hfresh w).1, fun i hi1 hi2 => by omega, fun w => ?_⟩
      rw [(hfresh w).2, sub_self]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      omega
    · have hab_le : a ≤ b := by omega
      have hb_lt : b < tx.length := by omega
      have hnofl_b : ∀ i : Fin tx.length, a ≤ i.val → i.val < b →
          (flushAllSchedule C k F hk tx i).flush ⟨0, hk⟩ = false :=
        fun i hi1 hi2 => hnofl i hi1 (by omega)
      rcases ih hab_le (by omega) hnofl_b with ⟨hcool_b, hset_b, hrem_b⟩
      have hnf_b : (flushAllSchedule C k F hk tx ⟨b, hb_lt⟩).flush ⟨0, hk⟩ = false :=
        hnofl ⟨b, hb_lt⟩ hab_le (by dsimp only; omega)
      have hcb0 : (flushAllState C k F hk tx b).cooldown ⟨0, hk⟩ = 0 := hcool_b ⟨0, hk⟩
      have hff_some : ∃ w₀ : Fin k,
          firstFitWallet (flushAllState C k F hk tx b).rem tx[b] = some w₀ := by
        cases hff : firstFitWallet (flushAllState C k F hk tx b).rem tx[b] with
        | some w₀ => exact ⟨w₀, rfl⟩
        | none =>
          exfalso
          have hfl_true : (flushAllSchedule C k F hk tx ⟨b, hb_lt⟩).flush ⟨0, hk⟩ = true := by
            unfold flushAllSchedule flushAllAction
            simp [hcb0, hff]
          rw [hfl_true] at hnf_b
          cases hnf_b
      rcases hff_some with ⟨w₀, hw₀⟩
      have hact_b : flushAllSchedule C k F hk tx ⟨b, hb_lt⟩ = ⟨some w₀, fun _ => false⟩ := by
        unfold flushAllSchedule flushAllAction
        simp [hcb0, hw₀]
      have hst_succ : flushAllState C k F hk tx (b + 1) =
          discStep C k F (flushAllState C k F hk tx b) tx[b] ⟨some w₀, fun _ => false⟩ := by
        rw [flushAllState_succ_of_lt C k F hk hb_lt]
        have heq : flushAllAction hk (flushAllState C k F hk tx b) tx[b] =
            ⟨some w₀, fun _ => false⟩ := hact_b
        rw [heq]
      refine ⟨?_, ?_, ?_⟩
      · intro w
        rw [hst_succ, discStep_cooldown]
        simp [hcool_b w]
      · intro i hi1 hi2
        by_cases hib : i.val < b
        · exact hset_b i hi1 hib
        · have hieq : i = ⟨b, hb_lt⟩ := Fin.ext (by dsimp only; omega)
          rw [hieq, hact_b]
          exact ⟨w₀, rfl⟩
      · intro w
        rw [hst_succ, discStep_rem, ite_eq_right (by simp), discRemAfterSettle_eq]
        have hfilt : (Finset.univ.filter fun i : Fin tx.length =>
            a ≤ i.val ∧ i.val < b + 1 ∧ (flushAllSchedule C k F hk tx i).settle = some w) =
            (if some w₀ = some w then {⟨b, hb_lt⟩} else ∅) ∪
              (Finset.univ.filter fun i : Fin tx.length =>
                a ≤ i.val ∧ i.val < b ∧ (flushAllSchedule C k F hk tx i).settle = some w) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          by_cases heq : some w₀ = some w
          · rw [ite_eq_left heq, Finset.mem_singleton]
            constructor
            · rintro ⟨ha, hb1, hs⟩
              by_cases hib : i.val < b
              · exact Or.inr ⟨ha, hib, hs⟩
              · exact Or.inl (Fin.ext (by dsimp only; omega))
            · rintro (rfl | ⟨ha, hb1, hs⟩)
              · refine ⟨hab_le, by dsimp only; omega, ?_⟩
                rw [hact_b]
                exact heq
              · exact ⟨ha, by omega, hs⟩
          · rw [ite_eq_right heq]
            simp only [Finset.notMem_empty, false_or]
            constructor
            · rintro ⟨ha, hb1, hs⟩
              have hne : i.val ≠ b := by
                intro hbe
                have hieq : i = ⟨b, hb_lt⟩ := Fin.ext hbe
                rw [hieq, hact_b] at hs
                exact heq hs
              exact ⟨ha, by omega, hs⟩
            · rintro ⟨ha, hb1, hs⟩
              exact ⟨ha, by omega, hs⟩
        rw [hfilt]
        by_cases hww : some w₀ = some w
        · rw [ite_eq_left hww, ite_eq_left hww]
          have hdisj : Disjoint ({⟨b, hb_lt⟩} : Finset (Fin tx.length))
              (Finset.univ.filter fun i : Fin tx.length =>
                a ≤ i.val ∧ i.val < b ∧ (flushAllSchedule C k F hk tx i).settle = some w) := by
            simp
          rw [Finset.sum_union hdisj, Finset.sum_singleton, ← hrem_b w]
          simp only [Fin.getElem_fin]
          ring
        · rw [ite_eq_right hww, ite_eq_right hww, Finset.empty_union, ← hrem_b w]

private theorem flushAll_after_flush {C : ℝ} {k F : ℕ} (hk : 0 < k) {tx : List ℝ}
    {t : ℕ} (ht : t < tx.length)
    (hfl : (flushAllSchedule C k F hk tx ⟨t, ht⟩).flush ⟨0, hk⟩ = true) :
    (∀ d : ℕ, d ≤ F → t + 1 + d ≤ tx.length →
      ∀ w : Fin k,
        (flushAllState C k F hk tx (t + 1 + d)).cooldown w = F - d ∧
        (flushAllState C k F hk tx (t + 1 + d)).rem w = C / k) ∧
    (∀ i : Fin tx.length, t < i.val → i.val ≤ t + F →
      flushAllSchedule C k F hk tx i = DiscAction.idle k) := by
  have hstep_t : ∀ w : Fin k,
      (flushAllState C k F hk tx (t + 1)).cooldown w = F ∧
      (flushAllState C k F hk tx (t + 1)).rem w = C / k := by
    intro w
    have hfl_all : (flushAllSchedule C k F hk tx ⟨t, ht⟩).flush w = true := by
      rw [flushAllSchedule_flush_uniform]
      exact hfl
    rw [flushAllState_succ_of_lt C k F hk ht, discStep_cooldown, discStep_rem]
    change (if (flushAllSchedule C k F hk tx ⟨t, ht⟩).flush w then F else _) = F ∧
      (if (flushAllSchedule C k F hk tx ⟨t, ht⟩).flush w then C / k else _) = C / k
    rw [ite_eq_left hfl_all, ite_eq_left hfl_all]
    exact ⟨rfl, rfl⟩
  have hmain : ∀ d : ℕ, d ≤ F → t + 1 + d ≤ tx.length →
      ∀ w : Fin k,
        (flushAllState C k F hk tx (t + 1 + d)).cooldown w = F - d ∧
        (flushAllState C k F hk tx (t + 1 + d)).rem w = C / k := by
    intro d
    induction d with
    | zero =>
      intro _ _ w
      simpa using hstep_t w
    | succ d ih =>
      intro hd hlen w
      have hprev := ih (by omega) (by omega)
      have htd : t + 1 + d < tx.length := by omega
      have hcd : (flushAllState C k F hk tx (t + 1 + d)).cooldown ⟨0, hk⟩ ≠ 0 := by
        rw [(hprev ⟨0, hk⟩).1]
        omega
      have hact : flushAllAction hk (flushAllState C k F hk tx (t + 1 + d)) tx[t + 1 + d] =
          DiscAction.idle k := by
        unfold flushAllAction
        rw [ite_eq_right hcd]
      have hidx : t + 1 + (d + 1) = (t + 1 + d) + 1 := by omega
      rw [hidx, flushAllState_succ_of_lt C k F hk htd, hact, discStep_cooldown, discStep_rem]
      simp only [DiscAction.idle_flush, Bool.false_eq_true, ↓reduceIte, discRemAfterSettle_eq,
        DiscAction.idle_settle, reduceCtorEq]
      refine ⟨?_, (hprev w).2⟩
      rw [(hprev w).1]
      omega
  refine ⟨hmain, ?_⟩
  intro i hi1 hi2
  let d := i.val - (t + 1)
  have hd : d < F := by omega
  have hid : t + 1 + d = i.val := by omega
  have hcd : (flushAllState C k F hk tx i.val).cooldown ⟨0, hk⟩ ≠ 0 := by
    rw [← hid, (hmain d (by omega) (by omega) ⟨0, hk⟩).1]
    omega
  unfold flushAllSchedule flushAllAction
  rw [ite_eq_right hcd]

private theorem flushAll_epoch_master {C C_opt L T : ℝ} (hC_opt : 0 ≤ C_opt) (hL : 0 < L)
    {k F : ℕ} (hk : 0 < k) {tx : List ℝ} (htx : IsValidTxSeq T tx)
    {g : GenSchedule tx.length} (hg : ValidGenSchedule C_opt F tx g)
    (hepoch : ∀ (a t : ℕ) (ht : t < tx.length), a ≤ t →
      IsFreshState C (flushAllState C k F hk tx a) →
      (∀ i : Fin tx.length, a ≤ i.val → i.val < t →
        (flushAllSchedule C k F hk tx i).flush ⟨0, hk⟩ = false) →
      (flushAllSchedule C k F hk tx ⟨t, ht⟩).flush ⟨0, hk⟩ = true →
      L ≤ ∑ i : Fin tx.length with a ≤ i.val ∧ i.val < t, tx[i]) :
    genValue tx g ≤ (1 + C_opt / L) * discValue tx (flushAllSchedule C k F hk tx) := by
  let s := flushAllSchedule C k F hk tx
  have hrec : ∀ m : ℕ, ∀ a : ℕ, a ≤ tx.length → tx.length - a ≤ m →
      IsFreshState C (flushAllState C k F hk tx a) →
      genSettledBefore tx g tx.length - genSettledBefore tx g a ≤
        (1 + C_opt / L) * (∑ i : Fin tx.length with a ≤ i.val, discStepVal tx s i) := by
    intro m
    induction m with
    | zero =>
      intro a ha hle _
      have haeq : a = tx.length := by omega
      subst haeq
      rw [sub_self]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ => discStepVal_nonneg htx s i)
    | succ m ih =>
      intro a ha hle hfresh
      let flSet : Finset (Fin tx.length) :=
        Finset.univ.filter fun i : Fin tx.length => a ≤ i.val ∧ (s i).flush ⟨0, hk⟩ = true
      by_cases hne : flSet.Nonempty
      · let tFin : Fin tx.length := flSet.min' hne
        have ht_mem : tFin ∈ flSet := Finset.min'_mem flSet hne
        simp only [flSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht_mem
        rcases ht_mem with ⟨hat, hflt⟩
        have hnofl : ∀ i : Fin tx.length, a ≤ i.val → i.val < tFin.val →
            (s i).flush ⟨0, hk⟩ = false := by
          intro i hi1 hi2
          cases hfi : (s i).flush ⟨0, hk⟩
          · rfl
          · exfalso
            have hi_mem : i ∈ flSet := by
              simp only [flSet, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hi1, hfi⟩
            exact absurd hi2 (not_lt.mpr (Finset.min'_le flSet i hi_mem))
        have hacc := flushAll_accum_invariants hk hat tFin.isLt.le hfresh hnofl
        have hV_lb : L ≤ ∑ i : Fin tx.length with a ≤ i.val ∧ i.val < tFin.val, tx[i] :=
          hepoch a tFin.val tFin.isLt hat hfresh hnofl hflt
        let V := ∑ i : Fin tx.length with a ≤ i.val ∧ i.val < tFin.val, tx[i]
        let a' := min (tFin.val + F + 1) tx.length
        have ha'_le : a' ≤ tx.length := Nat.min_le_right _ _
        have ht_lt_a' : tFin.val < a' := by simp only [a']; omega
        have hg_acc : genSettledBefore tx g tFin.val - genSettledBefore tx g a ≤ V := by
          rw [genSettledBefore_sub_eq_sum tx g hat]
          exact Finset.sum_le_sum fun i _ => genStepVal_le_tx htx g i
        have hg_fl : genSettledBefore tx g a' - genSettledBefore tx g tFin.val ≤ C_opt := by
          have hsub := hg.genValue_interval_le_collateral hC_opt
            (a := tFin.val) (b := a' - 1) (by omega) (by simp only [a']; omega)
          have hb1 : a' - 1 + 1 = a' := by omega
          rw [hb1] at hsub
          exact hsub
        have hFA_epoch :
            V ≤ ∑ i : Fin tx.length with a ≤ i.val ∧ i.val < a', discStepVal tx s i := by
          calc
            V = ∑ i : Fin tx.length with a ≤ i.val ∧ i.val < tFin.val, discStepVal tx s i := by
                apply Finset.sum_congr rfl
                intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                rcases hacc.2.1 i hi.1 hi.2 with ⟨w, hw⟩
                exact (discStepVal_of_some hw).symm
            _ ≤ ∑ i : Fin tx.length with a ≤ i.val ∧ i.val < a', discStepVal tx s i := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro i hi
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                  exact ⟨hi.1, by omega⟩
                · intro i _ _
                  exact discStepVal_nonneg htx s i
        have hratio_epoch : genSettledBefore tx g a' - genSettledBefore tx g a ≤
            (1 + C_opt / L) *
              (∑ i : Fin tx.length with a ≤ i.val ∧ i.val < a', discStepVal tx s i) := by
          have hCL : C_opt ≤ (C_opt / L) * V := by
            have h1 : (C_opt / L) * L = C_opt := div_mul_cancel₀ C_opt hL.ne'
            have h2 : (C_opt / L) * L ≤ (C_opt / L) * V :=
              mul_le_mul_of_nonneg_left hV_lb (by positivity)
            linarith
          have h1 : (1 + C_opt / L) * V ≤ (1 + C_opt / L) *
              (∑ i : Fin tx.length with a ≤ i.val ∧ i.val < a', discStepVal tx s i) :=
            mul_le_mul_of_nonneg_left hFA_epoch (by positivity)
          linarith
        have htail : genSettledBefore tx g tx.length - genSettledBefore tx g a' ≤
            (1 + C_opt / L) * (∑ i : Fin tx.length with a' ≤ i.val, discStepVal tx s i) := by
          by_cases ha'_end : a' = tx.length
          · rw [ha'_end, sub_self]
            exact mul_nonneg (by positivity)
              (Finset.sum_nonneg fun i _ => discStepVal_nonneg htx s i)
          · have ha'_eq : a' = tFin.val + F + 1 := by simp only [a'] at ha'_end ⊢; omega
            have hfresh' : IsFreshState C (flushAllState C k F hk tx a') := by
              intro w
              have haf := (flushAll_after_flush hk tFin.isLt hflt).1 F le_rfl (by omega) w
              have hidx : tFin.val + 1 + F = a' := by omega
              rw [hidx] at haf
              simpa using haf
            exact ih a' ha'_le (by omega) hfresh'
        have hsplit : (∑ i : Fin tx.length with a ≤ i.val, discStepVal tx s i) =
            (∑ i : Fin tx.length with a ≤ i.val ∧ i.val < a', discStepVal tx s i) +
            (∑ i : Fin tx.length with a' ≤ i.val, discStepVal tx s i) := by
          have hunion : (Finset.univ.filter fun i : Fin tx.length => a ≤ i.val) =
              (Finset.univ.filter fun i : Fin tx.length => a ≤ i.val ∧ i.val < a') ∪
              (Finset.univ.filter fun i : Fin tx.length => a' ≤ i.val) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            omega
          have hdisj : Disjoint
              (Finset.univ.filter fun i : Fin tx.length => a ≤ i.val ∧ i.val < a')
              (Finset.univ.filter fun i : Fin tx.length => a' ≤ i.val) := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
            omega
          rw [hunion, Finset.sum_union hdisj]
        rw [hsplit]
        linarith
      · have hnofl : ∀ i : Fin tx.length, a ≤ i.val → i.val < tx.length →
            (s i).flush ⟨0, hk⟩ = false := by
          intro i hi1 _
          cases hfi : (s i).flush ⟨0, hk⟩
          · rfl
          · exfalso
            exact hne ⟨i, by simp [flSet, hi1, hfi]⟩
        have hacc := flushAll_accum_invariants hk ha le_rfl hfresh hnofl
        rw [genSettledBefore_sub_eq_sum tx g ha]
        have hfilt_eq :
            (Finset.univ.filter fun i : Fin tx.length => a ≤ i.val ∧ i.val < tx.length) =
              Finset.univ.filter (fun i : Fin tx.length => a ≤ i.val) := by
          ext i
          simp
        rw [hfilt_eq]
        have hle_sum : (∑ i : Fin tx.length with a ≤ i.val, genStepVal tx g i) ≤
            ∑ i : Fin tx.length with a ≤ i.val, discStepVal tx s i := by
          apply Finset.sum_le_sum
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rcases hacc.2.1 i hi i.isLt with ⟨w, hw⟩
          rw [discStepVal_of_some hw]
          exact genStepVal_le_tx htx g i
        have hnonneg : 0 ≤ ∑ i : Fin tx.length with a ≤ i.val, discStepVal tx s i :=
          Finset.sum_nonneg fun i _ => discStepVal_nonneg htx s i
        have h1le : 1 ≤ 1 + C_opt / L := by
          have : 0 ≤ C_opt / L := by positivity
          linarith
        nlinarith
  have htop := hrec tx.length 0 (Nat.zero_le _) le_rfl (isFreshState_init C k)
  rw [genSettledBefore_length, genSettledBefore_zero, sub_zero] at htop
  have hfilt0 : (Finset.univ.filter fun i : Fin tx.length => 0 ≤ i.val) = Finset.univ := by
    ext i
    simp
  rw [hfilt0, ← discValue_eq_sum] at htop
  exact htop

/-! ### Theorem 1: `FlushAll` for `r = k * T / C < 1` -/

private theorem flushAll_epoch_lb_general {C T : ℝ} {k F : ℕ} (hk : 0 < k) {tx : List ℝ}
    (htx : IsValidTxSeq T tx) {a t : ℕ} (ht : t < tx.length) (hat : a ≤ t)
    (hfresh : IsFreshState C (flushAllState C k F hk tx a))
    (hnofl : ∀ i : Fin tx.length, a ≤ i.val → i.val < t →
      (flushAllSchedule C k F hk tx i).flush ⟨0, hk⟩ = false)
    (hflt : (flushAllSchedule C k F hk tx ⟨t, ht⟩).flush ⟨0, hk⟩ = true) :
    C - (k : ℝ) * T ≤ ∑ i : Fin tx.length with a ≤ i.val ∧ i.val < t, tx[i] := by
  have hacc := flushAll_accum_invariants hk hat ht.le hfresh hnofl
  have hct0 : (flushAllState C k F hk tx t).cooldown ⟨0, hk⟩ = 0 := hacc.1 ⟨0, hk⟩
  have hff_none : firstFitWallet (flushAllState C k F hk tx t).rem tx[t] = none := by
    cases hff : firstFitWallet (flushAllState C k F hk tx t).rem tx[t] with
    | none => rfl
    | some w₀ =>
      exfalso
      have : (flushAllSchedule C k F hk tx ⟨t, ht⟩).flush ⟨0, hk⟩ = false := by
        unfold flushAllSchedule flushAllAction
        simp [hct0, hff]
      rw [this] at hflt
      cases hflt
  have hrem_lt : ∀ w : Fin k, (flushAllState C k F hk tx t).rem w < tx[t] :=
    firstFitWallet_eq_none_iff.mp hff_none
  have htxt : tx[t] ≤ T := htx.le_max_get ⟨t, ht⟩
  have hsum_ck : ∑ _w : Fin k, (C / (k : ℝ) - T) = C - (k : ℝ) * T := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp
  have hsum_used : ∑ w : Fin k, (C / (k : ℝ) - (flushAllState C k F hk tx t).rem w) =
      ∑ i : Fin tx.length with a ≤ i.val ∧ i.val < t, tx[i] := by
    have h1 : ∑ w : Fin k, (C / (k : ℝ) - (flushAllState C k F hk tx t).rem w) =
        ∑ w : Fin k, ∑ i : Fin tx.length with
          a ≤ i.val ∧ i.val < t ∧ (flushAllSchedule C k F hk tx i).settle = some w, tx[i] :=
      Finset.sum_congr rfl fun w _ => hacc.2.2 w
    rw [h1]
    have h2 : ∀ w : Fin k,
        (∑ i : Fin tx.length with
          a ≤ i.val ∧ i.val < t ∧ (flushAllSchedule C k F hk tx i).settle = some w, tx[i]) =
        ∑ i : Fin tx.length with a ≤ i.val ∧ i.val < t,
          if (flushAllSchedule C k F hk tx i).settle = some w then tx[i] else 0 := by
      intro w
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    simp_rw [h2]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hacc.2.1 i hi.1 hi.2 with ⟨w₀, hw₀⟩
    rw [Finset.sum_eq_single w₀]
    · simp [hw₀]
    · intro w _ hw
      simp [hw₀, Ne.symm hw]
    · intro hw
      exact absurd (Finset.mem_univ w₀) hw
  rw [← hsum_ck, ← hsum_used]
  apply Finset.sum_le_sum
  intro w _
  linarith [hrem_lt w]

/-- Theorem 1 (`theorem: FA in general case`, `main.tex:571-575`) strengthened against
`OPT[Gen^C_T]` with zero additive constant: for `r = k * T / C < 1`,
`OPT[Gen^C_T; Tx] ≤ ((2 - r) / (1 - r)) * FlushAll[Disc^{C,k}_T; Tx]`. -/
theorem flushAll_competitive_general {C T : ℝ} (hC : 0 < C) {k F : ℕ} (hk : 0 < k)
    (hr : (k : ℝ) * T / C < 1) {tx : List ℝ} (htx : IsValidTxSeq T tx) :
    genOpt C F tx ≤
      ((2 - (k : ℝ) * T / C) / (1 - (k : ℝ) * T / C)) *
        discValue tx ((flushAllAlg C k hk T F).run tx) := by
  have hL : 0 < C - (k : ℝ) * T := by
    have hlt : (k : ℝ) * T < C := (div_lt_one hC).mp hr
    linarith
  have hratio : 1 + C / (C - (k : ℝ) * T) =
      (2 - (k : ℝ) * T / C) / (1 - (k : ℝ) * T / C) := by
    have hCne : C ≠ 0 := hC.ne'
    have hden : C - (k : ℝ) * T ≠ 0 := hL.ne'
    have hden' : 1 - (k : ℝ) * T / C ≠ 0 := by linarith
    field_simp
    ring
  rw [← hratio, flushAllAlg_run]
  refine genOpt_le fun g hg => ?_
  exact flushAll_epoch_master hC.le hL hk htx hg
    (fun a t ht hat hfresh hnofl hflt => flushAll_epoch_lb_general hk htx ht hat hfresh hnofl hflt)

/-- Theorem 1 (`theorem: FA in general case`, `main.tex:571-575`):
`FlushAll` is `(2 - r) / (1 - r)`-competitive in `Disc^{C,k}_T`, where `r = k * T / C < 1`. -/
theorem flushAll_competitive {C T : ℝ} (hC : 0 < C) {k F : ℕ} (hk : 0 < k)
    (hr : (k : ℝ) * T / C < 1) :
    IsDiscCompetitive (flushAllAlg C k hk T F)
      ((2 - (k : ℝ) * T / C) / (1 - (k : ℝ) * T / C)) := by
  rw [isDiscCompetitive_iff]
  refine ⟨0, fun tx htx => ?_⟩
  rw [add_zero]
  exact (discOpt_le_genOpt hC.le hk htx).trans (flushAll_competitive_general hC hk hr htx)

/-! ### `k`-Wallet Profit-Margin / Flush-Cost Bound for `FlushAll` (`main.tex:729`) -/

private theorem flushAll_flushes_mul_le_value {C T : ℝ} {k F : ℕ} (hk : 0 < k)
    (hr : (k : ℝ) * T < C) {tx : List ℝ} (htx : IsValidTxSeq T tx) :
    (discFlushes (flushAllSchedule C k F hk tx) : ℝ) * (C / (k : ℝ) - T) ≤
      discValue tx (flushAllSchedule C k F hk tx) := by
  let s := flushAllSchedule C k F hk tx
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hckT : 0 < C / (k : ℝ) - T := by
    have : T < C / (k : ℝ) := (lt_div_iff₀ hkR).mpr (by linarith)
    linarith
  have hrec : ∀ m : ℕ, ∀ a : ℕ, a ≤ tx.length → tx.length - a ≤ m →
      IsFreshState C (flushAllState C k F hk tx a) →
      ((∑ i : Fin tx.length with a ≤ i.val,
        (Finset.univ.filter fun w : Fin k => (s i).flush w = true).card : ℕ) : ℝ) *
          (C / (k : ℝ) - T) ≤
        ∑ i : Fin tx.length with a ≤ i.val, discStepVal tx s i := by
    intro m
    induction m with
    | zero =>
      intro a ha hle _
      have haeq : a = tx.length := by omega
      subst haeq
      have hemp : (Finset.univ.filter fun i : Fin tx.length => tx.length ≤ i.val) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      simp [hemp]
    | succ m ih =>
      intro a ha hle hfresh
      let flSet : Finset (Fin tx.length) :=
        Finset.univ.filter fun i : Fin tx.length => a ≤ i.val ∧ (s i).flush ⟨0, hk⟩ = true
      by_cases hne : flSet.Nonempty
      · let tFin : Fin tx.length := flSet.min' hne
        have ht_mem : tFin ∈ flSet := Finset.min'_mem flSet hne
        simp only [flSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht_mem
        rcases ht_mem with ⟨hat, hflt⟩
        have hnofl : ∀ i : Fin tx.length, a ≤ i.val → i.val < tFin.val →
            (s i).flush ⟨0, hk⟩ = false := by
          intro i hi1 hi2
          cases hfi : (s i).flush ⟨0, hk⟩
          · rfl
          · exfalso
            have hi_mem : i ∈ flSet := by
              simp only [flSet, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hi1, hfi⟩
            exact absurd hi2 (not_lt.mpr (Finset.min'_le flSet i hi_mem))
        have hacc := flushAll_accum_invariants hk hat tFin.isLt.le hfresh hnofl
        have hV_lb := flushAll_epoch_lb_general hk htx tFin.isLt hat hfresh hnofl hflt
        let a' := min (tFin.val + F + 1) tx.length
        have ha'_le : a' ≤ tx.length := Nat.min_le_right _ _
        have ht_lt_a' : tFin.val < a' := by simp only [a']; omega
        have hfl_epoch : (∑ i : Fin tx.length with a ≤ i.val ∧ i.val < a',
            (Finset.univ.filter fun w : Fin k => (s i).flush w = true).card) = k := by
          rw [Finset.sum_eq_single tFin]
          · have hfl_all : ∀ w : Fin k, (s tFin).flush w = true := by
              intro w
              rw [flushAllSchedule_flush_uniform]
              exact hflt
            have hfilt : (Finset.univ.filter fun w : Fin k => (s tFin).flush w = true) =
                Finset.univ := by
              ext w; simp [hfl_all w]
            rw [hfilt, Finset.card_univ, Fintype.card_fin]
          · intro i hi hne_i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hfl_none : ∀ w : Fin k, (s i).flush w = false := by
              intro w
              rw [flushAllSchedule_flush_uniform]
              by_cases hilt : i.val < tFin.val
              · exact hnofl i hi.1 hilt
              · have hig : tFin.val < i.val := by
                  have : i.val ≠ tFin.val := fun heq => hne_i (Fin.ext heq)
                  omega
                have hidle := (flushAll_after_flush hk tFin.isLt hflt).2 i hig
                  (by simp only [a'] at hi; omega)
                change (flushAllSchedule C k F hk tx i).flush ⟨0, hk⟩ = false
                rw [hidle, DiscAction.idle_flush]
            simp [hfl_none]
          · intro hnt
            exfalso
            apply hnt
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hat, ht_lt_a'⟩
        have hFA_epoch : (k : ℝ) * (C / (k : ℝ) - T) ≤
            ∑ i : Fin tx.length with a ≤ i.val ∧ i.val < a', discStepVal tx s i := by
          have hkC : (k : ℝ) * (C / (k : ℝ) - T) = C - (k : ℝ) * T := by
            have hkRne : (k : ℝ) ≠ 0 := hkR.ne'
            field_simp
          rw [hkC]
          calc
            C - (k : ℝ) * T
              ≤ ∑ i : Fin tx.length with a ≤ i.val ∧ i.val < tFin.val, tx[i] := hV_lb
            _ = ∑ i : Fin tx.length with a ≤ i.val ∧ i.val < tFin.val, discStepVal tx s i := by
                apply Finset.sum_congr rfl
                intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                rcases hacc.2.1 i hi.1 hi.2 with ⟨w, hw⟩
                exact (discStepVal_of_some hw).symm
            _ ≤ ∑ i : Fin tx.length with a ≤ i.val ∧ i.val < a', discStepVal tx s i := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro i hi
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                  exact ⟨hi.1, by omega⟩
                · intro i _ _
                  exact discStepVal_nonneg htx s i
        have htail : ((∑ i : Fin tx.length with a' ≤ i.val,
            (Finset.univ.filter fun w : Fin k => (s i).flush w = true).card : ℕ) : ℝ) *
              (C / (k : ℝ) - T) ≤
            ∑ i : Fin tx.length with a' ≤ i.val, discStepVal tx s i := by
          by_cases ha'_end : a' = tx.length
          · rw [ha'_end]
            have hemp : (Finset.univ.filter fun i : Fin tx.length => tx.length ≤ i.val) = ∅ := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]
              omega
            simp [hemp]
          · have ha'_eq : a' = tFin.val + F + 1 := by simp only [a'] at ha'_end ⊢; omega
            have hfresh' : IsFreshState C (flushAllState C k F hk tx a') := by
              intro w
              have haf := (flushAll_after_flush hk tFin.isLt hflt).1 F le_rfl (by omega) w
              have hidx : tFin.val + 1 + F = a' := by omega
              rw [hidx] at haf
              simpa using haf
            exact ih a' ha'_le (by omega) hfresh'
        have hunion : (Finset.univ.filter fun i : Fin tx.length => a ≤ i.val) =
            (Finset.univ.filter fun i : Fin tx.length => a ≤ i.val ∧ i.val < a') ∪
            (Finset.univ.filter fun i : Fin tx.length => a' ≤ i.val) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          omega
        have hdisj : Disjoint
            (Finset.univ.filter fun i : Fin tx.length => a ≤ i.val ∧ i.val < a')
            (Finset.univ.filter fun i : Fin tx.length => a' ≤ i.val) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
          omega
        rw [hunion, Finset.sum_union hdisj, Finset.sum_union hdisj, hfl_epoch, Nat.cast_add,
          add_mul]
        linarith
      · have hfl_zero : (∑ i : Fin tx.length with a ≤ i.val,
            (Finset.univ.filter fun w : Fin k => (s i).flush w = true).card) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hf0 : (s i).flush ⟨0, hk⟩ = false := by
            cases hf : (s i).flush ⟨0, hk⟩
            · rfl
            · exact absurd ⟨i, by simp [flSet, hi, hf]⟩ hne
          have hfl_all : ∀ w : Fin k, (s i).flush w = false := by
            intro w
            rw [flushAllSchedule_flush_uniform]
            exact hf0
          simp [hfl_all]
        rw [hfl_zero, Nat.cast_zero, zero_mul]
        exact Finset.sum_nonneg fun i _ => discStepVal_nonneg htx s i
  have htop := hrec tx.length 0 (Nat.zero_le _) le_rfl (isFreshState_init C k)
  have hfilt0 : (Finset.univ.filter fun i : Fin tx.length => 0 ≤ i.val) = Finset.univ := by
    ext i; simp
  rw [hfilt0, ← discFlushes_eq_sum, ← discValue_eq_sum] at htop
  exact htop

/-- Profit-margin / flush-cost competitive bound for `FlushAll` (`main.tex:722-730`):
assuming `0 ≤ T`, `r = k * T / C < 1`, and `p / τ > k / (C - k * T)`, `FlushAll` is competitive
with ratio `((2 - r) / (1 - r)) * ((p / τ - k / C) / (p / τ - k / (C - k * T)))`. -/
theorem flushAll_profit_competitive {C T p τ : ℝ} (hC : 0 < C) (hT : 0 ≤ T) (hτ : 0 < τ)
    {k F : ℕ} (hk : 0 < k) (hr : (k : ℝ) * T / C < 1)
    (hp : (k : ℝ) / (C - (k : ℝ) * T) < p / τ) :
    IsDiscProfitCompetitive p τ (flushAllAlg C k hk T F)
      (((2 - (k : ℝ) * T / C) / (1 - (k : ℝ) * T / C)) *
        ((p / τ - (k : ℝ) / C) / (p / τ - (k : ℝ) / (C - (k : ℝ) * T)))) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkT_lt : (k : ℝ) * T < C := (div_lt_one hC).mp hr
  have hC_sub : 0 < C - (k : ℝ) * T := by linarith
  have hckT : 0 < C / (k : ℝ) - T := by
    have : T < C / (k : ℝ) := (lt_div_iff₀ hkR).mpr (by linarith)
    linarith
  have hden_pos : 0 < p - τ * (k : ℝ) / (C - (k : ℝ) * T) := by
    have h1 : τ * ((k : ℝ) / (C - (k : ℝ) * T)) < τ * (p / τ) :=
      mul_lt_mul_of_pos_left hp hτ
    have h2 : τ * (p / τ) = p := mul_div_cancel₀ p hτ.ne'
    have h3 : τ * ((k : ℝ) / (C - (k : ℝ) * T)) = τ * (k : ℝ) / (C - (k : ℝ) * T) := by ring
    linarith
  have hnum_pos : 0 < p - τ * (k : ℝ) / C := by
    have hle : (k : ℝ) / C ≤ (k : ℝ) / (C - (k : ℝ) * T) :=
      div_le_div_of_nonneg_left hkR.le hC_sub (by nlinarith)
    have h1 : τ * ((k : ℝ) / C) ≤ τ * ((k : ℝ) / (C - (k : ℝ) * T)) :=
      mul_le_mul_of_nonneg_left hle hτ.le
    have h2 : τ * ((k : ℝ) / C) = τ * (k : ℝ) / C := by ring
    have h3 : τ * ((k : ℝ) / (C - (k : ℝ) * T)) = τ * (k : ℝ) / (C - (k : ℝ) * T) := by ring
    linarith
  rw [isDiscProfitCompetitive_iff]
  refine ⟨(k : ℝ) * τ, fun tx htx => ?_⟩
  refine discProfitOpt_le fun s hs => ?_
  have hopt_prof := hs.discProfit_le_value_bound (p := p) hC hτ.le hk htx
  have hval_cmp : discValue tx s ≤
      ((2 - (k : ℝ) * T / C) / (1 - (k : ℝ) * T / C)) *
        discValue tx ((flushAllAlg C k hk T F).run tx) :=
    (discValue_le_discOpt hs).trans
      ((discOpt_le_genOpt hC.le hk htx).trans (flushAll_competitive_general hC hk hr htx))
  have hFA_fl := flushAll_flushes_mul_le_value (F := F) hk hkT_lt htx
  have hFA_fl_div : (discFlushes ((flushAllAlg C k hk T F).run tx) : ℝ) ≤
      (k : ℝ) * discValue tx ((flushAllAlg C k hk T F).run tx) / (C - (k : ℝ) * T) := by
    rw [flushAllAlg_run]
    have h1 : (discFlushes (flushAllSchedule C k F hk tx) : ℝ) ≤
        discValue tx (flushAllSchedule C k F hk tx) / (C / (k : ℝ) - T) :=
      (le_div_iff₀ hckT).mpr hFA_fl
    have h2 : discValue tx (flushAllSchedule C k F hk tx) / (C / (k : ℝ) - T) =
        (k : ℝ) * discValue tx (flushAllSchedule C k F hk tx) / (C - (k : ℝ) * T) := by
      have hkRne : (k : ℝ) ≠ 0 := hkR.ne'
      have hckne : C / (k : ℝ) - T ≠ 0 := hckT.ne'
      have hCne : C - (k : ℝ) * T ≠ 0 := hC_sub.ne'
      field_simp
    linarith
  have hFA_prof : discValue tx ((flushAllAlg C k hk T F).run tx) *
      (p - τ * (k : ℝ) / (C - (k : ℝ) * T)) ≤
      discProfit p τ tx ((flushAllAlg C k hk T F).run tx) := by
    rw [discProfit_eq]
    have hmul := mul_le_mul_of_nonneg_left hFA_fl_div hτ.le
    have heq : discValue tx ((flushAllAlg C k hk T F).run tx) *
        (p - τ * (k : ℝ) / (C - (k : ℝ) * T)) =
        p * discValue tx ((flushAllAlg C k hk T F).run tx) -
          τ * ((k : ℝ) * discValue tx ((flushAllAlg C k hk T F).run tx) / (C - (k : ℝ) * T)) := by
      ring
    linarith
  have hratio_eq : (p / τ - (k : ℝ) / C) / (p / τ - (k : ℝ) / (C - (k : ℝ) * T)) =
      (p - τ * (k : ℝ) / C) / (p - τ * (k : ℝ) / (C - (k : ℝ) * T)) := by
    have hτne : τ ≠ 0 := hτ.ne'
    have hCne : C ≠ 0 := hC.ne'
    have hCsne : C - (k : ℝ) * T ≠ 0 := hC_sub.ne'
    have hd1 : p - τ * (k : ℝ) / (C - (k : ℝ) * T) ≠ 0 := hden_pos.ne'
    have hd2 : p / τ - (k : ℝ) / (C - (k : ℝ) * T) ≠ 0 := by linarith
    field_simp
  rw [hratio_eq]
  have hα_nonneg : 0 ≤ (2 - (k : ℝ) * T / C) / (1 - (k : ℝ) * T / C) := by
    have h1 : 0 < 1 - (k : ℝ) * T / C := by linarith
    have h2 : 0 < 2 - (k : ℝ) * T / C := by linarith
    positivity
  have hchain : discValue tx s * (p - τ * (k : ℝ) / C) ≤
      ((2 - (k : ℝ) * T / C) / (1 - (k : ℝ) * T / C)) *
        ((p - τ * (k : ℝ) / C) / (p - τ * (k : ℝ) / (C - (k : ℝ) * T))) *
        discProfit p τ tx ((flushAllAlg C k hk T F).run tx) := by
    have h1 := mul_le_mul_of_nonneg_right hval_cmp hnum_pos.le
    have h2 : discValue tx ((flushAllAlg C k hk T F).run tx) ≤
        discProfit p τ tx ((flushAllAlg C k hk T F).run tx) /
          (p - τ * (k : ℝ) / (C - (k : ℝ) * T)) :=
      (le_div_iff₀ hden_pos).mpr hFA_prof
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hα_nonneg hnum_pos.le)
    have h4 : ((2 - (k : ℝ) * T / C) / (1 - (k : ℝ) * T / C)) *
        (p - τ * (k : ℝ) / C) *
        (discProfit p τ tx ((flushAllAlg C k hk T F).run tx) /
          (p - τ * (k : ℝ) / (C - (k : ℝ) * T))) =
        ((2 - (k : ℝ) * T / C) / (1 - (k : ℝ) * T / C)) *
          ((p - τ * (k : ℝ) / C) / (p - τ * (k : ℝ) / (C - (k : ℝ) * T))) *
          discProfit p τ tx ((flushAllAlg C k hk T F).run tx) := by
      ring
    linarith
  linarith

/-! ### Theorem 4: `FlushAll` for `k > 1` and `r ≤ 1` -/

private theorem flushAll_epoch_lb_extreme {C T : ℝ} {k F : ℕ} (hk : 1 < k)
    (hT : (k : ℝ) * T ≤ C) {tx : List ℝ} (htx : IsValidTxSeq T tx)
    {a t : ℕ} (ht : t < tx.length) (hat : a ≤ t)
    (hfresh : IsFreshState C (flushAllState C k F (by omega) tx a))
    (hnofl : ∀ i : Fin tx.length, a ≤ i.val → i.val < t →
      (flushAllSchedule C k F (by omega) tx i).flush ⟨0, by omega⟩ = false)
    (hflt : (flushAllSchedule C k F (by omega) tx ⟨t, ht⟩).flush ⟨0, by omega⟩ = true) :
    C / 2 ≤ ∑ i : Fin tx.length with a ≤ i.val ∧ i.val < t, tx[i] := by
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hacc := flushAll_accum_invariants hk0 hat ht.le hfresh hnofl
  have hct0 : (flushAllState C k F hk0 tx t).cooldown ⟨0, hk0⟩ = 0 := hacc.1 ⟨0, hk0⟩
  have hff_none : firstFitWallet (flushAllState C k F hk0 tx t).rem tx[t] = none := by
    cases hff : firstFitWallet (flushAllState C k F hk0 tx t).rem tx[t] with
    | none => rfl
    | some w₀ =>
      exfalso
      have : (flushAllSchedule C k F hk0 tx ⟨t, ht⟩).flush ⟨0, hk0⟩ = false := by
        unfold flushAllSchedule flushAllAction
        simp [hct0, hff]
      rw [this] at hflt
      cases hflt
  have hrem_lt : ∀ w : Fin k, (flushAllState C k F hk0 tx t).rem w < tx[t] :=
    firstFitWallet_eq_none_iff.mp hff_none
  have hTck : T ≤ C / (k : ℝ) := (le_div_iff₀ hkR).mpr (by linarith)
  have htxt : tx[t] ≤ C / (k : ℝ) := (htx.le_max_get ⟨t, ht⟩).trans hTck
  let v : Fin k → ℝ := fun w => C / (k : ℝ) - (flushAllState C k F hk0 tx t).rem w
  have hrem_anti : ∀ (w : Fin k) (i : ℕ), a ≤ i → i ≤ t →
      (flushAllState C k F hk0 tx t).rem w ≤ (flushAllState C k F hk0 tx i).rem w := by
    intro w i hai hit
    have hstep_le : ∀ j : ℕ, a ≤ j → j < t →
        (flushAllState C k F hk0 tx (j + 1)).rem w ≤ (flushAllState C k F hk0 tx j).rem w := by
      intro j haj hjt
      have hjlen : j < tx.length := by omega
      have hflw : (flushAllSchedule C k F hk0 tx ⟨j, hjlen⟩).flush w = false := by
        rw [flushAllSchedule_flush_uniform]
        exact hnofl ⟨j, hjlen⟩ haj hjt
      rw [flushAllState_succ_of_lt C k F hk0 hjlen, discStep_rem]
      change (if (flushAllSchedule C k F hk0 tx ⟨j, hjlen⟩).flush w then C / k else
        discRemAfterSettle _ _ (flushAllSchedule C k F hk0 tx ⟨j, hjlen⟩) w) ≤ _
      rw [ite_eq_right (by simp [hflw]), discRemAfterSettle_eq]
      have htxj : 0 ≤ tx[j] := htx.nonneg_get ⟨j, hjlen⟩
      split_ifs
      · linarith
      · exact le_rfl
    have hdiff : ∀ d : ℕ, i + d ≤ t →
        (flushAllState C k F hk0 tx (i + d)).rem w ≤ (flushAllState C k F hk0 tx i).rem w := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ihd =>
        intro hd
        have h1 := hstep_le (i + d) (by omega) (by omega)
        have h2 := ihd (by omega)
        have hidx : i + (d + 1) = (i + d) + 1 := by omega
        rw [hidx]
        linarith
    have htd : i + (t - i) = t := by omega
    rw [← htd]
    exact hdiff (t - i) (by omega)
  have hpair_lt : ∀ w₁ w₂ : Fin k, w₁.val < w₂.val → C / (k : ℝ) < v w₁ + v w₂ := by
    intro w₁ w₂ hw12
    have hv2_pos : 0 < v w₂ := by
      dsimp only [v]
      linarith [hrem_lt w₂, htxt]
    have hv2_sum := hacc.2.2 w₂
    have hex : ∃ i₀ : Fin tx.length,
        a ≤ i₀.val ∧ i₀.val < t ∧ (flushAllSchedule C k F hk0 tx i₀).settle = some w₂ := by
      by_contra hnone
      push Not at hnone
      have hzero : (∑ i : Fin tx.length with
          a ≤ i.val ∧ i.val < t ∧
            (flushAllSchedule C k F hk0 tx i).settle = some w₂, tx[i]) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact absurd hi.2.2 (hnone i hi.1 hi.2.1)
      have hv2_eq : v w₂ = 0 := by
        dsimp only [v]
        rw [hv2_sum, hzero]
      linarith
    rcases hex with ⟨i₀, hi0a, hi0t, hi0set⟩
    have hff_i0 : firstFitWallet (flushAllState C k F hk0 tx i₀.val).rem tx[i₀] = some w₂ := by
      have hci0 : (flushAllState C k F hk0 tx i₀.val).cooldown ⟨0, hk0⟩ = 0 :=
        (flushAll_accum_invariants hk0 hi0a i₀.isLt.le hfresh
          (fun i h1 h2 => hnofl i h1 (by omega))).1 ⟨0, hk0⟩
      unfold flushAllSchedule flushAllAction at hi0set
      rw [ite_eq_left hci0] at hi0set
      simp only [Fin.getElem_fin] at hi0set ⊢
      cases hff : firstFitWallet (flushAllState C k F hk0 tx i₀.val).rem tx[i₀.val] with
      | none => simp [hff] at hi0set
      | some w' =>
        simp only [hff, Option.some.injEq] at hi0set
        rw [hi0set]
    have hrem1_lt : (flushAllState C k F hk0 tx i₀.val).rem w₁ < tx[i₀] :=
      (firstFitWallet_eq_some_iff.mp hff_i0).2 w₁ hw12
    have hrem1_t : (flushAllState C k F hk0 tx t).rem w₁ ≤
        (flushAllState C k F hk0 tx i₀.val).rem w₁ :=
      hrem_anti w₁ i₀.val hi0a (by omega)
    have htx_le_v2 : tx[i₀] ≤ v w₂ := by
      dsimp only [v]
      rw [hv2_sum]
      exact Finset.single_le_sum (f := fun i : Fin tx.length => tx[i])
        (fun i _ => htx.nonneg_get i)
        (by simp [hi0a, hi0t, hi0set])
    dsimp only [v] at htx_le_v2 ⊢
    linarith
  have hpair_ne : ∀ w₁ w₂ : Fin k, w₁ ≠ w₂ → C / (k : ℝ) ≤ v w₁ + v w₂ := by
    intro w₁ w₂ hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact (hpair_lt w₁ w₂ hlt).le
    · rw [add_comm]
      exact (hpair_lt w₂ w₁ hgt).le
  have hsum_pairs : ∑ w₁ : Fin k, ∑ w₂ : Fin k with w₂ ≠ w₁, (C / (k : ℝ)) ≤
      ∑ w₁ : Fin k, ∑ w₂ : Fin k with w₂ ≠ w₁, (v w₁ + v w₂) := by
    apply Finset.sum_le_sum
    intro w₁ _
    apply Finset.sum_le_sum
    intro w₂ hw₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₂
    exact hpair_ne w₁ w₂ (Ne.symm hw₂)
  have hlhs : (∑ w₁ : Fin k, ∑ _w₂ : Fin k with _w₂ ≠ w₁, (C / (k : ℝ))) =
      ((k : ℝ) - 1) * C := by
    have hcard : ∀ w₁ : Fin k, (Finset.univ.filter fun w₂ : Fin k => w₂ ≠ w₁).card = k - 1 := by
      intro w₁
      have hfilt : (Finset.univ.filter fun w₂ : Fin k => w₂ ≠ w₁) = Finset.univ.erase w₁ := by
        ext w₂; simp
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ w₁), Finset.card_univ, Fintype.card_fin]
    have hsub : ∀ w₁ : Fin k,
        (∑ _w₂ : Fin k with _w₂ ≠ w₁, (C / (k : ℝ))) = ((k - 1 : ℕ) : ℝ) * (C / (k : ℝ)) := by
      intro w₁
      rw [Finset.sum_const, hcard w₁, nsmul_eq_mul]
    simp_rw [hsub]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hkRne : (k : ℝ) ≠ 0 := hkR.ne'
    field_simp
  have hrhs : (∑ w₁ : Fin k, ∑ w₂ : Fin k with w₂ ≠ w₁, (v w₁ + v w₂)) =
      2 * ((k : ℝ) - 1) * (∑ w : Fin k, v w) := by
    have hcard : ∀ w₁ : Fin k, (Finset.univ.filter fun w₂ : Fin k => w₂ ≠ w₁).card = k - 1 := by
      intro w₁
      have hfilt : (Finset.univ.filter fun w₂ : Fin k => w₂ ≠ w₁) = Finset.univ.erase w₁ := by
        ext w₂; simp
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ w₁), Finset.card_univ, Fintype.card_fin]
    have hinner : ∀ w₁ : Fin k,
        (∑ w₂ : Fin k with w₂ ≠ w₁, (v w₁ + v w₂)) =
          ((k - 1 : ℕ) : ℝ) * v w₁ + ((∑ w : Fin k, v w) - v w₁) := by
      intro w₁
      rw [Finset.sum_add_distrib, Finset.sum_const, hcard w₁, nsmul_eq_mul]
      have hfilt : (Finset.univ.filter fun w₂ : Fin k => w₂ ≠ w₁) = Finset.univ.erase w₁ := by
        ext w₂; simp
      rw [hfilt, Finset.sum_erase_eq_sub (Finset.mem_univ w₁)]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsub_sum :
        (∑ w₁ : Fin k, ((∑ w : Fin k, v w) - v w₁)) =
          (k : ℝ) * (∑ w : Fin k, v w) - ∑ w : Fin k, v w := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsub_sum, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    ring
  have hsum_v : ∑ w : Fin k, v w = ∑ i : Fin tx.length with a ≤ i.val ∧ i.val < t, tx[i] := by
    have h1 : ∑ w : Fin k, v w =
        ∑ w : Fin k, ∑ i : Fin tx.length with
          a ≤ i.val ∧ i.val < t ∧ (flushAllSchedule C k F hk0 tx i).settle = some w, tx[i] :=
      Finset.sum_congr rfl fun w _ => hacc.2.2 w
    rw [h1]
    have h2 : ∀ w : Fin k,
        (∑ i : Fin tx.length with
          a ≤ i.val ∧ i.val < t ∧ (flushAllSchedule C k F hk0 tx i).settle = some w, tx[i]) =
        ∑ i : Fin tx.length with a ≤ i.val ∧ i.val < t,
          if (flushAllSchedule C k F hk0 tx i).settle = some w then tx[i] else 0 := by
      intro w
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    simp_rw [h2]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hacc.2.1 i hi.1 hi.2 with ⟨w₀, hw₀⟩
    rw [Finset.sum_eq_single w₀]
    · simp [hw₀]
    · intro w _ hw
      simp [hw₀, Ne.symm hw]
    · intro hw
      exact absurd (Finset.mem_univ w₀) hw
  rw [hlhs, hrhs, hsum_v] at hsum_pairs
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    linarith
  nlinarith

/-- Theorem 4 (`theorem: FA in extreme case`, `main.tex:786-789`) strengthened against
`OPT[Gen^C_T]` and all `r = k * T / C ≤ 1`: for `k > 1`,
`OPT[Gen^C_T; Tx] ≤ 3 * FlushAll[Disc^{C,k}_T; Tx]`. -/
theorem flushAll_extreme_competitive_general {C T : ℝ} (hC : 0 < C) {k F : ℕ} (hk : 1 < k)
    (hT : (k : ℝ) * T ≤ C) {tx : List ℝ} (htx : IsValidTxSeq T tx) :
    genOpt C F tx ≤ 3 * discValue tx ((flushAllAlg C k (by omega) T F).run tx) := by
  have hL : 0 < C / 2 := by positivity
  have hratio : 1 + C / (C / 2) = 3 := by
    have hCne : C ≠ 0 := hC.ne'
    field_simp
    ring
  rw [← hratio, flushAllAlg_run]
  refine genOpt_le fun g hg => ?_
  exact flushAll_epoch_master hC.le hL (by omega) htx hg
    (fun a t ht hat hfresh hnofl hflt =>
      flushAll_epoch_lb_extreme hk hT htx ht hat hfresh hnofl hflt)

/-- Theorem 4 (`theorem: FA in extreme case`, `main.tex:786-789`):
for any `k > 1` and `r = k * T / C ≤ 1` (in particular `r = 1`), `FlushAll` is `3`-competitive in
`Disc^{C,k}_T`. -/
theorem flushAll_extreme_competitive {C T : ℝ} (hC : 0 < C) {k F : ℕ} (hk : 1 < k)
    (hT : (k : ℝ) * T ≤ C) :
    IsDiscCompetitive (flushAllAlg C k (by omega) T F) 3 := by
  rw [isDiscCompetitive_iff]
  refine ⟨0, fun tx htx => ?_⟩
  rw [add_zero]
  exact (discOpt_le_genOpt hC.le (by omega) htx).trans
    (flushAll_extreme_competitive_general hC hk hT htx)

/-- First claim of Remark 2 (`main.tex:764-772`): 2-wallet `FlushAll` (total collateral `2 * C`,
two wallets of size `C` each) is `2`-competitive against 1-wallet `OPT` (collateral `C`) when
`T = C` (`r = 1`). -/
theorem flushAll_two_wallet_two_competitive {C : ℝ} (hC : 0 < C) (F : ℕ) {tx : List ℝ}
    (htx : IsValidTxSeq C tx) :
    discOpt C 1 F tx ≤
      2 * discValue tx ((flushAllAlg (2 * C) 2 (by omega) C F).run tx) := by
  have hle_gen : discOpt C 1 F tx ≤ genOpt C F tx := discOpt_le_genOpt hC.le (by omega) htx
  refine hle_gen.trans ?_
  have hratio : 1 + C / C = 2 := by
    have hCne : C ≠ 0 := hC.ne'
    field_simp
    ring
  have hbound : genOpt C F tx ≤
      (1 + C / C) * discValue tx (flushAllSchedule (2 * C) 2 F (by omega) tx) := by
    refine genOpt_le fun g hg => ?_
    exact flushAll_epoch_master hC.le hC (by omega) htx hg fun a t ht hat hfresh hnofl hflt => by
      have h2 := flushAll_epoch_lb_extreme (C := 2 * C) (T := C) (k := 2) (F := F) (by omega)
        (by norm_num) htx ht hat hfresh hnofl hflt
      linarith
  rw [hratio] at hbound
  rw [flushAllAlg_run]
  exact hbound

end Papers.arxiv_2406_17121

end
