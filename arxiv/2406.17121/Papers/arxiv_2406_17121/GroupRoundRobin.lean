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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unified `d`-Wallet-Per-Group Round-Robin Infrastructure

Core definitions and structural invariants for the cyclic `d`-wallet-per-group round-robin
policy `groupRRAlg` (`m * d = k`), which unifies `FlushWhenFull` (`d = 1`, `m = k`) and
`FlushTwoWhenFull` (`d = 2`, `m = k / 2` for even `k`) from Sections 3 and 4 of
Ghada Almashaqbeh, Sixia Chen, and Alexander Russell, *"Competitive Policies for Online Collateral
Maintenance"* (`arXiv:2406.17121`).

## Main definitions

- `groupWallet`, `firstFitInGroup`: disjoint `d`-wallet grouping and within-group first-fit.
- `GroupRRState`, `groupRRDecision`, `groupRRState`, `groupRRSchedule`, `groupRRAlg`: the
  online `d`-wallet-per-group round-robin policy.

## Main results

- `groupRR_discard_witness`: whenever `groupRR` discards a transaction at slot `t`, at least `m`
  group flushes have occurred and the `(N - m)`-th flush occurred within `F` slots of `t`.
- `groupRR_activation_interval`: exact activation-interval accounting `[s, f)` for every flushed
  group activation `j`.
- `groupRR_flushes_eq_idx_mul`: total wallet flushes equal `idx(n) * d`.
-/

public section

namespace Papers.arxiv_2406_17121

/-! ### Unified `d`-Wallet-Per-Group Round-Robin Policy -/

/-- Maps group `g : Fin m` and within-group offset `r : Fin d` to wallet index `g * d + r : Fin k`
given `m * d = k`. -/
def groupWallet {m d k : ℕ} (hkm : m * d = k) (g : Fin m) (r : Fin d) : Fin k :=
  ⟨g.val * d + r.val, by
    have h1 : (g.val + 1) * d ≤ m * d := Nat.mul_le_mul_right d g.isLt
    have h2 : (g.val + 1) * d = g.val * d + d := by rw [Nat.add_mul, Nat.one_mul]
    omega⟩

/-- The group index of wallet `groupWallet hkm g r` is `g.val`. -/
theorem groupWallet_div {m d k : ℕ} (hkm : m * d = k) (hd : 0 < d) (g : Fin m) (r : Fin d) :
    (groupWallet hkm g r).val / d = g.val := by
  unfold groupWallet
  dsimp only
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt r.isLt, zero_add]

/-- Injectivity of `groupWallet` in `(g, r)`. -/
theorem groupWallet_inj {m d k : ℕ} (hkm : m * d = k) (hd : 0 < d) {g₁ g₂ : Fin m}
    {r₁ r₂ : Fin d} (h : groupWallet hkm g₁ r₁ = groupWallet hkm g₂ r₂) :
    g₁ = g₂ ∧ r₁ = r₂ := by
  have hg : g₁.val = g₂.val := by
    have := congrArg (fun w : Fin k => w.val / d) h
    rw [groupWallet_div hkm hd, groupWallet_div hkm hd] at this
    exact this
  have hval := congrArg Fin.val h
  unfold groupWallet at hval
  dsimp only at hval
  exact ⟨Fin.ext hg, Fin.ext (by rw [hg] at hval; omega)⟩

/-- First-fit within group `g`: smallest offset `r : Fin d` with `v ≤ rem (groupWallet hkm g r)`. -/
noncomputable def firstFitInGroup {m d k : ℕ} (hkm : m * d = k) (rem : Fin k → ℝ) (v : ℝ)
    (g : Fin m) : Option (Fin d) := by
  classical
  exact (List.finRange d).find? fun r => decide (v ≤ rem (groupWallet hkm g r))

/-- Characterization of `firstFitInGroup ... = some r`. -/
theorem firstFitInGroup_eq_some_iff {m d k : ℕ} {hkm : m * d = k} {rem : Fin k → ℝ} {v : ℝ}
    {g : Fin m} {r : Fin d} :
    firstFitInGroup hkm rem v g = some r ↔
      v ≤ rem (groupWallet hkm g r) ∧
        ∀ r' : Fin d, r'.val < r.val → rem (groupWallet hkm g r') < v := by
  classical
  unfold firstFitInGroup
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hr, ⟨i, hi, hget, hlt⟩⟩
    have hi_eq : i = r.val := by
      have := congrArg Fin.val hget
      simpa using this
    refine ⟨of_decide_eq_true hr, fun r' hr' => ?_⟩
    have hj : r'.val < i := by omega
    have hnot := hlt r'.val hj
    simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta, Bool.not_eq_true',
      decide_eq_false_iff_not, not_le] at hnot
    exact hnot
  · rintro ⟨hr, hlt⟩
    refine ⟨decide_eq_true hr, r.val, by simp, by simp, fun j hj => ?_⟩
    simp only [List.getElem_finRange, Fin.cast_mk, Bool.not_eq_true',
      decide_eq_false_iff_not, not_le]
    exact hlt ⟨j, by omega⟩ hj

/-- Characterization of `firstFitInGroup ... = none`. -/
theorem firstFitInGroup_eq_none_iff {m d k : ℕ} {hkm : m * d = k} {rem : Fin k → ℝ} {v : ℝ}
    {g : Fin m} :
    firstFitInGroup hkm rem v g = none ↔ ∀ r : Fin d, rem (groupWallet hkm g r) < v := by
  classical
  unfold firstFitInGroup
  rw [List.find?_eq_none]
  constructor
  · intro h r
    have := h r (List.mem_finRange r)
    simpa [not_le] using this
  · intro h r _
    simpa [not_le] using h r

/-- Internal state of the `d`-wallet-per-group round-robin policy:
the physical `k`-wallet state `disc` together with the unbounded group-flush counter `idx`
(so the active physical group is `idx % m`). -/
@[ext]
structure GroupRRState (k : ℕ) where
  /-- Current physical state of the `k` wallets. -/
  disc : DiscState k
  /-- Total number of group flushes performed prior to the current slot. -/
  idx : ℕ

/-- Single-slot decision `(action, nextIdx)` of the `d`-wallet-per-group round-robin policy. -/
noncomputable def groupRRDecision {m d k : ℕ} (hm : 0 < m) (hd : 0 < d) (hkm : m * d = k)
    (st : GroupRRState k) (v : ℝ) : DiscAction k × ℕ :=
  let g : Fin m := ⟨st.idx % m, Nat.mod_lt _ hm⟩
  let lead : Fin k := groupWallet hkm g ⟨0, hd⟩
  if st.disc.cooldown lead = 0 then
    match firstFitInGroup hkm st.disc.rem v g with
    | some r => (⟨some (groupWallet hkm g r), fun _ => false⟩, st.idx)
    | none =>
      let g' : Fin m := ⟨(st.idx + 1) % m, Nat.mod_lt _ hm⟩
      let lead' : Fin k := groupWallet hkm g' ⟨0, hd⟩
      let fl : Fin k → Bool := fun w => decide (w.val / d = g.val)
      if @ite _ (g' ≠ g ∧ st.disc.cooldown lead' = 0 ∧ v ≤ st.disc.rem lead')
          (Classical.propDecidable _) true false then
        (⟨some lead', fl⟩, st.idx + 1)
      else
        (⟨none, fl⟩, st.idx + 1)
  else
    (DiscAction.idle k, st.idx)

/-- Decision of `groupRR` when the active group is offline. -/
theorem groupRRDecision_of_offline {m d k : ℕ} (hm : 0 < m) (hd : 0 < d) (hkm : m * d = k)
    {st : GroupRRState k} {v : ℝ}
    (hoff : st.disc.cooldown (groupWallet hkm ⟨st.idx % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩) ≠ 0) :
    groupRRDecision hm hd hkm st v = (DiscAction.idle k, st.idx) := by
  unfold groupRRDecision
  dsimp only
  rw [ite_eq_right hoff]

/-- Decision of `groupRR` when the active group is online and fits `v` in wallet `r`. -/
theorem groupRRDecision_of_some {m d k : ℕ} (hm : 0 < m) (hd : 0 < d) (hkm : m * d = k)
    {st : GroupRRState k} {v : ℝ} {r : Fin d}
    (hon : st.disc.cooldown (groupWallet hkm ⟨st.idx % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩) = 0)
    (hff : firstFitInGroup hkm st.disc.rem v ⟨st.idx % m, Nat.mod_lt _ hm⟩ = some r) :
    groupRRDecision hm hd hkm st v =
      (⟨some (groupWallet hkm ⟨st.idx % m, Nat.mod_lt _ hm⟩ r), fun _ => false⟩, st.idx) := by
  unfold groupRRDecision
  dsimp only
  rw [ite_eq_left hon, hff]

/-- Decision of `groupRR` when the active group is online and fails to fit `v`, with handoff
predicate evaluated via `Classical.propDecidable`. -/
theorem groupRRDecision_of_none_handoff {m d k : ℕ} (hm : 0 < m) (hd : 0 < d) (hkm : m * d = k)
    {st : GroupRRState k} {v : ℝ}
    (hon : st.disc.cooldown (groupWallet hkm ⟨st.idx % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩) = 0)
    (hff : firstFitInGroup hkm st.disc.rem v ⟨st.idx % m, Nat.mod_lt _ hm⟩ = none)
    (hho : (⟨(st.idx + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) ≠ ⟨st.idx % m, Nat.mod_lt _ hm⟩ ∧
      st.disc.cooldown (groupWallet hkm ⟨(st.idx + 1) % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩) = 0 ∧
      v ≤ st.disc.rem (groupWallet hkm ⟨(st.idx + 1) % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩)) :
    groupRRDecision hm hd hkm st v =
      (⟨some (groupWallet hkm ⟨(st.idx + 1) % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩),
        fun w => decide (w.val / d = st.idx % m)⟩, st.idx + 1) := by
  unfold groupRRDecision
  dsimp only
  rw [ite_eq_left hon, hff]
  simp [hho]

/-- Decision of `groupRR` when the active group is online, fails to fit `v`, and cannot hand off
to the next group. -/
theorem groupRRDecision_of_none_discard {m d k : ℕ} (hm : 0 < m) (hd : 0 < d) (hkm : m * d = k)
    {st : GroupRRState k} {v : ℝ}
    (hon : st.disc.cooldown (groupWallet hkm ⟨st.idx % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩) = 0)
    (hff : firstFitInGroup hkm st.disc.rem v ⟨st.idx % m, Nat.mod_lt _ hm⟩ = none)
    (hho : ¬ ((⟨(st.idx + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) ≠ ⟨st.idx % m, Nat.mod_lt _ hm⟩ ∧
      st.disc.cooldown (groupWallet hkm ⟨(st.idx + 1) % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩) = 0 ∧
      v ≤ st.disc.rem (groupWallet hkm ⟨(st.idx + 1) % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩))) :
    groupRRDecision hm hd hkm st v =
      (⟨none, fun w => decide (w.val / d = st.idx % m)⟩, st.idx + 1) := by
  unfold groupRRDecision
  dsimp only
  rw [ite_eq_left hon, hff]
  dsimp only
  rw [ite_eq_right hho]
  rfl

/-- Four-way case eliminator for `groupRRDecision`. -/
private theorem groupRRDecision_cases {m d k : ℕ} (hm : 0 < m) (hd : 0 < d) (hkm : m * d = k)
    (st : GroupRRState k) (v : ℝ) {P : DiscAction k × ℕ → Prop}
    (hoff : st.disc.cooldown (groupWallet hkm ⟨st.idx % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩) ≠ 0 →
      P (DiscAction.idle k, st.idx))
    (hsome : ∀ r : Fin d,
      st.disc.cooldown (groupWallet hkm ⟨st.idx % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩) = 0 →
      firstFitInGroup hkm st.disc.rem v ⟨st.idx % m, Nat.mod_lt _ hm⟩ = some r →
      P (⟨some (groupWallet hkm ⟨st.idx % m, Nat.mod_lt _ hm⟩ r), fun _ => false⟩, st.idx))
    (hho : st.disc.cooldown (groupWallet hkm ⟨st.idx % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩) = 0 →
      firstFitInGroup hkm st.disc.rem v ⟨st.idx % m, Nat.mod_lt _ hm⟩ = none →
      (⟨(st.idx + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) ≠ ⟨st.idx % m, Nat.mod_lt _ hm⟩ →
      st.disc.cooldown (groupWallet hkm ⟨(st.idx + 1) % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩) = 0 →
      v ≤ st.disc.rem (groupWallet hkm ⟨(st.idx + 1) % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩) →
      P (⟨some (groupWallet hkm ⟨(st.idx + 1) % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩),
        fun w => decide (w.val / d = st.idx % m)⟩, st.idx + 1))
    (hdisc : st.disc.cooldown (groupWallet hkm ⟨st.idx % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩) = 0 →
      firstFitInGroup hkm st.disc.rem v ⟨st.idx % m, Nat.mod_lt _ hm⟩ = none →
      ¬ ((⟨(st.idx + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) ≠ ⟨st.idx % m, Nat.mod_lt _ hm⟩ ∧
        st.disc.cooldown (groupWallet hkm ⟨(st.idx + 1) % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩) = 0 ∧
        v ≤ st.disc.rem (groupWallet hkm ⟨(st.idx + 1) % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩)) →
      P (⟨none, fun w => decide (w.val / d = st.idx % m)⟩, st.idx + 1)) :
    P (groupRRDecision hm hd hkm st v) := by
  by_cases h0 : st.disc.cooldown (groupWallet hkm ⟨st.idx % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩) = 0
  · cases hff : firstFitInGroup hkm st.disc.rem v ⟨st.idx % m, Nat.mod_lt _ hm⟩ with
    | some r =>
      rw [groupRRDecision_of_some hm hd hkm h0 hff]
      exact hsome r h0 hff
    | none =>
      by_cases hcond :
          (⟨(st.idx + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) ≠ ⟨st.idx % m, Nat.mod_lt _ hm⟩ ∧
          st.disc.cooldown (groupWallet hkm ⟨(st.idx + 1) % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩) = 0 ∧
          v ≤ st.disc.rem (groupWallet hkm ⟨(st.idx + 1) % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩)
      · rw [groupRRDecision_of_none_handoff hm hd hkm h0 hff hcond]
        exact hho h0 hff hcond.1 hcond.2.1 hcond.2.2
      · rw [groupRRDecision_of_none_discard hm hd hkm h0 hff hcond]
        exact hdisc h0 hff hcond
  · rw [groupRRDecision_of_offline hm hd hkm h0]
    exact hoff h0

/-- Running state of the `d`-wallet-per-group round-robin policy at slot `t`. -/
noncomputable def groupRRState (C : ℝ) {m d k : ℕ} (F : ℕ) (hm : 0 < m) (hd : 0 < d)
    (hkm : m * d = k) (tx : List ℝ) : ℕ → GroupRRState k
  | 0 => ⟨discInit C k, 0⟩
  | t + 1 =>
    if h : t < tx.length then
      let cur := groupRRState C F hm hd hkm tx t
      let dec := groupRRDecision hm hd hkm cur tx[t]
      ⟨discStep C k F cur.disc tx[t] dec.1, dec.2⟩
    else
      groupRRState C F hm hd hkm tx t

/-- Discrete schedule produced by `groupRR`. -/
noncomputable def groupRRSchedule (C : ℝ) {m d k : ℕ} (F : ℕ) (hm : 0 < m) (hd : 0 < d)
    (hkm : m * d = k) (tx : List ℝ) : DiscSchedule k tx.length :=
  fun t => (groupRRDecision hm hd hkm (groupRRState C F hm hd hkm tx t.val) tx[t]).1

/-- Expansion of `groupRRSchedule` at slot `t`. -/
theorem groupRRSchedule_apply (C : ℝ) {m d k : ℕ} (F : ℕ) (hm : 0 < m) (hd : 0 < d)
    (hkm : m * d = k) (tx : List ℝ) (t : Fin tx.length) :
    groupRRSchedule C F hm hd hkm tx t =
      (groupRRDecision hm hd hkm (groupRRState C F hm hd hkm tx t.val) tx[t]).1 := by rfl

/-- Initial state of `groupRRState`. -/
theorem groupRRState_zero (C : ℝ) {m d k : ℕ} (F : ℕ) (hm : 0 < m) (hd : 0 < d)
    (hkm : m * d = k) (tx : List ℝ) :
    groupRRState C F hm hd hkm tx 0 = ⟨discInit C k, 0⟩ := by rfl

/-- Step equation for `groupRRState` at an in-bounds slot `t`. -/
theorem groupRRState_succ_of_lt (C : ℝ) {m d k : ℕ} (F : ℕ) (hm : 0 < m) (hd : 0 < d)
    (hkm : m * d = k) {tx : List ℝ} {t : ℕ} (ht : t < tx.length) :
    groupRRState C F hm hd hkm tx (t + 1) =
      let cur := groupRRState C F hm hd hkm tx t
      let dec := groupRRDecision hm hd hkm cur tx[t]
      ⟨discStep C k F cur.disc tx[t] dec.1, dec.2⟩ := by simp [groupRRState, ht]

private theorem groupRRState_disc_eq_discStateAt (C : ℝ) {m d k : ℕ} (F : ℕ) (hm : 0 < m)
    (hd : 0 < d) (hkm : m * d = k) (tx : List ℝ) {t : ℕ} (htlen : t ≤ tx.length) :
    discStateAt C k F tx (groupRRSchedule C F hm hd hkm tx) t =
      (groupRRState C F hm hd hkm tx t).disc := by
  induction t with
  | zero => rw [discStateAt_zero, groupRRState_zero]
  | succ t ih =>
    have ht : t < tx.length := by omega
    rw [discStateAt_succ_of_lt C k F _ ht, groupRRState_succ_of_lt C F hm hd hkm ht, ih (by omega)]
    rfl

private theorem groupRRDecision_flush_uniform {m d k : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hkm : m * d = k) (st : GroupRRState k) (v : ℝ) (g : Fin m) (r : Fin d) :
    (groupRRDecision hm hd hkm st v).1.flush (groupWallet hkm g r) =
      (groupRRDecision hm hd hkm st v).1.flush (groupWallet hkm g ⟨0, hd⟩) := by
  refine groupRRDecision_cases hm hd hkm st v
    (P := fun dec => dec.1.flush (groupWallet hkm g r) =
      dec.1.flush (groupWallet hkm g ⟨0, hd⟩)) ?_ ?_ ?_ ?_
  · intro _; simp
  · intro _ _ _; rfl
  · intro _ _ _ _ _; simp [groupWallet_div hkm hd]
  · intro _ _ _; simp [groupWallet_div hkm hd]

private theorem groupRRState_cooldown_uniform (C : ℝ) {m d k : ℕ} (F : ℕ) (hm : 0 < m)
    (hd : 0 < d) (hkm : m * d = k) (tx : List ℝ) (t : ℕ) (g : Fin m) (r : Fin d) :
    (groupRRState C F hm hd hkm tx t).disc.cooldown (groupWallet hkm g r) =
      (groupRRState C F hm hd hkm tx t).disc.cooldown (groupWallet hkm g ⟨0, hd⟩) := by
  induction t with
  | zero => simp [groupRRState_zero]
  | succ t ih =>
    by_cases ht : t < tx.length
    · rw [groupRRState_succ_of_lt C F hm hd hkm ht]
      dsimp only
      rw [discStep_cooldown, discStep_cooldown, groupRRDecision_flush_uniform hm hd hkm _ _ g r, ih]
    · simp [groupRRState, ht, ih]

private theorem groupRRSchedule_valid (C : ℝ) {m d k : ℕ} (F : ℕ) (hm : 0 < m) (hd : 0 < d)
    (hkm : m * d = k) (tx : List ℝ) :
    ValidDiscSchedule C k F tx (groupRRSchedule C F hm hd hkm tx) := by
  rw [validDiscSchedule_iff]
  intro t
  rw [groupRRState_disc_eq_discStateAt C F hm hd hkm tx t.isLt.le, validDiscAction_iff]
  have huni := groupRRState_cooldown_uniform C F hm hd hkm tx t.val
  let st := groupRRState C F hm hd hkm tx t.val
  let g : Fin m := ⟨st.idx % m, Nat.mod_lt _ hm⟩
  refine groupRRDecision_cases hm hd hkm st tx[t]
    (P := fun dec =>
      (∀ w : Fin k, dec.1.settle = some w → st.disc.cooldown w = 0 ∧ tx[t] ≤ st.disc.rem w) ∧
      (∀ w : Fin k, dec.1.flush w = true → st.disc.cooldown w = 0)) ?_ ?_ ?_ ?_
  · intro _
    exact ⟨fun w hw => by simp at hw, fun w hw => by simp at hw⟩
  · intro r h0 hff
    refine ⟨fun w hw => ?_, fun w hw => by simp at hw⟩
    simp only [Option.some.injEq] at hw
    subst hw
    exact ⟨by rw [huni g r, h0], (firstFitInGroup_eq_some_iff.mp hff).1⟩
  · intro h0 _ _ hcool' hle'
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · simp only [Option.some.injEq] at hw
      subst hw
      exact ⟨hcool', hle'⟩
    · simp only [decide_eq_true_eq] at hw
      have hw_eq : w = groupWallet hkm g ⟨w.val % d, Nat.mod_lt _ hd⟩ := by
        ext
        unfold groupWallet
        dsimp only [g]
        rw [← hw, mul_comm]
        exact (Nat.div_add_mod w.val d).symm
      rw [hw_eq, huni g _, h0]
  · intro h0 _ _
    refine ⟨fun w hw => by simp at hw, fun w hw => ?_⟩
    simp only [decide_eq_true_eq] at hw
    have hw_eq : w = groupWallet hkm g ⟨w.val % d, Nat.mod_lt _ hd⟩ := by
      ext
      unfold groupWallet
      dsimp only [g]
      rw [← hw, mul_comm]
      exact (Nat.div_add_mod w.val d).symm
    rw [hw_eq, huni g _, h0]

private theorem groupRRState_take_congr (C : ℝ) {m d k : ℕ} (F : ℕ) (hm : 0 < m) (hd : 0 < d)
    (hkm : m * d = k) {tx₁ tx₂ : List ℝ} (t : ℕ) (h₁ : t ≤ tx₁.length) (h₂ : t ≤ tx₂.length)
    (htake : tx₁.take t = tx₂.take t) :
    groupRRState C F hm hd hkm tx₁ t = groupRRState C F hm hd hkm tx₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have htake_t : tx₁.take t = tx₂.take t := by
      have := congrArg (List.take t) htake
      simpa [List.take_take, Nat.min_eq_left (Nat.le_succ t)] using this
    have ih' := ih (by omega) (by omega) htake_t
    have ht₁ : t < tx₁.length := by omega
    have ht₂ : t < tx₂.length := by omega
    have hget : tx₁[t]'ht₁ = tx₂[t]'ht₂ := by
      have ha : (tx₁.take (t + 1))[t]'(by simp; omega) = tx₁[t]'ht₁ := by simp
      have hb : (tx₂.take (t + 1))[t]'(by simp; omega) = tx₂[t]'ht₂ := by simp
      rw [← ha, ← hb]
      simp [htake]
    rw [groupRRState_succ_of_lt C F hm hd hkm ht₁, groupRRState_succ_of_lt C F hm hd hkm ht₂,
      ih', hget]

/-- The deterministic online `d`-wallet-per-group round-robin policy (`m * d = k`). -/
noncomputable def groupRRAlg (C : ℝ) {m d k : ℕ} (hm : 0 < m) (hd : 0 < d) (hkm : m * d = k)
    (T : ℝ) (F : ℕ) : OnlineDiscAlg C k T F where
  run := groupRRSchedule C F hm hd hkm
  valid := fun tx _ => groupRRSchedule_valid C F hm hd hkm tx
  online := fun tx₁ tx₂ t h₁ h₂ _ _ htake => by
    have htake_t : tx₁.take t = tx₂.take t := by
      have := congrArg (List.take t) htake
      simpa [List.take_take, Nat.min_eq_left (Nat.le_succ t)] using this
    have hst := groupRRState_take_congr C F hm hd hkm t (by omega) (by omega) htake_t
    have hget : tx₁[t]'h₁ = tx₂[t]'h₂ := by
      have ha : (tx₁.take (t + 1))[t]'(by simp; omega) = tx₁[t]'h₁ := by simp
      have hb : (tx₂.take (t + 1))[t]'(by simp; omega) = tx₂[t]'h₂ := by simp
      rw [← ha, ← hb]
      simp [htake]
    unfold groupRRSchedule
    simp only [Fin.getElem_fin]
    rw [hst, hget]

/-- `groupRRAlg`'s schedule equals `groupRRSchedule`. -/
theorem groupRRAlg_run (C : ℝ) {m d k : ℕ} (hm : 0 < m) (hd : 0 < d) (hkm : m * d = k)
    (T : ℝ) (F : ℕ) (tx : List ℝ) :
    (groupRRAlg C hm hd hkm T F).run tx = groupRRSchedule C F hm hd hkm tx := by
  rfl

/-! ### Structural Invariants for `groupRR` -/

section GroupRRAnalysis

variable {C T : ℝ} {m d k F : ℕ} (hm : 0 < m) (hd : 0 < d) (hkm : m * d = k)

private theorem groupRR_step_idx (tx : List ℝ) {t : ℕ} (ht : t < tx.length) :
    let cur := groupRRState C F hm hd hkm tx t
    let nxt := groupRRState C F hm hd hkm tx (t + 1)
    nxt.idx = cur.idx ∨ nxt.idx = cur.idx + 1 := by
  dsimp only
  rw [groupRRState_succ_of_lt C F hm hd hkm ht]
  dsimp only
  let cur := groupRRState C F hm hd hkm tx t
  exact groupRRDecision_cases hm hd hkm cur tx[t]
    (P := fun dec => dec.2 = cur.idx ∨ dec.2 = cur.idx + 1)
    (fun _ => Or.inl rfl) (fun _ _ _ => Or.inl rfl)
    (fun _ _ _ _ _ => Or.inr rfl) (fun _ _ _ => Or.inr rfl)

/-- Monotonicity of the group-flush counter `idx` over time. -/
theorem groupRR_idx_mono (tx : List ℝ) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ tx.length) :
    (groupRRState C F hm hd hkm tx t₁).idx ≤ (groupRRState C F hm hd hkm tx t₂).idx := by
  induction t₂ with
  | zero =>
    have : t₁ = 0 := by omega
    subst this; exact le_rfl
  | succ t₂ ih =>
    by_cases h : t₁ ≤ t₂
    · have hih := ih h (by omega)
      rcases groupRR_step_idx (C := C) (F := F) hm hd hkm tx (by omega : t₂ < tx.length) with
        heq | hinc <;> omega
    · have : t₁ = t₂ + 1 := by omega
      subst this; exact le_rfl

/-- Every group-flush index `j < idx(t)` has a flush slot `f < t` where `idx` increments from
`j` to `j + 1`. -/
theorem groupRR_exists_flush_time (tx : List ℝ) {t : ℕ} (htlen : t ≤ tx.length)
    {j : ℕ} (hj : j < (groupRRState C F hm hd hkm tx t).idx) :
    ∃ f < t,
      (groupRRState C F hm hd hkm tx f).idx = j ∧
      (groupRRState C F hm hd hkm tx (f + 1)).idx = j + 1 := by
  induction t with
  | zero => simp [groupRRState_zero] at hj
  | succ t ih =>
    have ht : t < tx.length := by omega
    rcases groupRR_step_idx (C := C) (F := F) hm hd hkm tx ht with heq | hinc
    · rw [heq] at hj
      rcases ih (by omega) hj with ⟨f, hft, hf1, hf2⟩
      exact ⟨f, by omega, hf1, hf2⟩
    · by_cases hjeq : j = (groupRRState C F hm hd hkm tx t).idx
      · exact ⟨t, by omega, hjeq.symm, by rw [hinc, hjeq]⟩
      · rcases ih (by omega) (by omega) with ⟨f, hft, hf1, hf2⟩
        exact ⟨f, by omega, hf1, hf2⟩

/-- Uniqueness of the flush slot `f` where `idx` transitions from `j` to `j + 1`. -/
theorem groupRR_flush_time_unique (tx : List ℝ) {f₁ f₂ : ℕ}
    (hf₁ : f₁ < tx.length) (hf₂ : f₂ < tx.length) {j : ℕ}
    (h1a : (groupRRState C F hm hd hkm tx f₁).idx = j)
    (h1b : (groupRRState C F hm hd hkm tx (f₁ + 1)).idx = j + 1)
    (h2a : (groupRRState C F hm hd hkm tx f₂).idx = j)
    (h2b : (groupRRState C F hm hd hkm tx (f₂ + 1)).idx = j + 1) : f₁ = f₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := groupRR_idx_mono (C := C) (F := F) hm hd hkm tx (by omega : f₁ + 1 ≤ f₂) (by omega)
    omega
  · have := groupRR_idx_mono (C := C) (F := F) hm hd hkm tx (by omega : f₂ + 1 ≤ f₁) (by omega)
    omega

/-- Flush slots are strictly increasing in the flush index `j`. -/
theorem groupRR_flush_time_strictMono (tx : List ℝ) {f₁ f₂ : ℕ}
    (hf₁ : f₁ < tx.length) {j₁ j₂ : ℕ} (h12 : j₁ < j₂)
    (h1a : (groupRRState C F hm hd hkm tx f₁).idx = j₁)
    (h2a : (groupRRState C F hm hd hkm tx f₂).idx = j₂) : f₁ < f₂ := by
  by_contra hge
  have := groupRR_idx_mono (C := C) (F := F) hm hd hkm tx (by omega : f₂ ≤ f₁) hf₁.le
  omega

/-- Every non-active group always has full remaining collateral `C / k` in every wallet. -/
private theorem groupRR_nonactive_full (tx : List ℝ) {t : ℕ} (htlen : t ≤ tx.length)
    (g : Fin m) (hg : g.val ≠ (groupRRState C F hm hd hkm tx t).idx % m) (r : Fin d) :
    (groupRRState C F hm hd hkm tx t).disc.rem (groupWallet hkm g r) = C / k := by
  induction t with
  | zero => simp [groupRRState_zero]
  | succ t ih =>
    have ht : t < tx.length := by omega
    rw [groupRRState_succ_of_lt C F hm hd hkm ht] at hg ⊢
    dsimp only at hg ⊢
    let cur := groupRRState C F hm hd hkm tx t
    refine groupRRDecision_cases hm hd hkm cur tx[t]
      (P := fun dec => g.val ≠ dec.2 % m →
        (discStep C k F cur.disc tx[t] dec.1).rem (groupWallet hkm g r) = C / k)
      ?_ ?_ ?_ ?_ hg
    · intro _ hg'
      rw [discStep_rem]
      simp only [DiscAction.idle_flush, Bool.false_eq_true, ↓reduceIte, discRemAfterSettle_eq,
        DiscAction.idle_settle, reduceCtorEq]
      exact ih (by omega) hg'
    · intro r₀ _ _ hg'
      rw [discStep_rem, ite_eq_right (by simp), discRemAfterSettle_eq]
      have hne : some (groupWallet hkm ⟨cur.idx % m, Nat.mod_lt _ hm⟩ r₀) ≠
          some (groupWallet hkm g r) := by
        intro heq
        simp only [Option.some.injEq] at heq
        exact hg' (congrArg Fin.val (groupWallet_inj hkm hd heq).1).symm
      rw [ite_eq_right hne]
      exact ih (by omega) hg'
    · intro _ _ _ _ _ hg'
      rw [discStep_rem]
      by_cases hgg : g.val = cur.idx % m
      · rw [ite_eq_left (by simp [groupWallet_div hkm hd, hgg])]
      · rw [ite_eq_right (by simp [groupWallet_div hkm hd, hgg]), discRemAfterSettle_eq]
        have hne : some (groupWallet hkm ⟨(cur.idx + 1) % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩) ≠
            some (groupWallet hkm g r) := by
          intro heq
          simp only [Option.some.injEq] at heq
          exact hg' (congrArg Fin.val (groupWallet_inj hkm hd heq).1).symm
        rw [ite_eq_right hne]
        exact ih (by omega) hgg
    · intro _ _ _ _
      rw [discStep_rem]
      by_cases hgg : g.val = cur.idx % m
      · rw [ite_eq_left (by simp [groupWallet_div hkm hd, hgg])]
      · rw [ite_eq_right (by simp [groupWallet_div hkm hd, hgg]), discRemAfterSettle_eq,
          ite_eq_right (by simp)]
        exact ih (by omega) hgg

/-- Exact cooldown invariant: for every group `g : Fin m` at slot `t ≤ tx.length`,
(a) if no flush of `g` occurred before `t` (i.e. `∀ j < idx(t), j % m ≠ g.val`), then
`cooldown(g, 0) = 0`;
(b) if `f < t` is the latest flush time of `g` before `t` (i.e. `idx(f) = j`, `idx(f+1) = j+1`,
`j % m = g.val`, and `∀ j', j < j' → j' < idx(t) → j' % m ≠ g.val`), then
`cooldown(g, 0) = (f + F + 1) - t`. -/
private theorem groupRR_cooldown_exact (tx : List ℝ) {t : ℕ} (htlen : t ≤ tx.length) (g : Fin m) :
    ((∀ j < (groupRRState C F hm hd hkm tx t).idx, j % m ≠ g.val) →
      (groupRRState C F hm hd hkm tx t).disc.cooldown (groupWallet hkm g ⟨0, hd⟩) = 0) ∧
    (∀ j f, j < (groupRRState C F hm hd hkm tx t).idx → f < t →
      (groupRRState C F hm hd hkm tx f).idx = j →
      (groupRRState C F hm hd hkm tx (f + 1)).idx = j + 1 →
      j % m = g.val →
      (∀ j', j < j' → j' < (groupRRState C F hm hd hkm tx t).idx → j' % m ≠ g.val) →
      (groupRRState C F hm hd hkm tx t).disc.cooldown (groupWallet hkm g ⟨0, hd⟩) =
        f + F + 1 - t) := by
  classical
  induction t with
  | zero =>
    refine ⟨fun _ => by simp [groupRRState_zero], fun _ _ hj => by simp [groupRRState_zero] at hj⟩
  | succ t ih =>
    have ht : t < tx.length := by omega
    rcases ih (by omega) with ⟨ih_none, ih_last⟩
    let cur := groupRRState C F hm hd hkm tx t
    let dec := groupRRDecision hm hd hkm cur tx[t]
    have hst : groupRRState C F hm hd hkm tx (t + 1) =
        ⟨discStep C k F cur.disc tx[t] dec.1, dec.2⟩ :=
      groupRRState_succ_of_lt C F hm hd hkm ht
    -- Check whether `g` flushed at slot `t`: `dec.2 = cur.idx + 1 ∧ cur.idx % m = g.val`
    have hfl_iff : dec.1.flush (groupWallet hkm g ⟨0, hd⟩) = true ↔
        dec.2 = cur.idx + 1 ∧ cur.idx % m = g.val := by
      exact groupRRDecision_cases hm hd hkm cur tx[t]
        (P := fun d₀ => d₀.1.flush (groupWallet hkm g ⟨0, hd⟩) = true ↔
          d₀.2 = cur.idx + 1 ∧ cur.idx % m = g.val)
        (fun _ => by simp)
        (fun _ _ _ => by simp)
        (fun _ _ _ _ _ => by simp [groupWallet_div hkm hd, eq_comm])
        (fun _ _ _ => by simp [groupWallet_div hkm hd, eq_comm])
    have hdec_idx : dec.2 = cur.idx ∨ dec.2 = cur.idx + 1 := by
      have := groupRR_step_idx (C := C) (F := F) hm hd hkm tx ht
      rwa [hst] at this
    rw [hst]
    dsimp only
    rw [discStep_cooldown]
    constructor
    · intro hno
      have hno_t : ∀ j < cur.idx, j % m ≠ g.val :=
        fun j hj => hno j (by omega)
      have hnf : dec.1.flush (groupWallet hkm g ⟨0, hd⟩) = false := by
        cases hf : dec.1.flush (groupWallet hkm g ⟨0, hd⟩)
        · rfl
        · exfalso
          have ⟨hinc, hmod⟩ := hfl_iff.mp hf
          exact hno cur.idx (by omega) hmod
      rw [ite_eq_right (by simp [hnf]), ih_none hno_t]
    · intro j f hj hf hf1 hf2 hmod hmax
      by_cases hft : f = t
      · subst hft
        have hj_eq : j = cur.idx := hf1.symm
        have hinc : dec.2 = cur.idx + 1 := by
          rw [hst] at hf2
          dsimp only at hf2
          omega
        have hfl : dec.1.flush (groupWallet hkm g ⟨0, hd⟩) = true :=
          hfl_iff.mpr ⟨hinc, by rw [← hj_eq, hmod]⟩
        rw [ite_eq_left hfl]
        omega
      · have hft_lt : f < t := by omega
        have hj_lt : j < cur.idx := by
          have := groupRR_idx_mono (C := C) (F := F) hm hd hkm tx (by omega : f + 1 ≤ t) (by omega)
          dsimp only [cur]
          omega
        have hnf : dec.1.flush (groupWallet hkm g ⟨0, hd⟩) = false := by
          cases hfl : dec.1.flush (groupWallet hkm g ⟨0, hd⟩)
          · rfl
          · exfalso
            have ⟨hinc, hmod'⟩ := hfl_iff.mp hfl
            exact hmax cur.idx hj_lt (by omega) hmod'
        have hmax_t : ∀ j', j < j' → j' < cur.idx → j' % m ≠ g.val :=
          fun j' h1 h2 => hmax j' h1 (by omega)
        rw [ite_eq_right (by simp [hnf]), ih_last j f hj_lt hft_lt hf1 hf2 hmod hmax_t]
        omega

private theorem mod_ne_of_between {m j j' : ℕ} (h1 : j < j') (h2 : j' < j + m) :
    j' % m ≠ j % m := by
  intro hmod
  have hdiff : j' - j < m := by omega
  have hsum : j' = j + (j' - j) := by omega
  rw [hsum, Nat.add_mod, Nat.mod_eq_of_lt hdiff] at hmod
  have hlt : j % m < m := Nat.mod_lt _ (by omega)
  by_cases hwrap : j % m + (j' - j) < m
  · rw [Nat.mod_eq_of_lt hwrap] at hmod; omega
  · have hsub : (j % m + (j' - j)) % m = j % m + (j' - j) - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at hmod; omega

/-- Whenever a slot `t_e` is discarded by `groupRR` (under `T ≤ C / k`), at least `m` group flushes
have occurred by `t_e + 1` and the `(N - m)`-th flush occurred within `F` slots of `t_e`. -/
theorem groupRR_discard_witness {tx : List ℝ} (htx : IsValidTxSeq T tx) (hTck : T ≤ C / k)
    {t : ℕ} (ht : t < tx.length)
    (hdisc : (groupRRSchedule C F hm hd hkm tx ⟨t, ht⟩).settle = none) :
    let N := (groupRRState C F hm hd hkm tx (t + 1)).idx
    m ≤ N ∧ ∃ f < tx.length,
      (groupRRState C F hm hd hkm tx f).idx = N - m ∧
      (groupRRState C F hm hd hkm tx (f + 1)).idx = N - m + 1 ∧
      f ≤ t ∧ t ≤ f + F := by
  classical
  dsimp only
  let cur := groupRRState C F hm hd hkm tx t
  let dec := groupRRDecision hm hd hkm cur tx[t]
  have hst : groupRRState C F hm hd hkm tx (t + 1) =
      ⟨discStep C k F cur.disc tx[t] dec.1, dec.2⟩ :=
    groupRRState_succ_of_lt C F hm hd hkm ht
  have hN : (groupRRState C F hm hd hkm tx (t + 1)).idx = dec.2 := by rw [hst]
  rw [hN]
  have hset_none : dec.1.settle = none := hdisc
  let g : Fin m := ⟨cur.idx % m, Nat.mod_lt _ hm⟩
  have hcool_g := groupRR_cooldown_exact (C := C) (F := F) hm hd hkm tx ht.le g
  refine groupRRDecision_cases hm hd hkm cur tx[t]
    (P := fun d₀ => d₀.1.settle = none →
      m ≤ d₀.2 ∧ ∃ f < tx.length,
        (groupRRState C F hm hd hkm tx f).idx = d₀.2 - m ∧
        (groupRRState C F hm hd hkm tx (f + 1)).idx = d₀.2 - m + 1 ∧
        f ≤ t ∧ t ≤ f + F) ?_ ?_ ?_ ?_ hset_none
  · intro h0 _
    have hcool_pos : 0 < cur.disc.cooldown (groupWallet hkm g ⟨0, hd⟩) := by
      dsimp only [g]
      omega
    have hex_j : ∃ j < cur.idx, j % m = g.val := by
      by_contra hno
      push Not at hno
      have := hcool_g.1 hno
      dsimp only [cur] at hcool_pos
      omega
    rcases hex_j with ⟨j₀, hj₀, hmod₀⟩
    have hm_le : m ≤ cur.idx := by
      by_contra hlt
      have h1 : j₀ < m := by omega
      dsimp only [g] at hmod₀
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega : cur.idx < m)] at hmod₀
      omega
    let j := cur.idx - m
    have hj_lt : j < cur.idx := by omega
    have hj_mod : j % m = g.val := by
      dsimp only [g, j]
      have h1 : cur.idx = (cur.idx - m) + m := by omega
      conv_rhs => rw [h1]
      rw [Nat.add_mod_right]
    have hj_max : ∀ j', j < j' → j' < cur.idx → j' % m ≠ g.val := fun j' h1 h2 => by
      rw [← hj_mod]; exact mod_ne_of_between h1 (by omega)
    rcases groupRR_exists_flush_time (C := C) (F := F) hm hd hkm tx ht.le hj_lt with
      ⟨f, hft, hf1, hf2⟩
    have hc_eq := hcool_g.2 j f hj_lt hft hf1 hf2 hj_mod hj_max
    dsimp only [cur] at hcool_pos
    refine ⟨hm_le, f, by omega, hf1, hf2, by omega, by omega⟩
  · intro _ _ _ hsn; simp at hsn
  · intro _ _ _ _ _ hsn; simp at hsn
  · intro h0 hff hho _
    let g' : Fin m := ⟨(cur.idx + 1) % m, Nat.mod_lt _ hm⟩
    let lead' : Fin k := groupWallet hkm g' ⟨0, hd⟩
    by_cases hm1 : m = 1
    · refine ⟨by omega, t, ht, ?_, ?_, le_rfl, by omega⟩
      · change cur.idx = cur.idx + 1 - m; omega
      · rw [hst]; dsimp only [dec]
        rw [groupRRDecision_of_none_discard hm hd hkm h0 hff hho]
        dsimp only
        omega
    · have hgg' : g' ≠ g := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only [g', g] at hval
        have h1 : (cur.idx + 1) % m = (cur.idx % m + 1) % m := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)]
        have hlt : cur.idx % m < m := Nat.mod_lt _ hm
        by_cases htop : cur.idx % m + 1 < m
        · rw [Nat.mod_eq_of_lt htop] at h1; omega
        · have : cur.idx % m + 1 = m := by omega
          rw [this, Nat.mod_self] at h1; omega
      have hrem' : cur.disc.rem lead' = C / k :=
        groupRR_nonactive_full (C := C) (F := F) hm hd hkm tx ht.le g'
          (fun heq => hgg' (Fin.ext heq)) ⟨0, hd⟩
      have htx_le : tx[t] ≤ cur.disc.rem lead' := by
        rw [hrem']
        exact (htx.le_max_get ⟨t, ht⟩).trans hTck
      have hcool_pos : 0 < cur.disc.cooldown lead' := by
        by_contra hle
        have hc0 : cur.disc.cooldown lead' = 0 := by omega
        exact hho ⟨hgg', hc0, htx_le⟩
      have hcool_g' := groupRR_cooldown_exact (C := C) (F := F) hm hd hkm tx ht.le g'
      have hex_j : ∃ j < cur.idx, j % m = g'.val := by
        by_contra hno
        push Not at hno
        have := hcool_g'.1 hno
        dsimp only [cur, lead'] at hcool_pos
        omega
      rcases hex_j with ⟨j₀, hj₀, hmod₀⟩
      have hm_le : m ≤ cur.idx + 1 := by
        by_contra hlt
        have h1 : j₀ < m := by omega
        have h2 : cur.idx + 1 < m := by omega
        dsimp only [g'] at hmod₀
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod₀
        omega
      let j := cur.idx + 1 - m
      have hj_lt : j < cur.idx := by omega
      have hj_mod : j % m = g'.val := by
        dsimp only [g', j]
        have h1 : cur.idx + 1 = (cur.idx + 1 - m) + m := by omega
        conv_rhs => rw [h1]
        rw [Nat.add_mod_right]
      have hj_max : ∀ j', j < j' → j' < cur.idx → j' % m ≠ g'.val := fun j' h1 h2 => by
        rw [← hj_mod]; exact mod_ne_of_between h1 (by omega)
      rcases groupRR_exists_flush_time (C := C) (F := F) hm hd hkm tx ht.le hj_lt with
        ⟨f, hft, hf1, hf2⟩
      have hc_eq := hcool_g'.2 j f hj_lt hft hf1 hf2 hj_mod hj_max
      dsimp only [cur, lead'] at hcool_pos
      refine ⟨hm_le, f, by omega, hf1, hf2, by omega, by omega⟩

/-- Activation-interval accounting for a flushed group `j` (with flush slot `f < tx.length`):
there exists a start slot `s ≤ f` (with `s ≥ prevFlush` whenever `j > 0`) such that:
1. Every slot `i ∈ [s, f)` is settled into group `g = j % m` (so `discStepVal = tx[i]`);
2. For each `r : Fin d`, `C / k - rem_f(g, r) = ∑_{i ∈ [s, f), settled in (g, r)} tx[i]`;
3. `firstFitInGroup hkm rem_f tx[f] g = none`, and remaining collateral of `(g, r)` is antitone
   on `[s, f]`. -/
theorem groupRR_activation_interval {tx : List ℝ} (htx : IsValidTxSeq T tx) (hTck : T ≤ C / k)
    {j f : ℕ} (hf : f < tx.length)
    (hf1 : (groupRRState C F hm hd hkm tx f).idx = j)
    (hf2 : (groupRRState C F hm hd hkm tx (f + 1)).idx = j + 1) :
    let g : Fin m := ⟨j % m, Nat.mod_lt _ hm⟩
    ∃ s : ℕ, s ≤ f ∧
      (0 < j → ∀ f_prev < tx.length,
        (groupRRState C F hm hd hkm tx f_prev).idx = j - 1 →
        (groupRRState C F hm hd hkm tx (f_prev + 1)).idx = j → f_prev ≤ s) ∧
      (∀ i : Fin tx.length, s ≤ i.val → i.val < f →
        ∃ r : Fin d, (groupRRSchedule C F hm hd hkm tx i).settle = some (groupWallet hkm g r)) ∧
      (∀ r : Fin d,
        C / k - (groupRRState C F hm hd hkm tx f).disc.rem (groupWallet hkm g r) =
          ∑ i : Fin tx.length with
            s ≤ i.val ∧ i.val < f ∧
              (groupRRSchedule C F hm hd hkm tx i).settle = some (groupWallet hkm g r), tx[i]) ∧
      firstFitInGroup hkm (groupRRState C F hm hd hkm tx f).disc.rem tx[f] g = none ∧
      (∀ (r : Fin d) (i : ℕ), s ≤ i → i ≤ f →
        (groupRRState C F hm hd hkm tx f).disc.rem (groupWallet hkm g r) ≤
          (groupRRState C F hm hd hkm tx i).disc.rem (groupWallet hkm g r)) ∧
      (∀ i : Fin tx.length, s ≤ i.val → i.val < f →
        ∀ r : Fin d, 0 < r.val →
          (groupRRSchedule C F hm hd hkm tx i).settle = some (groupWallet hkm g r) →
          firstFitInGroup hkm (groupRRState C F hm hd hkm tx i.val).disc.rem tx[i] g = some r) := by
  classical
  dsimp only
  let g : Fin m := ⟨j % m, Nat.mod_lt _ hm⟩
  -- Step 1: At slot `f`, group `g` is online and fails `firstFitInGroup`
  have hf_online_none :
      (groupRRState C F hm hd hkm tx f).disc.cooldown (groupWallet hkm g ⟨0, hd⟩) = 0 ∧
      firstFitInGroup hkm (groupRRState C F hm hd hkm tx f).disc.rem tx[f] g = none := by
    rw [groupRRState_succ_of_lt C F hm hd hkm hf] at hf2
    dsimp only at hf2
    let stf := groupRRState C F hm hd hkm tx f
    have hg_eq : (⟨stf.idx % m, Nat.mod_lt _ hm⟩ : Fin m) = g := Fin.ext (by simp [stf, g, hf1])
    refine groupRRDecision_cases hm hd hkm stf tx[f]
      (P := fun d₀ => d₀.2 = j + 1 →
        stf.disc.cooldown (groupWallet hkm g ⟨0, hd⟩) = 0 ∧
        firstFitInGroup hkm stf.disc.rem tx[f] g = none)
      (fun _ h => by simp [stf, hf1] at h)
      (fun _ _ _ h => by simp [stf, hf1] at h)
      (fun h0 hff _ _ _ _ => ⟨by rwa [← hg_eq], by rwa [← hg_eq]⟩)
      (fun h0 hff _ _ => ⟨by rwa [← hg_eq], by rwa [← hg_eq]⟩) hf2
  -- Step 2: Define `s`: the start slot of activation `j`
  -- Compute `prevEnd` (0 if j = 0, else f_prev where idx(f_prev) = j - 1, idx(f_prev+1) = j)
  -- and `onlineAt` (0 if j < m, else f_old + F + 1 where idx(f_old) = j - m, idx(f_old+1) = j-m+1)
  have hprev_ex : j = 0 ∨ (0 < j ∧ ∃ fp < f,
      (groupRRState C F hm hd hkm tx fp).idx = j - 1 ∧
      (groupRRState C F hm hd hkm tx (fp + 1)).idx = j) := by
    by_cases hj0 : j = 0
    · left; exact hj0
    · right
      have hlt : j - 1 < (groupRRState C F hm hd hkm tx f).idx := by omega
      rcases groupRR_exists_flush_time (C := C) (F := F) hm hd hkm tx hf.le hlt with
        ⟨fp, hfp, h1, h2⟩
      exact ⟨by omega, fp, hfp, h1, by omega⟩
  have hold_ex : j < m ∨ (m ≤ j ∧ ∃ fo < f,
      (groupRRState C F hm hd hkm tx fo).idx = j - m ∧
      (groupRRState C F hm hd hkm tx (fo + 1)).idx = j - m + 1) := by
    by_cases hjm : j < m
    · left; exact hjm
    · right
      have hlt : j - m < (groupRRState C F hm hd hkm tx f).idx := by omega
      rcases groupRR_exists_flush_time (C := C) (F := F) hm hd hkm tx hf.le hlt with
        ⟨fo, hfo, h1, h2⟩
      exact ⟨by omega, fo, hfo, h1, h2⟩
  have haccum_step : ∀ (a : ℕ), a ≤ f →
      (∀ t : ℕ, a ≤ t → t < f →
        (groupRRState C F hm hd hkm tx t).idx = j ∧
        (groupRRState C F hm hd hkm tx t).disc.cooldown (groupWallet hkm g ⟨0, hd⟩) = 0) →
      (∀ i : Fin tx.length, a ≤ i.val → i.val < f →
        ∃ r : Fin d,
          firstFitInGroup hkm (groupRRState C F hm hd hkm tx i.val).disc.rem tx[i] g = some r ∧
          (groupRRSchedule C F hm hd hkm tx i).settle = some (groupWallet hkm g r)) ∧
      (∀ r : Fin d,
        (groupRRState C F hm hd hkm tx a).disc.rem (groupWallet hkm g r) -
          (groupRRState C F hm hd hkm tx f).disc.rem (groupWallet hkm g r) =
          ∑ i : Fin tx.length with
            a ≤ i.val ∧ i.val < f ∧
              (groupRRSchedule C F hm hd hkm tx i).settle = some (groupWallet hkm g r), tx[i]) ∧
      (∀ (r : Fin d) (i : ℕ), a ≤ i → i ≤ f →
        (groupRRState C F hm hd hkm tx f).disc.rem (groupWallet hkm g r) ≤
          (groupRRState C F hm hd hkm tx i).disc.rem (groupWallet hkm g r)) := by
    intro a haf hall
    have hstep_at : ∀ t : ℕ, a ≤ t → ∀ htf : t < f,
        ∃ r : Fin d,
          firstFitInGroup hkm (groupRRState C F hm hd hkm tx t).disc.rem (tx[t]'(by omega)) g =
            some r ∧
          groupRRSchedule C F hm hd hkm tx ⟨t, by omega⟩ =
            ⟨some (groupWallet hkm g r), fun _ => false⟩ := by
      intro t hat htf
      have ⟨hidx_t, hcool_t⟩ := hall t hat htf
      have htlen : t < tx.length := by omega
      have hidx_succ : (groupRRState C F hm hd hkm tx (t + 1)).idx = j := by
        have h1 := groupRR_idx_mono (C := C) (F := F) hm hd hkm tx (by omega : t ≤ t + 1) (by omega)
        have h2 := groupRR_idx_mono (C := C) (F := F) hm hd hkm tx (by omega : t + 1 ≤ f) (by omega)
        omega
      have hg_eq : (⟨(groupRRState C F hm hd hkm tx t).idx % m, Nat.mod_lt _ hm⟩ : Fin m) = g :=
        Fin.ext (by simp [g, hidx_t])
      cases hff : firstFitInGroup hkm (groupRRState C F hm hd hkm tx t).disc.rem tx[t] g with
      | some r =>
        refine ⟨r, rfl, ?_⟩
        unfold groupRRSchedule
        simp only [Fin.getElem_fin]
        have h0' : (groupRRState C F hm hd hkm tx t).disc.cooldown
            (groupWallet hkm ⟨(groupRRState C F hm hd hkm tx t).idx % m, Nat.mod_lt _ hm⟩
              ⟨0, hd⟩) = 0 := by rwa [hg_eq]
        have hff' : firstFitInGroup hkm (groupRRState C F hm hd hkm tx t).disc.rem tx[t]
            ⟨(groupRRState C F hm hd hkm tx t).idx % m, Nat.mod_lt _ hm⟩ = some r := by
          rwa [hg_eq]
        rw [groupRRDecision_of_some hm hd hkm h0' hff']
        dsimp only
        rw [hg_eq]
      | none =>
        exfalso
        rw [groupRRState_succ_of_lt C F hm hd hkm htlen] at hidx_succ
        dsimp only at hidx_succ
        let stt := groupRRState C F hm hd hkm tx t
        have hstt_idx : stt.idx = j := hidx_t
        have h0' : stt.disc.cooldown (groupWallet hkm ⟨stt.idx % m, Nat.mod_lt _ hm⟩ ⟨0, hd⟩) = 0 :=
          by rwa [hg_eq]
        have hff' : firstFitInGroup hkm stt.disc.rem tx[t] ⟨stt.idx % m, Nat.mod_lt _ hm⟩ = none :=
          by rwa [hg_eq]
        exact groupRRDecision_cases hm hd hkm stt tx[t] (P := fun d₀ => d₀.2 = j → False)
          (fun hoff _ => hoff h0')
          (fun _ _ hff_s _ => by rw [hff'] at hff_s; cases hff_s)
          (fun _ _ _ _ _ h => by dsimp only at h; omega)
          (fun _ _ _ h => by dsimp only at h; omega) hidx_succ
    refine ⟨?_, ?_, ?_⟩
    · intro i hi1 hi2
      rcases hstep_at i.val hi1 hi2 with ⟨r, hff, hact⟩
      exact ⟨r, hff, by simp [hact]⟩
    · -- Induction on `b` from `a` to `f`
      have hsub : ∀ b : ℕ, a ≤ b → b ≤ f → ∀ r : Fin d,
          (groupRRState C F hm hd hkm tx a).disc.rem (groupWallet hkm g r) -
            (groupRRState C F hm hd hkm tx b).disc.rem (groupWallet hkm g r) =
            ∑ i : Fin tx.length with
              a ≤ i.val ∧ i.val < b ∧
                (groupRRSchedule C F hm hd hkm tx i).settle =
                  some (groupWallet hkm g r), tx[i] := by
        intro b
        induction b with
        | zero =>
          intro ha0 _ r
          have : a = 0 := by omega
          subst this
          rw [sub_self]
          symm
          apply Finset.sum_eq_zero
          intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
        | succ b ihb =>
          intro hab hbf r
          by_cases hab' : a = b + 1
          · subst hab'
            rw [sub_self]
            symm
            apply Finset.sum_eq_zero
            intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
          · have hab_le : a ≤ b := by omega
            have hbf_lt : b < f := by omega
            have hblen : b < tx.length := by omega
            rcases hstep_at b hab_le hbf_lt with ⟨r₀, _, hact_b⟩
            have hst_b : (groupRRState C F hm hd hkm tx (b + 1)).disc.rem (groupWallet hkm g r) =
                if r₀ = r then
                  (groupRRState C F hm hd hkm tx b).disc.rem (groupWallet hkm g r) - tx[b]
                else (groupRRState C F hm hd hkm tx b).disc.rem (groupWallet hkm g r) := by
              rw [groupRRState_succ_of_lt C F hm hd hkm hblen]
              dsimp only
              change (discStep C k F (groupRRState C F hm hd hkm tx b).disc tx[b]
                (groupRRSchedule C F hm hd hkm tx ⟨b, hblen⟩)).rem (groupWallet hkm g r) = _
              rw [hact_b, discStep_rem, ite_eq_right (by simp), discRemAfterSettle_eq]
              by_cases hrr : r₀ = r
              · subst hrr; simp
              · have hne : some (groupWallet hkm g r₀) ≠ some (groupWallet hkm g r) := by
                  intro heq
                  simp only [Option.some.injEq] at heq
                  exact hrr (groupWallet_inj hkm hd heq).2
                rw [ite_eq_right hne, ite_eq_right hrr]
            have hih := ihb hab_le (by omega) r
            have hfilt : (Finset.univ.filter fun i : Fin tx.length =>
                a ≤ i.val ∧ i.val < b + 1 ∧
                  (groupRRSchedule C F hm hd hkm tx i).settle = some (groupWallet hkm g r)) =
                (if r₀ = r then {⟨b, hblen⟩} else ∅) ∪
                  (Finset.univ.filter fun i : Fin tx.length =>
                    a ≤ i.val ∧ i.val < b ∧
                      (groupRRSchedule C F hm hd hkm tx i).settle =
                        some (groupWallet hkm g r)) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              by_cases hrr : r₀ = r
              · rw [ite_eq_left hrr, Finset.mem_singleton]
                constructor
                · rintro ⟨h1, h2, h3⟩
                  by_cases hib : i.val < b
                  · exact Or.inr ⟨h1, hib, h3⟩
                  · exact Or.inl (Fin.ext (by dsimp only; omega))
                · rintro (rfl | ⟨h1, h2, h3⟩)
                  · refine ⟨hab_le, by dsimp only; omega, ?_⟩
                    rw [hact_b, hrr]
                  · exact ⟨h1, by omega, h3⟩
              · rw [ite_eq_right hrr]
                simp only [Finset.notMem_empty, false_or]
                constructor
                · rintro ⟨h1, h2, h3⟩
                  have hne : i.val ≠ b := by
                    intro hbe
                    have hieq : i = ⟨b, hblen⟩ := Fin.ext hbe
                    rw [hieq, hact_b] at h3
                    simp only [Option.some.injEq] at h3
                    exact hrr (groupWallet_inj hkm hd h3).2
                  exact ⟨h1, by omega, h3⟩
                · rintro ⟨h1, h2, h3⟩
                  exact ⟨h1, by omega, h3⟩
            rw [hst_b, hfilt]
            by_cases hrr : r₀ = r
            · rw [ite_eq_left hrr, ite_eq_left hrr]
              have hdisj : Disjoint ({⟨b, hblen⟩} : Finset (Fin tx.length))
                  (Finset.univ.filter fun i : Fin tx.length =>
                    a ≤ i.val ∧ i.val < b ∧
                      (groupRRSchedule C F hm hd hkm tx i).settle =
                        some (groupWallet hkm g r)) := by
                simp
              rw [Finset.sum_union hdisj, Finset.sum_singleton, ← hih]
              simp only [Fin.getElem_fin]
              ring
            · rw [ite_eq_right hrr, ite_eq_right hrr, Finset.empty_union, ← hih]
      exact hsub f haf le_rfl
    · intro r i hai hif
      have hstep_le : ∀ t : ℕ, a ≤ t → t < f →
          (groupRRState C F hm hd hkm tx (t + 1)).disc.rem (groupWallet hkm g r) ≤
            (groupRRState C F hm hd hkm tx t).disc.rem (groupWallet hkm g r) := by
        intro t hat htf
        have htlen : t < tx.length := by omega
        rcases hstep_at t hat htf with ⟨r₀, _, hact_t⟩
        rw [groupRRState_succ_of_lt C F hm hd hkm htlen]
        dsimp only
        change (discStep C k F (groupRRState C F hm hd hkm tx t).disc tx[t]
          (groupRRSchedule C F hm hd hkm tx ⟨t, htlen⟩)).rem (groupWallet hkm g r) ≤ _
        rw [hact_t, discStep_rem, ite_eq_right (by simp), discRemAfterSettle_eq]
        have htx0 : 0 ≤ tx[t] := htx.nonneg_get ⟨t, htlen⟩
        split_ifs <;> linarith
      have hdiff : ∀ e : ℕ, i + e ≤ f →
          (groupRRState C F hm hd hkm tx (i + e)).disc.rem (groupWallet hkm g r) ≤
            (groupRRState C F hm hd hkm tx i).disc.rem (groupWallet hkm g r) := by
        intro e
        induction e with
        | zero => intro _; exact le_rfl
        | succ e ihe =>
          intro he
          have h1 := hstep_le (i + e) (by omega) (by omega)
          have h2 := ihe (by omega)
          have hidx : i + (e + 1) = (i + e) + 1 := by omega
          rw [hidx]
          linarith
      have hfd : i + (f - i) = f := by omega
      rw [← hfd]
      exact hdiff (f - i) (by omega)
  have honline_of_ge : ∃ oa : ℕ, oa ≤ f ∧
      (∀ t : ℕ, t ≤ f → (groupRRState C F hm hd hkm tx t).idx = j →
        ((groupRRState C F hm hd hkm tx t).disc.cooldown (groupWallet hkm g ⟨0, hd⟩) = 0 ↔
          oa ≤ t)) ∧
      (∀ t : ℕ, oa ≤ t → t ≤ f → (groupRRState C F hm hd hkm tx t).idx ≤ j →
        (groupRRState C F hm hd hkm tx t).disc.cooldown (groupWallet hkm g ⟨0, hd⟩) = 0) ∧
      (m = 1 → 0 < j → ∀ fp < f,
        (groupRRState C F hm hd hkm tx fp).idx = j - 1 →
        (groupRRState C F hm hd hkm tx (fp + 1)).idx = j → fp < oa) ∧
      (∀ t : ℕ, t < oa → (groupRRState C F hm hd hkm tx t).idx = j - 1 →
        g.val ≠ (j - 1) % m →
        (groupRRState C F hm hd hkm tx t).disc.cooldown (groupWallet hkm g ⟨0, hd⟩) ≠ 0) := by
    rcases hold_ex with hjm | ⟨hmj, fo, hfo, hfo1, hfo2⟩
    · refine ⟨0, Nat.zero_le _, ?_, ?_, fun hm1 hj0 => by omega, fun t ht => by omega⟩
      · intro t ht hidx_t
        have hno : ∀ j' < (groupRRState C F hm hd hkm tx t).idx, j' % m ≠ g.val := by
          intro j' hj' hmod'
          dsimp only [g] at hmod'
          rw [Nat.mod_eq_of_lt (by omega : j' < m), Nat.mod_eq_of_lt hjm] at hmod'
          omega
        simp [(groupRR_cooldown_exact (C := C) (F := F) hm hd hkm tx (by omega) g).1 hno]
      · intro t _ ht hle
        have hno : ∀ j' < (groupRRState C F hm hd hkm tx t).idx, j' % m ≠ g.val := by
          intro j' hj' hmod'
          dsimp only [g] at hmod'
          rw [Nat.mod_eq_of_lt (by omega : j' < m), Nat.mod_eq_of_lt hjm] at hmod'
          omega
        exact (groupRR_cooldown_exact (C := C) (F := F) hm hd hkm tx (by omega) g).1 hno
    · have hmod_o : (j - m) % m = g.val := by
        dsimp only [g]
        have h1 : j = (j - m) + m := by omega
        conv_rhs => rw [h1]
        rw [Nat.add_mod_right]
      have hmax_of_le : ∀ (t : ℕ), (groupRRState C F hm hd hkm tx t).idx ≤ j →
          ∀ j', j - m < j' → j' < (groupRRState C F hm hd hkm tx t).idx → j' % m ≠ g.val :=
        fun _ hle j' h1 h2 => by rw [← hmod_o]; exact mod_ne_of_between h1 (by omega)
      have hf_eq := (groupRR_cooldown_exact (C := C) (F := F) hm hd hkm tx hf.le g).2 (j - m) fo
        (by omega) hfo hfo1 hfo2 hmod_o (hmax_of_le f (by omega))
      have hoa_le_f : fo + F + 1 ≤ f := by
        have := hf_online_none.1
        omega
      refine ⟨fo + F + 1, hoa_le_f, ?_, ?_, ?_, ?_⟩
      · intro t ht hidx_t
        by_cases hfo_t : fo < t
        · have hce := (groupRR_cooldown_exact (C := C) (F := F) hm hd hkm tx (by omega) g).2
            (j - m) fo (by omega) hfo_t hfo1 hfo2 hmod_o (hmax_of_le t (by omega))
          rw [hce]; omega
        · exfalso
          have := groupRR_idx_mono (C := C) (F := F) hm hd hkm tx (by omega : t ≤ fo) (by omega)
          omega
      · intro t h1 h2 hle
        have hfo_t : fo < t := by omega
        have hlt_o : j - m < (groupRRState C F hm hd hkm tx t).idx := by
          have := groupRR_idx_mono (C := C) (F := F) hm hd hkm tx (by omega : fo + 1 ≤ t) (by omega)
          omega
        have hce := (groupRR_cooldown_exact (C := C) (F := F) hm hd hkm tx (by omega) g).2
          (j - m) fo hlt_o hfo_t hfo1 hfo2 hmod_o (hmax_of_le t hle)
        rw [hce]; omega
      · intro hm1 hj0 fp hfp_lt hfp1 hfp2
        have hfo_eq : fo = fp :=
          groupRR_flush_time_unique (C := C) (F := F) hm hd hkm tx (by omega) (by omega)
            (by omega) (by omega) hfp1 (by omega)
        omega
      · intro t ht_lt hidx_t hne_mod
        have hjm_lt : j - m < j - 1 := by
          by_contra hge
          have heq : j - m = j - 1 := by omega
          rw [← heq] at hne_mod
          exact hne_mod hmod_o.symm
        have hfo_t : fo < t := by
          by_contra hle
          have := groupRR_idx_mono (C := C) (F := F) hm hd hkm tx (by omega : t ≤ fo) (by omega)
          omega
        have hce := (groupRR_cooldown_exact (C := C) (F := F) hm hd hkm tx (by omega) g).2
          (j - m) fo (by omega) hfo_t hfo1 hfo2 hmod_o (hmax_of_le t (by omega))
        rw [hce]; omega
  rcases honline_of_ge with ⟨oa, hoa_le_f, hoa_iff, hoa_zero, hoa_m1, hoa_prev⟩
  rcases hprev_ex with rfl | ⟨hj_pos, fp, hfp_lt, hfp1, hfp2⟩
  · have hall : ∀ t : ℕ, 0 ≤ t → t < f →
        (groupRRState C F hm hd hkm tx t).idx = 0 ∧
        (groupRRState C F hm hd hkm tx t).disc.cooldown (groupWallet hkm g ⟨0, hd⟩) = 0 := by
      intro t _ htf
      have hidx0 : (groupRRState C F hm hd hkm tx t).idx = 0 := by
        have := groupRR_idx_mono (C := C) (F := F) hm hd hkm tx htf.le hf.le
        omega
      have hoa0 : oa = 0 := by
        have h0 := (hoa_iff 0 (Nat.zero_le _) (by simp [groupRRState_zero])).mp
          (by simp [groupRRState_zero])
        omega
      exact ⟨hidx0, hoa_zero t (by omega) htf.le (by omega)⟩
    rcases haccum_step 0 (Nat.zero_le _) hall with ⟨hset, hrem, hanti⟩
    refine ⟨0, Nat.zero_le _, fun h => by omega,
      fun i h1 h2 => let ⟨r, _, hr⟩ := hset i h1 h2; ⟨r, hr⟩,
      fun r => by
        have := hrem r
        simp only [groupRRState_zero, discInit_rem] at this
        exact this, hf_online_none.2, hanti,
      fun i h1 h2 r _ hr => ?_⟩
    rcases hset i h1 h2 with ⟨r₀, hff, hsr⟩
    rw [hsr] at hr
    simp only [Option.some.injEq] at hr
    rw [← (groupWallet_inj hkm hd hr).2]
    exact hff
  · have hfp_uniq : ∀ fp' < tx.length,
        (groupRRState C F hm hd hkm tx fp').idx = j - 1 →
        (groupRRState C F hm hd hkm tx (fp' + 1)).idx = j → fp' = fp := by
      intro fp' hfp' h1 h2
      exact groupRR_flush_time_unique (C := C) (F := F) hm hd hkm tx hfp' (by omega) h1
        (by omega) hfp1 (by omega)
    have hidx_between : ∀ t : ℕ, fp + 1 ≤ t → t ≤ f →
        (groupRRState C F hm hd hkm tx t).idx = j := by
      intro t h1 h2
      have ha := groupRR_idx_mono (C := C) (F := F) hm hd hkm tx h1 (by omega)
      have hb := groupRR_idx_mono (C := C) (F := F) hm hd hkm tx h2 hf.le
      omega
    let gp : Fin m := ⟨(j - 1) % m, Nat.mod_lt _ hm⟩
    have hfp_fl :
        (groupRRState C F hm hd hkm tx fp).disc.cooldown (groupWallet hkm gp ⟨0, hd⟩) = 0 ∧
        firstFitInGroup hkm (groupRRState C F hm hd hkm tx fp).disc.rem (tx[fp]'(by omega)) gp =
          none := by
      have hfp2' := hfp2
      rw [groupRRState_succ_of_lt C F hm hd hkm (by omega : fp < tx.length)] at hfp2'
      dsimp only at hfp2'
      let stfp := groupRRState C F hm hd hkm tx fp
      have hstfp_idx : stfp.idx = j - 1 := hfp1
      have hgp_eq : (⟨stfp.idx % m, Nat.mod_lt _ hm⟩ : Fin m) = gp :=
        Fin.ext (by simp [stfp, gp, hfp1])
      refine groupRRDecision_cases hm hd hkm stfp (tx[fp]'(by omega))
        (P := fun d₀ => d₀.2 = j →
          stfp.disc.cooldown (groupWallet hkm gp ⟨0, hd⟩) = 0 ∧
          firstFitInGroup hkm stfp.disc.rem (tx[fp]'(by omega)) gp = none)
        (fun _ h => by dsimp only at h; omega)
        (fun _ _ _ h => by dsimp only at h; omega)
        (fun h0 hff _ _ _ _ => ⟨by rwa [← hgp_eq], by rwa [← hgp_eq]⟩)
        (fun h0 hff _ _ => ⟨by rwa [← hgp_eq], by rwa [← hgp_eq]⟩) hfp2'
    have hg_mod_next : (⟨((groupRRState C F hm hd hkm tx fp).idx + 1) % m,
        Nat.mod_lt _ hm⟩ : Fin m) = g :=
      Fin.ext (by dsimp only [g]; rw [hfp1, Nat.sub_add_cancel hj_pos])
    by_cases hoa_fp : oa ≤ fp
    · have hm_gt1 : 1 < m := by
        by_contra hle
        have hm1 : m = 1 := by omega
        have := hoa_m1 hm1 hj_pos fp hfp_lt hfp1 hfp2
        omega
      have hggp : g ≠ gp := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only [g, gp] at hval
        have h1 : j % m = ((j - 1) % m + 1) % m := by
          have : j = (j - 1) + 1 := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod, Nat.mod_eq_of_lt hm_gt1]
        have hlt : (j - 1) % m < m := Nat.mod_lt _ hm
        by_cases htop : (j - 1) % m + 1 < m
        · rw [Nat.mod_eq_of_lt htop] at h1; omega
        · have : (j - 1) % m + 1 = m := by omega
          rw [this, Nat.mod_self] at h1; omega
      have hcool_fp :
          (groupRRState C F hm hd hkm tx fp).disc.cooldown (groupWallet hkm g ⟨0, hd⟩) = 0 :=
        hoa_zero fp hoa_fp hfp_lt.le (by omega)
      have hrem_fp : ∀ r : Fin d,
          (groupRRState C F hm hd hkm tx fp).disc.rem (groupWallet hkm g r) = C / k :=
        fun r => groupRR_nonactive_full (C := C) (F := F) hm hd hkm tx (by omega) g
          (fun heq => hggp (Fin.ext (by rw [heq, hfp1]))) r
      have htx_fp_le : tx[fp]'(by omega) ≤
          (groupRRState C F hm hd hkm tx fp).disc.rem (groupWallet hkm g ⟨0, hd⟩) := by
        rw [hrem_fp ⟨0, hd⟩]
        exact (htx.le_max_get ⟨fp, by omega⟩).trans hTck
      have hact_fp : groupRRSchedule C F hm hd hkm tx ⟨fp, by omega⟩ =
          ⟨some (groupWallet hkm g ⟨0, hd⟩), fun w => decide (w.val / d = gp.val)⟩ := by
        unfold groupRRSchedule
        simp only [Fin.getElem_fin]
        have hgp_eq :
            (⟨(groupRRState C F hm hd hkm tx fp).idx % m, Nat.mod_lt _ hm⟩ : Fin m) = gp :=
          Fin.ext (by simp [gp, hfp1])
        have h0' : (groupRRState C F hm hd hkm tx fp).disc.cooldown
            (groupWallet hkm ⟨(groupRRState C F hm hd hkm tx fp).idx % m, Nat.mod_lt _ hm⟩
              ⟨0, hd⟩) = 0 := by rw [hgp_eq]; exact hfp_fl.1
        have hff' : firstFitInGroup hkm (groupRRState C F hm hd hkm tx fp).disc.rem
            (tx[fp]'(by omega)) ⟨(groupRRState C F hm hd hkm tx fp).idx % m, Nat.mod_lt _ hm⟩ =
            none := by rw [hgp_eq]; exact hfp_fl.2
        have hho' : (⟨((groupRRState C F hm hd hkm tx fp).idx + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) ≠
            ⟨(groupRRState C F hm hd hkm tx fp).idx % m, Nat.mod_lt _ hm⟩ ∧
            (groupRRState C F hm hd hkm tx fp).disc.cooldown
              (groupWallet hkm ⟨((groupRRState C F hm hd hkm tx fp).idx + 1) % m, Nat.mod_lt _ hm⟩
                ⟨0, hd⟩) = 0 ∧
            tx[fp]'(by omega) ≤ (groupRRState C F hm hd hkm tx fp).disc.rem
              (groupWallet hkm ⟨((groupRRState C F hm hd hkm tx fp).idx + 1) % m, Nat.mod_lt _ hm⟩
                ⟨0, hd⟩) := by
          rw [hg_mod_next, hgp_eq]
          exact ⟨hggp, hcool_fp, htx_fp_le⟩
        rw [groupRRDecision_of_none_handoff hm hd hkm h0' hff' hho']
        dsimp only
        rw [hg_mod_next, hfp1]
      have hrem_fp1 : ∀ r : Fin d,
          (groupRRState C F hm hd hkm tx (fp + 1)).disc.rem (groupWallet hkm g r) =
            if r = ⟨0, hd⟩ then C / k - tx[fp]'(by omega) else C / k := by
        intro r
        rw [groupRRState_succ_of_lt C F hm hd hkm (by omega : fp < tx.length)]
        dsimp only
        change (discStep C k F (groupRRState C F hm hd hkm tx fp).disc (tx[fp]'(by omega))
          (groupRRSchedule C F hm hd hkm tx ⟨fp, by omega⟩)).rem (groupWallet hkm g r) = _
        rw [hact_fp, discStep_rem]
        have hnf : decide ((groupWallet hkm g r).val / d = gp.val) = false := by
          rw [groupWallet_div hkm hd]
          exact decide_eq_false (fun heq => hggp (Fin.ext heq))
        rw [ite_eq_right (by simp [hnf]), discRemAfterSettle_eq, hrem_fp r]
        by_cases hr0 : r = ⟨0, hd⟩
        · subst hr0; simp
        · have hne : some (groupWallet hkm g ⟨0, hd⟩) ≠ some (groupWallet hkm g r) := by
            intro heq
            simp only [Option.some.injEq] at heq
            exact hr0 (groupWallet_inj hkm hd heq).2.symm
          rw [ite_eq_right hne, ite_eq_right hr0]
      have hall : ∀ t : ℕ, fp + 1 ≤ t → t < f →
          (groupRRState C F hm hd hkm tx t).idx = j ∧
          (groupRRState C F hm hd hkm tx t).disc.cooldown (groupWallet hkm g ⟨0, hd⟩) = 0 := by
        intro t h1 h2
        exact ⟨hidx_between t h1 h2.le,
          hoa_zero t (by omega) h2.le (by rw [hidx_between t h1 h2.le])⟩
      rcases haccum_step (fp + 1) (by omega) hall with ⟨hset, hrem, hanti⟩
      refine ⟨fp, hfp_lt.le, fun _ fp' hfp' h1 h2 => (hfp_uniq fp' hfp' h1 h2).le, ?_, ?_,
        hf_online_none.2, ?_, ?_⟩
      · intro i hi1 hi2
        by_cases hifp : i.val = fp
        · have hieq : i = ⟨fp, by omega⟩ := Fin.ext hifp
          rw [hieq, hact_fp]
          exact ⟨⟨0, hd⟩, rfl⟩
        · rcases hset i (by omega) hi2 with ⟨r, _, hr⟩
          exact ⟨r, hr⟩
      · intro r
        have hfilt : (Finset.univ.filter fun i : Fin tx.length =>
            fp ≤ i.val ∧ i.val < f ∧
              (groupRRSchedule C F hm hd hkm tx i).settle = some (groupWallet hkm g r)) =
            (if r = ⟨0, hd⟩ then {⟨fp, by omega⟩} else ∅) ∪
              (Finset.univ.filter fun i : Fin tx.length =>
                fp + 1 ≤ i.val ∧ i.val < f ∧
                  (groupRRSchedule C F hm hd hkm tx i).settle = some (groupWallet hkm g r)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          by_cases hr0 : r = ⟨0, hd⟩
          · rw [ite_eq_left hr0, Finset.mem_singleton]
            constructor
            · rintro ⟨h1, h2, h3⟩
              by_cases hifp : i.val = fp
              · exact Or.inl (Fin.ext hifp)
              · exact Or.inr ⟨by omega, h2, h3⟩
            · rintro (rfl | ⟨h1, h2, h3⟩)
              · refine ⟨le_rfl, hfp_lt, ?_⟩
                rw [hact_fp, hr0]
              · exact ⟨by omega, h2, h3⟩
          · rw [ite_eq_right hr0]
            simp only [Finset.notMem_empty, false_or]
            constructor
            · rintro ⟨h1, h2, h3⟩
              have hne : i.val ≠ fp := by
                intro heq
                have hieq : i = ⟨fp, by omega⟩ := Fin.ext heq
                rw [hieq, hact_fp] at h3
                simp only [Option.some.injEq] at h3
                exact hr0 (groupWallet_inj hkm hd h3).2.symm
              exact ⟨by omega, h2, h3⟩
            · rintro ⟨h1, h2, h3⟩
              exact ⟨by omega, h2, h3⟩
        rw [hfilt]
        have hr_acc := hrem r
        rw [hrem_fp1 r] at hr_acc
        by_cases hr0 : r = ⟨0, hd⟩
        · rw [ite_eq_left hr0] at hr_acc ⊢
          have hdisj : Disjoint ({⟨fp, by omega⟩} : Finset (Fin tx.length))
              (Finset.univ.filter fun i : Fin tx.length =>
                fp + 1 ≤ i.val ∧ i.val < f ∧
                  (groupRRSchedule C F hm hd hkm tx i).settle = some (groupWallet hkm g r)) := by
            simp
          rw [Finset.sum_union hdisj, Finset.sum_singleton, ← hr_acc]
          simp only [Fin.getElem_fin]
          ring
        · rw [ite_eq_right hr0] at hr_acc ⊢
          rw [Finset.empty_union, ← hr_acc]
      · intro r i hi1 hi2
        by_cases hifp : i = fp
        · rw [hifp, hrem_fp r]
          have h1 := hanti r (fp + 1) le_rfl (by omega)
          rw [hrem_fp1 r] at h1
          have htx0 : 0 ≤ tx[fp]'(by omega) := htx.nonneg_get ⟨fp, by omega⟩
          split_ifs at h1 <;> linarith
        · exact hanti r i (by omega) hi2
      · intro i hi1 hi2 r hrpos hset_i
        by_cases hifp : i.val = fp
        · exfalso
          have hieq : i = ⟨fp, by omega⟩ := Fin.ext hifp
          rw [hieq, hact_fp] at hset_i
          simp only [Option.some.injEq] at hset_i
          have hr0 := (groupWallet_inj hkm hd hset_i).2
          have : r.val = 0 := congrArg Fin.val hr0.symm
          omega
        · rcases hset i (by omega) hi2 with ⟨r₀, hff, hsr⟩
          rw [hsr] at hset_i
          simp only [Option.some.injEq] at hset_i
          rw [← (groupWallet_inj hkm hd hset_i).2]
          exact hff
    · -- Subcase 2b: `fp < oa`, so `g` is offline until `oa` and starts fresh at `s = oa`!
      have hfp1_le_oa : fp + 1 ≤ oa := by omega
      -- First prove `rem_{fp + 1}(g, r) = C / k`
      have hrem_fp1 : ∀ r : Fin d,
          (groupRRState C F hm hd hkm tx (fp + 1)).disc.rem (groupWallet hkm g r) = C / k := by
        intro r
        rw [groupRRState_succ_of_lt C F hm hd hkm (by omega : fp < tx.length)]
        dsimp only
        rw [discStep_rem]
        have hgp_eq :
            (⟨(groupRRState C F hm hd hkm tx fp).idx % m, Nat.mod_lt _ hm⟩ : Fin m) = gp :=
          Fin.ext (by simp [gp, hfp1])
        have h0' : (groupRRState C F hm hd hkm tx fp).disc.cooldown
            (groupWallet hkm ⟨(groupRRState C F hm hd hkm tx fp).idx % m, Nat.mod_lt _ hm⟩
              ⟨0, hd⟩) = 0 := by rw [hgp_eq]; exact hfp_fl.1
        have hff' : firstFitInGroup hkm (groupRRState C F hm hd hkm tx fp).disc.rem
            (tx[fp]'(by omega)) ⟨(groupRRState C F hm hd hkm tx fp).idx % m, Nat.mod_lt _ hm⟩ =
            none := by rw [hgp_eq]; exact hfp_fl.2
        have hnot_ho : ¬ ((⟨((groupRRState C F hm hd hkm tx fp).idx + 1) % m,
            Nat.mod_lt _ hm⟩ : Fin m) ≠
            ⟨(groupRRState C F hm hd hkm tx fp).idx % m, Nat.mod_lt _ hm⟩ ∧
            (groupRRState C F hm hd hkm tx fp).disc.cooldown
              (groupWallet hkm ⟨((groupRRState C F hm hd hkm tx fp).idx + 1) % m, Nat.mod_lt _ hm⟩
                ⟨0, hd⟩) = 0 ∧
            tx[fp]'(by omega) ≤ (groupRRState C F hm hd hkm tx fp).disc.rem
              (groupWallet hkm ⟨((groupRRState C F hm hd hkm tx fp).idx + 1) % m, Nat.mod_lt _ hm⟩
                ⟨0, hd⟩)) := by
          rw [hg_mod_next, hgp_eq]
          rintro ⟨hggp, hc0, _⟩
          exact hoa_prev fp (by omega) hfp1 (fun heq => hggp (Fin.ext heq)) hc0
        rw [groupRRDecision_of_none_discard hm hd hkm h0' hff' hnot_ho]
        dsimp only
        by_cases hggp : g = gp
        · rw [ite_eq_left (by rw [groupWallet_div hkm hd, hfp1]; simp [gp, hggp])]
        · rw [ite_eq_right (by
              rw [groupWallet_div hkm hd, hfp1]
              simp only [decide_eq_true_eq]
              exact fun heq => hggp (Fin.ext heq)),
            discRemAfterSettle_eq, ite_eq_right (by simp)]
          exact groupRR_nonactive_full (C := C) (F := F) hm hd hkm tx (by omega) g
            (fun heq => hggp (Fin.ext (by rw [heq, hfp1]))) r
      -- Prove `rem_t(g, r) = C / k` for `t ∈ [fp + 1, oa]` (`g` offline on `[fp + 1, oa)`)
      have hrem_oa : ∀ r : Fin d,
          (groupRRState C F hm hd hkm tx oa).disc.rem (groupWallet hkm g r) = C / k := by
        intro r
        have hstay : ∀ e : ℕ, fp + 1 + e ≤ oa →
            (groupRRState C F hm hd hkm tx (fp + 1 + e)).disc.rem
              (groupWallet hkm g r) = C / k := by
          intro e
          induction e with
          | zero => intro _; simpa using hrem_fp1 r
          | succ e ihe =>
            intro he
            have ht_lt : fp + 1 + e < oa := by omega
            have htlen : fp + 1 + e < tx.length := by omega
            have hidx_t : (groupRRState C F hm hd hkm tx (fp + 1 + e)).idx = j :=
              hidx_between (fp + 1 + e) (by omega) (by omega)
            have hcool_ne :
                (groupRRState C F hm hd hkm tx (fp + 1 + e)).disc.cooldown
                  (groupWallet hkm g ⟨0, hd⟩) ≠ 0 := by
              intro hc0
              have := (hoa_iff (fp + 1 + e) (by omega) hidx_t).mp hc0
              omega
            have hidx_eq : fp + 1 + (e + 1) = (fp + 1 + e) + 1 := by omega
            rw [hidx_eq, groupRRState_succ_of_lt C F hm hd hkm htlen]
            dsimp only
            rw [discStep_rem]
            have hg_eq :
                (⟨(groupRRState C F hm hd hkm tx (fp + 1 + e)).idx % m,
                  Nat.mod_lt _ hm⟩ : Fin m) = g := Fin.ext (by simp [g, hidx_t])
            have hcool_ne' :
                (groupRRState C F hm hd hkm tx (fp + 1 + e)).disc.cooldown
                  (groupWallet hkm ⟨(groupRRState C F hm hd hkm tx (fp + 1 + e)).idx % m,
                    Nat.mod_lt _ hm⟩ ⟨0, hd⟩) ≠ 0 := by rwa [hg_eq]
            rw [groupRRDecision_of_offline hm hd hkm hcool_ne']
            simp only [DiscAction.idle_flush, Bool.false_eq_true, ↓reduceIte, discRemAfterSettle_eq,
              DiscAction.idle_settle, reduceCtorEq]
            exact ihe (by omega)
        have hoa_eq : fp + 1 + (oa - (fp + 1)) = oa := by omega
        rw [← hoa_eq]
        exact hstay (oa - (fp + 1)) (by omega)
      have hall : ∀ t : ℕ, oa ≤ t → t < f →
          (groupRRState C F hm hd hkm tx t).idx = j ∧
          (groupRRState C F hm hd hkm tx t).disc.cooldown (groupWallet hkm g ⟨0, hd⟩) = 0 := by
        intro t h1 h2
        exact ⟨hidx_between t (by omega) h2.le,
          hoa_zero t h1 h2.le (by rw [hidx_between t (by omega) h2.le])⟩
      rcases haccum_step oa hoa_le_f hall with ⟨hset, hrem, hanti⟩
      refine ⟨oa, hoa_le_f, fun _ fp' hfp' h1 h2 => by rw [hfp_uniq fp' hfp' h1 h2]; omega,
        fun i h1 h2 => let ⟨r, _, hr⟩ := hset i h1 h2; ⟨r, hr⟩,
        fun r => by rw [← hrem_oa r]; exact hrem r, hf_online_none.2, hanti,
        fun i h1 h2 r _ hr => ?_⟩
      rcases hset i h1 h2 with ⟨r₀, hff, hsr⟩
      rw [hsr] at hr
      simp only [Option.some.injEq] at hr
      rw [← (groupWallet_inj hkm hd hr).2]
      exact hff

/-- Total individual wallet flushes performed by `groupRR` equals `d` times the total number of
group flushes `(groupRRState ... tx.length).idx`. -/
theorem groupRR_flushes_eq_idx_mul (tx : List ℝ) :
    discFlushes (groupRRSchedule C F hm hd hkm tx) =
      (groupRRState C F hm hd hkm tx tx.length).idx * d := by
  classical
  have hslot_card : ∀ t : Fin tx.length,
      (Finset.univ.filter fun w : Fin k =>
        (groupRRSchedule C F hm hd hkm tx t).flush w = true).card =
      ((groupRRState C F hm hd hkm tx (t.val + 1)).idx -
        (groupRRState C F hm hd hkm tx t.val).idx) * d := by
    intro t
    let cur := groupRRState C F hm hd hkm tx t.val
    let g : Fin m := ⟨cur.idx % m, Nat.mod_lt _ hm⟩
    rw [groupRRState_succ_of_lt C F hm hd hkm t.isLt]
    dsimp only
    unfold groupRRSchedule
    simp only [Fin.getElem_fin]
    have hcard_grp : (Finset.univ.filter fun w : Fin k => w.val / d = cur.idx % m).card = d := by
      have hbij : (Finset.univ.filter fun w : Fin k => w.val / d = cur.idx % m) =
          Finset.univ.image (fun r : Fin d => groupWallet hkm g r) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨fun hw => ⟨⟨w.val % d, Nat.mod_lt _ hd⟩, ?_⟩,
          fun ⟨r, hr⟩ => hr ▸ groupWallet_div hkm hd g r⟩
        ext; unfold groupWallet; dsimp only [g]; rw [← hw, mul_comm]; exact Nat.div_add_mod w.val d
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ hr => (groupWallet_inj hkm hd hr).2)]
      simp
    refine groupRRDecision_cases hm hd hkm cur tx[t.val]
      (P := fun d₀ =>
        (Finset.univ.filter fun w : Fin k => d₀.1.flush w = true).card = (d₀.2 - cur.idx) * d)
      (fun _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ _ _ => by simp [hcard_grp]) (fun _ _ _ => by simp [hcard_grp])
  have hrec : ∀ t : ℕ, t ≤ tx.length →
      (∑ i : Fin tx.length with i.val < t,
        (Finset.univ.filter fun w : Fin k =>
          (groupRRSchedule C F hm hd hkm tx i).flush w = true).card) =
      (groupRRState C F hm hd hkm tx t).idx * d := by
    intro t
    induction t with
    | zero => intro _; simp [groupRRState_zero]
    | succ t ih =>
      intro htlen
      have ht : t < tx.length := by omega
      have hset : (Finset.univ.filter fun i : Fin tx.length => i.val < t + 1) =
          insert ⟨t, ht⟩ (Finset.univ.filter fun i : Fin tx.length => i.val < t) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hset, Finset.sum_insert (by simp), ih (by omega), hslot_card ⟨t, ht⟩, ← Nat.add_mul,
        Nat.sub_add_cancel (groupRR_idx_mono (C := C) (F := F) hm hd hkm tx (Nat.le_succ t) htlen)]
  have htop := hrec tx.length le_rfl
  rw [show (Finset.univ.filter fun i : Fin tx.length => i.val < tx.length) = Finset.univ by
    ext i; simp, ← discFlushes_eq_sum] at htop
  exact htop

end GroupRRAnalysis

end Papers.arxiv_2406_17121

end

