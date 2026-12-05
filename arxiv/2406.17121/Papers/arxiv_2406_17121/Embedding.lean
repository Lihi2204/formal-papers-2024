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

/-!
# Embedding of the Discrete `k`-Wallet Model into the General Collateral Model

Value-preserving embedding of valid `k`-wallet schedules into valid general collateral schedules,
together with the resulting comparison inequality `OPT[Disc^{C,k}_T; Tx] ≤ OPT[Gen^C_T; Tx]`
(`main.tex:488-490`), the discrete `F`-window conservation bound, and the `k`-wallet flush-cost
profit bound (`main.tex:722-730`).

## Main definitions

- `discToGenSchedule`: maps a `k`-wallet schedule to a general collateral schedule with the exact
  same settled transactions and matching committed-collateral flushes.

## Main results

- `ValidDiscSchedule.toGenSchedule`: validity of `discToGenSchedule`.
- `discOpt_le_genOpt`: `OPT[Disc^{C,k}_T; Tx] ≤ OPT[Gen^C_T; Tx]` (`main.tex:488-490`).
- `ValidDiscSchedule.discValue_interval_le_collateral`: every valid `k`-wallet schedule settles
  at most `C` in any window `[a, b]` with `b - a ≤ F`.
- `ValidDiscSchedule.discValue_le_flushes_add_k_mul`: every valid `k`-wallet schedule satisfies
  `V ≤ (f + k) * (C / k)`.
- `ValidDiscSchedule.discProfit_le_value_bound`: profit upper bound
  `p * V - τ * f ≤ V * (p - τ * k / C) + k * τ`.
-/

public section

namespace Papers.arxiv_2406_17121

/-- General collateral schedule induced by a discrete `k`-wallet schedule: settles the exact same
transactions and flushes the exact committed collateral of every wallet flushed at each slot. -/
noncomputable def discToGenSchedule (C : ℝ) (k F : ℕ) (tx : List ℝ)
    (s : DiscSchedule k tx.length) : GenSchedule tx.length where
  settled t := (s t).settle.isSome
  flushAmt t :=
    ∑ w : Fin k,
      if (s t).flush w then
        C / k - discRemAfterSettle (discStateAt C k F tx s t.val) tx[t] (s t) w
      else 0

/-- The embedded general schedule settles the exact same value at every slot. -/
theorem discToGenSchedule_stepVal (C : ℝ) (k F : ℕ) (tx : List ℝ) (s : DiscSchedule k tx.length)
    (t : Fin tx.length) :
    genStepVal tx (discToGenSchedule C k F tx s) t = discStepVal tx s t := by
  rw [genStepVal_eq, discStepVal_eq]
  rfl

/-- The embedded general schedule has the exact same total settled value. -/
theorem discToGenSchedule_value (C : ℝ) (k F : ℕ) (tx : List ℝ) (s : DiscSchedule k tx.length) :
    genValue tx (discToGenSchedule C k F tx s) = discValue tx s := by
  rw [genValue_eq_sum, discValue_eq_sum]
  exact Finset.sum_congr rfl fun t _ => discToGenSchedule_stepVal C k F tx s t

private def wStepVal {k : ℕ} (tx : List ℝ) (s : DiscSchedule k tx.length) (w : Fin k)
    (t : Fin tx.length) : ℝ :=
  if (s t).settle = some w then tx[t] else 0

private noncomputable def wFlushAmt (C : ℝ) (k F : ℕ) (tx : List ℝ) (s : DiscSchedule k tx.length)
    (w : Fin k) (t : Fin tx.length) : ℝ :=
  if (s t).flush w then
    C / k - discRemAfterSettle (discStateAt C k F tx s t.val) tx[t] (s t) w
  else 0

private theorem sum_wStepVal {k : ℕ} (tx : List ℝ) (s : DiscSchedule k tx.length)
    (t : Fin tx.length) :
    ∑ w : Fin k, wStepVal tx s w t = discStepVal tx s t := by
  rw [discStepVal_eq]
  unfold wStepVal
  cases h : (s t).settle with
  | none => simp
  | some w₀ =>
    simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
    rw [Finset.sum_eq_single w₀]
    · simp
    · intro w _ hw
      simp [Ne.symm hw]
    · intro hw
      exact absurd (Finset.mem_univ w₀) hw

private theorem discStateAt_rem_le {C T : ℝ} {k F : ℕ} {tx : List ℝ} (htx : IsValidTxSeq T tx)
    (s : DiscSchedule k tx.length) {t : ℕ} (htlen : t ≤ tx.length) (w : Fin k) :
    (discStateAt C k F tx s t).rem w ≤ C / k := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : t < tx.length := by omega
    rw [discStateAt_succ_of_lt C k F s ht, discStep_rem, discRemAfterSettle_eq]
    have htx0 : 0 ≤ tx[t] := htx.nonneg_get ⟨t, ht⟩
    have ih' := ih (by omega)
    split_ifs
    · exact le_rfl
    · linarith
    · exact ih'

private theorem wFlushAmt_nonneg {C T : ℝ} {k F : ℕ} {tx : List ℝ} (htx : IsValidTxSeq T tx)
    (s : DiscSchedule k tx.length) (w : Fin k) (t : Fin tx.length) :
    0 ≤ wFlushAmt C k F tx s w t := by
  unfold wFlushAmt
  rw [discRemAfterSettle_eq]
  have hle := discStateAt_rem_le (C := C) (F := F) htx s t.isLt.le w
  have htx0 : 0 ≤ tx[t] := htx.nonneg_get t
  split_ifs <;> linarith

private theorem discStateAt_invariants {C T : ℝ} (hC : 0 ≤ C) {k F : ℕ}
    {tx : List ℝ} (htx : IsValidTxSeq T tx) {s : DiscSchedule k tx.length}
    (hs : ValidDiscSchedule C k F tx s) {t : ℕ} (htlen : t ≤ tx.length) (w : Fin k) :
    let st := discStateAt C k F tx s t
    (0 ≤ st.rem w ∧ st.rem w ≤ C / k) ∧
    (0 < st.cooldown w → st.rem w = C / k) ∧
    ((∑ i : Fin tx.length with i.val < t, wStepVal tx s w i) -
      (∑ i : Fin tx.length with i.val < t, wFlushAmt C k F tx s w i) = C / k - st.rem w) ∧
    (∀ i : Fin tx.length, i.val < t → (s i).flush w = true →
      i.val + F < t ∨ (0 < st.cooldown w ∧ i.val + F + 1 = t + st.cooldown w)) ∧
    ((∑ i : Fin tx.length with i.val < t ∧ t ≤ i.val + F, wFlushAmt C k F tx s w i) ≤ C / k) := by
  induction t with
  | zero =>
    have hck : 0 ≤ C / (k : ℝ) := by positivity
    refine ⟨⟨by simpa using hck, by simp⟩, fun h => by simp at h,
      by simp, fun i hi => by omega, by simpa using hck⟩
  | succ t ih =>
    have ht : t < tx.length := by omega
    rcases ih (by omega) with ⟨⟨hrem0, hremC⟩, hoff, hbal, hcool, hinf⟩
    have hv := (validDiscAction_iff.mp ((validDiscSchedule_iff.mp hs) ⟨t, ht⟩))
    have htx0 : 0 ≤ tx[t] := htx.nonneg_get ⟨t, ht⟩
    have hst_eq : discStateAt C k F tx s (t + 1) =
        discStep C k F (discStateAt C k F tx s t) tx[t] (s ⟨t, ht⟩) :=
      discStateAt_succ_of_lt C k F s ht
    have hrem'_bounds :
        0 ≤ discRemAfterSettle (discStateAt C k F tx s t) tx[t] (s ⟨t, ht⟩) w ∧
        discRemAfterSettle (discStateAt C k F tx s t) tx[t] (s ⟨t, ht⟩) w ≤ C / k := by
      rw [discRemAfterSettle_eq]
      split_ifs with hset
      · have hle : tx[t] ≤ (discStateAt C k F tx s t).rem w := (hv.1 w hset).2
        constructor <;> linarith
      · exact ⟨hrem0, hremC⟩
    have hrem'_eq : C / k - discRemAfterSettle (discStateAt C k F tx s t) tx[t] (s ⟨t, ht⟩) w =
        (C / k - (discStateAt C k F tx s t).rem w) + wStepVal tx s w ⟨t, ht⟩ := by
      rw [discRemAfterSettle_eq]
      unfold wStepVal
      simp only [Fin.getElem_fin]
      split_ifs <;> ring
    have hset_succ :
        (∑ i : Fin tx.length with i.val < t + 1, wStepVal tx s w i) =
          (∑ i : Fin tx.length with i.val < t, wStepVal tx s w i) + wStepVal tx s w ⟨t, ht⟩ := by
      have hset : (Finset.univ.filter fun i : Fin tx.length => i.val < t + 1) =
          insert ⟨t, ht⟩ (Finset.univ.filter fun i : Fin tx.length => i.val < t) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hset, Finset.sum_insert (by simp), add_comm]
    have hfl_succ :
        (∑ i : Fin tx.length with i.val < t + 1, wFlushAmt C k F tx s w i) =
          (∑ i : Fin tx.length with i.val < t, wFlushAmt C k F tx s w i) +
            wFlushAmt C k F tx s w ⟨t, ht⟩ := by
      have hset : (Finset.univ.filter fun i : Fin tx.length => i.val < t + 1) =
          insert ⟨t, ht⟩ (Finset.univ.filter fun i : Fin tx.length => i.val < t) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hset, Finset.sum_insert (by simp), add_comm]
    dsimp only
    rw [hst_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [discStep_rem]
      split_ifs
      · exact ⟨by positivity, le_rfl⟩
      · exact hrem'_bounds
    · intro hpos
      rw [discStep_cooldown] at hpos
      rw [discStep_rem]
      split_ifs at hpos ⊢ with hfl
      · rfl
      · have hpos_t : 0 < (discStateAt C k F tx s t).cooldown w := by omega
        have hnotset : (s ⟨t, ht⟩).settle ≠ some w := by
          intro hset
          have hzero : (discStateAt C k F tx s t).cooldown w = 0 := (hv.1 w hset).1
          omega
        rw [discRemAfterSettle_eq, ite_eq_right hnotset]
        exact hoff hpos_t
    · rw [hset_succ, hfl_succ, discStep_rem]
      by_cases hfl : (s ⟨t, ht⟩).flush w = true
      · have hwf : wFlushAmt C k F tx s w ⟨t, ht⟩ =
            C / k - discRemAfterSettle (discStateAt C k F tx s t) tx[t] (s ⟨t, ht⟩) w := by
          unfold wFlushAmt
          simp only [Fin.getElem_fin, hfl, ↓reduceIte]
        rw [ite_eq_left hfl, hwf]
        linarith
      · have hwf : wFlushAmt C k F tx s w ⟨t, ht⟩ = 0 := by
          unfold wFlushAmt
          simp [hfl]
        rw [ite_eq_right hfl, hwf]
        linarith
    · intro i hi hfl_i
      rw [discStep_cooldown]
      by_cases hflt : (s ⟨t, ht⟩).flush w = true
      · rw [ite_eq_left hflt]
        have hct0 : (discStateAt C k F tx s t).cooldown w = 0 := hv.2 w hflt
        by_cases hit : i.val < t
        · rcases hcool i hit hfl_i with hlt | ⟨hpos, _⟩
          · left; omega
          · omega
        · have hiteq : i.val = t := by omega
          by_cases hF : F = 0
          · left; omega
          · right; omega
      · rw [ite_eq_right hflt]
        have hne : i.val ≠ t := by
          intro heq
          have hieq : i = ⟨t, ht⟩ := Fin.ext heq
          rw [hieq] at hfl_i
          exact hflt hfl_i
        have hit : i.val < t := by omega
        rcases hcool i hit hfl_i with hlt | ⟨hpos, heq⟩
        · left; omega
        · by_cases hc1 : (discStateAt C k F tx s t).cooldown w = 1
          · left; omega
          · right; omega
    · by_cases hflt : (s ⟨t, ht⟩).flush w = true
      · have hct0 : (discStateAt C k F tx s t).cooldown w = 0 := hv.2 w hflt
        by_cases hF : F = 0
        · have hempty : (Finset.univ.filter fun i : Fin tx.length =>
              i.val < t + 1 ∧ t + 1 ≤ i.val + F) = ∅ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            omega
          rw [hempty, Finset.sum_empty]
          positivity
        · have hsingle : (Finset.univ.filter fun i : Fin tx.length =>
              i.val < t + 1 ∧ t + 1 ≤ i.val + F ∧ (s i).flush w = true) = {⟨t, ht⟩} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]
            constructor
            · rintro ⟨hi1, hi2, hfl_i⟩
              by_contra hne
              have hit : i.val < t := by omega
              rcases hcool i hit hfl_i with hlt | ⟨hpos, _⟩
              · omega
              · omega
            · intro heq
              subst heq
              exact ⟨by omega, by omega, hflt⟩
          have hsum_eq :
              (∑ i : Fin tx.length with i.val < t + 1 ∧ t + 1 ≤ i.val + F,
                wFlushAmt C k F tx s w i) = wFlushAmt C k F tx s w ⟨t, ht⟩ := by
            calc
              ∑ i : Fin tx.length with i.val < t + 1 ∧ t + 1 ≤ i.val + F,
                  wFlushAmt C k F tx s w i
                = ∑ i : Fin tx.length with
                    i.val < t + 1 ∧ t + 1 ≤ i.val + F ∧ (s i).flush w = true,
                    wFlushAmt C k F tx s w i := by
                  symm
                  apply Finset.sum_subset
                  · intro i hi
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                    exact ⟨hi.1, hi.2.1⟩
                  · intro i hi hni
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hni
                    have hnf : (s i).flush w = false := by
                      cases hf : (s i).flush w
                      · rfl
                      · exact absurd ⟨hi.1, hi.2, hf⟩ hni
                    simp [wFlushAmt, hnf]
              _ = wFlushAmt C k F tx s w ⟨t, ht⟩ := by rw [hsingle, Finset.sum_singleton]
          rw [hsum_eq]
          unfold wFlushAmt
          simp only [Fin.getElem_fin, hflt, ↓reduceIte]
          linarith [hrem'_bounds.1]
      · calc
          ∑ i : Fin tx.length with i.val < t + 1 ∧ t + 1 ≤ i.val + F,
              wFlushAmt C k F tx s w i
            = ∑ i : Fin tx.length with
                i.val < t + 1 ∧ t + 1 ≤ i.val + F ∧ (s i).flush w = true,
                wFlushAmt C k F tx s w i := by
              symm
              apply Finset.sum_subset
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact ⟨hi.1, hi.2.1⟩
              · intro i hi hni
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hni
                have hnf : (s i).flush w = false := by
                  cases hf : (s i).flush w
                  · rfl
                  · exact absurd ⟨hi.1, hi.2, hf⟩ hni
                simp [wFlushAmt, hnf]
          _ ≤ ∑ i : Fin tx.length with i.val < t ∧ t ≤ i.val + F,
                wFlushAmt C k F tx s w i := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                have hne : i.val ≠ t := by
                  intro heq
                  have hieq : i = ⟨t, ht⟩ := Fin.ext heq
                  rw [hieq] at hi
                  exact hflt hi.2.2
                omega
              · intro i _ _
                exact wFlushAmt_nonneg htx s w i
          _ ≤ C / k := hinf

/-- Every valid discrete `k`-wallet schedule induces a valid general collateral schedule with the
exact same settled value. -/
theorem ValidDiscSchedule.toGenSchedule {C T : ℝ} (hC : 0 ≤ C) {k F : ℕ} (hk : 0 < k)
    {tx : List ℝ} (htx : IsValidTxSeq T tx) {s : DiscSchedule k tx.length}
    (hs : ValidDiscSchedule C k F tx s) :
    ValidGenSchedule C F tx (discToGenSchedule C k F tx s) := by
  let g := discToGenSchedule C k F tx s
  have hsum_ck : ∑ _w : Fin k, (C / (k : ℝ)) = C := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp
  have hcomm_eq : ∀ t : ℕ, t ≤ tx.length → genCommitted tx g t =
      ∑ w : Fin k, (C / (k : ℝ) - (discStateAt C k F tx s t).rem w) := by
    intro t htlen
    rw [genCommitted_eq]
    have h1 : genSettledBefore tx g t =
        ∑ w : Fin k, ∑ i : Fin tx.length with i.val < t, wStepVal tx s w i := by
      have hsub := genSettledBefore_sub_eq_sum tx g (a := 0) (b := t) (Nat.zero_le t)
      rw [genSettledBefore_zero, sub_zero] at hsub
      rw [hsub]
      have hf : (Finset.univ.filter fun i : Fin tx.length => 0 ≤ i.val ∧ i.val < t) =
          Finset.univ.filter (fun i : Fin tx.length => i.val < t) := by
        ext i; simp
      rw [hf, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [discToGenSchedule_stepVal]
      exact (sum_wStepVal tx s i).symm
    have h2 : genFlushedBefore tx g t =
        ∑ w : Fin k, ∑ i : Fin tx.length with i.val < t, wFlushAmt C k F tx s w i := by
      have hsub := genFlushedBefore_sub_eq_sum tx g (a := 0) (b := t) (Nat.zero_le t)
      rw [genFlushedBefore_zero, sub_zero] at hsub
      rw [hsub]
      have hf : (Finset.univ.filter fun i : Fin tx.length => 0 ≤ i.val ∧ i.val < t) =
          Finset.univ.filter (fun i : Fin tx.length => i.val < t) := by
        ext i; simp
      rw [hf, Finset.sum_comm]
      rfl
    rw [h1, h2, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    exact (discStateAt_invariants hC htx hs htlen w).2.2.1
  have hinf_eq : ∀ t : ℕ, genInFlight F tx g t =
      ∑ w : Fin k, ∑ i : Fin tx.length with i.val < t ∧ t ≤ i.val + F,
        wFlushAmt C k F tx s w i := by
    intro t
    rw [genInFlight_eq_sum, Finset.sum_comm]
    rfl
  have hav_eq : ∀ t : ℕ, t ≤ tx.length → genAvailable C F tx g t =
      ∑ w : Fin k, ((discStateAt C k F tx s t).rem w -
        ∑ i : Fin tx.length with i.val < t ∧ t ≤ i.val + F, wFlushAmt C k F tx s w i) := by
    intro t htlen
    have hcons := genAvailable_add_genCommitted_add_genInFlight C F tx g t
    have h1 := hcomm_eq t htlen
    have h2 := hinf_eq t
    have hsum :
        (∑ w : Fin k, ((discStateAt C k F tx s t).rem w -
          ∑ i : Fin tx.length with i.val < t ∧ t ≤ i.val + F, wFlushAmt C k F tx s w i)) +
        genCommitted tx g t + genInFlight F tx g t = C := by
      rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      calc
        ∑ w : Fin k, (((discStateAt C k F tx s t).rem w -
            ∑ i : Fin tx.length with i.val < t ∧ t ≤ i.val + F, wFlushAmt C k F tx s w i) +
            (C / (k : ℝ) - (discStateAt C k F tx s t).rem w) +
            ∑ i : Fin tx.length with i.val < t ∧ t ≤ i.val + F, wFlushAmt C k F tx s w i)
          = ∑ _w : Fin k, (C / (k : ℝ)) := by
            apply Finset.sum_congr rfl
            intro w _
            ring
        _ = C := hsum_ck
    linarith
  rw [validGenSchedule_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro t hset
    rw [hav_eq t.val t.isLt.le]
    cases hs_t : (s t).settle with
    | none => simp [discToGenSchedule, hs_t] at hset
    | some w₀ =>
      have hv := (validDiscAction_iff.mp ((validDiscSchedule_iff.mp hs) t)).1 w₀ hs_t
      have hinf0 : (∑ i : Fin tx.length with i.val < t.val ∧ t.val ≤ i.val + F,
          wFlushAmt C k F tx s w₀ i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        unfold wFlushAmt
        split_ifs with hfl_i
        · exfalso
          rcases (discStateAt_invariants hC htx hs t.isLt.le w₀).2.2.2.1 i hi.1 hfl_i with
            hlt | ⟨hpos, _⟩
          · omega
          · omega
        · rfl
      have hterm_nonneg : ∀ w : Fin k, 0 ≤ (discStateAt C k F tx s t.val).rem w -
          ∑ i : Fin tx.length with i.val < t.val ∧ t.val ≤ i.val + F, wFlushAmt C k F tx s w i := by
        intro w
        have hinv := discStateAt_invariants hC htx hs t.isLt.le w
        by_cases hc : (discStateAt C k F tx s t.val).cooldown w = 0
        · have hinfw : (∑ i : Fin tx.length with i.val < t.val ∧ t.val ≤ i.val + F,
              wFlushAmt C k F tx s w i) = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            unfold wFlushAmt
            split_ifs with hfl_i
            · exfalso
              rcases hinv.2.2.2.1 i hi.1 hfl_i with hlt | ⟨hpos, _⟩
              · omega
              · omega
            · rfl
          linarith [hinv.1.1]
        · have hpos : 0 < (discStateAt C k F tx s t.val).cooldown w := Nat.pos_of_ne_zero hc
          have hrem_eq := hinv.2.1 hpos
          linarith [hinv.2.2.2.2]
      have hsingle : (discStateAt C k F tx s t.val).rem w₀ -
          (∑ i : Fin tx.length with i.val < t.val ∧ t.val ≤ i.val + F,
            wFlushAmt C k F tx s w₀ i) ≤
          ∑ w : Fin k, ((discStateAt C k F tx s t.val).rem w -
            ∑ i : Fin tx.length with i.val < t.val ∧ t.val ≤ i.val + F,
              wFlushAmt C k F tx s w i) :=
        Finset.single_le_sum (fun w _ => hterm_nonneg w) (Finset.mem_univ w₀)
      linarith [hv.2]
  · intro t
    change 0 ≤ ∑ w : Fin k, wFlushAmt C k F tx s w t
    exact Finset.sum_nonneg fun w _ => wFlushAmt_nonneg htx s w t
  · intro t
    rw [hcomm_eq t.val t.isLt.le]
    have hstep_eq : genStepVal tx g t = ∑ w : Fin k, wStepVal tx s w t := by
      rw [discToGenSchedule_stepVal]
      exact (sum_wStepVal tx s t).symm
    rw [hstep_eq, ← Finset.sum_add_distrib]
    change (∑ w : Fin k, wFlushAmt C k F tx s w t) ≤ _
    apply Finset.sum_le_sum
    intro w _
    have hremC := discStateAt_rem_le (C := C) (F := F) htx s t.isLt.le w
    unfold wFlushAmt wStepVal
    rw [discRemAfterSettle_eq]
    split_ifs <;> linarith [htx.nonneg_get t]

/-- Comparison inequality (`main.tex:488-490`):
`OPT[Disc^{C,k}_T; Tx] ≤ OPT[Gen^C_T; Tx]`. -/
theorem discOpt_le_genOpt {C T : ℝ} (hC : 0 ≤ C) {k F : ℕ} (hk : 0 < k)
    {tx : List ℝ} (htx : IsValidTxSeq T tx) :
    discOpt C k F tx ≤ genOpt C F tx := by
  refine discOpt_le fun s hs => ?_
  rw [← discToGenSchedule_value C k F tx s]
  exact genValue_le_genOpt (hs.toGenSchedule hC hk htx)

/-- Window conservation bound for discrete `k`-wallet schedules: in any closed interval `[a, b]`
with `b - a ≤ F`, any valid discrete `k`-wallet schedule settles at most `C`. -/
theorem ValidDiscSchedule.discValue_interval_le_collateral {C T : ℝ} (hC : 0 ≤ C) {k F : ℕ}
    (hk : 0 < k) {tx : List ℝ} (htx : IsValidTxSeq T tx) {s : DiscSchedule k tx.length}
    (hs : ValidDiscSchedule C k F tx s) {a b : ℕ} (hab : a ≤ b) (hspan : b - a ≤ F) :
    (∑ i : Fin tx.length with a ≤ i.val ∧ i.val ≤ b, discStepVal tx s i) ≤ C := by
  have hg := hs.toGenSchedule hC hk htx
  have hbound := hg.genValue_interval_le_collateral hC (a := a) (b := b) hab hspan
  rw [genSettledBefore_sub_eq_sum tx (discToGenSchedule C k F tx s) (by omega)] at hbound
  have heq : (∑ i : Fin tx.length with a ≤ i.val ∧ i.val ≤ b, discStepVal tx s i) =
      ∑ i : Fin tx.length with a ≤ i.val ∧ i.val < b + 1,
        genStepVal tx (discToGenSchedule C k F tx s) i := by
    apply Finset.sum_congr
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro i _
      exact (discToGenSchedule_stepVal C k F tx s i).symm
  linarith

/-- Total value settled by any valid discrete `k`-wallet schedule is at most
`(discFlushes s + k) * (C / k)`, i.e. `f ≥ k * V / C - k` (`main.tex:723`). -/
theorem ValidDiscSchedule.discValue_le_flushes_add_k_mul {C T : ℝ} (hC : 0 ≤ C) {k F : ℕ}
    {tx : List ℝ} (htx : IsValidTxSeq T tx) {s : DiscSchedule k tx.length}
    (hs : ValidDiscSchedule C k F tx s) :
    discValue tx s ≤ ((discFlushes s : ℝ) + k) * (C / k) := by
  have hval : discValue tx s =
      ∑ w : Fin k, ∑ i : Fin tx.length, wStepVal tx s w i := by
    rw [discValue_eq_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact (sum_wStepVal tx s i).symm
  have hfl_card : (discFlushes s : ℝ) =
      ∑ w : Fin k,
        ((Finset.univ.filter fun i : Fin tx.length => (s i).flush w = true).card : ℝ) := by
    rw [discFlushes_eq_sum]
    push_cast
    have h1 : ∀ i : Fin tx.length,
        ((Finset.univ.filter fun w : Fin k => (s i).flush w = true).card : ℝ) =
          ∑ w : Fin k, if (s i).flush w = true then (1 : ℝ) else 0 := by
      intro i
      simp
    have h2 : ∀ w : Fin k,
        ((Finset.univ.filter fun i : Fin tx.length => (s i).flush w = true).card : ℝ) =
          ∑ i : Fin tx.length, if (s i).flush w = true then (1 : ℝ) else 0 := by
      intro w
      simp
    simp_rw [h1, h2]
    exact Finset.sum_comm
  rw [hval]
  have hper_w : ∀ w : Fin k,
      (∑ i : Fin tx.length, wStepVal tx s w i) ≤
        (((Finset.univ.filter fun i : Fin tx.length => (s i).flush w = true).card : ℝ) + 1) *
          (C / (k : ℝ)) := by
    intro w
    have hinv := discStateAt_invariants hC htx hs le_rfl w
    have hfilt : (Finset.univ.filter fun i : Fin tx.length => i.val < tx.length) = Finset.univ := by
      ext i
      simp
    have hbal := hinv.2.2.1
    rw [hfilt] at hbal
    have hfl_le : (∑ i : Fin tx.length, wFlushAmt C k F tx s w i) ≤
        ((Finset.univ.filter fun i : Fin tx.length => (s i).flush w = true).card : ℝ) *
          (C / (k : ℝ)) := by
      calc
        ∑ i : Fin tx.length, wFlushAmt C k F tx s w i
          = ∑ i : Fin tx.length with (s i).flush w = true, wFlushAmt C k F tx s w i := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro i _ hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hf : (s i).flush w = false := by
              cases h : (s i).flush w
              · rfl
              · exact absurd h hi
            simp [wFlushAmt, hf]
        _ ≤ ∑ _i : Fin tx.length with (s _i).flush w = true, (C / (k : ℝ)) := by
            apply Finset.sum_le_sum
            intro i _
            unfold wFlushAmt
            rw [discRemAfterSettle_eq]
            have hinv_i := (discStateAt_invariants hC htx hs i.isLt.le w).1
            have hvi := validDiscAction_iff.mp ((validDiscSchedule_iff.mp hs) i)
            split_ifs with hfl hset
            · linarith [(hvi.1 w hset).2]
            · linarith [hinv_i.1]
            · positivity
        _ = ((Finset.univ.filter fun i : Fin tx.length => (s i).flush w = true).card : ℝ) *
              (C / (k : ℝ)) := by simp
    linarith [hinv.1.1]
  calc
    ∑ w : Fin k, ∑ i : Fin tx.length, wStepVal tx s w i
      ≤ ∑ w : Fin k,
          (((Finset.univ.filter fun i : Fin tx.length => (s i).flush w = true).card : ℝ) + 1) *
            (C / (k : ℝ)) := Finset.sum_le_sum fun w _ => hper_w w
    _ = ((discFlushes s : ℝ) + k) * (C / k) := by
      rw [hfl_card, ← Finset.sum_mul, Finset.sum_add_distrib]
      simp

/-- Profit upper bound for any valid discrete `k`-wallet schedule (`main.tex:722-724`):
`p * V - τ * f ≤ V * (p - τ * k / C) + k * τ`. -/
theorem ValidDiscSchedule.discProfit_le_value_bound {C T p τ : ℝ} (hC : 0 < C) (hτ : 0 ≤ τ)
    {k F : ℕ} (hk : 0 < k) {tx : List ℝ} (htx : IsValidTxSeq T tx) {s : DiscSchedule k tx.length}
    (hs : ValidDiscSchedule C k F tx s) :
    discProfit p τ tx s ≤ discValue tx s * (p - τ * k / C) + k * τ := by
  have hV := hs.discValue_le_flushes_add_k_mul hC.le htx
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hck : 0 < C / (k : ℝ) := div_pos hC hkR
  have hfl : (k : ℝ) * discValue tx s / C - k ≤ (discFlushes s : ℝ) := by
    rw [sub_le_iff_le_add]
    have hdiv : discValue tx s / (C / (k : ℝ)) ≤ (discFlushes s : ℝ) + k := by
      rw [div_le_iff₀ hck]
      exact hV
    have heq : (k : ℝ) * discValue tx s / C = discValue tx s / (C / (k : ℝ)) := by
      field_simp
    linarith
  rw [discProfit_eq]
  have hmul : τ * ((k : ℝ) * discValue tx s / C - k) ≤ τ * (discFlushes s : ℝ) :=
    mul_le_mul_of_nonneg_left hfl hτ
  have heq : discValue tx s * (p - τ * k / C) + k * τ =
      p * discValue tx s - τ * ((k : ℝ) * discValue tx s / C - k) := by
    ring
  linarith

end Papers.arxiv_2406_17121

end
