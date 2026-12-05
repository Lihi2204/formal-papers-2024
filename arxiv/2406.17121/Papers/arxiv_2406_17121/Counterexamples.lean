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
public import Papers.arxiv_2406_17121.FlushAll
public import Papers.arxiv_2406_17121.FlushWhenFull

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2406_17121.GroupRoundRobin
import Papers.arxiv_2406_17121.LowerBounds

/-!
# Counterexamples for `r = 1` (`FWF` Unboundedness and Odd-`k` `FTWF`)

Formalizes the extreme-case counterexamples from Section 3.3 of Ghada Almashaqbeh, Sixia Chen,
and Alexander Russell, *"Competitive Policies for Online Collateral Maintenance"*
(`arXiv:2406.17121`):

## Main definitions

- `ftwfOddDropSchedule`, `ftwfOddDropAlg`: the odd-`k = 3` variant of `FlushTwoWhenFull` that
  pairs wallets `0` and `1` into one active pair and leaves wallet `2` unused.

## Main results

- `flushWhenFull_extreme_not_competitive`: prose remark (`main.tex:804`) — when `r = 1`,
  `FlushWhenFull` is not `α`-competitive for any `α : ℝ` (witnessed with `C = 2`, `k = 2`,
  `T = 1`, `F = 2`).
- `ftwf_odd_drop_not_competitive`, `ftwf_odd_triple_not_competitive`: Formalization-Notes
  counterexamples for Theorem 5 (`theorem: FTWF in extreme case`, `main.tex:807-810`) at odd
  `k = 3`, showing that both dropping the 3rd wallet and grouping all 3 wallets into a triple
  fail the stated `2 * (3 + 1) / 3 = 8 / 3` competitive bound.
-/

public section

namespace Papers.arxiv_2406_17121

/-! ### Prose Remark (`main.tex:804`): `FWF` Is Not Competitive at `r = 1` -/

section FWFExtremeCounterexample

/-- Prose remark (`main.tex:804`): when `r = 1`, `FlushWhenFull` is not `α`-competitive for any
`α : ℝ` (witnessed with `C = 2`, `k = 2`, `T = 1`, `F = 2`). -/
theorem flushWhenFull_extreme_not_competitive (α : ℝ) :
    ¬ IsDiscCompetitive (flushWhenFullAlg 2 2 (by omega) 1 2) α := by
  intro hcomp
  rw [isDiscCompetitive_iff] at hcomp
  rcases hcomp with ⟨B, hB⟩
  rcases exists_nat_gt (max α 0 + 1) with ⟨M, hM⟩
  have hMpos : 0 < M := by
    have : (1 : ℝ) < (M : ℝ) := by linarith [le_max_right α 0]
    exact_mod_cast (by linarith : (0 : ℝ) < (M : ℝ))
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  let ε : ℝ := 1 / (2 * (M : ℝ))
  have hε0 : 0 < ε := by positivity
  have hεlt : ε < 1 := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
    have : 2 * (M : ℝ) > 1 := by linarith
    exact (div_lt_one (by positivity)).mpr this
  let pref : List ℝ := [ε, 1, 0, ε]
  let blk : List ℝ := [ε, 1, ε, 1]
  have hpref_v : IsValidTxSeq 1 pref :=
    isValidTxSeq_cons.mpr ⟨⟨hε0.le, hεlt.le⟩, isValidTxSeq_cons.mpr ⟨⟨by norm_num, le_rfl⟩,
      isValidTxSeq_cons.mpr ⟨⟨le_rfl, by norm_num⟩,
        isValidTxSeq_cons.mpr ⟨⟨hε0.le, hεlt.le⟩, isValidTxSeq_nil 1⟩⟩⟩⟩
  have hblk_v : IsValidTxSeq 1 blk :=
    isValidTxSeq_cons.mpr ⟨⟨hε0.le, hεlt.le⟩, isValidTxSeq_cons.mpr ⟨⟨by norm_num, le_rfl⟩,
      isValidTxSeq_cons.mpr ⟨⟨hε0.le, hεlt.le⟩,
        isValidTxSeq_cons.mpr ⟨⟨by norm_num, le_rfl⟩, isValidTxSeq_nil 1⟩⟩⟩⟩
  have hblk_get_aux : ∀ (N r : ℕ) (_ : r < N) (o : ℕ) (ho : o < 4),
      (pref ++ repeatList blk N)[4 + 4 * r + o]'(by
        simp [pref, repeatList_length, blk]; omega) = blk[o]'ho := by
    intro N r hr o ho
    simp only [pref]
    rw [List.getElem_append_right (by simp; omega)]
    have hidx : 4 + 4 * r + o - 4 = 4 * r + o := by omega
    simp only [List.length_cons, List.length_nil, hidx]
    have hrep : ∀ (m r' : ℕ) (_ : r' < m),
        (repeatList blk m)[4 * r' + o]'(by rw [repeatList_length]; simp [blk]; omega) =
          blk[o]'ho := by
      intro m
      induction m with
      | zero => intro r' hr'; omega
      | succ m ihm =>
        intro r' hr'
        simp only [repeatList_succ]
        by_cases hlt : r' < m
        · rw [List.getElem_append_left (by rw [repeatList_length]; simp [blk]; omega)]
          exact ihm r' hlt
        · have heq : r' = m := by omega
          subst heq
          rw [List.getElem_append_right (by rw [repeatList_length]; simp [blk]; omega)]
          congr 1; rw [repeatList_length]; simp [blk]; omega
    exact hrep N r hr
  have hopt_blk : ∀ N : ℕ, (2 : ℝ) * (N : ℝ) ≤ discOpt 2 2 2 (pref ++ repeatList blk N) := by
    intro N
    let tx := pref ++ repeatList blk N
    have hlen_tx : tx.length = 4 + 4 * N := by simp [tx, pref, repeatList_length, blk]; ring
    let offSched : DiscSchedule 2 tx.length := fun i =>
      if i.val < 4 then DiscAction.idle 2
      else if (i.val - 4) % 4 = 1 then ⟨some 0, fun w => decide (w = 0)⟩
      else if (i.val - 4) % 4 = 3 then ⟨some 1, fun w => decide (w = 1)⟩
      else DiscAction.idle 2
    have hst : ∀ t : ℕ, t ≤ tx.length →
        (discStateAt 2 2 2 tx offSched t).rem 0 = 1 ∧
        (discStateAt 2 2 2 tx offSched t).rem 1 = 1 ∧
        (t ≥ 4 → (t - 4) % 4 = 1 → (discStateAt 2 2 2 tx offSched t).cooldown 0 = 0) ∧
        (t ≥ 4 → (t - 4) % 4 = 3 → (discStateAt 2 2 2 tx offSched t).cooldown 1 = 0) ∧
        (discStateAt 2 2 2 tx offSched t).cooldown 0 ≤
          (if t < 4 then 0 else if (t - 4) % 4 = 2 then 2 else if (t - 4) % 4 = 3 then 1 else 0) ∧
        (discStateAt 2 2 2 tx offSched t).cooldown 1 ≤
          (if t ≤ 4 then 0
            else if (t - 4) % 4 = 0 then 2 else if (t - 4) % 4 = 1 then 1 else 0) := by
      intro t
      induction t with
      | zero =>
        intro _
        simp only [discStateAt_zero, discInit_rem, discInit_cooldown]
        refine ⟨by norm_num, by norm_num, fun h => by omega, fun h => by omega,
          by simp, by simp⟩
      | succ t ih =>
        intro ht
        rcases ih (by omega) with ⟨hr0, hr1, _, _, hc0, hc1⟩
        simp only [discStateAt_succ_of_lt 2 2 2 offSched (by omega : t < tx.length),
          discStep_rem, discStep_cooldown, discRemAfterSettle_eq, hr0, hr1]
        by_cases ht4 : t < 4
        · have hact : offSched ⟨t, by omega⟩ = DiscAction.idle 2 := by
            simp only [offSched, ht4, ↓reduceIte]
          rw [hact]
          simp only [DiscAction.idle_flush, Bool.false_eq_true, DiscAction.idle_settle,
            reduceCtorEq, ↓reduceIte]
          refine ⟨trivial, trivial, fun h1 h2 => by omega, fun h1 h2 => by omega, ?_, ?_⟩
          · split_ifs at hc0 ⊢ <;> omega
          · split_ifs at hc1 ⊢ <;> omega
        · have hmod : (t - 4) % 4 = 0 ∨ (t - 4) % 4 = 1 ∨ (t - 4) % 4 = 2 ∨ (t - 4) % 4 = 3 := by
            omega
          rcases hmod with hm0 | hm1 | hm2 | hm3
          · have hact : offSched ⟨t, by omega⟩ = DiscAction.idle 2 := by
              simp only [offSched, ht4, hm0, zero_ne_one, OfNat.zero_ne_ofNat, ↓reduceIte]
            rw [hact]
            simp only [DiscAction.idle_flush, Bool.false_eq_true, DiscAction.idle_settle,
              reduceCtorEq, ↓reduceIte]
            have h1 : (t + 1 - 4) % 4 = 1 := by omega
            refine ⟨trivial, trivial, fun _ _ => ?_, fun _ h => by omega, ?_, ?_⟩
            · split_ifs at hc0 <;> omega
            · split_ifs at hc0 ⊢ <;> omega
            · split_ifs at hc1 ⊢ <;> omega
          · have hact : offSched ⟨t, by omega⟩ = ⟨some 0, fun w => decide (w = 0)⟩ := by
              simp only [offSched, ht4, hm1, ↓reduceIte]
            rw [hact]
            simp only [decide_true, (by decide : decide ((1 : Fin 2) = 0) = false),
              Bool.false_eq_true, Option.some.injEq, zero_ne_one, ↓reduceIte]
            have h2 : (t + 1 - 4) % 4 = 2 := by omega
            refine ⟨by norm_num, trivial, fun _ h => by omega, fun _ h => by omega, ?_, ?_⟩
            · split_ifs at hc0 ⊢ <;> omega
            · split_ifs at hc1 ⊢ <;> omega
          · have hact : offSched ⟨t, by omega⟩ = DiscAction.idle 2 := by
              simp only [offSched, ht4, hm2, (by decide : ¬(2 = 1)), (by decide : ¬(2 = 3)),
                ↓reduceIte]
            rw [hact]
            simp only [DiscAction.idle_flush, Bool.false_eq_true, DiscAction.idle_settle,
              reduceCtorEq, ↓reduceIte]
            have h3 : (t + 1 - 4) % 4 = 3 := by omega
            refine ⟨trivial, trivial, fun _ h => by omega, fun _ _ => ?_, ?_, ?_⟩
            · split_ifs at hc1 <;> omega
            · split_ifs at hc0 ⊢ <;> omega
            · split_ifs at hc1 ⊢ <;> omega
          · have hact : offSched ⟨t, by omega⟩ = ⟨some 1, fun w => decide (w = 1)⟩ := by
              simp only [offSched, ht4, hm3, (by decide : ¬(3 = 1)), ↓reduceIte]
            rw [hact]
            simp only [(by decide : decide ((0 : Fin 2) = 1) = false), decide_true,
              Bool.false_eq_true, Option.some.injEq, one_ne_zero, ↓reduceIte]
            have h0 : (t + 1 - 4) % 4 = 0 := by omega
            refine ⟨trivial, by norm_num, fun _ h => by omega, fun _ h => by omega, ?_, ?_⟩
            · split_ifs at hc0 ⊢ <;> omega
            · split_ifs at hc1 ⊢ <;> omega
    have hvalid : ValidDiscSchedule 2 2 2 tx offSched := by
      rw [validDiscSchedule_iff]
      intro t
      rcases hst t.val t.isLt.le with ⟨hr0, hr1, hc0, hc1, _, _⟩
      rw [validDiscAction_iff]
      dsimp only [offSched]
      by_cases ht4 : t.val < 4
      · rw [ite_eq_left ht4]
        exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · have hltN : (t.val - 4) / 4 < N := by have := t.isLt; omega
        by_cases hm1 : (t.val - 4) % 4 = 1
        · rw [ite_eq_right ht4, ite_eq_left hm1]
          have htx_eq : tx[t] = 1 := by
            have h1 := hblk_get_aux N ((t.val - 4) / 4) hltN 1 (by decide)
            have heq : 4 + 4 * ((t.val - 4) / 4) + 1 = t.val := by omega
            simpa [tx, heq, blk] using h1
          rw [htx_eq]
          refine ⟨fun w hw => ?_, fun w hw => ?_⟩
          · simp only [Option.some.injEq] at hw; subst hw
            exact ⟨hc0 (by omega) hm1, by linarith⟩
          · simp only [decide_eq_true_eq] at hw; subst hw
            exact hc0 (by omega) hm1
        · by_cases hm3 : (t.val - 4) % 4 = 3
          · rw [ite_eq_right ht4, ite_eq_right hm1, ite_eq_left hm3]
            have htx_eq : tx[t] = 1 := by
              have h1 := hblk_get_aux N ((t.val - 4) / 4) hltN 3 (by decide)
              have heq : 4 + 4 * ((t.val - 4) / 4) + 3 = t.val := by omega
              simpa [tx, heq, blk] using h1
            rw [htx_eq]
            refine ⟨fun w hw => ?_, fun w hw => ?_⟩
            · simp only [Option.some.injEq] at hw; subst hw
              exact ⟨hc1 (by omega) hm3, by linarith⟩
            · simp only [decide_eq_true_eq] at hw; subst hw
              exact hc1 (by omega) hm3
          · rw [ite_eq_right ht4, ite_eq_right hm1, ite_eq_right hm3]
            exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
    have hval_ge : (2 : ℝ) * (N : ℝ) ≤ discValue tx offSched := by
      let S : Finset (Fin tx.length) :=
        Finset.univ.image (fun p : Fin N × Fin 2 =>
          (⟨4 + 4 * p.1.val + (if p.2.val = 0 then 1 else 3), by
            have := p.1.isLt; split_ifs <;> omega⟩ : Fin tx.length))
      have hsub : ∑ i ∈ S, discStepVal tx offSched i ≤ discValue tx offSched := by
        rw [discValue_eq_sum]
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro i _ _
        exact discStepVal_nonneg
          (isValidTxSeq_append.mpr ⟨hpref_v, isValidTxSeq_repeatList hblk_v N⟩) offSched i
      have hS_eq : ∑ i ∈ S, discStepVal tx offSched i = (2 : ℝ) * (N : ℝ) := by
        rw [Finset.sum_image]
        · have hterm : ∀ p : Fin N × Fin 2,
              discStepVal tx offSched ⟨4 + 4 * p.1.val + (if p.2.val = 0 then 1 else 3), by
                have := p.1.isLt; split_ifs <;> omega⟩ = 1 := by
            rintro ⟨r, b⟩
            fin_cases b
            · have htx1 := hblk_get_aux N r.val r.isLt 1 (by decide)
              have hset : (offSched ⟨4 + 4 * r.val + 1, by have := r.isLt; omega⟩).settle =
                  some 0 := by
                simp only [offSched]
                rw [ite_eq_right (by omega), ite_eq_left (by omega)]
              simpa [tx, blk] using (discStepVal_of_some hset).trans htx1
            · have htx3 := hblk_get_aux N r.val r.isLt 3 (by decide)
              have hset : (offSched ⟨4 + 4 * r.val + 3, by have := r.isLt; omega⟩).settle =
                  some 1 := by
                simp only [offSched]
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
              simpa [tx, blk] using (discStepVal_of_some hset).trans htx3
          simp_rw [hterm]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
        · rintro ⟨r₁, b₁⟩ _ ⟨r₂, b₂⟩ _ heq
          have hv := congrArg Fin.val heq
          dsimp only at hv
          fin_cases b₁ <;> fin_cases b₂ <;> simp at hv ⊢ <;> omega
      linarith
    exact hval_ge.trans (discValue_le_discOpt hvalid)
  have hfwf_val : ∀ N : ℕ,
      discValue (pref ++ repeatList blk N)
          ((flushWhenFullAlg 2 2 (by omega) 1 2).run (pref ++ repeatList blk N)) ≤
        1 + 2 * ε + (2 * (N : ℝ)) * ε := by
    intro N
    let tx := pref ++ repeatList blk N
    have hlen_tx : tx.length = 4 + 4 * N := by simp [tx, pref, repeatList_length, blk]; ring
    rw [flushWhenFullAlg_run]
    let hm : 0 < 2 := by omega
    let hd : 0 < 1 := Nat.zero_lt_one
    let hkm : 2 * 1 = 2 := mul_one 2
    have hgw0 : groupWallet hkm 0 0 = 0 :=
      Fin.ext (by simpa using groupWallet_div hkm hd 0 0)
    have hgw1 : groupWallet hkm 1 0 = 1 :=
      Fin.ext (by simpa using groupWallet_div hkm hd 1 0)
    have hpref_get : ∀ i : ℕ, (hi : i < 4) → tx[i]'(by omega) = pref[i]'hi := by
      intro i hi
      simp only [tx]
      rw [List.getElem_append_left (by simpa [pref] using hi)]
    have hst4 :
        (groupRRState 2 2 hm hd hkm tx 4).disc.rem 0 = 1 ∧
        (groupRRState 2 2 hm hd hkm tx 4).disc.rem 1 = 1 ∧
        (groupRRState 2 2 hm hd hkm tx 4).disc.cooldown 0 = 0 ∧
        (groupRRState 2 2 hm hd hkm tx 4).disc.cooldown 1 = 2 ∧
        (groupRRState 2 2 hm hd hkm tx 4).idx = 2 := by
      have hs0 : (groupRRState 2 2 hm hd hkm tx 0).disc.rem 0 = 1 ∧
          (groupRRState 2 2 hm hd hkm tx 0).disc.rem 1 = 1 ∧
          (groupRRState 2 2 hm hd hkm tx 0).disc.cooldown 0 = 0 ∧
          (groupRRState 2 2 hm hd hkm tx 0).disc.cooldown 1 = 0 ∧
          (groupRRState 2 2 hm hd hkm tx 0).idx = 0 := by
        simp only [groupRRState_zero, discInit_rem, discInit_cooldown]
        exact ⟨by norm_num, by norm_num, trivial, trivial, trivial⟩
      have hs1 : (groupRRState 2 2 hm hd hkm tx 1).disc.rem 0 = 1 - ε ∧
          (groupRRState 2 2 hm hd hkm tx 1).disc.rem 1 = 1 ∧
          (groupRRState 2 2 hm hd hkm tx 1).disc.cooldown 0 = 0 ∧
          (groupRRState 2 2 hm hd hkm tx 1).disc.cooldown 1 = 0 ∧
          (groupRRState 2 2 hm hd hkm tx 1).idx = 0 := by
        rw [groupRRState_succ_of_lt 2 2 hm hd hkm (by omega : 0 < tx.length)]
        dsimp only
        have htx0 : tx[0]'(by omega) = ε := by rw [hpref_get 0 (by decide)]; rfl
        rw [htx0]
        have hff0 : firstFitInGroup hkm (groupRRState 2 2 hm hd hkm tx 0).disc.rem ε
            ⟨(groupRRState 2 2 hm hd hkm tx 0).idx % 2, Nat.mod_lt _ hm⟩ = some ⟨0, hd⟩ := by
          rw [firstFitInGroup_eq_some_iff]
          refine ⟨?_, fun j hj => by omega⟩
          simp only [hs0.2.2.2.2, Nat.zero_mod, Fin.mk_zero, hgw0, hs0.1]
          exact hεlt.le
        rw [groupRRDecision_of_some hm hd hkm
          (by simp [hs0.2.2.2.2, hgw0, hs0.2.2.1]) hff0]
        simp [discStep_rem, discStep_cooldown, discRemAfterSettle_eq, hs0.1, hs0.2.1,
          hs0.2.2.1, hs0.2.2.2.1, hs0.2.2.2.2, hgw0]
      have hs2 : (groupRRState 2 2 hm hd hkm tx 2).disc.rem 0 = 1 ∧
          (groupRRState 2 2 hm hd hkm tx 2).disc.rem 1 = 0 ∧
          (groupRRState 2 2 hm hd hkm tx 2).disc.cooldown 0 = 2 ∧
          (groupRRState 2 2 hm hd hkm tx 2).disc.cooldown 1 = 0 ∧
          (groupRRState 2 2 hm hd hkm tx 2).idx = 1 := by
        rw [groupRRState_succ_of_lt 2 2 hm hd hkm (by omega : 1 < tx.length)]
        dsimp only
        have htx1 : tx[1]'(by omega) = 1 := by rw [hpref_get 1 (by decide)]; rfl
        rw [htx1]
        have hff1 : firstFitInGroup hkm (groupRRState 2 2 hm hd hkm tx 1).disc.rem 1
            ⟨(groupRRState 2 2 hm hd hkm tx 1).idx % 2, Nat.mod_lt _ hm⟩ = none := by
          rw [firstFitInGroup_eq_none_iff]
          intro r; fin_cases r
          simp only [hs1.2.2.2.2, Nat.zero_mod, Fin.mk_zero, hgw0, hs1.1]; linarith
        have hho1 : (⟨((groupRRState 2 2 hm hd hkm tx 1).idx + 1) % 2, Nat.mod_lt _ hm⟩ : Fin 2) ≠
            ⟨(groupRRState 2 2 hm hd hkm tx 1).idx % 2, Nat.mod_lt _ hm⟩ ∧
            (groupRRState 2 2 hm hd hkm tx 1).disc.cooldown
              (groupWallet hkm ⟨((groupRRState 2 2 hm hd hkm tx 1).idx + 1) % 2,
                Nat.mod_lt _ hm⟩ ⟨0, hd⟩) = 0 ∧
            1 ≤ (groupRRState 2 2 hm hd hkm tx 1).disc.rem
              (groupWallet hkm ⟨((groupRRState 2 2 hm hd hkm tx 1).idx + 1) % 2,
                Nat.mod_lt _ hm⟩ ⟨0, hd⟩) := by
          simp [hs1.2.2.2.2, hgw1, hs1.2.2.2.1, hs1.2.1]
        rw [groupRRDecision_of_none_handoff hm hd hkm
          (by simp [hs1.2.2.2.2, hgw0, hs1.2.2.1]) hff1 hho1]
        simp [discStep_rem, discStep_cooldown, discRemAfterSettle_eq, hs1.2.1,
          hs1.2.2.2.1, hs1.2.2.2.2, hgw1]
      have hs3 : (groupRRState 2 2 hm hd hkm tx 3).disc.rem 0 = 1 ∧
          (groupRRState 2 2 hm hd hkm tx 3).disc.rem 1 = 0 ∧
          (groupRRState 2 2 hm hd hkm tx 3).disc.cooldown 0 = 1 ∧
          (groupRRState 2 2 hm hd hkm tx 3).disc.cooldown 1 = 0 ∧
          (groupRRState 2 2 hm hd hkm tx 3).idx = 1 := by
        rw [groupRRState_succ_of_lt 2 2 hm hd hkm (by omega : 2 < tx.length)]
        dsimp only
        have htx2 : tx[2]'(by omega) = 0 := by rw [hpref_get 2 (by decide)]; rfl
        rw [htx2]
        have hff2 : firstFitInGroup hkm (groupRRState 2 2 hm hd hkm tx 2).disc.rem 0
            ⟨(groupRRState 2 2 hm hd hkm tx 2).idx % 2, Nat.mod_lt _ hm⟩ = some ⟨0, hd⟩ := by
          rw [firstFitInGroup_eq_some_iff]
          refine ⟨?_, fun j hj => by omega⟩
          simp [hs2.2.2.2.2, hgw1, hs2.2.1]
        rw [groupRRDecision_of_some hm hd hkm (by simp [hs2.2.2.2.2, hgw1, hs2.2.2.2.1]) hff2]
        simp [discStep_rem, discStep_cooldown, discRemAfterSettle_eq, hs2.1, hs2.2.1,
          hs2.2.2.1, hs2.2.2.2.1, hs2.2.2.2.2, hgw1]
      rw [groupRRState_succ_of_lt 2 2 hm hd hkm (by omega : 3 < tx.length)]
      dsimp only
      have htx3 : tx[3]'(by omega) = ε := by rw [hpref_get 3 (by decide)]; rfl
      rw [htx3]
      have hff3 : firstFitInGroup hkm (groupRRState 2 2 hm hd hkm tx 3).disc.rem ε
          ⟨(groupRRState 2 2 hm hd hkm tx 3).idx % 2, Nat.mod_lt _ hm⟩ = none := by
        rw [firstFitInGroup_eq_none_iff]
        intro r; fin_cases r
        simpa [hs3.2.2.2.2, hgw1, hs3.2.1] using hε0
      have hnho3 : ¬ ((⟨((groupRRState 2 2 hm hd hkm tx 3).idx + 1) % 2, Nat.mod_lt _ hm⟩ : Fin 2) ≠
          ⟨(groupRRState 2 2 hm hd hkm tx 3).idx % 2, Nat.mod_lt _ hm⟩ ∧
          (groupRRState 2 2 hm hd hkm tx 3).disc.cooldown
            (groupWallet hkm ⟨((groupRRState 2 2 hm hd hkm tx 3).idx + 1) % 2,
              Nat.mod_lt _ hm⟩ ⟨0, hd⟩) = 0 ∧
          ε ≤ (groupRRState 2 2 hm hd hkm tx 3).disc.rem
            (groupWallet hkm ⟨((groupRRState 2 2 hm hd hkm tx 3).idx + 1) % 2,
              Nat.mod_lt _ hm⟩ ⟨0, hd⟩)) := by
        simp [hs3.2.2.2.2, hgw0, hs3.2.2.1]
      rw [groupRRDecision_of_none_discard hm hd hkm
        (by simp [hs3.2.2.2.2, hgw1, hs3.2.2.2.1]) hff3 hnho3]
      simp [discStep_rem, discStep_cooldown, discRemAfterSettle_eq, hs3.1,
        hs3.2.2.1, hs3.2.2.2.2]
    have hcycle : ∀ (r : ℕ) (_ : r ≤ N),
        (groupRRState 2 2 hm hd hkm tx (4 + 4 * r)).disc.rem 0 = 1 ∧
        (groupRRState 2 2 hm hd hkm tx (4 + 4 * r)).disc.rem 1 = 1 ∧
        (groupRRState 2 2 hm hd hkm tx (4 + 4 * r)).disc.cooldown 0 = 0 ∧
        (groupRRState 2 2 hm hd hkm tx (4 + 4 * r)).disc.cooldown 1 = 2 ∧
        (groupRRState 2 2 hm hd hkm tx (4 + 4 * r)).idx = 2 + 2 * r ∧
        (∀ r' : ℕ, (_ : r' < r) →
          (groupRRSchedule 2 2 hm hd hkm tx ⟨4 + 4 * r' + 1, by omega⟩).settle = none ∧
          (groupRRSchedule 2 2 hm hd hkm tx ⟨4 + 4 * r' + 3, by omega⟩).settle = none) := by
      intro r
      induction r with
      | zero => intro _; exact ⟨hst4.1, hst4.2.1, hst4.2.2.1, hst4.2.2.2.1, hst4.2.2.2.2,
          fun _ h => by omega⟩
      | succ r ih =>
        intro hr
        rcases ih (by omega) with ⟨hr0, hr1, hc0, hc1, hidx, hprev⟩
        have hlt : r < N := by omega
        have hmod0' : (2 + 2 * r) % 2 = 0 := by omega
        have hmod1' : (2 + 2 * r + 1) % 2 = 1 := by omega
        have hmod2' : (2 + 2 * r + 1 + 1) % 2 = 0 := by omega
        have ha1 : (groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 1)).disc.rem 0 = 1 - ε ∧
            (groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 1)).disc.rem 1 = 1 ∧
            (groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 1)).disc.cooldown 0 = 0 ∧
            (groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 1)).disc.cooldown 1 = 1 ∧
            (groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 1)).idx = 2 + 2 * r := by
          rw [groupRRState_succ_of_lt 2 2 hm hd hkm (by omega : 4 + 4 * r < tx.length)]
          dsimp only
          have htx0 : tx[4 + 4 * r]'(by omega) = ε := by
            have h0 : tx[4 + 4 * r + 0]'(by omega) = ε := by
              rw [hblk_get_aux N r hlt 0 (by decide)]; rfl
            simpa only [add_zero] using h0
          rw [htx0]
          have hff0 : firstFitInGroup hkm (groupRRState 2 2 hm hd hkm tx (4 + 4 * r)).disc.rem ε
              ⟨(groupRRState 2 2 hm hd hkm tx (4 + 4 * r)).idx % 2, Nat.mod_lt _ hm⟩ =
              some ⟨0, hd⟩ := by
            rw [firstFitInGroup_eq_some_iff]
            refine ⟨?_, fun j hj => by omega⟩
            simp [hidx, hmod0', hgw0, hr0, hεlt.le]
          rw [groupRRDecision_of_some hm hd hkm (by simp [hidx, hmod0', hgw0, hc0]) hff0]
          simp [discStep_rem, discStep_cooldown, discRemAfterSettle_eq, hr0, hr1, hc0, hc1, hidx,
            hmod0', hgw0]
        have htx1 : tx[4 + 4 * r + 1]'(by omega) = 1 := by
          rw [hblk_get_aux N r hlt 1 (by decide)]; rfl
        have hff1 : firstFitInGroup hkm (groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 1)).disc.rem 1
            ⟨(groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 1)).idx % 2, Nat.mod_lt _ hm⟩ = none := by
          rw [firstFitInGroup_eq_none_iff]
          intro j; fin_cases j
          simp only [ha1.2.2.2.2, hmod0', Fin.mk_zero, hgw0, ha1.1]; linarith
        have hnho1 : ¬ ((⟨((groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 1)).idx + 1) % 2,
              Nat.mod_lt _ hm⟩ : Fin 2) ≠
            ⟨(groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 1)).idx % 2, Nat.mod_lt _ hm⟩ ∧
            (groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 1)).disc.cooldown
              (groupWallet hkm ⟨((groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 1)).idx + 1) % 2,
                Nat.mod_lt _ hm⟩ ⟨0, hd⟩) = 0 ∧
            1 ≤ (groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 1)).disc.rem
              (groupWallet hkm ⟨((groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 1)).idx + 1) % 2,
                Nat.mod_lt _ hm⟩ ⟨0, hd⟩)) := by
          simp [ha1.2.2.2.2, hmod1', hgw1, ha1.2.2.2.1]
        have hdisc1 :
            (groupRRSchedule 2 2 hm hd hkm tx ⟨4 + 4 * r + 1, by omega⟩).settle = none := by
          rw [groupRRSchedule_apply]
          simp only [Fin.getElem_fin, htx1]
          rw [groupRRDecision_of_none_discard hm hd hkm
            (by simp [ha1.2.2.2.2, hmod0', hgw0, ha1.2.2.1]) hff1 hnho1]
        have ha2 : (groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 2)).disc.rem 0 = 1 ∧
            (groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 2)).disc.rem 1 = 1 ∧
            (groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 2)).disc.cooldown 0 = 2 ∧
            (groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 2)).disc.cooldown 1 = 0 ∧
            (groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 2)).idx = 2 + 2 * r + 1 := by
          rw [show 4 + 4 * r + 2 = (4 + 4 * r + 1) + 1 by omega,
            groupRRState_succ_of_lt 2 2 hm hd hkm (by omega : 4 + 4 * r + 1 < tx.length)]
          dsimp only
          rw [htx1, groupRRDecision_of_none_discard hm hd hkm
            (by simp [ha1.2.2.2.2, hmod0', hgw0, ha1.2.2.1]) hff1 hnho1]
          simp [discStep_rem, discStep_cooldown, discRemAfterSettle_eq, ha1.2.1,
            ha1.2.2.2.1, ha1.2.2.2.2, hmod0']
        have ha3 : (groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 3)).disc.rem 0 = 1 ∧
            (groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 3)).disc.rem 1 = 1 - ε ∧
            (groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 3)).disc.cooldown 0 = 1 ∧
            (groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 3)).disc.cooldown 1 = 0 ∧
            (groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 3)).idx = 2 + 2 * r + 1 := by
          rw [show 4 + 4 * r + 3 = (4 + 4 * r + 2) + 1 by omega,
            groupRRState_succ_of_lt 2 2 hm hd hkm (by omega : 4 + 4 * r + 2 < tx.length)]
          dsimp only
          have htx2 : tx[4 + 4 * r + 2]'(by omega) = ε := by
            rw [hblk_get_aux N r hlt 2 (by decide)]; rfl
          rw [htx2]
          have hff2 : firstFitInGroup hkm (groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 2)).disc.rem ε
              ⟨(groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 2)).idx % 2, Nat.mod_lt _ hm⟩ =
              some ⟨0, hd⟩ := by
            rw [firstFitInGroup_eq_some_iff]
            refine ⟨?_, fun j hj => by omega⟩
            simp [ha2.2.2.2.2, hmod1', hgw1, ha2.2.1, hεlt.le]
          rw [groupRRDecision_of_some hm hd hkm
            (by simp [ha2.2.2.2.2, hmod1', hgw1, ha2.2.2.2.1]) hff2]
          simp [discStep_rem, discStep_cooldown, discRemAfterSettle_eq, ha2.1, ha2.2.1,
            ha2.2.2.1, ha2.2.2.2.1, ha2.2.2.2.2, hmod1', hgw1]
        have htx3 : tx[4 + 4 * r + 3]'(by omega) = 1 := by
          rw [hblk_get_aux N r hlt 3 (by decide)]; rfl
        have hff3 : firstFitInGroup hkm (groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 3)).disc.rem 1
            ⟨(groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 3)).idx % 2, Nat.mod_lt _ hm⟩ = none := by
          rw [firstFitInGroup_eq_none_iff]
          intro j; fin_cases j
          simp only [ha3.2.2.2.2, hmod1', Fin.mk_one, Fin.mk_zero, hgw1, ha3.2.1]; linarith
        have hnho3 : ¬ ((⟨((groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 3)).idx + 1) % 2,
              Nat.mod_lt _ hm⟩ : Fin 2) ≠
            ⟨(groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 3)).idx % 2, Nat.mod_lt _ hm⟩ ∧
            (groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 3)).disc.cooldown
              (groupWallet hkm ⟨((groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 3)).idx + 1) % 2,
                Nat.mod_lt _ hm⟩ ⟨0, hd⟩) = 0 ∧
            1 ≤ (groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 3)).disc.rem
              (groupWallet hkm ⟨((groupRRState 2 2 hm hd hkm tx (4 + 4 * r + 3)).idx + 1) % 2,
                Nat.mod_lt _ hm⟩ ⟨0, hd⟩)) := by
          simp [ha3.2.2.2.2, hmod2', hgw0, ha3.2.2.1]
        have hdisc3 :
            (groupRRSchedule 2 2 hm hd hkm tx ⟨4 + 4 * r + 3, by omega⟩).settle = none := by
          rw [groupRRSchedule_apply]
          simp only [Fin.getElem_fin, htx3]
          rw [groupRRDecision_of_none_discard hm hd hkm
            (by simp [ha3.2.2.2.2, hmod1', hgw1, ha3.2.2.2.1]) hff3 hnho3]
        have ha4 : (groupRRState 2 2 hm hd hkm tx (4 + 4 * (r + 1))).disc.rem 0 = 1 ∧
            (groupRRState 2 2 hm hd hkm tx (4 + 4 * (r + 1))).disc.rem 1 = 1 ∧
            (groupRRState 2 2 hm hd hkm tx (4 + 4 * (r + 1))).disc.cooldown 0 = 0 ∧
            (groupRRState 2 2 hm hd hkm tx (4 + 4 * (r + 1))).disc.cooldown 1 = 2 ∧
            (groupRRState 2 2 hm hd hkm tx (4 + 4 * (r + 1))).idx = 2 + 2 * (r + 1) := by
          rw [show 4 + 4 * (r + 1) = (4 + 4 * r + 3) + 1 by omega,
            groupRRState_succ_of_lt 2 2 hm hd hkm (by omega : 4 + 4 * r + 3 < tx.length)]
          dsimp only
          rw [htx3, groupRRDecision_of_none_discard hm hd hkm
            (by simp [ha3.2.2.2.2, hmod1', hgw1, ha3.2.2.2.1]) hff3 hnho3]
          simp [discStep_rem, discStep_cooldown, discRemAfterSettle_eq, ha3.1,
            ha3.2.2.1, ha3.2.2.2.2, hmod1']
          omega
        refine ⟨ha4.1, ha4.2.1, ha4.2.2.1, ha4.2.2.2.1, ha4.2.2.2.2, fun r' hr' => ?_⟩
        by_cases heq : r' = r
        · subst heq; exact ⟨hdisc1, hdisc3⟩
        · exact hprev r' (by omega)
    have hdiscs := (hcycle N le_rfl).2.2.2.2.2
    have htx_v : IsValidTxSeq 1 tx :=
      isValidTxSeq_append.mpr ⟨hpref_v, isValidTxSeq_repeatList hblk_v N⟩
    have hslot_ub : ∀ i : Fin tx.length,
        discStepVal tx (groupRRSchedule 2 2 hm hd hkm tx) i ≤
          if i.val < 4 then tx[i]
          else if (i.val - 4) % 2 = 0 then ε else 0 := by
      intro i
      by_cases hi4 : i.val < 4
      · rw [ite_eq_left hi4]; exact discStepVal_le_tx htx_v _ i
      · rw [ite_eq_right hi4]
        let r := (i.val - 4) / 4
        have hr : r < N := by omega
        have hrem : (i.val - 4) % 4 = 0 ∨ (i.val - 4) % 4 = 1 ∨
            (i.val - 4) % 4 = 2 ∨ (i.val - 4) % 4 = 3 := by omega
        rcases hrem with h0 | h1 | h2 | h3
        · rw [ite_eq_left (by omega)]
          have htx_i : tx[i] = ε := by
            have := hblk_get_aux N r hr 0 (by decide)
            have heq : 4 + 4 * r + 0 = i.val := by omega
            simpa [tx, heq, blk] using this
          rw [← htx_i]; exact discStepVal_le_tx htx_v _ i
        · rw [ite_eq_right (by omega)]
          have hieq : i = ⟨4 + 4 * r + 1, by omega⟩ := Fin.ext (by dsimp only [r]; omega)
          rw [hieq, discStepVal_of_none (hdiscs r hr).1]
        · rw [ite_eq_left (by omega)]
          have htx_i : tx[i] = ε := by
            have := hblk_get_aux N r hr 2 (by decide)
            have heq : 4 + 4 * r + 2 = i.val := by omega
            simpa [tx, heq, blk] using this
          rw [← htx_i]; exact discStepVal_le_tx htx_v _ i
        · rw [ite_eq_right (by omega)]
          have hieq : i = ⟨4 + 4 * r + 3, by omega⟩ := Fin.ext (by dsimp only [r]; omega)
          rw [hieq, discStepVal_of_none (hdiscs r hr).2]
    have hsum_le : discValue tx (groupRRSchedule 2 2 hm hd hkm tx) ≤
        ∑ i : Fin tx.length,
          if i.val < 4 then tx[i] else if (i.val - 4) % 2 = 0 then ε else 0 := by
      rw [discValue_eq_sum]
      exact Finset.sum_le_sum fun i _ => hslot_ub i
    have hsplit_sum : (∑ i : Fin tx.length,
          if i.val < 4 then tx[i] else if (i.val - 4) % 2 = 0 then ε else 0) =
        (∑ i : Fin tx.length with i.val < 4, tx[i]) +
        (∑ i : Fin tx.length with 4 ≤ i.val ∧ (i.val - 4) % 2 = 0, ε) := by
      have h1 : (∑ i : Fin tx.length,
            if i.val < 4 then tx[i] else if (i.val - 4) % 2 = 0 then ε else 0) =
          (∑ i : Fin tx.length with i.val < 4,
            if i.val < 4 then tx[i] else if (i.val - 4) % 2 = 0 then ε else 0) +
          (∑ i : Fin tx.length with ¬(i.val < 4),
            if i.val < 4 then tx[i] else if (i.val - 4) % 2 = 0 then ε else 0) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [h1]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [ite_eq_left hi]
      · rw [Finset.sum_filter]
        symm
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h4 : i.val < 4
        · simp [h4]
        · have hle : 4 ≤ i.val := by omega
          simp [h4, hle]
    have hpref_sum : (∑ i : Fin tx.length with i.val < 4, tx[i]) = 1 + 2 * ε := by
      have hbij : (Finset.univ.filter fun i : Fin tx.length => i.val < 4) =
          Finset.univ.image (fun j : Fin 4 => (⟨j.val, by omega⟩ : Fin tx.length)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt⟩
      rw [hbij, Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))]
      rw [Fin.sum_univ_four]
      have h0 : tx[0]'(by omega) = ε := by rw [hpref_get 0 (by decide)]; rfl
      have h1 : tx[1]'(by omega) = 1 := by rw [hpref_get 1 (by decide)]; rfl
      have h2 : tx[2]'(by omega) = 0 := by rw [hpref_get 2 (by decide)]; rfl
      have h3 : tx[3]'(by omega) = ε := by rw [hpref_get 3 (by decide)]; rfl
      change tx[0]'(by omega) + tx[1]'(by omega) + tx[2]'(by omega) + tx[3]'(by omega) = 1 + 2 * ε
      rw [h0, h1, h2, h3]
      ring
    have heven_card : (Finset.univ.filter fun i : Fin tx.length =>
        4 ≤ i.val ∧ (i.val - 4) % 2 = 0).card = 2 * N := by
      have hbij : (Finset.univ.filter fun i : Fin tx.length =>
            4 ≤ i.val ∧ (i.val - 4) % 2 = 0) =
          Finset.univ.image (fun j : Fin (2 * N) =>
            (⟨4 + 2 * j.val, by have := j.isLt; omega⟩ : Fin tx.length)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨(i.val - 4) / 2, by have := i.isLt; omega⟩, Fin.ext (by dsimp only; omega)⟩
        · rintro ⟨j, hj⟩; rw [← hj]; exact ⟨by simp, by simp⟩
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b h; have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega)
    rw [hsplit_sum, hpref_sum, Finset.sum_const, heven_card, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_ofNat] at hsum_le
    linarith
  rcases exists_nat_gt ((max α 0 * (1 + 2 * ε) + B) + 1) with ⟨N, hN⟩
  have htx_v := isValidTxSeq_append.mpr ⟨hpref_v, isValidTxSeq_repeatList hblk_v N⟩
  have h1 := hB (pref ++ repeatList blk N) htx_v
  have h2 := hopt_blk N
  have h3 := hfwf_val N
  have hnonneg : 0 ≤ discValue (pref ++ repeatList blk N)
      ((flushWhenFullAlg 2 2 (by omega) 1 2).run (pref ++ repeatList blk N)) :=
    discValue_nonneg htx_v _
  have h4 : α * discValue (pref ++ repeatList blk N)
      ((flushWhenFullAlg 2 2 (by omega) 1 2).run (pref ++ repeatList blk N)) ≤
      max α 0 * (1 + 2 * ε + 2 * (N : ℝ) * ε) := by
    have ha := mul_le_mul_of_nonneg_right (le_max_left α 0) hnonneg
    have hb := mul_le_mul_of_nonneg_left h3 (le_max_right α 0)
    linarith
  have h5 : max α 0 * (2 * ε) ≤ 1 := by
    have : max α 0 * (2 * ε) = max α 0 / (M : ℝ) := by
      simp only [ε]; have : (M : ℝ) ≠ 0 := hMR.ne'; field_simp
    rw [this, div_le_one hMR]
    linarith
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h6 : max α 0 * (2 * (N : ℝ) * ε) ≤ (N : ℝ) := by
    have := mul_le_mul_of_nonneg_left h5 hN0
    linarith
  linarith

end FWFExtremeCounterexample

/-! ### Formalization-Notes Counterexamples for Theorem 5 at Odd `k = 3` -/

section OddFTWFCounterexamples

/-- Odd-`k = 3` variant of `FTWF` that pairs wallets `0` and `1` into one active pair (using
first-fit within the pair and flushing both when neither fits) and leaves wallet `2` unused. -/
noncomputable def ftwfOddDropSchedule (C : ℝ) (F : ℕ) (tx : List ℝ) : DiscSchedule 3 tx.length :=
  fun t =>
    let a := flushAllSchedule (2 * C / 3) 2 F (by omega) tx t
    ⟨a.settle.map (fun w => ⟨w.val, by omega⟩),
      fun w => if h : w.val < 2 then a.flush ⟨w.val, h⟩ else false⟩

/-- Online 3-wallet algorithm packaging `ftwfOddDropSchedule` (used for the odd-`k = 3`
Formalization-Notes counterexample to Theorem 5 without `Even k`). -/
noncomputable def ftwfOddDropAlg (C T : ℝ) (F : ℕ) : OnlineDiscAlg C 3 T F where
  run := ftwfOddDropSchedule C F
  valid := fun tx _ => by
    have hsync : ∀ t : ℕ, t ≤ tx.length →
        ∀ w : Fin 2,
          (discStateAt C 3 F tx (ftwfOddDropSchedule C F tx) t).rem ⟨w.val, by omega⟩ =
            (flushAllState (2 * C / 3) 2 F (by omega) tx t).rem w ∧
          (discStateAt C 3 F tx (ftwfOddDropSchedule C F tx) t).cooldown ⟨w.val, by omega⟩ =
            (flushAllState (2 * C / 3) 2 F (by omega) tx t).cooldown w := by
      intro t
      induction t with
      | zero =>
        intro _ w
        simp only [discStateAt_zero, flushAllState_zero, discInit_rem, discInit_cooldown]
        exact ⟨by ring, trivial⟩
      | succ t ih =>
        intro ht w
        rcases ih (by omega) w with ⟨hr, hc⟩
        rw [discStateAt_succ_of_lt C 3 F _ (by omega : t < tx.length),
          flushAllState_succ_of_lt (2 * C / 3) 2 F (by omega) (by omega : t < tx.length),
          discStep_rem, discStep_cooldown, discStep_rem, discStep_cooldown]
        have hfa_act : flushAllAction (by omega : 0 < 2)
              (flushAllState (2 * C / 3) 2 F (by omega) tx t) tx[t] =
            flushAllSchedule (2 * C / 3) 2 F (by omega) tx ⟨t, by omega⟩ :=
          (flushAllSchedule_apply (2 * C / 3) 2 F (by omega) tx ⟨t, by omega⟩).symm
        rw [hfa_act]
        simp only [ftwfOddDropSchedule, w.isLt, ↓reduceDIte]
        split_ifs with hfl
        · exact ⟨by ring, rfl⟩
        · rw [discRemAfterSettle_eq, discRemAfterSettle_eq, hr, hc]
          cases hset : (flushAllSchedule (2 * C / 3) 2 F (by omega) tx ⟨t, by omega⟩).settle with
          | none => simp
          | some u =>
            by_cases hu : u = w
            · subst hu; simp
            · have hne : (⟨u.val, by omega⟩ : Fin 3) ≠ ⟨w.val, by omega⟩ :=
                fun h => hu (Fin.ext (by simpa using congrArg Fin.val h))
              simp [hu, hne]
    rw [validDiscSchedule_iff]
    intro t
    have hfa := validDiscAction_iff.mp
      ((validDiscSchedule_iff.mp (flushAllSchedule_valid (2 * C / 3) 2 F (by omega) tx)) t)
    rw [flushAllState_eq_discStateAt (2 * C / 3) 2 F (by omega) tx t.isLt.le] at hfa
    rw [validDiscAction_iff]
    simp only [ftwfOddDropSchedule]
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · cases hset : (flushAllSchedule (2 * C / 3) 2 F (by omega) tx t).settle with
      | none => rw [hset] at hw; simp at hw
      | some u =>
        rw [hset] at hw
        simp only [Option.map_some, Option.some.injEq] at hw
        subst hw
        have ⟨h1, h2⟩ := hsync t.val t.isLt.le u
        have ⟨hc, hr⟩ := hfa.1 u hset
        exact ⟨by omega, by linarith⟩
    · split_ifs at hw with hlt
      have ⟨_, h2⟩ := hsync t.val t.isLt.le ⟨w.val, hlt⟩
      have hc := hfa.2 ⟨w.val, hlt⟩ hw
      have hweq : (⟨w.val, by omega⟩ : Fin 3) = w := Fin.ext rfl
      rw [hweq] at h2
      omega
  online := fun tx₁ tx₂ t h₁ h₂ htx₁ htx₂ htake => by
    have honl := (flushAllAlg (2 * C / 3) 2 (by omega) T F).online tx₁ tx₂ t h₁ h₂ htx₁ htx₂ htake
    rw [flushAllAlg_run, flushAllAlg_run] at honl
    simp only [ftwfOddDropSchedule, honl]

/-- Counterexample for Theorem 5 (`main.tex:807-810`) at odd `k = 3` (dropping the 3rd wallet):
for `C = 3, k = 3, T = 1, F = 2` (`r = 1`), `ftwfOddDropAlg` fails `2 * (3 + 1) / 3 = 8 / 3`-
competitiveness (its asymptotic ratio on repeats of `[1/4, 1, 1, 1, 1, 0, 0]` is `16/5 > 8/3`). -/
theorem ftwf_odd_drop_not_competitive :
    ¬ IsDiscCompetitive (ftwfOddDropAlg 3 1 2) (2 * ((3 : ℝ) + 1) / 3) := by
  intro hcomp
  rw [isDiscCompetitive_iff] at hcomp
  rcases hcomp with ⟨B, hB⟩
  let blk : List ℝ := [1 / 4, 1, 1, 1, 1, 0, 0]
  have hblk_v : IsValidTxSeq 1 blk :=
    isValidTxSeq_cons.mpr ⟨⟨by norm_num, by norm_num⟩, isValidTxSeq_cons.mpr ⟨⟨by norm_num, le_rfl⟩,
      isValidTxSeq_cons.mpr ⟨⟨by norm_num, le_rfl⟩, isValidTxSeq_cons.mpr ⟨⟨by norm_num, le_rfl⟩,
        isValidTxSeq_cons.mpr ⟨⟨by norm_num, le_rfl⟩, isValidTxSeq_cons.mpr ⟨⟨le_rfl, by norm_num⟩,
          isValidTxSeq_cons.mpr ⟨⟨le_rfl, by norm_num⟩, isValidTxSeq_nil 1⟩⟩⟩⟩⟩⟩⟩
  let offActs : List (DiscAction 3) :=
    [DiscAction.idle 3,
      ⟨some 0, fun w => decide (w = 0)⟩,
      ⟨some 1, fun w => decide (w = 1)⟩,
      ⟨some 2, fun w => decide (w = 2)⟩,
      ⟨some 0, fun w => decide (w = 0)⟩,
      DiscAction.idle 3,
      DiscAction.idle 3]
  have hoff_len : offActs.length = blk.length := rfl
  let offSched := listToDiscSchedule offActs blk.length hoff_len
  have hoff_st : ∀ n : ℕ, n ≤ 7 →
      let st := discStateAt 3 3 2 blk offSched n
      (∀ w : Fin 3, st.rem w = 1) ∧
      st.cooldown 0 = (if n = 2 ∨ n = 5 then 2 else if n = 3 ∨ n = 6 then 1 else 0) ∧
      st.cooldown 1 = (if n = 3 then 2 else if n = 4 then 1 else 0) ∧
      st.cooldown 2 = (if n = 4 then 2 else if n = 5 then 1 else 0) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [discStateAt_zero, discInit_rem, discInit_cooldown]
      exact ⟨fun _ => by norm_num, by decide, by decide, by decide⟩
    | succ n ih =>
      intro hn
      rcases ih (by omega) with ⟨hrem, hc0, hc1, hc2⟩
      have hlen_blk : blk.length = 7 := rfl
      rw [discStateAt_succ_of_lt 3 3 2 offSched (by omega)]
      have hn' : n < 7 := by omega
      interval_cases n <;>
        refine ⟨fun w => by
          rw [discStep_rem, discRemAfterSettle_eq, hrem]
          fin_cases w <;>
            simp [offSched, listToDiscSchedule_apply, offActs, blk],
          by rw [discStep_cooldown, hc0]; simp [offSched, listToDiscSchedule_apply, offActs,
            hlen_blk],
          by rw [discStep_cooldown, hc1]; simp [offSched, listToDiscSchedule_apply, offActs,
            hlen_blk],
          by rw [discStep_cooldown, hc2]; simp [offSched, listToDiscSchedule_apply, offActs,
            hlen_blk]⟩
  have hoff_valid : ValidDiscSchedule 3 3 2 blk offSched := by
    rw [validDiscSchedule_iff]
    intro i
    rw [validDiscAction_iff]
    have hlen_blk : blk.length = 7 := rfl
    have hsi := hoff_st i.val (by have := i.isLt; omega)
    have hle1 : blk[i] ≤ 1 := hblk_v.le_max_get i
    dsimp only at hsi
    fin_cases i
    · have hact : offSched 0 = DiscAction.idle 3 := by
        simp [offSched, listToDiscSchedule_apply, offActs, hlen_blk]
      exact ⟨fun _ hw => by simp [hact] at hw, fun _ hw => by simp [hact] at hw⟩
    · have hact : offSched 1 = ⟨some 0, fun w => decide (w = 0)⟩ := by
        simp [offSched, listToDiscSchedule_apply, offActs, hlen_blk]
      exact ⟨fun w hw => by
          have : w = 0 := by simpa [hact] using hw.symm
          subst this; exact ⟨by rw [hsi.2.1]; simp, by linarith [hsi.1 0]⟩,
        fun w hw => by
          have : w = 0 := by simpa [hact] using hw
          subst this; rw [hsi.2.1]; simp⟩
    · have hact : offSched ⟨2, by omega⟩ = ⟨some 1, fun w => decide (w = 1)⟩ := by
        simp [offSched, listToDiscSchedule_apply, offActs]
      exact ⟨fun w hw => by
          have : w = 1 := by simpa [hact] using hw.symm
          subst this; exact ⟨by rw [hsi.2.2.1]; simp, by linarith [hsi.1 1]⟩,
        fun w hw => by
          have : w = 1 := by simpa [hact] using hw
          subst this; rw [hsi.2.2.1]; simp⟩
    · have hact : offSched ⟨3, by omega⟩ = ⟨some 2, fun w => decide (w = 2)⟩ := by
        simp [offSched, listToDiscSchedule_apply, offActs]
      exact ⟨fun w hw => by
          have : w = 2 := by simpa [hact] using hw.symm
          subst this; exact ⟨by rw [hsi.2.2.2]; simp, by linarith [hsi.1 2]⟩,
        fun w hw => by
          have : w = 2 := by simpa [hact] using hw
          subst this; rw [hsi.2.2.2]; simp⟩
    · have hact : offSched ⟨4, by omega⟩ = ⟨some 0, fun w => decide (w = 0)⟩ := by
        simp [offSched, listToDiscSchedule_apply, offActs]
      exact ⟨fun w hw => by
          have : w = 0 := by simpa [hact] using hw.symm
          subst this; exact ⟨by rw [hsi.2.1]; simp, by linarith [hsi.1 0]⟩,
        fun w hw => by
          have : w = 0 := by simpa [hact] using hw
          subst this; rw [hsi.2.1]; simp⟩
    · have hact : offSched ⟨5, by omega⟩ = DiscAction.idle 3 := by
        simp [offSched, listToDiscSchedule_apply, offActs]
      exact ⟨fun _ hw => by simp [hact] at hw, fun _ hw => by simp [hact] at hw⟩
    · have hact : offSched ⟨6, by omega⟩ = DiscAction.idle 3 := by
        simp [offSched, listToDiscSchedule_apply, offActs]
      exact ⟨fun _ hw => by simp [hact] at hw, fun _ hw => by simp [hact] at hw⟩
  have hoff_fresh : discStateAt 3 3 2 blk offSched blk.length = discInit 3 3 := by
    have h7 := hoff_st 7 le_rfl
    dsimp only at h7
    ext w
    · fin_cases w <;> simp [blk, discInit_rem, h7.1]
    · fin_cases w <;> simp [blk, discInit_cooldown, h7.2.1, h7.2.2.1, h7.2.2.2]
  have hoff_val : discValue blk offSched = 4 := by
    rw [discValue_eq_sum, Fin.sum_univ_def]
    simp [discStepVal_eq, offSched, listToDiscSchedule_apply, offActs, blk, List.finRange]
    norm_num
  have h23 : (2 : ℝ) * 3 / 3 = 2 := by norm_num
  have hfa_blk : ∀ N : ℕ,
      (flushAllState 2 2 2 (by omega) (repeatList blk N)
          (repeatList blk N).length = discInit 2 2) ∧
      discValue (repeatList blk N) ((ftwfOddDropAlg 3 1 2).run (repeatList blk N)) =
        (N : ℝ) * (5 / 4) := by
    intro N
    induction N with
    | zero =>
      exact ⟨by simp [flushAllState_zero], by simp [discValue_eq_sum]⟩
    | succ N ih =>
      rcases ih with ⟨ihst, ihval⟩
      let txN := repeatList blk N
      let tx1 := txN ++ blk
      have hmid : flushAllState 2 2 2 (by omega) tx1 txN.length = discInit 2 2 := by
        rw [flushAllState_take_congr 2 2 2 (by omega) txN.length (by simp [tx1]) le_rfl
          (by simp [tx1]), ihst]
      have hget_b : ∀ o : ℕ, (ho : o < 7) →
          tx1[txN.length + o]'(by simp [tx1, blk]; omega) = blk[o]'ho := by
        intro o ho; simp [tx1, List.getElem_append_right]
      have htx0 : tx1[txN.length]'(by simp [tx1, blk]) = 1 / 4 := by
        have h0 : tx1[txN.length + 0]'(by simp [tx1, blk]) = 1 / 4 := by
          rw [hget_b 0 (by decide)]; rfl
        simpa only [add_zero] using h0
      have htx1 : tx1[txN.length + 1]'(by simp [tx1, blk]) = 1 := by
        rw [hget_b 1 (by decide)]; rfl
      have htx2 : tx1[txN.length + 2]'(by simp [tx1, blk]) = 1 := by
        rw [hget_b 2 (by decide)]; rfl
      have htx5 : tx1[txN.length + 5]'(by simp [tx1, blk]) = 0 := by
        rw [hget_b 5 (by decide)]; rfl
      have htx6 : tx1[txN.length + 6]'(by simp [tx1, blk]) = 0 := by
        rw [hget_b 6 (by decide)]; rfl
      have hs0 : (flushAllState 2 2 2 (by omega) tx1 txN.length).rem 0 = 1 ∧
          (flushAllState 2 2 2 (by omega) tx1 txN.length).rem 1 = 1 ∧
          (flushAllState 2 2 2 (by omega) tx1 txN.length).cooldown 0 = 0 ∧
          (flushAllState 2 2 2 (by omega) tx1 txN.length).cooldown 1 = 0 := by
        rw [hmid]; simp only [discInit_rem, discInit_cooldown]
        exact ⟨by norm_num, by norm_num, trivial, trivial⟩
      have hff0 : firstFitWallet (flushAllState 2 2 2 (by omega) tx1 txN.length).rem (1 / 4) =
          some 0 := by
        rw [firstFitWallet_eq_some_iff]
        exact ⟨by linarith [hs0.1], fun j hj => by omega⟩
      have hact0 : flushAllAction (by omega : 0 < 2)
            (flushAllState 2 2 2 (by omega) tx1 txN.length)
            (tx1[txN.length]'(by simp [tx1, blk])) = ⟨some 0, fun _ => false⟩ := by
        rw [htx0]; exact flushAllAction_of_online_some (by omega) hs0.2.2.1 hff0
      have hs1 : (flushAllState 2 2 2 (by omega) tx1 (txN.length + 1)).rem 0 = 3 / 4 ∧
          (flushAllState 2 2 2 (by omega) tx1 (txN.length + 1)).rem 1 = 1 ∧
          (flushAllState 2 2 2 (by omega) tx1 (txN.length + 1)).cooldown 0 = 0 ∧
          (flushAllState 2 2 2 (by omega) tx1 (txN.length + 1)).cooldown 1 = 0 := by
        rw [flushAllState_succ_of_lt 2 2 2 (by omega) (by simp [tx1, blk]), hact0, htx0]
        simp [discStep_rem, discStep_cooldown, discRemAfterSettle_eq, hs0.1, hs0.2.1,
          hs0.2.2.1, hs0.2.2.2]
        norm_num
      have hff1 : firstFitWallet (flushAllState 2 2 2 (by omega) tx1 (txN.length + 1)).rem 1 =
          some 1 := by
        rw [firstFitWallet_eq_some_iff]
        refine ⟨by linarith [hs1.2.1], fun j hj => ?_⟩
        have hj0 : j = 0 := Fin.ext (by omega)
        rw [hj0, hs1.1]; norm_num
      have hact1 : flushAllAction (by omega : 0 < 2)
            (flushAllState 2 2 2 (by omega) tx1 (txN.length + 1))
            (tx1[txN.length + 1]'(by simp [tx1, blk])) = ⟨some 1, fun _ => false⟩ := by
        rw [htx1]; exact flushAllAction_of_online_some (by omega) hs1.2.2.1 hff1
      have hs2 : (flushAllState 2 2 2 (by omega) tx1 (txN.length + 2)).rem 0 = 3 / 4 ∧
          (flushAllState 2 2 2 (by omega) tx1 (txN.length + 2)).rem 1 = 0 ∧
          (flushAllState 2 2 2 (by omega) tx1 (txN.length + 2)).cooldown 0 = 0 ∧
          (flushAllState 2 2 2 (by omega) tx1 (txN.length + 2)).cooldown 1 = 0 := by
        rw [show txN.length + 2 = (txN.length + 1) + 1 by omega,
          flushAllState_succ_of_lt 2 2 2 (by omega) (by simp [tx1, blk]), hact1, htx1]
        simp [discStep_rem, discStep_cooldown, discRemAfterSettle_eq, hs1.1, hs1.2.1,
          hs1.2.2.1, hs1.2.2.2]
      have hff2 : firstFitWallet (flushAllState 2 2 2 (by omega) tx1 (txN.length + 2)).rem 1 =
          none := by
        rw [firstFitWallet_eq_none_iff]
        intro w
        fin_cases w
        · simp [hs2.1]; norm_num
        · simp [hs2.2.1]
      have hact2 : flushAllAction (by omega : 0 < 2)
            (flushAllState 2 2 2 (by omega) tx1 (txN.length + 2))
            (tx1[txN.length + 2]'(by simp [tx1, blk])) = ⟨none, fun _ => true⟩ := by
        rw [htx2]; exact flushAllAction_of_online_none (by omega) hs2.2.2.1 hff2
      have hs3 : (flushAllState 2 2 2 (by omega) tx1 (txN.length + 3)).rem 0 = 1 ∧
          (flushAllState 2 2 2 (by omega) tx1 (txN.length + 3)).rem 1 = 1 ∧
          (flushAllState 2 2 2 (by omega) tx1 (txN.length + 3)).cooldown 0 = 2 ∧
          (flushAllState 2 2 2 (by omega) tx1 (txN.length + 3)).cooldown 1 = 2 := by
        rw [show txN.length + 3 = (txN.length + 2) + 1 by omega,
          flushAllState_succ_of_lt 2 2 2 (by omega) (by simp [tx1, blk]), hact2]
        simp [discStep_rem, discStep_cooldown]
      have hact3 : flushAllAction (by omega : 0 < 2)
            (flushAllState 2 2 2 (by omega) tx1 (txN.length + 3))
            (tx1[txN.length + 3]'(by simp [tx1, blk])) = DiscAction.idle 2 :=
        flushAllAction_of_offline (by omega) (by omega : (flushAllState 2 2 2 (by omega) tx1
          (txN.length + 3)).cooldown 0 ≠ 0)
      have hs4 : (flushAllState 2 2 2 (by omega) tx1 (txN.length + 4)).rem 0 = 1 ∧
          (flushAllState 2 2 2 (by omega) tx1 (txN.length + 4)).rem 1 = 1 ∧
          (flushAllState 2 2 2 (by omega) tx1 (txN.length + 4)).cooldown 0 = 1 ∧
          (flushAllState 2 2 2 (by omega) tx1 (txN.length + 4)).cooldown 1 = 1 := by
        rw [show txN.length + 4 = (txN.length + 3) + 1 by omega,
          flushAllState_succ_of_lt 2 2 2 (by omega) (by simp [tx1, blk]), hact3]
        simp [discStep_rem, discStep_cooldown, discRemAfterSettle_eq, hs3.1, hs3.2.1,
          hs3.2.2.1, hs3.2.2.2]
      have hact4 : flushAllAction (by omega : 0 < 2)
            (flushAllState 2 2 2 (by omega) tx1 (txN.length + 4))
            (tx1[txN.length + 4]'(by simp [tx1, blk])) = DiscAction.idle 2 :=
        flushAllAction_of_offline (by omega) (by omega : (flushAllState 2 2 2 (by omega) tx1
          (txN.length + 4)).cooldown 0 ≠ 0)
      have hs5 : (flushAllState 2 2 2 (by omega) tx1 (txN.length + 5)).rem 0 = 1 ∧
          (flushAllState 2 2 2 (by omega) tx1 (txN.length + 5)).rem 1 = 1 ∧
          (flushAllState 2 2 2 (by omega) tx1 (txN.length + 5)).cooldown 0 = 0 ∧
          (flushAllState 2 2 2 (by omega) tx1 (txN.length + 5)).cooldown 1 = 0 := by
        rw [show txN.length + 5 = (txN.length + 4) + 1 by omega,
          flushAllState_succ_of_lt 2 2 2 (by omega) (by simp [tx1, blk]), hact4]
        simp [discStep_rem, discStep_cooldown, discRemAfterSettle_eq, hs4.1, hs4.2.1,
          hs4.2.2.1, hs4.2.2.2]
      have hff5 : firstFitWallet (flushAllState 2 2 2 (by omega) tx1 (txN.length + 5)).rem 0 =
          some 0 := by
        rw [firstFitWallet_eq_some_iff]
        exact ⟨by linarith [hs5.1], fun j hj => by omega⟩
      have hact5 : flushAllAction (by omega : 0 < 2)
            (flushAllState 2 2 2 (by omega) tx1 (txN.length + 5))
            (tx1[txN.length + 5]'(by simp [tx1, blk])) = ⟨some 0, fun _ => false⟩ := by
        rw [htx5]; exact flushAllAction_of_online_some (by omega) hs5.2.2.1 hff5
      have hs6 : (flushAllState 2 2 2 (by omega) tx1 (txN.length + 6)).rem 0 = 1 ∧
          (flushAllState 2 2 2 (by omega) tx1 (txN.length + 6)).rem 1 = 1 ∧
          (flushAllState 2 2 2 (by omega) tx1 (txN.length + 6)).cooldown 0 = 0 ∧
          (flushAllState 2 2 2 (by omega) tx1 (txN.length + 6)).cooldown 1 = 0 := by
        rw [show txN.length + 6 = (txN.length + 5) + 1 by omega,
          flushAllState_succ_of_lt 2 2 2 (by omega) (by simp [tx1, blk]), hact5, htx5]
        simp [discStep_rem, discStep_cooldown, discRemAfterSettle_eq, hs5.1, hs5.2.1,
          hs5.2.2.1, hs5.2.2.2]
      have hff6 : firstFitWallet (flushAllState 2 2 2 (by omega) tx1 (txN.length + 6)).rem 0 =
          some 0 := by
        rw [firstFitWallet_eq_some_iff]
        exact ⟨by linarith [hs6.1], fun j hj => by omega⟩
      have hact6 : flushAllAction (by omega : 0 < 2)
            (flushAllState 2 2 2 (by omega) tx1 (txN.length + 6))
            (tx1[txN.length + 6]'(by simp [tx1, blk])) = ⟨some 0, fun _ => false⟩ := by
        rw [htx6]; exact flushAllAction_of_online_some (by omega) hs6.2.2.1 hff6
      have hs7 : flushAllState 2 2 2 (by omega) tx1 (txN.length + 7) = discInit 2 2 := by
        rw [show txN.length + 7 = (txN.length + 6) + 1 by omega,
          flushAllState_succ_of_lt 2 2 2 (by omega) (by simp [tx1, blk]), hact6, htx6]
        ext w <;> fin_cases w <;>
          simp [discStep_rem, discStep_cooldown, discRemAfterSettle_eq, hs6.1, hs6.2.1,
            hs6.2.2.1, hs6.2.2.2, discInit_rem, discInit_cooldown]
      have hlen1 : tx1.length = txN.length + 7 := by simp [tx1, blk]
      refine ⟨(by
        rw [repeatList_succ]
        change flushAllState 2 2 2 _ tx1 tx1.length = _
        rw [hlen1]
        exact hs7), ?_⟩
      rw [repeatList_succ]
      change discValue tx1 (ftwfOddDropSchedule 3 2 tx1) = ((N + 1 : ℕ) : ℝ) * (5 / 4)
      rw [discValue_eq_sum]
      have hsplit : (∑ i : Fin tx1.length, discStepVal tx1 (ftwfOddDropSchedule 3 2 tx1) i) =
          (∑ i : Fin tx1.length with i.val < txN.length,
            discStepVal tx1 (ftwfOddDropSchedule 3 2 tx1) i) +
          (∑ i : Fin tx1.length with txN.length ≤ i.val,
            discStepVal tx1 (ftwfOddDropSchedule 3 2 tx1) i) := by
        have := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin tx1.length))
          (fun i => i.val < txN.length)
          (fun i => discStepVal tx1 (ftwfOddDropSchedule 3 2 tx1) i)).symm
        rw [this]; congr 1; apply Finset.sum_congr _ (fun _ _ => rfl); ext i; simp [not_lt]
      rw [hsplit]
      have hpart1 : (∑ i : Fin tx1.length with i.val < txN.length,
          discStepVal tx1 (ftwfOddDropSchedule 3 2 tx1) i) = (N : ℝ) * (5 / 4) := by
        rw [← ihval]
        change _ = discValue txN (ftwfOddDropSchedule 3 2 txN)
        rw [discValue_eq_sum]
        refine Finset.sum_nbij
          (fun i : Fin txN.length => (⟨i.val, by simp [tx1]; omega⟩ : Fin tx1.length))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i _ => ?_) |>.symm
        have honl := (ftwfOddDropAlg 3 1 2).online tx1 txN i.val (by simp [tx1]; omega) i.isLt
          (isValidTxSeq_append.mpr ⟨isValidTxSeq_repeatList hblk_v N, hblk_v⟩)
          (isValidTxSeq_repeatList hblk_v N)
          (by simp only [tx1]; rw [List.take_append_of_le_length (by omega)])
        rw [discStepVal_eq, discStepVal_eq]
        change (if ((ftwfOddDropAlg 3 1 2).run txN i).settle.isSome then txN[i] else 0) =
          if ((ftwfOddDropAlg 3 1 2).run tx1 ⟨i.val, by simp [tx1]; omega⟩).settle.isSome then
            tx1[i.val]'(by simp [tx1]; omega) else 0
        rw [honl]
        simp [tx1, List.getElem_append_left i.isLt]
      have hpart2 : (∑ i : Fin tx1.length with txN.length ≤ i.val,
          discStepVal tx1 (ftwfOddDropSchedule 3 2 tx1) i) = 5 / 4 := by
        have hbij : (Finset.univ.filter fun i : Fin tx1.length => txN.length ≤ i.val) =
            Finset.univ.image (fun j : Fin 7 =>
              (⟨txN.length + j.val, by simp [tx1, blk]⟩ : Fin tx1.length)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hi
            have hlt := i.isLt; simp [tx1, blk] at hlt
            exact ⟨⟨i.val - txN.length, by omega⟩, Fin.ext (by dsimp only; omega)⟩
          · rintro ⟨j, rfl⟩; simp
        rw [hbij, Finset.sum_image (fun a _ b _ h =>
          Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero,
          discStepVal_eq, ftwfOddDropSchedule, h23, flushAllSchedule_apply, Fin.getElem_fin]
        simp only [hact0, hact1, hact2, hact3, hact4, hact5, hact6,
          DiscAction.idle_settle, Option.map_some, Option.map_none, Option.isSome_some,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        simp only [htx0, htx1, htx5, htx6]
        norm_num
      rw [hpart1, hpart2, Nat.cast_succ]
      ring
  rcases exists_nat_gt ((3 / 2 : ℝ) * B + 1) with ⟨N, hN⟩
  have h1 := hB (repeatList blk N) (isValidTxSeq_repeatList hblk_v N)
  have h2 := discOpt_repeatList_ge hoff_len hoff_valid hoff_fresh N
  rw [hoff_val] at h2
  have h3 := (hfa_blk N).2
  linarith

/-- Counterexample for Theorem 5 (`main.tex:807-810`) at odd `k = 3` (grouping all 3 wallets into
one triple, which coincides with 3-wallet `FlushAll`): for `C = 3, k = 3, T = 1, F = 2` (`r = 1`),
`flushAllAlg 3 3 _ 1 2` fails `2 * (3 + 1) / 3 = 8 / 3`-competitiveness (its asymptotic ratio on
repeats of `[11/20, 11/20, 11/20, 1, 1, 1, 0, 0]` is `31/11 > 8/3`). -/
theorem ftwf_odd_triple_not_competitive :
    ¬ IsDiscCompetitive (flushAllAlg 3 3 (by omega) 1 2) (2 * ((3 : ℝ) + 1) / 3) := by
  intro hcomp
  rw [isDiscCompetitive_iff] at hcomp
  rcases hcomp with ⟨B, hB⟩
  let blk : List ℝ := [11 / 20, 11 / 20, 11 / 20, 1, 1, 1, 0, 0]
  have hblk_v : IsValidTxSeq 1 blk :=
    isValidTxSeq_cons.mpr ⟨⟨by norm_num, by norm_num⟩,
      isValidTxSeq_cons.mpr ⟨⟨by norm_num, by norm_num⟩,
        isValidTxSeq_cons.mpr ⟨⟨by norm_num, by norm_num⟩,
          isValidTxSeq_cons.mpr ⟨⟨by norm_num, le_rfl⟩,
            isValidTxSeq_cons.mpr ⟨⟨by norm_num, le_rfl⟩,
              isValidTxSeq_cons.mpr ⟨⟨by norm_num, le_rfl⟩,
                isValidTxSeq_cons.mpr ⟨⟨le_rfl, by norm_num⟩,
                  isValidTxSeq_cons.mpr ⟨⟨le_rfl, by norm_num⟩, isValidTxSeq_nil 1⟩⟩⟩⟩⟩⟩⟩⟩
  let offActs : List (DiscAction 3) :=
    [⟨some 0, fun w => decide (w = 0)⟩,
      ⟨some 1, fun w => decide (w = 1)⟩,
      ⟨some 2, fun w => decide (w = 2)⟩,
      ⟨some 0, fun w => decide (w = 0)⟩,
      ⟨some 1, fun w => decide (w = 1)⟩,
      ⟨some 2, fun w => decide (w = 2)⟩,
      DiscAction.idle 3,
      DiscAction.idle 3]
  have hoff_len : offActs.length = blk.length := rfl
  let offSched := listToDiscSchedule offActs blk.length hoff_len
  have hoff_st : ∀ n : ℕ, n ≤ 8 →
      let st := discStateAt 3 3 2 blk offSched n
      (∀ w : Fin 3, st.rem w = 1) ∧
      st.cooldown 0 = (if n = 1 ∨ n = 4 then 2 else if n = 2 ∨ n = 5 then 1 else 0) ∧
      st.cooldown 1 = (if n = 2 ∨ n = 5 then 2 else if n = 3 ∨ n = 6 then 1 else 0) ∧
      st.cooldown 2 = (if n = 3 ∨ n = 6 then 2 else if n = 4 ∨ n = 7 then 1 else 0) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [discStateAt_zero, discInit_rem, discInit_cooldown]
      exact ⟨fun _ => by norm_num, by decide, by decide, by decide⟩
    | succ n ih =>
      intro hn
      rcases ih (by omega) with ⟨hrem, hc0, hc1, hc2⟩
      have hlen_blk : blk.length = 8 := rfl
      rw [discStateAt_succ_of_lt 3 3 2 offSched (by omega)]
      have hn' : n < 8 := by omega
      interval_cases n <;>
        refine ⟨fun w => by
          rw [discStep_rem, discRemAfterSettle_eq, hrem]
          fin_cases w <;>
            simp [offSched, listToDiscSchedule_apply, offActs, blk],
          by rw [discStep_cooldown, hc0]; simp [offSched, listToDiscSchedule_apply, offActs,
            hlen_blk],
          by rw [discStep_cooldown, hc1]; simp [offSched, listToDiscSchedule_apply, offActs,
            hlen_blk],
          by rw [discStep_cooldown, hc2]; simp [offSched, listToDiscSchedule_apply, offActs,
            hlen_blk]⟩
  have hoff_valid : ValidDiscSchedule 3 3 2 blk offSched := by
    rw [validDiscSchedule_iff]
    intro i
    rw [validDiscAction_iff]
    have hlen_blk : blk.length = 8 := rfl
    have hsi := hoff_st i.val (by have := i.isLt; omega)
    have hle1 : blk[i] ≤ 1 := hblk_v.le_max_get i
    dsimp only at hsi
    fin_cases i
    · have hact : offSched 0 = ⟨some 0, fun w => decide (w = 0)⟩ := by
        simp [offSched, listToDiscSchedule_apply, offActs, hlen_blk]
      exact ⟨fun w hw => by
          have : w = 0 := by simpa [hact] using hw.symm
          subst this; exact ⟨by rw [hsi.2.1]; simp, by linarith [hsi.1 0]⟩,
        fun w hw => by
          have : w = 0 := by simpa [hact] using hw
          subst this; rw [hsi.2.1]; simp⟩
    · have hact : offSched 1 = ⟨some 1, fun w => decide (w = 1)⟩ := by
        simp [offSched, listToDiscSchedule_apply, offActs, hlen_blk]
      exact ⟨fun w hw => by
          have : w = 1 := by simpa [hact] using hw.symm
          subst this; exact ⟨by rw [hsi.2.2.1]; simp, by linarith [hsi.1 1]⟩,
        fun w hw => by
          have : w = 1 := by simpa [hact] using hw
          subst this; rw [hsi.2.2.1]; simp⟩
    · have hact : offSched ⟨2, by omega⟩ = ⟨some 2, fun w => decide (w = 2)⟩ := by
        simp [offSched, listToDiscSchedule_apply, offActs]
      exact ⟨fun w hw => by
          have : w = 2 := by simpa [hact] using hw.symm
          subst this; exact ⟨by rw [hsi.2.2.2]; simp, by linarith [hsi.1 2]⟩,
        fun w hw => by
          have : w = 2 := by simpa [hact] using hw
          subst this; rw [hsi.2.2.2]; simp⟩
    · have hact : offSched ⟨3, by omega⟩ = ⟨some 0, fun w => decide (w = 0)⟩ := by
        simp [offSched, listToDiscSchedule_apply, offActs]
      exact ⟨fun w hw => by
          have : w = 0 := by simpa [hact] using hw.symm
          subst this; exact ⟨by rw [hsi.2.1]; simp, by linarith [hsi.1 0]⟩,
        fun w hw => by
          have : w = 0 := by simpa [hact] using hw
          subst this; rw [hsi.2.1]; simp⟩
    · have hact : offSched ⟨4, by omega⟩ = ⟨some 1, fun w => decide (w = 1)⟩ := by
        simp [offSched, listToDiscSchedule_apply, offActs]
      exact ⟨fun w hw => by
          have : w = 1 := by simpa [hact] using hw.symm
          subst this; exact ⟨by rw [hsi.2.2.1]; simp, by linarith [hsi.1 1]⟩,
        fun w hw => by
          have : w = 1 := by simpa [hact] using hw
          subst this; rw [hsi.2.2.1]; simp⟩
    · have hact : offSched ⟨5, by omega⟩ = ⟨some 2, fun w => decide (w = 2)⟩ := by
        simp [offSched, listToDiscSchedule_apply, offActs]
      exact ⟨fun w hw => by
          have : w = 2 := by simpa [hact] using hw.symm
          subst this; exact ⟨by rw [hsi.2.2.2]; simp, by linarith [hsi.1 2]⟩,
        fun w hw => by
          have : w = 2 := by simpa [hact] using hw
          subst this; rw [hsi.2.2.2]; simp⟩
    · have hact : offSched ⟨6, by omega⟩ = DiscAction.idle 3 := by
        simp [offSched, listToDiscSchedule_apply, offActs]
      exact ⟨fun _ hw => by simp [hact] at hw, fun _ hw => by simp [hact] at hw⟩
    · have hact : offSched ⟨7, by omega⟩ = DiscAction.idle 3 := by
        simp [offSched, listToDiscSchedule_apply, offActs]
      exact ⟨fun _ hw => by simp [hact] at hw, fun _ hw => by simp [hact] at hw⟩
  have hoff_fresh : discStateAt 3 3 2 blk offSched blk.length = discInit 3 3 := by
    have h8 := hoff_st 8 le_rfl
    dsimp only at h8
    ext w
    · fin_cases w <;> simp [blk, discInit_rem, h8.1]
    · fin_cases w <;> simp [blk, discInit_cooldown, h8.2.1, h8.2.2.1, h8.2.2.2]
  have hoff_val : discValue blk offSched = 93 / 20 := by
    rw [discValue_eq_sum, Fin.sum_univ_def]
    simp [discStepVal_eq, offSched, listToDiscSchedule_apply, offActs, blk, List.finRange]
    norm_num
  have hfa_blk : ∀ N : ℕ,
      (flushAllState 3 3 2 (by omega) (repeatList blk N)
          (repeatList blk N).length = discInit 3 3) ∧
      discValue (repeatList blk N)
          ((flushAllAlg 3 3 (by omega) 1 2).run (repeatList blk N)) =
        (N : ℝ) * (33 / 20) := by
    intro N
    induction N with
    | zero =>
      exact ⟨by simp [flushAllState_zero], by simp [discValue_eq_sum]⟩
    | succ N ih =>
      rcases ih with ⟨ihst, ihval⟩
      let txN := repeatList blk N
      let tx1 := txN ++ blk
      have hmid : flushAllState 3 3 2 (by omega) tx1 txN.length = discInit 3 3 := by
        rw [flushAllState_take_congr 3 3 2 (by omega) txN.length (by simp [tx1]) le_rfl
          (by simp [tx1]), ihst]
      have hget_b : ∀ o : ℕ, (ho : o < 8) →
          tx1[txN.length + o]'(by simp [tx1, blk]; omega) = blk[o]'ho := by
        intro o ho; simp [tx1, List.getElem_append_right]
      have htx0 : tx1[txN.length]'(by simp [tx1, blk]) = 11 / 20 := by
        have h0 : tx1[txN.length + 0]'(by simp [tx1, blk]) = 11 / 20 := by
          rw [hget_b 0 (by decide)]; rfl
        simpa only [add_zero] using h0
      have htx1 : tx1[txN.length + 1]'(by simp [tx1, blk]) = 11 / 20 := by
        rw [hget_b 1 (by decide)]; rfl
      have htx2 : tx1[txN.length + 2]'(by simp [tx1, blk]) = 11 / 20 := by
        rw [hget_b 2 (by decide)]; rfl
      have htx3 : tx1[txN.length + 3]'(by simp [tx1, blk]) = 1 := by
        rw [hget_b 3 (by decide)]; rfl
      have htx6 : tx1[txN.length + 6]'(by simp [tx1, blk]) = 0 := by
        rw [hget_b 6 (by decide)]; rfl
      have htx7 : tx1[txN.length + 7]'(by simp [tx1, blk]) = 0 := by
        rw [hget_b 7 (by decide)]; rfl
      have hs0 : (flushAllState 3 3 2 (by omega) tx1 txN.length).rem 0 = 1 ∧
          (flushAllState 3 3 2 (by omega) tx1 txN.length).rem 1 = 1 ∧
          (flushAllState 3 3 2 (by omega) tx1 txN.length).rem 2 = 1 ∧
          (flushAllState 3 3 2 (by omega) tx1 txN.length).cooldown 0 = 0 ∧
          (flushAllState 3 3 2 (by omega) tx1 txN.length).cooldown 1 = 0 ∧
          (flushAllState 3 3 2 (by omega) tx1 txN.length).cooldown 2 = 0 := by
        rw [hmid]; simp only [discInit_rem, discInit_cooldown]
        exact ⟨by norm_num, by norm_num, by norm_num, trivial, trivial, trivial⟩
      have hff0 : firstFitWallet (flushAllState 3 3 2 (by omega) tx1 txN.length).rem (11 / 20) =
          some 0 := by
        rw [firstFitWallet_eq_some_iff]
        exact ⟨by linarith [hs0.1], fun j hj => by omega⟩
      have hact0 : flushAllAction (by omega : 0 < 3)
            (flushAllState 3 3 2 (by omega) tx1 txN.length)
            (tx1[txN.length]'(by simp [tx1, blk])) = ⟨some 0, fun _ => false⟩ := by
        rw [htx0]; exact flushAllAction_of_online_some (by omega) hs0.2.2.2.1 hff0
      have hs1 : (flushAllState 3 3 2 (by omega) tx1 (txN.length + 1)).rem 0 = 9 / 20 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 1)).rem 1 = 1 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 1)).rem 2 = 1 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 1)).cooldown 0 = 0 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 1)).cooldown 1 = 0 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 1)).cooldown 2 = 0 := by
        rw [flushAllState_succ_of_lt 3 3 2 (by omega) (by simp [tx1, blk]), hact0, htx0]
        simp [discStep_rem, discStep_cooldown, discRemAfterSettle_eq, hs0.1, hs0.2.1, hs0.2.2.1,
          hs0.2.2.2.1, hs0.2.2.2.2.1, hs0.2.2.2.2.2]
        norm_num
      have hff1 :
          firstFitWallet (flushAllState 3 3 2 (by omega) tx1 (txN.length + 1)).rem (11 / 20) =
            some 1 := by
        rw [firstFitWallet_eq_some_iff]
        refine ⟨by linarith [hs1.2.1], fun j hj => ?_⟩
        have hj0 : j = 0 := Fin.ext (by omega)
        rw [hj0, hs1.1]; norm_num
      have hact1 : flushAllAction (by omega : 0 < 3)
            (flushAllState 3 3 2 (by omega) tx1 (txN.length + 1))
            (tx1[txN.length + 1]'(by simp [tx1, blk])) = ⟨some 1, fun _ => false⟩ := by
        rw [htx1]; exact flushAllAction_of_online_some (by omega) hs1.2.2.2.1 hff1
      have hs2 : (flushAllState 3 3 2 (by omega) tx1 (txN.length + 2)).rem 0 = 9 / 20 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 2)).rem 1 = 9 / 20 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 2)).rem 2 = 1 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 2)).cooldown 0 = 0 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 2)).cooldown 1 = 0 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 2)).cooldown 2 = 0 := by
        rw [show txN.length + 2 = (txN.length + 1) + 1 by omega,
          flushAllState_succ_of_lt 3 3 2 (by omega) (by simp [tx1, blk]), hact1, htx1]
        simp [discStep_rem, discStep_cooldown, discRemAfterSettle_eq, hs1.1, hs1.2.1, hs1.2.2.1,
          hs1.2.2.2.1, hs1.2.2.2.2.1, hs1.2.2.2.2.2]
        norm_num
      have hff2 :
          firstFitWallet (flushAllState 3 3 2 (by omega) tx1 (txN.length + 2)).rem (11 / 20) =
            some 2 := by
        rw [firstFitWallet_eq_some_iff]
        refine ⟨by linarith [hs2.2.2.1], fun j hj => ?_⟩
        fin_cases j
        · simp [hs2.1]; norm_num
        · simp [hs2.2.1]; norm_num
        · exact absurd hj (by decide)
      have hact2 : flushAllAction (by omega : 0 < 3)
            (flushAllState 3 3 2 (by omega) tx1 (txN.length + 2))
            (tx1[txN.length + 2]'(by simp [tx1, blk])) = ⟨some 2, fun _ => false⟩ := by
        rw [htx2]; exact flushAllAction_of_online_some (by omega) hs2.2.2.2.1 hff2
      have hs3 : (flushAllState 3 3 2 (by omega) tx1 (txN.length + 3)).rem 0 = 9 / 20 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 3)).rem 1 = 9 / 20 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 3)).rem 2 = 9 / 20 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 3)).cooldown 0 = 0 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 3)).cooldown 1 = 0 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 3)).cooldown 2 = 0 := by
        rw [show txN.length + 3 = (txN.length + 2) + 1 by omega,
          flushAllState_succ_of_lt 3 3 2 (by omega) (by simp [tx1, blk]), hact2, htx2]
        simp [discStep_rem, discStep_cooldown, discRemAfterSettle_eq, hs2.1, hs2.2.1, hs2.2.2.1,
          hs2.2.2.2.1, hs2.2.2.2.2.1, hs2.2.2.2.2.2]
        norm_num
      have hff3 : firstFitWallet (flushAllState 3 3 2 (by omega) tx1 (txN.length + 3)).rem 1 =
          none := by
        rw [firstFitWallet_eq_none_iff]
        intro w; fin_cases w <;> simp [hs3.1, hs3.2.1, hs3.2.2.1] <;> norm_num
      have hact3 : flushAllAction (by omega : 0 < 3)
            (flushAllState 3 3 2 (by omega) tx1 (txN.length + 3))
            (tx1[txN.length + 3]'(by simp [tx1, blk])) = ⟨none, fun _ => true⟩ := by
        rw [htx3]; exact flushAllAction_of_online_none (by omega) hs3.2.2.2.1 hff3
      have hs4 : (flushAllState 3 3 2 (by omega) tx1 (txN.length + 4)).rem 0 = 1 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 4)).rem 1 = 1 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 4)).rem 2 = 1 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 4)).cooldown 0 = 2 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 4)).cooldown 1 = 2 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 4)).cooldown 2 = 2 := by
        rw [show txN.length + 4 = (txN.length + 3) + 1 by omega,
          flushAllState_succ_of_lt 3 3 2 (by omega) (by simp [tx1, blk]), hact3]
        simp [discStep_rem, discStep_cooldown]
      have hact4 : flushAllAction (by omega : 0 < 3)
            (flushAllState 3 3 2 (by omega) tx1 (txN.length + 4))
            (tx1[txN.length + 4]'(by simp [tx1, blk])) = DiscAction.idle 3 :=
        flushAllAction_of_offline (by omega) (by omega : (flushAllState 3 3 2 (by omega) tx1
          (txN.length + 4)).cooldown 0 ≠ 0)
      have hs5 : (flushAllState 3 3 2 (by omega) tx1 (txN.length + 5)).rem 0 = 1 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 5)).rem 1 = 1 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 5)).rem 2 = 1 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 5)).cooldown 0 = 1 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 5)).cooldown 1 = 1 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 5)).cooldown 2 = 1 := by
        rw [show txN.length + 5 = (txN.length + 4) + 1 by omega,
          flushAllState_succ_of_lt 3 3 2 (by omega) (by simp [tx1, blk]), hact4]
        simp [discStep_rem, discStep_cooldown, discRemAfterSettle_eq, hs4.1, hs4.2.1, hs4.2.2.1,
          hs4.2.2.2.1, hs4.2.2.2.2.1, hs4.2.2.2.2.2]
      have hact5 : flushAllAction (by omega : 0 < 3)
            (flushAllState 3 3 2 (by omega) tx1 (txN.length + 5))
            (tx1[txN.length + 5]'(by simp [tx1, blk])) = DiscAction.idle 3 :=
        flushAllAction_of_offline (by omega) (by omega : (flushAllState 3 3 2 (by omega) tx1
          (txN.length + 5)).cooldown 0 ≠ 0)
      have hs6 : (flushAllState 3 3 2 (by omega) tx1 (txN.length + 6)).rem 0 = 1 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 6)).rem 1 = 1 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 6)).rem 2 = 1 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 6)).cooldown 0 = 0 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 6)).cooldown 1 = 0 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 6)).cooldown 2 = 0 := by
        rw [show txN.length + 6 = (txN.length + 5) + 1 by omega,
          flushAllState_succ_of_lt 3 3 2 (by omega) (by simp [tx1, blk]), hact5]
        simp [discStep_rem, discStep_cooldown, discRemAfterSettle_eq, hs5.1, hs5.2.1, hs5.2.2.1,
          hs5.2.2.2.1, hs5.2.2.2.2.1, hs5.2.2.2.2.2]
      have hff6 : firstFitWallet (flushAllState 3 3 2 (by omega) tx1 (txN.length + 6)).rem 0 =
          some 0 := by
        rw [firstFitWallet_eq_some_iff]
        exact ⟨by linarith [hs6.1], fun j hj => by omega⟩
      have hact6 : flushAllAction (by omega : 0 < 3)
            (flushAllState 3 3 2 (by omega) tx1 (txN.length + 6))
            (tx1[txN.length + 6]'(by simp [tx1, blk])) = ⟨some 0, fun _ => false⟩ := by
        rw [htx6]; exact flushAllAction_of_online_some (by omega) hs6.2.2.2.1 hff6
      have hs7 : (flushAllState 3 3 2 (by omega) tx1 (txN.length + 7)).rem 0 = 1 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 7)).rem 1 = 1 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 7)).rem 2 = 1 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 7)).cooldown 0 = 0 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 7)).cooldown 1 = 0 ∧
          (flushAllState 3 3 2 (by omega) tx1 (txN.length + 7)).cooldown 2 = 0 := by
        rw [show txN.length + 7 = (txN.length + 6) + 1 by omega,
          flushAllState_succ_of_lt 3 3 2 (by omega) (by simp [tx1, blk]), hact6, htx6]
        simp [discStep_rem, discStep_cooldown, discRemAfterSettle_eq, hs6.1, hs6.2.1, hs6.2.2.1,
          hs6.2.2.2.1, hs6.2.2.2.2.1, hs6.2.2.2.2.2]
      have hff7 : firstFitWallet (flushAllState 3 3 2 (by omega) tx1 (txN.length + 7)).rem 0 =
          some 0 := by
        rw [firstFitWallet_eq_some_iff]
        exact ⟨by linarith [hs7.1], fun j hj => by omega⟩
      have hact7 : flushAllAction (by omega : 0 < 3)
            (flushAllState 3 3 2 (by omega) tx1 (txN.length + 7))
            (tx1[txN.length + 7]'(by simp [tx1, blk])) = ⟨some 0, fun _ => false⟩ := by
        rw [htx7]; exact flushAllAction_of_online_some (by omega) hs7.2.2.2.1 hff7
      have hs8 : flushAllState 3 3 2 (by omega) tx1 (txN.length + 8) = discInit 3 3 := by
        rw [show txN.length + 8 = (txN.length + 7) + 1 by omega,
          flushAllState_succ_of_lt 3 3 2 (by omega) (by simp [tx1, blk]), hact7, htx7]
        ext w <;> fin_cases w <;>
          simp [discStep_rem, discStep_cooldown, discRemAfterSettle_eq, hs7.1, hs7.2.1, hs7.2.2.1,
            hs7.2.2.2.1, hs7.2.2.2.2.1, hs7.2.2.2.2.2, discInit_rem, discInit_cooldown]
      have hlen1 : tx1.length = txN.length + 8 := by simp [tx1, blk]
      refine ⟨(by
        rw [repeatList_succ]
        change flushAllState 3 3 2 _ tx1 tx1.length = _
        rw [hlen1]
        exact hs8), ?_⟩
      rw [flushAllAlg_run] at ihval ⊢
      rw [repeatList_succ]
      change discValue tx1 (flushAllSchedule 3 3 2 (by omega) tx1) =
        ((N + 1 : ℕ) : ℝ) * (33 / 20)
      rw [discValue_eq_sum]
      have hsplit : (∑ i : Fin tx1.length,
            discStepVal tx1 (flushAllSchedule 3 3 2 (by omega) tx1) i) =
          (∑ i : Fin tx1.length with i.val < txN.length,
            discStepVal tx1 (flushAllSchedule 3 3 2 (by omega) tx1) i) +
          (∑ i : Fin tx1.length with txN.length ≤ i.val,
            discStepVal tx1 (flushAllSchedule 3 3 2 (by omega) tx1) i) := by
        have := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin tx1.length))
          (fun i => i.val < txN.length)
          (fun i => discStepVal tx1 (flushAllSchedule 3 3 2 (by omega) tx1) i)).symm
        rw [this]; congr 1; apply Finset.sum_congr _ (fun _ _ => rfl); ext i; simp [not_lt]
      rw [hsplit]
      have hpart1 : (∑ i : Fin tx1.length with i.val < txN.length,
          discStepVal tx1 (flushAllSchedule 3 3 2 (by omega) tx1) i) = (N : ℝ) * (33 / 20) := by
        rw [← ihval, discValue_eq_sum]
        refine Finset.sum_nbij
          (fun i : Fin txN.length => (⟨i.val, by simp [tx1]; omega⟩ : Fin tx1.length))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i _ => ?_) |>.symm
        have honl := (flushAllAlg 3 3 (by omega) 1 2).online tx1 txN i.val (by simp [tx1]; omega)
          i.isLt (isValidTxSeq_append.mpr ⟨isValidTxSeq_repeatList hblk_v N, hblk_v⟩)
          (isValidTxSeq_repeatList hblk_v N)
          (by simp only [tx1]; rw [List.take_append_of_le_length (by omega)])
        rw [flushAllAlg_run, flushAllAlg_run] at honl
        rw [discStepVal_eq, discStepVal_eq, honl]
        simp only [Fin.getElem_fin, tx1, List.getElem_append_left i.isLt]
        rfl
      have hpart2 : (∑ i : Fin tx1.length with txN.length ≤ i.val,
          discStepVal tx1 (flushAllSchedule 3 3 2 (by omega) tx1) i) = 33 / 20 := by
        have hbij : (Finset.univ.filter fun i : Fin tx1.length => txN.length ≤ i.val) =
            Finset.univ.image (fun j : Fin 8 =>
              (⟨txN.length + j.val, by simp [tx1, blk]⟩ : Fin tx1.length)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hi
            have hlt := i.isLt; simp [tx1, blk] at hlt
            exact ⟨⟨i.val - txN.length, by omega⟩, Fin.ext (by dsimp only; omega)⟩
          · rintro ⟨j, rfl⟩; simp
        rw [hbij, Finset.sum_image (fun a _ b _ h =>
          Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero,
          discStepVal_eq, flushAllSchedule_apply, Fin.getElem_fin]
        simp only [hact0, hact1, hact2, hact3, hact4, hact5, hact6, hact7,
          DiscAction.idle_settle, Option.isSome_some, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte]
        simp only [htx0, htx1, htx2, htx6, htx7]
        norm_num
      rw [hpart1, hpart2, Nat.cast_succ]
      ring
  rcases exists_nat_gt (4 * B + 1) with ⟨N, hN⟩
  have h1 := hB (repeatList blk N) (isValidTxSeq_repeatList hblk_v N)
  have h2 := discOpt_repeatList_ge hoff_len hoff_valid hoff_fresh N
  rw [hoff_val] at h2
  have h3 := (hfa_blk N).2
  linarith

end OddFTWFCounterexamples

end Papers.arxiv_2406_17121

end
