module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.PredicatesCIWitnessSlots

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

import all Papers.arxiv_2408_02550.Defs
import all Papers.arxiv_2408_02550.PredicatesBasic
import all Papers.arxiv_2408_02550.PredicatesCISlots

/-!
# Composite Gadget Witness Fillers for `compileAEIP`

Constructs `SlotBlock` fillers and zero-CMI satisfaction proofs for the composite gadgets
(`predUnifK`, `predFlip`, `predSatBase`) used in `compileAEIP`.

## Main declarations

- `mkUnifKSlot`, `mkUnifKSlot_sat`: uniform rational-ratio gadget filler and satisfaction.
- `mkFlipSlot`, `mkFlipSlot_sat`: flip-gate gadget filler and satisfaction.
- `mkSatBaseSlot`, `mkSatBaseSlot_sat`: clause-gadget base filler and satisfaction.

## Source correspondence

- `ci-conexptime.tex`, Sections 4.7 and 5.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

section GadgetSlots

private lemma unifKSlot_bound_le (isConst : Bool) (k p₁ q₁ p₂ q₂ j : ℕ) :
    concatBound (constWidth isConst 2) (fun _ ↦ varBound isConst 2)
      (concatBound (constWidth isConst (2 ^ p₁)) (fun _ ↦ varBound isConst (2 ^ p₁))
        (concatBound (constWidth isConst (2 ^ p₂)) (fun _ ↦ varBound isConst (2 ^ p₂))
          (concatBound (constWidth isConst (k ^ q₁)) (fun _ ↦ varBound isConst (k ^ q₁))
            (concatBound (constWidth isConst (k ^ q₂)) (fun _ ↦ varBound isConst (k ^ q₂))
              (concatBound (unifEqVars isConst 2) (fun _ ↦ unifEqBoundAt isConst 2)
                (concatBound (unifVars isConst k) (fun _ ↦ unifBoundAt isConst k)
                  (concatBound (powVars isConst p₁ 2 (2 ^ p₁)) (powBoundAt isConst p₁ 2 (2 ^ p₁))
                    (concatBound (powVars isConst q₁ k (k ^ q₁)) (powBoundAt isConst q₁ k (k ^ q₁))
                      (concatBound (leVars isConst (2 ^ p₁) (k ^ q₁))
                        (leBoundAt isConst (2 ^ p₁) (k ^ q₁))
                        (concatBound (powVars isConst p₂ 2 (2 ^ p₂))
                          (powBoundAt isConst p₂ 2 (2 ^ p₂))
                          (concatBound (powVars isConst q₂ k (k ^ q₂))
                            (powBoundAt isConst q₂ k (k ^ q₂))
                            (leBoundAt isConst (k ^ q₂) (2 ^ p₂))))))))))))) j ≤
      unifKBoundAt isConst k p₁ q₁ p₂ q₂ j := by
  have hdef : unifKBoundAt isConst k p₁ q₁ p₂ q₂ j =
      (if j < constWidth isConst 2 then varBound isConst 2
      else if j < constWidth isConst 2 + constWidth isConst (2 ^ p₁) then varBound isConst (2 ^ p₁)
      else if j < constWidth isConst 2 + constWidth isConst (2 ^ p₁) +
          constWidth isConst (2 ^ p₂) then varBound isConst (2 ^ p₂)
      else if j < constWidth isConst 2 + constWidth isConst (2 ^ p₁) +
          constWidth isConst (2 ^ p₂) + constWidth isConst (k ^ q₁) then
        varBound isConst (k ^ q₁)
      else if j < constWidth isConst 2 + constWidth isConst (2 ^ p₁) +
          constWidth isConst (2 ^ p₂) + constWidth isConst (k ^ q₁) +
          constWidth isConst (k ^ q₂) then varBound isConst (k ^ q₂)
      else if j < constWidth isConst 2 + constWidth isConst (2 ^ p₁) +
          constWidth isConst (2 ^ p₂) + constWidth isConst (k ^ q₁) +
          constWidth isConst (k ^ q₂) + unifEqVars isConst 2 then unifEqBoundAt isConst 2
      else if j < constWidth isConst 2 + constWidth isConst (2 ^ p₁) +
          constWidth isConst (2 ^ p₂) + constWidth isConst (k ^ q₁) +
          constWidth isConst (k ^ q₂) + unifEqVars isConst 2 + unifVars isConst k then
        unifBoundAt isConst k
      else if j < constWidth isConst 2 + constWidth isConst (2 ^ p₁) +
          constWidth isConst (2 ^ p₂) + constWidth isConst (k ^ q₁) +
          constWidth isConst (k ^ q₂) + unifEqVars isConst 2 + unifVars isConst k +
          powVars isConst p₁ 2 (2 ^ p₁) then
        powBoundAt isConst p₁ 2 (2 ^ p₁)
          (j - (constWidth isConst 2 + constWidth isConst (2 ^ p₁) +
            constWidth isConst (2 ^ p₂) + constWidth isConst (k ^ q₁) +
            constWidth isConst (k ^ q₂) + unifEqVars isConst 2 + unifVars isConst k))
      else if j < constWidth isConst 2 + constWidth isConst (2 ^ p₁) +
          constWidth isConst (2 ^ p₂) + constWidth isConst (k ^ q₁) +
          constWidth isConst (k ^ q₂) + unifEqVars isConst 2 + unifVars isConst k +
          powVars isConst p₁ 2 (2 ^ p₁) + powVars isConst q₁ k (k ^ q₁) then
        powBoundAt isConst q₁ k (k ^ q₁)
          (j - (constWidth isConst 2 + constWidth isConst (2 ^ p₁) +
            constWidth isConst (2 ^ p₂) + constWidth isConst (k ^ q₁) +
            constWidth isConst (k ^ q₂) + unifEqVars isConst 2 + unifVars isConst k +
            powVars isConst p₁ 2 (2 ^ p₁)))
      else if j < constWidth isConst 2 + constWidth isConst (2 ^ p₁) +
          constWidth isConst (2 ^ p₂) + constWidth isConst (k ^ q₁) +
          constWidth isConst (k ^ q₂) + unifEqVars isConst 2 + unifVars isConst k +
          powVars isConst p₁ 2 (2 ^ p₁) + powVars isConst q₁ k (k ^ q₁) +
          leVars isConst (2 ^ p₁) (k ^ q₁) then
        leBoundAt isConst (2 ^ p₁) (k ^ q₁)
          (j - (constWidth isConst 2 + constWidth isConst (2 ^ p₁) +
            constWidth isConst (2 ^ p₂) + constWidth isConst (k ^ q₁) +
            constWidth isConst (k ^ q₂) + unifEqVars isConst 2 + unifVars isConst k +
            powVars isConst p₁ 2 (2 ^ p₁) + powVars isConst q₁ k (k ^ q₁)))
      else if j < constWidth isConst 2 + constWidth isConst (2 ^ p₁) +
          constWidth isConst (2 ^ p₂) + constWidth isConst (k ^ q₁) +
          constWidth isConst (k ^ q₂) + unifEqVars isConst 2 + unifVars isConst k +
          powVars isConst p₁ 2 (2 ^ p₁) + powVars isConst q₁ k (k ^ q₁) +
          leVars isConst (2 ^ p₁) (k ^ q₁) + powVars isConst p₂ 2 (2 ^ p₂) then
        powBoundAt isConst p₂ 2 (2 ^ p₂)
          (j - (constWidth isConst 2 + constWidth isConst (2 ^ p₁) +
            constWidth isConst (2 ^ p₂) + constWidth isConst (k ^ q₁) +
            constWidth isConst (k ^ q₂) + unifEqVars isConst 2 + unifVars isConst k +
            powVars isConst p₁ 2 (2 ^ p₁) + powVars isConst q₁ k (k ^ q₁) +
            leVars isConst (2 ^ p₁) (k ^ q₁)))
      else if j < constWidth isConst 2 + constWidth isConst (2 ^ p₁) +
          constWidth isConst (2 ^ p₂) + constWidth isConst (k ^ q₁) +
          constWidth isConst (k ^ q₂) + unifEqVars isConst 2 + unifVars isConst k +
          powVars isConst p₁ 2 (2 ^ p₁) + powVars isConst q₁ k (k ^ q₁) +
          leVars isConst (2 ^ p₁) (k ^ q₁) + powVars isConst p₂ 2 (2 ^ p₂) +
          powVars isConst q₂ k (k ^ q₂) then
        powBoundAt isConst q₂ k (k ^ q₂)
          (j - (constWidth isConst 2 + constWidth isConst (2 ^ p₁) +
            constWidth isConst (2 ^ p₂) + constWidth isConst (k ^ q₁) +
            constWidth isConst (k ^ q₂) + unifEqVars isConst 2 + unifVars isConst k +
            powVars isConst p₁ 2 (2 ^ p₁) + powVars isConst q₁ k (k ^ q₁) +
            leVars isConst (2 ^ p₁) (k ^ q₁) + powVars isConst p₂ 2 (2 ^ p₂)))
      else
        leBoundAt isConst (k ^ q₂) (2 ^ p₂)
          (j - (constWidth isConst 2 + constWidth isConst (2 ^ p₁) +
            constWidth isConst (2 ^ p₂) + constWidth isConst (k ^ q₁) +
            constWidth isConst (k ^ q₂) + unifEqVars isConst 2 + unifVars isConst k +
            powVars isConst p₁ 2 (2 ^ p₁) + powVars isConst q₁ k (k ^ q₁) +
            leVars isConst (2 ^ p₁) (k ^ q₁) + powVars isConst p₂ 2 (2 ^ p₂) +
            powVars isConst q₂ k (k ^ q₂)))) := rfl
  rw [hdef]
  refine concatBound_le _ _ (fun h1 ↦ ?_) (fun h1 ↦ ?_)
  · rw [ite_eq_left h1]
  · refine concatBound_le _ _ (fun h2 ↦ ?_) (fun h2 ↦ ?_)
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · refine concatBound_le _ _ (fun h3 ↦ ?_) (fun h3 ↦ ?_)
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      · refine concatBound_le _ _ (fun h4 ↦ ?_) (fun h4 ↦ ?_)
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega)]
        · refine concatBound_le _ _ (fun h5 ↦ ?_) (fun h5 ↦ ?_)
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left (by omega)]
          · refine concatBound_le _ _ (fun h6 ↦ ?_) (fun h6 ↦ ?_)
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
            · refine concatBound_le _ _ (fun h7 ↦ ?_) (fun h7 ↦ ?_)
              · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_left (by omega)]
              · refine concatBound_le _ _ (fun h8 ↦ ?_) (fun h8 ↦ ?_)
                · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_left (by omega)]
                  exact le_of_eq (congrArg _ (by omega))
                · refine concatBound_le _ _ (fun h9 ↦ ?_) (fun h9 ↦ ?_)
                  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
                    exact le_of_eq (congrArg _ (by omega))
                  · refine concatBound_le _ _ (fun h10 ↦ ?_) (fun h10 ↦ ?_)
                    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
                        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                        ite_eq_right (by omega), ite_eq_left (by omega)]
                      exact le_of_eq (congrArg _ (by omega))
                    · refine concatBound_le _ _ (fun h11 ↦ ?_) (fun h11 ↦ ?_)
                      · rw [ite_eq_right (by omega), ite_eq_right (by omega),
                          ite_eq_right (by omega), ite_eq_right (by omega),
                          ite_eq_right (by omega), ite_eq_right (by omega),
                          ite_eq_right (by omega), ite_eq_right (by omega),
                          ite_eq_right (by omega), ite_eq_right (by omega),
                          ite_eq_left (by omega)]
                        exact le_of_eq (congrArg _ (by omega))
                      · refine concatBound_le _ _ (fun h12 ↦ ?_) (fun h12 ↦ ?_)
                        · rw [ite_eq_right (by omega), ite_eq_right (by omega),
                            ite_eq_right (by omega), ite_eq_right (by omega),
                            ite_eq_right (by omega), ite_eq_right (by omega),
                            ite_eq_right (by omega), ite_eq_right (by omega),
                            ite_eq_right (by omega), ite_eq_right (by omega),
                            ite_eq_right (by omega), ite_eq_left (by omega)]
                          exact le_of_eq (congrArg _ (by omega))
                        · rw [ite_eq_right (by omega), ite_eq_right (by omega),
                            ite_eq_right (by omega), ite_eq_right (by omega),
                            ite_eq_right (by omega), ite_eq_right (by omega),
                            ite_eq_right (by omega), ite_eq_right (by omega),
                            ite_eq_right (by omega), ite_eq_right (by omega),
                            ite_eq_right (by omega), ite_eq_right (by omega)]
                          exact le_of_eq (congrArg _ (by omega))

/-- Witness `SlotBlock` for the `predUnifK` gadget. -/
noncomputable def mkUnifKSlot {Ω₀ α β : Type} [Fintype Ω₀] [Fintype α] [Fintype β]
    (p₀ : PMF Ω₀) (isConst : Bool) (k : ℕ) (rk : UnifRatParams k) (rk1 : UnifRatParams (k + 1))
    (hk : 0 < k) (B₀ : Ω₀ → β) (Y₀ : Ω₀ → α) (hBc : supportCardRV p₀ B₀ = 2)
    (hUK : predUnifK p₀ B₀ k rk rk1 Y₀) :
    SlotBlock Ω₀ (unifKVars isConst k rk.p rk.q rk1.p rk1.q)
      (unifKBoundAt isConst k rk.p rk.q rk1.p rk1.q) :=
  let bV1 := 2 ^ rk.p; let bV2 := 2 ^ rk1.p; let bW1 := k ^ rk.q; let bW2 := k ^ rk1.q
  have hbV1 : 0 < bV1 := by positivity
  have hbV2 : 0 < bV2 := by positivity
  have hbW1 : 0 < bW1 := pow_pos hk _
  have hbW2 : 0 < bW2 := pow_pos hk _
  have hYc : supportCardRV p₀ Y₀ = k := (predUnifK_sound hBc hUK).2
  let U := Classical.choose hUK
  let V₁ := Classical.choose (Classical.choose_spec hUK)
  let V₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec hUK))
  let h3 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hUK))
  let W₁ := Classical.choose h3
  let W₂ := Classical.choose (Classical.choose_spec h3)
  let hsp := Classical.choose_spec (Classical.choose_spec h3)
  have hW1c : supportCardRV p₀ W₁ ≤ bW1 :=
    hsp.2.2.2.1.trans_eq (congrArg (· ^ rk.q) hYc)
  have hW2c : supportCardRV p₀ W₂ ≤ bW2 :=
    hsp.2.2.2.2.1.trans_eq (congrArg (· ^ rk1.q) hYc)
  have hr := hsp.2.2.2.2.2
  have huv : constWidth isConst 2 + (constWidth isConst bV1 + (constWidth isConst bV2 +
      (constWidth isConst bW1 + (constWidth isConst bW2 + (unifEqVars isConst 2 +
      (unifVars isConst k + (powVars isConst rk.p 2 bV1 + (powVars isConst rk.q k bW1 +
      (leVars isConst bV1 bW1 + (powVars isConst rk1.p 2 bV2 + (powVars isConst rk1.q k bW2 +
      leVars isConst bW2 bV2))))))))))) = unifKVars isConst k rk.p rk.q rk1.p rk1.q := by
    have hdef : unifKVars isConst k rk.p rk.q rk1.p rk1.q =
        constWidth isConst 2 + constWidth isConst bV1 + constWidth isConst bV2 +
        constWidth isConst bW1 + constWidth isConst bW2 + unifEqVars isConst 2 +
        unifVars isConst k + powVars isConst rk.p 2 bV1 + powVars isConst rk.q k bW1 +
        leVars isConst bV1 bW1 + powVars isConst rk1.p 2 bV2 + powVars isConst rk1.q k bW2 +
        leVars isConst bW2 bV2 := rfl
    rw [hdef]; ring
  castSlot huv
    (fun j _ ↦ unifKSlot_bound_le isConst k rk.p rk.q rk1.p rk1.q j)
    (concatSlot (rvSlot p₀ isConst 2 U hsp.1 (by decide))
      (concatSlot (rvSlot p₀ isConst bV1 V₁ hsp.2.1 hbV1)
        (concatSlot (rvSlot p₀ isConst bV2 V₂ hsp.2.2.1 hbV2)
          (concatSlot (rvSlot p₀ isConst bW1 W₁ hW1c hbW1)
            (concatSlot (rvSlot p₀ isConst bW2 W₂ hW2c hbW2)
              (concatSlot (mkUnifEqSlot p₀ isConst 2 (by decide) U B₀ hsp.1 hr.1)
                (concatSlot (mkUnifSlot p₀ isConst k hk Y₀ hYc.le hr.2.1)
                  (concatSlot
                    (mkPowSlot p₀ isConst rk.p 2 bV1 (by decide) hbV1 U V₁
                      hsp.1 hsp.2.1 hr.2.2.1)
                    (concatSlot
                      (mkPowSlot p₀ isConst rk.q k bW1 hk hbW1 Y₀ W₁
                        hYc.le hW1c hr.2.2.2.1)
                      (concatSlot
                        (mkLeSlot p₀ isConst bV1 bW1 hbV1 hbW1 V₁ W₁
                          hsp.2.1 hW1c hr.2.2.2.2.1)
                        (concatSlot
                          (mkPowSlot p₀ isConst rk1.p 2 bV2 (by decide) hbV2 U V₂
                            hsp.1 hsp.2.2.1 hr.2.2.2.2.2.1)
                          (concatSlot
                            (mkPowSlot p₀ isConst rk1.q k bW2 hk hbW2 Y₀ W₂
                              hYc.le hW2c hr.2.2.2.2.2.2.1)
                            (mkLeSlot p₀ isConst bW2 bV2 hbW2 hbV2 W₂ V₂
                              hW2c hsp.2.2.1 hr.2.2.2.2.2.2.2)))))))))))))

lemma mkUnifKSlot_sat {nv : ℕ} {Ω₀ α β : Type} [Fintype Ω₀] [Fintype α] [Fintype β]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (k : ℕ)
    (rk : UnifRatParams k) (rk1 : UnifRatParams (k + 1)) (hk : 0 < k)
    (B Y : Blk) (B₀ : Ω₀ → β) (Y₀ : Ω₀ → α)
    (hBc : supportCardRV p₀ B₀ = 2) (hUK : predUnifK p₀ B₀ k rk rk1 Y₀)
    (off : ℕ) (hoff : off + unifKVars isConst k rk.p rk.q rk1.p rk1.q ≤ nv)
    (hRB : Realizes T e p₀ B B₀) (hRY : Realizes T e p₀ Y Y₀)
    (hm : MatchesBlock T e off (unifKVars isConst k rk.p rk.q rk1.p rk1.q)
      (mkUnifKSlot p₀ isConst k rk rk1 hk B₀ Y₀ hBc hUK).fn) :
    ∀ t < unifKPrems rk.p rk.q rk1.p rk1.q,
      cmiBit T (unifKPredHas isConst k rk.p rk.q rk1.p rk1.q B Y off t) = 0 := by
  let bV1 := 2 ^ rk.p; let bV2 := 2 ^ rk1.p; let bW1 := k ^ rk.q; let bW2 := k ^ rk1.q
  have hbV1 : 0 < bV1 := by positivity
  have hbV2 : 0 < bV2 := by positivity
  have hbW1 : 0 < bW1 := pow_pos hk _
  have hbW2 : 0 < bW2 := pow_pos hk _
  let w2 := constWidth isConst 2
  let wV1 := constWidth isConst bV1; let wV2 := constWidth isConst bV2
  let wW1 := constWidth isConst bW1; let wW2 := constWidth isConst bW2
  let o0 := off + w2 + wV1 + wV2 + wW1 + wW2
  let o1 := o0 + unifEqVars isConst 2
  let o2 := o1 + unifVars isConst k
  let o3 := o2 + powVars isConst rk.p 2 bV1
  let o4 := o3 + powVars isConst rk.q k bW1
  let o5 := o4 + leVars isConst bV1 bW1
  let o6 := o5 + powVars isConst rk1.p 2 bV2
  let o7 := o6 + powVars isConst rk1.q k bW2
  have hv_uk : unifKVars isConst k rk.p rk.q rk1.p rk1.q =
      constWidth isConst 2 + constWidth isConst (2 ^ rk.p) + constWidth isConst (2 ^ rk1.p) +
        constWidth isConst (k ^ rk.q) + constWidth isConst (k ^ rk1.q) + unifEqVars isConst 2 +
        unifVars isConst k + powVars isConst rk.p 2 (2 ^ rk.p) +
        powVars isConst rk.q k (k ^ rk.q) + leVars isConst (2 ^ rk.p) (k ^ rk.q) +
        powVars isConst rk1.p 2 (2 ^ rk1.p) + powVars isConst rk1.q k (k ^ rk1.q) +
        leVars isConst (k ^ rk1.q) (2 ^ rk1.p) := rfl
  have hYc : supportCardRV p₀ Y₀ = k := (predUnifK_sound hBc hUK).2
  let U := Classical.choose hUK
  let V₁ := Classical.choose (Classical.choose_spec hUK)
  let V₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec hUK))
  let h3 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hUK))
  let W₁ := Classical.choose h3
  let W₂ := Classical.choose (Classical.choose_spec h3)
  let hsp := Classical.choose_spec (Classical.choose_spec h3)
  have hW1c : supportCardRV p₀ W₁ ≤ bW1 :=
    hsp.2.2.2.1.trans_eq (congrArg (· ^ rk.q) hYc)
  have hW2c : supportCardRV p₀ W₂ ≤ bW2 :=
    hsp.2.2.2.2.1.trans_eq (congrArg (· ^ rk1.q) hYc)
  have hr := hsp.2.2.2.2.2
  dsimp only [mkUnifKSlot] at hm
  have hm0 := matchesBlock_cast hm
  have hmR1 := matchesBlock_concat_right hm0
  have hmR2 := matchesBlock_concat_right hmR1
  have hmR3 := matchesBlock_concat_right hmR2
  have hmR4 := matchesBlock_concat_right hmR3
  have hmR5 := matchesBlock_concat_right hmR4
  have hmR6 := matchesBlock_concat_right hmR5
  have hmR7 := matchesBlock_concat_right hmR6
  have hmR8 := matchesBlock_concat_right hmR7
  have hmR9 := matchesBlock_concat_right hmR8
  have hmR10 := matchesBlock_concat_right hmR9
  have hmR11 := matchesBlock_concat_right hmR10
  have hRU := realizes_constWidth T e p₀ isConst 2 U hsp.1 (by decide) off
    (by rw [hv_uk] at hoff; omega) (matchesBlock_concat_left hm0)
  have hRV1 := realizes_constWidth T e p₀ isConst bV1 V₁ hsp.2.1 hbV1 (off + w2)
    (by dsimp only [w2, wV1, bV1]; rw [hv_uk] at hoff; omega) (matchesBlock_concat_left hmR1)
  have hRV2 := realizes_constWidth T e p₀ isConst bV2 V₂ hsp.2.2.1 hbV2 (off + w2 + wV1)
    (by dsimp only [w2, wV1, wV2, bV1, bV2]; rw [hv_uk] at hoff; omega)
    (matchesBlock_offset (off₂ := off + w2 + wV1) rfl (matchesBlock_concat_left hmR2))
  have hRW1 := realizes_constWidth T e p₀ isConst bW1 W₁ hW1c hbW1 (off + w2 + wV1 + wV2)
    (by dsimp only [w2, wV1, wV2, wW1, bV1, bV2, bW1]; rw [hv_uk] at hoff; omega)
    (matchesBlock_offset (off₂ := off + w2 + wV1 + wV2) rfl (matchesBlock_concat_left hmR3))
  have hRW2 := realizes_constWidth T e p₀ isConst bW2 W₂ hW2c hbW2 (off + w2 + wV1 + wV2 + wW1)
    (by dsimp only [w2, wV1, wV2, wW1, wW2, bV1, bV2, bW1, bW2]; rw [hv_uk] at hoff; omega)
    (matchesBlock_offset (off₂ := off + w2 + wV1 + wV2 + wW1) rfl (matchesBlock_concat_left hmR4))
  have hmUB := matchesBlock_offset (off₂ := o0) rfl (matchesBlock_concat_left hmR5)
  have hmY := matchesBlock_offset (off₂ := o1) rfl (matchesBlock_concat_left hmR6)
  have hmPV1 := matchesBlock_offset (off₂ := o2) rfl (matchesBlock_concat_left hmR7)
  have hmPW1 := matchesBlock_offset (off₂ := o3) rfl (matchesBlock_concat_left hmR8)
  have hmLe1 := matchesBlock_offset (off₂ := o4) rfl (matchesBlock_concat_left hmR9)
  have hmPV2 := matchesBlock_offset (off₂ := o5) rfl (matchesBlock_concat_left hmR10)
  have hmPW2 := matchesBlock_offset (off₂ := o6) rfl (matchesBlock_concat_left hmR11)
  have hmLe2 := matchesBlock_offset (off₂ := o7) rfl (matchesBlock_concat_right hmR11)
  let t1 := unifEqPrems; let t2 := t1 + unifPrems; let t3 := t2 + powPrems rk.p
  let t4 := t3 + powPrems rk.q; let t5 := t4 + lePrems; let t6 := t5 + powPrems rk1.p
  let t7 := t6 + powPrems rk1.q
  have hukp : unifKPrems rk.p rk.q rk1.p rk1.q =
      t1 + (t2 - t1) + (t3 - t2) + (t4 - t3) + (t5 - t4) + (t6 - t5) + (t7 - t6) + lePrems := by
    have hdef : unifKPrems rk.p rk.q rk1.p rk1.q =
        unifEqPrems + unifPrems + powPrems rk.p + powPrems rk.q + lePrems +
        powPrems rk1.p + powPrems rk1.q + lePrems := rfl
    dsimp only [t1, t2, t3, t4, t5, t6, t7]; rw [hdef]; omega
  intro t ht; rw [hukp] at ht
  by_cases ht1 : t < t1
  · have hsat := mkUnifEqSlot_sat T e p₀ hpmf isConst 2 (by decide) (off, w2) B U B₀ hsp.1
      hr.1 o0
      (by dsimp [o0, w2, wV1, wV2, wW1, wW2, bV1, bV2, bW1, bW2]; rw [hv_uk] at hoff; omega)
      hRU hRB hmUB t ht1
    rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by rw [unifKPredHas_def, ite_eq_left ht1]
  · by_cases ht2 : t < t2
    · have hsat := mkUnifSlot_sat T e p₀ hpmf isConst k hk Y Y₀ hYc.le hr.2.1 o1
        (by dsimp [o1, o0, w2, wV1, wV2, wW1, wW2, bV1, bV2, bW1, bW2]
            rw [hv_uk] at hoff; omega)
        hRY hmY (t - t1) (by dsimp [t1, t2] at *; omega)
      rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by
        rw [unifKPredHas_def, ite_eq_right ht1, ite_eq_left ht2]
    · by_cases ht3 : t < t3
      · have hsat := mkPowSlot_sat T e p₀ hpmf isConst rk.p 2 bV1 (by decide) hbV1
          (off, w2) (off + w2, wV1) U V₁ hsp.1 hsp.2.1 hr.2.2.1 o2
          (by dsimp [o2, o1, o0, w2, wV1, wV2, wW1, wW2, bV1, bV2, bW1, bW2]
              rw [hv_uk] at hoff; omega)
          hRU hRV1 hmPV1 (t - t2) (by dsimp [t2, t3] at *; omega)
        rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by
          rw [unifKPredHas_def, ite_eq_right ht1, ite_eq_right ht2, ite_eq_left ht3]
      · by_cases ht4 : t < t4
        · have hsat := mkPowSlot_sat T e p₀ hpmf isConst rk.q k bW1 hk hbW1
            Y (off + w2 + wV1 + wV2, wW1) Y₀ W₁ hYc.le hW1c hr.2.2.2.1 o3
            (by dsimp [o3, o2, o1, o0, w2, wV1, wV2, wW1, wW2, bV1, bV2, bW1, bW2]
                rw [hv_uk] at hoff; omega)
            hRY hRW1 hmPW1 (t - t3) (by dsimp [t3, t4] at *; omega)
          rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by
            rw [unifKPredHas_def, ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht3,
              ite_eq_left ht4]
        · by_cases ht5 : t < t5
          · have hsat := mkLeSlot_sat T e p₀ hpmf isConst bV1 bW1 hbV1 hbW1
              (off + w2, wV1) (off + w2 + wV1 + wV2, wW1) V₁ W₁ hsp.2.1 hW1c hr.2.2.2.2.1 o4
              (by dsimp [o4, o3, o2, o1, o0, w2, wV1, wV2, wW1, wW2, bV1, bV2, bW1, bW2]
                  rw [hv_uk] at hoff; omega)
              hRV1 hRW1 hmLe1 (t - t4) (by dsimp [t4, t5] at *; omega)
            rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by
              rw [unifKPredHas_def, ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht3,
                ite_eq_right ht4, ite_eq_left ht5]
          · by_cases ht6 : t < t6
            · have hsat := mkPowSlot_sat T e p₀ hpmf isConst rk1.p 2 bV2 (by decide) hbV2
                (off, w2) (off + w2 + wV1, wV2) U V₂ hsp.1 hsp.2.2.1 hr.2.2.2.2.2.1 o5
                (by dsimp [o5, o4, o3, o2, o1, o0, w2, wV1, wV2, wW1, wW2, bV1, bV2, bW1, bW2]
                    rw [hv_uk] at hoff; omega)
                hRU hRV2 hmPV2 (t - t5) (by dsimp [t5, t6] at *; omega)
              rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by
                rw [unifKPredHas_def, ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht3,
                  ite_eq_right ht4, ite_eq_right ht5, ite_eq_left ht6]
            · by_cases ht7 : t < t7
              · have hsat := mkPowSlot_sat T e p₀ hpmf isConst rk1.q k bW2 hk hbW2
                  Y (off + w2 + wV1 + wV2 + wW1, wW2) Y₀ W₂ hYc.le hW2c hr.2.2.2.2.2.2.1 o6
                  (by dsimp [o6, o5, o4, o3, o2, o1, o0, w2, wV1, wV2, wW1, wW2, bV1, bV2, bW1, bW2]
                      rw [hv_uk] at hoff; omega)
                  hRY hRW2 hmPW2 (t - t6) (by dsimp [t6, t7] at *; omega)
                rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by
                  rw [unifKPredHas_def, ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht3,
                    ite_eq_right ht4, ite_eq_right ht5, ite_eq_right ht6, ite_eq_left ht7]
              · have hsat := mkLeSlot_sat T e p₀ hpmf isConst bW2 bV2 hbW2 hbV2
                  (off + w2 + wV1 + wV2 + wW1, wW2) (off + w2 + wV1, wV2) W₂ V₂ hW2c hsp.2.2.1
                  hr.2.2.2.2.2.2.2 o7
                  (by dsimp [o7, o6, o5, o4, o3, o2, o1, o0, w2, wV1, wV2, wW1, wW2,
                        bV1, bV2, bW1, bW2]
                      rw [hv_uk] at hoff; omega)
                  hRW2 hRV2 hmLe2 (t - t7) (by dsimp [t1, t2, t3, t4, t5, t6, t7] at *; omega)
                rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by
                  rw [unifKPredHas_def, ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht3,
                    ite_eq_right ht4, ite_eq_right ht5, ite_eq_right ht6, ite_eq_right ht7]

private lemma flipSlot_bound_le (isConst : Bool) (j : ℕ) :
    concatBound (constWidth isConst 4) (fun _ ↦ varBound isConst 4)
      (concatBound (constWidth isConst 3) (fun _ ↦ varBound isConst 3)
        (concatBound (constWidth isConst 3) (fun _ ↦ varBound isConst 3)
          (concatBound (unifKVars isConst 4 unifRat4.p unifRat4.q unifRat5.p unifRat5.q)
            (unifKBoundAt isConst 4 unifRat4.p unifRat4.q unifRat5.p unifRat5.q)
            (concatBound (unifKVars isConst 2 unifRat2.p unifRat2.q unifRat3.p unifRat3.q)
              (unifKBoundAt isConst 2 unifRat2.p unifRat2.q unifRat3.p unifRat3.q)
              (concatBound (unifKVars isConst 3 unifRat3.p unifRat3.q unifRat4.p unifRat4.q)
                (unifKBoundAt isConst 3 unifRat3.p unifRat3.q unifRat4.p unifRat4.q)
                (unifKBoundAt isConst 3 unifRat3.p unifRat3.q unifRat4.p unifRat4.q)))))) j ≤
      flipBoundAt isConst j := by
  have hp2 : unifRat2.p = 1 := rfl; have hq2 : unifRat2.q = 2 := rfl
  have hp3 : unifRat3.p = 3 := rfl; have hq3 : unifRat3.q = 2 := rfl
  have hp4 : unifRat4.p = 5 := rfl; have hq4 : unifRat4.q = 3 := rfl
  have hp5 : unifRat5.p = 9 := rfl; have hq5 : unifRat5.q = 4 := rfl
  rw [hp2, hq2, hp3, hq3, hp4, hq4, hp5, hq5]
  have hdef : flipBoundAt isConst j =
      (if j < constWidth isConst 4 then varBound isConst 4
      else if j < constWidth isConst 4 + constWidth isConst 3 + constWidth isConst 3 then
        varBound isConst 3
      else if j < constWidth isConst 4 + constWidth isConst 3 + constWidth isConst 3 +
          unifKVars isConst 4 5 3 9 4 then
        unifKBoundAt isConst 4 5 3 9 4
          (j - (constWidth isConst 4 + constWidth isConst 3 + constWidth isConst 3))
      else if j < constWidth isConst 4 + constWidth isConst 3 + constWidth isConst 3 +
          unifKVars isConst 4 5 3 9 4 + unifKVars isConst 2 1 2 3 2 then
        unifKBoundAt isConst 2 1 2 3 2
          (j - (constWidth isConst 4 + constWidth isConst 3 + constWidth isConst 3 +
            unifKVars isConst 4 5 3 9 4))
      else if j < constWidth isConst 4 + constWidth isConst 3 + constWidth isConst 3 +
          unifKVars isConst 4 5 3 9 4 + unifKVars isConst 2 1 2 3 2 +
          unifKVars isConst 3 3 2 5 3 then
        unifKBoundAt isConst 3 3 2 5 3
          (j - (constWidth isConst 4 + constWidth isConst 3 + constWidth isConst 3 +
            unifKVars isConst 4 5 3 9 4 + unifKVars isConst 2 1 2 3 2))
      else
        unifKBoundAt isConst 3 3 2 5 3
          (j - (constWidth isConst 4 + constWidth isConst 3 + constWidth isConst 3 +
            unifKVars isConst 4 5 3 9 4 + unifKVars isConst 2 1 2 3 2 +
            unifKVars isConst 3 3 2 5 3))) := rfl
  rw [hdef]
  refine concatBound_le _ _ (fun h1 ↦ ?_) (fun h1 ↦ ?_)
  · rw [ite_eq_left h1]
  · refine concatBound_le _ _ (fun h2 ↦ ?_) (fun h2 ↦ ?_)
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · refine concatBound_le _ _ (fun h3 ↦ ?_) (fun h3 ↦ ?_)
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      · refine concatBound_le _ _ (fun h4 ↦ ?_) (fun h4 ↦ ?_)
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          exact le_of_eq (congrArg _ (by omega))
        · refine concatBound_le _ _ (fun h5 ↦ ?_) (fun h5 ↦ ?_)
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_left (by omega)]
            exact le_of_eq (congrArg _ (by omega))
          · refine concatBound_le _ _ (fun h6 ↦ ?_) (fun h6 ↦ ?_)
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_left (by omega)]
              exact le_of_eq (congrArg _ (by omega))
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega)]
              exact le_of_eq (congrArg _ (by omega))

/-- Witness `SlotBlock` for the `predFlip` gadget. -/
noncomputable def mkFlipSlot {Ω₀ αB αF α₁ α₂ : Type} [Fintype Ω₀] [Fintype αB]
    [Fintype αF] [Fintype α₁] [Fintype α₂] (p₀ : PMF Ω₀) (isConst : Bool)
    (B₀ : Ω₀ → αB) (F₀ : Ω₀ → αF) (G₁₀ : Ω₀ → α₁) (G₂₀ : Ω₀ → α₂)
    (hBc : supportCardRV p₀ B₀ = 2) (hFl : predFlip p₀ B₀ F₀ G₁₀ G₂₀) :
    SlotBlock Ω₀ (flipVars isConst) (flipBoundAt isConst) :=
  let hFl' := (predFlip_def p₀ B₀ F₀ G₁₀ G₂₀).mp hFl
  let U := Classical.choose hFl'
  let Z₁ := Classical.choose (Classical.choose_spec hFl')
  let Z₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec hFl'))
  let hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hFl'))
  let hr := hsp.2.2.2
  castSlot
    (by
      have hp2 : unifRat2.p = 1 := rfl; have hq2 : unifRat2.q = 2 := rfl
      have hp3 : unifRat3.p = 3 := rfl; have hq3 : unifRat3.q = 2 := rfl
      have hp4 : unifRat4.p = 5 := rfl; have hq4 : unifRat4.q = 3 := rfl
      have hp5 : unifRat5.p = 9 := rfl; have hq5 : unifRat5.q = 4 := rfl
      have hfl : flipVars isConst =
          constWidth isConst 4 + constWidth isConst 3 + constWidth isConst 3 +
          unifKVars isConst 4 5 3 9 4 + unifKVars isConst 2 1 2 3 2 +
          unifKVars isConst 3 3 2 5 3 + unifKVars isConst 3 3 2 5 3 := rfl
      rw [hp2, hq2, hp3, hq3, hp4, hq4, hp5, hq5, hfl]; ring)
    (fun j _ ↦ flipSlot_bound_le isConst j)
    (concatSlot (rvSlot p₀ isConst 4 U hsp.1 (by decide))
      (concatSlot (rvSlot p₀ isConst 3 Z₁ hsp.2.1 (by decide))
        (concatSlot (rvSlot p₀ isConst 3 Z₂ hsp.2.2.1 (by decide))
          (concatSlot (mkUnifKSlot p₀ isConst 4 unifRat4 unifRat5 (by decide) B₀ U hBc hr.1)
            (concatSlot (mkUnifKSlot p₀ isConst 2 unifRat2 unifRat3 (by decide) B₀ F₀ hBc hr.2.1)
              (concatSlot
                (mkUnifKSlot p₀ isConst 3 unifRat3 unifRat4 (by decide) B₀ Z₁ hBc hr.2.2.2.2.1)
                (mkUnifKSlot p₀ isConst 3 unifRat3 unifRat4 (by decide) B₀ Z₂ hBc
                  hr.2.2.2.2.2.2.2.1)))))))

lemma mkFlipSlot_sat {nv : ℕ} {Ω₀ αB αF α₁ α₂ : Type} [Fintype Ω₀] [Fintype αB]
    [Fintype αF] [Fintype α₁] [Fintype α₂] (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀)
    (p₀ : PMF Ω₀) (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool)
    (B F G₁ G₂ : Blk) (B₀ : Ω₀ → αB) (F₀ : Ω₀ → αF) (G₁₀ : Ω₀ → α₁) (G₂₀ : Ω₀ → α₂)
    (hBc : supportCardRV p₀ B₀ = 2) (hFl : predFlip p₀ B₀ F₀ G₁₀ G₂₀)
    (off : ℕ) (hoff : off + flipVars isConst ≤ nv)
    (hRB : Realizes T e p₀ B B₀) (hRF : Realizes T e p₀ F F₀)
    (hRG1 : Realizes T e p₀ G₁ G₁₀) (hRG2 : Realizes T e p₀ G₂ G₂₀)
    (hm : MatchesBlock T e off (flipVars isConst)
      (mkFlipSlot p₀ isConst B₀ F₀ G₁₀ G₂₀ hBc hFl).fn) :
    ∀ t < flipPrems, cmiBit T (flipPredHas isConst B F G₁ G₂ off t) = 0 := by
  let w4 := constWidth isConst 4; let w3 := constWidth isConst 3
  let o0 := off + w4 + w3 + w3
  let o1 := o0 + unifKVars isConst 4 5 3 9 4
  let o2 := o1 + unifKVars isConst 2 1 2 3 2
  let o3 := o2 + unifKVars isConst 3 3 2 5 3
  have hv_fl : flipVars isConst =
      constWidth isConst 4 + constWidth isConst 3 + constWidth isConst 3 +
        unifKVars isConst 4 5 3 9 4 + unifKVars isConst 2 1 2 3 2 +
        unifKVars isConst 3 3 2 5 3 + unifKVars isConst 3 3 2 5 3 := rfl
  let hFl' := (predFlip_def p₀ B₀ F₀ G₁₀ G₂₀).mp hFl
  let U := Classical.choose hFl'
  let Z₁ := Classical.choose (Classical.choose_spec hFl')
  let Z₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec hFl'))
  let hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hFl'))
  have hr := hsp.2.2.2
  dsimp only [mkFlipSlot] at hm
  have hm0 := matchesBlock_cast hm
  have hmR1 := matchesBlock_concat_right hm0
  have hmR2 := matchesBlock_concat_right hmR1
  have hmR3 := matchesBlock_concat_right hmR2
  have hmR4 := matchesBlock_concat_right hmR3
  have hmR5 := matchesBlock_concat_right hmR4
  have hRU := realizes_constWidth T e p₀ isConst 4 U hsp.1 (by decide) off
    (by rw [hv_fl] at hoff; omega) (matchesBlock_concat_left hm0)
  have hRZ1 := realizes_constWidth T e p₀ isConst 3 Z₁ hsp.2.1 (by decide) (off + w4)
    (by dsimp only [w4]; rw [hv_fl] at hoff; omega) (matchesBlock_concat_left hmR1)
  have hRZ2 := realizes_constWidth T e p₀ isConst 3 Z₂ hsp.2.2.1 (by decide) (off + w4 + w3)
    (by dsimp only [w4, w3]; rw [hv_fl] at hoff; omega)
    (matchesBlock_offset (off₂ := off + w4 + w3) rfl (matchesBlock_concat_left hmR2))
  have hmSU := matchesBlock_offset (off₂ := o0) rfl (matchesBlock_concat_left hmR3)
  have hmSF := matchesBlock_offset (off₂ := o1)
    (by have hp4 : unifRat4.p = 5 := rfl; have hq4 : unifRat4.q = 3 := rfl
        have hp5 : unifRat5.p = 9 := rfl; have hq5 : unifRat5.q = 4 := rfl
        dsimp [o1, o0, w4, w3]; rw [hp4, hq4, hp5, hq5])
    (matchesBlock_concat_left hmR4)
  have hmSZ1 := matchesBlock_offset (off₂ := o2)
    (by have hp2 : unifRat2.p = 1 := rfl; have hq2 : unifRat2.q = 2 := rfl
        have hp3 : unifRat3.p = 3 := rfl; have hq3 : unifRat3.q = 2 := rfl
        have hp4 : unifRat4.p = 5 := rfl; have hq4 : unifRat4.q = 3 := rfl
        have hp5 : unifRat5.p = 9 := rfl; have hq5 : unifRat5.q = 4 := rfl
        dsimp [o2, o1, o0, w4, w3]; rw [hp2, hq2, hp3, hq3, hp4, hq4, hp5, hq5])
    (matchesBlock_concat_left hmR5)
  have hmSZ2 := matchesBlock_offset (off₂ := o3)
    (by have hp2 : unifRat2.p = 1 := rfl; have hq2 : unifRat2.q = 2 := rfl
        have hp3 : unifRat3.p = 3 := rfl; have hq3 : unifRat3.q = 2 := rfl
        have hp4 : unifRat4.p = 5 := rfl; have hq4 : unifRat4.q = 3 := rfl
        have hp5 : unifRat5.p = 9 := rfl; have hq5 : unifRat5.q = 4 := rfl
        dsimp [o3, o2, o1, o0, w4, w3]; rw [hp2, hq2, hp3, hq3, hp4, hq4, hp5, hq5])
    (matchesBlock_concat_right hmR5)
  let t1 := unifKPrems 5 3 9 4; let t2 := t1 + unifKPrems 1 2 3 2
  let t3 := t2 + 2; let t4 := t3 + unifKPrems 3 2 5 3 + 2
  have hp4 : unifRat4.p = 5 := rfl; have hq4 : unifRat4.q = 3 := rfl
  have hp5 : unifRat5.p = 9 := rfl; have hq5 : unifRat5.q = 4 := rfl
  have hp2 : unifRat2.p = 1 := rfl; have hq2 : unifRat2.q = 2 := rfl
  have hp3 : unifRat3.p = 3 := rfl; have hq3 : unifRat3.q = 2 := rfl
  intro t ht; rw [flipPrems_eq] at ht
  by_cases ht1 : t < t1
  · have hsat := mkUnifKSlot_sat T e p₀ hpmf isConst 4 unifRat4 unifRat5 (by decide)
      B (off, w4) B₀ U hBc hr.1 o0
      (by rw [hp4, hq4, hp5, hq5]; dsimp [o0, w4, w3]; rw [hv_fl] at hoff; omega)
      hRB hRU hmSU t (by rw [hp4, hq4, hp5, hq5]; exact ht1)
    rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by
      rw [flipPredHas_def, ite_eq_left ht1, hp4, hq4, hp5, hq5]
  · by_cases ht2 : t < t2
    · have hsat := mkUnifKSlot_sat T e p₀ hpmf isConst 2 unifRat2 unifRat3 (by decide)
        B F B₀ F₀ hBc hr.2.1 o1
        (by rw [hp2, hq2, hp3, hq3]; dsimp [o1, o0, w4, w3]; rw [hv_fl] at hoff; omega)
        hRB hRF hmSF (t - t1) (by rw [hp2, hq2, hp3, hq3]; dsimp [t1, t2] at *; omega)
      rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by
        rw [flipPredHas_def, ite_eq_right ht1, ite_eq_left ht2, hp2, hq2, hp3, hq3]
    · by_cases ht2e : t = t2
      · subst ht2e
        have hFG := realizes_union T e p₀ (fun j ↦ blkMem F j || blkMem G₁ j) (blkMem G₂)
          (fun ω ↦ (F₀ ω, G₁₀ ω)) G₂₀ (realizes_union T e p₀ _ _ F₀ G₁₀ hRF hRG1) hRG2
        have hce := ce_bit_eq_zero_of_realizes T e p₀ hpmf
          (fun j ↦ blkMem F j || blkMem G₁ j || blkMem G₂ j) (blkMem (off, w4))
          (fun ω ↦ ((F₀ ω, G₁₀ ω), G₂₀ ω)) U hFG hRU
          (by have h1 := condEntropyBits_comp_inj_left p₀ (fun ω ↦ (F₀ ω, G₁₀ ω, G₂₀ ω)) U
                (show Function.Injective (fun t : αF × α₁ × α₂ ↦ ((t.1, t.2.1), t.2.2)) from
                  fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h ↦ by
                    simp only [Prod.mk.injEq] at h
                    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl)
              exact h1.2 hr.2.2.1)
        rw [← hce]; exact cmiBit_congr T fun _ _ _ _ ↦ by rw [flipPredHas_def]; rfl
      · by_cases ht2e1 : t = t2 + 1
        · subst ht2e1
          have hG1 : boolSet nv (fun j ↦ flipPredHas isConst B F G₁ G₂ off (t2 + 1) 0 j) =
              boolSet nv (blkMem G₁) := boolSet_eq_of_forall fun j _ ↦ by
            rw [flipPredHas_def, ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht2e,
              ite_eq_left rfl]
            rfl
          have hG2 : boolSet nv (fun j ↦ flipPredHas isConst B F G₁ G₂ off (t2 + 1) 1 j) =
              boolSet nv (blkMem G₂) := boolSet_eq_of_forall fun j _ ↦ by
            rw [flipPredHas_def, ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht2e,
              ite_eq_left rfl]
            rfl
          have hF : boolSet nv (fun j ↦ flipPredHas isConst B F G₁ G₂ off (t2 + 1) 2 j) =
              boolSet nv (blkMem F) := boolSet_eq_of_forall fun j _ ↦ by
            rw [flipPredHas_def, ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht2e,
              ite_eq_left rfl]
            rfl
          exact cmiBit_eq_zero_of_realizes T e p₀ hpmf
            (fun s j ↦ flipPredHas isConst B F G₁ G₂ off (t2 + 1) s j) G₁₀ G₂₀ F₀
            (fun ω₁ ω₂ h1 h2 ↦ by rw [hG1]; exact hRG1 ω₁ ω₂ h1 h2)
            (fun ω₁ ω₂ h1 h2 ↦ by rw [hG2]; exact hRG2 ω₁ ω₂ h1 h2)
            (fun ω₁ ω₂ h1 h2 ↦ by rw [hF]; exact hRF ω₁ ω₂ h1 h2) hr.2.2.2.1
        · by_cases ht4 : t < t4
          · let dt := t - t3; let uPre := unifKPrems 3 2 5 3
            by_cases hdt : dt < uPre
            · have hsat := mkUnifKSlot_sat T e p₀ hpmf isConst 3 unifRat3 unifRat4 (by decide)
                B (off + w4, w3) B₀ Z₁ hBc hr.2.2.2.2.1 o2
                (by rw [hp3, hq3, hp4, hq4]; dsimp [o2, o1, o0, w4, w3]
                    rw [hv_fl] at hoff; omega)
                hRB hRZ1 hmSZ1 dt (by rw [hp3, hq3, hp4, hq4]; exact hdt)
              rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by
                rw [flipPredHas_def, ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht2e,
                  ite_eq_right ht2e1, ite_eq_left ht4]
                dsimp only [dt, uPre]; rw [ite_eq_left hdt, hp3, hq3, hp4, hq4]
            · by_cases hdte : dt = uPre
              · have hmi := mi_bit_eq_zero_of_realizes T e p₀ hpmf
                  (blkMem (off + w4, w3)) (blkMem G₁) Z₁ G₁₀ hRZ1 hRG1 hr.2.2.2.2.2.1
                rw [← hmi]; exact cmiBit_congr T fun _ _ _ _ ↦ by
                  rw [flipPredHas_def, ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht2e,
                    ite_eq_right ht2e1, ite_eq_left ht4]
                  dsimp only [w4, w3, t1, t2, t3, t4, dt, uPre]
                  rw [ite_eq_right hdt, ite_eq_left hdte]
              · have hce := ce_bit_eq_zero_of_realizes T e p₀ hpmf
                  (blkMem (off, w4)) (fun j ↦ blkMem G₁ j || blkMem (off + w4, w3) j)
                  U (fun ω ↦ (G₁₀ ω, Z₁ ω)) hRU
                  (realizes_union T e p₀ _ _ G₁₀ Z₁ hRG1 hRZ1) hr.2.2.2.2.2.2.1
                rw [← hce]; exact cmiBit_congr T fun _ _ _ _ ↦ by
                  rw [flipPredHas_def, ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht2e,
                    ite_eq_right ht2e1, ite_eq_left ht4]
                  dsimp only [w4, w3, t1, t2, t3, t4, dt, uPre]
                  rw [ite_eq_right hdt, ite_eq_right hdte]
          · let dt := t - t4; let uPre := unifKPrems 3 2 5 3
            by_cases hdt : dt < uPre
            · have hsat := mkUnifKSlot_sat T e p₀ hpmf isConst 3 unifRat3 unifRat4 (by decide)
                B (off + w4 + w3, w3) B₀ Z₂ hBc hr.2.2.2.2.2.2.2.1 o3
                (by rw [hp3, hq3, hp4, hq4]; dsimp [o3, o2, o1, o0, w4, w3]
                    rw [hv_fl] at hoff; omega)
                hRB hRZ2 hmSZ2 dt (by rw [hp3, hq3, hp4, hq4]; exact hdt)
              rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by
                rw [flipPredHas_def, ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht2e,
                  ite_eq_right ht2e1, ite_eq_right ht4]
                dsimp only [dt, uPre]; rw [ite_eq_left hdt, hp3, hq3, hp4, hq4]
            · by_cases hdte : dt = uPre
              · have hmi := mi_bit_eq_zero_of_realizes T e p₀ hpmf
                  (blkMem (off + w4 + w3, w3)) (blkMem G₂) Z₂ G₂₀ hRZ2 hRG2
                  hr.2.2.2.2.2.2.2.2.1
                rw [← hmi]; exact cmiBit_congr T fun _ _ _ _ ↦ by
                  rw [flipPredHas_def, ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht2e,
                    ite_eq_right ht2e1, ite_eq_right ht4]
                  dsimp only [w4, w3, t1, t2, t3, t4, dt, uPre]
                  rw [ite_eq_right hdt, ite_eq_left hdte]
              · have hce := ce_bit_eq_zero_of_realizes T e p₀ hpmf
                  (blkMem (off, w4)) (fun j ↦ blkMem G₂ j || blkMem (off + w4 + w3, w3) j)
                  U (fun ω ↦ (G₂₀ ω, Z₂ ω)) hRU
                  (realizes_union T e p₀ _ _ G₂₀ Z₂ hRG2 hRZ2) hr.2.2.2.2.2.2.2.2.2
                rw [← hce]; exact cmiBit_congr T fun _ _ _ _ ↦ by
                  rw [flipPredHas_def, ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht2e,
                    ite_eq_right ht2e1, ite_eq_right ht4]
                  dsimp only [w4, w3, t1, t2, t3, t4, dt, uPre]
                  rw [ite_eq_right hdt, ite_eq_right hdte]

private lemma satBaseSlot_bound_le (isConst : Bool) (kU p₁ q₁ p₂ q₂ j : ℕ) :
    concatBound (constWidth isConst kU) (fun _ ↦ varBound isConst kU)
      (unifKBoundAt isConst kU p₁ q₁ p₂ q₂) j ≤
      satBaseBoundAt isConst kU p₁ q₁ p₂ q₂ j := by
  have hdef : satBaseBoundAt isConst kU p₁ q₁ p₂ q₂ j =
      (if j < constWidth isConst kU then varBound isConst kU
      else unifKBoundAt isConst kU p₁ q₁ p₂ q₂ (j - constWidth isConst kU)) := rfl
  rw [hdef]
  refine concatBound_le _ _ (fun h1 ↦ ?_) (fun h1 ↦ ?_)
  · rw [ite_eq_left h1]
  · rw [ite_eq_right (by omega)]

/-- Witness `SlotBlock` for the `predSatBase` gadget. -/
noncomputable def mkSatBaseSlot {Ω₀ αB αE αV αVb αF : Type} [Fintype Ω₀] [Fintype αB]
    [Fintype αE] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    (p₀ : PMF Ω₀) (isConst : Bool) (kU : ℕ) (rk : UnifRatParams kU)
    (rk1 : UnifRatParams (kU + 1)) (hkU : 0 < kU) (S Sbar : Finset (Fin k))
    (B₀ : Ω₀ → αB) (E₀ : Ω₀ → αE) (V₀ : Ω₀ → Fin k → αV) (Vb₀ : Ω₀ → Fin k → αVb)
    (F₀ : Ω₀ → αF) (hBc : supportCardRV p₀ B₀ = 2)
    (hSB : predSatBase p₀ B₀ kU rk rk1 S Sbar E₀ V₀ Vb₀ F₀) :
    SlotBlock Ω₀ (satBaseVars isConst kU rk.p rk.q rk1.p rk1.q)
      (satBaseBoundAt isConst kU rk.p rk.q rk1.p rk1.q) :=
  let hSB' := (predSatBase_def p₀ B₀ kU rk rk1 S Sbar E₀ V₀ Vb₀ F₀).mp hSB
  let U := Classical.choose hSB'; let hsp := Classical.choose_spec hSB'
  have hsb : constWidth isConst kU + unifKVars isConst kU rk.p rk.q rk1.p rk1.q =
      satBaseVars isConst kU rk.p rk.q rk1.p rk1.q := rfl
  castSlot hsb
    (fun j _ ↦ satBaseSlot_bound_le isConst kU rk.p rk.q rk1.p rk1.q j)
    (concatSlot (rvSlot p₀ isConst kU U hsp.1 hkU)
      (mkUnifKSlot p₀ isConst kU rk rk1 hkU B₀ U hBc hsp.2.1))

lemma mkSatBaseSlot_sat {nv : ℕ} {Ω₀ αB αE αV αVb αF : Type} [Fintype Ω₀] [Fintype αB]
    [Fintype αE] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (kU : ℕ) (rk : UnifRatParams kU)
    (rk1 : UnifRatParams (kU + 1)) (hkU : 0 < kU) (S Sbar : Finset (Fin k))
    (B F : Blk) (eHas sHas sbHas : ℕ → Bool)
    (B₀ : Ω₀ → αB) (E₀ : Ω₀ → αE) (V₀ : Ω₀ → Fin k → αV) (Vb₀ : Ω₀ → Fin k → αVb)
    (F₀ : Ω₀ → αF) (hBc : supportCardRV p₀ B₀ = 2)
    (hSB : predSatBase p₀ B₀ kU rk rk1 S Sbar E₀ V₀ Vb₀ F₀)
    (off : ℕ) (hoff : off + satBaseVars isConst kU rk.p rk.q rk1.p rk1.q ≤ nv)
    (hRB : Realizes T e p₀ B B₀) (hRF : Realizes T e p₀ F F₀)
    (hRE : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv eHas) ω₁ = T.proj (boolSet nv eHas) ω₂ ↔ E₀ (e ω₁) = E₀ (e ω₂)))
    (hRS : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv sHas) ω₁ = T.proj (boolSet nv sHas) ω₂ ↔
        maskRV V₀ S (e ω₁) = maskRV V₀ S (e ω₂)))
    (hRSb : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv sbHas) ω₁ = T.proj (boolSet nv sbHas) ω₂ ↔
        maskRV Vb₀ Sbar (e ω₁) = maskRV Vb₀ Sbar (e ω₂)))
    (hm : MatchesBlock T e off (satBaseVars isConst kU rk.p rk.q rk1.p rk1.q)
      (mkSatBaseSlot p₀ isConst kU rk rk1 hkU S Sbar B₀ E₀ V₀ Vb₀ F₀ hBc hSB).fn) :
    ∀ t < satBasePrems rk.p rk.q rk1.p rk1.q,
      cmiBit T (satBasePredHas isConst kU rk.p rk.q rk1.p rk1.q B F eHas sHas sbHas off t) = 0 := by
  let wU := constWidth isConst kU
  have hv_sb : satBaseVars isConst kU rk.p rk.q rk1.p rk1.q =
      constWidth isConst kU + unifKVars isConst kU rk.p rk.q rk1.p rk1.q := rfl
  let hSB' := (predSatBase_def p₀ B₀ kU rk rk1 S Sbar E₀ V₀ Vb₀ F₀).mp hSB
  let U := Classical.choose hSB'; let hsp := Classical.choose_spec hSB'
  dsimp only [mkSatBaseSlot] at hm
  have hm0 := matchesBlock_cast hm
  have hRU := realizes_constWidth T e p₀ isConst kU U hsp.1 hkU off (by rw [hv_sb] at hoff; omega)
    (matchesBlock_concat_left hm0)
  have hmSU := matchesBlock_concat_right hm0
  let t1 := unifKPrems rk.p rk.q rk1.p rk1.q
  intro t ht; rw [satBasePrems_eq] at ht
  by_cases ht1 : t < t1
  · have hsat := mkUnifKSlot_sat T e p₀ hpmf isConst kU rk rk1 hkU B (off, wU) B₀ U hBc hsp.2.1
      (off + wU) (by dsimp only [wU]; rw [hv_sb] at hoff; omega) hRB hRU hmSU t ht1
    rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by rw [satBasePredHas_def, ite_eq_left ht1]
  · by_cases ht1e : t = t1
    · subst ht1e
      have hSSb := realizes_union T e p₀ sHas sbHas _ _ hRS hRSb
      have hESSb := realizes_union T e p₀ eHas (fun j ↦ sHas j || sbHas j) E₀
        (fun ω ↦ (maskRV V₀ S ω, maskRV Vb₀ Sbar ω)) hRE hSSb
      have hESSb' : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
          (T.proj (boolSet nv (fun j ↦ eHas j || sHas j || sbHas j)) ω₁ =
            T.proj (boolSet nv (fun j ↦ eHas j || sHas j || sbHas j)) ω₂ ↔
            (E₀ (e ω₁), (maskRV V₀ S (e ω₁), maskRV Vb₀ Sbar (e ω₁))) =
              (E₀ (e ω₂), (maskRV V₀ S (e ω₂), maskRV Vb₀ Sbar (e ω₂)))) := by
        intro ω₁ ω₂ he1 he2
        rw [show boolSet nv (fun j ↦ eHas j || sHas j || sbHas j) =
          boolSet nv (fun j ↦ eHas j || (sHas j || sbHas j)) from
            boolSet_eq_of_forall fun j _ ↦ Bool.or_assoc _ _ _]
        exact hESSb ω₁ ω₂ he1 he2
      have hmi : mutualInfoBits p₀ U
          (fun ω ↦ (E₀ ω, (maskRV V₀ S ω, maskRV Vb₀ Sbar ω))) = 0 := by
        rw [mi_congr_of_eq_iff_on_support
          (B₂ := fun ω ↦ (E₀ ω, maskRV V₀ S ω, maskRV Vb₀ Sbar ω))
          (fun _ _ _ _ ↦ Iff.rfl) (fun _ _ _ _ ↦ by simp only [Prod.mk.injEq])]
        exact hsp.2.2.1
      have hmi' := mi_bit_eq_zero_of_realizes T e p₀ hpmf (blkMem (off, wU))
        (fun j ↦ eHas j || sHas j || sbHas j) U _ hRU hESSb' hmi
      rw [← hmi']; exact cmiBit_congr T fun _ _ _ _ ↦ by
        rw [satBasePredHas_def, ite_eq_right ht1, ite_eq_left rfl]
    · have ht2 : t = t1 + 1 := by dsimp only [t1] at *; omega
      subst ht2
      have hSE := realizes_union T e p₀ (fun j ↦ sHas j || sbHas j) eHas
        (fun ω ↦ (maskRV V₀ S ω, maskRV Vb₀ Sbar ω)) E₀
        (realizes_union T e p₀ sHas sbHas _ _ hRS hRSb) hRE
      have hSEU := realizes_union T e p₀ (fun j ↦ sHas j || sbHas j || eHas j)
        (blkMem (off, wU)) (fun ω ↦ ((maskRV V₀ S ω, maskRV Vb₀ Sbar ω), E₀ ω)) U hSE hRU
      have hce : condEntropyBits p₀ F₀
          (fun ω ↦ (((maskRV V₀ S ω, maskRV Vb₀ Sbar ω), E₀ ω), U ω)) = 0 := by
        have h := condEntropyBits_comp_inj_right p₀ F₀
          (fun ω ↦ (maskRV V₀ S ω, maskRV Vb₀ Sbar ω, E₀ ω, U ω))
          (show Function.Injective (fun t : (Fin k → Option αV) × (Fin k → Option αVb) × αE × _ ↦
            (((t.1, t.2.1), t.2.2.1), t.2.2.2)) from
            fun ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ h ↦ by
              simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl)
        exact h.2 hsp.2.2.2
      have hce' := ce_bit_eq_zero_of_realizes T e p₀ hpmf (blkMem F)
        (fun j ↦ sHas j || sbHas j || eHas j || blkMem (off, wU) j) F₀ _ hRF hSEU hce
      rw [← hce']; exact cmiBit_congr T fun _ _ _ _ ↦ by
        rw [satBasePredHas_def, ite_eq_right ht1, ite_eq_right ht1e]

end GadgetSlots

end Papers.arxiv_2408_02550
