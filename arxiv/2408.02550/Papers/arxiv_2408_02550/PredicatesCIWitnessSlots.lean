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

public import Papers.arxiv_2408_02550.PredicatesCIWitnessBase

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

import all Papers.arxiv_2408_02550.Defs
import all Papers.arxiv_2408_02550.PredicatesBasic
import all Papers.arxiv_2408_02550.PredicatesCISlots

/-!
# Gadget Witness Fillers for `compileAEIP`

Constructs `SlotBlock` fillers (`mkUnifSlot`, `mkUnifEqSlot`, `mkPowSlot`, `mkProd2Slot`,
`mkGesqrtSlot`, `mkLeSlot`, `mkUnifKSlot`, `mkFlipSlot`, `mkSatBaseSlot`), variable-bound
positivity / constant-width lemmas, and zero-CMI satisfaction proofs for every gadget in
`compileAEIP`.

## Main declarations

- `varBound_pos`, `satBaseBoundAt_pos`: positivity of per-variable cardinality bounds.
- `powBoundAt_true` .. `satBaseBoundAt_true`: constant-width (`isConst = true`) bound `= 2`.
- `mkUnifSlot`, `mkUnifEqSlot`, `mkUnifKSlot`, `mkFlipSlot`, `mkSatBaseSlot`: gadget fillers.
- `mkUnifSlot_sat` .. `mkSatBaseSlot_sat`: zero-CMI satisfaction lemmas.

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

private lemma varBound_true (b : ℕ) : varBound true b = 2 := rfl

lemma varBound_pos (isConst : Bool) {b : ℕ} (hb : 0 < b) : 0 < varBound isConst b := by
  have hdef : varBound isConst b = if isConst then 2 else b := rfl
  rw [hdef]; cases isConst <;> simp [hb]

private lemma powBoundAt_pos (isConst : Bool) (l bY bG : ℕ) (hbY : 0 < bY) (hbG : 0 < bG)
    (j : ℕ) : 0 < powBoundAt isConst l bY bG j := by
  have hdef : powBoundAt isConst l bY bG j =
      (if j < l * constWidth isConst bY then varBound isConst bY
      else if j < l * constWidth isConst bY + 4 * constWidth isConst bG then varBound isConst bG
      else varBound isConst bY) := rfl
  rw [hdef]; split_ifs
  · exact varBound_pos isConst hbY
  · exact varBound_pos isConst hbG
  · exact varBound_pos isConst hbY

private lemma prod2BoundAt_pos (isConst : Bool) (b₀ b₁ bG : ℕ) (hb₀ : 0 < b₀) (hb₁ : 0 < b₁)
    (hbG : 0 < bG) (j : ℕ) : 0 < prod2BoundAt isConst b₀ b₁ bG j := by
  have hdef : prod2BoundAt isConst b₀ b₁ bG j =
      (if j < constWidth isConst b₀ then varBound isConst b₀
      else if j < constWidth isConst b₀ + constWidth isConst b₁ then varBound isConst b₁
      else if j < constWidth isConst b₀ + constWidth isConst b₁ + 4 * constWidth isConst bG then
        varBound isConst bG
      else if j < 4 * constWidth isConst b₀ + constWidth isConst b₁ +
          4 * constWidth isConst bG then
        varBound isConst b₀
      else varBound isConst b₁) := rfl
  rw [hdef]; split_ifs
  · exact varBound_pos isConst hb₀
  · exact varBound_pos isConst hb₁
  · exact varBound_pos isConst hbG
  · exact varBound_pos isConst hb₀
  · exact varBound_pos isConst hb₁

private lemma gesqrtBoundAt_pos (isConst : Bool) (bY bG : ℕ) (hbY : 0 < bY) (hbG : 0 < bG)
    (j : ℕ) : 0 < gesqrtBoundAt isConst bY bG j := by
  have hdef : gesqrtBoundAt isConst bY bG j =
      (if j < 2 * constWidth isConst bG then varBound isConst bG
      else if j < 2 * constWidth isConst bG + 5 * constWidth isConst bY then varBound isConst bY
      else if j < 7 * constWidth isConst bG + 5 * constWidth isConst bY then varBound isConst bG
      else varBound isConst bY) := rfl
  rw [hdef]; split_ifs
  · exact varBound_pos isConst hbG
  · exact varBound_pos isConst hbY
  · exact varBound_pos isConst hbG
  · exact varBound_pos isConst hbY

private lemma leBoundAt_pos (isConst : Bool) (bY bZ : ℕ) (hbY : 0 < bY) (hbZ : 0 < bZ)
    (j : ℕ) : 0 < leBoundAt isConst bY bZ j := by
  have hdef : leBoundAt isConst bY bZ j =
      (if j < constWidth isConst (bY * bZ) then varBound isConst (bY * bZ)
      else if j < constWidth isConst (bY * bZ) + prod2Vars isConst bY bZ (bY * bZ) then
        prod2BoundAt isConst bY bZ (bY * bZ) (j - constWidth isConst (bY * bZ))
      else gesqrtBoundAt isConst bZ (bY * bZ)
        (j - constWidth isConst (bY * bZ) - prod2Vars isConst bY bZ (bY * bZ))) := rfl
  rw [hdef]; split_ifs
  · exact varBound_pos isConst (Nat.mul_pos hbY hbZ)
  · exact prod2BoundAt_pos isConst bY bZ (bY * bZ) hbY hbZ (Nat.mul_pos hbY hbZ) _
  · exact gesqrtBoundAt_pos isConst bZ (bY * bZ) hbZ (Nat.mul_pos hbY hbZ) _

private lemma ite_pos {p : Prop} [Decidable p] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    0 < if p then a else b := by split_ifs <;> assumption

private lemma unifKBoundAt_pos (isConst : Bool) (k p₁ q₁ p₂ q₂ : ℕ) (hk : 0 < k) (j : ℕ) :
    0 < unifKBoundAt isConst k p₁ q₁ p₂ q₂ j := by
  have hp1 : 0 < 2 ^ p₁ := by positivity
  have hp2 : 0 < 2 ^ p₂ := by positivity
  have hq1 : 0 < k ^ q₁ := pow_pos hk _
  have hq2 : 0 < k ^ q₂ := pow_pos hk _
  have hub1 : unifEqBoundAt isConst 2 = varBound isConst 2 := rfl
  have hub2 : unifBoundAt isConst k = varBound isConst k := rfl
  have hdef : unifKBoundAt isConst k p₁ q₁ p₂ q₂ j =
      (let bV1 := 2 ^ p₁; let bV2 := 2 ^ p₂; let bW1 := k ^ q₁; let bW2 := k ^ q₂
      let w2 := constWidth isConst 2
      let wV1 := constWidth isConst bV1; let wV2 := constWidth isConst bV2
      let wW1 := constWidth isConst bW1; let wW2 := constWidth isConst bW2
      let c0 := w2 + wV1 + wV2 + wW1 + wW2
      let c1 := c0 + unifEqVars isConst 2
      let c2 := c1 + unifVars isConst k
      let c3 := c2 + powVars isConst p₁ 2 bV1
      let c4 := c3 + powVars isConst q₁ k bW1
      let c5 := c4 + leVars isConst bV1 bW1
      let c6 := c5 + powVars isConst p₂ 2 bV2
      let c7 := c6 + powVars isConst q₂ k bW2
      if j < w2 then varBound isConst 2
      else if j < w2 + wV1 then varBound isConst bV1
      else if j < w2 + wV1 + wV2 then varBound isConst bV2
      else if j < w2 + wV1 + wV2 + wW1 then varBound isConst bW1
      else if j < c0 then varBound isConst bW2
      else if j < c1 then unifEqBoundAt isConst 2
      else if j < c2 then unifBoundAt isConst k
      else if j < c3 then powBoundAt isConst p₁ 2 bV1 (j - c2)
      else if j < c4 then powBoundAt isConst q₁ k bW1 (j - c3)
      else if j < c5 then leBoundAt isConst bV1 bW1 (j - c4)
      else if j < c6 then powBoundAt isConst p₂ 2 bV2 (j - c5)
      else if j < c7 then powBoundAt isConst q₂ k bW2 (j - c6)
      else leBoundAt isConst bW2 bV2 (j - c7)) := rfl
  rw [hdef, hub1, hub2]
  exact ite_pos (varBound_pos isConst (by decide))
    (ite_pos (varBound_pos isConst hp1)
      (ite_pos (varBound_pos isConst hp2)
        (ite_pos (varBound_pos isConst hq1)
          (ite_pos (varBound_pos isConst hq2)
            (ite_pos (varBound_pos isConst (by decide))
              (ite_pos (varBound_pos isConst hk)
                (ite_pos (powBoundAt_pos isConst p₁ 2 (2 ^ p₁) (by decide) hp1 _)
                  (ite_pos (powBoundAt_pos isConst q₁ k (k ^ q₁) hk hq1 _)
                    (ite_pos (leBoundAt_pos isConst (2 ^ p₁) (k ^ q₁) hp1 hq1 _)
                      (ite_pos (powBoundAt_pos isConst p₂ 2 (2 ^ p₂) (by decide) hp2 _)
                        (ite_pos (powBoundAt_pos isConst q₂ k (k ^ q₂) hk hq2 _)
                          (leBoundAt_pos isConst (k ^ q₂) (2 ^ p₂) hq2 hp2 _))))))))))))

lemma satBaseBoundAt_pos (isConst : Bool) (kU p₁ q₁ p₂ q₂ : ℕ) (hkU : 0 < kU)
    (j : ℕ) : 0 < satBaseBoundAt isConst kU p₁ q₁ p₂ q₂ j := by
  have hdef : satBaseBoundAt isConst kU p₁ q₁ p₂ q₂ j =
      (if j < constWidth isConst kU then varBound isConst kU
      else unifKBoundAt isConst kU p₁ q₁ p₂ q₂ (j - constWidth isConst kU)) := rfl
  rw [hdef]; split_ifs
  · exact varBound_pos isConst hkU
  · exact unifKBoundAt_pos isConst kU p₁ q₁ p₂ q₂ hkU _

lemma powBoundAt_true (l bY bG j : ℕ) : powBoundAt true l bY bG j = 2 := by
  have hdef : powBoundAt true l bY bG j =
      (if j < l * constWidth true bY then varBound true bY
      else if j < l * constWidth true bY + 4 * constWidth true bG then varBound true bG
      else varBound true bY) := rfl
  rw [hdef, varBound_true, varBound_true]; split_ifs <;> rfl

lemma prod2BoundAt_true (b₀ b₁ bG j : ℕ) : prod2BoundAt true b₀ b₁ bG j = 2 := by
  have hdef : prod2BoundAt true b₀ b₁ bG j =
      (if j < constWidth true b₀ then varBound true b₀
      else if j < constWidth true b₀ + constWidth true b₁ then varBound true b₁
      else if j < constWidth true b₀ + constWidth true b₁ + 4 * constWidth true bG then
        varBound true bG
      else if j < 4 * constWidth true b₀ + constWidth true b₁ + 4 * constWidth true bG then
        varBound true b₀
      else varBound true b₁) := rfl
  rw [hdef, varBound_true, varBound_true, varBound_true]; split_ifs <;> rfl

lemma gesqrtBoundAt_true (bY bG j : ℕ) : gesqrtBoundAt true bY bG j = 2 := by
  have hdef : gesqrtBoundAt true bY bG j =
      (if j < 2 * constWidth true bG then varBound true bG
      else if j < 2 * constWidth true bG + 5 * constWidth true bY then varBound true bY
      else if j < 7 * constWidth true bG + 5 * constWidth true bY then varBound true bG
      else varBound true bY) := rfl
  rw [hdef, varBound_true, varBound_true]; split_ifs <;> rfl

lemma leBoundAt_true (bY bZ j : ℕ) : leBoundAt true bY bZ j = 2 := by
  have hdef : leBoundAt true bY bZ j =
      (if j < constWidth true (bY * bZ) then varBound true (bY * bZ)
      else if j < constWidth true (bY * bZ) + prod2Vars true bY bZ (bY * bZ) then
        prod2BoundAt true bY bZ (bY * bZ) (j - constWidth true (bY * bZ))
      else gesqrtBoundAt true bZ (bY * bZ)
        (j - constWidth true (bY * bZ) - prod2Vars true bY bZ (bY * bZ))) := rfl
  rw [hdef]
  split_ifs
  · exact varBound_true _
  · exact prod2BoundAt_true _ _ _ _
  · exact gesqrtBoundAt_true _ _ _

private lemma ite_eq_two {p : Prop} [Decidable p] {a b : ℕ} (ha : a = 2) (hb : b = 2) :
    (if p then a else b) = 2 := by split_ifs <;> assumption

lemma unifKBoundAt_true (k p₁ q₁ p₂ q₂ j : ℕ) :
    unifKBoundAt true k p₁ q₁ p₂ q₂ j = 2 := by
  have hub1 : unifEqBoundAt true 2 = 2 := rfl
  have hub2 : unifBoundAt true k = 2 := rfl
  have hdef : unifKBoundAt true k p₁ q₁ p₂ q₂ j =
      (let bV1 := 2 ^ p₁; let bV2 := 2 ^ p₂; let bW1 := k ^ q₁; let bW2 := k ^ q₂
      let w2 := constWidth true 2
      let wV1 := constWidth true bV1; let wV2 := constWidth true bV2
      let wW1 := constWidth true bW1; let wW2 := constWidth true bW2
      let c0 := w2 + wV1 + wV2 + wW1 + wW2
      let c1 := c0 + unifEqVars true 2
      let c2 := c1 + unifVars true k
      let c3 := c2 + powVars true p₁ 2 bV1
      let c4 := c3 + powVars true q₁ k bW1
      let c5 := c4 + leVars true bV1 bW1
      let c6 := c5 + powVars true p₂ 2 bV2
      let c7 := c6 + powVars true q₂ k bW2
      if j < w2 then 2 else if j < w2 + wV1 then 2 else if j < w2 + wV1 + wV2 then 2
      else if j < w2 + wV1 + wV2 + wW1 then 2 else if j < c0 then 2
      else if j < c1 then unifEqBoundAt true 2
      else if j < c2 then unifBoundAt true k
      else if j < c3 then powBoundAt true p₁ 2 bV1 (j - c2)
      else if j < c4 then powBoundAt true q₁ k bW1 (j - c3)
      else if j < c5 then leBoundAt true bV1 bW1 (j - c4)
      else if j < c6 then powBoundAt true p₂ 2 bV2 (j - c5)
      else if j < c7 then powBoundAt true q₂ k bW2 (j - c6)
      else leBoundAt true bW2 bV2 (j - c7)) := rfl
  rw [hdef, hub1, hub2]
  exact ite_eq_two rfl (ite_eq_two rfl (ite_eq_two rfl (ite_eq_two rfl (ite_eq_two rfl
    (ite_eq_two rfl (ite_eq_two rfl (ite_eq_two (powBoundAt_true _ _ _ _)
      (ite_eq_two (powBoundAt_true _ _ _ _) (ite_eq_two (leBoundAt_true _ _ _)
        (ite_eq_two (powBoundAt_true _ _ _ _) (ite_eq_two (powBoundAt_true _ _ _ _)
          (leBoundAt_true _ _ _))))))))))))

lemma flipBoundAt_true (j : ℕ) : flipBoundAt true j = 2 := by
  have hdef : flipBoundAt true j =
      (let w4 := constWidth true 4; let w3 := constWidth true 3
      let c0 := w4 + w3 + w3
      let c1 := c0 + unifKVars true 4 5 3 9 4
      let c2 := c1 + unifKVars true 2 1 2 3 2
      let c3 := c2 + unifKVars true 3 3 2 5 3
      if j < w4 then varBound true 4
      else if j < c0 then varBound true 3
      else if j < c1 then unifKBoundAt true 4 5 3 9 4 (j - c0)
      else if j < c2 then unifKBoundAt true 2 1 2 3 2 (j - c1)
      else if j < c3 then unifKBoundAt true 3 3 2 5 3 (j - c2)
      else unifKBoundAt true 3 3 2 5 3 (j - c3)) := rfl
  rw [hdef, varBound_true, varBound_true]
  exact ite_eq_two rfl (ite_eq_two rfl (ite_eq_two (unifKBoundAt_true _ _ _ _ _ _)
    (ite_eq_two (unifKBoundAt_true _ _ _ _ _ _)
      (ite_eq_two (unifKBoundAt_true _ _ _ _ _ _) (unifKBoundAt_true _ _ _ _ _ _)))))

lemma satBaseBoundAt_true (kU p₁ q₁ p₂ q₂ j : ℕ) :
    satBaseBoundAt true kU p₁ q₁ p₂ q₂ j = 2 := by
  have hdef : satBaseBoundAt true kU p₁ q₁ p₂ q₂ j =
      (if j < constWidth true kU then varBound true kU
      else unifKBoundAt true kU p₁ q₁ p₂ q₂ (j - constWidth true kU)) := rfl
  rw [hdef, varBound_true]
  split_ifs
  · rfl
  · exact unifKBoundAt_true _ _ _ _ _ _

lemma concatBound_le {v₁ : ℕ} {b₁ b₂ : ℕ → ℕ} (x rhs : ℕ)
    (h1 : x < v₁ → b₁ x ≤ rhs) (h2 : v₁ ≤ x → b₂ (x - v₁) ≤ rhs) :
    concatBound v₁ b₁ b₂ x ≤ rhs := by
  have hcb : concatBound v₁ b₁ b₂ x = if x < v₁ then b₁ x else b₂ (x - v₁) := rfl
  rw [hcb]
  split_ifs with h
  · exact h1 h
  · exact h2 (Nat.not_lt.1 h)

private lemma triplePredHas_sat {nv : ℕ} {Ω₀ α₁ α₂ α₃ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm)
    (Y₁ Y₂ Y₃ : Blk) (Y₁₀ : Ω₀ → α₁) (Y₂₀ : Ω₀ → α₂) (Y₃₀ : Ω₀ → α₃)
    (h1 : Realizes T e p₀ Y₁ Y₁₀) (h2 : Realizes T e p₀ Y₂ Y₂₀) (h3 : Realizes T e p₀ Y₃ Y₃₀)
    (htri : predTriple p₀ Y₁₀ Y₂₀ Y₃₀) :
    ∀ t < 6, cmiBit T (triplePredHas Y₁ Y₂ Y₃ t) = 0 := by
  rw [predTriple_def] at htri; rcases htri with ⟨c1, c2, c3, m12, m13, m23⟩
  intro t ht
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · refine (cmiBit_congr T fun s _ j _ ↦ by rw [triplePredHas_def]; rfl).trans
      (ce_bit_eq_zero_of_realizes T e p₀ hpmf (blkMem Y₁) (fun j ↦ blkMem Y₂ j || blkMem Y₃ j)
        Y₁₀ (fun ω ↦ (Y₂₀ ω, Y₃₀ ω)) h1 (realizes_union T e p₀ _ _ Y₂₀ Y₃₀ h2 h3) c1)
  · refine (cmiBit_congr T fun s _ j _ ↦ by rw [triplePredHas_def]; rfl).trans
      (ce_bit_eq_zero_of_realizes T e p₀ hpmf (blkMem Y₂) (fun j ↦ blkMem Y₁ j || blkMem Y₃ j)
        Y₂₀ (fun ω ↦ (Y₁₀ ω, Y₃₀ ω)) h2 (realizes_union T e p₀ _ _ Y₁₀ Y₃₀ h1 h3) c2)
  · refine (cmiBit_congr T fun s _ j _ ↦ by rw [triplePredHas_def]; rfl).trans
      (ce_bit_eq_zero_of_realizes T e p₀ hpmf (blkMem Y₃) (fun j ↦ blkMem Y₁ j || blkMem Y₂ j)
        Y₃₀ (fun ω ↦ (Y₁₀ ω, Y₂₀ ω)) h3 (realizes_union T e p₀ _ _ Y₁₀ Y₂₀ h1 h2) c3)
  · refine (cmiBit_congr T fun s _ j _ ↦ by rw [triplePredHas_def]; rfl).trans
      (mi_bit_eq_zero_of_realizes T e p₀ hpmf (blkMem Y₁) (blkMem Y₂) Y₁₀ Y₂₀ h1 h2 m12)
  · refine (cmiBit_congr T fun s _ j _ ↦ by rw [triplePredHas_def]; rfl).trans
      (mi_bit_eq_zero_of_realizes T e p₀ hpmf (blkMem Y₁) (blkMem Y₃) Y₁₀ Y₃₀ h1 h3 m13)
  · refine (cmiBit_congr T fun s _ j _ ↦ by rw [triplePredHas_def]; rfl).trans
      (mi_bit_eq_zero_of_realizes T e p₀ hpmf (blkMem Y₂) (blkMem Y₃) Y₂₀ Y₃₀ h2 h3 m23)

/-- Witness `SlotBlock` for the `predUnif` gadget. -/
noncomputable def mkUnifSlot {Ω₀ α : Type} [Fintype Ω₀] [Fintype α]
    (p₀ : PMF Ω₀) (isConst : Bool) (bound : ℕ) (hb_pos : 0 < bound)
    (Y₀ : Ω₀ → α) (hYb : supportCardRV p₀ Y₀ ≤ bound) (hU : predUnif p₀ Y₀) :
    SlotBlock Ω₀ (unifVars isConst bound) (fun _ ↦ unifBoundAt isConst bound) :=
  let U₁ := Classical.choose hU
  let U₂ := Classical.choose (Classical.choose_spec hU)
  let hsp := Classical.choose_spec (Classical.choose_spec hU)
  have huv : constWidth isConst bound + constWidth isConst bound = unifVars isConst bound := by
    have hdef : unifVars isConst bound = 2 * constWidth isConst bound := rfl
    rw [hdef]; omega
  castSlot huv
    (fun j _ ↦ by
      have hcb : concatBound (constWidth isConst bound) (fun _ ↦ varBound isConst bound)
          (fun _ ↦ varBound isConst bound) j =
          if j < constWidth isConst bound then varBound isConst bound
          else varBound isConst bound := rfl
      have hub : unifBoundAt isConst bound = varBound isConst bound := rfl
      rw [hcb, hub]; split_ifs <;> rfl)
    (concatSlot (rvSlot p₀ isConst bound U₁ (hsp.1.trans hYb) hb_pos)
      (rvSlot p₀ isConst bound U₂ (hsp.2.1.trans hYb) hb_pos))

lemma mkUnifSlot_sat {nv : ℕ} {Ω₀ α : Type} [Fintype Ω₀] [Fintype α]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (bound : ℕ) (hb_pos : 0 < bound)
    (Y : Blk) (Y₀ : Ω₀ → α) (hYb : supportCardRV p₀ Y₀ ≤ bound) (hU : predUnif p₀ Y₀)
    (off : ℕ) (hoff : off + unifVars isConst bound ≤ nv) (hRY : Realizes T e p₀ Y Y₀)
    (hm : MatchesBlock T e off (unifVars isConst bound)
      (mkUnifSlot p₀ isConst bound hb_pos Y₀ hYb hU).fn) :
    ∀ t < unifPrems, cmiBit T (unifPredHas isConst bound Y off t) = 0 := by
  let w := constWidth isConst bound
  have huv : unifVars isConst bound = w + w := by
    have hdef : unifVars isConst bound = 2 * constWidth isConst bound := rfl
    dsimp only [w]; rw [hdef]; omega
  let U₁ := Classical.choose hU
  let U₂ := Classical.choose (Classical.choose_spec hU)
  let hsp := Classical.choose_spec (Classical.choose_spec hU)
  dsimp only [mkUnifSlot] at hm
  have hm0 := matchesBlock_cast hm
  have hR1 := realizes_constWidth T e p₀ isConst bound U₁ (hsp.1.trans hYb) hb_pos off
    (by rw [huv] at hoff; omega) (matchesBlock_concat_left hm0)
  have hR2 := realizes_constWidth T e p₀ isConst bound U₂ (hsp.2.1.trans hYb) hb_pos (off + w)
    (by rw [huv] at hoff; omega) (matchesBlock_concat_right hm0)
  intro t ht; rw [unifPrems_eq] at ht
  exact (cmiBit_congr T fun _ _ _ _ ↦ rfl).trans
    (triplePredHas_sat T e p₀ hpmf Y (off, w) (off + w, w) Y₀ U₁ U₂ hRY hR1 hR2 hsp.2.2 t ht)

/-- Witness `SlotBlock` for the `predUnifEq` gadget. -/
noncomputable def mkUnifEqSlot {Ω₀ α β : Type} [Fintype Ω₀] [Fintype α] [Fintype β]
    (p₀ : PMF Ω₀) (isConst : Bool) (boundY : ℕ) (hb_pos : 0 < boundY)
    (Y₀ : Ω₀ → α) (Z₀ : Ω₀ → β) (hYb : supportCardRV p₀ Y₀ ≤ boundY)
    (hUE : predUnifEq p₀ Y₀ Z₀) :
    SlotBlock Ω₀ (unifEqVars isConst boundY) (fun _ ↦ unifEqBoundAt isConst boundY) :=
  let U₁ := Classical.choose hUE
  let U₂ := Classical.choose (Classical.choose_spec hUE)
  let U₃ := Classical.choose (Classical.choose_spec (Classical.choose_spec hUE))
  let hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hUE))
  have hueq : constWidth isConst boundY + (constWidth isConst boundY + constWidth isConst boundY) =
      unifEqVars isConst boundY := by
    have hdef : unifEqVars isConst boundY = 3 * constWidth isConst boundY := rfl
    rw [hdef]; omega
  castSlot hueq
    (fun j _ ↦ by
      have hcb1 : ∀ (b1 b2 : ℕ → ℕ) (x : ℕ), concatBound (constWidth isConst boundY) b1 b2 x =
          if x < constWidth isConst boundY then b1 x
          else b2 (x - constWidth isConst boundY) := fun _ _ _ ↦ rfl
      have hub : unifEqBoundAt isConst boundY = varBound isConst boundY := rfl
      rw [hcb1, hcb1, hub]; split_ifs <;> rfl)
    (concatSlot (rvSlot p₀ isConst boundY U₁ (hsp.1.trans hYb) hb_pos)
      (concatSlot (rvSlot p₀ isConst boundY U₂ (hsp.2.1.trans hYb) hb_pos)
        (rvSlot p₀ isConst boundY U₃ (hsp.2.2.1.trans hYb) hb_pos)))

lemma mkUnifEqSlot_sat {nv : ℕ} {Ω₀ α β : Type} [Fintype Ω₀] [Fintype α] [Fintype β]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (boundY : ℕ) (hb_pos : 0 < boundY)
    (Y Z : Blk) (Y₀ : Ω₀ → α) (Z₀ : Ω₀ → β) (hYb : supportCardRV p₀ Y₀ ≤ boundY)
    (hUE : predUnifEq p₀ Y₀ Z₀) (off : ℕ) (hoff : off + unifEqVars isConst boundY ≤ nv)
    (hRY : Realizes T e p₀ Y Y₀) (hRZ : Realizes T e p₀ Z Z₀)
    (hm : MatchesBlock T e off (unifEqVars isConst boundY)
      (mkUnifEqSlot p₀ isConst boundY hb_pos Y₀ Z₀ hYb hUE).fn) :
    ∀ t < unifEqPrems, cmiBit T (unifEqPredHas isConst boundY Y Z off t) = 0 := by
  let w := constWidth isConst boundY
  have hueq : unifEqVars isConst boundY = w + w + w := by
    have hdef : unifEqVars isConst boundY = 3 * constWidth isConst boundY := rfl
    dsimp only [w]; rw [hdef]; omega
  let U₁ := Classical.choose hUE
  let U₂ := Classical.choose (Classical.choose_spec hUE)
  let U₃ := Classical.choose (Classical.choose_spec (Classical.choose_spec hUE))
  let hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hUE))
  dsimp only [mkUnifEqSlot] at hm
  have hm0 := matchesBlock_cast hm
  have hm23 := matchesBlock_concat_right hm0
  have hR1 := realizes_constWidth T e p₀ isConst boundY U₁ (hsp.1.trans hYb) hb_pos off
    (by rw [hueq] at hoff; omega) (matchesBlock_concat_left hm0)
  have hR2 := realizes_constWidth T e p₀ isConst boundY U₂ (hsp.2.1.trans hYb) hb_pos (off + w)
    (by rw [hueq] at hoff; omega) (matchesBlock_concat_left hm23)
  have hR3 := realizes_constWidth T e p₀ isConst boundY U₃ (hsp.2.2.1.trans hYb) hb_pos
    (off + 2 * w) (by rw [hueq] at hoff; omega)
    (matchesBlock_offset (off₂ := off + 2 * w) (by omega) (matchesBlock_concat_right hm23))
  intro t ht; rw [unifEqPrems_eq] at ht
  by_cases ht6 : t < 6
  · refine (cmiBit_congr T fun _ _ _ _ ↦ by rw [unifEqPredHas_def, ite_eq_left ht6]).trans
      (triplePredHas_sat T e p₀ hpmf Y (off, w) (off + w, w) Y₀ U₁ U₂ hRY hR1 hR2
        hsp.2.2.2.1 t ht6)
  · refine (cmiBit_congr T fun _ _ _ _ ↦ by rw [unifEqPredHas_def, ite_eq_right ht6]).trans
      (triplePredHas_sat T e p₀ hpmf Z (off, w) (off + 2 * w, w) Z₀ U₁ U₃ hRZ hR1 hR3
        hsp.2.2.2.2 (t - 6) (by omega))

private lemma powSlot_bound_le (isConst : Bool) (l bY bG j : ℕ) :
    concatBound (l * constWidth isConst bY)
      (arrayBound (constWidth isConst bY) (fun _ _ ↦ varBound isConst bY))
      (concatBound (constWidth isConst bG) (fun _ ↦ varBound isConst bG)
        (concatBound (unifEqVars isConst bG) (fun _ ↦ unifEqBoundAt isConst bG)
          (arrayBound (3 * constWidth isConst bY) (fun _ _ ↦ unifEqBoundAt isConst bY)))) j ≤
      powBoundAt isConst l bY bG j := by
  have hueqG : unifEqVars isConst bG = 3 * constWidth isConst bG := rfl
  have hubG : unifEqBoundAt isConst bG = varBound isConst bG := rfl
  have hubY : unifEqBoundAt isConst bY = varBound isConst bY := rfl
  have hab : ∀ (step : ℕ) (b : ℕ → ℕ → ℕ) (x : ℕ),
      arrayBound step b x = b (x / step) (x % step) := fun _ _ _ ↦ rfl
  have hdef : powBoundAt isConst l bY bG j =
      (if j < l * constWidth isConst bY then varBound isConst bY
      else if j < l * constWidth isConst bY + 4 * constWidth isConst bG then varBound isConst bG
      else varBound isConst bY) := rfl
  rw [hdef]
  refine concatBound_le _ _ (fun h1 ↦ ?_) (fun h1 ↦ ?_)
  · rw [hab, ite_eq_left h1]
  · refine concatBound_le _ _ (fun h2 ↦ ?_) (fun h2 ↦ ?_)
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · refine concatBound_le _ _ (fun h3 ↦ ?_) (fun h3 ↦ ?_)
      · rw [hueqG] at h3; rw [hubG, ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [hueqG] at h3
        rw [hab, hubY, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Witness `SlotBlock` for the `predPow` gadget. -/
noncomputable def mkPowSlot {Ω₀ α β : Type} [Fintype Ω₀] [Fintype α] [Fintype β]
    (p₀ : PMF Ω₀) (isConst : Bool) (l bY bG : ℕ) (hbY : 0 < bY) (hbG : 0 < bG)
    (Y₀ : Ω₀ → α) (G₀ : Ω₀ → β) (hYb : supportCardRV p₀ Y₀ ≤ bY)
    (hGb : supportCardRV p₀ G₀ ≤ bG) (hPow : predPow l p₀ Y₀ G₀) :
    SlotBlock Ω₀ (powVars isConst l bY bG) (powBoundAt isConst l bY bG) :=
  let wY := constWidth isConst bY; let wG := constWidth isConst bG
  let Z := Classical.choose hPow
  let U := Classical.choose (Classical.choose_spec hPow)
  let hsp := Classical.choose_spec (Classical.choose_spec hPow)
  let hUc : supportCardRV p₀ U ≤ bG := (predUnifEq_sound hsp.2.2.1).2.2.symm.trans_le hGb
  let sZ := arraySlot l wY fun i ↦ rvSlot p₀ isConst bY (Z i) ((hsp.1 i).trans hYb) hbY
  let sU := rvSlot p₀ isConst bG U hUc hbG
  let sGU := mkUnifEqSlot p₀ isConst bG hbG G₀ U hGb hsp.2.2.1
  let sYZ := arraySlot l (3 * wY) fun i ↦
    mkUnifEqSlot p₀ isConst bY hbY Y₀ (Z i) hYb (hsp.2.2.2.2.2 i).1
  have hpv : l * wY + (wG + (unifEqVars isConst bG + l * (3 * wY))) =
      powVars isConst l bY bG := by
    have hueqG : unifEqVars isConst bG = 3 * wG := rfl
    have hdef : powVars isConst l bY bG = 4 * l * wY + 4 * wG := rfl
    rw [hueqG, hdef]; ring
  castSlot hpv
    (fun j _ ↦ powSlot_bound_le isConst l bY bG j)
    (concatSlot sZ (concatSlot sU (concatSlot sGU sYZ)))

lemma mkPowSlot_sat {nv : ℕ} {Ω₀ α β : Type} [Fintype Ω₀] [Fintype α] [Fintype β]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (l bY bG : ℕ) (hbY : 0 < bY)
    (hbG : 0 < bG) (Y G : Blk) (Y₀ : Ω₀ → α) (G₀ : Ω₀ → β)
    (hYb : supportCardRV p₀ Y₀ ≤ bY) (hGb : supportCardRV p₀ G₀ ≤ bG)
    (hPow : predPow l p₀ Y₀ G₀) (off : ℕ) (hoff : off + powVars isConst l bY bG ≤ nv)
    (hRY : Realizes T e p₀ Y Y₀) (hRG : Realizes T e p₀ G G₀)
    (hm : MatchesBlock T e off (powVars isConst l bY bG)
      (mkPowSlot p₀ isConst l bY bG hbY hbG Y₀ G₀ hYb hGb hPow).fn) :
    ∀ t < powPrems l, cmiBit T (powPredHas isConst l bY bG Y G off t) = 0 := by
  let wY := constWidth isConst bY; let wG := constWidth isConst bG
  let Z := Classical.choose hPow
  let U := Classical.choose (Classical.choose_spec hPow)
  let hsp := Classical.choose_spec (Classical.choose_spec hPow)
  have hUc : supportCardRV p₀ U ≤ bG := (predUnifEq_sound hsp.2.2.1).2.2.symm.trans_le hGb
  have hwY : 0 < wY := constWidth_pos isConst bY
  have hueqG : unifEqVars isConst bG = 3 * constWidth isConst bG := rfl
  have hueqY : unifEqVars isConst bY = 3 * constWidth isConst bY := rfl
  have hv_pow : powVars isConst l bY bG =
      4 * (l * constWidth isConst bY) + 4 * constWidth isConst bG := by
    have hdef : powVars isConst l bY bG =
        4 * l * constWidth isConst bY + 4 * constWidth isConst bG := rfl
    rw [hdef]; ring
  dsimp only [mkPowSlot] at hm
  have hm0 := matchesBlock_cast hm
  have hmZ := matchesBlock_arraySlot hwY (matchesBlock_concat_left hm0)
  have hmR1 := matchesBlock_concat_right hm0
  have hmU := matchesBlock_concat_left hmR1
  have hmR2 := matchesBlock_concat_right hmR1
  have hmGU := matchesBlock_offset (off₂ := off + l * wY + wG) rfl
    (matchesBlock_concat_left hmR2)
  have hmYZ := matchesBlock_arraySlot (by omega : 0 < 3 * wY)
    (matchesBlock_offset (off₂ := off + l * wY + 4 * wG)
      (by have h1 : off + l * wY + wG + unifEqVars isConst bG = off + l * wY + 4 * wG := by
            change off + l * wY + wG + 3 * wG = off + l * wY + 4 * wG; omega
          exact h1)
      (matchesBlock_concat_right hmR2))
  have hRZ : ∀ i : Fin l, Realizes T e p₀ (off + i.1 * wY, wY) (Z i) := fun i ↦
    realizes_constWidth T e p₀ isConst bY (Z i) ((hsp.1 i).trans hYb) hbY (off + i.1 * wY)
      (by have h1 : i.1 * wY + wY ≤ l * wY := by
            calc i.1 * wY + wY = (i.1 + 1) * wY := by ring
              _ ≤ l * wY := Nat.mul_le_mul_right wY i.2
          rw [hv_pow] at hoff; dsimp only [wY] at h1 ⊢; omega)
      (hmZ i)
  have hRU : Realizes T e p₀ (off + l * wY, wG) U :=
    realizes_constWidth T e p₀ isConst bG U hUc hbG (off + l * wY)
      (by rw [hv_pow] at hoff; dsimp only [wY, wG]; omega) hmU
  have hRZall := realizes_concat T e p₀ off wY l Z hRZ
  intro t ht; rw [powPrems_eq] at ht
  by_cases ht12 : t < 12
  · have hsat := mkUnifEqSlot_sat T e p₀ hpmf isConst bG hbG G (off + l * wY, wG) G₀ U hGb
      hsp.2.2.1 (off + l * wY + wG)
      (by rw [hueqG] at *; rw [hv_pow] at hoff; dsimp only [wY, wG]; omega)
      hRG hRU hmGU t (by rw [unifEqPrems_eq]; exact ht12)
    rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by rw [powPredHas_def, ite_eq_left ht12]
  · by_cases ht12e : t = 12
    · subst ht12e
      refine (cmiBit_congr T fun _ _ _ _ ↦ by rw [powPredHas_def]; rfl).trans
        (ce_bit_eq_zero_of_realizes T e p₀ hpmf (blkMem (off + l * wY, wG))
          (blkMem (off, l * wY)) U (fun ω (i : Fin l) ↦ Z i ω) hRU hRZall hsp.2.2.2.1)
    · by_cases ht13e : t = 13
      · subst ht13e
        refine (cmiBit_congr T fun _ _ _ _ ↦ by rw [powPredHas_def]; rfl).trans
          (ce_bit_eq_zero_of_realizes T e p₀ hpmf (blkMem (off, l * wY))
            (blkMem (off + l * wY, wG)) (fun ω (i : Fin l) ↦ Z i ω) U hRZall hRU hsp.2.2.2.2.1)
      · let q := (t - 14) / 13; let r := (t - 14) % 13
        have hq : q < l := Nat.div_lt_of_lt_mul (by omega)
        have hYZq := hsp.2.2.2.2.2 ⟨q, hq⟩
        by_cases hr12 : r < 12
        · have hsat := mkUnifEqSlot_sat T e p₀ hpmf isConst bY hbY Y (off + q * wY, wY) Y₀
            (Z ⟨q, hq⟩) hYb hYZq.1 (off + l * wY + 4 * wG + q * (3 * wY))
            (by have h1 : q * (3 * wY) + 3 * wY ≤ 3 * (l * wY) := by
                  calc q * (3 * wY) + 3 * wY = (q + 1) * (3 * wY) := by ring
                    _ ≤ l * (3 * wY) := Nat.mul_le_mul_right (3 * wY) hq
                    _ = 3 * (l * wY) := by ring
                rw [hueqY] at *; rw [hv_pow] at hoff; dsimp only [wY, wG] at h1 ⊢; omega)
            hRY (hRZ ⟨q, hq⟩) (hmYZ ⟨q, hq⟩) r (by rw [unifEqPrems_eq]; exact hr12)
          rw [← hsat]; refine cmiBit_congr T fun _ _ _ _ ↦ ?_
          rw [powPredHas_def, ite_eq_right ht12, ite_eq_right ht12e, ite_eq_right ht13e]
          dsimp only [q, r, wY, wG]; rw [ite_eq_left hr12]
          rw [show off + l * constWidth isConst bY + constWidth isConst bG +
              3 * constWidth isConst bG + (t - 14) / 13 * (3 * constWidth isConst bY) =
            off + l * constWidth isConst bY + 4 * constWidth isConst bG +
              (t - 14) / 13 * (3 * constWidth isConst bY) by ring]
        · have hRZlt := realizes_concat T e p₀ off wY q (fun j ω ↦ Z ⟨j.1, by omega⟩ ω)
            (fun j ↦ hRZ ⟨j.1, by omega⟩)
          refine (cmiBit_congr T fun _ _ _ _ ↦ ?_).trans
            (mi_bit_eq_zero_of_realizes T e p₀ hpmf (blkMem (off + q * wY, wY))
              (blkMem (off, q * wY)) (Z ⟨q, hq⟩) (fun ω (j : Fin q) ↦ Z ⟨j.1, by omega⟩ ω)
              (hRZ ⟨q, hq⟩) hRZlt hYZq.2)
          rw [powPredHas_def, ite_eq_right ht12, ite_eq_right ht12e, ite_eq_right ht13e]
          dsimp only [q, r, wY, wG]; rw [ite_eq_right hr12]

private lemma prod2Slot_bound_le (isConst : Bool) (b₀ b₁ bG j : ℕ) :
    concatBound (constWidth isConst b₀) (fun _ ↦ varBound isConst b₀)
      (concatBound (constWidth isConst b₁) (fun _ ↦ varBound isConst b₁)
        (concatBound (constWidth isConst bG) (fun _ ↦ varBound isConst bG)
          (concatBound (unifEqVars isConst bG) (fun _ ↦ unifEqBoundAt isConst bG)
            (concatBound (unifEqVars isConst b₀) (fun _ ↦ unifEqBoundAt isConst b₀)
              (fun _ ↦ unifEqBoundAt isConst b₁))))) j ≤
      prod2BoundAt isConst b₀ b₁ bG j := by
  have hueq0 : unifEqVars isConst b₀ = 3 * constWidth isConst b₀ := rfl
  have hueq1 : unifEqVars isConst b₁ = 3 * constWidth isConst b₁ := rfl
  have hueqG : unifEqVars isConst bG = 3 * constWidth isConst bG := rfl
  have hub0 : unifEqBoundAt isConst b₀ = varBound isConst b₀ := rfl
  have hub1 : unifEqBoundAt isConst b₁ = varBound isConst b₁ := rfl
  have hubG : unifEqBoundAt isConst bG = varBound isConst bG := rfl
  have hdef : prod2BoundAt isConst b₀ b₁ bG j =
      (if j < constWidth isConst b₀ then varBound isConst b₀
      else if j < constWidth isConst b₀ + constWidth isConst b₁ then varBound isConst b₁
      else if j < constWidth isConst b₀ + constWidth isConst b₁ + 4 * constWidth isConst bG then
        varBound isConst bG
      else if j < 4 * constWidth isConst b₀ + constWidth isConst b₁ +
          4 * constWidth isConst bG then
        varBound isConst b₀
      else varBound isConst b₁) := rfl
  rw [hdef]
  refine concatBound_le _ _ (fun h1 ↦ ?_) (fun h1 ↦ ?_)
  · rw [ite_eq_left h1]
  · refine concatBound_le _ _ (fun h2 ↦ ?_) (fun h2 ↦ ?_)
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · refine concatBound_le _ _ (fun h3 ↦ ?_) (fun h3 ↦ ?_)
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      · refine concatBound_le _ _ (fun h4 ↦ ?_) (fun h4 ↦ ?_)
        · rw [hueqG] at h4
          rw [hubG, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        · refine concatBound_le _ _ (fun h5 ↦ ?_) (fun h5 ↦ ?_)
          · rw [hueqG, hueq0] at *
            rw [hub0, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_left (by omega)]
          · rw [hueqG, hueq0] at *
            rw [hub1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega)]

private noncomputable def mkProd2Slot {Ω₀ α₀ α₁ β : Type} [Fintype Ω₀] [Fintype α₀]
    [Fintype α₁] [Fintype β] (p₀ : PMF Ω₀) (isConst : Bool) (b₀ b₁ bG : ℕ)
    (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hbG : 0 < bG)
    (Y₀₀ : Ω₀ → α₀) (Y₁₀ : Ω₀ → α₁) (G₀ : Ω₀ → β)
    (hY0b : supportCardRV p₀ Y₀₀ ≤ b₀) (hY1b : supportCardRV p₀ Y₁₀ ≤ b₁)
    (hGb : supportCardRV p₀ G₀ ≤ bG)
    (hProd : predProd p₀ (fun i : Fin 2 ↦ if i.1 = 0 then Sum.inl ∘ Y₀₀ else Sum.inr ∘ Y₁₀) G₀) :
    SlotBlock Ω₀ (prod2Vars isConst b₀ b₁ bG) (prod2BoundAt isConst b₀ b₁ bG) :=
  let Z := Classical.choose hProd
  let U := Classical.choose (Classical.choose_spec hProd)
  let hsp := Classical.choose_spec (Classical.choose_spec hProd)
  let hZ0c : supportCardRV p₀ (Z 0) ≤ b₀ :=
    ((hsp.1 0).trans_eq (by simp [supportCardRV_comp_inj_map p₀ Y₀₀ Sum.inl_injective])).trans hY0b
  let hZ1c : supportCardRV p₀ (Z 1) ≤ b₁ :=
    ((hsp.1 1).trans_eq (by simp [supportCardRV_comp_inj_map p₀ Y₁₀ Sum.inr_injective])).trans hY1b
  let hUc : supportCardRV p₀ U ≤ bG := (predUnifEq_sound hsp.2.2.1).2.2.symm.trans_le hGb
  let sZ0 := rvSlot p₀ isConst b₀ (Z 0) hZ0c hb₀
  let sZ1 := rvSlot p₀ isConst b₁ (Z 1) hZ1c hb₁
  let sU := rvSlot p₀ isConst bG U hUc hbG
  let sGU := mkUnifEqSlot p₀ isConst bG hbG G₀ U hGb hsp.2.2.1
  let s0 := mkUnifEqSlot p₀ isConst b₀ hb₀ Y₀₀ (Z 0) hY0b
    (predUnifEq_of_comp_inj_left Sum.inl_injective (hsp.2.2.2.2.2 0).1)
  let s1 := mkUnifEqSlot p₀ isConst b₁ hb₁ Y₁₀ (Z 1) hY1b
    (predUnifEq_of_comp_inj_left Sum.inr_injective (hsp.2.2.2.2.2 1).1)
  have hp2v : constWidth isConst b₀ + (constWidth isConst b₁ + (constWidth isConst bG +
      (unifEqVars isConst bG + (unifEqVars isConst b₀ + unifEqVars isConst b₁)))) =
      prod2Vars isConst b₀ b₁ bG := by
    have h0 : unifEqVars isConst b₀ = 3 * constWidth isConst b₀ := rfl
    have h1 : unifEqVars isConst b₁ = 3 * constWidth isConst b₁ := rfl
    have hG : unifEqVars isConst bG = 3 * constWidth isConst bG := rfl
    have hdef : prod2Vars isConst b₀ b₁ bG =
        4 * constWidth isConst b₀ + 4 * constWidth isConst b₁ + 4 * constWidth isConst bG := rfl
    rw [h0, h1, hG, hdef]; ring
  castSlot hp2v
    (fun j _ ↦ prod2Slot_bound_le isConst b₀ b₁ bG j)
    (concatSlot sZ0 (concatSlot sZ1 (concatSlot sU (concatSlot sGU (concatSlot s0 s1)))))

private lemma mkProd2Slot_sat {nv : ℕ} {Ω₀ α₀ α₁ β : Type} [Fintype Ω₀] [Fintype α₀]
    [Fintype α₁] [Fintype β] (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (b₀ b₁ bG : ℕ)
    (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hbG : 0 < bG) (Y₀ Y₁ G : Blk)
    (Y₀₀ : Ω₀ → α₀) (Y₁₀ : Ω₀ → α₁) (G₀ : Ω₀ → β)
    (hY0b : supportCardRV p₀ Y₀₀ ≤ b₀) (hY1b : supportCardRV p₀ Y₁₀ ≤ b₁)
    (hGb : supportCardRV p₀ G₀ ≤ bG)
    (hProd : predProd p₀ (fun i : Fin 2 ↦ if i.1 = 0 then Sum.inl ∘ Y₀₀ else Sum.inr ∘ Y₁₀) G₀)
    (off : ℕ) (hoff : off + prod2Vars isConst b₀ b₁ bG ≤ nv)
    (hRY0 : Realizes T e p₀ Y₀ Y₀₀) (hRY1 : Realizes T e p₀ Y₁ Y₁₀)
    (hRG : Realizes T e p₀ G G₀)
    (hm : MatchesBlock T e off (prod2Vars isConst b₀ b₁ bG)
      (mkProd2Slot p₀ isConst b₀ b₁ bG hb₀ hb₁ hbG Y₀₀ Y₁₀ G₀ hY0b hY1b hGb hProd).fn) :
    ∀ t < prod2Prems, cmiBit T (prod2PredHas isConst b₀ b₁ bG Y₀ Y₁ G off t) = 0 := by
  let w₀ := constWidth isConst b₀; let w₁ := constWidth isConst b₁; let wG := constWidth isConst bG
  let Z := Classical.choose hProd
  let U := Classical.choose (Classical.choose_spec hProd)
  let hsp := Classical.choose_spec (Classical.choose_spec hProd)
  have hZ0c : supportCardRV p₀ (Z 0) ≤ b₀ :=
    ((hsp.1 0).trans_eq (by simp [supportCardRV_comp_inj_map p₀ Y₀₀ Sum.inl_injective])).trans hY0b
  have hZ1c : supportCardRV p₀ (Z 1) ≤ b₁ :=
    ((hsp.1 1).trans_eq (by simp [supportCardRV_comp_inj_map p₀ Y₁₀ Sum.inr_injective])).trans hY1b
  have hUc : supportCardRV p₀ U ≤ bG := (predUnifEq_sound hsp.2.2.1).2.2.symm.trans_le hGb
  have hUE0 := predUnifEq_of_comp_inj_left Sum.inl_injective (hsp.2.2.2.2.2 0).1
  have hUE1 := predUnifEq_of_comp_inj_left Sum.inr_injective (hsp.2.2.2.2.2 1).1
  have hueq0 : unifEqVars isConst b₀ = 3 * constWidth isConst b₀ := rfl
  have hueq1 : unifEqVars isConst b₁ = 3 * constWidth isConst b₁ := rfl
  have hueqG : unifEqVars isConst bG = 3 * constWidth isConst bG := rfl
  have hv_p : prod2Vars isConst b₀ b₁ bG =
      4 * constWidth isConst b₀ + 4 * constWidth isConst b₁ + 4 * constWidth isConst bG := rfl
  dsimp only [mkProd2Slot] at hm
  have hm0 := matchesBlock_cast hm
  have hmR1 := matchesBlock_concat_right hm0
  have hmR2 := matchesBlock_concat_right hmR1
  have hmR3 := matchesBlock_concat_right hmR2
  have hmR4 := matchesBlock_concat_right hmR3
  have hRZ0 := realizes_constWidth T e p₀ isConst b₀ (Z 0) hZ0c hb₀ off
    (by rw [hv_p] at hoff; change off + w₀ ≤ nv; omega) (matchesBlock_concat_left hm0)
  have hRZ1 := realizes_constWidth T e p₀ isConst b₁ (Z 1) hZ1c hb₁ (off + w₀)
    (by rw [hv_p] at hoff; change off + w₀ + w₁ ≤ nv; omega) (matchesBlock_concat_left hmR1)
  have hRU := realizes_constWidth T e p₀ isConst bG U hUc hbG (off + w₀ + w₁)
    (by rw [hv_p] at hoff; change off + w₀ + w₁ + wG ≤ nv; omega)
    (matchesBlock_offset (off₂ := off + w₀ + w₁) (by omega) (matchesBlock_concat_left hmR2))
  have hmGU := matchesBlock_offset (off₂ := off + w₀ + w₁ + wG) (by omega)
    (matchesBlock_concat_left hmR3)
  have hme0 := matchesBlock_offset (off₂ := off + w₀ + w₁ + 4 * wG)
    (by change off + w₀ + w₁ + wG + unifEqVars isConst bG = off + w₀ + w₁ + 4 * wG
        rw [hueqG]; omega)
    (matchesBlock_concat_left hmR4)
  have hme1 := matchesBlock_offset (off₂ := off + 4 * w₀ + w₁ + 4 * wG)
    (by change off + w₀ + w₁ + wG + unifEqVars isConst bG + unifEqVars isConst b₀ =
          off + 4 * w₀ + w₁ + 4 * wG
        rw [hueqG, hueq0]; omega)
    (matchesBlock_concat_right hmR4)
  have hRZall : Realizes T e p₀ (off, w₀ + w₁) (fun ω (i : Fin 2) ↦ Z i ω) :=
    fun ω₁ ω₂ he1 he2 ↦ by
      have hbl : boolSet nv (blkMem (off, w₀ + w₁)) =
          boolSet nv (fun j ↦ blkMem (off, w₀) j || blkMem (off + w₀, w₁) j) :=
        boolSet_eq_of_forall fun j _ ↦ blkMem_add off w₀ w₁ j
      rw [hbl, proj_union_eq_iff, hRZ0 ω₁ ω₂ he1 he2, hRZ1 ω₁ ω₂ he1 he2]
      exact ⟨fun ⟨h0, h1⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption,
        fun h ↦ ⟨congrFun h 0, congrFun h 1⟩⟩
  intro t ht; rw [prod2Prems_eq] at ht
  by_cases ht12 : t < 12
  · have hsat := mkUnifEqSlot_sat T e p₀ hpmf isConst bG hbG G (off + w₀ + w₁, wG) G₀ U hGb
      hsp.2.2.1 (off + w₀ + w₁ + wG)
      (by rw [hueqG]; rw [hv_p] at hoff; change off + w₀ + w₁ + wG + 3 * wG ≤ nv; omega)
      hRG hRU hmGU t (by rw [unifEqPrems_eq]; exact ht12)
    rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by rw [prod2PredHas_def, ite_eq_left ht12]
  · by_cases ht12e : t = 12
    · subst ht12e
      refine (cmiBit_congr T fun _ _ _ _ ↦ by rw [prod2PredHas_def]; rfl).trans
        (ce_bit_eq_zero_of_realizes T e p₀ hpmf (blkMem (off + w₀ + w₁, wG))
          (blkMem (off, w₀ + w₁)) U (fun ω (i : Fin 2) ↦ Z i ω) hRU hRZall hsp.2.2.2.1)
    · by_cases ht13e : t = 13
      · subst ht13e
        refine (cmiBit_congr T fun _ _ _ _ ↦ by rw [prod2PredHas_def]; rfl).trans
          (ce_bit_eq_zero_of_realizes T e p₀ hpmf (blkMem (off, w₀ + w₁))
            (blkMem (off + w₀ + w₁, wG)) (fun ω (i : Fin 2) ↦ Z i ω) U hRZall hRU
            hsp.2.2.2.2.1)
      · by_cases ht26 : t < 26
        · have hsat := mkUnifEqSlot_sat T e p₀ hpmf isConst b₀ hb₀ Y₀ (off, w₀) Y₀₀ (Z 0) hY0b
            hUE0 (off + w₀ + w₁ + 4 * wG)
            (by rw [hueq0]; rw [hv_p] at hoff
                change off + w₀ + w₁ + 4 * wG + 3 * w₀ ≤ nv; omega)
            hRY0 hRZ0 hme0 (t - 14) (by rw [unifEqPrems_eq]; omega)
          rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by
            rw [prod2PredHas_def, ite_eq_right ht12, ite_eq_right ht12e, ite_eq_right ht13e,
              ite_eq_left ht26]
            dsimp only [w₀, w₁, wG]
            rw [show off + constWidth isConst b₀ + constWidth isConst b₁ +
                constWidth isConst bG + 3 * constWidth isConst bG =
              off + constWidth isConst b₀ + constWidth isConst b₁ +
                4 * constWidth isConst bG by ring]
        · by_cases ht26e : t = 26
          · subst ht26e
            exact (cmiBit_congr T fun _ _ _ _ ↦ by rw [prod2PredHas_def]; rfl).trans
              (cmiBit_false_eq_zero T)
          · by_cases ht39 : t < 39
            · have hsat := mkUnifEqSlot_sat T e p₀ hpmf isConst b₁ hb₁ Y₁ (off + w₀, w₁) Y₁₀
                (Z 1) hY1b hUE1 (off + 4 * w₀ + w₁ + 4 * wG)
                (by rw [hueq1]; rw [hv_p] at hoff
                    change off + 4 * w₀ + w₁ + 4 * wG + 3 * w₁ ≤ nv; omega)
                hRY1 hRZ1 hme1 (t - 27) (by rw [unifEqPrems_eq]; omega)
              rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by
                rw [prod2PredHas_def, ite_eq_right ht12, ite_eq_right ht12e, ite_eq_right ht13e,
                  ite_eq_right ht26, ite_eq_right ht26e, ite_eq_left ht39]
                dsimp only [w₀, w₁, wG]
                rw [show off + constWidth isConst b₀ + constWidth isConst b₁ +
                    constWidth isConst bG + 3 * constWidth isConst bG + 3 * constWidth isConst b₀ =
                  off + 4 * constWidth isConst b₀ + constWidth isConst b₁ +
                    4 * constWidth isConst bG by ring]
            · have ht39e : t = 39 := by omega
              subst ht39e
              have hmi : mutualInfoBits p₀ (Z 1) (Z 0) = 0 := by
                have hZ0_eq : ∀ ω₁ ω₂ : Ω₀,
                    (fun (j : Fin (1 : Fin 2).1) ↦ Z ⟨j.1, by omega⟩ ω₁) =
                      (fun (j : Fin (1 : Fin 2).1) ↦ Z ⟨j.1, by omega⟩ ω₂) ↔
                    Z 0 ω₁ = Z 0 ω₂ := fun ω₁ ω₂ ↦
                  ⟨fun h ↦ congrFun h ⟨0, by decide⟩, fun h ↦ funext fun j ↦ by
                    have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.2; omega)
                    rw [hj]; exact h⟩
                rw [mi_congr_of_eq_iff_on_support (fun _ _ _ _ ↦ Iff.rfl)
                  (fun ω₁ _ ω₂ _ ↦ (hZ0_eq ω₁ ω₂).symm)]
                exact (hsp.2.2.2.2.2 1).2
              refine (cmiBit_congr T fun _ _ _ _ ↦ by rw [prod2PredHas_def]; rfl).trans
                (mi_bit_eq_zero_of_realizes T e p₀ hpmf (blkMem (off + w₀, w₁)) (blkMem (off, w₀))
                  (Z 1) (Z 0) hRZ1 hRZ0 hmi)

private lemma gesqrtSlot_bound_le (isConst : Bool) (bY bG j : ℕ) :
    concatBound (constWidth isConst bG) (fun _ ↦ varBound isConst bG)
      (concatBound (constWidth isConst bG) (fun _ ↦ varBound isConst bG)
        (concatBound (constWidth isConst bY) (fun _ ↦ varBound isConst bY)
          (concatBound (constWidth isConst bY) (fun _ ↦ varBound isConst bY)
            (concatBound (unifEqVars isConst bY) (fun _ ↦ unifEqBoundAt isConst bY)
              (concatBound (unifVars isConst bG) (fun _ ↦ unifBoundAt isConst bG)
                (concatBound (unifEqVars isConst bG) (fun _ ↦ unifEqBoundAt isConst bG)
                  (fun _ ↦ unifEqBoundAt isConst bY))))))) j ≤
      gesqrtBoundAt isConst bY bG j := by
  have hueqY : unifEqVars isConst bY = 3 * constWidth isConst bY := rfl
  have hueqG : unifEqVars isConst bG = 3 * constWidth isConst bG := rfl
  have huvG : unifVars isConst bG = 2 * constWidth isConst bG := rfl
  have hubY : unifEqBoundAt isConst bY = varBound isConst bY := rfl
  have hubG : unifEqBoundAt isConst bG = varBound isConst bG := rfl
  have hubG' : unifBoundAt isConst bG = varBound isConst bG := rfl
  have hdef : gesqrtBoundAt isConst bY bG j =
      (if j < 2 * constWidth isConst bG then varBound isConst bG
      else if j < 2 * constWidth isConst bG + 5 * constWidth isConst bY then varBound isConst bY
      else if j < 7 * constWidth isConst bG + 5 * constWidth isConst bY then varBound isConst bG
      else varBound isConst bY) := rfl
  rw [hdef]
  refine concatBound_le _ _ (fun h1 ↦ ?_) (fun h1 ↦ ?_)
  · rw [ite_eq_left (by omega)]
  · refine concatBound_le _ _ (fun h2 ↦ ?_) (fun h2 ↦ ?_)
    · rw [ite_eq_left (by omega)]
    · refine concatBound_le _ _ (fun h3 ↦ ?_) (fun h3 ↦ ?_)
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      · refine concatBound_le _ _ (fun h4 ↦ ?_) (fun h4 ↦ ?_)
        · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        · refine concatBound_le _ _ (fun h5 ↦ ?_) (fun h5 ↦ ?_)
          · rw [hueqY] at h5
            rw [hubY, ite_eq_right (by omega), ite_eq_left (by omega)]
          · refine concatBound_le _ _ (fun h6 ↦ ?_) (fun h6 ↦ ?_)
            · rw [hueqY, huvG] at *
              rw [hubG', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
            · refine concatBound_le _ _ (fun h7 ↦ ?_) (fun h7 ↦ ?_)
              · rw [hueqY, huvG, hueqG] at *
                rw [hubG, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
              · rw [hueqY, huvG, hueqG] at *
                rw [hubY, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private noncomputable def mkGesqrtSlot {Ω₀ α β : Type} [Fintype Ω₀] [Fintype α] [Fintype β]
    (p₀ : PMF Ω₀) (isConst : Bool) (bY bG : ℕ) (hbY : 0 < bY) (hbG : 0 < bG)
    (Y₀ : Ω₀ → α) (G₀ : Ω₀ → β) (hYb : supportCardRV p₀ Y₀ ≤ bY)
    (hGb : supportCardRV p₀ G₀ ≤ bG) (hGe : predGesqrt p₀ Y₀ G₀) :
    SlotBlock Ω₀ (gesqrtVars isConst bY bG) (gesqrtBoundAt isConst bY bG) :=
  let W := Classical.choose hGe
  let U := Classical.choose (Classical.choose_spec hGe)
  let V := Classical.choose (Classical.choose_spec (Classical.choose_spec hGe))
  let h3 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hGe))
  let Z := Classical.choose h3
  let hsp := Classical.choose_spec h3
  let sW := rvSlot p₀ isConst bG W (hsp.1.trans hGb) hbG
  let sU := rvSlot p₀ isConst bG U (hsp.2.1.trans hGb) hbG
  let sV := rvSlot p₀ isConst bY V (hsp.2.2.1.trans hYb) hbY
  let sZ := rvSlot p₀ isConst bY Z (hsp.2.2.2.1.trans hYb) hbY
  let sYZ := mkUnifEqSlot p₀ isConst bY hbY Y₀ Z hYb hsp.2.2.2.2.1
  let sWu := mkUnifSlot p₀ isConst bG hbG W (hsp.1.trans hGb) hsp.2.2.2.2.2.1
  let sGU := mkUnifEqSlot p₀ isConst bG hbG G₀ U hGb hsp.2.2.2.2.2.2.2.1
  let sZV := mkUnifEqSlot p₀ isConst bY hbY Z V (hsp.2.2.2.1.trans hYb)
    hsp.2.2.2.2.2.2.2.2.2.2.1
  have hgv : constWidth isConst bG + (constWidth isConst bG + (constWidth isConst bY +
      (constWidth isConst bY + (unifEqVars isConst bY + (unifVars isConst bG +
      (unifEqVars isConst bG + unifEqVars isConst bY)))))) = gesqrtVars isConst bY bG := by
    have hY : unifEqVars isConst bY = 3 * constWidth isConst bY := rfl
    have hG : unifEqVars isConst bG = 3 * constWidth isConst bG := rfl
    have hGu : unifVars isConst bG = 2 * constWidth isConst bG := rfl
    have hdef : gesqrtVars isConst bY bG =
        8 * constWidth isConst bY + 7 * constWidth isConst bG := rfl
    rw [hY, hG, hGu, hdef]; ring
  castSlot hgv
    (fun j _ ↦ gesqrtSlot_bound_le isConst bY bG j)
    (concatSlot sW (concatSlot sU (concatSlot sV (concatSlot sZ
      (concatSlot sYZ (concatSlot sWu (concatSlot sGU sZV)))))))

private lemma mkGesqrtSlot_sat {nv : ℕ} {Ω₀ α β : Type} [Fintype Ω₀] [Fintype α] [Fintype β]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (bY bG : ℕ) (hbY : 0 < bY)
    (hbG : 0 < bG) (Y G : Blk) (Y₀ : Ω₀ → α) (G₀ : Ω₀ → β)
    (hYb : supportCardRV p₀ Y₀ ≤ bY) (hGb : supportCardRV p₀ G₀ ≤ bG)
    (hGe : predGesqrt p₀ Y₀ G₀) (off : ℕ) (hoff : off + gesqrtVars isConst bY bG ≤ nv)
    (hRY : Realizes T e p₀ Y Y₀) (hRG : Realizes T e p₀ G G₀)
    (hm : MatchesBlock T e off (gesqrtVars isConst bY bG)
      (mkGesqrtSlot p₀ isConst bY bG hbY hbG Y₀ G₀ hYb hGb hGe).fn) :
    ∀ t < gesqrtPrems, cmiBit T (gesqrtPredHas isConst bY bG Y G off t) = 0 := by
  let wY := constWidth isConst bY; let wG := constWidth isConst bG
  let W := Classical.choose hGe
  let U := Classical.choose (Classical.choose_spec hGe)
  let V := Classical.choose (Classical.choose_spec (Classical.choose_spec hGe))
  let h3 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hGe))
  let Z := Classical.choose h3
  let hsp := Classical.choose_spec h3
  have hueqY : unifEqVars isConst bY = 3 * constWidth isConst bY := rfl
  have hueqG : unifEqVars isConst bG = 3 * constWidth isConst bG := rfl
  have huvG : unifVars isConst bG = 2 * constWidth isConst bG := rfl
  have hv_g : gesqrtVars isConst bY bG =
      8 * constWidth isConst bY + 7 * constWidth isConst bG := rfl
  dsimp only [mkGesqrtSlot] at hm
  have hm0 := matchesBlock_cast hm
  have hmR1 := matchesBlock_concat_right hm0
  have hmR2 := matchesBlock_concat_right hmR1
  have hmR3 := matchesBlock_concat_right hmR2
  have hmR4 := matchesBlock_concat_right hmR3
  have hmR5 := matchesBlock_concat_right hmR4
  have hmR6 := matchesBlock_concat_right hmR5
  have hRW := realizes_constWidth T e p₀ isConst bG W (hsp.1.trans hGb) hbG off
    (by rw [hv_g] at hoff; change off + wG ≤ nv; omega) (matchesBlock_concat_left hm0)
  have hRU := realizes_constWidth T e p₀ isConst bG U (hsp.2.1.trans hGb) hbG (off + wG)
    (by rw [hv_g] at hoff; change off + wG + wG ≤ nv; omega) (matchesBlock_concat_left hmR1)
  have hRV := realizes_constWidth T e p₀ isConst bY V (hsp.2.2.1.trans hYb) hbY (off + 2 * wG)
    (by rw [hv_g] at hoff; change off + 2 * wG + wY ≤ nv; omega)
    (matchesBlock_offset (off₂ := off + 2 * wG) (by ring) (matchesBlock_concat_left hmR2))
  have hRZ := realizes_constWidth T e p₀ isConst bY Z (hsp.2.2.2.1.trans hYb) hbY
    (off + 2 * wG + wY) (by rw [hv_g] at hoff; change off + 2 * wG + wY + wY ≤ nv; omega)
    (matchesBlock_offset (off₂ := off + 2 * wG + wY) (by ring) (matchesBlock_concat_left hmR3))
  have hmYZ := matchesBlock_offset (off₂ := off + 2 * wG + 2 * wY) (by omega)
    (matchesBlock_concat_left hmR4)
  have hmWu := matchesBlock_offset (off₂ := off + 2 * wG + 5 * wY)
    (by change off + wG + wG + wY + wY + unifEqVars isConst bY = off + 2 * wG + 5 * wY
        rw [hueqY]; omega)
    (matchesBlock_concat_left hmR5)
  have hmGU := matchesBlock_offset (off₂ := off + 4 * wG + 5 * wY)
    (by change off + wG + wG + wY + wY + unifEqVars isConst bY + unifVars isConst bG =
          off + 4 * wG + 5 * wY
        rw [hueqY, huvG]; omega)
    (matchesBlock_concat_left hmR6)
  have hmZV := matchesBlock_offset (off₂ := off + 7 * wG + 5 * wY)
    (by change off + wG + wG + wY + wY + unifEqVars isConst bY + unifVars isConst bG +
          unifEqVars isConst bG = off + 7 * wG + 5 * wY
        rw [hueqY, huvG, hueqG]; omega)
    (matchesBlock_concat_right hmR6)
  intro t ht; rw [gesqrtPrems_eq] at ht
  by_cases ht12 : t < 12
  · have hsat := mkUnifEqSlot_sat T e p₀ hpmf isConst bY hbY Y (off + 2 * wG + wY, wY) Y₀ Z hYb
      hsp.2.2.2.2.1 (off + 2 * wG + 2 * wY)
      (by rw [hueqY]; rw [hv_g] at hoff; change off + 2 * wG + 2 * wY + 3 * wY ≤ nv; omega)
      hRY hRZ hmYZ t (by rw [unifEqPrems_eq]; exact ht12)
    rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by rw [gesqrtPredHas_def, ite_eq_left ht12]
  · by_cases ht18 : t < 18
    · have hsat := mkUnifSlot_sat T e p₀ hpmf isConst bG hbG (off, wG) W (hsp.1.trans hGb)
        hsp.2.2.2.2.2.1 (off + 2 * wG + 5 * wY)
        (by rw [huvG]; rw [hv_g] at hoff; change off + 2 * wG + 5 * wY + 2 * wG ≤ nv; omega)
        hRW hmWu (t - 12) (by rw [unifPrems_eq]; omega)
      rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by
        rw [gesqrtPredHas_def, ite_eq_right ht12, ite_eq_left ht18]
        dsimp only [wY, wG]
        rw [show off + 2 * constWidth isConst bG + 2 * constWidth isConst bY +
            3 * constWidth isConst bY =
          off + 2 * constWidth isConst bG + 5 * constWidth isConst bY by ring]
    · by_cases ht18e : t = 18
      · subst ht18e
        refine (cmiBit_congr T fun _ _ _ _ ↦ by rw [gesqrtPredHas_def]; rfl).trans
          (mi_bit_eq_zero_of_realizes T e p₀ hpmf (blkMem (off, wG))
            (blkMem (off + 2 * wG + wY, wY)) W Z hRW hRZ hsp.2.2.2.2.2.2.1)
      · by_cases ht31 : t < 31
        · have hsat := mkUnifEqSlot_sat T e p₀ hpmf isConst bG hbG G (off + wG, wG) G₀ U hGb
            hsp.2.2.2.2.2.2.2.1 (off + 4 * wG + 5 * wY)
            (by rw [hueqG]; rw [hv_g] at hoff; change off + 4 * wG + 5 * wY + 3 * wG ≤ nv; omega)
            hRG hRU hmGU (t - 19) (by rw [unifEqPrems_eq]; omega)
          rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by
            rw [gesqrtPredHas_def, ite_eq_right ht12, ite_eq_right ht18, ite_eq_right ht18e,
              ite_eq_left ht31]
            dsimp only [wY, wG]
            rw [show off + 2 * constWidth isConst bG + 2 * constWidth isConst bY +
                3 * constWidth isConst bY + 2 * constWidth isConst bG =
              off + 4 * constWidth isConst bG + 5 * constWidth isConst bY by ring]
        · by_cases ht31e : t = 31
          · subst ht31e
            refine (cmiBit_congr T fun _ _ _ _ ↦ by rw [gesqrtPredHas_def]; rfl).trans
              (ce_bit_eq_zero_of_realizes T e p₀ hpmf (blkMem (off + wG, wG))
                (fun j ↦ blkMem (off + 2 * wG + wY, wY) j || blkMem (off, wG) j) U
                (fun ω ↦ (Z ω, W ω)) hRU (realizes_union T e p₀ _ _ Z W hRZ hRW)
                hsp.2.2.2.2.2.2.2.2.1)
          · by_cases ht32e : t = 32
            · subst ht32e
              refine (cmiBit_congr T fun _ _ _ _ ↦ by rw [gesqrtPredHas_def]; rfl).trans
                (ce_bit_eq_zero_of_realizes T e p₀ hpmf
                  (fun j ↦ blkMem (off + 2 * wG + wY, wY) j || blkMem (off, wG) j)
                  (blkMem (off + wG, wG)) (fun ω ↦ (Z ω, W ω)) U
                  (realizes_union T e p₀ _ _ Z W hRZ hRW) hRU hsp.2.2.2.2.2.2.2.2.2.1)
            · by_cases ht45 : t < 45
              · have hsat := mkUnifEqSlot_sat T e p₀ hpmf isConst bY hbY
                  (off + 2 * wG + wY, wY) (off + 2 * wG, wY) Z V (hsp.2.2.2.1.trans hYb)
                  hsp.2.2.2.2.2.2.2.2.2.2.1 (off + 7 * wG + 5 * wY)
                  (by rw [hueqY]; rw [hv_g] at hoff
                      change off + 7 * wG + 5 * wY + 3 * wY ≤ nv; omega)
                  hRZ hRV hmZV (t - 33) (by rw [unifEqPrems_eq]; omega)
                rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by
                  rw [gesqrtPredHas_def, ite_eq_right ht12, ite_eq_right ht18,
                    ite_eq_right ht18e, ite_eq_right ht31, ite_eq_right ht31e,
                    ite_eq_right ht32e, ite_eq_left ht45]
                  dsimp only [wY, wG]
                  rw [show off + 2 * constWidth isConst bG + 2 * constWidth isConst bY +
                      3 * constWidth isConst bY + 2 * constWidth isConst bG +
                      3 * constWidth isConst bG =
                    off + 7 * constWidth isConst bG + 5 * constWidth isConst bY by ring]
              · have ht45e : t = 45 := by omega
                subst ht45e
                refine (cmiBit_congr T fun _ _ _ _ ↦ by rw [gesqrtPredHas_def]; rfl).trans
                  (ce_bit_eq_zero_of_realizes T e p₀ hpmf (blkMem (off + wG, wG))
                    (fun j ↦ blkMem (off + 2 * wG + wY, wY) j || blkMem (off + 2 * wG, wY) j)
                    U (fun ω ↦ (Z ω, V ω)) hRU (realizes_union T e p₀ _ _ Z V hRZ hRV)
                    hsp.2.2.2.2.2.2.2.2.2.2.2)

private lemma leSlot_bound_le (isConst : Bool) (bY bZ j : ℕ) :
    concatBound (constWidth isConst (bY * bZ)) (fun _ ↦ varBound isConst (bY * bZ))
      (concatBound (prod2Vars isConst bY bZ (bY * bZ))
        (prod2BoundAt isConst bY bZ (bY * bZ))
        (gesqrtBoundAt isConst bZ (bY * bZ))) j ≤
      leBoundAt isConst bY bZ j := by
  have hdef : leBoundAt isConst bY bZ j =
      (if j < constWidth isConst (bY * bZ) then varBound isConst (bY * bZ)
      else if j < constWidth isConst (bY * bZ) + prod2Vars isConst bY bZ (bY * bZ) then
        prod2BoundAt isConst bY bZ (bY * bZ) (j - constWidth isConst (bY * bZ))
      else gesqrtBoundAt isConst bZ (bY * bZ)
        (j - constWidth isConst (bY * bZ) - prod2Vars isConst bY bZ (bY * bZ))) := rfl
  rw [hdef]
  refine concatBound_le _ _ (fun h1 ↦ ?_) (fun h1 ↦ ?_)
  · rw [ite_eq_left h1]
  · refine concatBound_le _ _ (fun h2 ↦ ?_) (fun h2 ↦ ?_)
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.sub_sub]

/-- Witness `SlotBlock` for the `predLe` gadget. -/
noncomputable def mkLeSlot {Ω₀ α β : Type} [Fintype Ω₀] [Fintype α] [Fintype β]
    (p₀ : PMF Ω₀) (isConst : Bool) (bY bZ : ℕ) (hbY : 0 < bY) (hbZ : 0 < bZ)
    (Y₀ : Ω₀ → α) (Z₀ : Ω₀ → β) (hYb : supportCardRV p₀ Y₀ ≤ bY)
    (hZb : supportCardRV p₀ Z₀ ≤ bZ) (hLe : predLe p₀ Y₀ Z₀) :
    SlotBlock Ω₀ (leVars isConst bY bZ) (leBoundAt isConst bY bZ) :=
  let bU := bY * bZ; have hbU : 0 < bU := Nat.mul_pos hbY hbZ
  let U := Classical.choose hLe; let hsp := Classical.choose_spec hLe
  let hUc : supportCardRV p₀ U ≤ bU := hsp.1.trans (Nat.mul_le_mul hYb hZb)
  have hlv : constWidth isConst bU + (prod2Vars isConst bY bZ bU + gesqrtVars isConst bZ bU) =
      leVars isConst bY bZ := by
    have hdef : leVars isConst bY bZ =
        constWidth isConst bU + prod2Vars isConst bY bZ bU + gesqrtVars isConst bZ bU := rfl
    rw [hdef]; ring
  castSlot hlv
    (fun j _ ↦ leSlot_bound_le isConst bY bZ j)
    (concatSlot (rvSlot p₀ isConst bU U hUc hbU)
      (concatSlot (mkProd2Slot p₀ isConst bY bZ bU hbY hbZ hbU Y₀ Z₀ U hYb hZb hUc hsp.2.1)
        (mkGesqrtSlot p₀ isConst bZ bU hbZ hbU Z₀ U hZb hUc hsp.2.2)))

lemma mkLeSlot_sat {nv : ℕ} {Ω₀ α β : Type} [Fintype Ω₀] [Fintype α] [Fintype β]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (bY bZ : ℕ) (hbY : 0 < bY)
    (hbZ : 0 < bZ) (Y Z : Blk) (Y₀ : Ω₀ → α) (Z₀ : Ω₀ → β)
    (hYb : supportCardRV p₀ Y₀ ≤ bY) (hZb : supportCardRV p₀ Z₀ ≤ bZ)
    (hLe : predLe p₀ Y₀ Z₀) (off : ℕ) (hoff : off + leVars isConst bY bZ ≤ nv)
    (hRY : Realizes T e p₀ Y Y₀) (hRZ : Realizes T e p₀ Z Z₀)
    (hm : MatchesBlock T e off (leVars isConst bY bZ)
      (mkLeSlot p₀ isConst bY bZ hbY hbZ Y₀ Z₀ hYb hZb hLe).fn) :
    ∀ t < lePrems, cmiBit T (lePredHas isConst bY bZ Y Z off t) = 0 := by
  let bU := bY * bZ; have hbU : 0 < bU := Nat.mul_pos hbY hbZ
  let wU := constWidth isConst bU; let vP := prod2Vars isConst bY bZ bU
  let U := Classical.choose hLe; let hsp := Classical.choose_spec hLe
  have hUc : supportCardRV p₀ U ≤ bU := hsp.1.trans (Nat.mul_le_mul hYb hZb)
  have hv_le : leVars isConst bY bZ =
      constWidth isConst bU + prod2Vars isConst bY bZ bU + gesqrtVars isConst bZ bU := rfl
  dsimp only [mkLeSlot] at hm
  have hm0 := matchesBlock_cast hm
  have hmPG := matchesBlock_concat_right hm0
  have hRU := realizes_constWidth T e p₀ isConst bU U hUc hbU off
    (by rw [hv_le] at hoff; change off + wU ≤ nv; omega) (matchesBlock_concat_left hm0)
  have hmP := matchesBlock_concat_left hmPG
  have hmG := matchesBlock_offset (off₂ := off + wU + vP) rfl
    (matchesBlock_concat_right hmPG)
  intro t ht; rw [lePrems_eq] at ht
  by_cases htP : t < prod2Prems
  · have hsat := mkProd2Slot_sat T e p₀ hpmf isConst bY bZ bU hbY hbZ hbU Y Z (off, wU)
      Y₀ Z₀ U hYb hZb hUc hsp.2.1 (off + wU)
      (by rw [hv_le] at hoff; change off + wU + vP ≤ nv; omega) hRY hRZ hRU hmP t htP
    rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by rw [lePredHas_def, ite_eq_left htP]
  · have hsat := mkGesqrtSlot_sat T e p₀ hpmf isConst bZ bU hbZ hbU Z (off, wU) Z₀ U
      hZb hUc hsp.2.2 (off + wU + vP)
      (by rw [hv_le] at hoff; omega)
      hRZ hRU hmG (t - prod2Prems) (by rw [prod2Prems_eq, gesqrtPrems_eq] at *; omega)
    rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by rw [lePredHas_def, ite_eq_right htP]

end GadgetSlots

end Papers.arxiv_2408_02550
