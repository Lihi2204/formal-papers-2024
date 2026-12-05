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

public import Papers.arxiv_2408_02550.PredicatesCISoundTori

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness of the AEIP-to-CI Slot Compiler (`Section 4.7` & `Section 5`)

Extracts `predOtori'` and `predTtori'Body` from the remaining `satBase` premise blocks of
`compileAEIP` and proves `compileAEIP_sound`: whenever the compiled `BoundedCIInst` fails
(`¬ Holds`), the tiling system `D` admits a `K × L` periodic tiling (`2 ≤ K`, `2 ≤ L`)
containing `targetTile`.

## Main declarations

- `compileAEIP_sound`

## Source correspondence

- `ci-conexptime.tex`, Section 4.7 (`Final construction`,
  `Enforcing the usage of a designated tile`, Theorem `\label{thm:repr}`) and Section 5.

## Formalization notes

- Uses the repaired vertical-seam predicate `inD21Quad` (see `README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

section MainSound

private lemma extract_predOtori' {nv : ℕ} (T : JointDiscreteTuple nv) (D : TilingSystem)
    (isConst : Bool) (wX wY : ℕ)
    (hreg4 : aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1) ≤ nv)
    (hBc : supportCardRV T.pmf (aeipB T isConst wX wY) = 2)
    (hcUX : supportCardRV T.pmf (aeipUX T isConst wX wY) ≤ 2)
    (hcUY : supportCardRV T.pmf (aeipUY T isConst wX wY) ≤ 2)
    (hcG : supportCardRV T.pmf (aeipG T isConst wX wY) ≤ 2)
    (hPrems : ∀ t < aeipNumPrems D.numTiles, cmiBit T (aeipPremBit D isConst wX wY t) = 0) :
    predOtori' T.pmf (aeipB T isConst wX wY) (aeipX1 T isConst wX) (aeipX2 T isConst wX)
      (aeipY1 T isConst wX wY) (aeipY2 T isConst wX wY) (aeipZ T isConst wX wY)
      (aeipW T D.numTiles isConst wX wY) (aeipV T D.numTiles isConst wX wY)
      (aeipVb T D.numTiles isConst wX wY) (aeipF T isConst wX wY) := by
  let N := D.numTiles; let k := 4 * N
  let r2 := aeipR2 isConst wX wY; let r3 := aeipR3 isConst wX wY
  let r6 := r3 + 3 * (k + 1) + (k + 4) * unifKVars isConst 2 1 2 3 2 +
    2 * (k + 1) * flipVars isConst
  let r7 := r6 + 4 * satBaseVars isConst 2 1 2 3 2
  let vS2 := satBaseVars isConst 2 1 2 3 2; let vS3 := satBaseVars isConst 3 3 2 5 3
  let pS2 := satBasePrems 1 2 3 2; let pS3 := satBasePrems 3 2 5 3
  let c4 := 54 + 2 * (k + 1) + 2 * k * k + (k + 4) * unifKPrems 1 2 3 2 +
    2 * (k + 1) * flipPrems
  let c5 := c4 + 4 * pS2
  let blkB : Blk := (r2, 1); let blkF : Blk := (r2 + 1, 1)
  let X₁ := aeipX1 T isConst wX; let X₂ := aeipX2 T isConst wX
  let Y₁ := aeipY1 T isConst wX wY; let Y₂ := aeipY2 T isConst wX wY
  let Z := aeipZ T isConst wX wY
  let V := aeipV T N isConst wX wY; let Vb := aeipVb T N isConst wX wY
  have hBc' : supportCardRV T.pmf (blkRV T blkB) = 2 := by rw [← aeipB_eq]; exact hBc
  have hS_last : ∀ ω₁ ω₂,
      T.proj (boolSet nv (aeipVFilter N isConst wX wY (fun x ↦ decide (x = k)))) ω₁ =
        T.proj (boolSet nv (aeipVFilter N isConst wX wY (fun x ↦ decide (x = k)))) ω₂ ↔
      maskRV V {Fin.last k} ω₁ = maskRV V {Fin.last k} ω₂ :=
    maskRV_eq_iff_proj_VFilter T isConst wX wY hreg4 {Fin.last k}
      (fun x ↦ decide (x = k)) (fun x ↦ by simp [Fin.ext_iff])
  have hSb_last : ∀ ω₁ ω₂,
      T.proj (boolSet nv (aeipVbFilter N isConst wX wY (fun x ↦ decide (x = k)))) ω₁ =
        T.proj (boolSet nv (aeipVbFilter N isConst wX wY (fun x ↦ decide (x = k)))) ω₂ ↔
      maskRV Vb {Fin.last k} ω₁ = maskRV Vb {Fin.last k} ω₂ :=
    maskRV_eq_iff_proj_VbFilter T isConst wX wY hreg4 {Fin.last k}
      (fun x ↦ decide (x = k)) (fun x ↦ by simp [Fin.ext_iff])
  have hS_mt : ∀ ω₁ ω₂,
      T.proj (boolSet nv (fun _ ↦ false)) ω₁ = T.proj (boolSet nv (fun _ ↦ false)) ω₂ ↔
      maskRV V ∅ ω₁ = maskRV V ∅ ω₂ := fun _ _ ↦ by
    rw [boolSet_false nv]; exact iff_of_true (Subsingleton.elim _ _) (funext fun x ↦ by simp)
  have hSb_mt : ∀ ω₁ ω₂,
      T.proj (boolSet nv (fun _ ↦ false)) ω₁ = T.proj (boolSet nv (fun _ ↦ false)) ω₂ ↔
      maskRV Vb ∅ ω₁ = maskRV Vb ∅ ω₂ := fun _ _ ↦ by
    rw [boolSet_false nv]; exact iff_of_true (Subsingleton.elim _ _) (funext fun x ↦ by simp)
  have hS2 : ∀ (idx : ℕ) (hidx : idx < 4) {αE : Type} [Fintype αE] (E : Fin T.cardΩ → αE)
      (eHas : ℕ → Bool)
      (heHas : eHas = (if idx = 0 then aeipEHas isConst wX wY true true true false true
        else if idx = 1 then aeipEHas isConst wX wY true true false true true
        else if idx = 2 then aeipEHas isConst wX wY true false true true true
        else aeipEHas isConst wX wY false true true true true))
      (hE_iff : ∀ ω₁ ω₂, T.proj (boolSet nv eHas) ω₁ = T.proj (boolSet nv eHas) ω₂ ↔ E ω₁ = E ω₂),
      predSatNeHalf T.pmf (aeipB T isConst wX wY) {Fin.last k} ∅ E V Vb
        (aeipF T isConst wX wY) := by
    intro idx hidx αE _ E eHas heHas hE_iff
    rw [aeipB_eq, aeipF_eq]
    refine satBasePredHas_sound T isConst 2 unifRat2 unifRat3 blkB blkF
      eHas (aeipVFilter N isConst wX wY (fun x ↦ decide (x = k))) (fun _ ↦ false)
      (r6 + idx * vS2) hBc' hE_iff hS_last hSb_mt fun t ht ↦ ?_
    rw [unifRat2_p, unifRat2_q, unifRat3_p, unifRat3_q] at ht
    have hmul : (idx + 1) * pS2 ≤ 4 * pS2 := Nat.mul_le_mul_right pS2 hidx
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [← hPrems (c4 + idx * pS2 + t)
      (by rw [aeipNumPrems_eq]; dsimp only [c4, k, N, pS2] at hmul ⊢; omega)]
    refine cmiBit_congr T fun s _ j _ ↦ ?_
    rw [aeipPremBit_c4 D isConst wX wY idx t s j hidx ht,
      unifRat2_p, unifRat2_q, unifRat3_p, unifRat3_q, ← heHas]
    dsimp only [blkB, blkF, r6, r3, r2, k, N, vS2]; rfl
  have hS3_pair : ∀ (isH : Bool) (j₁ j₂ : Fin k) (side : ℕ) (hside : side < 4)
      (hact : (if isH then !isHorizGroupPair (j₁.1 % 4) (j₂.1 % 4)
        else !isVertGroupPair (j₁.1 % 4) (j₂.1 % 4)) = true)
      {αE : Type} [Fintype αE] (E : Fin T.cardΩ → αE)
      (eHas : ℕ → Bool)
      (heHas : eHas = (if isH then
        if side % 2 = 0 then aeipEHas isConst wX wY true false true true true
        else aeipEHas isConst wX wY false true true true true
        else if side % 2 = 0 then aeipEHas isConst wX wY true true true false true
        else aeipEHas isConst wX wY true true false true true))
      (hE_iff : ∀ ω₁ ω₂, T.proj (boolSet nv eHas) ω₁ = T.proj (boolSet nv eHas) ω₂ ↔ E ω₁ = E ω₂),
      predSatLeHalf T.pmf (aeipB T isConst wX wY)
        (if side < 2 then ∅ else compl2 j₁ j₂) (if side < 2 then compl2 j₁ j₂ else ∅)
        E V Vb (aeipF T isConst wX wY) := by
    intro isH j₁ j₂ side hside hact αE _ E eHas heHas hE_iff
    let idx' := j₁.1 * (4 * k) + j₂.1 * 4 + side
    have hk_pos : 0 < k := Fin.pos j₁
    have hidx'_lt : idx' < 4 * k * k := by
      have h1 : j₂.1 * 4 + side < 4 * k := by omega
      have h2 : j₁.1 * (4 * k) + (j₂.1 * 4 + side) < (j₁.1 + 1) * (4 * k) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      calc idx' = j₁.1 * (4 * k) + (j₂.1 * 4 + side) := by ring
        _ < (j₁.1 + 1) * (4 * k) := h2
        _ ≤ k * (4 * k) := Nat.mul_le_mul_right (4 * k) j₁.2
        _ = 4 * k * k := by ring
    let idx := if isH then 4 * k * k + idx' else idx'
    have hidx_lt : idx < 8 * k * k := by
      have hk2 : 8 * k * k = 4 * k * k + 4 * k * k := by ring
      cases isH <;> dsimp [idx] <;> omega
    have hq1 : (if isH then idx - 4 * k * k else idx) = idx' := by
      cases isH <;> simp [idx]
    have hdiv_4k : idx' / (4 * k) = j₁.1 := by
      rw [show idx' = (j₂.1 * 4 + side) + (4 * k) * j₁.1 by ring,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hdiv_4 : (idx' / 4) % k = j₂.1 := by
      rw [show idx' = side + 4 * (k * j₁.1 + j₂.1) by ring,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hside, Nat.zero_add,
        Nat.mul_add_mod, Nat.mod_eq_of_lt j₂.2]
    have hmod_4 : idx' % 4 = side := by
      rw [show idx' = side + 4 * (j₁.1 * k + j₂.1) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hside]
    let c2Has := fun x : ℕ ↦ decide (x ≠ j₁.1 ∧ x ≠ j₂.1)
    have hc2 : ∀ i : Fin (k + 1), i ∈ compl2 j₁ j₂ ↔ c2Has i.1 = true := fun i ↦ by
      rw [compl2_def]
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or, c2Has, decide_eq_true_eq, Fin.ext_iff, Fin.val_castSucc]
    let sHas := if side < 2 then fun _ ↦ false else aeipVFilter N isConst wX wY c2Has
    let sbHas := if side < 2 then aeipVbFilter N isConst wX wY c2Has else fun _ ↦ false
    have hS_iff : ∀ ω₁ ω₂, T.proj (boolSet nv sHas) ω₁ = T.proj (boolSet nv sHas) ω₂ ↔
        maskRV V (if side < 2 then ∅ else compl2 j₁ j₂) ω₁ =
        maskRV V (if side < 2 then ∅ else compl2 j₁ j₂) ω₂ := by
      by_cases hs2 : side < 2
      · dsimp only [sHas, V, N]; rw [ite_eq_left hs2, ite_eq_left hs2]; exact hS_mt
      · dsimp only [sHas, V, N]; rw [ite_eq_right hs2, ite_eq_right hs2]
        exact maskRV_eq_iff_proj_VFilter T isConst wX wY hreg4 (compl2 j₁ j₂) c2Has hc2
    have hSb_iff : ∀ ω₁ ω₂, T.proj (boolSet nv sbHas) ω₁ = T.proj (boolSet nv sbHas) ω₂ ↔
        maskRV Vb (if side < 2 then compl2 j₁ j₂ else ∅) ω₁ =
        maskRV Vb (if side < 2 then compl2 j₁ j₂ else ∅) ω₂ := by
      by_cases hs2 : side < 2
      · dsimp only [sbHas, Vb, N]; rw [ite_eq_left hs2, ite_eq_left hs2]
        exact maskRV_eq_iff_proj_VbFilter T isConst wX wY hreg4 (compl2 j₁ j₂) c2Has hc2
      · dsimp only [sbHas, Vb, N]; rw [ite_eq_right hs2, ite_eq_right hs2]; exact hSb_mt
    rw [aeipB_eq, aeipF_eq]
    refine satBasePredHas_sound T isConst 3 unifRat3 unifRat4 blkB blkF eHas sHas sbHas
      (r7 + idx * vS3) hBc' hE_iff hS_iff hSb_iff fun t ht ↦ ?_
    rw [unifRat3_p, unifRat3_q, unifRat4_p, unifRat4_q] at ht
    have hmul : (idx + 1) * pS3 ≤ (8 * k * k + 2) * pS3 := Nat.mul_le_mul_right pS3 (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [← hPrems (c5 + idx * pS3 + t)
      (by rw [aeipNumPrems_eq]; dsimp only [c5, c4, k, N, pS3] at hmul ⊢; omega)]
    refine cmiBit_congr T fun s _ j _ ↦ ?_
    rw [aeipPremBit_c5 D isConst wX wY idx t s j
        (by dsimp only [k, N] at hidx_lt ⊢; exact hidx_lt.trans (by omega)) ht,
      unifRat3_p, unifRat3_q, unifRat4_p, unifRat4_q]
    dsimp only
    dsimp only [k, N] at hidx_lt hq1 hdiv_4k hdiv_4 hmod_4
    rw [ite_eq_left hidx_lt]
    have hisH : (4 * (4 * D.numTiles) * (4 * D.numTiles) ≤ idx) ↔ isH = true := by
      dsimp only [idx, k, N] at hidx'_lt ⊢
      cases isH
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact iff_of_false (by omega) not_false
      · simp only [↓reduceIte]
        exact iff_of_true (by omega) trivial
    simp only [hq1, hdiv_4k, hdiv_4, hmod_4, hisH]
    have hr23 : aeipR3 isConst wX wY = aeipR2 isConst wX wY + 9 := rfl
    cases isH
    · simp only [Bool.false_eq_true, ↓reduceIte] at hact heHas ⊢
      rw [ite_eq_left hact, ← heHas]
      dsimp only [blkB, blkF, r7, r6, r3, r2, k, N, vS3, sHas, sbHas, c2Has]
      rw [hr23]
    · simp only [↓reduceIte] at hact heHas ⊢
      rw [ite_eq_left hact, ← heHas]
      dsimp only [blkB, blkF, r7, r6, r3, r2, k, N, vS3, sHas, sbHas, c2Has]
      rw [hr23]
  have hS3_Z : ∀ (neg : Bool),
      predSatLeHalf T.pmf (aeipB T isConst wX wY) (if neg then {Fin.last k} else ∅)
        (if neg then ∅ else {Fin.last k}) (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω)) V Vb
        (aeipF T isConst wX wY) := fun neg ↦ by
    let idx := if neg then 8 * k * k + 1 else 8 * k * k
    let sHas := if neg then aeipVFilter N isConst wX wY (fun x ↦ decide (x = k)) else fun _ ↦ false
    let sbHas :=
      if neg then fun _ ↦ false else aeipVbFilter N isConst wX wY (fun x ↦ decide (x = k))
    rw [aeipB_eq, aeipF_eq]
    refine satBasePredHas_sound T isConst 3 unifRat3 unifRat4 blkB blkF
      (aeipEHas isConst wX wY true true true true false) sHas sbHas
      (r7 + idx * vS3) hBc' (fun ω₁ ω₂ ↦ by
        rw [proj_aeipEHas_eq_iff]; dsimp only [X₁, X₂, Y₁, Y₂]
        simp only [Bool.false_eq_true, true_implies, Prod.mk.injEq]; tauto)
      (by cases neg
          · dsimp only [sHas]; rw [ite_eq_right Bool.false_ne_true]; exact hS_mt
          · dsimp only [sHas]; rw [ite_eq_left rfl]; exact hS_last)
      (by cases neg
          · dsimp only [sbHas]; rw [ite_eq_right Bool.false_ne_true]; exact hSb_last
          · dsimp only [sbHas]; rw [ite_eq_left rfl]; exact hSb_mt)
      fun t ht ↦ ?_
    rw [unifRat3_p, unifRat3_q, unifRat4_p, unifRat4_q] at ht
    have hmul : (idx + 1) * pS3 ≤ (8 * k * k + 2) * pS3 := by
      cases neg <;> exact Nat.mul_le_mul_right pS3 (by dsimp [idx]; omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [← hPrems (c5 + idx * pS3 + t)
      (by rw [aeipNumPrems_eq]; dsimp only [c5, c4, k, N, pS3] at hmul ⊢; omega)]
    refine cmiBit_congr T fun s _ j _ ↦ ?_
    rw [aeipPremBit_c5 D isConst wX wY idx t s j (by
          dsimp only [idx, k, N]; cases neg
          · simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [↓reduceIte]; omega) ht,
      unifRat3_p, unifRat3_q, unifRat4_p, unifRat4_q]
    dsimp only
    cases neg
    · dsimp only [idx, sHas, sbHas, k, N]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_right (by omega), ite_eq_right (by omega)]
      dsimp only [blkB, blkF, r7, r6, r3, r2, k, N, vS3]; rfl
    · dsimp only [idx, sHas, sbHas, k, N]
      simp only [↓reduceIte]
      rw [ite_eq_right (by omega)]
      dsimp only [blkB, blkF, r7, r6, r3, r2, k, N, vS3]; rfl
  have hE123Z : ∀ ω₁ ω₂,
      T.proj (boolSet nv (aeipEHas isConst wX wY true true true false true)) ω₁ =
        T.proj (boolSet nv (aeipEHas isConst wX wY true true true false true)) ω₂ ↔
      (X₁ ω₁, X₂ ω₁, Y₁ ω₁, Z ω₁) = (X₁ ω₂, X₂ ω₂, Y₁ ω₂, Z ω₂) := fun _ _ ↦ by
    rw [proj_aeipEHas_eq_iff]; dsimp only [X₁, X₂, Y₁, Z]
    simp only [Bool.false_eq_true, true_implies, Prod.mk.injEq]; tauto
  have hE124Z : ∀ ω₁ ω₂,
      T.proj (boolSet nv (aeipEHas isConst wX wY true true false true true)) ω₁ =
        T.proj (boolSet nv (aeipEHas isConst wX wY true true false true true)) ω₂ ↔
      (X₁ ω₁, X₂ ω₁, Y₂ ω₁, Z ω₁) = (X₁ ω₂, X₂ ω₂, Y₂ ω₂, Z ω₂) := fun _ _ ↦ by
    rw [proj_aeipEHas_eq_iff]; dsimp only [X₁, X₂, Y₂, Z]
    simp only [Bool.false_eq_true, true_implies, Prod.mk.injEq]; tauto
  have hE134Z : ∀ ω₁ ω₂,
      T.proj (boolSet nv (aeipEHas isConst wX wY true false true true true)) ω₁ =
        T.proj (boolSet nv (aeipEHas isConst wX wY true false true true true)) ω₂ ↔
      (X₁ ω₁, Y₁ ω₁, Y₂ ω₁, Z ω₁) = (X₁ ω₂, Y₁ ω₂, Y₂ ω₂, Z ω₂) := fun _ _ ↦ by
    rw [proj_aeipEHas_eq_iff]; dsimp only [X₁, Y₁, Y₂, Z]
    simp only [Bool.false_eq_true, true_implies, Prod.mk.injEq]; tauto
  have hE234Z : ∀ ω₁ ω₂,
      T.proj (boolSet nv (aeipEHas isConst wX wY false true true true true)) ω₁ =
        T.proj (boolSet nv (aeipEHas isConst wX wY false true true true true)) ω₂ ↔
      (X₂ ω₁, Y₁ ω₁, Y₂ ω₁, Z ω₁) = (X₂ ω₂, Y₁ ω₂, Y₂ ω₂, Z ω₂) := fun _ _ ↦ by
    rw [proj_aeipEHas_eq_iff]; dsimp only [X₂, Y₁, Y₂, Z]
    simp only [Bool.false_eq_true, true_implies, Prod.mk.injEq]; tauto
  rw [predOtori'_def, predCtori'_def]
  refine ⟨⟨extract_predTori' T D isConst wX wY hBc hcUX hcUY hPrems,
      extract_predCold T D isConst wX wY hreg4 hBc hcG hPrems⟩,
    hS2 0 (by decide) _ _ rfl hE123Z, hS2 1 (by decide) _ _ rfl hE124Z,
    hS2 2 (by decide) _ _ rfl hE134Z, hS2 3 (by decide) _ _ rfl hE234Z,
    fun j₁ j₂ hj ↦ ⟨hS3_pair false j₁ j₂ 0 (by decide) hj _ _ rfl hE123Z,
      hS3_pair false j₁ j₂ 1 (by decide) hj _ _ rfl hE124Z,
      hS3_pair false j₁ j₂ 2 (by decide) hj _ _ rfl hE123Z,
      hS3_pair false j₁ j₂ 3 (by decide) hj _ _ rfl hE124Z⟩,
    fun j₁ j₂ hj ↦ ⟨hS3_pair true j₁ j₂ 0 (by decide) hj _ _ rfl hE134Z,
      hS3_pair true j₁ j₂ 1 (by decide) hj _ _ rfl hE234Z,
      hS3_pair true j₁ j₂ 2 (by decide) hj _ _ rfl hE134Z,
      hS3_pair true j₁ j₂ 3 (by decide) hj _ _ rfl hE234Z⟩,
    hS3_Z true, hS3_Z false⟩

private lemma extract_predTtori'Body {nv : ℕ} (T : JointDiscreteTuple nv) (D : TilingSystem)
    (isConst : Bool) (wX wY : ℕ)
    (hreg4 : aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1) ≤ nv)
    (hBc : supportCardRV T.pmf (aeipB T isConst wX wY) = 2)
    (hcUX : supportCardRV T.pmf (aeipUX T isConst wX wY) ≤ 2)
    (hcUY : supportCardRV T.pmf (aeipUY T isConst wX wY) ≤ 2)
    (hcG : supportCardRV T.pmf (aeipG T isConst wX wY) ≤ 2)
    (hPrems : ∀ t < aeipNumPrems D.numTiles, cmiBit T (aeipPremBit D isConst wX wY t) = 0) :
    predTtori'Body D T.pmf (aeipB T isConst wX wY) (aeipX1 T isConst wX) (aeipX2 T isConst wX)
      (aeipY1 T isConst wX wY) (aeipY2 T isConst wX wY) (aeipZ T isConst wX wY)
      (aeipW T D.numTiles isConst wX wY) (aeipV T D.numTiles isConst wX wY)
      (aeipVb T D.numTiles isConst wX wY) (aeipF T isConst wX wY) := by
  let N := D.numTiles; let k := 4 * N
  let r2 := aeipR2 isConst wX wY; let r3 := aeipR3 isConst wX wY
  let r8 := r3 + 3 * (k + 1) + (k + 4) * unifKVars isConst 2 1 2 3 2 +
    2 * (k + 1) * flipVars isConst + 4 * satBaseVars isConst 2 1 2 3 2 +
    (8 * k * k + 2) * satBaseVars isConst 3 3 2 5 3
  let vS105 := satBaseVars isConst 105 114 17 47 7
  let pS105 := satBasePrems 114 17 47 7
  let c6 := 54 + 2 * (k + 1) + 2 * k * k + (k + 4) * unifKPrems 1 2 3 2 +
    2 * (k + 1) * flipPrems + 4 * satBasePrems 1 2 3 2 +
    (8 * k * k + 2) * satBasePrems 3 2 5 3
  let blkB : Blk := (r2, 1); let blkF : Blk := (r2 + 1, 1)
  let X₁ := aeipX1 T isConst wX; let X₂ := aeipX2 T isConst wX
  let Y₁ := aeipY1 T isConst wX wY; let Y₂ := aeipY2 T isConst wX wY
  let Z := aeipZ T isConst wX wY
  let V := aeipV T N isConst wX wY; let Vb := aeipVb T N isConst wX wY
  have hBc' : supportCardRV T.pmf (blkRV T blkB) = 2 := by rw [← aeipB_eq]; exact hBc
  have hI_slot : ∀ (block : ℕ) (hblk : block < 3) (t₀ t₁ t₂ t₃ : Fin N) (neg : Bool)
      (hact : (if block = 0 then !inD11Quad D t₀ t₁ t₂ t₃
        else if block = 1 then !inD12Quad D t₀ t₁ t₂ t₃ else !inD21Quad D t₀ t₁ t₂ t₃) = true)
      {αE : Type} [Fintype αE] (E : Fin T.cardΩ → αE)
      (eHas : ℕ → Bool)
      (heHas : eHas = (if block = 0 then aeipEHas isConst wX wY true false true false true
        else if block = 1 then aeipEHas isConst wX wY true false false true true
        else aeipEHas isConst wX wY false true true false true))
      (hE_iff : ∀ ω₁ ω₂, T.proj (boolSet nv eHas) ω₁ = T.proj (boolSet nv eHas) ω₂ ↔ E ω₁ = E ω₂),
      let S := compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3)
      predSatLeThreeQuarters T.pmf (aeipB T isConst wX wY) (if neg then S else ∅)
        (if neg then ∅ else S) E V Vb (aeipF T isConst wX wY) := by
    intro block hblk t₀ t₁ t₂ t₃ neg hact αE _ E eHas heHas hE_iff
    let S := compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3)
    have hN : 0 < N := Fin.pos t₀
    have hN2 : 0 < N ^ 2 := Nat.pow_pos hN
    have hN3 : 0 < N ^ 3 := Nat.pow_pos hN
    have h23 : t₂.1 * N + t₃.1 < N ^ 2 := by
      calc t₂.1 * N + t₃.1 < t₂.1 * N + N := Nat.add_lt_add_left t₃.2 _
        _ = (t₂.1 + 1) * N := by ring
        _ ≤ N * N := Nat.mul_le_mul_right N t₂.2
        _ = N ^ 2 := by ring
    have h123 : t₁.1 * N ^ 2 + (t₂.1 * N + t₃.1) < N ^ 3 := by
      calc t₁.1 * N ^ 2 + (t₂.1 * N + t₃.1) < t₁.1 * N ^ 2 + N ^ 2 := Nat.add_lt_add_left h23 _
        _ = (t₁.1 + 1) * N ^ 2 := by ring
        _ ≤ N * N ^ 2 := Nat.mul_le_mul_right (N ^ 2) t₁.2
        _ = N ^ 3 := by ring
    let q := t₀.1 * N ^ 3 + t₁.1 * N ^ 2 + t₂.1 * N + t₃.1
    have hq_lt : q < N ^ 4 := by
      calc q = t₀.1 * N ^ 3 + (t₁.1 * N ^ 2 + (t₂.1 * N + t₃.1)) := by ring
        _ < t₀.1 * N ^ 3 + N ^ 3 := Nat.add_lt_add_left h123 _
        _ = (t₀.1 + 1) * N ^ 3 := by ring
        _ ≤ N * N ^ 3 := Nat.mul_le_mul_right (N ^ 3) t₀.2
        _ = N ^ 4 := by ring
    let rem := 2 * q + if neg then 1 else 0
    have hrem_lt : rem < 2 * N ^ 4 := by cases neg <;> dsimp [rem] <;> omega
    let idx := block * (2 * N ^ 4) + rem
    have hidx_lt : idx < 6 * N ^ 4 := by
      calc idx < block * (2 * N ^ 4) + 2 * N ^ 4 := Nat.add_lt_add_left hrem_lt _
        _ = (block + 1) * (2 * N ^ 4) := by ring
        _ ≤ 3 * (2 * N ^ 4) := Nat.mul_le_mul_right _ hblk
        _ = 6 * N ^ 4 := by ring
    have hdiv_blk : idx / (2 * N ^ 4) = block := by
      rw [show idx = rem + (2 * N ^ 4) * block by ring,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
    have hmod_rem : idx % (2 * N ^ 4) = rem := by
      rw [show idx = rem + (2 * N ^ 4) * block by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
    have hdiv_q : rem / 2 = q := by cases neg <;> dsimp [rem] <;> omega
    have hmod_neg : (rem % 2 = 1) ↔ neg = true := by cases neg <;> simp [rem]
    have ht0 : q / N ^ 3 = t₀.1 := by
      rw [show q = (t₁.1 * N ^ 2 + (t₂.1 * N + t₃.1)) + N ^ 3 * t₀.1 by ring,
        Nat.add_mul_div_left _ _ hN3, Nat.div_eq_of_lt h123, Nat.zero_add]
    have ht1 : (q / N ^ 2) % N = t₁.1 := by
      rw [show q = (t₂.1 * N + t₃.1) + N ^ 2 * (t₁.1 + t₀.1 * N) by ring,
        Nat.add_mul_div_left _ _ hN2, Nat.div_eq_of_lt h23, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t₁.2]
    have ht2 : (q / N) % N = t₂.1 := by
      rw [show q = t₃.1 + N * (t₂.1 + (t₀.1 * N + t₁.1) * N) by ring,
        Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt t₃.2, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t₂.2]
    have ht3 : q % N = t₃.1 := by
      rw [show q = t₃.1 + N * (t₀.1 * N ^ 2 + t₁.1 * N + t₂.1) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t₃.2]
    let c4Has := fun x : ℕ ↦
      decide (x ≠ 4 * t₀.1 ∧ x ≠ 4 * t₁.1 + 1 ∧ x ≠ 4 * t₂.1 + 2 ∧ x ≠ 4 * t₃.1 + 3)
    have hc4 : ∀ i : Fin (k + 1), i ∈ S ↔ c4Has i.1 = true := fun i ↦ by
      dsimp only [S]; rw [compl4_def]
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or, c4Has, decide_eq_true_eq, Fin.ext_iff, Fin.val_castSucc, gTile_def]
      rfl
    let sHas := if neg then aeipVFilter N isConst wX wY c4Has else fun _ ↦ false
    let sbHas := if neg then fun _ ↦ false else aeipVbFilter N isConst wX wY c4Has
    have hS_mt : ∀ ω₁ ω₂,
        T.proj (boolSet nv (fun _ ↦ false)) ω₁ = T.proj (boolSet nv (fun _ ↦ false)) ω₂ ↔
        maskRV V ∅ ω₁ = maskRV V ∅ ω₂ := fun _ _ ↦ by
      rw [boolSet_false nv]; exact iff_of_true (Subsingleton.elim _ _) (funext fun x ↦ by simp)
    have hSb_mt : ∀ ω₁ ω₂,
        T.proj (boolSet nv (fun _ ↦ false)) ω₁ = T.proj (boolSet nv (fun _ ↦ false)) ω₂ ↔
        maskRV Vb ∅ ω₁ = maskRV Vb ∅ ω₂ := fun _ _ ↦ by
      rw [boolSet_false nv]; exact iff_of_true (Subsingleton.elim _ _) (funext fun x ↦ by simp)
    rw [aeipB_eq, aeipF_eq]
    refine satBasePredHas_sound T isConst 105 unifRat105 unifRat106 blkB blkF eHas sHas sbHas
      (r8 + idx * vS105) hBc' hE_iff
      (by cases neg
          · dsimp only [sHas, V, N]; rw [ite_eq_right Bool.false_ne_true]; exact hS_mt
          · dsimp only [sHas, V, N]; rw [ite_eq_left rfl]
            exact maskRV_eq_iff_proj_VFilter T isConst wX wY hreg4 S c4Has hc4)
      (by cases neg
          · dsimp only [sbHas, Vb, N]; rw [ite_eq_right Bool.false_ne_true]
            exact maskRV_eq_iff_proj_VbFilter T isConst wX wY hreg4 S c4Has hc4
          · dsimp only [sbHas, Vb, N]; rw [ite_eq_left rfl]; exact hSb_mt)
      fun t ht ↦ ?_
    rw [unifRat105_p, unifRat105_q, unifRat106_p, unifRat106_q] at ht
    have hmul : (idx + 1) * pS105 ≤ 6 * N ^ 4 * pS105 := Nat.mul_le_mul_right pS105 hidx_lt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [← hPrems (c6 + idx * pS105 + t)
      (by rw [aeipNumPrems_eq]; dsimp only [c6, k, N, pS105] at hmul ⊢; omega)]
    refine cmiBit_congr T fun s _ j _ ↦ ?_
    rw [aeipPremBit_c6 D isConst wX wY idx t s j ht,
      unifRat105_p, unifRat105_q, unifRat106_p, unifRat106_q]
    dsimp only
    dsimp only [N] at hdiv_blk hmod_rem hdiv_q hmod_neg ht0 ht1 ht2 ht3
    have ht0lt : t₀.1 < D.numTiles := t₀.2
    have ht1lt : t₁.1 < D.numTiles := t₁.2
    have ht2lt : t₂.1 < D.numTiles := t₂.2
    have ht3lt : t₃.1 < D.numTiles := t₃.2
    simp only [hdiv_blk, hmod_rem, hdiv_q, ht0, ht1, ht2, ht3, ht0lt, ht1lt, ht2lt, ht3lt,
      ↓reduceDIte, Fin.eta, hact, ↓reduceIte, hmod_neg, ← heHas]
    cases neg
    · dsimp only [blkB, blkF, r8, r3, r2, k, N, vS105, sHas, sbHas]; rfl
    · dsimp only [blkB, blkF, r8, r3, r2, k, N, vS105, sHas, sbHas]; rfl
  have hE13Z : ∀ ω₁ ω₂,
      T.proj (boolSet nv (aeipEHas isConst wX wY true false true false true)) ω₁ =
        T.proj (boolSet nv (aeipEHas isConst wX wY true false true false true)) ω₂ ↔
      (X₁ ω₁, Y₁ ω₁, Z ω₁) = (X₁ ω₂, Y₁ ω₂, Z ω₂) := fun _ _ ↦ by
    rw [proj_aeipEHas_eq_iff]; dsimp only [X₁, Y₁, Z]
    simp only [Bool.false_eq_true, true_implies, Prod.mk.injEq]; tauto
  have hE14Z : ∀ ω₁ ω₂,
      T.proj (boolSet nv (aeipEHas isConst wX wY true false false true true)) ω₁ =
        T.proj (boolSet nv (aeipEHas isConst wX wY true false false true true)) ω₂ ↔
      (X₁ ω₁, Y₂ ω₁, Z ω₁) = (X₁ ω₂, Y₂ ω₂, Z ω₂) := fun _ _ ↦ by
    rw [proj_aeipEHas_eq_iff]; dsimp only [X₁, Y₂, Z]
    simp only [Bool.false_eq_true, true_implies, Prod.mk.injEq]; tauto
  have hE23Z : ∀ ω₁ ω₂,
      T.proj (boolSet nv (aeipEHas isConst wX wY false true true false true)) ω₁ =
        T.proj (boolSet nv (aeipEHas isConst wX wY false true true false true)) ω₂ ↔
      (X₂ ω₁, Y₁ ω₁, Z ω₁) = (X₂ ω₂, Y₁ ω₂, Z ω₂) := fun _ _ ↦ by
    rw [proj_aeipEHas_eq_iff]; dsimp only [X₂, Y₁, Z]
    simp only [Bool.false_eq_true, true_implies, Prod.mk.injEq]; tauto
  rw [predTtori'Body_def]
  exact ⟨extract_predOtori' T D isConst wX wY hreg4 hBc hcUX hcUY hcG hPrems,
    fun t₀ t₁ t₂ t₃ ht ↦ ⟨hI_slot 0 (by decide) t₀ t₁ t₂ t₃ false ht _ _ rfl hE13Z,
      hI_slot 0 (by decide) t₀ t₁ t₂ t₃ true ht _ _ rfl hE13Z⟩,
    fun t₀ t₁ t₂ t₃ ht ↦ ⟨hI_slot 1 (by decide) t₀ t₁ t₂ t₃ false ht _ _ rfl hE14Z,
      hI_slot 1 (by decide) t₀ t₁ t₂ t₃ true ht _ _ rfl hE14Z⟩,
    fun t₀ t₁ t₂ t₃ ht ↦ ⟨hI_slot 2 (by decide) t₀ t₁ t₂ t₃ false ht _ _ rfl hE23Z,
      hI_slot 2 (by decide) t₀ t₁ t₂ t₃ true ht _ _ rfl hE23Z⟩⟩

private lemma supportCardRV_aeipX1_le_nv {nv N m n : ℕ} (isConst : Bool) (wX wY : ℕ)
    (hnv : nv = aeipNumVars N isConst wX wY) (T : JointDiscreteTuple nv)
    (hB : ∀ j, T.supportCard j ≤ aeipBoundAt N m n isConst wX wY j.1) :
    supportCardRV T.pmf (aeipX1 T isConst wX) ≤ if isConst then 2 ^ wX else m := by
  have hxw_f : aeipXW false wX = 1 := by rw [aeipXW_eq]; simp
  have hxw_t : aeipXW true wX = wX := by rw [aeipXW_eq]; simp
  rw [aeipX1_eq, supportCardRV_blkRV_eq]
  cases isConst
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : 0 < nv := by rw [hnv, aeipNumVars_eq]; omega
    refine (supportCardRV_blk_le_bound T _ hB 0 hlt).trans (le_of_eq ?_)
    rw [aeipBoundAt_def]; simp only [Bool.false_eq_true, ↓reduceIte, hxw_f]
    rw [ite_eq_left (by omega)]
  · simp only [↓reduceIte]
    refine supportCardRV_blk_le_two_pow T (b := (0, wX))
      (by rw [hnv, aeipNumVars_eq, hxw_t]; omega) fun j _ ↦ ?_
    refine (hB j).trans (le_of_eq ?_); rw [aeipBoundAt_def]; simp only [↓reduceIte]

private lemma supportCardRV_aeipY1_le_nv {nv N m n : ℕ} (isConst : Bool) (wX wY : ℕ)
    (hnv : nv = aeipNumVars N isConst wX wY) (T : JointDiscreteTuple nv)
    (hB : ∀ j, T.supportCard j ≤ aeipBoundAt N m n isConst wX wY j.1) :
    supportCardRV T.pmf (aeipY1 T isConst wX wY) ≤ if isConst then 2 ^ wY else n := by
  have hxw_f : aeipXW false wX = 1 := by rw [aeipXW_eq]; simp
  have hxw_t : aeipXW true wX = wX := by rw [aeipXW_eq]; simp
  have hyw_f : aeipYW false wY = 1 := by rw [aeipYW_eq]; simp
  have hyw_t : aeipYW true wY = wY := by rw [aeipYW_eq]; simp
  have hr1 : aeipR1 isConst wX = 6 * aeipXW isConst wX := rfl
  rw [aeipY1_eq, hr1, supportCardRV_blkRV_eq]
  cases isConst
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : 6 * 1 < nv := by rw [hnv, aeipNumVars_eq, hxw_f]; omega
    refine (supportCardRV_blk_le_bound T _ hB (6 * 1) hlt).trans (le_of_eq ?_)
    rw [aeipBoundAt_def]; simp only [Bool.false_eq_true, ↓reduceIte, hxw_f, hyw_f]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · simp only [↓reduceIte]
    refine supportCardRV_blk_le_two_pow T (b := (6 * wX, wY))
      (by rw [hnv, aeipNumVars_eq, hxw_t, hyw_t]; omega) fun j _ ↦ ?_
    refine (hB j).trans (le_of_eq ?_); rw [aeipBoundAt_def]; simp only [↓reduceIte]

private lemma compileAEIP_sound_core (D : TilingSystem) (targetTile : Fin D.numTiles)
    (m n : ℕ) (isConst : Bool) (wX wY : ℕ)
    {nv : ℕ} (hnv : nv = aeipNumVars D.numTiles isConst wX wY) (T : JointDiscreteTuple nv)
    (hBnds : ∀ j : Fin nv, T.supportCard j ≤ aeipBoundAt D.numTiles m n isConst wX wY j.1)
    (hPrems : ∀ t < aeipNumPrems D.numTiles, cmiBit T (aeipPremBit D isConst wX wY t) = 0)
    (hConcl : cmiBit T (aeipConclBit D.numTiles targetTile.1 isConst wX wY) ≠ 0) :
    ∃ (K L : ℕ), 2 ≤ K ∧ K ≤ (if isConst then 2 ^ wX else m) ∧
      2 ≤ L ∧ L ≤ (if isConst then 2 ^ wY else n) ∧
      ∃ grid : Fin K → Fin L → Fin D.numTiles,
        IsPeriodicTiling D grid ∧ ∃ i j, grid i j = targetTile := by
  classical
  let N := D.numTiles; let k := 4 * N
  have hr3 : aeipR3 isConst wX wY = 6 * aeipXW isConst wX + 6 * aeipYW isConst wY + 9 := rfl
  have hr23 : aeipR3 isConst wX wY = aeipR2 isConst wX wY + 9 := rfl
  have hreg4 : aeipR3 isConst wX wY + 3 * (4 * N + 1) ≤ nv := by
    rw [hnv, aeipNumVars_eq, hr3]; omega
  let B := aeipB T isConst wX wY; let F := aeipF T isConst wX wY
  let X₁ := aeipX1 T isConst wX; let X₂ := aeipX2 T isConst wX
  let Y₁ := aeipY1 T isConst wX wY; let Y₂ := aeipY2 T isConst wX wY
  let Z := aeipZ T isConst wX wY
  let W := aeipW T N isConst wX wY; let V := aeipV T N isConst wX wY
  let Vb := aeipVb T N isConst wX wY
  let w₀ := labelBitVec 0 (gTile targetTile 0)
  let S0 := Finset.univ.filter fun i : Fin (k + 1) ↦ w₀ i = 1
  let Sb0 := Finset.univ.filter fun i : Fin (k + 1) ↦ w₀ i = 0
  have hcS0 : ∀ i : Fin (k + 1), i ∈ S0 ↔ decide (i.1 = 4 * targetTile.1) = true := fun i ↦ by
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, w₀,
      labelBitVec_def]
    by_cases he : i = (gTile targetTile 0).castSucc
    · have hv : i.1 = 4 * targetTile.1 := by
        have := congrArg Fin.val he; simp only [Fin.val_castSucc, gTile_def] at this; omega
      rw [ite_eq_left he]; exact iff_of_true (by decide) hv
    · have hv : i.1 ≠ 4 * targetTile.1 := fun h ↦
        he (Fin.ext (by simp only [Fin.val_castSucc, gTile_def]; omega))
      rw [ite_eq_right he]; exact iff_of_false (by decide) hv
  have hcSb0 : ∀ i : Fin (k + 1), i ∈ Sb0 ↔ decide (i.1 ≠ 4 * targetTile.1) = true := fun i ↦ by
    simp only [Sb0, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, w₀,
      labelBitVec_def]
    by_cases he : i = (gTile targetTile 0).castSucc
    · have hv : i.1 = 4 * targetTile.1 := by
        have := congrArg Fin.val he; simp only [Fin.val_castSucc, gTile_def] at this; omega
      rw [ite_eq_left he]; exact iff_of_false (by decide) (not_not.2 hv)
    · have hv : i.1 ≠ 4 * targetTile.1 := fun h ↦
        he (Fin.ext (by simp only [Fin.val_castSucc, gTile_def]; omega))
      rw [ite_eq_right he]; exact iff_of_true rfl hv
  have hConclPos : 0 < condEntropyBits T.pmf F
      (fun ω ↦ (maskRV V S0 ω, maskRV Vb Sb0 ω, W ω)) := by
    have hpos : 0 < cmiBit T (aeipConclBit D.numTiles targetTile.1 isConst wX wY) :=
      lt_of_le_of_ne (by rw [cmiBit_eq]; exact condMutualInfoBits_nonneg _ _ _ _) hConcl.symm
    have heq : cmiBit T (aeipConclBit D.numTiles targetTile.1 isConst wX wY) =
        condEntropyBits T.pmf F (fun ω ↦ (maskRV V S0 ω, maskRV Vb Sb0 ω, W ω)) := by
      dsimp only [F]
      rw [cmiBit_eq, condEntropyBits_eq_condMutualInfoBits_self, aeipF_eq]
      refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
      · refine blkRV_eq_iff_bit T (aeipR2 isConst wX wY + 1, 1) _ (fun j _ ↦ ?_) ω₁ ω₂
        exact aeipConclBit_lt2 N targetTile.1 isConst wX wY 0 j (by decide)
      · refine blkRV_eq_iff_bit T (aeipR2 isConst wX wY + 1, 1) _ (fun j _ ↦ ?_) ω₁ ω₂
        exact aeipConclBit_lt2 N targetTile.1 isConst wX wY 1 j (by decide)
      · have he : boolSet nv (aeipConclBit N targetTile.1 isConst wX wY 2) = boolSet nv (fun j ↦
            aeipIsW N isConst wX wY j ||
            aeipVFilter N isConst wX wY (fun x ↦ decide (x = 4 * targetTile.1)) j ||
            aeipVbFilter N isConst wX wY (fun x ↦ decide (x ≠ 4 * targetTile.1)) j) :=
          boolSet_eq_of_forall fun j _ ↦
            aeipConclBit_ge2 N targetTile.1 isConst wX wY 2 j (by omega)
        rw [he, proj_union3_eq_iff, W_eq_iff_proj_IsW T isConst wX wY hreg4,
          maskRV_eq_iff_proj_VFilter T isConst wX wY hreg4 S0 _ hcS0,
          maskRV_eq_iff_proj_VbFilter T isConst wX wY hreg4 Sb0 _ hcSb0]
        dsimp only [V, Vb, W]; simp only [Prod.mk.injEq]; tauto
    rwa [← heq]
  have hcF_le : supportCardRV T.pmf F ≤ 2 := by
    dsimp only [F]; rw [aeipF_eq]
    exact supportCardRV_blk1_le_two T isConst wX wY hBnds (by omega) (by omega) (by omega)
  have hcF_ge : 2 ≤ supportCardRV T.pmf F := by
    by_contra hlt
    have hle1 : supportCardRV T.pmf F ≤ 1 := by omega
    linarith [condEntropyBits_eq_zero_of_supportCardRV_le_one T.pmf F
      (fun ω ↦ (maskRV V S0 ω, maskRV Vb Sb0 ω, W ω)) hle1]
  have hcF : supportCardRV T.pmf F = 2 := le_antisymm hcF_le hcF_ge
  have hBc : supportCardRV T.pmf B = 2 := by
    have heq := (predUnifEq_sound (extract_unifEq_F_B T D isConst wX wY hPrems)).2.2
    exact heq.symm.trans hcF
  have hcUX : supportCardRV T.pmf (aeipUX T isConst wX wY) ≤ 2 := by
    rw [aeipUX_eq]
    exact supportCardRV_blk1_le_two T isConst wX wY hBnds (by omega) (by omega) (by omega)
  have hcUY : supportCardRV T.pmf (aeipUY T isConst wX wY) ≤ 2 := by
    rw [aeipUY_eq]
    exact supportCardRV_blk1_le_two T isConst wX wY hBnds (by omega) (by omega) (by omega)
  have hcG : supportCardRV T.pmf (aeipG T isConst wX wY) ≤ 2 := by
    rw [aeipG_eq]
    exact supportCardRV_blk1_le_two T isConst wX wY hBnds (by omega) (by omega) (by omega)
  have hBody := extract_predTtori'Body T D isConst wX wY hreg4 hBc hcUX hcUY hcG hPrems
  have hBody' := hBody
  rw [predTtori'Body_def] at hBody'
  have hOt := hBody'.1
  rw [predOtori'_def] at hOt
  have hCt := hOt.1
  rw [predCtori'_def] at hCt
  have hCold := hCt.2
  rw [predCold_def] at hCold
  obtain ⟨φF, φW, φV, φVb, iF, iW, iV, iVb, hF_law, _, hMI_WF, hrel, _⟩ :=
    predCol'_sound hBc hCold.1
  obtain ⟨gW, hgW⟩ := (condEntropyBits_eq_zero_iff_exists_fun T.pmf W _).1 hCold.2.1
  let wFun := fun x i ↦ φW i (gW x i)
  have hW_fun : ∀ ω ∈ T.pmf.support,
      (fun i ↦ φW i (W ω i)) = wFun (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω) := fun ω hω ↦ by
    funext i; exact congrArg (φW i) (congrFun (hgW ω hω) i)
  rw [cor_sat iF iW iV iVb hF_law hMI_WF hrel w₀] at hConclPos
  have hnz : T.pmf.map (fun ω i ↦ φW i (W ω i)) w₀ ≠ 0 := by
    intro h0; dsimp only [W, N] at h0; rw [h0] at hConclPos
    simp only [ENNReal.toReal_zero, lt_self_iff_false] at hConclPos
  obtain ⟨ω₀, hω₀, hω₀_w⟩ := (PMF.mem_support_map_iff _ T.pmf w₀).1
    (((T.pmf.map _).mem_support_iff w₀).2 hnz)
  have ht0 : T.pmf.map (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω))
      (X₁ ω₀, X₂ ω₀, Y₁ ω₀, Y₂ ω₀, Z ω₀) ≠ 0 :=
    ((T.pmf.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ T.pmf _).2 ⟨ω₀, hω₀, rfl⟩)
  have hw0 : wFun (X₁ ω₀, X₂ ω₀, Y₁ ω₀, Y₂ ω₀, Z ω₀) = w₀ := by
    rw [← hW_fun ω₀ hω₀, hω₀_w]
  obtain ⟨K, L, hK2, hKX, hL2, hLY, grid, hper, hgrid00⟩ :=
    predTtori'_sound_from hBc hBody iF iW iV iVb hF_law hMI_WF hrel wFun hW_fun
      (X₁ ω₀) (X₂ ω₀) (Y₁ ω₀) (Y₂ ω₀) (Z ω₀) ht0 (gTile targetTile 0) hw0
  have hK_ub : K ≤ if isConst then 2 ^ wX else m :=
    hKX.trans (supportCardRV_aeipX1_le_nv isConst wX wY hnv T hBnds)
  have hL_ub : L ≤ if isConst then 2 ^ wY else n :=
    hLY.trans (supportCardRV_aeipY1_le_nv isConst wX wY hnv T hBnds)
  refine ⟨K, L, hK2, hK_ub, hL2, hL_ub, grid, hper, ⟨0, by omega⟩, ⟨0, by omega⟩, ?_⟩
  rw [hgrid00]; exact Fin.ext (gTile_div targetTile 0)

/-- Soundness of `compileAEIP`: whenever `compileAEIP D targetTile m n isConst wX wY` fails
(`¬ Holds`), `D` admits a `K × L` periodic tiling (`2 ≤ K ≤ ...`, `2 ≤ L ≤ ...`) containing
`targetTile` (`Section 4.7`, `\label{thm:repr}` & `Section 5`). -/
theorem compileAEIP_sound (D : TilingSystem) (targetTile : Fin D.numTiles)
    (m n : ℕ) (isConst : Bool) (wX wY : ℕ)
    (hNot : ¬ (compileAEIP D targetTile m n isConst wX wY).Holds) :
    ∃ (K L : ℕ), 2 ≤ K ∧ K ≤ (if isConst then 2 ^ wX else m) ∧
      2 ≤ L ∧ L ≤ (if isConst then 2 ^ wY else n) ∧
      ∃ grid : Fin K → Fin L → Fin D.numTiles,
        IsPeriodicTiling D grid ∧ ∃ i j, grid i j = targetTile := by
  classical
  rw [boundedCIInst_Holds_iff] at hNot
  push Not at hNot
  rcases hNot with ⟨T, hBnds, hPrems, hConcl⟩
  refine compileAEIP_sound_core D targetTile m n isConst wX wY
    (compileAEIP_numVars D targetTile m n isConst wX wY) T
    (fun j ↦ (hBnds j).trans_eq rfl) (fun t ht ↦ ?_) ?_
  · have hp := hPrems (⟨t, ht⟩ : Fin (aeipNumPrems D.numTiles))
    rw [compileAEIP_premises] at hp
    rw [cmiBit_eq]
    exact hp
  · rw [compileAEIP_conclusion] at hConcl
    rw [cmiBit_eq]
    exact hConcl

end MainSound

end Papers.arxiv_2408_02550
