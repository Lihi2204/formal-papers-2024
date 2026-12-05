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

public import Papers.arxiv_2408_02550.PredicatesCIDecoders

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Torus Grid, Switch, and Color-Assignment Extraction (`Section 4.7` & `Section 5`)

Extracts the primitive AEIP predicates `predUnifEq`, `predTori'`, `predSw`, and `predCold` on the
compiled `aeip*` random variables from vanishing `cmiBit` premises of `compileAEIP`.

## Main declarations

- `extract_unifEq_F_B`
- `extract_predTori'`
- `extract_predSw`
- `extract_predCold`

## Source correspondence

- `ci-conexptime.tex`, Section 4.7 (`Final construction`) and
  Section 5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

section SoundTori

private lemma aeipW_apply {nv : ℕ} (T : JointDiscreteTuple nv) (N : ℕ) (isConst : Bool)
    (wX wY : ℕ) (ω : Fin T.cardΩ) (i : Fin (4 * N + 1)) :
    aeipW T N isConst wX wY ω i = blkRV T (aeipR3 isConst wX wY + 3 * i.1, 1) ω :=
  congrFun (aeipW_eq T N isConst wX wY i) ω

private lemma aeipV_apply {nv : ℕ} (T : JointDiscreteTuple nv) (N : ℕ) (isConst : Bool)
    (wX wY : ℕ) (ω : Fin T.cardΩ) (i : Fin (4 * N + 1)) :
    aeipV T N isConst wX wY ω i = blkRV T (aeipR3 isConst wX wY + 3 * i.1 + 1, 1) ω :=
  congrFun (aeipV_eq T N isConst wX wY i) ω

private lemma aeipVb_apply {nv : ℕ} (T : JointDiscreteTuple nv) (N : ℕ) (isConst : Bool)
    (wX wY : ℕ) (ω : Fin T.cardΩ) (i : Fin (4 * N + 1)) :
    aeipVb T N isConst wX wY ω i = blkRV T (aeipR3 isConst wX wY + 3 * i.1 + 2, 1) ω :=
  congrFun (aeipVb_eq T N isConst wX wY i) ω

private lemma aeipF_apply {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool)
    (wX wY : ℕ) (ω : Fin T.cardΩ) :
    aeipF T isConst wX wY ω = blkRV T (aeipR2 isConst wX wY + 1, 1) ω :=
  congrFun (aeipF_eq T isConst wX wY) ω

private lemma blk_mi_of_cmiBit {nv : ℕ} (T : JointDiscreteTuple nv) (b₁ b₂ : Blk)
    (bit : ℕ → ℕ → Bool)
    (h : ∀ s < 3, ∀ j < nv,
      bit s j = (if s = 0 then blkMem b₁ j else if s = 1 then blkMem b₂ j else false))
    (hz : cmiBit T bit = 0) :
    mutualInfoBits T.pmf (blkRV T b₁) (blkRV T b₂) = 0 := by
  rw [mutualInfoBits_def, ← hz, cmiBit_eq]
  refine cmi_congr_of_eq_iff ?_ ?_ ?_
  · have hb1 : boolSet nv (bit 0) = boolSet nv (blkMem b₁) :=
      boolSet_eq_of_forall fun j hj ↦ by rw [h 0 (by decide) j hj]; rfl
    exact fun ω₁ ω₂ ↦ (blkRV_eq_iff T b₁ ω₁ ω₂).trans <| by rw [hb1]
  · have hb2 : boolSet nv (bit 1) = boolSet nv (blkMem b₂) :=
      boolSet_eq_of_forall fun j hj ↦ by
        rw [h 1 (by decide) j hj]; simp only [one_ne_zero, ↓reduceIte]
    exact fun ω₁ ω₂ ↦ (blkRV_eq_iff T b₂ ω₁ ω₂).trans <| by rw [hb2]
  · intro ω₁ ω₂
    have he : boolSet nv (bit 2) = ∅ := by
      rw [← boolSet_false nv]
      exact boolSet_eq_of_forall fun j hj ↦ by
        rw [h 2 (by decide) j hj]; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
    rw [he]; exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)

private lemma blk_ce_of_cmiBit {nv : ℕ} (T : JointDiscreteTuple nv) (b₁ b₂ b₃ : Blk)
    (bit : ℕ → ℕ → Bool)
    (h : ∀ s < 3, ∀ j < nv,
      bit s j = (if s < 2 then blkMem b₁ j else blkMem b₂ j || blkMem b₃ j))
    (hz : cmiBit T bit = 0) :
    condEntropyBits T.pmf (blkRV T b₁) (fun ω ↦ (blkRV T b₂ ω, blkRV T b₃ ω)) = 0 := by
  rw [condEntropyBits_eq_condMutualInfoBits_self, ← hz, cmiBit_eq]
  refine cmi_congr_of_eq_iff ?_ ?_ ?_
  · have hb0 : boolSet nv (bit 0) = boolSet nv (blkMem b₁) :=
      boolSet_eq_of_forall fun j hj ↦ by rw [h 0 (by decide) j hj]; rfl
    exact fun ω₁ ω₂ ↦ (blkRV_eq_iff T b₁ ω₁ ω₂).trans <| by rw [hb0]
  · have hb1 : boolSet nv (bit 1) = boolSet nv (blkMem b₁) :=
      boolSet_eq_of_forall fun j hj ↦ by rw [h 1 (by decide) j hj]; rfl
    exact fun ω₁ ω₂ ↦ (blkRV_eq_iff T b₁ ω₁ ω₂).trans <| by rw [hb1]
  · intro ω₁ ω₂
    have hb2 : boolSet nv (bit 2) = boolSet nv (fun j ↦ blkMem b₂ j || blkMem b₃ j) :=
      boolSet_eq_of_forall fun j hj ↦ by
        rw [h 2 (by decide) j hj]; simp only [lt_self_iff_false, ↓reduceIte]
    rw [hb2, proj_union_eq_iff]
    simp only [Prod.mk.injEq, blkRV_eq_iff]

/-- Extracts `predUnifEq F B` from premises `37..48` of `compileAEIP`. -/
lemma extract_unifEq_F_B {nv : ℕ} (T : JointDiscreteTuple nv) (D : TilingSystem)
    (isConst : Bool) (wX wY : ℕ)
    (hPrems : ∀ t < aeipNumPrems D.numTiles, cmiBit T (aeipPremBit D isConst wX wY t) = 0) :
    predUnifEq T.pmf (aeipF T isConst wX wY) (aeipB T isConst wX wY) := by
  rw [aeipF_eq, aeipB_eq]
  let r2 := aeipR2 isConst wX wY
  refine unifEqPredHas_sound T isConst 2 (r2 + 1, 1) (r2, 1) (r2 + 6) fun t ht ↦ ?_
  rw [unifEqPrems_eq] at ht
  rw [← hPrems (37 + t) (by rw [aeipNumPrems_eq]; omega)]
  refine cmiBit_congr T fun s _ j _ ↦ ?_
  rw [aeipPremBit_lt49 D isConst wX wY (37 + t) s j (by omega),
    aeipPreambleBit_t37 isConst wX wY t s j ht]

/-- Extracts `predTori'` on `(B, X₁, X₂, Y₁, Y₂, Z)` from the preamble and `unifK` premises. -/
lemma extract_predTori' {nv : ℕ} (T : JointDiscreteTuple nv) (D : TilingSystem)
    (isConst : Bool) (wX wY : ℕ)
    (hBc : supportCardRV T.pmf (aeipB T isConst wX wY) = 2)
    (hcUX : supportCardRV T.pmf (aeipUX T isConst wX wY) ≤ 2)
    (hcUY : supportCardRV T.pmf (aeipUY T isConst wX wY) ≤ 2)
    (hPrems : ∀ t < aeipNumPrems D.numTiles, cmiBit T (aeipPremBit D isConst wX wY t) = 0) :
    predTori' T.pmf (aeipB T isConst wX wY) (aeipX1 T isConst wX) (aeipX2 T isConst wX)
      (aeipY1 T isConst wX wY) (aeipY2 T isConst wX wY) (aeipZ T isConst wX wY) := by
  rw [aeipB_eq] at hBc
  rw [aeipUX_eq] at hcUX
  rw [aeipUY_eq] at hcUY
  rw [aeipB_eq, aeipX1_eq, aeipX2_eq, aeipY1_eq, aeipY2_eq, aeipZ_eq]
  let N := D.numTiles; let k := 4 * N
  let xW := aeipXW isConst wX; let yW := aeipYW isConst wY
  let r1 := 6 * xW; let r2 := aeipR2 isConst wX wY; let r3 := aeipR3 isConst wX wY
  let r4 := r3 + 3 * (k + 1)
  let vU2 := unifKVars isConst 2 1 2 3 2; let pU2 := unifKPrems 1 2 3 2
  let c2 := 54 + 2 * (k + 1) + 2 * k * k
  let blkX1 : Blk := (0, xW); let blkX2 : Blk := (xW, xW)
  let blkY1 : Blk := (r1, yW); let blkY2 : Blk := (r1 + yW, yW)
  let blkB : Blk := (r2, 1); let blkZ : Blk := (r2 + 2, 1)
  let blkUX : Blk := (r2 + 3, 1); let blkUY : Blk := (r2 + 4, 1)
  have hUnifK_slot : ∀ idx < 3, ∀ target : Blk,
      target = (if idx = 0 then blkUX else if idx = 1 then blkUY else blkZ) →
      predUnifK T.pmf (blkRV T blkB) 2 unifRat2 unifRat3 (blkRV T target) := by
    intro idx hidx target htg
    refine unifKPredHas_sound T isConst 2 unifRat2 unifRat3 blkB target (r4 + idx * vU2)
      hBc fun t ht ↦ ?_
    rw [unifRat2_p, unifRat2_q, unifRat3_p, unifRat3_q] at ht
    have hmul : (idx + 1) * pU2 ≤ (k + 4) * pU2 := Nat.mul_le_mul_right pU2 (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [← hPrems (c2 + idx * pU2 + t)
      (by rw [aeipNumPrems_eq]; dsimp only [c2, k, N, pU2] at hmul ⊢; omega)]
    refine cmiBit_congr T fun s _ j _ ↦ ?_
    rw [aeipPremBit_c2 D isConst wX wY idx t s j (by omega) ht]
    rw [unifRat2_p, unifRat2_q, unifRat3_p, unifRat3_q]
    subst htg
    rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2) with rfl | rfl | rfl <;>
      dsimp only [blkB, blkUX, blkUY, blkZ, r4, r3, r2, k, N, vU2] <;>
      simp only [Nat.reduceEqDiff, one_ne_zero, ↓reduceIte] <;> rfl
  have hpre : ∀ t < 49, cmiBit T (aeipPreambleBit isConst wX wY t) = 0 := fun t ht ↦ by
    rw [← hPrems t (by rw [aeipNumPrems_eq]; omega)]
    exact (cmiBit_congr T fun s _ j _ ↦ aeipPremBit_lt49 D isConst wX wY t s j ht).symm
  have mkUnif : ∀ (Y Z₁ Z₂ : Blk),
      (∀ t < 6, cmiBit T (triplePredHas Y Z₁ Z₂ t) = 0) → predUnif T.pmf (blkRV T Y) :=
    fun Y Z₁ Z₂ h ↦ by
      have ht := triplePredHas_sound T Y Z₁ Z₂ h
      obtain ⟨_, _, _, hc1, hc2⟩ := lemma_triple ht
      rw [predUnif_def]
      exact ⟨blkRV T Z₁, blkRV T Z₂, le_of_eq hc1.symm, le_of_eq (hc1.trans hc2).symm, ht⟩
  have hX1u : predUnif T.pmf (blkRV T blkX1) := mkUnif blkX1 (2 * xW, xW) (3 * xW, xW) fun t ht ↦ by
    rw [← hpre t (by omega)]
    refine cmiBit_congr T fun s _ j _ ↦ ?_
    have h := aeipPreambleBit_lt24 isConst wX wY 0 t s j (by decide) ht
    simp only [↓reduceIte] at h
    dsimp only [blkX1, xW]; rw [← h, show 6 * 0 + t = t by omega]
  have hX2u : predUnif T.pmf (blkRV T blkX2) := mkUnif blkX2 (4 * xW, xW) (5 * xW, xW) fun t ht ↦ by
    rw [← hpre (6 + t) (by omega)]
    refine cmiBit_congr T fun s _ j _ ↦ ?_
    have h := aeipPreambleBit_lt24 isConst wX wY 1 t s j (by decide) ht
    simp only [one_ne_zero, ↓reduceIte] at h
    dsimp only [blkX2, xW]; rw [← h, show 6 * 1 + t = 6 + t by omega]
  have hY1u : predUnif T.pmf (blkRV T blkY1) :=
    mkUnif blkY1 (r1 + 2 * yW, yW) (r1 + 3 * yW, yW) fun t ht ↦ by
      rw [← hpre (12 + t) (by omega)]
      refine cmiBit_congr T fun s _ j _ ↦ ?_
      have h := aeipPreambleBit_lt24 isConst wX wY 2 t s j (by decide) ht
      simp only [Nat.reduceEqDiff, ↓reduceIte] at h
      dsimp only [blkY1, r1, xW, yW]; rw [← h, show 6 * 2 + t = 12 + t by omega]
  have hY2u : predUnif T.pmf (blkRV T blkY2) :=
    mkUnif blkY2 (r1 + 4 * yW, yW) (r1 + 5 * yW, yW) fun t ht ↦ by
      rw [← hpre (18 + t) (by omega)]
      refine cmiBit_congr T fun s _ j _ ↦ ?_
      have h := aeipPreambleBit_lt24 isConst wX wY 3 t s j (by decide) ht
      simp only [Nat.reduceEqDiff, ↓reduceIte] at h
      dsimp only [blkY2, r1, xW, yW]; rw [← h, show 6 * 3 + t = 18 + t by omega]
  have hCyX : predCycs T.pmf (blkRV T blkB) (blkRV T blkX1) (blkRV T blkX2) := by
    rw [predCycs_def]
    refine ⟨blkRV T blkUX, hcUX, hX1u, hX2u, hUnifK_slot 0 (by decide) blkUX rfl,
      ?_, ?_, ?_, ?_, ?_⟩
    · exact blk_mi_of_cmiBit T blkX1 blkUX _ (fun s _ j _ ↦ by
        rw [aeipPreambleBit_t24_36 _ _ _ 24 s j (by omega) (by omega)]; rfl) (hpre 24 (by decide))
    · exact blk_mi_of_cmiBit T blkX2 blkUX _ (fun s _ j _ ↦ by
        rw [aeipPreambleBit_t24_36 _ _ _ 25 s j (by omega) (by omega)]
        simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl) (hpre 25 (by decide))
    · exact blk_ce_of_cmiBit T blkX1 blkX2 blkUX _ (fun s _ j _ ↦ by
        rw [aeipPreambleBit_t24_36 _ _ _ 26 s j (by omega) (by omega)]
        simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl) (hpre 26 (by decide))
    · exact blk_ce_of_cmiBit T blkX2 blkX1 blkUX _ (fun s _ j _ ↦ by
        rw [aeipPreambleBit_t24_36 _ _ _ 27 s j (by omega) (by omega)]
        simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl) (hpre 27 (by decide))
    · exact blk_ce_of_cmiBit T blkUX blkX1 blkX2 _ (fun s _ j _ ↦ by
        rw [aeipPreambleBit_t24_36 _ _ _ 28 s j (by omega) (by omega)]
        simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl) (hpre 28 (by decide))
  have hCyY : predCycs T.pmf (blkRV T blkB) (blkRV T blkY1) (blkRV T blkY2) := by
    rw [predCycs_def]
    refine ⟨blkRV T blkUY, hcUY, hY1u, hY2u, hUnifK_slot 1 (by decide) blkUY rfl,
      ?_, ?_, ?_, ?_, ?_⟩
    · exact blk_mi_of_cmiBit T blkY1 blkUY _ (fun s _ j _ ↦ by
        rw [aeipPreambleBit_t24_36 _ _ _ 29 s j (by omega) (by omega)]
        simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl) (hpre 29 (by decide))
    · exact blk_mi_of_cmiBit T blkY2 blkUY _ (fun s _ j _ ↦ by
        rw [aeipPreambleBit_t24_36 _ _ _ 30 s j (by omega) (by omega)]
        simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl) (hpre 30 (by decide))
    · exact blk_ce_of_cmiBit T blkY1 blkY2 blkUY _ (fun s _ j _ ↦ by
        rw [aeipPreambleBit_t24_36 _ _ _ 31 s j (by omega) (by omega)]
        simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl) (hpre 31 (by decide))
    · exact blk_ce_of_cmiBit T blkY2 blkY1 blkUY _ (fun s _ j _ ↦ by
        rw [aeipPreambleBit_t24_36 _ _ _ 32 s j (by omega) (by omega)]
        simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl) (hpre 32 (by decide))
    · exact blk_ce_of_cmiBit T blkUY blkY1 blkY2 _ (fun s _ j _ ↦ by
        rw [aeipPreambleBit_t24_36 _ _ _ 33 s j (by omega) (by omega)]
        simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl) (hpre 33 (by decide))
  have hmi1 : mutualInfoBits T.pmf
      (fun ω ↦ ((blkRV T blkX1 ω, blkRV T blkX2 ω), (blkRV T blkY1 ω, blkRV T blkY2 ω)))
      (blkRV T blkZ) = 0 := by
    rw [mutualInfoBits_def, ← hpre 34 (by decide), cmiBit_eq]
    refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
    · have hb : boolSet nv (aeipPreambleBit isConst wX wY 34 0) =
          boolSet nv (fun j ↦ blkMem blkX1 j || blkMem blkX2 j ||
            blkMem blkY1 j || blkMem blkY2 j) := boolSet_eq_of_forall fun j _ ↦ by
        rw [aeipPreambleBit_t24_36 _ _ _ 34 0 j (by omega) (by omega)]
        simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl
      rw [hb, proj_union4_eq_iff]
      simp only [Prod.mk.injEq, blkRV_eq_iff]; tauto
    · have hb : boolSet nv (aeipPreambleBit isConst wX wY 34 1) = boolSet nv (blkMem blkZ) :=
        boolSet_eq_of_forall fun j _ ↦ by
          rw [aeipPreambleBit_t24_36 _ _ _ 34 1 j (by omega) (by omega)]
          simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl
      rw [hb, ← blkRV_eq_iff]
    · have he : boolSet nv (aeipPreambleBit isConst wX wY 34 2) = ∅ := by
        rw [← boolSet_false nv]; exact boolSet_eq_of_forall fun j _ ↦ by
          rw [aeipPreambleBit_t24_36 _ _ _ 34 2 j (by omega) (by omega)]
          simp only [Nat.reduceEqDiff, ↓reduceIte]
      rw [he]; exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have hmi2 : mutualInfoBits T.pmf
      (fun ω ↦ ((blkRV T blkX1 ω, blkRV T blkX2 ω), blkRV T blkZ ω))
      (fun ω ↦ (blkRV T blkY1 ω, blkRV T blkY2 ω)) = 0 := by
    rw [mutualInfoBits_def, ← hpre 35 (by decide), cmiBit_eq]
    refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
    · have hb : boolSet nv (aeipPreambleBit isConst wX wY 35 0) =
          boolSet nv (fun j ↦ blkMem blkX1 j || blkMem blkX2 j || blkMem blkZ j) :=
        boolSet_eq_of_forall fun j _ ↦ by
          rw [aeipPreambleBit_t24_36 _ _ _ 35 0 j (by omega) (by omega)]
          simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl
      rw [hb, proj_union3_eq_iff]
      simp only [Prod.mk.injEq, blkRV_eq_iff]; tauto
    · have hb : boolSet nv (aeipPreambleBit isConst wX wY 35 1) =
          boolSet nv (fun j ↦ blkMem blkY1 j || blkMem blkY2 j) :=
        boolSet_eq_of_forall fun j _ ↦ by
          rw [aeipPreambleBit_t24_36 _ _ _ 35 1 j (by omega) (by omega)]
          simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl
      rw [hb, proj_union_eq_iff]
      simp only [Prod.mk.injEq, blkRV_eq_iff]
    · have he : boolSet nv (aeipPreambleBit isConst wX wY 35 2) = ∅ := by
        rw [← boolSet_false nv]; exact boolSet_eq_of_forall fun j _ ↦ by
          rw [aeipPreambleBit_t24_36 _ _ _ 35 2 j (by omega) (by omega)]
          simp only [Nat.reduceEqDiff, ↓reduceIte]
      rw [he]; exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have hmi3 : mutualInfoBits T.pmf
      (fun ω ↦ ((blkRV T blkY1 ω, blkRV T blkY2 ω), blkRV T blkZ ω))
      (fun ω ↦ (blkRV T blkX1 ω, blkRV T blkX2 ω)) = 0 := by
    rw [mutualInfoBits_def, ← hpre 36 (by decide), cmiBit_eq]
    refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
    · have hb : boolSet nv (aeipPreambleBit isConst wX wY 36 0) =
          boolSet nv (fun j ↦ blkMem blkY1 j || blkMem blkY2 j || blkMem blkZ j) :=
        boolSet_eq_of_forall fun j _ ↦ by
          rw [aeipPreambleBit_t24_36 _ _ _ 36 0 j (by omega) (by omega)]
          simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl
      rw [hb, proj_union3_eq_iff]
      simp only [Prod.mk.injEq, blkRV_eq_iff]; tauto
    · have hb : boolSet nv (aeipPreambleBit isConst wX wY 36 1) =
          boolSet nv (fun j ↦ blkMem blkX1 j || blkMem blkX2 j) :=
        boolSet_eq_of_forall fun j _ ↦ by
          rw [aeipPreambleBit_t24_36 _ _ _ 36 1 j (by omega) (by omega)]
          simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl
      rw [hb, proj_union_eq_iff]
      simp only [Prod.mk.injEq, blkRV_eq_iff]
    · have he : boolSet nv (aeipPreambleBit isConst wX wY 36 2) = ∅ := by
        rw [← boolSet_false nv]; exact boolSet_eq_of_forall fun j _ ↦ by
          rw [aeipPreambleBit_t24_36 _ _ _ 36 2 j (by omega) (by omega)]
          simp only [Nat.reduceEqDiff, ↓reduceIte]
      rw [he]; exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  rw [predTori'_def]
  exact ⟨hCyX, hCyY, hUnifK_slot 2 (by decide) blkZ rfl, hmi1, hmi2, hmi3⟩

/-- Extracts `predSw` on `(B, aeipW, aeipV, aeipVb, F)` from premises of `compileAEIP`. -/
lemma extract_predSw {nv : ℕ} (T : JointDiscreteTuple nv) (D : TilingSystem)
    (isConst : Bool) (wX wY : ℕ)
    (hreg4 : aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1) ≤ nv)
    (hBc : supportCardRV T.pmf (aeipB T isConst wX wY) = 2)
    (hcG : supportCardRV T.pmf (aeipG T isConst wX wY) ≤ 2)
    (hPrems : ∀ t < aeipNumPrems D.numTiles, cmiBit T (aeipPremBit D isConst wX wY t) = 0) :
    predSw T.pmf (aeipB T isConst wX wY) (aeipW T D.numTiles isConst wX wY)
      (aeipV T D.numTiles isConst wX wY) (aeipVb T D.numTiles isConst wX wY)
      (aeipF T isConst wX wY) := by
  rw [aeipB_eq] at hBc
  let N := D.numTiles; let k := 4 * N
  let r2 := aeipR2 isConst wX wY; let r3 := aeipR3 isConst wX wY
  let r4 := r3 + 3 * (k + 1); let vU2 := unifKVars isConst 2 1 2 3 2
  let r5 := r4 + (k + 4) * vU2; let vFl := flipVars isConst
  let pU2 := unifKPrems 1 2 3 2; let pFl := flipPrems
  let c0 := 54; let c1 := c0 + 2 * (k + 1); let c2 := c1 + 2 * k * k
  let c3 := c2 + (k + 4) * pU2
  let blkB : Blk := (r2, 1); let blkF : Blk := (r2 + 1, 1); let blkG : Blk := (r2 + 5, 1)
  have hmi_WFG : mutualInfoBits T.pmf (aeipW T N isConst wX wY)
      (fun ω ↦ (aeipF T isConst wX wY ω, aeipG T isConst wX wY ω)) = 0 := by
    rw [aeipF_eq, aeipG_eq, mutualInfoBits_def,
      ← hPrems 49 (by rw [aeipNumPrems_eq]; omega), cmiBit_eq]
    refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
    · have he : boolSet nv (aeipPremBit D isConst wX wY 49 0) =
          boolSet nv (aeipIsW N isConst wX wY) := boolSet_eq_of_forall fun j _ ↦ by
        rw [aeipPremBit_fixed D isConst wX wY 49 0 j (by decide) (by decide)]
        simp only [↓reduceIte]; rfl
      rw [he, W_eq_iff_proj_IsW T isConst wX wY hreg4 ω₁ ω₂]
    · have he : boolSet nv (aeipPremBit D isConst wX wY 49 1) =
          boolSet nv (fun j ↦ blkMem blkF j || blkMem blkG j) :=
        boolSet_eq_of_forall fun j _ ↦ by
          rw [aeipPremBit_fixed D isConst wX wY 49 1 j (by decide) (by decide)]
          simp only [↓reduceIte, one_ne_zero]; rfl
      rw [he, proj_union_eq_iff]
      simp only [Prod.mk.injEq, blkRV_eq_iff]; dsimp only [blkF, blkG, r2]; exact Iff.rfl
    · have he : boolSet nv (aeipPremBit D isConst wX wY 49 2) = ∅ := by
        rw [← boolSet_false nv]; exact boolSet_eq_of_forall fun j _ ↦ by
          rw [aeipPremBit_fixed D isConst wX wY 49 2 j (by decide) (by decide)]
          simp only [↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      rw [he]; exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  rw [predSw_def]
  refine ⟨aeipG T isConst wX wY, hcG, hmi_WFG, fun i ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [aeipB_eq, aeipW_eq]
    refine unifKPredHas_sound T isConst 2 unifRat2 unifRat3 blkB (r3 + 3 * i.1, 1)
      (r4 + (3 + i.1) * vU2) hBc fun t ht ↦ ?_
    rw [unifRat2_p, unifRat2_q, unifRat3_p, unifRat3_q] at ht
    have hmul : (3 + i.1 + 1) * pU2 ≤ (k + 4) * pU2 := Nat.mul_le_mul_right pU2 (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [← hPrems (c2 + (3 + i.1) * pU2 + t)
      (by rw [aeipNumPrems_eq]; dsimp only [c2, c1, c0, k, N, pU2] at hmul ⊢; omega)]
    refine cmiBit_congr T fun s _ j _ ↦ ?_
    rw [aeipPremBit_c2 D isConst wX wY (3 + i.1) t s j (by omega) ht,
      unifRat2_p, unifRat2_q, unifRat3_p, unifRat3_q]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show 3 + i.1 - 3 = i.1 by omega]
    dsimp only [blkB, r4, r3, r2, k, N, vU2]; rfl
  · simp only [aeipV_apply, aeipVb_apply, aeipW_apply, aeipF_apply]
    rw [condEntropyBits_eq_condMutualInfoBits_self,
      ← hPrems (54 + (2 * i.1 + 0)) (by rw [aeipNumPrems_eq]; omega), cmiBit_eq]
    refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
    · have he : boolSet nv (aeipPremBit D isConst wX wY (54 + (2 * i.1 + 0)) 0) =
          boolSet nv (fun j ↦
            blkMem (r3 + 3 * i.1 + 1, 1) j || blkMem (r3 + 3 * i.1 + 2, 1) j) :=
        boolSet_eq_of_forall fun j _ ↦ by
          rw [aeipPremBit_c0 D isConst wX wY i.1 0 0 j i.2 (by decide)]; rfl
      rw [he, proj_union_eq_iff]
      simp only [Prod.mk.injEq, blkRV_eq_iff]; dsimp only [r3]; exact Iff.rfl
    · have he : boolSet nv (aeipPremBit D isConst wX wY (54 + (2 * i.1 + 0)) 1) =
          boolSet nv (fun j ↦
            blkMem (r3 + 3 * i.1 + 1, 1) j || blkMem (r3 + 3 * i.1 + 2, 1) j) :=
        boolSet_eq_of_forall fun j _ ↦ by
          rw [aeipPremBit_c0 D isConst wX wY i.1 0 1 j i.2 (by decide)]; rfl
      rw [he, proj_union_eq_iff]
      simp only [Prod.mk.injEq, blkRV_eq_iff]; dsimp only [r3]; exact Iff.rfl
    · have he : boolSet nv (aeipPremBit D isConst wX wY (54 + (2 * i.1 + 0)) 2) =
          boolSet nv (fun j ↦ blkMem (r3 + 3 * i.1, 1) j || blkMem blkF j) :=
        boolSet_eq_of_forall fun j _ ↦ by
          rw [aeipPremBit_c0 D isConst wX wY i.1 0 2 j i.2 (by decide)]; rfl
      rw [he, proj_union_eq_iff]
      simp only [Prod.mk.injEq, blkRV_eq_iff]; dsimp only [r3, r2, blkF]; exact Iff.rfl
  · simp only [aeipV_apply, aeipVb_apply, aeipW_apply]
    rw [← hPrems (54 + (2 * i.1 + 1)) (by rw [aeipNumPrems_eq]; omega), cmiBit_eq]
    refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
    · have he : boolSet nv (aeipPremBit D isConst wX wY (54 + (2 * i.1 + 1)) 0) =
          boolSet nv (blkMem (r3 + 3 * i.1 + 1, 1)) := boolSet_eq_of_forall fun j _ ↦ by
        rw [aeipPremBit_c0 D isConst wX wY i.1 1 0 j i.2 (by decide)]; rfl
      rw [he, ← blkRV_eq_iff]
    · have he : boolSet nv (aeipPremBit D isConst wX wY (54 + (2 * i.1 + 1)) 1) =
          boolSet nv (blkMem (r3 + 3 * i.1 + 2, 1)) := boolSet_eq_of_forall fun j _ ↦ by
        rw [aeipPremBit_c0 D isConst wX wY i.1 1 1 j i.2 (by decide)]; rfl
      rw [he, ← blkRV_eq_iff]
    · have he : boolSet nv (aeipPremBit D isConst wX wY (54 + (2 * i.1 + 1)) 2) =
          boolSet nv (blkMem (r3 + 3 * i.1, 1)) := boolSet_eq_of_forall fun j _ ↦ by
        rw [aeipPremBit_c0 D isConst wX wY i.1 1 2 j i.2 (by decide)]; rfl
      rw [he, ← blkRV_eq_iff]
  · rw [aeipB_eq, aeipF_eq, aeipG_eq, aeipV_eq]
    refine flipPredHas_sound T isConst blkB blkF blkG (r3 + 3 * i.1 + 1, 1)
      (r5 + (2 * i.1) * vFl) hBc fun t ht ↦ ?_
    have hmul : (2 * i.1 + 1) * pFl ≤ 2 * (k + 1) * pFl := Nat.mul_le_mul_right pFl (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [← hPrems (c3 + (2 * i.1) * pFl + t)
      (by rw [aeipNumPrems_eq]; dsimp only [c3, c2, c1, c0, k, N, pU2, pFl] at hmul ⊢; omega)]
    refine cmiBit_congr T fun s _ j _ ↦ ?_
    rw [aeipPremBit_c3 D isConst wX wY (2 * i.1) t s j (by omega) ht]
    rw [show (2 * i.1) % 2 = 0 by omega, show (2 * i.1) / 2 = i.1 by omega, ite_eq_left rfl]; rfl
  · rw [aeipB_eq, aeipF_eq, aeipG_eq, aeipVb_eq]
    refine flipPredHas_sound T isConst blkB blkF blkG (r3 + 3 * i.1 + 2, 1)
      (r5 + (2 * i.1 + 1) * vFl) hBc fun t ht ↦ ?_
    have hmul : ((2 * i.1 + 1) + 1) * pFl ≤ 2 * (k + 1) * pFl :=
      Nat.mul_le_mul_right pFl (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [← hPrems (c3 + (2 * i.1 + 1) * pFl + t)
      (by rw [aeipNumPrems_eq]; dsimp only [c3, c2, c1, c0, k, N, pU2, pFl] at hmul ⊢; omega)]
    refine cmiBit_congr T fun s _ j _ ↦ ?_
    rw [aeipPremBit_c3 D isConst wX wY (2 * i.1 + 1) t s j (by omega) ht]
    rw [show (2 * i.1 + 1) % 2 = 1 by omega, show (2 * i.1 + 1) / 2 = i.1 by omega,
      ite_eq_right (by omega)]; rfl

/-- Extracts `predCold` on `(B, (X₁, X₂, Y₁, Y₂, Z), aeipW, aeipV, aeipVb, F)` from
`compileAEIP` premises. -/
lemma extract_predCold {nv : ℕ} (T : JointDiscreteTuple nv) (D : TilingSystem)
    (isConst : Bool) (wX wY : ℕ)
    (hreg4 : aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1) ≤ nv)
    (hBc : supportCardRV T.pmf (aeipB T isConst wX wY) = 2)
    (hcG : supportCardRV T.pmf (aeipG T isConst wX wY) ≤ 2)
    (hPrems : ∀ t < aeipNumPrems D.numTiles, cmiBit T (aeipPremBit D isConst wX wY t) = 0) :
    predCold T.pmf (aeipB T isConst wX wY)
      (fun ω ↦ (aeipX1 T isConst wX ω, aeipX2 T isConst wX ω,
        aeipY1 T isConst wX wY ω, aeipY2 T isConst wX wY ω, aeipZ T isConst wX wY ω))
      (aeipW T D.numTiles isConst wX wY) (aeipV T D.numTiles isConst wX wY)
      (aeipVb T D.numTiles isConst wX wY) (aeipF T isConst wX wY) := by
  let N := D.numTiles; let k := 4 * N
  let r2 := aeipR2 isConst wX wY; let c1 := 54 + 2 * (k + 1)
  let blkF : Blk := (r2 + 1, 1)
  have hSw := extract_predSw T D isConst wX wY hreg4 hBc hcG hPrems
  have hCol' : predCol' T.pmf (aeipB T isConst wX wY) (aeipW T N isConst wX wY)
      (aeipV T N isConst wX wY) (aeipVb T N isConst wX wY) (aeipF T isConst wX wY) := by
    rw [predCol'_def]
    refine ⟨hSw, fun i j hij ↦ ?_, fun i j hij ↦ ?_, ?_, ?_⟩
    · have hij' : i.1 * k + j.1 < k * k := by
        have h1 : i.1 * k + j.1 < (i.1 + 1) * k := by rw [Nat.add_mul, Nat.one_mul]; omega
        exact h1.trans_le (Nat.mul_le_mul_right k i.2)
      have hk2 : 2 * k * k = k * k + k * k := by ring
      rw [← hPrems (c1 + (i.1 * k + j.1))
          (by rw [aeipNumPrems_eq]; dsimp only [c1, k, N] at hij' hk2 ⊢; omega),
        condEntropyBits_eq_condMutualInfoBits_self, cmiBit_eq, aeipF_eq]
      refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
      · have hb : boolSet nv (aeipPremBit D isConst wX wY (c1 + (i.1 * k + j.1)) 0) =
            boolSet nv (blkMem blkF) := boolSet_eq_of_forall fun a _ ↦ by
          have hc := aeipPremBit_c1 D isConst wX wY false i j hij 0 a
          simp only [Bool.false_eq_true, ↓reduceIte] at hc
          dsimp only [c1, k, N]; rw [hc]; rfl
        rw [hb, ← blkRV_eq_iff]
      · have hb : boolSet nv (aeipPremBit D isConst wX wY (c1 + (i.1 * k + j.1)) 1) =
            boolSet nv (blkMem blkF) := boolSet_eq_of_forall fun a _ ↦ by
          have hc := aeipPremBit_c1 D isConst wX wY false i j hij 1 a
          simp only [Bool.false_eq_true, ↓reduceIte] at hc
          dsimp only [c1, k, N]; rw [hc]; rfl
        rw [hb, ← blkRV_eq_iff]
      · have he : boolSet nv (aeipPremBit D isConst wX wY (c1 + (i.1 * k + j.1)) 2) =
            boolSet nv (fun a ↦
              aeipVFilter N isConst wX wY (fun x ↦ decide (x = i.1 ∨ x = j.1)) a ||
              aeipVbFilter N isConst wX wY (fun x ↦ decide (x = k)) a ||
              aeipIsW N isConst wX wY a) := boolSet_eq_of_forall fun a _ ↦ by
          have hc := aeipPremBit_c1 D isConst wX wY false i j hij 2 a
          simp only [Bool.false_eq_true, ↓reduceIte] at hc
          dsimp only [c1, k, N]; rw [hc]; rfl
        rw [he, proj_union3_eq_iff,
          maskRV_eq_iff_proj_VFilter T isConst wX wY hreg4 {i.castSucc, j.castSucc}
            (fun x ↦ decide (x = i.1 ∨ x = j.1)) (fun x ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq, Fin.ext_iff,
                Fin.val_castSucc]),
          maskRV_eq_iff_proj_VbFilter T isConst wX wY hreg4 {Fin.last k}
            (fun x ↦ decide (x = k)) (fun x ↦ by simp [Fin.ext_iff]),
          W_eq_iff_proj_IsW T isConst wX wY hreg4]
        dsimp only [k, N]; simp only [Prod.mk.injEq]
    · have hij' : i.1 * k + j.1 < k * k := by
        have h1 : i.1 * k + j.1 < (i.1 + 1) * k := by rw [Nat.add_mul, Nat.one_mul]; omega
        exact h1.trans_le (Nat.mul_le_mul_right k i.2)
      have hk2 : 2 * k * k = k * k + k * k := by ring
      rw [← hPrems (c1 + (k * k + (i.1 * k + j.1)))
          (by rw [aeipNumPrems_eq]; dsimp only [c1, k, N] at hij' hk2 ⊢; omega),
        condEntropyBits_eq_condMutualInfoBits_self, cmiBit_eq, aeipF_eq]
      refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
      · have hb : boolSet nv (aeipPremBit D isConst wX wY (c1 + (k * k + (i.1 * k + j.1))) 0) =
            boolSet nv (blkMem blkF) := boolSet_eq_of_forall fun a _ ↦ by
          have hc := aeipPremBit_c1 D isConst wX wY true i j hij 0 a
          simp only [↓reduceIte] at hc
          dsimp only [c1, k, N]; rw [hc]; rfl
        rw [hb, ← blkRV_eq_iff]
      · have hb : boolSet nv (aeipPremBit D isConst wX wY (c1 + (k * k + (i.1 * k + j.1))) 1) =
            boolSet nv (blkMem blkF) := boolSet_eq_of_forall fun a _ ↦ by
          have hc := aeipPremBit_c1 D isConst wX wY true i j hij 1 a
          simp only [↓reduceIte] at hc
          dsimp only [c1, k, N]; rw [hc]; rfl
        rw [hb, ← blkRV_eq_iff]
      · have he : boolSet nv (aeipPremBit D isConst wX wY (c1 + (k * k + (i.1 * k + j.1))) 2) =
            boolSet nv (fun a ↦
              aeipVFilter N isConst wX wY (fun x ↦ decide (x = k)) a ||
              aeipVbFilter N isConst wX wY (fun x ↦ decide (x = i.1 ∨ x = j.1)) a ||
              aeipIsW N isConst wX wY a) := boolSet_eq_of_forall fun a _ ↦ by
          have hc := aeipPremBit_c1 D isConst wX wY true i j hij 2 a
          simp only [↓reduceIte] at hc
          dsimp only [c1, k, N]; rw [hc]; rfl
        rw [he, proj_union3_eq_iff,
          maskRV_eq_iff_proj_VFilter T isConst wX wY hreg4 {Fin.last k}
            (fun x ↦ decide (x = k)) (fun x ↦ by simp [Fin.ext_iff]),
          maskRV_eq_iff_proj_VbFilter T isConst wX wY hreg4 {i.castSucc, j.castSucc}
            (fun x ↦ decide (x = i.1 ∨ x = j.1)) (fun x ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq, Fin.ext_iff,
                Fin.val_castSucc]),
          W_eq_iff_proj_IsW T isConst wX wY hreg4]
        dsimp only [k, N]; simp only [Prod.mk.injEq]
    · rw [← hPrems 52 (by rw [aeipNumPrems_eq]; omega),
        condEntropyBits_eq_condMutualInfoBits_self, cmiBit_eq, aeipF_eq]
      refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
      · have hb : boolSet nv (aeipPremBit D isConst wX wY 52 0) = boolSet nv (blkMem blkF) :=
          boolSet_eq_of_forall fun a _ ↦ by
            rw [aeipPremBit_fixed D isConst wX wY 52 0 a (by decide) (by decide)]
            simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl
        rw [hb, ← blkRV_eq_iff]
      · have hb : boolSet nv (aeipPremBit D isConst wX wY 52 1) = boolSet nv (blkMem blkF) :=
          boolSet_eq_of_forall fun a _ ↦ by
            rw [aeipPremBit_fixed D isConst wX wY 52 1 a (by decide) (by decide)]
            simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl
        rw [hb, ← blkRV_eq_iff]
      · have he : boolSet nv (aeipPremBit D isConst wX wY 52 2) =
            boolSet nv (fun a ↦
              aeipVFilter N isConst wX wY (fun _ ↦ true) a || aeipIsW N isConst wX wY a) :=
          boolSet_eq_of_forall fun a _ ↦ by
            rw [aeipPremBit_fixed D isConst wX wY 52 2 a (by decide) (by decide)]
            simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl
        rw [he, proj_union_eq_iff,
          maskRV_eq_iff_proj_VFilter T isConst wX wY hreg4 Finset.univ
            (fun _ ↦ true) (fun _ ↦ by simp),
          W_eq_iff_proj_IsW T isConst wX wY hreg4]
        dsimp only [N]; simp only [Prod.mk.injEq]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, funext fun _ ↦ by simp, h2⟩⟩
    · rw [← hPrems 53 (by rw [aeipNumPrems_eq]; omega),
        condEntropyBits_eq_condMutualInfoBits_self, cmiBit_eq, aeipF_eq]
      refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
      · have hb : boolSet nv (aeipPremBit D isConst wX wY 53 0) = boolSet nv (blkMem blkF) :=
          boolSet_eq_of_forall fun a _ ↦ by
            rw [aeipPremBit_fixed D isConst wX wY 53 0 a (by decide) (by decide)]
            simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl
        rw [hb, ← blkRV_eq_iff]
      · have hb : boolSet nv (aeipPremBit D isConst wX wY 53 1) = boolSet nv (blkMem blkF) :=
          boolSet_eq_of_forall fun a _ ↦ by
            rw [aeipPremBit_fixed D isConst wX wY 53 1 a (by decide) (by decide)]
            simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl
        rw [hb, ← blkRV_eq_iff]
      · have he : boolSet nv (aeipPremBit D isConst wX wY 53 2) =
            boolSet nv (fun a ↦
              aeipVbFilter N isConst wX wY (fun _ ↦ true) a || aeipIsW N isConst wX wY a) :=
          boolSet_eq_of_forall fun a _ ↦ by
            rw [aeipPremBit_fixed D isConst wX wY 53 2 a (by decide) (by decide)]
            simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl
        rw [he, proj_union_eq_iff,
          maskRV_eq_iff_proj_VbFilter T isConst wX wY hreg4 Finset.univ
            (fun _ ↦ true) (fun _ ↦ by simp),
          W_eq_iff_proj_IsW T isConst wX wY hreg4]
        dsimp only [N]; simp only [Prod.mk.injEq]
        exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨funext fun _ ↦ by simp, h1, h2⟩⟩
  have hWT : condEntropyBits T.pmf (aeipW T N isConst wX wY)
      (fun ω ↦ (aeipX1 T isConst wX ω, aeipX2 T isConst wX ω,
        aeipY1 T isConst wX wY ω, aeipY2 T isConst wX wY ω, aeipZ T isConst wX wY ω)) = 0 := by
    rw [← hPrems 50 (by rw [aeipNumPrems_eq]; omega),
      condEntropyBits_eq_condMutualInfoBits_self, cmiBit_eq]
    refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
    · have he : boolSet nv (aeipPremBit D isConst wX wY 50 0) =
          boolSet nv (aeipIsW N isConst wX wY) := boolSet_eq_of_forall fun j _ ↦ by
        rw [aeipPremBit_fixed D isConst wX wY 50 0 j (by decide) (by decide)]
        simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl
      rw [he, W_eq_iff_proj_IsW T isConst wX wY hreg4 ω₁ ω₂]
    · have he : boolSet nv (aeipPremBit D isConst wX wY 50 1) =
          boolSet nv (aeipIsW N isConst wX wY) := boolSet_eq_of_forall fun j _ ↦ by
        rw [aeipPremBit_fixed D isConst wX wY 50 1 j (by decide) (by decide)]
        simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl
      rw [he, W_eq_iff_proj_IsW T isConst wX wY hreg4 ω₁ ω₂]
    · have he : boolSet nv (aeipPremBit D isConst wX wY 50 2) =
          boolSet nv (aeipEHas isConst wX wY true true true true true) :=
        boolSet_eq_of_forall fun j _ ↦ by
          rw [aeipPremBit_fixed D isConst wX wY 50 2 j (by decide) (by decide)]
          simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [ite_eq_right (by decide)]
      rw [he, proj_aeipEHas_11111]
  have hCMI : condMutualInfoBits T.pmf
      (fun ω ↦ (aeipV T N isConst wX wY ω, aeipVb T N isConst wX wY ω,
        aeipF T isConst wX wY ω))
      (fun ω ↦ (aeipX1 T isConst wX ω, aeipX2 T isConst wX ω,
        aeipY1 T isConst wX wY ω, aeipY2 T isConst wX wY ω, aeipZ T isConst wX wY ω))
      (aeipW T N isConst wX wY) = 0 := by
    rw [← hPrems 51 (by rw [aeipNumPrems_eq]; omega), cmiBit_eq]
    refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
    · have he : boolSet nv (aeipPremBit D isConst wX wY 51 0) =
          boolSet nv (aeipIsVVbF N isConst wX wY) := boolSet_eq_of_forall fun j _ ↦ by
        rw [aeipPremBit_fixed D isConst wX wY 51 0 j (by decide) (by decide)]
        simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl
      rw [he, VVbF_eq_iff_proj_IsVVbF T isConst wX wY hreg4 ω₁ ω₂]
    · have he : boolSet nv (aeipPremBit D isConst wX wY 51 1) =
          boolSet nv (aeipEHas isConst wX wY true true true true true) :=
        boolSet_eq_of_forall fun j _ ↦ by
          rw [aeipPremBit_fixed D isConst wX wY 51 1 j (by decide) (by decide)]
          simp only [Nat.reduceEqDiff, ↓reduceIte]
      rw [he, proj_aeipEHas_11111]
    · have he : boolSet nv (aeipPremBit D isConst wX wY 51 2) =
          boolSet nv (aeipIsW N isConst wX wY) := boolSet_eq_of_forall fun j _ ↦ by
        rw [aeipPremBit_fixed D isConst wX wY 51 2 j (by decide) (by decide)]
        simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl
      rw [he, W_eq_iff_proj_IsW T isConst wX wY hreg4 ω₁ ω₂]
  rw [predCold_def]
  exact ⟨hCol', hWT, hCMI⟩

end SoundTori

end Papers.arxiv_2408_02550
