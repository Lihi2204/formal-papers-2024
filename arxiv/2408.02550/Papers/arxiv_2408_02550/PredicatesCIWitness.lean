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

public import Papers.arxiv_2408_02550.PredicatesCISound
public import Papers.arxiv_2408_02550.PredicatesCIWitnessClause

import Mathlib.Tactic.Ring

import all Papers.arxiv_2408_02550.Defs
import all Papers.arxiv_2408_02550.PredicatesBasic
import all Papers.arxiv_2408_02550.PredicatesOtori
import all Papers.arxiv_2408_02550.PredicatesTorusDefs
import all Papers.arxiv_2408_02550.PredicatesCISlots

/-!
# Witness Completeness for `compileAEIP` (`Section 4.7` & `Section 5`)

Proves the completeness ("if") direction `compileAEIP_complete` and the full bidirectional
characterization `compileAEIP_iff`: whenever a tiling system `D` admits a periodic `K × L` tiling
(`2 ≤ K ≤ ...`, `2 ≤ L ≤ ...`) containing `targetTile`, the compiled `BoundedCIInst` fails
(`¬ (compileAEIP D targetTile m n isConst wX wY).Holds`).

## Main declarations

- `compileAEIP_complete`: constructive counterexample tuple refuting `compileAEIP.Holds`.
- `compileAEIP_iff`: full semantic equivalence for `compileAEIP`.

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

section MainWitness

private lemma realizes_constWidth_one {nv : ℕ} {Ω₀ α : Type*} [Fintype Ω₀]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀) (isConst : Bool)
    (X : Ω₀ → α) (hb : supportCardRV p₀ X ≤ 2) (off : ℕ) (hoff : off + 1 ≤ nv)
    (hm : MatchesBlock T e off (constWidth isConst 2)
      (slotOfRV p₀ isConst 2 X hb (by decide))) :
    Realizes T e p₀ (off, 1) X := by
  have hw2 : constWidth isConst 2 = 1 := by cases isConst <;> decide
  have hr := realizes_constWidth T e p₀ isConst 2 X hb (by decide) off (by rw [hw2]; exact hoff) hm
  intro ω₁ ω₂ h1 h2
  have h := hr ω₁ ω₂ h1 h2
  rw [hw2] at h
  exact h

private lemma compileAEIP_premise_sat
    {nv : ℕ} {Ω₀ α₁ α₂ γ₁ γ₂ αZ αB αW αV αVb αF αUX αUY αG : Type}
    [Fintype Ω₀] [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ]
    [Fintype αB] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF]
    [Fintype αUX] [Fintype αUY] [Fintype αG]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (wX wY bX bY : ℕ)
    (hbX : 0 < bX) (hbY : 0 < bY) (hwX : aeipXW isConst wX = constWidth isConst bX)
    (hwY : aeipYW isConst wY = constWidth isConst bY)
    (D : TilingSystem) (hN0 : 0 < D.numTiles)
    (B₀ : Ω₀ → αB) (X₁₀ : Ω₀ → α₁) (X₂₀ : Ω₀ → α₂) (Y₁₀ : Ω₀ → γ₁)
    (Y₂₀ : Ω₀ → γ₂) (Z₀ : Ω₀ → αZ) (F₀ : Ω₀ → αF) (W₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αW)
    (V₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αV) (Vb₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αVb)
    (UX₀ : Ω₀ → αUX) (UY₀ : Ω₀ → αUY) (G₀ : Ω₀ → αG)
    (hBc : supportCardRV p₀ B₀ = 2)
    (hX1b : supportCardRV p₀ X₁₀ ≤ bX) (hX2b : supportCardRV p₀ X₂₀ ≤ bX)
    (hY1b : supportCardRV p₀ Y₁₀ ≤ bY) (hY2b : supportCardRV p₀ Y₂₀ ≤ bY)
    (hFc : supportCardRV p₀ F₀ ≤ 2)
    (hBody : predTtori'Body D p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀)
    (hFB : predUnifEq p₀ F₀ B₀)
    (hUXsp : supportCardRV p₀ UX₀ ≤ 2 ∧ predUnif p₀ X₁₀ ∧ predUnif p₀ X₂₀ ∧
      predUnifK p₀ B₀ 2 unifRat2 unifRat3 UX₀ ∧
      mutualInfoBits p₀ X₁₀ UX₀ = 0 ∧ mutualInfoBits p₀ X₂₀ UX₀ = 0 ∧
      condEntropyBits p₀ X₁₀ (fun ω ↦ (X₂₀ ω, UX₀ ω)) = 0 ∧
      condEntropyBits p₀ X₂₀ (fun ω ↦ (X₁₀ ω, UX₀ ω)) = 0 ∧
      condEntropyBits p₀ UX₀ (fun ω ↦ (X₁₀ ω, X₂₀ ω)) = 0)
    (hUYsp : supportCardRV p₀ UY₀ ≤ 2 ∧ predUnif p₀ Y₁₀ ∧ predUnif p₀ Y₂₀ ∧
      predUnifK p₀ B₀ 2 unifRat2 unifRat3 UY₀ ∧
      mutualInfoBits p₀ Y₁₀ UY₀ = 0 ∧ mutualInfoBits p₀ Y₂₀ UY₀ = 0 ∧
      condEntropyBits p₀ Y₁₀ (fun ω ↦ (Y₂₀ ω, UY₀ ω)) = 0 ∧
      condEntropyBits p₀ Y₂₀ (fun ω ↦ (Y₁₀ ω, UY₀ ω)) = 0 ∧
      condEntropyBits p₀ UY₀ (fun ω ↦ (Y₁₀ ω, Y₂₀ ω)) = 0)
    (hGsp : supportCardRV p₀ G₀ ≤ 2 ∧
      mutualInfoBits p₀ W₀ (fun ω ↦ (F₀ ω, G₀ ω)) = 0 ∧
      ∀ i : Fin (4 * D.numTiles + 1),
        predUnifK p₀ B₀ 2 unifRat2 unifRat3 (fun ω ↦ W₀ ω i) ∧
        condEntropyBits p₀ (fun ω ↦ (V₀ ω i, Vb₀ ω i)) (fun ω ↦ (W₀ ω i, F₀ ω)) = 0 ∧
        condMutualInfoBits p₀ (fun ω ↦ V₀ ω i) (fun ω ↦ Vb₀ ω i) (fun ω ↦ W₀ ω i) = 0 ∧
        predFlip p₀ B₀ F₀ G₀ (fun ω ↦ V₀ ω i) ∧
        predFlip p₀ B₀ F₀ G₀ (fun ω ↦ Vb₀ ω i))
    (hRX1 : Realizes T e p₀ (0, aeipXW isConst wX) X₁₀)
    (hRX2 : Realizes T e p₀ (aeipXW isConst wX, aeipXW isConst wX) X₂₀)
    (hRY1 : Realizes T e p₀ (aeipR1 isConst wX, aeipYW isConst wY) Y₁₀)
    (hRY2 : Realizes T e p₀ (aeipR1 isConst wX + aeipYW isConst wY, aeipYW isConst wY) Y₂₀)
    (hRB : Realizes T e p₀ (aeipR2 isConst wX wY, 1) B₀)
    (hRF : Realizes T e p₀ (aeipR2 isConst wX wY + 1, 1) F₀)
    (hRZ : Realizes T e p₀ (aeipR2 isConst wX wY + 2, 1) Z₀)
    (hRUX : Realizes T e p₀ (aeipR2 isConst wX wY + 3, 1) UX₀)
    (hRUY : Realizes T e p₀ (aeipR2 isConst wX wY + 4, 1) UY₀)
    (hRG : Realizes T e p₀ (aeipR2 isConst wX wY + 5, 1) G₀)
    (hRW : ∀ i : Fin (4 * D.numTiles + 1),
      Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1, 1) (fun ω ↦ W₀ ω i))
    (hRV : ∀ i : Fin (4 * D.numTiles + 1),
      Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 1, 1) (fun ω ↦ V₀ ω i))
    (hRVb : ∀ i : Fin (4 * D.numTiles + 1),
      Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 2, 1) (fun ω ↦ Vb₀ ω i))
    (hR_W : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv (aeipIsW D.numTiles isConst wX wY)) ω₁ =
        T.proj (boolSet nv (aeipIsW D.numTiles isConst wX wY)) ω₂ ↔ W₀ (e ω₁) = W₀ (e ω₂)))
    (hR_VVbF : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv (aeipIsVVbF D.numTiles isConst wX wY)) ω₁ =
        T.proj (boolSet nv (aeipIsVVbF D.numTiles isConst wX wY)) ω₂ ↔
        (V₀ (e ω₁), Vb₀ (e ω₁), F₀ (e ω₁)) = (V₀ (e ω₂), Vb₀ (e ω₂), F₀ (e ω₂))))
    (hR_E11111 : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv (aeipEHas isConst wX wY true true true true true)) ω₁ =
        T.proj (boolSet nv (aeipEHas isConst wX wY true true true true true)) ω₂ ↔
        (X₁₀ (e ω₁), X₂₀ (e ω₁), Y₁₀ (e ω₁), Y₂₀ (e ω₁), Z₀ (e ω₁)) =
        (X₁₀ (e ω₂), X₂₀ (e ω₂), Y₁₀ (e ω₂), Y₂₀ (e ω₂), Z₀ (e ω₂))))
    (hmUnifX1 : MatchesBlock T e (2 * aeipXW isConst wX) (unifVars isConst bX)
      (mkUnifSlot p₀ isConst bX hbX X₁₀ hX1b hUXsp.2.1).fn)
    (hmUnifX2 : MatchesBlock T e (4 * aeipXW isConst wX) (unifVars isConst bX)
      (mkUnifSlot p₀ isConst bX hbX X₂₀ hX2b hUXsp.2.2.1).fn)
    (hmUnifY1 : MatchesBlock T e (aeipR1 isConst wX + 2 * aeipYW isConst wY) (unifVars isConst bY)
      (mkUnifSlot p₀ isConst bY hbY Y₁₀ hY1b hUYsp.2.1).fn)
    (hmUnifY2 : MatchesBlock T e (aeipR1 isConst wX + 4 * aeipYW isConst wY) (unifVars isConst bY)
      (mkUnifSlot p₀ isConst bY hbY Y₂₀ hY2b hUYsp.2.2.1).fn)
    (hmFB : MatchesBlock T e (aeipR2 isConst wX wY + 6) (unifEqVars isConst 2)
      (mkUnifEqSlot p₀ isConst 2 (by decide) F₀ B₀ hFc hFB).fn)
    (hmR4 : MatchesBlock T e (aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1))
      ((4 * D.numTiles + 4) * unifKVars isConst 2 1 2 3 2)
      (mkSlotR4 p₀ isConst (4 * D.numTiles) B₀ UX₀ UY₀ Z₀ W₀
        hBc hUXsp.2.2.2.1 hUYsp.2.2.2.1
        ((predTori'_def p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀).mp
          ((predCtori'_def p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp
            ((predOtori'_def p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp
              ((predTtori'Body_def D p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp hBody).1).1).1).2.2.1
        (fun i ↦ (hGsp.2.2 i).1)).fn)
    (hmR5 : MatchesBlock T e (aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1) +
        (4 * D.numTiles + 4) * unifKVars isConst 2 1 2 3 2)
      (2 * (4 * D.numTiles + 1) * flipVars isConst)
      (mkSlotR5 p₀ isConst (4 * D.numTiles) B₀ F₀ G₀ V₀ Vb₀ hBc
        (fun i ↦ (hGsp.2.2 i).2.2.2.1) (fun i ↦ (hGsp.2.2 i).2.2.2.2)).fn)
    (hmR6 : MatchesBlock T e (aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1) +
        (4 * D.numTiles + 4) * unifKVars isConst 2 1 2 3 2 +
        2 * (4 * D.numTiles + 1) * flipVars isConst)
      (4 * satBaseVars isConst 2 1 2 3 2)
      (mkSlotR6 p₀ isConst (4 * D.numTiles) B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ V₀ Vb₀ F₀ hBc
        ((predOtori'_def p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp
          ((predTtori'Body_def D p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp hBody).1).2.1
        ((predOtori'_def p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp
          ((predTtori'Body_def D p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp hBody).1).2.2.1
        ((predOtori'_def p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp
          ((predTtori'Body_def D p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp hBody).1).2.2.2.1
        ((predOtori'_def p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp
          ((predTtori'Body_def D p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp hBody).1).2.2.2.2.1).fn)
    (hmR7 : MatchesBlock T e (aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1) +
        (4 * D.numTiles + 4) * unifKVars isConst 2 1 2 3 2 +
        2 * (4 * D.numTiles + 1) * flipVars isConst + 4 * satBaseVars isConst 2 1 2 3 2)
      ((8 * (4 * D.numTiles) * (4 * D.numTiles) + 2) * satBaseVars isConst 3 3 2 5 3)
      (mkSlotR7 D p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀ hBc
        ((predTtori'Body_def D p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp hBody).1).fn)
    (hmR8 : MatchesBlock T e (aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1) +
        (4 * D.numTiles + 4) * unifKVars isConst 2 1 2 3 2 +
        2 * (4 * D.numTiles + 1) * flipVars isConst + 4 * satBaseVars isConst 2 1 2 3 2 +
        (8 * (4 * D.numTiles) * (4 * D.numTiles) + 2) * satBaseVars isConst 3 3 2 5 3)
      (6 * D.numTiles ^ 4 * satBaseVars isConst 105 114 17 47 7)
      (mkSlotR8 D hN0 p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ F₀ W₀ V₀ Vb₀ hBc hBody).fn)
    (hnv_ge : aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1) +
      (4 * D.numTiles + 4) * unifKVars isConst 2 1 2 3 2 +
      2 * (4 * D.numTiles + 1) * flipVars isConst + 4 * satBaseVars isConst 2 1 2 3 2 +
      (8 * (4 * D.numTiles) * (4 * D.numTiles) + 2) * satBaseVars isConst 3 3 2 5 3 +
      6 * D.numTiles ^ 4 * satBaseVars isConst 105 114 17 47 7 ≤ nv)
    (t : ℕ) (ht_lt : t < aeipNumPrems D.numTiles) :
    cmiBit T (aeipPremBit D isConst wX wY t) = 0 := by
  have hBody' := (predTtori'Body_def D p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp hBody
  have hOt := (predOtori'_def p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp hBody'.1
  have hCt := (predCtori'_def p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp hOt.1
  have hTori' := (predTori'_def p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀).mp hCt.1
  have hCold := (predCold_def p₀ B₀ (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) W₀ V₀ Vb₀ F₀).mp
    hCt.2
  have hCol' := (predCol'_def p₀ B₀ W₀ V₀ Vb₀ F₀).mp hCold.1
  let k := 4 * D.numTiles
  let r4 := aeipR3 isConst wX wY + 3 * (k + 1)
  let vU2 := unifKVars isConst 2 1 2 3 2; let vFl := flipVars isConst
  let vS2 := satBaseVars isConst 2 1 2 3 2; let vS3 := satBaseVars isConst 3 3 2 5 3
  let vS105 := satBaseVars isConst 105 114 17 47 7
  let r5 := r4 + (k + 4) * vU2; let r6 := r5 + 2 * (k + 1) * vFl
  let r7 := r6 + 4 * vS2; let r8 := r7 + (8 * k * k + 2) * vS3
  have hr8_le : r8 ≤ nv := Nat.le_trans (Nat.le_add_right r8 (6 * D.numTiles ^ 4 * vS105)) hnv_ge
  have hr7_le : r7 ≤ nv := Nat.le_trans (Nat.le_add_right r7 ((8 * k * k + 2) * vS3)) hr8_le
  have hr6_le : r6 ≤ nv := Nat.le_trans (Nat.le_add_right r6 (4 * vS2)) hr7_le
  have hr5_le : r5 ≤ nv := Nat.le_trans (Nat.le_add_right r5 (2 * (k + 1) * vFl)) hr6_le
  have hr4_le : r4 ≤ nv := Nat.le_trans (Nat.le_add_right r4 ((k + 4) * vU2)) hr5_le
  let c0 := 54
  let c1 := c0 + 2 * (4 * D.numTiles + 1)
  let c2 := c1 + 2 * (4 * D.numTiles) * (4 * D.numTiles)
  let c3 := c2 + (4 * D.numTiles + 4) * unifKPrems 1 2 3 2
  let c4 := c3 + 2 * (4 * D.numTiles + 1) * flipPrems
  let c5 := c4 + 4 * satBasePrems 1 2 3 2
  let c6 := c5 + (8 * (4 * D.numTiles) * (4 * D.numTiles) + 2) * satBasePrems 3 2 5 3
  by_cases ht49 : t < 49
  · exact witness_prems_lt49 T e p₀ hpmf isConst wX wY bX bY hbX hbY hwX hwY
      (by
        have h1 : aeipR2 isConst wX wY + 9 ≤ r4 := Nat.le_add_right _ _
        exact h1.trans hr4_le)
      X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ B₀ F₀ UX₀ UY₀
      hX1b hX2b hY1b hY2b hFc
      hRX1 hRX2 hRY1 hRY2 hRB hRF hRZ hRUX hRUY
      hUXsp.2.1 hUXsp.2.2.1 hUYsp.2.1 hUYsp.2.2.1 hFB
      hmUnifX1 hmUnifX2 hmUnifY1 hmUnifY2 hmFB
      hUXsp.2.2.2.2.1 hUXsp.2.2.2.2.2.1 hUXsp.2.2.2.2.2.2.1
      hUXsp.2.2.2.2.2.2.2.1 hUXsp.2.2.2.2.2.2.2.2
      hUYsp.2.2.2.2.1 hUYsp.2.2.2.2.2.1 hUYsp.2.2.2.2.2.2.1
      hUYsp.2.2.2.2.2.2.2.1 hUYsp.2.2.2.2.2.2.2.2
      hTori'.2.2.2.1 hTori'.2.2.2.2.1 hTori'.2.2.2.2.2 D t ht49
  · by_cases ht54 : t ≤ 53
    · exact witness_prems_49_53 T e p₀ hpmf isConst wX wY hr4_le X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ F₀ G₀
        W₀ V₀ Vb₀ hRF hRG hR_W hR_VVbF hR_E11111 hRV hRVb hGsp.2.1 hCold.2.1 hCold.2.2
        hCol'.2.2.2.1 hCol'.2.2.2.2 D rfl t (by omega) ht54
    · by_cases htc2 : t < c2
      · exact witness_prems_c0_c1 T e p₀ hpmf isConst wX wY hr4_le F₀ W₀ V₀ Vb₀
          hRF hRW hRV hRVb hR_W (fun ii ↦ (hGsp.2.2 ii).2.1) (fun ii ↦ (hGsp.2.2 ii).2.2.1)
          hCol'.2.1 hCol'.2.2.1 D rfl t (by omega) htc2
      · by_cases htc3 : t < c3
        · exact witness_prems_c2 T e p₀ hpmf isConst wX wY D B₀ UX₀ UY₀ Z₀ W₀ hBc
            hUXsp.2.2.2.1 hUYsp.2.2.2.1 hTori'.2.2.1 (fun ii ↦ (hGsp.2.2 ii).1)
            hRB hRZ hRUX hRUY hRW hr5_le hmR4 t (by omega) htc3
        · by_cases htc4 : t < c4
          · exact witness_prems_c3 T e p₀ hpmf isConst wX wY D B₀ F₀ G₀ V₀ Vb₀ hBc
              (fun ii ↦ (hGsp.2.2 ii).2.2.2.1) (fun ii ↦ (hGsp.2.2 ii).2.2.2.2)
              hRB hRF hRG hRV hRVb hr6_le hmR5 t (by omega) htc4
          · by_cases htc5 : t < c5
            · exact witness_prems_c4 T e p₀ hpmf isConst wX wY D B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀
                V₀ Vb₀ F₀ hBc hOt.2.1 hOt.2.2.1 hOt.2.2.2.1 hOt.2.2.2.2.1
                hRX1 hRX2 hRY1 hRY2 hRB hRF hRZ hRV hr7_le hmR6 t (by omega) htc5
            · by_cases htc6 : t < c6
              · exact witness_prems_c5 T e p₀ hpmf isConst wX wY D B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀
                  W₀ V₀ Vb₀ F₀ hBc hBody'.1 hRX1 hRX2 hRY1 hRY2 hRB hRF hRZ hRV hRVb
                  hr8_le hmR7 t (by omega) htc6
              · exact witness_prems_c6 T e p₀ hpmf isConst wX wY D hN0
                  B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ F₀ W₀ V₀ Vb₀ hBc hBody
                  hRX1 hRX2 hRY1 hRY2 hRB hRF hRZ hRV hRVb hnv_ge hmR8 t (by omega) ht_lt

private lemma compileAEIP_concl_ne {nv : ℕ} {Ω₀ αW αV αVb αF : Type}
    [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (wX wY N : ℕ) (targetTile : Fin N)
    (hreg4 : aeipR3 isConst wX wY + 3 * (4 * N + 1) ≤ nv)
    (F₀ : Ω₀ → αF) (W₀ : Ω₀ → Fin (4 * N + 1) → αW)
    (V₀ : Ω₀ → Fin (4 * N + 1) → αV) (Vb₀ : Ω₀ → Fin (4 * N + 1) → αVb)
    (hRF : Realizes T e p₀ (aeipR2 isConst wX wY + 1, 1) F₀)
    (hRV : ∀ i : Fin (4 * N + 1),
      Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 1, 1) (fun ω ↦ V₀ ω i))
    (hRVb : ∀ i : Fin (4 * N + 1),
      Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 2, 1) (fun ω ↦ Vb₀ ω i))
    (hR_W : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv (aeipIsW N isConst wX wY)) ω₁ =
        T.proj (boolSet nv (aeipIsW N isConst wX wY)) ω₂ ↔ W₀ (e ω₁) = W₀ (e ω₂)))
    (hpos : have w₀ := labelBitVec 0 (gTile targetTile 0);
      0 < condEntropyBits p₀ F₀
        (fun ω ↦ (maskRV V₀ {i | w₀ i = 1} ω, maskRV Vb₀ {i | w₀ i = 0} ω, W₀ ω))) :
    cmiBit T (aeipConclBit N targetTile.1 isConst wX wY) ≠ 0 := by
  let k := 4 * N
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
  have hsupp : ∀ ω : Fin T.cardΩ, ω ∈ T.pmf.support → e ω ∈ p₀.support := fun ω hω ↦ by
    have := (T.pmf.mem_support_iff ω).1 hω
    rw [hpmf, pmf_map_equiv_apply'] at this
    exact (p₀.mem_support_iff _).2 this
  have heq : cmiBit T (aeipConclBit N targetTile.1 isConst wX wY) =
      condEntropyBits p₀ F₀ (fun ω ↦ (maskRV V₀ S0 ω, maskRV Vb₀ Sb0 ω, W₀ ω)) := by
    rw [cmiBit_eq, cmi_congr_of_eq_iff_on_support
      (A₂ := fun ω ↦ F₀ (e ω)) (B₂ := fun ω ↦ F₀ (e ω))
      (C₂ := fun ω ↦ (maskRV V₀ S0 (e ω), maskRV Vb₀ Sb0 (e ω), W₀ (e ω)))
      (fun ω₁ h1 ω₂ h2 ↦ by
        rw [boolSet_eq_of_forall fun j _ ↦ aeipConclBit_lt2 N targetTile.1 isConst wX wY 0 j
          (by decide)]
        exact hRF ω₁ ω₂ (hsupp ω₁ h1) (hsupp ω₂ h2))
      (fun ω₁ h1 ω₂ h2 ↦ by
        rw [boolSet_eq_of_forall fun j _ ↦ aeipConclBit_lt2 N targetTile.1 isConst wX wY 1 j
          (by decide)]
        exact hRF ω₁ ω₂ (hsupp ω₁ h1) (hsupp ω₂ h2))
      (fun ω₁ h1 ω₂ h2 ↦ by
        have he : boolSet nv (aeipConclBit N targetTile.1 isConst wX wY 2) =
            boolSet nv (fun j ↦
              aeipIsW N isConst wX wY j ||
              aeipVFilter N isConst wX wY (fun x ↦ decide (x = 4 * targetTile.1)) j ||
              aeipVbFilter N isConst wX wY (fun x ↦ decide (x ≠ 4 * targetTile.1)) j) :=
          boolSet_eq_of_forall fun j _ ↦ aeipConclBit_ge2 N targetTile.1 isConst wX wY 2 j
            (by decide)
        rw [he, proj_union3_eq_iff,
          hR_W ω₁ ω₂ (hsupp ω₁ h1) (hsupp ω₂ h2),
          realizes_VFilter T e p₀ isConst wX wY hreg4 V₀ hRV S0 _ hcS0 ω₁ ω₂
            (hsupp ω₁ h1) (hsupp ω₂ h2),
          realizes_VbFilter T e p₀ isConst wX wY hreg4 Vb₀ hRVb Sb0 _ hcSb0 ω₁ ω₂
            (hsupp ω₁ h1) (hsupp ω₂ h2)]
        simp only [Prod.mk.injEq]; tauto)]
    rw [← condEntropyBits_eq_condMutualInfoBits_self, hpmf]
    exact condEntropyBits_map_equiv p₀ e F₀ (fun ω ↦ (maskRV V₀ S0 ω, maskRV Vb₀ Sb0 ω, W₀ ω))
  rw [heq]; exact hpos.ne'

private lemma compileAEIP_tuple_exists (D : TilingSystem) (targetTile : Fin D.numTiles)
    (m n : ℕ) (isConst : Bool) (wX wY : ℕ)
    (hTile : ∃ (K L : ℕ), 2 ≤ K ∧ K ≤ (if isConst then 2 ^ wX else m) ∧
      2 ≤ L ∧ L ≤ (if isConst then 2 ^ wY else n) ∧
      ∃ grid : Fin K → Fin L → Fin D.numTiles,
        IsPeriodicTiling D grid ∧ ∃ i j, grid i j = targetTile) :
    ∃ T : JointDiscreteTuple (compileAEIP D targetTile m n isConst wX wY).numVars,
      (∀ j : Fin (compileAEIP D targetTile m n isConst wX wY).numVars,
        T.supportCard j ≤ (compileAEIP D targetTile m n isConst wX wY).bounds j) ∧
      (∀ t < aeipNumPrems D.numTiles, cmiBit T (aeipPremBit D isConst wX wY t) = 0) ∧
      cmiBit T (aeipConclBit D.numTiles targetTile.1 isConst wX wY) ≠ 0 := by
  classical
  rcases hTile with ⟨K, L, hK, hKm, hL, hLn, grid, hper, i₀, j₀, htile0⟩
  have hshift := isPeriodicTiling_shift hK hL grid hper i₀ j₀
  let grid' : Fin K → Fin L → Fin D.numTiles := fun i j ↦ grid (i + i₀) (j + j₀)
  have hper' : IsPeriodicTiling D grid' := hshift.1
  have h00 : grid' ⟨0, by omega⟩ ⟨0, by omega⟩ = targetTile := hshift.2.trans htile0
  obtain ⟨Ω₀, hF₀, p₀, B₀, X₁₀, X₂₀, Y₁₀, Y₂₀, Z₀, F₀, W₀, V₀, Vb₀,
    hBc, hcX1, hcX2, hcY1, hcY2, hcZ, hcWVVb, hFc, hBody, hFB, hpos⟩ :=
    predTtori'_sat_at hK hL grid' hper'
  rw [h00] at hpos
  let N := D.numTiles; let k := 4 * N
  let bX := if isConst then 2 ^ wX else m; let bY := if isConst then 2 ^ wY else n
  have hbX2 : 2 ≤ bX := hK.trans hKm
  have hbY2 : 2 ≤ bY := hL.trans hLn
  have hbX : 0 < bX := by omega
  have hbY : 0 < bY := by omega
  have hwX : aeipXW isConst wX = constWidth isConst bX := constWidth_if_pow isConst wX m hbX2
  have hwY : aeipYW isConst wY = constWidth isConst bY := constWidth_if_pow isConst wY n hbY2
  have hbvX : varBound isConst bX = if isConst then 2 else m := varBound_if_pow isConst wX m
  have hbvY : varBound isConst bY = if isConst then 2 else n := varBound_if_pow isConst wY n
  have hw2 : constWidth isConst 2 = 1 := by cases isConst <;> decide
  have hBody' := (predTtori'Body_def D p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp hBody
  have hOt := (predOtori'_def p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp hBody'.1
  have hCt := (predCtori'_def p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp hOt.1
  have hTori' := (predTori'_def p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀).mp hCt.1
  have hCycsX := (predCycs_def p₀ B₀ X₁₀ X₂₀).mp hTori'.1
  have hCycsY := (predCycs_def p₀ B₀ Y₁₀ Y₂₀).mp hTori'.2.1
  have hCold := (predCold_def p₀ B₀ (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) W₀ V₀ Vb₀ F₀).mp
    hCt.2
  have hCol' := (predCol'_def p₀ B₀ W₀ V₀ Vb₀ F₀).mp hCold.1
  have hSw := (predSw_def p₀ B₀ W₀ V₀ Vb₀ F₀).mp hCol'.1
  let UX₀ := Classical.choose hCycsX; have hUXsp := Classical.choose_spec hCycsX
  let UY₀ := Classical.choose hCycsY; have hUYsp := Classical.choose_spec hCycsY
  let G₀ := Classical.choose hSw; have hGsp := Classical.choose_spec hSw
  let slotR0 := mkSlotR01 p₀ isConst bX hbX X₁₀ X₂₀ (hcX1.symm ▸ hKm) (hcX2.symm ▸ hKm)
    hUXsp.2.1 hUXsp.2.2.1
  let slotR1 := mkSlotR01 p₀ isConst bY hbY Y₁₀ Y₂₀ (hcY1.symm ▸ hLn) (hcY2.symm ▸ hLn)
    hUYsp.2.1 hUYsp.2.2.1
  let slotR2 := mkSlotR2 p₀ isConst B₀ F₀ Z₀ UX₀ UY₀ G₀
    hBc.le hFc.le hcZ.le hUXsp.1 hUYsp.1 hGsp.1 hFB
  let slotR3 := mkSlotR3 p₀ isConst k W₀ V₀ Vb₀ hcWVVb
  let slotR4 := mkSlotR4 p₀ isConst k B₀ UX₀ UY₀ Z₀ W₀
    hBc hUXsp.2.2.2.1 hUYsp.2.2.2.1 hTori'.2.2.1 (fun i ↦ (hGsp.2.2 i).1)
  let slotR5 := mkSlotR5 p₀ isConst k B₀ F₀ G₀ V₀ Vb₀
    hBc (fun i ↦ (hGsp.2.2 i).2.2.2.1) (fun i ↦ (hGsp.2.2 i).2.2.2.2)
  let slotR6 := mkSlotR6 p₀ isConst k B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ V₀ Vb₀ F₀
    hBc hOt.2.1 hOt.2.2.1 hOt.2.2.2.1 hOt.2.2.2.2.1
  let slotR7 := mkSlotR7 D p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀ hBc hBody'.1
  let slotR8 := mkSlotR8 D targetTile.pos p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ F₀ W₀ V₀ Vb₀
    hBc hBody
  let vU2 := unifKVars isConst 2 1 2 3 2; let vFl := flipVars isConst
  let vS2 := satBaseVars isConst 2 1 2 3 2; let vS3 := satBaseVars isConst 3 3 2 5 3
  let vS105 := satBaseVars isConst 105 114 17 47 7
  let slotAll := castSlot (v' := aeipNumVars N isConst wX wY) (b' :=
    aeipBoundAt N m n isConst wX wY)
    (by rw [aeipNumVars_eq, hwX, hwY]; ring)
    (fun j _ ↦ aeipSlot_bound_le N m n isConst wX wY bX bY hbvX hbvY hwX hwY j)
    (concatSlot slotR0 (concatSlot slotR1 (concatSlot slotR2 (concatSlot slotR3
      (concatSlot slotR4 (concatSlot slotR5 (concatSlot slotR6 (concatSlot slotR7 slotR8))))))))
  let nv := aeipNumVars N isConst wX wY
  let T := tupleOfSlot p₀ nv (aeipBoundAt N m n isConst wX wY) slotAll
  let e : Fin T.cardΩ ≃ Ω₀ := (Fintype.equivFin Ω₀).symm
  have hpmf : T.pmf = p₀.map e.symm := tupleOfSlot_pmf p₀ nv _ slotAll
  have hBnds : ∀ j : Fin nv, T.supportCard j ≤ aeipBoundAt N m n isConst wX wY j.1 :=
    tupleOfSlot_supportCard_le p₀ nv _ slotAll
  have hmAll := tupleOfSlot_matches p₀ nv _ slotAll
  have hm0 := matchesBlock_cast hmAll
  let r1 := aeipR1 isConst wX; let r2 := aeipR2 isConst wX wY; let r3 := aeipR3 isConst wX wY
  let r4 := r3 + 3 * (k + 1); let r5 := r4 + (k + 4) * vU2; let r6 := r5 + 2 * (k + 1) * vFl
  let r7 := r6 + 4 * vS2; let r8 := r7 + (8 * k * k + 2) * vS3
  have hmR0 : MatchesBlock T e 0 (6 * constWidth isConst bX) slotR0.fn :=
    matchesBlock_concat_left hm0
  have hmR1' := matchesBlock_concat_right hm0
  have hr1_eq : r1 = 6 * aeipXW isConst wX := rfl
  have hr2_eq : r2 = 6 * aeipXW isConst wX + 6 * aeipYW isConst wY := rfl
  have hr3_eq : r3 = 6 * aeipXW isConst wX + 6 * aeipYW isConst wY + 9 := rfl
  have hmR1 : MatchesBlock T e r1 (6 * constWidth isConst bY) slotR1.fn :=
    matchesBlock_offset (by rw [hr1_eq, hwX]; ring) (matchesBlock_concat_left hmR1')
  have hmR2' := matchesBlock_concat_right hmR1'
  have hmR2 : MatchesBlock T e r2 9 slotR2.fn :=
    matchesBlock_offset (by rw [hr2_eq, hwX, hwY]; ring)
      (matchesBlock_concat_left hmR2')
  have hmR3' := matchesBlock_concat_right hmR2'
  have hmR3 : MatchesBlock T e r3 (3 * (k + 1)) slotR3.fn :=
    matchesBlock_offset (by rw [hr3_eq, hwX, hwY]; ring)
      (matchesBlock_concat_left hmR3')
  have hmR4' := matchesBlock_concat_right hmR3'
  have hmR4 : MatchesBlock T e r4 ((k + 4) * vU2) slotR4.fn :=
    matchesBlock_offset (by dsimp only [r4]; rw [hr3_eq, hwX, hwY]; ring)
      (matchesBlock_concat_left hmR4')
  have hmR5' := matchesBlock_concat_right hmR4'
  have hmR5 : MatchesBlock T e r5 (2 * (k + 1) * vFl) slotR5.fn :=
    matchesBlock_offset (by dsimp only [r5, r4]; rw [hr3_eq, hwX, hwY]; ring)
      (matchesBlock_concat_left hmR5')
  have hmR6' := matchesBlock_concat_right hmR5'
  have hmR6 : MatchesBlock T e r6 (4 * vS2) slotR6.fn :=
    matchesBlock_offset (by dsimp only [r6, r5, r4]; rw [hr3_eq, hwX, hwY]; ring)
      (matchesBlock_concat_left hmR6')
  have hmR7' := matchesBlock_concat_right hmR6'
  have hmR7 : MatchesBlock T e r7 ((8 * k * k + 2) * vS3) slotR7.fn :=
    matchesBlock_offset (by dsimp only [r7, r6, r5, r4]; rw [hr3_eq, hwX, hwY]; ring)
      (matchesBlock_concat_left hmR7')
  have hmR8 : MatchesBlock T e r8 (6 * N ^ 4 * vS105) slotR8.fn :=
    matchesBlock_offset (by dsimp only [r8, r7, r6, r5, r4]; rw [hr3_eq, hwX, hwY]; ring)
      (matchesBlock_concat_right hmR7')
  have hr2 : r2 = 6 * aeipXW isConst wX + 6 * aeipYW isConst wY := rfl
  have hr3 : r3 = r2 + 9 := rfl
  have hnv_ge : r8 + 6 * N ^ 4 * vS105 ≤ nv := by
    have hnum := aeipNumVars_eq N isConst wX wY
    dsimp only [nv, r8, r7, r6, r5, r4, k, N, vU2, vFl, vS2, vS3, vS105]
    rw [hnum, hr3_eq]
  have hreg4 : r3 + 3 * (k + 1) ≤ nv := by
    calc r3 + 3 * (k + 1)
        = r4 := rfl
      _ ≤ r5 := Nat.le_add_right r4 ((k + 4) * vU2)
      _ ≤ r6 := Nat.le_add_right r5 (2 * (k + 1) * vFl)
      _ ≤ r7 := Nat.le_add_right r6 (4 * vS2)
      _ ≤ r8 := Nat.le_add_right r7 ((8 * k * k + 2) * vS3)
      _ ≤ r8 + 6 * N ^ 4 * vS105 := Nat.le_add_right r8 (6 * N ^ 4 * vS105)
      _ ≤ nv := hnv_ge
  have hmR0_0 := matchesBlock_cast hmR0
  have hmR0_1 := matchesBlock_concat_right hmR0_0
  have hmR0_2 := matchesBlock_concat_right hmR0_1
  have hRX1 : Realizes T e p₀ (0, aeipXW isConst wX) X₁₀ := by
    rw [hwX]
    exact realizes_constWidth T e p₀ isConst bX X₁₀ (hcX1.symm ▸ hKm) hbX 0
      (by rw [← hwX]; omega) (matchesBlock_concat_left hmR0_0)
  have hRX2 : Realizes T e p₀ (aeipXW isConst wX, aeipXW isConst wX) X₂₀ := by
    rw [hwX]
    exact realizes_constWidth T e p₀ isConst bX X₂₀ (hcX2.symm ▸ hKm) hbX (constWidth isConst bX)
      (by rw [← hwX]; omega)
        (matchesBlock_offset (Nat.zero_add _) (matchesBlock_concat_left hmR0_1))
  have hmUnifX1 := matchesBlock_offset (off₂ := 2 * aeipXW isConst wX) (by rw [hwX]; ring)
    (matchesBlock_concat_left hmR0_2)
  have hmUnifX2 := matchesBlock_offset (off₂ := 4 * aeipXW isConst wX)
    (by
      have hu : unifVars isConst bX = 2 * constWidth isConst bX := rfl
      rw [hu, hwX]; ring)
    (matchesBlock_concat_right hmR0_2)
  have hmR1_0 := matchesBlock_cast hmR1
  have hmR1_1 := matchesBlock_concat_right hmR1_0
  have hmR1_2 := matchesBlock_concat_right hmR1_1
  have hRY1 : Realizes T e p₀ (r1, aeipYW isConst wY) Y₁₀ := by
    rw [hwY]
    exact realizes_constWidth T e p₀ isConst bY Y₁₀ (hcY1.symm ▸ hLn) hbY r1
      (by dsimp [r1]; rw [← hwY]; omega) (matchesBlock_concat_left hmR1_0)
  have hRY2 : Realizes T e p₀ (r1 + aeipYW isConst wY, aeipYW isConst wY) Y₂₀ := by
    rw [hwY]
    exact realizes_constWidth T e p₀ isConst bY Y₂₀ (hcY2.symm ▸ hLn) hbY
      (r1 + constWidth isConst bY) (by dsimp [r1]; rw [← hwY]; omega)
      (matchesBlock_concat_left hmR1_1)
  have hmUnifY1 := matchesBlock_offset (off₂ := r1 + 2 * aeipYW isConst wY) (by rw [hwY]; ring)
    (matchesBlock_concat_left hmR1_2)
  have hmUnifY2 := matchesBlock_offset (off₂ := r1 + 4 * aeipYW isConst wY)
    (by
      have hu : unifVars isConst bY = 2 * constWidth isConst bY := rfl
      rw [hu, hwY]; ring)
    (matchesBlock_concat_right hmR1_2)
  have hb2 : varBound isConst 2 = 2 := by cases isConst <;> decide
  have heq2 : unifEqVars isConst 2 = 3 := by
    have hdef : unifEqVars isConst 2 = 3 * constWidth isConst 2 := rfl
    rw [hdef, hw2]
  have hmR2_0 := matchesBlock_cast
    (hv := show constWidth isConst 2 + (constWidth isConst 2 + (constWidth isConst 2 +
      (constWidth isConst 2 + (constWidth isConst 2 + (constWidth isConst 2 +
        unifEqVars isConst 2))))) = 9 by rw [hw2, heq2])
    (hb := fun j _ ↦ by
      have hcb1 : ∀ (v : ℕ) (b1 b2 : ℕ → ℕ) (x : ℕ),
          concatBound v b1 b2 x = if x < v then b1 x else b2 (x - v) := fun _ _ _ _ ↦ rfl
      have hub : unifEqBoundAt isConst 2 = varBound isConst 2 := rfl
      rw [hcb1, hcb1, hcb1, hcb1, hcb1, hcb1, hub, hb2]; split_ifs <;> rfl)
    hmR2
  have hmR2_1 := matchesBlock_concat_right hmR2_0
  have hmR2_2 := matchesBlock_concat_right hmR2_1
  have hmR2_3 := matchesBlock_concat_right hmR2_2
  have hmR2_4 := matchesBlock_concat_right hmR2_3
  have hmR2_5 := matchesBlock_concat_right hmR2_4
  have hRB : Realizes T e p₀ (r2, 1) B₀ :=
    realizes_constWidth_one T e p₀ isConst B₀ hBc.le r2 (by rw [hr3] at hreg4; omega)
      (matchesBlock_concat_left hmR2_0)
  have hRF : Realizes T e p₀ (r2 + 1, 1) F₀ :=
    realizes_constWidth_one T e p₀ isConst F₀ hFc.le (r2 + 1) (by rw [hr3] at hreg4; omega)
      (matchesBlock_offset (off₂ := r2 + 1) (by rw [hw2]) (matchesBlock_concat_left hmR2_1))
  have hRZ : Realizes T e p₀ (r2 + 2, 1) Z₀ :=
    realizes_constWidth_one T e p₀ isConst Z₀ hcZ.le (r2 + 2) (by rw [hr3] at hreg4; omega)
      (matchesBlock_offset (off₂ := r2 + 2) (by rw [hw2]) (matchesBlock_concat_left hmR2_2))
  have hRUX : Realizes T e p₀ (r2 + 3, 1) UX₀ :=
    realizes_constWidth_one T e p₀ isConst UX₀ hUXsp.1 (r2 + 3) (by rw [hr3] at hreg4; omega)
      (matchesBlock_offset (off₂ := r2 + 3) (by rw [hw2]) (matchesBlock_concat_left hmR2_3))
  have hRUY : Realizes T e p₀ (r2 + 4, 1) UY₀ :=
    realizes_constWidth_one T e p₀ isConst UY₀ hUYsp.1 (r2 + 4) (by rw [hr3] at hreg4; omega)
      (matchesBlock_offset (off₂ := r2 + 4) (by rw [hw2]) (matchesBlock_concat_left hmR2_4))
  have hRG : Realizes T e p₀ (r2 + 5, 1) G₀ :=
    realizes_constWidth_one T e p₀ isConst G₀ hGsp.1 (r2 + 5) (by rw [hr3] at hreg4; omega)
      (matchesBlock_offset (off₂ := r2 + 5) (by rw [hw2]) (matchesBlock_concat_left hmR2_5))
  have hmFB := matchesBlock_offset (off₂ := r2 + 6) (by rw [hw2])
    (matchesBlock_concat_right hmR2_5)
  have hmR3_arr := matchesBlock_arraySlot (by decide : 0 < 3) (matchesBlock_cast hmR3)
  have hRW : ∀ i : Fin (k + 1), Realizes T e p₀ (r3 + 3 * i.1, 1) (fun ω ↦ W₀ ω i) := fun i ↦ by
    have hmi' := matchesBlock_cast
      (hv := show constWidth isConst 2 + (constWidth isConst 2 + constWidth isConst 2) = 3 by
        rw [hw2])
      (hb := fun j _ ↦ by
        have hcb : ∀ (v : ℕ) (b1 b2 : ℕ → ℕ) (x : ℕ),
            concatBound v b1 b2 x = if x < v then b1 x else b2 (x - v) := fun _ _ _ _ ↦ rfl
        rw [hcb, hcb, hb2]; split_ifs <;> rfl)
      (hmR3_arr i)
    exact realizes_constWidth_one T e p₀ isConst (fun ω ↦ W₀ ω i) (hcWVVb i).1
      (r3 + 3 * i.1) (by have := i.2; omega)
      (matchesBlock_offset (off₂ := r3 + 3 * i.1) (by ring) (matchesBlock_concat_left hmi'))
  have hRV : ∀ i : Fin (k + 1), Realizes T e p₀ (r3 + 3 * i.1 + 1, 1) (fun ω ↦ V₀ ω i) :=
    fun i ↦ by
      have hmi' := matchesBlock_concat_right (matchesBlock_cast
        (hv := show constWidth isConst 2 + (constWidth isConst 2 + constWidth isConst 2) = 3 by
          rw [hw2])
        (hb := fun j _ ↦ by
          have hcb : ∀ (v : ℕ) (b1 b2 : ℕ → ℕ) (x : ℕ),
              concatBound v b1 b2 x = if x < v then b1 x else b2 (x - v) := fun _ _ _ _ ↦ rfl
          rw [hcb, hcb, hb2]; split_ifs <;> rfl)
        (hmR3_arr i))
      exact realizes_constWidth_one T e p₀ isConst (fun ω ↦ V₀ ω i) (hcWVVb i).2.1
        (r3 + 3 * i.1 + 1) (by have := i.2; omega)
        (matchesBlock_offset (off₂ := r3 + 3 * i.1 + 1) (by rw [hw2]; ring)
          (matchesBlock_concat_left hmi'))
  have hRVb : ∀ i : Fin (k + 1), Realizes T e p₀ (r3 + 3 * i.1 + 2, 1) (fun ω ↦ Vb₀ ω i) :=
    fun i ↦ by
      have hmi' := matchesBlock_concat_right (matchesBlock_concat_right (matchesBlock_cast
        (hv := show constWidth isConst 2 + (constWidth isConst 2 + constWidth isConst 2) = 3 by
          rw [hw2])
        (hb := fun j _ ↦ by
          have hcb : ∀ (v : ℕ) (b1 b2 : ℕ → ℕ) (x : ℕ),
              concatBound v b1 b2 x = if x < v then b1 x else b2 (x - v) := fun _ _ _ _ ↦ rfl
          rw [hcb, hcb, hb2]; split_ifs <;> rfl)
        (hmR3_arr i)))
      exact realizes_constWidth_one T e p₀ isConst (fun ω ↦ Vb₀ ω i) (hcWVVb i).2.2
        (r3 + 3 * i.1 + 2) (by have := i.2; omega)
        (matchesBlock_offset (off₂ := r3 + 3 * i.1 + 2) (by rw [hw2]; ring) hmi')
  have hR_W := realizes_IsW T e p₀ isConst wX wY hreg4 W₀ hRW
  have hR_VVbF := realizes_IsVVbF T e p₀ isConst wX wY hreg4 V₀ Vb₀ F₀ hRF hRV hRVb
  have hR_E11111 := realizes_EHas_11111 T e p₀ isConst wX wY X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀
    hRX1 hRX2 hRY1 hRY2 hRZ
  have hAllPrems : ∀ t < aeipNumPrems N, cmiBit T (aeipPremBit D isConst wX wY t) = 0 :=
    compileAEIP_premise_sat T e p₀ hpmf isConst wX wY bX bY hbX hbY hwX hwY
      D targetTile.pos B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ F₀ W₀ V₀ Vb₀ UX₀ UY₀ G₀
      hBc (hcX1.symm ▸ hKm) (hcX2.symm ▸ hKm) (hcY1.symm ▸ hLn) (hcY2.symm ▸ hLn) hFc.le
      hBody hFB hUXsp hUYsp hGsp hRX1 hRX2 hRY1 hRY2 hRB hRF hRZ hRUX hRUY hRG
      hRW hRV hRVb hR_W hR_VVbF hR_E11111 hmUnifX1 hmUnifX2 hmUnifY1 hmUnifY2 hmFB
      hmR4 hmR5 hmR6 hmR7 hmR8 hnv_ge
  have hConclNe : cmiBit T (aeipConclBit N targetTile.1 isConst wX wY) ≠ 0 :=
    compileAEIP_concl_ne T e p₀ hpmf isConst wX wY N targetTile hreg4
      F₀ W₀ V₀ Vb₀ hRF hRV hRVb hR_W hpos
  exact ⟨T, hBnds, hAllPrems, hConclNe⟩

/-- Completeness ("if" direction) of `compileAEIP`: if `D` admits a periodic `K × L` tiling
(`2 ≤ K ≤ ...`, `2 ≤ L ≤ ...`) containing `targetTile`, then `compileAEIP` does not hold
(`Section 4.7`, `\label{thm:repr}` & `Section 5`). -/
theorem compileAEIP_complete (D : TilingSystem) (targetTile : Fin D.numTiles)
    (m n : ℕ) (isConst : Bool) (wX wY : ℕ)
    (hTile : ∃ (K L : ℕ), 2 ≤ K ∧ K ≤ (if isConst then 2 ^ wX else m) ∧
      2 ≤ L ∧ L ≤ (if isConst then 2 ^ wY else n) ∧
      ∃ grid : Fin K → Fin L → Fin D.numTiles,
        IsPeriodicTiling D grid ∧ ∃ i j, grid i j = targetTile) :
    ¬ (compileAEIP D targetTile m n isConst wX wY).Holds := by
  classical
  obtain ⟨T, hBnds, hAllPrems, hConclNe⟩ :=
    compileAEIP_tuple_exists D targetTile m n isConst wX wY hTile
  intro hHolds
  rw [boundedCIInst_Holds_iff] at hHolds
  have hConcl := hHolds T hBnds (fun i ↦ by
    let i' : Fin (aeipNumPrems D.numTiles) := ⟨i.1, i.2⟩
    have hi : i = i' := Fin.ext rfl
    have hp := compileAEIP_premises D targetTile m n isConst wX wY i'
    have hA : ((compileAEIP D targetTile m n isConst wX wY).premises i).A =
        boolSet _ (aeipPremBit D isConst wX wY i.1 0) :=
      (congrArg (fun x ↦ ((compileAEIP D targetTile m n isConst wX wY).premises x).A) hi).trans
        (congrArg CITriple.A hp)
    have hB : ((compileAEIP D targetTile m n isConst wX wY).premises i).B =
        boolSet _ (aeipPremBit D isConst wX wY i.1 1) :=
      (congrArg (fun x ↦ ((compileAEIP D targetTile m n isConst wX wY).premises x).B) hi).trans
        (congrArg CITriple.B hp)
    have hC : ((compileAEIP D targetTile m n isConst wX wY).premises i).C =
        boolSet _ (aeipPremBit D isConst wX wY i.1 2) :=
      (congrArg (fun x ↦ ((compileAEIP D targetTile m n isConst wX wY).premises x).C) hi).trans
        (congrArg CITriple.C hp)
    have h1 : condMutualInfoBits T.pmf
        (T.proj ((compileAEIP D targetTile m n isConst wX wY).premises i).A)
        (T.proj ((compileAEIP D targetTile m n isConst wX wY).premises i).B)
        (T.proj ((compileAEIP D targetTile m n isConst wX wY).premises i).C) =
        cmiBit T (aeipPremBit D isConst wX wY i.1) := by
      rw [cmiBit_eq T (aeipPremBit D isConst wX wY i.1), ← hA, ← hB, ← hC]
    exact h1.trans (hAllPrems i.1 i.2))
  have hc := compileAEIP_conclusion D targetTile m n isConst wX wY
  have hcA : (compileAEIP D targetTile m n isConst wX wY).conclusion.A =
      boolSet _ (aeipConclBit D.numTiles targetTile.1 isConst wX wY 0) := congrArg CITriple.A hc
  have hcB : (compileAEIP D targetTile m n isConst wX wY).conclusion.B =
      boolSet _ (aeipConclBit D.numTiles targetTile.1 isConst wX wY 1) := congrArg CITriple.B hc
  have hcC : (compileAEIP D targetTile m n isConst wX wY).conclusion.C =
      boolSet _ (aeipConclBit D.numTiles targetTile.1 isConst wX wY 2) := congrArg CITriple.C hc
  have h1 : cmiBit T (aeipConclBit D.numTiles targetTile.1 isConst wX wY) =
      condMutualInfoBits T.pmf
        (T.proj (compileAEIP D targetTile m n isConst wX wY).conclusion.A)
        (T.proj (compileAEIP D targetTile m n isConst wX wY).conclusion.B)
        (T.proj (compileAEIP D targetTile m n isConst wX wY).conclusion.C) := by
    rw [cmiBit_eq T (aeipConclBit D.numTiles targetTile.1 isConst wX wY), ← hcA, ← hcB, ← hcC]
  exact hConclNe (h1.trans hConcl)

/-- Full semantic equivalence for `compileAEIP` (`Section 4.7`, `\label{thm:repr}` & `Section 5`):
`compileAEIP D targetTile m n isConst wX wY` holds iff `D` admits no `K × L` periodic tiling
(`2 ≤ K ≤ ...`, `2 ≤ L ≤ ...`) containing `targetTile`. -/
theorem compileAEIP_iff (D : TilingSystem) (targetTile : Fin D.numTiles)
    (m n : ℕ) (isConst : Bool) (wX wY : ℕ) :
    (compileAEIP D targetTile m n isConst wX wY).Holds ↔
      ¬ ∃ (K L : ℕ), 2 ≤ K ∧ K ≤ (if isConst then 2 ^ wX else m) ∧
        2 ≤ L ∧ L ≤ (if isConst then 2 ^ wY else n) ∧
        ∃ grid : Fin K → Fin L → Fin D.numTiles,
          IsPeriodicTiling D grid ∧ ∃ i j, grid i j = targetTile :=
  ⟨fun hHolds hTile ↦ compileAEIP_complete D targetTile m n isConst wX wY hTile hHolds,
   fun hNo ↦ by
     by_contra hNot
     exact hNo (compileAEIP_sound D targetTile m n isConst wX wY hNot)⟩

end MainWitness

end Papers.arxiv_2408_02550
