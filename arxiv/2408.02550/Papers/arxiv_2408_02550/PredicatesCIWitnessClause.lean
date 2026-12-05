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

public import Papers.arxiv_2408_02550.PredicatesCIWitnessRegs

import Mathlib.Tactic.Ring

import all Papers.arxiv_2408_02550.Defs
import all Papers.arxiv_2408_02550.PredicatesBasic
import all Papers.arxiv_2408_02550.PredicatesEdges
import all Papers.arxiv_2408_02550.PredicatesFlip
import all Papers.arxiv_2408_02550.PredicatesLabels
import all Papers.arxiv_2408_02550.PredicatesLabelsSat
import all Papers.arxiv_2408_02550.PredicatesOtori
import all Papers.arxiv_2408_02550.PredicatesTorusDefs
import all Papers.arxiv_2408_02550.PredicatesCISlots

/-!
# Clause-Region Witness Builders and Premise Proofs for `compileAEIP`

Constructs the normalized gadget slot arrays for Regions 4–8 (`mkSlotR4` through `mkSlotR8`)
and proves zero-CMI satisfaction for all premises in Regions 4–8 (`witness_prems_c2` through
`witness_prems_c6`).

## Main declarations

- `mkSlotR4`, `mkSlotR5`, `mkSlotR6`, `mkSlotR7`, `mkSlotR8`: normalized clause-region slot
  arrays.
- `witness_prems_c2`, `witness_prems_c3`, `witness_prems_c4`, `witness_prems_c5`,
  `witness_prems_c6`: zero-CMI satisfaction proofs for Regions 4–8.

## Source correspondence

- `ci-conexptime.tex`, Sections 4.7 and 5.

## Formalization notes

- Uses the repaired vertical-seam predicate `inD21Quad` (see `README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

section ClauseWitness

private lemma matchesBlock_fn_eq {nv : ℕ} {Ω₀ : Type*} {T : JointDiscreteTuple nv}
    {e : Fin T.cardΩ ≃ Ω₀} {off vars : ℕ} {f g : ℕ → Ω₀ → ℕ}
    (h : f = g) (hm : MatchesBlock T e off vars f) : MatchesBlock T e off vars g :=
  h ▸ hm

private lemma nat_lt4_cases (m : ℕ) (hm : m < 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega

private lemma unifKPredHas_arg_congr {isConst : Bool} {k p₁ q₁ p₂ q₂ : ℕ}
    {B₁ B₂ U₁ U₂ : Blk} {off₁ off₂ t s j : ℕ}
    (hB : B₁ = B₂) (hU : U₁ = U₂) (hoff : off₁ = off₂) :
    unifKPredHas isConst k p₁ q₁ p₂ q₂ B₁ U₁ off₁ t s j =
      unifKPredHas isConst k p₁ q₁ p₂ q₂ B₂ U₂ off₂ t s j := by
  subst hB hU hoff; rfl

private lemma flipPredHas_arg_congr {isConst : Bool} {B₁ B₂ F₁ F₂ G₁ G₂ T₁ T₂ : Blk}
    {off₁ off₂ t s j : ℕ} (hB : B₁ = B₂) (hF : F₁ = F₂) (hG : G₁ = G₂) (hT : T₁ = T₂)
    (hoff : off₁ = off₂) :
    flipPredHas isConst B₁ F₁ G₁ T₁ off₁ t s j =
      flipPredHas isConst B₂ F₂ G₂ T₂ off₂ t s j := by
  subst hB hF hG hT hoff; rfl

private lemma satBasePredHas_arg_congr {isConst : Bool} {kU p₁ q₁ p₂ q₂ : ℕ}
    {B₁ B₂ F₁ F₂ : Blk} {e₁ e₂ s₁ s₂ sb₁ sb₂ : ℕ → Bool} {off₁ off₂ t s j : ℕ}
    (hB : B₁ = B₂) (hF : F₁ = F₂) (he : e₁ = e₂) (hs : s₁ = s₂)
    (hsb : sb₁ = sb₂) (hoff : off₁ = off₂) :
    satBasePredHas isConst kU p₁ q₁ p₂ q₂ B₁ F₁ e₁ s₁ sb₁ off₁ t s j =
      satBasePredHas isConst kU p₁ q₁ p₂ q₂ B₂ F₂ e₂ s₂ sb₂ off₂ t s j := by
  subst hB hF he hs hsb hoff; rfl

private noncomputable def mkUnifKSlot2 {Ω₀ αB αU : Type} [Fintype Ω₀] [Fintype αB] [Fintype αU]
    (p₀ : PMF Ω₀) (isConst : Bool) (B₀ : Ω₀ → αB) (U₀ : Ω₀ → αU)
    (hBc : supportCardRV p₀ B₀ = 2) (hUK : predUnifK p₀ B₀ 2 unifRat2 unifRat3 U₀) :
    SlotBlock Ω₀ (unifKVars isConst 2 1 2 3 2) (unifKBoundAt isConst 2 1 2 3 2) :=
  castSlot (by rw [unifRat2_p, unifRat2_q, unifRat3_p, unifRat3_q])
    (fun _ _ ↦ by rw [unifRat2_p, unifRat2_q, unifRat3_p, unifRat3_q])
    (mkUnifKSlot p₀ isConst 2 unifRat2 unifRat3 (by decide) B₀ U₀ hBc hUK)

private lemma mkUnifKSlot2_sat {nv : ℕ} {Ω₀ αB αU : Type} [Fintype Ω₀] [Fintype αB]
    [Fintype αU] (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (B U : Blk) (B₀ : Ω₀ → αB) (U₀ : Ω₀ → αU)
    (hBc : supportCardRV p₀ B₀ = 2) (hUK : predUnifK p₀ B₀ 2 unifRat2 unifRat3 U₀)
    (off : ℕ) (hoff : off + unifKVars isConst 2 1 2 3 2 ≤ nv)
    (hRB : Realizes T e p₀ B B₀) (hRU : Realizes T e p₀ U U₀)
    (hm : MatchesBlock T e off (unifKVars isConst 2 1 2 3 2)
      (mkUnifKSlot2 p₀ isConst B₀ U₀ hBc hUK).fn) :
    ∀ t < unifKPrems 1 2 3 2,
      cmiBit T (unifKPredHas isConst 2 1 2 3 2 B U off t) = 0 := by
  intro t ht
  have ht' : t < unifKPrems unifRat2.p unifRat2.q unifRat3.p unifRat3.q := by
    rw [unifRat2_p, unifRat2_q, unifRat3_p, unifRat3_q]; exact ht
  have hoff' : off + unifKVars isConst 2 unifRat2.p unifRat2.q unifRat3.p unifRat3.q ≤ nv := by
    rw [unifRat2_p, unifRat2_q, unifRat3_p, unifRat3_q]; exact hoff
  have hsat := mkUnifKSlot_sat T e p₀ hpmf isConst 2 unifRat2 unifRat3 (by decide) B U B₀ U₀
    hBc hUK off hoff' hRB hRU (matchesBlock_cast hm) t ht'
  rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by
    rw [unifRat2_p, unifRat2_q, unifRat3_p, unifRat3_q]

private noncomputable def mkSatBaseSlot2 {Ω₀ αB αE αV αVb αF : Type} [Fintype Ω₀] [Fintype αB]
    [Fintype αE] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    (p₀ : PMF Ω₀) (isConst : Bool) (S Sbar : Finset (Fin k))
    (B₀ : Ω₀ → αB) (E₀ : Ω₀ → αE) (V₀ : Ω₀ → Fin k → αV) (Vb₀ : Ω₀ → Fin k → αVb)
    (F₀ : Ω₀ → αF) (hBc : supportCardRV p₀ B₀ = 2)
    (hSB : predSatBase p₀ B₀ 2 unifRat2 unifRat3 S Sbar E₀ V₀ Vb₀ F₀) :
    SlotBlock Ω₀ (satBaseVars isConst 2 1 2 3 2) (satBaseBoundAt isConst 2 1 2 3 2) :=
  castSlot (by rw [unifRat2_p, unifRat2_q, unifRat3_p, unifRat3_q])
    (fun _ _ ↦ by rw [unifRat2_p, unifRat2_q, unifRat3_p, unifRat3_q])
    (mkSatBaseSlot p₀ isConst 2 unifRat2 unifRat3 (by decide) S Sbar B₀ E₀ V₀ Vb₀ F₀ hBc hSB)

private lemma mkSatBaseSlot2_sat {nv : ℕ} {Ω₀ αB αE αV αVb αF : Type} [Fintype Ω₀]
    [Fintype αB] [Fintype αE] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (S Sbar : Finset (Fin k))
    (B F : Blk) (eHas sHas sbHas : ℕ → Bool)
    (B₀ : Ω₀ → αB) (E₀ : Ω₀ → αE) (V₀ : Ω₀ → Fin k → αV) (Vb₀ : Ω₀ → Fin k → αVb)
    (F₀ : Ω₀ → αF) (hBc : supportCardRV p₀ B₀ = 2)
    (hSB : predSatBase p₀ B₀ 2 unifRat2 unifRat3 S Sbar E₀ V₀ Vb₀ F₀)
    (off : ℕ) (hoff : off + satBaseVars isConst 2 1 2 3 2 ≤ nv)
    (hRB : Realizes T e p₀ B B₀) (hRF : Realizes T e p₀ F F₀)
    (hRE : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv eHas) ω₁ = T.proj (boolSet nv eHas) ω₂ ↔ E₀ (e ω₁) = E₀ (e ω₂)))
    (hRS : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv sHas) ω₁ = T.proj (boolSet nv sHas) ω₂ ↔
        maskRV V₀ S (e ω₁) = maskRV V₀ S (e ω₂)))
    (hRSb : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv sbHas) ω₁ = T.proj (boolSet nv sbHas) ω₂ ↔
        maskRV Vb₀ Sbar (e ω₁) = maskRV Vb₀ Sbar (e ω₂)))
    (hm : MatchesBlock T e off (satBaseVars isConst 2 1 2 3 2)
      (mkSatBaseSlot2 p₀ isConst S Sbar B₀ E₀ V₀ Vb₀ F₀ hBc hSB).fn) :
    ∀ t < satBasePrems 1 2 3 2,
      cmiBit T (satBasePredHas isConst 2 1 2 3 2 B F eHas sHas sbHas off t) = 0 := by
  intro t ht
  have ht' : t < satBasePrems unifRat2.p unifRat2.q unifRat3.p unifRat3.q := by
    rw [unifRat2_p, unifRat2_q, unifRat3_p, unifRat3_q]; exact ht
  have hoff' : off + satBaseVars isConst 2 unifRat2.p unifRat2.q unifRat3.p unifRat3.q ≤ nv := by
    rw [unifRat2_p, unifRat2_q, unifRat3_p, unifRat3_q]; exact hoff
  have hsat := mkSatBaseSlot_sat T e p₀ hpmf isConst 2 unifRat2 unifRat3 (by decide) S Sbar
    B F eHas sHas sbHas B₀ E₀ V₀ Vb₀ F₀ hBc hSB off hoff' hRB hRF hRE hRS hRSb
    (matchesBlock_cast hm) t ht'
  rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by
    rw [unifRat2_p, unifRat2_q, unifRat3_p, unifRat3_q]

private noncomputable def mkSatBaseSlot3 {Ω₀ αB αE αV αVb αF : Type} [Fintype Ω₀] [Fintype αB]
    [Fintype αE] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    (p₀ : PMF Ω₀) (isConst : Bool) (S Sbar : Finset (Fin k))
    (B₀ : Ω₀ → αB) (E₀ : Ω₀ → αE) (V₀ : Ω₀ → Fin k → αV) (Vb₀ : Ω₀ → Fin k → αVb)
    (F₀ : Ω₀ → αF) (hBc : supportCardRV p₀ B₀ = 2)
    (hSB : predSatBase p₀ B₀ 3 unifRat3 unifRat4 S Sbar E₀ V₀ Vb₀ F₀) :
    SlotBlock Ω₀ (satBaseVars isConst 3 3 2 5 3) (satBaseBoundAt isConst 3 3 2 5 3) :=
  castSlot (by rw [unifRat3_p, unifRat3_q, unifRat4_p, unifRat4_q])
    (fun _ _ ↦ by rw [unifRat3_p, unifRat3_q, unifRat4_p, unifRat4_q])
    (mkSatBaseSlot p₀ isConst 3 unifRat3 unifRat4 (by decide) S Sbar B₀ E₀ V₀ Vb₀ F₀ hBc hSB)

private lemma mkSatBaseSlot3_sat {nv : ℕ} {Ω₀ αB αE αV αVb αF : Type} [Fintype Ω₀]
    [Fintype αB] [Fintype αE] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (S Sbar : Finset (Fin k))
    (B F : Blk) (eHas sHas sbHas : ℕ → Bool)
    (B₀ : Ω₀ → αB) (E₀ : Ω₀ → αE) (V₀ : Ω₀ → Fin k → αV) (Vb₀ : Ω₀ → Fin k → αVb)
    (F₀ : Ω₀ → αF) (hBc : supportCardRV p₀ B₀ = 2)
    (hSB : predSatBase p₀ B₀ 3 unifRat3 unifRat4 S Sbar E₀ V₀ Vb₀ F₀)
    (off : ℕ) (hoff : off + satBaseVars isConst 3 3 2 5 3 ≤ nv)
    (hRB : Realizes T e p₀ B B₀) (hRF : Realizes T e p₀ F F₀)
    (hRE : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv eHas) ω₁ = T.proj (boolSet nv eHas) ω₂ ↔ E₀ (e ω₁) = E₀ (e ω₂)))
    (hRS : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv sHas) ω₁ = T.proj (boolSet nv sHas) ω₂ ↔
        maskRV V₀ S (e ω₁) = maskRV V₀ S (e ω₂)))
    (hRSb : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv sbHas) ω₁ = T.proj (boolSet nv sbHas) ω₂ ↔
        maskRV Vb₀ Sbar (e ω₁) = maskRV Vb₀ Sbar (e ω₂)))
    (hm : MatchesBlock T e off (satBaseVars isConst 3 3 2 5 3)
      (mkSatBaseSlot3 p₀ isConst S Sbar B₀ E₀ V₀ Vb₀ F₀ hBc hSB).fn) :
    ∀ t < satBasePrems 3 2 5 3,
      cmiBit T (satBasePredHas isConst 3 3 2 5 3 B F eHas sHas sbHas off t) = 0 := by
  intro t ht
  have ht' : t < satBasePrems unifRat3.p unifRat3.q unifRat4.p unifRat4.q := by
    rw [unifRat3_p, unifRat3_q, unifRat4_p, unifRat4_q]; exact ht
  have hoff' : off + satBaseVars isConst 3 unifRat3.p unifRat3.q unifRat4.p unifRat4.q ≤ nv := by
    rw [unifRat3_p, unifRat3_q, unifRat4_p, unifRat4_q]; exact hoff
  have hsat := mkSatBaseSlot_sat T e p₀ hpmf isConst 3 unifRat3 unifRat4 (by decide) S Sbar
    B F eHas sHas sbHas B₀ E₀ V₀ Vb₀ F₀ hBc hSB off hoff' hRB hRF hRE hRS hRSb
    (matchesBlock_cast hm) t ht'
  rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by
    rw [unifRat3_p, unifRat3_q, unifRat4_p, unifRat4_q]

private noncomputable def mkSatBaseSlot105 {Ω₀ αB αE αV αVb αF : Type} [Fintype Ω₀]
    [Fintype αB] [Fintype αE] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    (p₀ : PMF Ω₀) (isConst : Bool) (S Sbar : Finset (Fin k))
    (B₀ : Ω₀ → αB) (E₀ : Ω₀ → αE) (V₀ : Ω₀ → Fin k → αV) (Vb₀ : Ω₀ → Fin k → αVb)
    (F₀ : Ω₀ → αF) (hBc : supportCardRV p₀ B₀ = 2)
    (hSB : predSatBase p₀ B₀ 105 unifRat105 unifRat106 S Sbar E₀ V₀ Vb₀ F₀) :
    SlotBlock Ω₀ (satBaseVars isConst 105 114 17 47 7)
      (satBaseBoundAt isConst 105 114 17 47 7) :=
  castSlot (by rw [unifRat105_p, unifRat105_q, unifRat106_p, unifRat106_q])
    (fun _ _ ↦ by rw [unifRat105_p, unifRat105_q, unifRat106_p, unifRat106_q])
    (mkSatBaseSlot p₀ isConst 105 unifRat105 unifRat106 (by decide) S Sbar
      B₀ E₀ V₀ Vb₀ F₀ hBc hSB)

private lemma mkSatBaseSlot105_sat {nv : ℕ} {Ω₀ αB αE αV αVb αF : Type} [Fintype Ω₀]
    [Fintype αB] [Fintype αE] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (S Sbar : Finset (Fin k))
    (B F : Blk) (eHas sHas sbHas : ℕ → Bool)
    (B₀ : Ω₀ → αB) (E₀ : Ω₀ → αE) (V₀ : Ω₀ → Fin k → αV) (Vb₀ : Ω₀ → Fin k → αVb)
    (F₀ : Ω₀ → αF) (hBc : supportCardRV p₀ B₀ = 2)
    (hSB : predSatBase p₀ B₀ 105 unifRat105 unifRat106 S Sbar E₀ V₀ Vb₀ F₀)
    (off : ℕ) (hoff : off + satBaseVars isConst 105 114 17 47 7 ≤ nv)
    (hRB : Realizes T e p₀ B B₀) (hRF : Realizes T e p₀ F F₀)
    (hRE : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv eHas) ω₁ = T.proj (boolSet nv eHas) ω₂ ↔ E₀ (e ω₁) = E₀ (e ω₂)))
    (hRS : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv sHas) ω₁ = T.proj (boolSet nv sHas) ω₂ ↔
        maskRV V₀ S (e ω₁) = maskRV V₀ S (e ω₂)))
    (hRSb : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv sbHas) ω₁ = T.proj (boolSet nv sbHas) ω₂ ↔
        maskRV Vb₀ Sbar (e ω₁) = maskRV Vb₀ Sbar (e ω₂)))
    (hm : MatchesBlock T e off (satBaseVars isConst 105 114 17 47 7)
      (mkSatBaseSlot105 p₀ isConst S Sbar B₀ E₀ V₀ Vb₀ F₀ hBc hSB).fn) :
    ∀ t < satBasePrems 114 17 47 7,
      cmiBit T (satBasePredHas isConst 105 114 17 47 7 B F eHas sHas sbHas off t) = 0 := by
  intro t ht
  have ht' : t < satBasePrems unifRat105.p unifRat105.q unifRat106.p unifRat106.q := by
    rw [unifRat105_p, unifRat105_q, unifRat106_p, unifRat106_q]; exact ht
  have hoff' : off + satBaseVars isConst 105
      unifRat105.p unifRat105.q unifRat106.p unifRat106.q ≤ nv := by
    rw [unifRat105_p, unifRat105_q, unifRat106_p, unifRat106_q]; exact hoff
  have hsat := mkSatBaseSlot_sat T e p₀ hpmf isConst 105 unifRat105 unifRat106 (by decide) S Sbar
    B F eHas sHas sbHas B₀ E₀ V₀ Vb₀ F₀ hBc hSB off hoff' hRB hRF hRE hRS hRSb
    (matchesBlock_cast hm) t ht'
  rw [← hsat]; exact cmiBit_congr T fun _ _ _ _ ↦ by
    rw [unifRat105_p, unifRat105_q, unifRat106_p, unifRat106_q]

private noncomputable def mkSlotR4Item {Ω₀ αB αUX αUY αZ αW : Type} [Fintype Ω₀] [Fintype αB]
    [Fintype αUX] [Fintype αUY] [Fintype αZ] [Fintype αW]
    (p₀ : PMF Ω₀) (isConst : Bool) (k : ℕ) (B₀ : Ω₀ → αB) (UX₀ : Ω₀ → αUX)
    (UY₀ : Ω₀ → αUY) (Z₀ : Ω₀ → αZ) (W₀ : Ω₀ → Fin (k + 1) → αW)
    (hBc : supportCardRV p₀ B₀ = 2)
    (hUK_UX : predUnifK p₀ B₀ 2 unifRat2 unifRat3 UX₀)
    (hUK_UY : predUnifK p₀ B₀ 2 unifRat2 unifRat3 UY₀)
    (hUK_Z : predUnifK p₀ B₀ 2 unifRat2 unifRat3 Z₀)
    (hUK_W : ∀ i : Fin (k + 1), predUnifK p₀ B₀ 2 unifRat2 unifRat3 (fun ω ↦ W₀ ω i))
    (idx : Fin (k + 4)) :
    SlotBlock Ω₀ (unifKVars isConst 2 1 2 3 2) (unifKBoundAt isConst 2 1 2 3 2) :=
  if idx.1 = 0 then mkUnifKSlot2 p₀ isConst B₀ UX₀ hBc hUK_UX
  else if idx.1 = 1 then mkUnifKSlot2 p₀ isConst B₀ UY₀ hBc hUK_UY
  else if idx.1 = 2 then mkUnifKSlot2 p₀ isConst B₀ Z₀ hBc hUK_Z
  else mkUnifKSlot2 p₀ isConst B₀ (fun ω ↦ W₀ ω ⟨idx.1 - 3, by omega⟩)
    hBc (hUK_W ⟨idx.1 - 3, by omega⟩)

/-- Witness slot block for register R4 (uniformity of `UX, UY, Z, W` on `B = 1`). -/
noncomputable def mkSlotR4 {Ω₀ αB αUX αUY αZ αW : Type} [Fintype Ω₀] [Fintype αB]
    [Fintype αUX] [Fintype αUY] [Fintype αZ] [Fintype αW]
    (p₀ : PMF Ω₀) (isConst : Bool) (k : ℕ) (B₀ : Ω₀ → αB) (UX₀ : Ω₀ → αUX)
    (UY₀ : Ω₀ → αUY) (Z₀ : Ω₀ → αZ) (W₀ : Ω₀ → Fin (k + 1) → αW)
    (hBc : supportCardRV p₀ B₀ = 2)
    (hUK_UX : predUnifK p₀ B₀ 2 unifRat2 unifRat3 UX₀)
    (hUK_UY : predUnifK p₀ B₀ 2 unifRat2 unifRat3 UY₀)
    (hUK_Z : predUnifK p₀ B₀ 2 unifRat2 unifRat3 Z₀)
    (hUK_W : ∀ i : Fin (k + 1), predUnifK p₀ B₀ 2 unifRat2 unifRat3 (fun ω ↦ W₀ ω i)) :
    SlotBlock Ω₀ ((k + 4) * unifKVars isConst 2 1 2 3 2)
      (arrayBound (unifKVars isConst 2 1 2 3 2) (fun _ ↦ unifKBoundAt isConst 2 1 2 3 2)) :=
  arraySlot (b := fun _ ↦ unifKBoundAt isConst 2 1 2 3 2) (k + 4)
    (unifKVars isConst 2 1 2 3 2)
    (mkSlotR4Item p₀ isConst k B₀ UX₀ UY₀ Z₀ W₀ hBc hUK_UX hUK_UY hUK_Z hUK_W)

private noncomputable def mkSlotR5Item {Ω₀ αB αF αG αV αVb : Type} [Fintype Ω₀] [Fintype αB]
    [Fintype αF] [Fintype αG] [Fintype αV] [Fintype αVb]
    (p₀ : PMF Ω₀) (isConst : Bool) (k : ℕ) (B₀ : Ω₀ → αB) (F₀ : Ω₀ → αF) (G₀ : Ω₀ → αG)
    (V₀ : Ω₀ → Fin (k + 1) → αV) (Vb₀ : Ω₀ → Fin (k + 1) → αVb)
    (hBc : supportCardRV p₀ B₀ = 2)
    (hFlV : ∀ i : Fin (k + 1), predFlip p₀ B₀ F₀ G₀ (fun ω ↦ V₀ ω i))
    (hFlVb : ∀ i : Fin (k + 1), predFlip p₀ B₀ F₀ G₀ (fun ω ↦ Vb₀ ω i))
    (idx : Fin (2 * (k + 1))) :
    SlotBlock Ω₀ (flipVars isConst) (flipBoundAt isConst) :=
  let i : Fin (k + 1) := ⟨idx.1 / 2, by omega⟩
  if idx.1 % 2 = 0 then mkFlipSlot p₀ isConst B₀ F₀ G₀ (fun ω ↦ V₀ ω i) hBc (hFlV i)
  else mkFlipSlot p₀ isConst B₀ F₀ G₀ (fun ω ↦ Vb₀ ω i) hBc (hFlVb i)

/-- Witness slot block for register R5 (`Flip` negation pairs `(V_i, V̄_i)`). -/
noncomputable def mkSlotR5 {Ω₀ αB αF αG αV αVb : Type} [Fintype Ω₀] [Fintype αB]
    [Fintype αF] [Fintype αG] [Fintype αV] [Fintype αVb]
    (p₀ : PMF Ω₀) (isConst : Bool) (k : ℕ) (B₀ : Ω₀ → αB) (F₀ : Ω₀ → αF) (G₀ : Ω₀ → αG)
    (V₀ : Ω₀ → Fin (k + 1) → αV) (Vb₀ : Ω₀ → Fin (k + 1) → αVb)
    (hBc : supportCardRV p₀ B₀ = 2)
    (hFlV : ∀ i : Fin (k + 1), predFlip p₀ B₀ F₀ G₀ (fun ω ↦ V₀ ω i))
    (hFlVb : ∀ i : Fin (k + 1), predFlip p₀ B₀ F₀ G₀ (fun ω ↦ Vb₀ ω i)) :
    SlotBlock Ω₀ (2 * (k + 1) * flipVars isConst)
      (arrayBound (flipVars isConst) (fun _ ↦ flipBoundAt isConst)) :=
  arraySlot (b := fun _ ↦ flipBoundAt isConst) (2 * (k + 1)) (flipVars isConst)
    (mkSlotR5Item p₀ isConst k B₀ F₀ G₀ V₀ Vb₀ hBc hFlV hFlVb)

private noncomputable def mkSlotR6Item {Ω₀ α₁ α₂ γ₁ γ₂ αZ αB αF αV αVb : Type}
    [Fintype Ω₀] [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ]
    [Fintype αB] [Fintype αF] [Fintype αV] [Fintype αVb]
    (p₀ : PMF Ω₀) (isConst : Bool) (k : ℕ)
    (B₀ : Ω₀ → αB) (X₁₀ : Ω₀ → α₁) (X₂₀ : Ω₀ → α₂) (Y₁₀ : Ω₀ → γ₁) (Y₂₀ : Ω₀ → γ₂)
    (Z₀ : Ω₀ → αZ) (V₀ : Ω₀ → Fin (k + 1) → αV) (Vb₀ : Ω₀ → Fin (k + 1) → αVb)
    (F₀ : Ω₀ → αF) (hBc : supportCardRV p₀ B₀ = 2)
    (hS0 : predSatBase p₀ B₀ 2 unifRat2 unifRat3 {Fin.last k} ∅
      (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₁₀ ω, Z₀ ω)) V₀ Vb₀ F₀)
    (hS1 : predSatBase p₀ B₀ 2 unifRat2 unifRat3 {Fin.last k} ∅
      (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀)
    (hS2 : predSatBase p₀ B₀ 2 unifRat2 unifRat3 {Fin.last k} ∅
      (fun ω ↦ (X₁₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀)
    (hS3 : predSatBase p₀ B₀ 2 unifRat2 unifRat3 {Fin.last k} ∅
      (fun ω ↦ (X₂₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀) (idx : Fin 4) :
    SlotBlock Ω₀ (satBaseVars isConst 2 1 2 3 2) (satBaseBoundAt isConst 2 1 2 3 2) :=
  if idx.1 = 0 then
    mkSatBaseSlot2 p₀ isConst {Fin.last k} ∅ B₀
      (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₁₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hS0
  else if idx.1 = 1 then
    mkSatBaseSlot2 p₀ isConst {Fin.last k} ∅ B₀
      (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hS1
  else if idx.1 = 2 then
    mkSatBaseSlot2 p₀ isConst {Fin.last k} ∅ B₀
      (fun ω ↦ (X₁₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hS2
  else
    mkSatBaseSlot2 p₀ isConst {Fin.last k} ∅ B₀
      (fun ω ↦ (X₂₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hS3

/-- Witness slot block for register R6 (grid-direction `Cold` satisfaction clauses). -/
noncomputable def mkSlotR6 {Ω₀ α₁ α₂ γ₁ γ₂ αZ αB αF αV αVb : Type}
    [Fintype Ω₀] [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ]
    [Fintype αB] [Fintype αF] [Fintype αV] [Fintype αVb]
    (p₀ : PMF Ω₀) (isConst : Bool) (k : ℕ)
    (B₀ : Ω₀ → αB) (X₁₀ : Ω₀ → α₁) (X₂₀ : Ω₀ → α₂) (Y₁₀ : Ω₀ → γ₁) (Y₂₀ : Ω₀ → γ₂)
    (Z₀ : Ω₀ → αZ) (V₀ : Ω₀ → Fin (k + 1) → αV) (Vb₀ : Ω₀ → Fin (k + 1) → αVb)
    (F₀ : Ω₀ → αF) (hBc : supportCardRV p₀ B₀ = 2)
    (hS0 : predSatBase p₀ B₀ 2 unifRat2 unifRat3 {Fin.last k} ∅
      (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₁₀ ω, Z₀ ω)) V₀ Vb₀ F₀)
    (hS1 : predSatBase p₀ B₀ 2 unifRat2 unifRat3 {Fin.last k} ∅
      (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀)
    (hS2 : predSatBase p₀ B₀ 2 unifRat2 unifRat3 {Fin.last k} ∅
      (fun ω ↦ (X₁₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀)
    (hS3 : predSatBase p₀ B₀ 2 unifRat2 unifRat3 {Fin.last k} ∅
      (fun ω ↦ (X₂₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀) :
    SlotBlock Ω₀ (4 * satBaseVars isConst 2 1 2 3 2)
      (arrayBound (satBaseVars isConst 2 1 2 3 2) (fun _ ↦ satBaseBoundAt isConst 2 1 2 3 2)) :=
  arraySlot (b := fun _ ↦ satBaseBoundAt isConst 2 1 2 3 2) 4
    (satBaseVars isConst 2 1 2 3 2)
    (mkSlotR6Item p₀ isConst k B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ V₀ Vb₀ F₀ hBc hS0 hS1 hS2 hS3)

private noncomputable def mkSlotR7Item {Ω₀ α₁ α₂ γ₁ γ₂ αZ αB αW αV αVb αF : Type}
    [Fintype Ω₀] [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ]
    [Fintype αB] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF]
    (D : TilingSystem) (p₀ : PMF Ω₀) (isConst : Bool)
    (B₀ : Ω₀ → αB) (X₁₀ : Ω₀ → α₁) (X₂₀ : Ω₀ → α₂) (Y₁₀ : Ω₀ → γ₁) (Y₂₀ : Ω₀ → γ₂)
    (Z₀ : Ω₀ → αZ) (W₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αW)
    (V₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αV) (Vb₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αVb)
    (F₀ : Ω₀ → αF) (hBc : supportCardRV p₀ B₀ = 2)
    (hOt : predOtori' p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀)
    (idx : Fin (8 * (4 * D.numTiles) * (4 * D.numTiles) + 2)) :
    SlotBlock Ω₀ (satBaseVars isConst 3 3 2 5 3) (satBaseBoundAt isConst 3 3 2 5 3) :=
  let k := 4 * D.numTiles
  have hOt' := (predOtori'_def p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp hOt
  if hlt : idx.1 < 8 * k * k then
    let isH := 4 * k * k ≤ idx.1
    let idx' := if isH then idx.1 - 4 * k * k else idx.1
    have h8 : 8 * k * k = 4 * k * k + 4 * k * k := by ring
    have hidx' : idx' < 4 * k * k := by dsimp [idx', isH]; split_ifs <;> omega
    have hk0 : 0 < k := by
      by_contra hk0; have hk0' : k = 0 := by omega
      rw [hk0'] at hidx'; exact absurd hidx' (by simp)
    let j₁ : Fin k := ⟨idx' / (4 * k), by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      calc idx' < 4 * k * k := hidx'
        _ = k * (4 * k) := by ring⟩
    let j₂ : Fin k := ⟨(idx' / 4) % k, Nat.mod_lt _ hk0⟩
    let side := idx' % 4
    if hact : (if isH then !isHorizGroupPair (j₁.1 % 4) (j₂.1 % 4)
        else !isVertGroupPair (j₁.1 % 4) (j₂.1 % 4)) = true then
      if hisH : isH then
        have hpair := hOt'.2.2.2.2.2.2.1 j₁ j₂ (by simpa [hisH] using hact)
        if side = 0 then mkSatBaseSlot3 p₀ isConst ∅ (compl2 j₁ j₂) B₀
          (fun ω ↦ (X₁₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hpair.1
        else if side = 1 then mkSatBaseSlot3 p₀ isConst ∅ (compl2 j₁ j₂) B₀
          (fun ω ↦ (X₂₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hpair.2.1
        else if side = 2 then mkSatBaseSlot3 p₀ isConst (compl2 j₁ j₂) ∅ B₀
          (fun ω ↦ (X₁₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hpair.2.2.1
        else mkSatBaseSlot3 p₀ isConst (compl2 j₁ j₂) ∅ B₀
          (fun ω ↦ (X₂₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hpair.2.2.2
      else
        have hpair := hOt'.2.2.2.2.2.1 j₁ j₂ (by simpa [hisH] using hact)
        if side = 0 then mkSatBaseSlot3 p₀ isConst ∅ (compl2 j₁ j₂) B₀
          (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₁₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hpair.1
        else if side = 1 then mkSatBaseSlot3 p₀ isConst ∅ (compl2 j₁ j₂) B₀
          (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hpair.2.1
        else if side = 2 then mkSatBaseSlot3 p₀ isConst (compl2 j₁ j₂) ∅ B₀
          (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₁₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hpair.2.2.1
        else mkSatBaseSlot3 p₀ isConst (compl2 j₁ j₂) ∅ B₀
          (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hpair.2.2.2
    else dummySlot (satBaseVars isConst 3 3 2 5 3) (satBaseBoundAt isConst 3 3 2 5 3)
      (fun _ _ ↦ satBaseBoundAt_pos isConst 3 3 2 5 3 (by decide) _)
  else
    if idx.1 = 8 * k * k + 1 then
      mkSatBaseSlot3 p₀ isConst {Fin.last k} ∅ B₀
        (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₁₀ ω, Y₂₀ ω)) V₀ Vb₀ F₀ hBc hOt'.2.2.2.2.2.2.2.1
    else
      mkSatBaseSlot3 p₀ isConst ∅ {Fin.last k} B₀
        (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₁₀ ω, Y₂₀ ω)) V₀ Vb₀ F₀ hBc hOt'.2.2.2.2.2.2.2.2

/-- Witness slot block for register R7 (`Otori'` orientation and seam `Cold` clauses). -/
noncomputable def mkSlotR7 {Ω₀ α₁ α₂ γ₁ γ₂ αZ αB αW αV αVb αF : Type}
    [Fintype Ω₀] [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ]
    [Fintype αB] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF]
    (D : TilingSystem) (p₀ : PMF Ω₀) (isConst : Bool)
    (B₀ : Ω₀ → αB) (X₁₀ : Ω₀ → α₁) (X₂₀ : Ω₀ → α₂) (Y₁₀ : Ω₀ → γ₁) (Y₂₀ : Ω₀ → γ₂)
    (Z₀ : Ω₀ → αZ) (W₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αW)
    (V₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αV) (Vb₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αVb)
    (F₀ : Ω₀ → αF) (hBc : supportCardRV p₀ B₀ = 2)
    (hOt : predOtori' p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀) :
    SlotBlock Ω₀ ((8 * (4 * D.numTiles) * (4 * D.numTiles) + 2) * satBaseVars isConst 3 3 2 5 3)
      (arrayBound (satBaseVars isConst 3 3 2 5 3) (fun _ ↦ satBaseBoundAt isConst 3 3 2 5 3)) :=
  arraySlot (b := fun _ ↦ satBaseBoundAt isConst 3 3 2 5 3)
    (8 * (4 * D.numTiles) * (4 * D.numTiles) + 2) (satBaseVars isConst 3 3 2 5 3)
    (mkSlotR7Item D p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀ hBc hOt)

private noncomputable def mkSlotR8Item {Ω₀ α₁ α₂ γ₁ γ₂ αZ αB αW αV αVb αF : Type}
    [Fintype Ω₀] [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ]
    [Fintype αB] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF]
    (D : TilingSystem) (hN0 : 0 < D.numTiles) (p₀ : PMF Ω₀) (isConst : Bool)
    (B₀ : Ω₀ → αB) (X₁₀ : Ω₀ → α₁) (X₂₀ : Ω₀ → α₂) (Y₁₀ : Ω₀ → γ₁) (Y₂₀ : Ω₀ → γ₂)
    (Z₀ : Ω₀ → αZ) (F₀ : Ω₀ → αF) (W₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αW)
    (V₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αV) (Vb₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αVb)
    (hBc : supportCardRV p₀ B₀ = 2)
    (hBody : predTtori'Body D p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀)
    (idx : Fin (6 * D.numTiles ^ 4)) :
    SlotBlock Ω₀ (satBaseVars isConst 105 114 17 47 7)
      (satBaseBoundAt isConst 105 114 17 47 7) :=
  let N := D.numTiles
  let block := idx.1 / (2 * N ^ 4); let rem := idx.1 % (2 * N ^ 4)
  let q := rem / 2; let neg := rem % 2 = 1
  let t0 := q / N ^ 3; let t1 := (q / N ^ 2) % N; let t2 := (q / N) % N; let t3 := q % N
  have hBody' := (predTtori'Body_def D p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp hBody
  if hact : (if h0 : t0 < N then if h1 : t1 < N then if h2 : t2 < N then if h3 : t3 < N then
      if block = 0 then !inD11Quad D ⟨t0, h0⟩ ⟨t1, h1⟩ ⟨t2, h2⟩ ⟨t3, h3⟩
      else if block = 1 then !inD12Quad D ⟨t0, h0⟩ ⟨t1, h1⟩ ⟨t2, h2⟩ ⟨t3, h3⟩
      else !inD21Quad D ⟨t0, h0⟩ ⟨t1, h1⟩ ⟨t2, h2⟩ ⟨t3, h3⟩
    else false else false else false else false) = true then
    have ht0 : t0 < N := by
      dsimp [t0, q]; rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc rem / 2 < N ^ 4 := Nat.div_lt_of_lt_mul (by
            have := Nat.mod_lt idx.1 (show 0 < 2 * N ^ 4 by positivity); omega)
        _ = N * N ^ 3 := by ring
    have ht1 : t1 < N := Nat.mod_lt _ hN0
    have ht2 : t2 < N := Nat.mod_lt _ hN0
    have ht3 : t3 < N := Nat.mod_lt _ hN0
    let S := compl4 (gTile ⟨t0, ht0⟩ 0) (gTile ⟨t1, ht1⟩ 1) (gTile ⟨t2, ht2⟩ 2)
      (gTile ⟨t3, ht3⟩ 3)
    if hb0 : block = 0 then
      have hq := hBody'.2.1 ⟨t0, ht0⟩ ⟨t1, ht1⟩ ⟨t2, ht2⟩ ⟨t3, ht3⟩
        (by simpa [ht0, ht1, ht2, ht3, hb0] using hact)
      if neg then mkSatBaseSlot105 p₀ isConst S ∅ B₀ (fun ω ↦ (X₁₀ ω, Y₁₀ ω, Z₀ ω))
        V₀ Vb₀ F₀ hBc hq.2
      else mkSatBaseSlot105 p₀ isConst ∅ S B₀ (fun ω ↦ (X₁₀ ω, Y₁₀ ω, Z₀ ω))
        V₀ Vb₀ F₀ hBc hq.1
    else if hb1 : block = 1 then
      have hq := hBody'.2.2.1 ⟨t0, ht0⟩ ⟨t1, ht1⟩ ⟨t2, ht2⟩ ⟨t3, ht3⟩
        (by simpa [ht0, ht1, ht2, ht3, hb0, hb1] using hact)
      if neg then mkSatBaseSlot105 p₀ isConst S ∅ B₀ (fun ω ↦ (X₁₀ ω, Y₂₀ ω, Z₀ ω))
        V₀ Vb₀ F₀ hBc hq.2
      else mkSatBaseSlot105 p₀ isConst ∅ S B₀ (fun ω ↦ (X₁₀ ω, Y₂₀ ω, Z₀ ω))
        V₀ Vb₀ F₀ hBc hq.1
    else
      have hq := hBody'.2.2.2 ⟨t0, ht0⟩ ⟨t1, ht1⟩ ⟨t2, ht2⟩ ⟨t3, ht3⟩
        (by simpa [ht0, ht1, ht2, ht3, hb0, hb1] using hact)
      if neg then mkSatBaseSlot105 p₀ isConst S ∅ B₀ (fun ω ↦ (X₂₀ ω, Y₁₀ ω, Z₀ ω))
        V₀ Vb₀ F₀ hBc hq.2
      else mkSatBaseSlot105 p₀ isConst ∅ S B₀ (fun ω ↦ (X₂₀ ω, Y₁₀ ω, Z₀ ω))
        V₀ Vb₀ F₀ hBc hq.1
  else dummySlot (satBaseVars isConst 105 114 17 47 7) (satBaseBoundAt isConst 105 114 17 47 7)
    (fun _ _ ↦ satBaseBoundAt_pos isConst 105 114 17 47 7 (by decide) _)

/-- Witness slot block for register R8 (`Ttori'` tile, seam, and target `Cold` clauses). -/
noncomputable def mkSlotR8 {Ω₀ α₁ α₂ γ₁ γ₂ αZ αB αW αV αVb αF : Type}
    [Fintype Ω₀] [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ]
    [Fintype αB] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF]
    (D : TilingSystem) (hN0 : 0 < D.numTiles) (p₀ : PMF Ω₀) (isConst : Bool)
    (B₀ : Ω₀ → αB) (X₁₀ : Ω₀ → α₁) (X₂₀ : Ω₀ → α₂) (Y₁₀ : Ω₀ → γ₁) (Y₂₀ : Ω₀ → γ₂)
    (Z₀ : Ω₀ → αZ) (F₀ : Ω₀ → αF) (W₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αW)
    (V₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αV) (Vb₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αVb)
    (hBc : supportCardRV p₀ B₀ = 2)
    (hBody : predTtori'Body D p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀) :
    SlotBlock Ω₀ (6 * D.numTiles ^ 4 * satBaseVars isConst 105 114 17 47 7)
      (arrayBound (satBaseVars isConst 105 114 17 47 7)
        (fun _ ↦ satBaseBoundAt isConst 105 114 17 47 7)) :=
  arraySlot (b := fun _ ↦ satBaseBoundAt isConst 105 114 17 47 7) (6 * D.numTiles ^ 4)
    (satBaseVars isConst 105 114 17 47 7)
    (mkSlotR8Item D hN0 p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ F₀ W₀ V₀ Vb₀ hBc hBody)

lemma witness_prems_c2 {nv : ℕ} {Ω₀ αB αUX αUY αZ αW : Type} [Fintype Ω₀] [Fintype αB]
    [Fintype αUX] [Fintype αUY] [Fintype αZ] [Fintype αW]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (wX wY : ℕ)
    (D : TilingSystem) (B₀ : Ω₀ → αB) (UX₀ : Ω₀ → αUX) (UY₀ : Ω₀ → αUY) (Z₀ : Ω₀ → αZ)
    (W₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αW) (hBc : supportCardRV p₀ B₀ = 2)
    (hUK_UX : predUnifK p₀ B₀ 2 unifRat2 unifRat3 UX₀)
    (hUK_UY : predUnifK p₀ B₀ 2 unifRat2 unifRat3 UY₀)
    (hUK_Z : predUnifK p₀ B₀ 2 unifRat2 unifRat3 Z₀)
    (hUK_W : ∀ i : Fin (4 * D.numTiles + 1), predUnifK p₀ B₀ 2 unifRat2 unifRat3 (fun ω ↦ W₀ ω i))
    (hRB : Realizes T e p₀ (aeipR2 isConst wX wY, 1) B₀)
    (hRZ : Realizes T e p₀ (aeipR2 isConst wX wY + 2, 1) Z₀)
    (hRUX : Realizes T e p₀ (aeipR2 isConst wX wY + 3, 1) UX₀)
    (hRUY : Realizes T e p₀ (aeipR2 isConst wX wY + 4, 1) UY₀)
    (hRW : ∀ i : Fin (4 * D.numTiles + 1),
      Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1, 1) (fun ω ↦ W₀ ω i))
    (hr4_end : aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1) +
      (4 * D.numTiles + 4) * unifKVars isConst 2 1 2 3 2 ≤ nv)
    (hmR4 : MatchesBlock T e (aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1))
      ((4 * D.numTiles + 4) * unifKVars isConst 2 1 2 3 2)
      (mkSlotR4 p₀ isConst (4 * D.numTiles) B₀ UX₀ UY₀ Z₀ W₀
        hBc hUK_UX hUK_UY hUK_Z hUK_W).fn)
    (t : ℕ) (ht_lo : 54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) ≤ t)
    (ht_hi : t < 54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2) :
    cmiBit T (aeipPremBit D isConst wX wY t) = 0 := by
  let k := 4 * D.numTiles; let r2 := aeipR2 isConst wX wY
  let r4 := aeipR3 isConst wX wY + 3 * (k + 1)
  let vU2 := unifKVars isConst 2 1 2 3 2; let pU2 := unifKPrems 1 2 3 2
  let c2 := 54 + 2 * (k + 1) + 2 * k * k
  have hpU2 : 0 < pU2 := unifKPrems_pos 1 2 3 2
  have hvU2 : 0 < vU2 := unifKVars_pos isConst 2 1 2 3 2
  have hc2_le : c2 ≤ t := ht_lo
  have htc2 : t < c2 + (k + 4) * pU2 := ht_hi
  let dt := t - c2; let idx := dt / pU2; let lt := dt % pU2
  have hlt_mul : dt < pU2 * (k + 4) := by rw [Nat.mul_comm]; dsimp only [dt]; omega
  have hidx : idx < k + 4 := Nat.div_lt_of_lt_mul hlt_mul
  have hlt : lt < pU2 := Nat.mod_lt _ hpU2
  have hdm : idx * pU2 + lt = t - c2 := by dsimp only [idx, lt, dt]; rw [mul_comm, Nat.div_add_mod]
  have ht_eq : t = c2 + idx * pU2 + lt := by omega
  dsimp only [mkSlotR4] at hmR4
  have hmr := matchesBlock_arraySlot hvU2 hmR4 ⟨idx, hidx⟩
  have hoff : r4 + idx * vU2 + vU2 ≤ nv := calc
    r4 + idx * vU2 + vU2 = r4 + (idx + 1) * vU2 := by ring
    _ ≤ r4 + (k + 4) * vU2 := Nat.add_le_add_left (Nat.mul_le_mul_right _ hidx) _
    _ ≤ nv := hr4_end
  rw [ht_eq, cmiBit_congr T fun s _ j _ ↦ aeipPremBit_c2 D isConst wX wY idx lt s j hidx hlt]
  by_cases hi0 : idx = 0
  · have hfn : (mkSlotR4Item p₀ isConst k B₀ UX₀ UY₀ Z₀ W₀
        hBc hUK_UX hUK_UY hUK_Z hUK_W ⟨idx, hidx⟩).fn =
        (mkUnifKSlot2 p₀ isConst B₀ UX₀ hBc hUK_UX).fn := by
      dsimp only [mkSlotR4Item]; rw [ite_eq_left hi0]
    have hsat := mkUnifKSlot2_sat T e p₀ hpmf isConst (r2, 1) (r2 + 3, 1) B₀ UX₀ hBc hUK_UX
      (r4 + idx * vU2) hoff hRB hRUX (matchesBlock_fn_eq hfn hmr) lt hlt
    refine (cmiBit_congr T fun _ _ _ _ ↦ unifKPredHas_arg_congr rfl ?_ rfl).trans hsat
    rw [ite_eq_left hi0]
  · by_cases hi1 : idx = 1
    · have hfn : (mkSlotR4Item p₀ isConst k B₀ UX₀ UY₀ Z₀ W₀
          hBc hUK_UX hUK_UY hUK_Z hUK_W ⟨idx, hidx⟩).fn =
          (mkUnifKSlot2 p₀ isConst B₀ UY₀ hBc hUK_UY).fn := by
        dsimp only [mkSlotR4Item]; rw [ite_eq_right hi0, ite_eq_left hi1]
      have hsat := mkUnifKSlot2_sat T e p₀ hpmf isConst (r2, 1) (r2 + 4, 1) B₀ UY₀ hBc hUK_UY
        (r4 + idx * vU2) hoff hRB hRUY (matchesBlock_fn_eq hfn hmr) lt hlt
      refine (cmiBit_congr T fun _ _ _ _ ↦ unifKPredHas_arg_congr rfl ?_ rfl).trans hsat
      rw [ite_eq_right hi0, ite_eq_left hi1]
    · by_cases hi2 : idx = 2
      · have hfn : (mkSlotR4Item p₀ isConst k B₀ UX₀ UY₀ Z₀ W₀
            hBc hUK_UX hUK_UY hUK_Z hUK_W ⟨idx, hidx⟩).fn =
            (mkUnifKSlot2 p₀ isConst B₀ Z₀ hBc hUK_Z).fn := by
          dsimp only [mkSlotR4Item]; rw [ite_eq_right hi0, ite_eq_right hi1, ite_eq_left hi2]
        have hsat := mkUnifKSlot2_sat T e p₀ hpmf isConst (r2, 1) (r2 + 2, 1) B₀ Z₀ hBc hUK_Z
          (r4 + idx * vU2) hoff hRB hRZ (matchesBlock_fn_eq hfn hmr) lt hlt
        refine (cmiBit_congr T fun _ _ _ _ ↦ unifKPredHas_arg_congr rfl ?_ rfl).trans hsat
        rw [ite_eq_right hi0, ite_eq_right hi1, ite_eq_left hi2]
      · have hfn : (mkSlotR4Item p₀ isConst k B₀ UX₀ UY₀ Z₀ W₀
            hBc hUK_UX hUK_UY hUK_Z hUK_W ⟨idx, hidx⟩).fn =
            (mkUnifKSlot2 p₀ isConst B₀ (fun ω ↦ W₀ ω ⟨idx - 3, by omega⟩) hBc
              (hUK_W ⟨idx - 3, by omega⟩)).fn := by
          dsimp only [mkSlotR4Item]; rw [ite_eq_right hi0, ite_eq_right hi1, ite_eq_right hi2]
        have hsat := mkUnifKSlot2_sat T e p₀ hpmf isConst (r2, 1)
          (aeipR3 isConst wX wY + 3 * (idx - 3), 1) B₀ (fun ω ↦ W₀ ω ⟨idx - 3, by omega⟩)
          hBc (hUK_W ⟨idx - 3, by omega⟩) (r4 + idx * vU2) hoff hRB (hRW ⟨idx - 3, by omega⟩)
          (matchesBlock_fn_eq hfn hmr) lt hlt
        refine (cmiBit_congr T fun _ _ _ _ ↦ unifKPredHas_arg_congr rfl ?_ rfl).trans hsat
        rw [ite_eq_right hi0, ite_eq_right hi1, ite_eq_right hi2]; rfl

lemma witness_prems_c3 {nv : ℕ} {Ω₀ αB αF αG αV αVb : Type} [Fintype Ω₀] [Fintype αB]
    [Fintype αF] [Fintype αG] [Fintype αV] [Fintype αVb]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (wX wY : ℕ)
    (D : TilingSystem) (B₀ : Ω₀ → αB) (F₀ : Ω₀ → αF) (G₀ : Ω₀ → αG)
    (V₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αV) (Vb₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αVb)
    (hBc : supportCardRV p₀ B₀ = 2)
    (hFlV : ∀ i : Fin (4 * D.numTiles + 1), predFlip p₀ B₀ F₀ G₀ (fun ω ↦ V₀ ω i))
    (hFlVb : ∀ i : Fin (4 * D.numTiles + 1), predFlip p₀ B₀ F₀ G₀ (fun ω ↦ Vb₀ ω i))
    (hRB : Realizes T e p₀ (aeipR2 isConst wX wY, 1) B₀)
    (hRF : Realizes T e p₀ (aeipR2 isConst wX wY + 1, 1) F₀)
    (hRG : Realizes T e p₀ (aeipR2 isConst wX wY + 5, 1) G₀)
    (hRV : ∀ i : Fin (4 * D.numTiles + 1),
      Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 1, 1) (fun ω ↦ V₀ ω i))
    (hRVb : ∀ i : Fin (4 * D.numTiles + 1),
      Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 2, 1) (fun ω ↦ Vb₀ ω i))
    (hr5_end : aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1) +
      (4 * D.numTiles + 4) * unifKVars isConst 2 1 2 3 2 +
      2 * (4 * D.numTiles + 1) * flipVars isConst ≤ nv)
    (hmR5 : MatchesBlock T e (aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1) +
        (4 * D.numTiles + 4) * unifKVars isConst 2 1 2 3 2)
      (2 * (4 * D.numTiles + 1) * flipVars isConst)
      (mkSlotR5 p₀ isConst (4 * D.numTiles) B₀ F₀ G₀ V₀ Vb₀ hBc hFlV hFlVb).fn)
    (t : ℕ) (ht_lo : 54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 ≤ t)
    (ht_hi : t < 54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems) :
    cmiBit T (aeipPremBit D isConst wX wY t) = 0 := by
  let k := 4 * D.numTiles; let r2 := aeipR2 isConst wX wY
  let r5 := aeipR3 isConst wX wY + 3 * (k + 1) + (k + 4) * unifKVars isConst 2 1 2 3 2
  let vFl := flipVars isConst; let pFl := flipPrems
  let c3 := 54 + 2 * (k + 1) + 2 * k * k + (k + 4) * unifKPrems 1 2 3 2
  have hpFl : 0 < pFl := by rw [show pFl = flipPrems from rfl, flipPrems_val]; omega
  have hvFl : 0 < vFl := flipVars_pos isConst
  have hc3_le : c3 ≤ t := ht_lo
  have htc3 : t < c3 + 2 * (k + 1) * pFl := ht_hi
  let dt := t - c3; let idx := dt / pFl; let lt := dt % pFl
  have hlt_mul : dt < pFl * (2 * (k + 1)) := by rw [Nat.mul_comm]; dsimp only [dt]; omega
  have hidx : idx < 2 * (k + 1) := Nat.div_lt_of_lt_mul hlt_mul
  have hlt : lt < pFl := Nat.mod_lt _ hpFl
  have hdm : idx * pFl + lt = t - c3 := by dsimp only [idx, lt, dt]; rw [mul_comm, Nat.div_add_mod]
  have ht_eq : t = c3 + idx * pFl + lt := by omega
  dsimp only [mkSlotR5] at hmR5
  have hmr := matchesBlock_arraySlot hvFl hmR5 ⟨idx, hidx⟩
  have hoff : r5 + idx * vFl + vFl ≤ nv := calc
    r5 + idx * vFl + vFl = r5 + (idx + 1) * vFl := by ring
    _ ≤ r5 + 2 * (k + 1) * vFl := Nat.add_le_add_left (Nat.mul_le_mul_right _ hidx) _
    _ ≤ nv := hr5_end
  rw [ht_eq, cmiBit_congr T fun s _ j _ ↦ aeipPremBit_c3 D isConst wX wY idx lt s j hidx hlt]
  by_cases heven : idx % 2 = 0
  · have hfn : (mkSlotR5Item p₀ isConst k B₀ F₀ G₀ V₀ Vb₀ hBc hFlV hFlVb ⟨idx, hidx⟩).fn =
        (mkFlipSlot p₀ isConst B₀ F₀ G₀ (fun ω ↦ V₀ ω ⟨idx / 2, by omega⟩) hBc
          (hFlV ⟨idx / 2, by omega⟩)).fn := by
      dsimp only [mkSlotR5Item]; rw [ite_eq_left heven]
    have hsat := mkFlipSlot_sat T e p₀ hpmf isConst (r2, 1) (r2 + 1, 1) (r2 + 5, 1)
      (aeipR3 isConst wX wY + 3 * (idx / 2) + 1, 1) B₀ F₀ G₀
      (fun ω ↦ V₀ ω ⟨idx / 2, by omega⟩) hBc (hFlV ⟨idx / 2, by omega⟩) (r5 + idx * vFl)
      hoff hRB hRF hRG (hRV ⟨idx / 2, by omega⟩) (matchesBlock_fn_eq hfn hmr) lt hlt
    refine (cmiBit_congr T fun _ _ _ _ ↦ flipPredHas_arg_congr rfl rfl rfl ?_ rfl).trans hsat
    rw [ite_eq_left heven]; rfl
  · have hfn : (mkSlotR5Item p₀ isConst k B₀ F₀ G₀ V₀ Vb₀ hBc hFlV hFlVb ⟨idx, hidx⟩).fn =
        (mkFlipSlot p₀ isConst B₀ F₀ G₀ (fun ω ↦ Vb₀ ω ⟨idx / 2, by omega⟩) hBc
          (hFlVb ⟨idx / 2, by omega⟩)).fn := by
      dsimp only [mkSlotR5Item]; rw [ite_eq_right heven]
    have hsat := mkFlipSlot_sat T e p₀ hpmf isConst (r2, 1) (r2 + 1, 1) (r2 + 5, 1)
      (aeipR3 isConst wX wY + 3 * (idx / 2) + 2, 1) B₀ F₀ G₀
      (fun ω ↦ Vb₀ ω ⟨idx / 2, by omega⟩) hBc (hFlVb ⟨idx / 2, by omega⟩) (r5 + idx * vFl)
      hoff hRB hRF hRG (hRVb ⟨idx / 2, by omega⟩) (matchesBlock_fn_eq hfn hmr) lt hlt
    refine (cmiBit_congr T fun _ _ _ _ ↦ flipPredHas_arg_congr rfl rfl rfl ?_ rfl).trans hsat
    rw [ite_eq_right heven]; rfl

lemma witness_prems_c4 {nv : ℕ} {Ω₀ α₁ α₂ γ₁ γ₂ αZ αB αF αV αVb : Type}
    [Fintype Ω₀] [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ]
    [Fintype αB] [Fintype αF] [Fintype αV] [Fintype αVb]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (wX wY : ℕ)
    (D : TilingSystem) (B₀ : Ω₀ → αB) (X₁₀ : Ω₀ → α₁) (X₂₀ : Ω₀ → α₂) (Y₁₀ : Ω₀ → γ₁)
    (Y₂₀ : Ω₀ → γ₂) (Z₀ : Ω₀ → αZ) (V₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αV)
    (Vb₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αVb) (F₀ : Ω₀ → αF)
    (hBc : supportCardRV p₀ B₀ = 2)
    (hS0 : predSatBase p₀ B₀ 2 unifRat2 unifRat3 {Fin.last (4 * D.numTiles)} ∅
      (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₁₀ ω, Z₀ ω)) V₀ Vb₀ F₀)
    (hS1 : predSatBase p₀ B₀ 2 unifRat2 unifRat3 {Fin.last (4 * D.numTiles)} ∅
      (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀)
    (hS2 : predSatBase p₀ B₀ 2 unifRat2 unifRat3 {Fin.last (4 * D.numTiles)} ∅
      (fun ω ↦ (X₁₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀)
    (hS3 : predSatBase p₀ B₀ 2 unifRat2 unifRat3 {Fin.last (4 * D.numTiles)} ∅
      (fun ω ↦ (X₂₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀)
    (hRX1 : Realizes T e p₀ (0, aeipXW isConst wX) X₁₀)
    (hRX2 : Realizes T e p₀ (aeipXW isConst wX, aeipXW isConst wX) X₂₀)
    (hRY1 : Realizes T e p₀ (aeipR1 isConst wX, aeipYW isConst wY) Y₁₀)
    (hRY2 : Realizes T e p₀ (aeipR1 isConst wX + aeipYW isConst wY, aeipYW isConst wY) Y₂₀)
    (hRB : Realizes T e p₀ (aeipR2 isConst wX wY, 1) B₀)
    (hRF : Realizes T e p₀ (aeipR2 isConst wX wY + 1, 1) F₀)
    (hRZ : Realizes T e p₀ (aeipR2 isConst wX wY + 2, 1) Z₀)
    (hRV : ∀ i : Fin (4 * D.numTiles + 1),
      Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 1, 1) (fun ω ↦ V₀ ω i))
    (hr6_end : aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1) +
      (4 * D.numTiles + 4) * unifKVars isConst 2 1 2 3 2 +
      2 * (4 * D.numTiles + 1) * flipVars isConst + 4 * satBaseVars isConst 2 1 2 3 2 ≤ nv)
    (hmR6 : MatchesBlock T e (aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1) +
        (4 * D.numTiles + 4) * unifKVars isConst 2 1 2 3 2 +
        2 * (4 * D.numTiles + 1) * flipVars isConst)
      (4 * satBaseVars isConst 2 1 2 3 2)
      (mkSlotR6 p₀ isConst (4 * D.numTiles) B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ V₀ Vb₀ F₀
        hBc hS0 hS1 hS2 hS3).fn)
    (t : ℕ) (ht_lo : 54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems ≤ t)
    (ht_hi : t < 54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
      4 * satBasePrems 1 2 3 2) :
    cmiBit T (aeipPremBit D isConst wX wY t) = 0 := by
  let k := 4 * D.numTiles; let r2 := aeipR2 isConst wX wY
  let r6 := aeipR3 isConst wX wY + 3 * (k + 1) + (k + 4) * unifKVars isConst 2 1 2 3 2 +
    2 * (k + 1) * flipVars isConst
  let vS2 := satBaseVars isConst 2 1 2 3 2; let pS2 := satBasePrems 1 2 3 2
  let c4 := 54 + 2 * (k + 1) + 2 * k * k + (k + 4) * unifKPrems 1 2 3 2 +
    2 * (k + 1) * flipPrems
  have hpS2 : 0 < pS2 := satBasePrems_pos 1 2 3 2
  have hvS2 : 0 < vS2 := satBaseVars_pos isConst 2 1 2 3 2
  have hc4_le : c4 ≤ t := ht_lo
  have htc4 : t < c4 + 4 * pS2 := ht_hi
  let dt := t - c4; let idx := dt / pS2; let lt := dt % pS2
  have hlt_mul : dt < pS2 * 4 := by rw [Nat.mul_comm]; dsimp only [dt]; omega
  have hidx : idx < 4 := Nat.div_lt_of_lt_mul hlt_mul
  have hlt : lt < pS2 := Nat.mod_lt _ hpS2
  have hdm : idx * pS2 + lt = t - c4 := by dsimp only [idx, lt, dt]; rw [mul_comm, Nat.div_add_mod]
  have ht_eq : t = c4 + idx * pS2 + lt := by omega
  dsimp only [mkSlotR6] at hmR6
  have hmr := matchesBlock_arraySlot hvS2 hmR6 ⟨idx, hidx⟩
  have hoff : r6 + idx * vS2 + vS2 ≤ nv := calc
    r6 + idx * vS2 + vS2 = r6 + (idx + 1) * vS2 := by ring
    _ ≤ r6 + 4 * vS2 := Nat.add_le_add_left (Nat.mul_le_mul_right _ hidx) _
    _ ≤ nv := hr6_end
  have hreg4 : aeipR3 isConst wX wY + 3 * (k + 1) ≤ nv := by
    have h0 : aeipR3 isConst wX wY + 3 * (k + 1) ≤ r6 := by
      dsimp only [r6]; omega
    exact h0.trans (Nat.le_trans (Nat.le_add_right _ _) hr6_end)
  have hcLast : ∀ x : Fin (k + 1),
      x ∈ ({Fin.last k} : Finset (Fin (k + 1))) ↔ decide (x.1 = k) = true :=
    fun x ↦ by simp [Fin.ext_iff]
  have hRS := realizes_VFilter T e p₀ isConst wX wY hreg4 V₀ hRV {Fin.last k}
    (fun x ↦ decide (x = k)) hcLast
  have hRSb : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv (fun _ ↦ false)) ω₁ = T.proj (boolSet nv (fun _ ↦ false)) ω₂ ↔
        maskRV Vb₀ ∅ (e ω₁) = maskRV Vb₀ ∅ (e ω₂)) := fun _ _ _ _ ↦ by
    rw [boolSet_false nv]; exact iff_of_true (Subsingleton.elim _ _) (funext fun x ↦ by simp)
  rw [ht_eq, cmiBit_congr T fun s _ j _ ↦ aeipPremBit_c4 D isConst wX wY idx lt s j hidx hlt]
  have hidx4 : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := nat_lt4_cases idx hidx
  rcases hidx4 with hi | hi | hi | hi
  · have hfn : (mkSlotR6Item p₀ isConst k B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ V₀ Vb₀ F₀
        hBc hS0 hS1 hS2 hS3 ⟨idx, hidx⟩).fn =
        (mkSatBaseSlot2 p₀ isConst {Fin.last k} ∅ B₀
          (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₁₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hS0).fn := by
      dsimp only [mkSlotR6Item]; rw [ite_eq_left hi]
    have hRE : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
        (T.proj (boolSet nv (aeipEHas isConst wX wY true true true false true)) ω₁ =
          T.proj (boolSet nv (aeipEHas isConst wX wY true true true false true)) ω₂ ↔
          (X₁₀ (e ω₁), X₂₀ (e ω₁), Y₁₀ (e ω₁), Z₀ (e ω₁)) =
            (X₁₀ (e ω₂), X₂₀ (e ω₂), Y₁₀ (e ω₂), Z₀ (e ω₂))) := fun ω₁ ω₂ h1 h2 ↦ by
      rw [realizes_EHas T e p₀ isConst wX wY X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀
        hRX1 hRX2 hRY1 hRY2 hRZ true true true false true h1 h2]
      simp [Prod.mk.injEq]
    have hsat := mkSatBaseSlot2_sat T e p₀ hpmf isConst {Fin.last k} ∅ (r2, 1) (r2 + 1, 1) _ _ _
      B₀ _ V₀ Vb₀ F₀ hBc hS0 (r6 + idx * vS2) hoff hRB hRF hRE hRS hRSb
      (matchesBlock_fn_eq hfn hmr) lt hlt
    refine (cmiBit_congr T fun _ _ _ _ ↦
      satBasePredHas_arg_congr rfl rfl ?_ rfl rfl rfl).trans hsat
    rw [ite_eq_left hi]
  · have hfn : (mkSlotR6Item p₀ isConst k B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ V₀ Vb₀ F₀
        hBc hS0 hS1 hS2 hS3 ⟨idx, hidx⟩).fn =
        (mkSatBaseSlot2 p₀ isConst {Fin.last k} ∅ B₀
          (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hS1).fn := by
      dsimp only [mkSlotR6Item]; rw [ite_eq_right (by omega), ite_eq_left hi]
    have hRE : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
        (T.proj (boolSet nv (aeipEHas isConst wX wY true true false true true)) ω₁ =
          T.proj (boolSet nv (aeipEHas isConst wX wY true true false true true)) ω₂ ↔
          (X₁₀ (e ω₁), X₂₀ (e ω₁), Y₂₀ (e ω₁), Z₀ (e ω₁)) =
            (X₁₀ (e ω₂), X₂₀ (e ω₂), Y₂₀ (e ω₂), Z₀ (e ω₂))) := fun ω₁ ω₂ h1 h2 ↦ by
      rw [realizes_EHas T e p₀ isConst wX wY X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀
        hRX1 hRX2 hRY1 hRY2 hRZ true true false true true h1 h2]
      simp [Prod.mk.injEq]
    have hsat := mkSatBaseSlot2_sat T e p₀ hpmf isConst {Fin.last k} ∅ (r2, 1) (r2 + 1, 1) _ _ _
      B₀ _ V₀ Vb₀ F₀ hBc hS1 (r6 + idx * vS2) hoff hRB hRF hRE hRS hRSb
      (matchesBlock_fn_eq hfn hmr) lt hlt
    refine (cmiBit_congr T fun _ _ _ _ ↦
      satBasePredHas_arg_congr rfl rfl ?_ rfl rfl rfl).trans hsat
    rw [ite_eq_right (by omega), ite_eq_left hi]
  · have hfn : (mkSlotR6Item p₀ isConst k B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ V₀ Vb₀ F₀
        hBc hS0 hS1 hS2 hS3 ⟨idx, hidx⟩).fn =
        (mkSatBaseSlot2 p₀ isConst {Fin.last k} ∅ B₀
          (fun ω ↦ (X₁₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hS2).fn := by
      dsimp only [mkSlotR6Item]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi]
    have hRE : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
        (T.proj (boolSet nv (aeipEHas isConst wX wY true false true true true)) ω₁ =
          T.proj (boolSet nv (aeipEHas isConst wX wY true false true true true)) ω₂ ↔
          (X₁₀ (e ω₁), Y₁₀ (e ω₁), Y₂₀ (e ω₁), Z₀ (e ω₁)) =
            (X₁₀ (e ω₂), Y₁₀ (e ω₂), Y₂₀ (e ω₂), Z₀ (e ω₂))) := fun ω₁ ω₂ h1 h2 ↦ by
      rw [realizes_EHas T e p₀ isConst wX wY X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀
        hRX1 hRX2 hRY1 hRY2 hRZ true false true true true h1 h2]
      simp [Prod.mk.injEq]
    have hsat := mkSatBaseSlot2_sat T e p₀ hpmf isConst {Fin.last k} ∅ (r2, 1) (r2 + 1, 1) _ _ _
      B₀ _ V₀ Vb₀ F₀ hBc hS2 (r6 + idx * vS2) hoff hRB hRF hRE hRS hRSb
      (matchesBlock_fn_eq hfn hmr) lt hlt
    refine (cmiBit_congr T fun _ _ _ _ ↦
      satBasePredHas_arg_congr rfl rfl ?_ rfl rfl rfl).trans hsat
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi]
  · have hfn : (mkSlotR6Item p₀ isConst k B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ V₀ Vb₀ F₀
        hBc hS0 hS1 hS2 hS3 ⟨idx, hidx⟩).fn =
        (mkSatBaseSlot2 p₀ isConst {Fin.last k} ∅ B₀
          (fun ω ↦ (X₂₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hS3).fn := by
      dsimp only [mkSlotR6Item]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have hRE : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
        (T.proj (boolSet nv (aeipEHas isConst wX wY false true true true true)) ω₁ =
          T.proj (boolSet nv (aeipEHas isConst wX wY false true true true true)) ω₂ ↔
          (X₂₀ (e ω₁), Y₁₀ (e ω₁), Y₂₀ (e ω₁), Z₀ (e ω₁)) =
            (X₂₀ (e ω₂), Y₁₀ (e ω₂), Y₂₀ (e ω₂), Z₀ (e ω₂))) := fun ω₁ ω₂ h1 h2 ↦ by
      rw [realizes_EHas T e p₀ isConst wX wY X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀
        hRX1 hRX2 hRY1 hRY2 hRZ false true true true true h1 h2]
      simp [Prod.mk.injEq]
    have hsat := mkSatBaseSlot2_sat T e p₀ hpmf isConst {Fin.last k} ∅ (r2, 1) (r2 + 1, 1) _ _ _
      B₀ _ V₀ Vb₀ F₀ hBc hS3 (r6 + idx * vS2) hoff hRB hRF hRE hRS hRSb
      (matchesBlock_fn_eq hfn hmr) lt hlt
    refine (cmiBit_congr T fun _ _ _ _ ↦
      satBasePredHas_arg_congr rfl rfl ?_ rfl rfl rfl).trans hsat
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma emptyFilter_realizes {nv : ℕ} {Ω₀ α : Type*} (T : JointDiscreteTuple nv)
    (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀) {k : ℕ} (V₀ : Ω₀ → Fin (k + 1) → α) :
    ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv (fun _ ↦ false)) ω₁ = T.proj (boolSet nv (fun _ ↦ false)) ω₂ ↔
        maskRV V₀ ∅ (e ω₁) = maskRV V₀ ∅ (e ω₂)) := fun _ _ _ _ ↦ by
  rw [boolSet_false nv]; exact iff_of_true (Subsingleton.elim _ _) (funext fun x ↦ by simp)

private lemma witness_prems_c5_pair {nv : ℕ} {Ω₀ α₁ α₂ γ₁ γ₂ αZ αB αW αV αVb αF : Type}
    [Fintype Ω₀] [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ]
    [Fintype αB] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (wX wY : ℕ)
    (D : TilingSystem) (B₀ : Ω₀ → αB) (X₁₀ : Ω₀ → α₁) (X₂₀ : Ω₀ → α₂) (Y₁₀ : Ω₀ → γ₁)
    (Y₂₀ : Ω₀ → γ₂) (Z₀ : Ω₀ → αZ) (W₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αW)
    (V₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αV) (Vb₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αVb)
    (F₀ : Ω₀ → αF) (hBc : supportCardRV p₀ B₀ = 2)
    (hOt : predOtori' p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀)
    (hRX1 : Realizes T e p₀ (0, aeipXW isConst wX) X₁₀)
    (hRX2 : Realizes T e p₀ (aeipXW isConst wX, aeipXW isConst wX) X₂₀)
    (hRY1 : Realizes T e p₀ (aeipR1 isConst wX, aeipYW isConst wY) Y₁₀)
    (hRY2 : Realizes T e p₀ (aeipR1 isConst wX + aeipYW isConst wY, aeipYW isConst wY) Y₂₀)
    (hRB : Realizes T e p₀ (aeipR2 isConst wX wY, 1) B₀)
    (hRF : Realizes T e p₀ (aeipR2 isConst wX wY + 1, 1) F₀)
    (hRZ : Realizes T e p₀ (aeipR2 isConst wX wY + 2, 1) Z₀)
    (hRV : ∀ i : Fin (4 * D.numTiles + 1),
      Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 1, 1) (fun ω ↦ V₀ ω i))
    (hRVb : ∀ i : Fin (4 * D.numTiles + 1),
      Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 2, 1) (fun ω ↦ Vb₀ ω i))
    (hreg4 : aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1) ≤ nv)
    (idx : ℕ) (hidx : idx < 8 * (4 * D.numTiles) * (4 * D.numTiles) + 2)
    (hlt8 : idx < 8 * (4 * D.numTiles) * (4 * D.numTiles))
    (lt : ℕ) (hlt : lt < satBasePrems 3 2 5 3)
    (off : ℕ) (hoff : off + satBaseVars isConst 3 3 2 5 3 ≤ nv)
    (hmr : MatchesBlock T e off (satBaseVars isConst 3 3 2 5 3)
      (mkSlotR7Item D p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀ hBc hOt ⟨idx, hidx⟩).fn) :
    let k := 4 * D.numTiles; let r2 := aeipR2 isConst wX wY
    let isH := 4 * k * k ≤ idx; let idx' := if isH then idx - 4 * k * k else idx
    let j₁ := idx' / (4 * k); let j₂ := (idx' / 4) % k; let side := idx' % 4
    let active := if isH then !isHorizGroupPair (j₁ % 4) (j₂ % 4)
      else !isVertGroupPair (j₁ % 4) (j₂ % 4)
    cmiBit T (fun s j ↦ if active then
        let c2Has := fun x : ℕ ↦ decide (x ≠ j₁ ∧ x ≠ j₂)
        let sHas := if side < 2 then fun _ ↦ false else aeipVFilter D.numTiles isConst wX wY c2Has
        let sbHas := if side < 2 then aeipVbFilter D.numTiles isConst wX wY c2Has else fun _ ↦ false
        let eHas :=
          if isH then
            if side % 2 = 0 then aeipEHas isConst wX wY true false true true true
            else aeipEHas isConst wX wY false true true true true
          else
            if side % 2 = 0 then aeipEHas isConst wX wY true true true false true
            else aeipEHas isConst wX wY true true false true true
        satBasePredHas isConst 3 3 2 5 3 (r2, 1) (r2 + 1, 1) eHas sHas sbHas off lt s j
      else false) = 0 := by
  let k := 4 * D.numTiles; let r2 := aeipR2 isConst wX wY
  let isH := 4 * k * k ≤ idx; let idx' := if isH then idx - 4 * k * k else idx
  have h8 : 8 * k * k = 4 * k * k + 4 * k * k := by ring
  have hidx' : idx' < 4 * k * k := by
    dsimp only [idx', isH]
    by_cases hle : 4 * k * k ≤ idx
    · rw [ite_eq_left hle]; have hlt8' : idx < 8 * k * k := hlt8; omega
    · rw [ite_eq_right hle]; omega
  have hk0 : 0 < k := by
    by_contra hk0; have hk0' : k = 0 := by omega
    rw [hk0'] at hidx'; exact absurd hidx' (by simp)
  let j₁ : Fin k := ⟨idx' / (4 * k), by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; calc idx' < 4 * k * k := hidx'
      _ = k * (4 * k) := by ring⟩
  let j₂ : Fin k := ⟨(idx' / 4) % k, Nat.mod_lt _ hk0⟩
  let side := idx' % 4
  have hside : side < 4 := Nat.mod_lt _ (by decide)
  have hOt' := (predOtori'_def p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp hOt
  have hRS_mt := emptyFilter_realizes T e p₀ V₀
  have hRSb_mt := emptyFilter_realizes T e p₀ Vb₀
  by_cases hact : (if isH then !isHorizGroupPair (j₁.1 % 4) (j₂.1 % 4)
      else !isVertGroupPair (j₁.1 % 4) (j₂.1 % 4)) = true
  · let c2Has := fun x : ℕ ↦ decide (x ≠ j₁.1 ∧ x ≠ j₂.1)
    have hc2 : ∀ x : Fin (k + 1), x ∈ compl2 j₁ j₂ ↔ c2Has x.1 = true := fun x ↦ by
      rw [compl2_def]; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or, c2Has, decide_eq_true_eq, Fin.ext_iff,
        Fin.val_castSucc]
    have hRS_c2 := realizes_VFilter T e p₀ isConst wX wY hreg4 V₀ hRV (compl2 j₁ j₂) c2Has hc2
    have hRSb_c2 := realizes_VbFilter T e p₀ isConst wX wY hreg4 Vb₀ hRVb
      (compl2 j₁ j₂) c2Has hc2
    by_cases hisH : isH
    · have hpair := hOt'.2.2.2.2.2.2.1 j₁ j₂ (by simpa [hisH] using hact)
      have hRE0 : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
          (T.proj (boolSet nv (aeipEHas isConst wX wY true false true true true)) ω₁ =
            T.proj (boolSet nv (aeipEHas isConst wX wY true false true true true)) ω₂ ↔
            (X₁₀ (e ω₁), Y₁₀ (e ω₁), Y₂₀ (e ω₁), Z₀ (e ω₁)) =
              (X₁₀ (e ω₂), Y₁₀ (e ω₂), Y₂₀ (e ω₂), Z₀ (e ω₂))) := fun ω₁ ω₂ h1 h2 ↦ by
        rw [realizes_EHas T e p₀ isConst wX wY X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀
          hRX1 hRX2 hRY1 hRY2 hRZ true false true true true h1 h2]
        simp [Prod.mk.injEq]
      have hRE1 : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
          (T.proj (boolSet nv (aeipEHas isConst wX wY false true true true true)) ω₁ =
            T.proj (boolSet nv (aeipEHas isConst wX wY false true true true true)) ω₂ ↔
            (X₂₀ (e ω₁), Y₁₀ (e ω₁), Y₂₀ (e ω₁), Z₀ (e ω₁)) =
              (X₂₀ (e ω₂), Y₁₀ (e ω₂), Y₂₀ (e ω₂), Z₀ (e ω₂))) := fun ω₁ ω₂ h1 h2 ↦ by
        rw [realizes_EHas T e p₀ isConst wX wY X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀
          hRX1 hRX2 hRY1 hRY2 hRZ false true true true true h1 h2]
        simp [Prod.mk.injEq]
      have hside4 : side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by dsimp only [side]; omega
      rcases hside4 with hs | hs | hs | hs
      · have hs2 : side < 2 := by omega
        have hmod : side % 2 = 0 := by omega
        have hfn : (mkSlotR7Item D p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀
            hBc hOt ⟨idx, hidx⟩).fn =
            (mkSatBaseSlot3 p₀ isConst ∅ (compl2 j₁ j₂) B₀
              (fun ω ↦ (X₁₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hpair.1).fn := by
          dsimp only [mkSlotR7Item]; rw [dite_eq_left hlt8]
          rw [dite_eq_left hact, dite_eq_left hisH, ite_eq_left hs]
        have hsat := mkSatBaseSlot3_sat T e p₀ hpmf isConst ∅ (compl2 j₁ j₂) (r2, 1) (r2 + 1, 1)
          _ _ _ B₀ _ V₀ Vb₀ F₀ hBc hpair.1 off hoff hRB hRF hRE0 hRS_mt hRSb_c2
          (matchesBlock_fn_eq hfn hmr) lt hlt
        refine (cmiBit_congr T fun _ _ _ _ ↦ ?_).trans hsat
        rw [ite_eq_left hact]
        exact satBasePredHas_arg_congr rfl rfl (by rw [ite_eq_left hisH, ite_eq_left hmod])
          (by rw [ite_eq_left hs2]) (by rw [ite_eq_left hs2]) rfl
      · have hs2 : side < 2 := by omega
        have hmod : ¬ side % 2 = 0 := by omega
        have hs0 : ¬ side = 0 := by omega
        have hfn : (mkSlotR7Item D p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀
            hBc hOt ⟨idx, hidx⟩).fn =
            (mkSatBaseSlot3 p₀ isConst ∅ (compl2 j₁ j₂) B₀
              (fun ω ↦ (X₂₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hpair.2.1).fn := by
          dsimp only [mkSlotR7Item]; rw [dite_eq_left hlt8]
          rw [dite_eq_left hact, dite_eq_left hisH, ite_eq_right hs0, ite_eq_left hs]
        have hsat := mkSatBaseSlot3_sat T e p₀ hpmf isConst ∅ (compl2 j₁ j₂) (r2, 1) (r2 + 1, 1)
          _ _ _ B₀ _ V₀ Vb₀ F₀ hBc hpair.2.1 off hoff hRB hRF hRE1 hRS_mt hRSb_c2
          (matchesBlock_fn_eq hfn hmr) lt hlt
        refine (cmiBit_congr T fun _ _ _ _ ↦ ?_).trans hsat
        rw [ite_eq_left hact]
        exact satBasePredHas_arg_congr rfl rfl (by rw [ite_eq_left hisH, ite_eq_right hmod])
          (by rw [ite_eq_left hs2]) (by rw [ite_eq_left hs2]) rfl
      · have hs2 : ¬ side < 2 := by omega
        have hmod : side % 2 = 0 := by omega
        have hs0 : ¬ side = 0 := by omega
        have hs1 : ¬ side = 1 := by omega
        have hfn : (mkSlotR7Item D p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀
            hBc hOt ⟨idx, hidx⟩).fn =
            (mkSatBaseSlot3 p₀ isConst (compl2 j₁ j₂) ∅ B₀
              (fun ω ↦ (X₁₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hpair.2.2.1).fn := by
          dsimp only [mkSlotR7Item]; rw [dite_eq_left hlt8]
          rw [dite_eq_left hact, dite_eq_left hisH]
          rw [ite_eq_right hs0, ite_eq_right hs1, ite_eq_left hs]
        have hsat := mkSatBaseSlot3_sat T e p₀ hpmf isConst (compl2 j₁ j₂) ∅ (r2, 1) (r2 + 1, 1)
          _ _ _ B₀ _ V₀ Vb₀ F₀ hBc hpair.2.2.1 off hoff hRB hRF hRE0 hRS_c2 hRSb_mt
          (matchesBlock_fn_eq hfn hmr) lt hlt
        refine (cmiBit_congr T fun _ _ _ _ ↦ ?_).trans hsat
        rw [ite_eq_left hact]
        exact satBasePredHas_arg_congr rfl rfl (by rw [ite_eq_left hisH, ite_eq_left hmod])
          (by rw [ite_eq_right hs2]) (by rw [ite_eq_right hs2]) rfl
      · have hs2 : ¬ side < 2 := by omega
        have hmod : ¬ side % 2 = 0 := by omega
        have hs0 : ¬ side = 0 := by omega
        have hs1 : ¬ side = 1 := by omega
        have hs2' : ¬ side = 2 := by omega
        have hfn : (mkSlotR7Item D p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀
            hBc hOt ⟨idx, hidx⟩).fn =
            (mkSatBaseSlot3 p₀ isConst (compl2 j₁ j₂) ∅ B₀
              (fun ω ↦ (X₂₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hpair.2.2.2).fn := by
          dsimp only [mkSlotR7Item]; rw [dite_eq_left hlt8]
          rw [dite_eq_left hact, dite_eq_left hisH]
          rw [ite_eq_right hs0, ite_eq_right hs1, ite_eq_right hs2']
        have hsat := mkSatBaseSlot3_sat T e p₀ hpmf isConst (compl2 j₁ j₂) ∅ (r2, 1) (r2 + 1, 1)
          _ _ _ B₀ _ V₀ Vb₀ F₀ hBc hpair.2.2.2 off hoff hRB hRF hRE1 hRS_c2 hRSb_mt
          (matchesBlock_fn_eq hfn hmr) lt hlt
        refine (cmiBit_congr T fun _ _ _ _ ↦ ?_).trans hsat
        rw [ite_eq_left hact]
        exact satBasePredHas_arg_congr rfl rfl (by rw [ite_eq_left hisH, ite_eq_right hmod])
          (by rw [ite_eq_right hs2]) (by rw [ite_eq_right hs2]) rfl
    · have hpair := hOt'.2.2.2.2.2.1 j₁ j₂ (by simpa [hisH] using hact)
      have hRE0 : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
          (T.proj (boolSet nv (aeipEHas isConst wX wY true true true false true)) ω₁ =
            T.proj (boolSet nv (aeipEHas isConst wX wY true true true false true)) ω₂ ↔
            (X₁₀ (e ω₁), X₂₀ (e ω₁), Y₁₀ (e ω₁), Z₀ (e ω₁)) =
              (X₁₀ (e ω₂), X₂₀ (e ω₂), Y₁₀ (e ω₂), Z₀ (e ω₂))) := fun ω₁ ω₂ h1 h2 ↦ by
        rw [realizes_EHas T e p₀ isConst wX wY X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀
          hRX1 hRX2 hRY1 hRY2 hRZ true true true false true h1 h2]
        simp [Prod.mk.injEq]
      have hRE1 : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
          (T.proj (boolSet nv (aeipEHas isConst wX wY true true false true true)) ω₁ =
            T.proj (boolSet nv (aeipEHas isConst wX wY true true false true true)) ω₂ ↔
            (X₁₀ (e ω₁), X₂₀ (e ω₁), Y₂₀ (e ω₁), Z₀ (e ω₁)) =
              (X₁₀ (e ω₂), X₂₀ (e ω₂), Y₂₀ (e ω₂), Z₀ (e ω₂))) := fun ω₁ ω₂ h1 h2 ↦ by
        rw [realizes_EHas T e p₀ isConst wX wY X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀
          hRX1 hRX2 hRY1 hRY2 hRZ true true false true true h1 h2]
        simp [Prod.mk.injEq]
      have hside4 : side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by dsimp only [side]; omega
      rcases hside4 with hs | hs | hs | hs
      · have hs2 : side < 2 := by omega
        have hmod : side % 2 = 0 := by omega
        have hfn : (mkSlotR7Item D p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀
            hBc hOt ⟨idx, hidx⟩).fn =
            (mkSatBaseSlot3 p₀ isConst ∅ (compl2 j₁ j₂) B₀
              (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₁₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hpair.1).fn := by
          dsimp only [mkSlotR7Item]; rw [dite_eq_left hlt8]
          rw [dite_eq_left hact, dite_eq_right hisH, ite_eq_left hs]
        have hsat := mkSatBaseSlot3_sat T e p₀ hpmf isConst ∅ (compl2 j₁ j₂) (r2, 1) (r2 + 1, 1)
          _ _ _ B₀ _ V₀ Vb₀ F₀ hBc hpair.1 off hoff hRB hRF hRE0 hRS_mt hRSb_c2
          (matchesBlock_fn_eq hfn hmr) lt hlt
        refine (cmiBit_congr T fun _ _ _ _ ↦ ?_).trans hsat
        rw [ite_eq_left hact]
        exact satBasePredHas_arg_congr rfl rfl (by rw [ite_eq_right hisH, ite_eq_left hmod])
          (by rw [ite_eq_left hs2]) (by rw [ite_eq_left hs2]) rfl
      · have hs2 : side < 2 := by omega
        have hmod : ¬ side % 2 = 0 := by omega
        have hs0 : ¬ side = 0 := by omega
        have hfn : (mkSlotR7Item D p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀
            hBc hOt ⟨idx, hidx⟩).fn =
            (mkSatBaseSlot3 p₀ isConst ∅ (compl2 j₁ j₂) B₀
              (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hpair.2.1).fn := by
          dsimp only [mkSlotR7Item]; rw [dite_eq_left hlt8]
          rw [dite_eq_left hact, dite_eq_right hisH]
          rw [ite_eq_right hs0, ite_eq_left hs]
        have hsat := mkSatBaseSlot3_sat T e p₀ hpmf isConst ∅ (compl2 j₁ j₂) (r2, 1) (r2 + 1, 1)
          _ _ _ B₀ _ V₀ Vb₀ F₀ hBc hpair.2.1 off hoff hRB hRF hRE1 hRS_mt hRSb_c2
          (matchesBlock_fn_eq hfn hmr) lt hlt
        refine (cmiBit_congr T fun _ _ _ _ ↦ ?_).trans hsat
        rw [ite_eq_left hact]
        exact satBasePredHas_arg_congr rfl rfl (by rw [ite_eq_right hisH, ite_eq_right hmod])
          (by rw [ite_eq_left hs2]) (by rw [ite_eq_left hs2]) rfl
      · have hs2 : ¬ side < 2 := by omega
        have hmod : side % 2 = 0 := by omega
        have hs0 : ¬ side = 0 := by omega
        have hs1 : ¬ side = 1 := by omega
        have hfn : (mkSlotR7Item D p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀
            hBc hOt ⟨idx, hidx⟩).fn =
            (mkSatBaseSlot3 p₀ isConst (compl2 j₁ j₂) ∅ B₀
              (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₁₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hpair.2.2.1).fn := by
          dsimp only [mkSlotR7Item]; rw [dite_eq_left hlt8]
          rw [dite_eq_left hact, dite_eq_right hisH]
          rw [ite_eq_right hs0, ite_eq_right hs1, ite_eq_left hs]
        have hsat := mkSatBaseSlot3_sat T e p₀ hpmf isConst (compl2 j₁ j₂) ∅ (r2, 1) (r2 + 1, 1)
          _ _ _ B₀ _ V₀ Vb₀ F₀ hBc hpair.2.2.1 off hoff hRB hRF hRE0 hRS_c2 hRSb_mt
          (matchesBlock_fn_eq hfn hmr) lt hlt
        refine (cmiBit_congr T fun _ _ _ _ ↦ ?_).trans hsat
        rw [ite_eq_left hact]
        exact satBasePredHas_arg_congr rfl rfl (by rw [ite_eq_right hisH, ite_eq_left hmod])
          (by rw [ite_eq_right hs2]) (by rw [ite_eq_right hs2]) rfl
      · have hs2 : ¬ side < 2 := by omega
        have hmod : ¬ side % 2 = 0 := by omega
        have hs0 : ¬ side = 0 := by omega
        have hs1 : ¬ side = 1 := by omega
        have hs2' : ¬ side = 2 := by omega
        have hfn : (mkSlotR7Item D p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀
            hBc hOt ⟨idx, hidx⟩).fn =
            (mkSatBaseSlot3 p₀ isConst (compl2 j₁ j₂) ∅ B₀
              (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hpair.2.2.2).fn := by
          dsimp only [mkSlotR7Item]; rw [dite_eq_left hlt8]
          rw [dite_eq_left hact, dite_eq_right hisH]
          rw [ite_eq_right hs0, ite_eq_right hs1, ite_eq_right hs2']
        have hsat := mkSatBaseSlot3_sat T e p₀ hpmf isConst (compl2 j₁ j₂) ∅ (r2, 1) (r2 + 1, 1)
          _ _ _ B₀ _ V₀ Vb₀ F₀ hBc hpair.2.2.2 off hoff hRB hRF hRE1 hRS_c2 hRSb_mt
          (matchesBlock_fn_eq hfn hmr) lt hlt
        refine (cmiBit_congr T fun _ _ _ _ ↦ ?_).trans hsat
        rw [ite_eq_left hact]
        exact satBasePredHas_arg_congr rfl rfl (by rw [ite_eq_right hisH, ite_eq_right hmod])
          (by rw [ite_eq_right hs2]) (by rw [ite_eq_right hs2]) rfl
  · rw [← cmiBit_false_eq_zero T]
    exact cmiBit_congr T fun _ _ _ _ ↦ ite_eq_right hact

lemma witness_prems_c5 {nv : ℕ} {Ω₀ α₁ α₂ γ₁ γ₂ αZ αB αW αV αVb αF : Type}
    [Fintype Ω₀] [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ]
    [Fintype αB] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (wX wY : ℕ)
    (D : TilingSystem) (B₀ : Ω₀ → αB) (X₁₀ : Ω₀ → α₁) (X₂₀ : Ω₀ → α₂) (Y₁₀ : Ω₀ → γ₁)
    (Y₂₀ : Ω₀ → γ₂) (Z₀ : Ω₀ → αZ) (W₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αW)
    (V₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αV) (Vb₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αVb)
    (F₀ : Ω₀ → αF) (hBc : supportCardRV p₀ B₀ = 2)
    (hOt : predOtori' p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀)
    (hRX1 : Realizes T e p₀ (0, aeipXW isConst wX) X₁₀)
    (hRX2 : Realizes T e p₀ (aeipXW isConst wX, aeipXW isConst wX) X₂₀)
    (hRY1 : Realizes T e p₀ (aeipR1 isConst wX, aeipYW isConst wY) Y₁₀)
    (hRY2 : Realizes T e p₀ (aeipR1 isConst wX + aeipYW isConst wY, aeipYW isConst wY) Y₂₀)
    (hRB : Realizes T e p₀ (aeipR2 isConst wX wY, 1) B₀)
    (hRF : Realizes T e p₀ (aeipR2 isConst wX wY + 1, 1) F₀)
    (hRZ : Realizes T e p₀ (aeipR2 isConst wX wY + 2, 1) Z₀)
    (hRV : ∀ i : Fin (4 * D.numTiles + 1),
      Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 1, 1) (fun ω ↦ V₀ ω i))
    (hRVb : ∀ i : Fin (4 * D.numTiles + 1),
      Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 2, 1) (fun ω ↦ Vb₀ ω i))
    (hr7_end : aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1) +
      (4 * D.numTiles + 4) * unifKVars isConst 2 1 2 3 2 +
      2 * (4 * D.numTiles + 1) * flipVars isConst + 4 * satBaseVars isConst 2 1 2 3 2 +
      (8 * (4 * D.numTiles) * (4 * D.numTiles) + 2) * satBaseVars isConst 3 3 2 5 3 ≤ nv)
    (hmR7 : MatchesBlock T e (aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1) +
        (4 * D.numTiles + 4) * unifKVars isConst 2 1 2 3 2 +
        2 * (4 * D.numTiles + 1) * flipVars isConst + 4 * satBaseVars isConst 2 1 2 3 2)
      ((8 * (4 * D.numTiles) * (4 * D.numTiles) + 2) * satBaseVars isConst 3 3 2 5 3)
      (mkSlotR7 D p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀ hBc hOt).fn)
    (t : ℕ) (ht_lo : 54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
      4 * satBasePrems 1 2 3 2 ≤ t)
    (ht_hi : t < 54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
      4 * satBasePrems 1 2 3 2 + (8 * (4 * D.numTiles) * (4 * D.numTiles) + 2) *
        satBasePrems 3 2 5 3) :
    cmiBit T (aeipPremBit D isConst wX wY t) = 0 := by
  let k := 4 * D.numTiles; let r2 := aeipR2 isConst wX wY
  let r7 := aeipR3 isConst wX wY + 3 * (k + 1) + (k + 4) * unifKVars isConst 2 1 2 3 2 +
    2 * (k + 1) * flipVars isConst + 4 * satBaseVars isConst 2 1 2 3 2
  let vS3 := satBaseVars isConst 3 3 2 5 3; let pS3 := satBasePrems 3 2 5 3
  let c5 := 54 + 2 * (k + 1) + 2 * k * k + (k + 4) * unifKPrems 1 2 3 2 +
    2 * (k + 1) * flipPrems + 4 * satBasePrems 1 2 3 2
  have hpS3 : 0 < pS3 := satBasePrems_pos 3 2 5 3
  have hvS3 : 0 < vS3 := satBaseVars_pos isConst 3 3 2 5 3
  have hc5_le : c5 ≤ t := ht_lo
  have htc5 : t < c5 + (8 * k * k + 2) * pS3 := ht_hi
  let dt := t - c5; let idx := dt / pS3; let lt := dt % pS3
  have hlt_mul : dt < pS3 * (8 * k * k + 2) := by rw [Nat.mul_comm]; dsimp only [dt]; omega
  have hidx : idx < 8 * k * k + 2 := Nat.div_lt_of_lt_mul hlt_mul
  have hlt : lt < pS3 := Nat.mod_lt _ hpS3
  have hdm : idx * pS3 + lt = t - c5 := by dsimp only [idx, lt, dt]; rw [mul_comm, Nat.div_add_mod]
  have ht_eq : t = c5 + idx * pS3 + lt := by omega
  dsimp only [mkSlotR7] at hmR7
  have hmr := matchesBlock_arraySlot hvS3 hmR7 ⟨idx, hidx⟩
  have hoff : r7 + idx * vS3 + vS3 ≤ nv := calc
    r7 + idx * vS3 + vS3 = r7 + (idx + 1) * vS3 := by ring
    _ ≤ r7 + (8 * k * k + 2) * vS3 := Nat.add_le_add_left (Nat.mul_le_mul_right _ hidx) _
    _ ≤ nv := hr7_end
  have hreg4 : aeipR3 isConst wX wY + 3 * (k + 1) ≤ nv := by
    have h0 : aeipR3 isConst wX wY + 3 * (k + 1) ≤ r7 := by
      dsimp only [r7]; omega
    exact h0.trans (Nat.le_trans (Nat.le_add_right _ _) hr7_end)
  rw [ht_eq, cmiBit_congr T fun s _ j _ ↦ aeipPremBit_c5 D isConst wX wY idx lt s j hidx hlt]
  by_cases hlt8 : idx < 8 * k * k
  · refine (cmiBit_congr T fun _ _ _ _ ↦ ite_eq_left hlt8).trans ?_
    exact witness_prems_c5_pair T e p₀ hpmf isConst wX wY D B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀
      hBc hOt hRX1 hRX2 hRY1 hRY2 hRB hRF hRZ hRV hRVb hreg4 idx hidx hlt8 lt hlt
      (r7 + idx * vS3) hoff hmr
  · refine (cmiBit_congr T fun _ _ _ _ ↦ ite_eq_right hlt8).trans ?_
    have hOt' := (predOtori'_def p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp hOt
    have hRS_mt := emptyFilter_realizes T e p₀ V₀
    have hRSb_mt := emptyFilter_realizes T e p₀ Vb₀
    have hcLast : ∀ x : Fin (k + 1),
        x ∈ ({Fin.last k} : Finset (Fin (k + 1))) ↔ decide (x.1 = k) = true :=
      fun x ↦ by simp [Fin.ext_iff]
    have hRS_last := realizes_VFilter T e p₀ isConst wX wY hreg4 V₀ hRV {Fin.last k}
      (fun x ↦ decide (x = k)) hcLast
    have hRSb_last := realizes_VbFilter T e p₀ isConst wX wY hreg4 Vb₀ hRVb {Fin.last k}
      (fun x ↦ decide (x = k)) hcLast
    have hR_E11110 := realizes_EHas_11110 T e p₀ isConst wX wY X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀
      hRX1 hRX2 hRY1 hRY2 hRZ
    by_cases hneg : idx = 8 * k * k + 1
    · have hfn : (mkSlotR7Item D p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀
          hBc hOt ⟨idx, hidx⟩).fn =
          (mkSatBaseSlot3 p₀ isConst {Fin.last k} ∅ B₀
            (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₁₀ ω, Y₂₀ ω)) V₀ Vb₀ F₀
            hBc hOt'.2.2.2.2.2.2.2.1).fn := by
        dsimp only [mkSlotR7Item]; rw [dite_eq_right hlt8, ite_eq_left hneg]
      have hsat := mkSatBaseSlot3_sat T e p₀ hpmf isConst {Fin.last k} ∅ (r2, 1) (r2 + 1, 1) _ _ _
        B₀ _ V₀ Vb₀ F₀ hBc hOt'.2.2.2.2.2.2.2.1 (r7 + idx * vS3) hoff hRB hRF hR_E11110
        hRS_last hRSb_mt (matchesBlock_fn_eq hfn hmr) lt hlt
      refine (cmiBit_congr T fun _ _ _ _ ↦ satBasePredHas_arg_congr rfl rfl rfl
        (by rw [ite_eq_left hneg]) (by rw [ite_eq_left hneg]) rfl).trans hsat
    · have hfn : (mkSlotR7Item D p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀
          hBc hOt ⟨idx, hidx⟩).fn =
          (mkSatBaseSlot3 p₀ isConst ∅ {Fin.last k} B₀
            (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₁₀ ω, Y₂₀ ω)) V₀ Vb₀ F₀
            hBc hOt'.2.2.2.2.2.2.2.2).fn := by
        dsimp only [mkSlotR7Item]; rw [dite_eq_right hlt8, ite_eq_right hneg]
      have hsat := mkSatBaseSlot3_sat T e p₀ hpmf isConst ∅ {Fin.last k} (r2, 1) (r2 + 1, 1) _ _ _
        B₀ _ V₀ Vb₀ F₀ hBc hOt'.2.2.2.2.2.2.2.2 (r7 + idx * vS3) hoff hRB hRF hR_E11110
        hRS_mt hRSb_last (matchesBlock_fn_eq hfn hmr) lt hlt
      refine (cmiBit_congr T fun _ _ _ _ ↦ satBasePredHas_arg_congr rfl rfl rfl
        (by rw [ite_eq_right hneg]) (by rw [ite_eq_right hneg]) rfl).trans hsat

private lemma witness_prems_c6_step {nv : ℕ} {Ω₀ αB αE αV αVb αF : Type}
    [Fintype Ω₀] [Fintype αB] [Fintype αE] [Fintype αV] [Fintype αVb] [Fintype αF]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (wX wY : ℕ) (D : TilingSystem)
    (B₀ : Ω₀ → αB) (F₀ : Ω₀ → αF) (V₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αV)
    (Vb₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αVb) (hBc : supportCardRV p₀ B₀ = 2)
    (hRB : Realizes T e p₀ (aeipR2 isConst wX wY, 1) B₀)
    (hRF : Realizes T e p₀ (aeipR2 isConst wX wY + 1, 1) F₀)
    (hRV : ∀ i : Fin (4 * D.numTiles + 1),
      Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 1, 1) (fun ω ↦ V₀ ω i))
    (hRVb : ∀ i : Fin (4 * D.numTiles + 1),
      Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 2, 1) (fun ω ↦ Vb₀ ω i))
    (hreg4 : aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1) ≤ nv)
    (S : Finset (Fin (4 * D.numTiles + 1))) (c4Has : ℕ → Bool)
    (hc4 : ∀ x : Fin (4 * D.numTiles + 1), x ∈ S ↔ c4Has x.1 = true)
    (eHas : ℕ → Bool) (E₀ : Ω₀ → αE)
    (hRE : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv eHas) ω₁ = T.proj (boolSet nv eHas) ω₂ ↔ E₀ (e ω₁) = E₀ (e ω₂)))
    (hq : predSatLeThreeQuarters p₀ B₀ ∅ S E₀ V₀ Vb₀ F₀ ∧
      predSatLeThreeQuarters p₀ B₀ S ∅ E₀ V₀ Vb₀ F₀)
    (neg : Bool) (lt off : ℕ) (hlt : lt < satBasePrems 114 17 47 7)
    (hoff : off + satBaseVars isConst 105 114 17 47 7 ≤ nv)
    (hmr : MatchesBlock T e off (satBaseVars isConst 105 114 17 47 7)
      (if neg then mkSatBaseSlot105 p₀ isConst S ∅ B₀ E₀ V₀ Vb₀ F₀ hBc hq.2
       else mkSatBaseSlot105 p₀ isConst ∅ S B₀ E₀ V₀ Vb₀ F₀ hBc hq.1).fn) :
    cmiBit T (satBasePredHas isConst 105 114 17 47 7 (aeipR2 isConst wX wY, 1)
      (aeipR2 isConst wX wY + 1, 1) eHas
      (if neg then aeipVFilter D.numTiles isConst wX wY c4Has else fun _ ↦ false)
      (if neg then fun _ ↦ false else aeipVbFilter D.numTiles isConst wX wY c4Has) off lt) = 0 := by
  have hRS_mt := emptyFilter_realizes T e p₀ V₀
  have hRSb_mt := emptyFilter_realizes T e p₀ Vb₀
  have hRS_c4 := realizes_VFilter T e p₀ isConst wX wY hreg4 V₀ hRV S c4Has hc4
  have hRSb_c4 := realizes_VbFilter T e p₀ isConst wX wY hreg4 Vb₀ hRVb S c4Has hc4
  cases neg
  · have hsat := mkSatBaseSlot105_sat T e p₀ hpmf isConst ∅ S (aeipR2 isConst wX wY, 1)
      (aeipR2 isConst wX wY + 1, 1) eHas (fun _ ↦ false)
      (aeipVbFilter D.numTiles isConst wX wY c4Has) B₀ E₀ V₀ Vb₀ F₀ hBc hq.1 off hoff
      hRB hRF hRE hRS_mt hRSb_c4 hmr lt hlt
    exact hsat
  · have hsat := mkSatBaseSlot105_sat T e p₀ hpmf isConst S ∅ (aeipR2 isConst wX wY, 1)
      (aeipR2 isConst wX wY + 1, 1) eHas (aeipVFilter D.numTiles isConst wX wY c4Has)
      (fun _ ↦ false) B₀ E₀ V₀ Vb₀ F₀ hBc hq.2 off hoff
      hRB hRF hRE hRS_c4 hRSb_mt hmr lt hlt
    exact hsat

private lemma witness_prems_c6_act {nv : ℕ} {Ω₀ α₁ α₂ γ₁ γ₂ αZ αB αW αV αVb αF : Type}
    [Fintype Ω₀] [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ]
    [Fintype αB] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (wX wY : ℕ)
    (D : TilingSystem) (hN0 : 0 < D.numTiles)
    (B₀ : Ω₀ → αB) (X₁₀ : Ω₀ → α₁) (X₂₀ : Ω₀ → α₂) (Y₁₀ : Ω₀ → γ₁)
    (Y₂₀ : Ω₀ → γ₂) (Z₀ : Ω₀ → αZ) (F₀ : Ω₀ → αF) (W₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αW)
    (V₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αV) (Vb₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αVb)
    (hBc : supportCardRV p₀ B₀ = 2)
    (hBody : predTtori'Body D p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀)
    (hRX1 : Realizes T e p₀ (0, aeipXW isConst wX) X₁₀)
    (hRX2 : Realizes T e p₀ (aeipXW isConst wX, aeipXW isConst wX) X₂₀)
    (hRY1 : Realizes T e p₀ (aeipR1 isConst wX, aeipYW isConst wY) Y₁₀)
    (hRY2 : Realizes T e p₀ (aeipR1 isConst wX + aeipYW isConst wY, aeipYW isConst wY) Y₂₀)
    (hRB : Realizes T e p₀ (aeipR2 isConst wX wY, 1) B₀)
    (hRF : Realizes T e p₀ (aeipR2 isConst wX wY + 1, 1) F₀)
    (hRZ : Realizes T e p₀ (aeipR2 isConst wX wY + 2, 1) Z₀)
    (hRV : ∀ i : Fin (4 * D.numTiles + 1),
      Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 1, 1) (fun ω ↦ V₀ ω i))
    (hRVb : ∀ i : Fin (4 * D.numTiles + 1),
      Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 2, 1) (fun ω ↦ Vb₀ ω i))
    (hreg4 : aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1) ≤ nv)
    (idx : ℕ) (hidx : idx < 6 * D.numTiles ^ 4)
    (lt : ℕ) (hlt : lt < satBasePrems 114 17 47 7)
    (off : ℕ) (hoff : off + satBaseVars isConst 105 114 17 47 7 ≤ nv)
    (hmr : MatchesBlock T e off (satBaseVars isConst 105 114 17 47 7)
      (mkSlotR8Item D hN0 p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ F₀ W₀ V₀ Vb₀
        hBc hBody ⟨idx, hidx⟩).fn) :
    let N := D.numTiles; let r2 := aeipR2 isConst wX wY
    let block := idx / (2 * N ^ 4); let rem := idx % (2 * N ^ 4)
    let q := rem / 2; let neg := rem % 2 = 1
    let t0 := q / N ^ 3; let t1 := (q / N ^ 2) % N; let t2 := (q / N) % N; let t3 := q % N
    let active : Bool :=
      if h0 : t0 < N then if h1 : t1 < N then if h2 : t2 < N then if h3 : t3 < N then
        if block = 0 then !inD11Quad D ⟨t0, h0⟩ ⟨t1, h1⟩ ⟨t2, h2⟩ ⟨t3, h3⟩
        else if block = 1 then !inD12Quad D ⟨t0, h0⟩ ⟨t1, h1⟩ ⟨t2, h2⟩ ⟨t3, h3⟩
        else !inD21Quad D ⟨t0, h0⟩ ⟨t1, h1⟩ ⟨t2, h2⟩ ⟨t3, h3⟩
      else false else false else false else false
    cmiBit T (fun s j ↦ if active then
        let c4Has := fun x : ℕ ↦
          decide (x ≠ 4 * t0 ∧ x ≠ 4 * t1 + 1 ∧ x ≠ 4 * t2 + 2 ∧ x ≠ 4 * t3 + 3)
        let sHas := if neg then aeipVFilter N isConst wX wY c4Has else fun _ ↦ false
        let sbHas := if neg then fun _ ↦ false else aeipVbFilter N isConst wX wY c4Has
        let eHas :=
          if block = 0 then aeipEHas isConst wX wY true false true false true
          else if block = 1 then aeipEHas isConst wX wY true false false true true
          else aeipEHas isConst wX wY false true true false true
        satBasePredHas isConst 105 114 17 47 7 (r2, 1) (r2 + 1, 1) eHas sHas sbHas off lt s j
      else false) = 0 := by
  let N := D.numTiles; let k := 4 * N; let r2 := aeipR2 isConst wX wY
  let block := idx / (2 * N ^ 4); let rem := idx % (2 * N ^ 4)
  let q := rem / 2; let neg := rem % 2 = 1
  let t0 := q / N ^ 3; let t1 := (q / N ^ 2) % N; let t2 := (q / N) % N; let t3 := q % N
  have hBody' := (predTtori'Body_def D p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀).mp hBody
  by_cases hact : (if h0 : t0 < N then if h1 : t1 < N then if h2 : t2 < N then if h3 : t3 < N then
      if block = 0 then !inD11Quad D ⟨t0, h0⟩ ⟨t1, h1⟩ ⟨t2, h2⟩ ⟨t3, h3⟩
      else if block = 1 then !inD12Quad D ⟨t0, h0⟩ ⟨t1, h1⟩ ⟨t2, h2⟩ ⟨t3, h3⟩
      else !inD21Quad D ⟨t0, h0⟩ ⟨t1, h1⟩ ⟨t2, h2⟩ ⟨t3, h3⟩
    else false else false else false else false) = true
  · have ht0 : t0 < N := by
      dsimp [t0, q]; rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc rem / 2 < N ^ 4 := Nat.div_lt_of_lt_mul (by
            have := Nat.mod_lt idx (show 0 < 2 * N ^ 4 by positivity); omega)
        _ = N * N ^ 3 := by ring
    have ht1 : t1 < N := Nat.mod_lt _ hN0
    have ht2 : t2 < N := Nat.mod_lt _ hN0
    have ht3 : t3 < N := Nat.mod_lt _ hN0
    let S := compl4 (gTile ⟨t0, ht0⟩ 0) (gTile ⟨t1, ht1⟩ 1) (gTile ⟨t2, ht2⟩ 2)
      (gTile ⟨t3, ht3⟩ 3)
    let c4Has := fun x : ℕ ↦
      decide (x ≠ 4 * t0 ∧ x ≠ 4 * t1 + 1 ∧ x ≠ 4 * t2 + 2 ∧ x ≠ 4 * t3 + 3)
    have hc4 : ∀ x : Fin (k + 1), x ∈ S ↔ c4Has x.1 = true := fun x ↦ by
      dsimp only [S]
      rw [compl4_def]
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or, c4Has, decide_eq_true_eq, Fin.ext_iff, Fin.val_castSucc, gTile_def]
      rfl
    by_cases hb0 : block = 0
    · have hq := hBody'.2.1 ⟨t0, ht0⟩ ⟨t1, ht1⟩ ⟨t2, ht2⟩ ⟨t3, ht3⟩
        (by simpa [ht0, ht1, ht2, ht3, hb0] using hact)
      have hRE : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
          (T.proj (boolSet nv (aeipEHas isConst wX wY true false true false true)) ω₁ =
            T.proj (boolSet nv (aeipEHas isConst wX wY true false true false true)) ω₂ ↔
            (X₁₀ (e ω₁), Y₁₀ (e ω₁), Z₀ (e ω₁)) = (X₁₀ (e ω₂), Y₁₀ (e ω₂), Z₀ (e ω₂))) :=
        fun ω₁ ω₂ h1 h2 ↦ by
          rw [realizes_EHas T e p₀ isConst wX wY X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀
            hRX1 hRX2 hRY1 hRY2 hRZ true false true false true h1 h2]
          simp [Prod.mk.injEq]
      have hfn : (mkSlotR8Item D hN0 p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ F₀ W₀ V₀ Vb₀
            hBc hBody ⟨idx, hidx⟩).fn =
            (if decide neg = true then mkSatBaseSlot105 p₀ isConst S ∅ B₀
              (fun ω ↦ (X₁₀ ω, Y₁₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hq.2
             else mkSatBaseSlot105 p₀ isConst ∅ S B₀
              (fun ω ↦ (X₁₀ ω, Y₁₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hq.1).fn := by
        dsimp only [mkSlotR8Item]; rw [dite_eq_left hact, dite_eq_left hb0]
        by_cases hneg : neg
        · rw [ite_eq_left hneg, ite_eq_left (decide_eq_true hneg)]
        · rw [ite_eq_right hneg, ite_eq_right (by simp [hneg])]
      have hstep := witness_prems_c6_step T e p₀ hpmf isConst wX wY D B₀ F₀ V₀ Vb₀ hBc
        hRB hRF hRV hRVb hreg4 S c4Has hc4 _ _ hRE hq (decide neg) lt off hlt hoff
        (matchesBlock_fn_eq hfn hmr)
      refine (cmiBit_congr T fun _ _ _ _ ↦ ?_).trans hstep
      rw [ite_eq_left hact]
      refine satBasePredHas_arg_congr rfl rfl (by rw [ite_eq_left hb0]) ?_ ?_ rfl
      · by_cases hneg : neg
        · rw [ite_eq_left hneg, ite_eq_left (decide_eq_true hneg)]
        · rw [ite_eq_right hneg, ite_eq_right (by simp [hneg])]
      · by_cases hneg : neg
        · rw [ite_eq_left hneg, ite_eq_left (decide_eq_true hneg)]
        · rw [ite_eq_right hneg, ite_eq_right (by simp [hneg])]
    · by_cases hb1 : block = 1
      · have hq := hBody'.2.2.1 ⟨t0, ht0⟩ ⟨t1, ht1⟩ ⟨t2, ht2⟩ ⟨t3, ht3⟩
          (by simpa [ht0, ht1, ht2, ht3, hb0, hb1] using hact)
        have hRE : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
            (T.proj (boolSet nv (aeipEHas isConst wX wY true false false true true)) ω₁ =
              T.proj (boolSet nv (aeipEHas isConst wX wY true false false true true)) ω₂ ↔
              (X₁₀ (e ω₁), Y₂₀ (e ω₁), Z₀ (e ω₁)) = (X₁₀ (e ω₂), Y₂₀ (e ω₂), Z₀ (e ω₂))) :=
          fun ω₁ ω₂ h1 h2 ↦ by
            rw [realizes_EHas T e p₀ isConst wX wY X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀
              hRX1 hRX2 hRY1 hRY2 hRZ true false false true true h1 h2]
            simp [Prod.mk.injEq]
        have hfn : (mkSlotR8Item D hN0 p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ F₀ W₀ V₀ Vb₀
              hBc hBody ⟨idx, hidx⟩).fn =
              (if decide neg = true then mkSatBaseSlot105 p₀ isConst S ∅ B₀
                (fun ω ↦ (X₁₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hq.2
               else mkSatBaseSlot105 p₀ isConst ∅ S B₀
                (fun ω ↦ (X₁₀ ω, Y₂₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hq.1).fn := by
          dsimp only [mkSlotR8Item]; rw [dite_eq_left hact, dite_eq_right hb0, dite_eq_left hb1]
          by_cases hneg : neg
          · rw [ite_eq_left hneg, ite_eq_left (decide_eq_true hneg)]
          · rw [ite_eq_right hneg, ite_eq_right (by simp [hneg])]
        have hstep := witness_prems_c6_step T e p₀ hpmf isConst wX wY D B₀ F₀ V₀ Vb₀ hBc
          hRB hRF hRV hRVb hreg4 S c4Has hc4 _ _ hRE hq (decide neg) lt off hlt hoff
          (matchesBlock_fn_eq hfn hmr)
        refine (cmiBit_congr T fun _ _ _ _ ↦ ?_).trans hstep
        rw [ite_eq_left hact]
        refine satBasePredHas_arg_congr rfl rfl (by rw [ite_eq_right hb0, ite_eq_left hb1])
          ?_ ?_ rfl
        · by_cases hneg : neg
          · rw [ite_eq_left hneg, ite_eq_left (decide_eq_true hneg)]
          · rw [ite_eq_right hneg, ite_eq_right (by simp [hneg])]
        · by_cases hneg : neg
          · rw [ite_eq_left hneg, ite_eq_left (decide_eq_true hneg)]
          · rw [ite_eq_right hneg, ite_eq_right (by simp [hneg])]
      · have hq := hBody'.2.2.2 ⟨t0, ht0⟩ ⟨t1, ht1⟩ ⟨t2, ht2⟩ ⟨t3, ht3⟩
          (by simpa [ht0, ht1, ht2, ht3, hb0, hb1] using hact)
        have hRE : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
            (T.proj (boolSet nv (aeipEHas isConst wX wY false true true false true)) ω₁ =
              T.proj (boolSet nv (aeipEHas isConst wX wY false true true false true)) ω₂ ↔
              (X₂₀ (e ω₁), Y₁₀ (e ω₁), Z₀ (e ω₁)) = (X₂₀ (e ω₂), Y₁₀ (e ω₂), Z₀ (e ω₂))) :=
          fun ω₁ ω₂ h1 h2 ↦ by
            rw [realizes_EHas T e p₀ isConst wX wY X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀
              hRX1 hRX2 hRY1 hRY2 hRZ false true true false true h1 h2]
            simp [Prod.mk.injEq]
        have hfn : (mkSlotR8Item D hN0 p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ F₀ W₀ V₀ Vb₀
              hBc hBody ⟨idx, hidx⟩).fn =
              (if decide neg = true then mkSatBaseSlot105 p₀ isConst S ∅ B₀
                (fun ω ↦ (X₂₀ ω, Y₁₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hq.2
               else mkSatBaseSlot105 p₀ isConst ∅ S B₀
                (fun ω ↦ (X₂₀ ω, Y₁₀ ω, Z₀ ω)) V₀ Vb₀ F₀ hBc hq.1).fn := by
          dsimp only [mkSlotR8Item]; rw [dite_eq_left hact, dite_eq_right hb0, dite_eq_right hb1]
          by_cases hneg : neg
          · rw [ite_eq_left hneg, ite_eq_left (decide_eq_true hneg)]
          · rw [ite_eq_right hneg, ite_eq_right (by simp [hneg])]
        have hstep := witness_prems_c6_step T e p₀ hpmf isConst wX wY D B₀ F₀ V₀ Vb₀ hBc
          hRB hRF hRV hRVb hreg4 S c4Has hc4 _ _ hRE hq (decide neg) lt off hlt hoff
          (matchesBlock_fn_eq hfn hmr)
        refine (cmiBit_congr T fun _ _ _ _ ↦ ?_).trans hstep
        rw [ite_eq_left hact]
        refine satBasePredHas_arg_congr rfl rfl (by rw [ite_eq_right hb0, ite_eq_right hb1])
          ?_ ?_ rfl
        · by_cases hneg : neg
          · rw [ite_eq_left hneg, ite_eq_left (decide_eq_true hneg)]
          · rw [ite_eq_right hneg, ite_eq_right (by simp [hneg])]
        · by_cases hneg : neg
          · rw [ite_eq_left hneg, ite_eq_left (decide_eq_true hneg)]
          · rw [ite_eq_right hneg, ite_eq_right (by simp [hneg])]
  · rw [← cmiBit_false_eq_zero T]
    exact cmiBit_congr T fun _ _ _ _ ↦ ite_eq_right hact

lemma witness_prems_c6 {nv : ℕ} {Ω₀ α₁ α₂ γ₁ γ₂ αZ αB αW αV αVb αF : Type}
    [Fintype Ω₀] [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ]
    [Fintype αB] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (wX wY : ℕ)
    (D : TilingSystem) (hN0 : 0 < D.numTiles)
    (B₀ : Ω₀ → αB) (X₁₀ : Ω₀ → α₁) (X₂₀ : Ω₀ → α₂) (Y₁₀ : Ω₀ → γ₁)
    (Y₂₀ : Ω₀ → γ₂) (Z₀ : Ω₀ → αZ) (F₀ : Ω₀ → αF) (W₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αW)
    (V₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αV) (Vb₀ : Ω₀ → Fin (4 * D.numTiles + 1) → αVb)
    (hBc : supportCardRV p₀ B₀ = 2)
    (hBody : predTtori'Body D p₀ B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ V₀ Vb₀ F₀)
    (hRX1 : Realizes T e p₀ (0, aeipXW isConst wX) X₁₀)
    (hRX2 : Realizes T e p₀ (aeipXW isConst wX, aeipXW isConst wX) X₂₀)
    (hRY1 : Realizes T e p₀ (aeipR1 isConst wX, aeipYW isConst wY) Y₁₀)
    (hRY2 : Realizes T e p₀ (aeipR1 isConst wX + aeipYW isConst wY, aeipYW isConst wY) Y₂₀)
    (hRB : Realizes T e p₀ (aeipR2 isConst wX wY, 1) B₀)
    (hRF : Realizes T e p₀ (aeipR2 isConst wX wY + 1, 1) F₀)
    (hRZ : Realizes T e p₀ (aeipR2 isConst wX wY + 2, 1) Z₀)
    (hRV : ∀ i : Fin (4 * D.numTiles + 1),
      Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 1, 1) (fun ω ↦ V₀ ω i))
    (hRVb : ∀ i : Fin (4 * D.numTiles + 1),
      Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 2, 1) (fun ω ↦ Vb₀ ω i))
    (hr8_end : aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1) +
      (4 * D.numTiles + 4) * unifKVars isConst 2 1 2 3 2 +
      2 * (4 * D.numTiles + 1) * flipVars isConst + 4 * satBaseVars isConst 2 1 2 3 2 +
      (8 * (4 * D.numTiles) * (4 * D.numTiles) + 2) * satBaseVars isConst 3 3 2 5 3 +
      6 * D.numTiles ^ 4 * satBaseVars isConst 105 114 17 47 7 ≤ nv)
    (hmR8 : MatchesBlock T e (aeipR3 isConst wX wY + 3 * (4 * D.numTiles + 1) +
        (4 * D.numTiles + 4) * unifKVars isConst 2 1 2 3 2 +
        2 * (4 * D.numTiles + 1) * flipVars isConst + 4 * satBaseVars isConst 2 1 2 3 2 +
        (8 * (4 * D.numTiles) * (4 * D.numTiles) + 2) * satBaseVars isConst 3 3 2 5 3)
      (6 * D.numTiles ^ 4 * satBaseVars isConst 105 114 17 47 7)
      (mkSlotR8 D hN0 p₀ isConst B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ F₀ W₀ V₀ Vb₀ hBc hBody).fn)
    (t : ℕ) (ht_lo : 54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
      4 * satBasePrems 1 2 3 2 + (8 * (4 * D.numTiles) * (4 * D.numTiles) + 2) *
        satBasePrems 3 2 5 3 ≤ t)
    (ht_hi : t < aeipNumPrems D.numTiles) :
    cmiBit T (aeipPremBit D isConst wX wY t) = 0 := by
  let N := D.numTiles; let k := 4 * N
  let r8 := aeipR3 isConst wX wY + 3 * (k + 1) + (k + 4) * unifKVars isConst 2 1 2 3 2 +
    2 * (k + 1) * flipVars isConst + 4 * satBaseVars isConst 2 1 2 3 2 +
    (8 * k * k + 2) * satBaseVars isConst 3 3 2 5 3
  let vS105 := satBaseVars isConst 105 114 17 47 7; let pS105 := satBasePrems 114 17 47 7
  let c6 := 54 + 2 * (k + 1) + 2 * k * k + (k + 4) * unifKPrems 1 2 3 2 +
    2 * (k + 1) * flipPrems + 4 * satBasePrems 1 2 3 2 +
    (8 * k * k + 2) * satBasePrems 3 2 5 3
  have hpS105 : 0 < pS105 := satBasePrems_pos 114 17 47 7
  have hvS105 : 0 < vS105 := satBaseVars_pos isConst 105 114 17 47 7
  have hc6_le : c6 ≤ t := ht_lo
  have htc6 : t < c6 + 6 * N ^ 4 * pS105 := by
    have hnum := aeipNumPrems_eq N
    dsimp only [c6, pS105, k, N]; exact hnum ▸ ht_hi
  let dt := t - c6; let idx := dt / pS105; let lt := dt % pS105
  have hlt_mul : dt < pS105 * (6 * N ^ 4) := by rw [Nat.mul_comm]; dsimp only [dt]; omega
  have hidx : idx < 6 * N ^ 4 := Nat.div_lt_of_lt_mul hlt_mul
  have hlt : lt < pS105 := Nat.mod_lt _ hpS105
  have hdm : idx * pS105 + lt = t - c6 := by
    dsimp only [idx, lt, dt]; rw [mul_comm, Nat.div_add_mod]
  have ht_eq : t = c6 + idx * pS105 + lt := by omega
  dsimp only [mkSlotR8] at hmR8
  have hmr := matchesBlock_arraySlot hvS105 hmR8 ⟨idx, hidx⟩
  have hoff : r8 + idx * vS105 + vS105 ≤ nv := calc
    r8 + idx * vS105 + vS105 = r8 + (idx + 1) * vS105 := by ring
    _ ≤ r8 + 6 * N ^ 4 * vS105 := Nat.add_le_add_left (Nat.mul_le_mul_right _ hidx) _
    _ ≤ nv := hr8_end
  have hreg4 : aeipR3 isConst wX wY + 3 * (k + 1) ≤ nv := by
    have h0 : aeipR3 isConst wX wY + 3 * (k + 1) ≤ r8 := by
      dsimp only [r8]; omega
    exact h0.trans (Nat.le_trans (Nat.le_add_right _ _) hr8_end)
  rw [ht_eq, cmiBit_congr T fun s _ j _ ↦ aeipPremBit_c6 D isConst wX wY idx lt s j hlt]
  exact witness_prems_c6_act T e p₀ hpmf isConst wX wY D hN0 B₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ F₀ W₀ V₀
    Vb₀ hBc hBody hRX1 hRX2 hRY1 hRY2 hRB hRF hRZ hRV hRVb hreg4 idx hidx lt hlt
    (r8 + idx * vS105) hoff hmr

end ClauseWitness
end Papers.arxiv_2408_02550
