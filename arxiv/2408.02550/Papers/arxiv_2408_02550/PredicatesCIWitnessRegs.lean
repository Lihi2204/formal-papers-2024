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
public import Papers.arxiv_2408_02550.PredicatesCIWitnessGadgets

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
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
# Regional Witness Builders and Satisfaction Helpers for `compileAEIP`

Provides `tupleOfSlot`, realization bridges (`realizes_IsW`, `realizes_VFilter`,
`realizes_VbFilter`, `realizes_IsVVbF`, `realizes_EHas`), region slot-block builders
(`mkSlotR01`, `mkSlotR2`, `mkSlotR3`), normalized `unifK`/`satBase` slot wrappers, and
per-region zero-CMI premise proofs used by `PredicatesCIWitness`.

## Main declarations

- `tupleOfSlot`: constructs a `JointDiscreteTuple` from a `SlotBlock`.
- `realizes_IsW`, `realizes_VFilter`, `realizes_VbFilter`, `realizes_IsVVbF`, `realizes_EHas`:
  filter/subset realization equivalences.
- `aeipSlot_bound_le`, `mkSlotR01`, `mkSlotR2`, `mkSlotR3`: global layout and bound lemmas.
- `witness_prems_lt49`, `witness_prems_49_53`, `witness_prems_c0_c1`: preamble & color premises.

## Source correspondence

- `ci-conexptime.tex`, Sections 4.7 and 5.

## Formalization notes

- Uses the repaired vertical-seam predicate `inD21Quad` (see `README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

section WitnessRegions

lemma constWidth_if_pow (isConst : Bool) (w cap : ℕ)
    (h2 : 2 ≤ if isConst then 2 ^ w else cap) :
    (if isConst then w else 1) = constWidth isConst (if isConst then 2 ^ w else cap) := by
  have hcw : ∀ (b : Bool) (x : ℕ),
      constWidth b x = if b then max 1 (Nat.clog 2 x) else 1 := fun _ _ ↦ rfl
  rw [hcw]
  cases isConst
  · simp
  · simp only [↓reduceIte] at h2 ⊢
    have hw : 1 ≤ w := by
      by_contra hlt
      have hw0 : w = 0 := by omega
      subst hw0; simp at h2
    simp only [Nat.clog_pow 2 w (by decide : 1 < 2)]
    omega

lemma varBound_if_pow (isConst : Bool) (w cap : ℕ) :
    varBound isConst (if isConst then 2 ^ w else cap) = if isConst then 2 else cap := by
  have hvb : ∀ (b : Bool) (x : ℕ), varBound b x = if b then 2 else x := fun _ _ ↦ rfl
  rw [hvb]; cases isConst <;> simp

/-- Builds a `JointDiscreteTuple nv` from a `SlotBlock` over `(Ω₀, p₀)`. -/
@[expose] noncomputable def tupleOfSlot {Ω₀ : Type} [Fintype Ω₀] (p₀ : PMF Ω₀) (nv : ℕ)
    (boundAt : ℕ → ℕ) (slot : SlotBlock Ω₀ nv boundAt) : JointDiscreteTuple nv where
  cardΩ := Fintype.card Ω₀
  cardΩ_pos := by
    obtain ⟨ω₀, _⟩ := p₀.support_nonempty
    exact @Fintype.card_pos Ω₀ _ ⟨ω₀⟩
  valBound := (Finset.univ.sup fun j : Fin nv ↦ boundAt j.1) + 1
  pmf := p₀.map (Fintype.equivFin Ω₀)
  var j ω := ⟨slot.fn j.1 ((Fintype.equivFin Ω₀).symm ω),
    lt_of_lt_of_le (slot.lt_bound j.1 j.2 ((Fintype.equivFin Ω₀).symm ω))
      (Nat.le_trans (Finset.le_sup (f := fun x : Fin nv ↦ boundAt x.1) (Finset.mem_univ j))
        (Nat.le_succ _))⟩

lemma tupleOfSlot_pmf {Ω₀ : Type} [Fintype Ω₀] (p₀ : PMF Ω₀) (nv : ℕ)
    (boundAt : ℕ → ℕ) (slot : SlotBlock Ω₀ nv boundAt) :
    (tupleOfSlot p₀ nv boundAt slot).pmf =
      p₀.map ((Fintype.equivFin Ω₀).symm).symm := rfl

lemma tupleOfSlot_matches {Ω₀ : Type} [Fintype Ω₀] (p₀ : PMF Ω₀) (nv : ℕ)
    (boundAt : ℕ → ℕ) (slot : SlotBlock Ω₀ nv boundAt) :
    MatchesBlock (tupleOfSlot p₀ nv boundAt slot) (Fintype.equivFin Ω₀).symm 0 nv slot.fn :=
  fun _ _ _ _ ↦ by dsimp only [tupleOfSlot]; simp only [Nat.zero_add]; rfl

lemma tupleOfSlot_supportCard_le {Ω₀ : Type} [Fintype Ω₀] (p₀ : PMF Ω₀) (nv : ℕ)
    (boundAt : ℕ → ℕ) (slot : SlotBlock Ω₀ nv boundAt) (j : Fin nv) :
    (tupleOfSlot p₀ nv boundAt slot).supportCard j ≤ boundAt j.1 :=
  supportCard_le_of_lt _ j (boundAt j.1) fun ω ↦
    slot.lt_bound j.1 j.2 ((Fintype.equivFin Ω₀).symm ω)

lemma aeip_realizes_blkRV {nv : ℕ} {Ω₀ α : Type*} (T : JointDiscreteTuple nv)
    (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀) (b : Blk) (X : Ω₀ → α) (hR : Realizes T e p₀ b X)
    {ω₁ ω₂ : Fin T.cardΩ} (h1 : e ω₁ ∈ p₀.support) (h2 : e ω₂ ∈ p₀.support) :
    blkRV T b ω₁ = blkRV T b ω₂ ↔ X (e ω₁) = X (e ω₂) :=
  (blkRV_eq_iff T b ω₁ ω₂).trans (hR ω₁ ω₂ h1 h2)

private lemma aeipW_apply {nv N : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool)
    (wX wY : ℕ) (ω : Fin T.cardΩ) (i : Fin (4 * N + 1)) :
    aeipW T N isConst wX wY ω i = blkRV T (aeipR3 isConst wX wY + 3 * i.1, 1) ω :=
  congrFun (aeipW_eq T N isConst wX wY i) ω

private lemma aeipV_apply {nv N : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool)
    (wX wY : ℕ) (ω : Fin T.cardΩ) (i : Fin (4 * N + 1)) :
    aeipV T N isConst wX wY ω i = blkRV T (aeipR3 isConst wX wY + 3 * i.1 + 1, 1) ω :=
  congrFun (aeipV_eq T N isConst wX wY i) ω

private lemma aeipVb_apply {nv N : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool)
    (wX wY : ℕ) (ω : Fin T.cardΩ) (i : Fin (4 * N + 1)) :
    aeipVb T N isConst wX wY ω i = blkRV T (aeipR3 isConst wX wY + 3 * i.1 + 2, 1) ω :=
  congrFun (aeipVb_eq T N isConst wX wY i) ω

lemma realizes_IsW {nv N : ℕ} {Ω₀ αW : Type*} (T : JointDiscreteTuple nv)
    (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀) (isConst : Bool) (wX wY : ℕ)
    (hreg4 : aeipR3 isConst wX wY + 3 * (4 * N + 1) ≤ nv)
    (W₀ : Ω₀ → Fin (4 * N + 1) → αW)
    (hRW : ∀ i : Fin (4 * N + 1), Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1, 1)
      (fun ω ↦ W₀ ω i)) :
    ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv (aeipIsW N isConst wX wY)) ω₁ =
        T.proj (boolSet nv (aeipIsW N isConst wX wY)) ω₂ ↔ W₀ (e ω₁) = W₀ (e ω₂)) := by
  intro ω₁ ω₂ h1 h2
  rw [W_eq_iff_proj_IsW T isConst wX wY hreg4 ω₁ ω₂]
  constructor
  · intro heq; funext i
    have hi := congrFun heq i
    rw [aeipW_apply, aeipW_apply] at hi
    exact (aeip_realizes_blkRV T e p₀ _ (fun ω ↦ W₀ ω i) (hRW i) h1 h2).1 hi
  · intro heq; funext i
    rw [aeipW_apply, aeipW_apply]
    exact (aeip_realizes_blkRV T e p₀ _ (fun ω ↦ W₀ ω i) (hRW i) h1 h2).2 (congrFun heq i)

lemma realizes_VFilter {nv N : ℕ} {Ω₀ αV : Type*} (T : JointDiscreteTuple nv)
    (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀) (isConst : Bool) (wX wY : ℕ)
    (hreg4 : aeipR3 isConst wX wY + 3 * (4 * N + 1) ≤ nv)
    (V₀ : Ω₀ → Fin (4 * N + 1) → αV)
    (hRV : ∀ i : Fin (4 * N + 1), Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 1, 1)
      (fun ω ↦ V₀ ω i))
    (S : Finset (Fin (4 * N + 1))) (coordOk : ℕ → Bool)
    (hc : ∀ i : Fin (4 * N + 1), i ∈ S ↔ coordOk i.1 = true) :
    ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv (aeipVFilter N isConst wX wY coordOk)) ω₁ =
        T.proj (boolSet nv (aeipVFilter N isConst wX wY coordOk)) ω₂ ↔
        maskRV V₀ S (e ω₁) = maskRV V₀ S (e ω₂)) := by
  intro ω₁ ω₂ h1 h2
  rw [maskRV_eq_iff_proj_VFilter T isConst wX wY hreg4 S coordOk hc ω₁ ω₂]
  constructor
  · intro heq; funext i
    by_cases hi : i ∈ S
    · have hmi := congrFun heq i
      simp only [maskRV_apply, hi, ↓reduceIte, Option.some.injEq] at hmi
      rw [aeipV_apply, aeipV_apply] at hmi
      have hv := (aeip_realizes_blkRV T e p₀ _ (fun ω ↦ V₀ ω i) (hRV i) h1 h2).1 hmi
      simp only [maskRV_apply, hi, ↓reduceIte, Option.some.injEq]; exact hv
    · simp only [maskRV_apply, hi, ↓reduceIte]
  · intro heq; funext i
    by_cases hi : i ∈ S
    · have hmi := congrFun heq i
      simp only [maskRV_apply, hi, ↓reduceIte, Option.some.injEq] at hmi
      simp only [maskRV_apply, hi, ↓reduceIte, Option.some.injEq]
      rw [aeipV_apply, aeipV_apply]
      exact (aeip_realizes_blkRV T e p₀ _ (fun ω ↦ V₀ ω i) (hRV i) h1 h2).2 hmi
    · simp only [maskRV_apply, hi, ↓reduceIte]

lemma realizes_VbFilter {nv N : ℕ} {Ω₀ αVb : Type*} (T : JointDiscreteTuple nv)
    (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀) (isConst : Bool) (wX wY : ℕ)
    (hreg4 : aeipR3 isConst wX wY + 3 * (4 * N + 1) ≤ nv)
    (Vb₀ : Ω₀ → Fin (4 * N + 1) → αVb)
    (hRVb : ∀ i : Fin (4 * N + 1), Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 2, 1)
      (fun ω ↦ Vb₀ ω i))
    (S : Finset (Fin (4 * N + 1))) (coordOk : ℕ → Bool)
    (hc : ∀ i : Fin (4 * N + 1), i ∈ S ↔ coordOk i.1 = true) :
    ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv (aeipVbFilter N isConst wX wY coordOk)) ω₁ =
        T.proj (boolSet nv (aeipVbFilter N isConst wX wY coordOk)) ω₂ ↔
        maskRV Vb₀ S (e ω₁) = maskRV Vb₀ S (e ω₂)) := by
  intro ω₁ ω₂ h1 h2
  rw [maskRV_eq_iff_proj_VbFilter T isConst wX wY hreg4 S coordOk hc ω₁ ω₂]
  constructor
  · intro heq; funext i
    by_cases hi : i ∈ S
    · have hmi := congrFun heq i
      simp only [maskRV_apply, hi, ↓reduceIte, Option.some.injEq] at hmi
      rw [aeipVb_apply, aeipVb_apply] at hmi
      have hv := (aeip_realizes_blkRV T e p₀ _ (fun ω ↦ Vb₀ ω i) (hRVb i) h1 h2).1 hmi
      simp only [maskRV_apply, hi, ↓reduceIte, Option.some.injEq]; exact hv
    · simp only [maskRV_apply, hi, ↓reduceIte]
  · intro heq; funext i
    by_cases hi : i ∈ S
    · have hmi := congrFun heq i
      simp only [maskRV_apply, hi, ↓reduceIte, Option.some.injEq] at hmi
      simp only [maskRV_apply, hi, ↓reduceIte, Option.some.injEq]
      rw [aeipVb_apply, aeipVb_apply]
      exact (aeip_realizes_blkRV T e p₀ _ (fun ω ↦ Vb₀ ω i) (hRVb i) h1 h2).2 hmi
    · simp only [maskRV_apply, hi, ↓reduceIte]

lemma realizes_IsVVbF {nv N : ℕ} {Ω₀ αV αVb αF : Type*} (T : JointDiscreteTuple nv)
    (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀) (isConst : Bool) (wX wY : ℕ)
    (hreg4 : aeipR3 isConst wX wY + 3 * (4 * N + 1) ≤ nv)
    (V₀ : Ω₀ → Fin (4 * N + 1) → αV) (Vb₀ : Ω₀ → Fin (4 * N + 1) → αVb) (F₀ : Ω₀ → αF)
    (hRF : Realizes T e p₀ (aeipR2 isConst wX wY + 1, 1) F₀)
    (hRV : ∀ i : Fin (4 * N + 1), Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 1, 1)
      (fun ω ↦ V₀ ω i))
    (hRVb : ∀ i : Fin (4 * N + 1), Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 2, 1)
      (fun ω ↦ Vb₀ ω i)) :
    ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv (aeipIsVVbF N isConst wX wY)) ω₁ =
        T.proj (boolSet nv (aeipIsVVbF N isConst wX wY)) ω₂ ↔
        (V₀ (e ω₁), Vb₀ (e ω₁), F₀ (e ω₁)) = (V₀ (e ω₂), Vb₀ (e ω₂), F₀ (e ω₂))) := by
  intro ω₁ ω₂ h1 h2
  rw [VVbF_eq_iff_proj_IsVVbF T isConst wX wY hreg4 ω₁ ω₂]
  simp only [Prod.mk.injEq]
  have hF : aeipF T isConst wX wY ω₁ = aeipF T isConst wX wY ω₂ ↔ F₀ (e ω₁) = F₀ (e ω₂) := by
    rw [aeipF_eq]; exact aeip_realizes_blkRV T e p₀ _ F₀ hRF h1 h2
  have hV : aeipV T N isConst wX wY ω₁ = aeipV T N isConst wX wY ω₂ ↔
      V₀ (e ω₁) = V₀ (e ω₂) := by
    constructor
    · intro heq; funext i; have hi := congrFun heq i; rw [aeipV_apply, aeipV_apply] at hi
      exact (aeip_realizes_blkRV T e p₀ _ (fun ω ↦ V₀ ω i) (hRV i) h1 h2).1 hi
    · intro heq; funext i; rw [aeipV_apply, aeipV_apply]
      exact (aeip_realizes_blkRV T e p₀ _ (fun ω ↦ V₀ ω i) (hRV i) h1 h2).2 (congrFun heq i)
  have hVb : aeipVb T N isConst wX wY ω₁ = aeipVb T N isConst wX wY ω₂ ↔
      Vb₀ (e ω₁) = Vb₀ (e ω₂) := by
    constructor
    · intro heq; funext i; have hi := congrFun heq i; rw [aeipVb_apply, aeipVb_apply] at hi
      exact (aeip_realizes_blkRV T e p₀ _ (fun ω ↦ Vb₀ ω i) (hRVb i) h1 h2).1 hi
    · intro heq; funext i; rw [aeipVb_apply, aeipVb_apply]
      exact (aeip_realizes_blkRV T e p₀ _ (fun ω ↦ Vb₀ ω i) (hRVb i) h1 h2).2 (congrFun heq i)
  rw [hV, hVb, hF]

lemma realizes_EHas {nv : ℕ} {Ω₀ α₁ α₂ γ₁ γ₂ αZ : Type*} (T : JointDiscreteTuple nv)
    (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀) (isConst : Bool) (wX wY : ℕ)
    (X₁₀ : Ω₀ → α₁) (X₂₀ : Ω₀ → α₂) (Y₁₀ : Ω₀ → γ₁) (Y₂₀ : Ω₀ → γ₂) (Z₀ : Ω₀ → αZ)
    (hRX1 : Realizes T e p₀ (0, aeipXW isConst wX) X₁₀)
    (hRX2 : Realizes T e p₀ (aeipXW isConst wX, aeipXW isConst wX) X₂₀)
    (hRY1 : Realizes T e p₀ (aeipR1 isConst wX, aeipYW isConst wY) Y₁₀)
    (hRY2 : Realizes T e p₀ (aeipR1 isConst wX + aeipYW isConst wY, aeipYW isConst wY) Y₂₀)
    (hRZ : Realizes T e p₀ (aeipR2 isConst wX wY + 2, 1) Z₀)
    (u1 u2 u3 u4 u5 : Bool) {ω₁ ω₂ : Fin T.cardΩ}
    (h1 : e ω₁ ∈ p₀.support) (h2 : e ω₂ ∈ p₀.support) :
    T.proj (boolSet nv (aeipEHas isConst wX wY u1 u2 u3 u4 u5)) ω₁ =
        T.proj (boolSet nv (aeipEHas isConst wX wY u1 u2 u3 u4 u5)) ω₂ ↔
      (u1 = true → X₁₀ (e ω₁) = X₁₀ (e ω₂)) ∧
      (u2 = true → X₂₀ (e ω₁) = X₂₀ (e ω₂)) ∧
      (u3 = true → Y₁₀ (e ω₁) = Y₁₀ (e ω₂)) ∧
      (u4 = true → Y₂₀ (e ω₁) = Y₂₀ (e ω₂)) ∧
      (u5 = true → Z₀ (e ω₁) = Z₀ (e ω₂)) := by
  rw [proj_aeipEHas_eq_iff, aeipX1_eq, aeipX2_eq, aeipY1_eq, aeipY2_eq, aeipZ_eq,
    aeip_realizes_blkRV T e p₀ _ X₁₀ hRX1 h1 h2,
    aeip_realizes_blkRV T e p₀ _ X₂₀ hRX2 h1 h2,
    aeip_realizes_blkRV T e p₀ _ Y₁₀ hRY1 h1 h2,
    aeip_realizes_blkRV T e p₀ _ Y₂₀ hRY2 h1 h2,
    aeip_realizes_blkRV T e p₀ _ Z₀ hRZ h1 h2]

lemma realizes_EHas_11111 {nv : ℕ} {Ω₀ α₁ α₂ γ₁ γ₂ αZ : Type*} (T : JointDiscreteTuple nv)
    (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀) (isConst : Bool) (wX wY : ℕ)
    (X₁₀ : Ω₀ → α₁) (X₂₀ : Ω₀ → α₂) (Y₁₀ : Ω₀ → γ₁) (Y₂₀ : Ω₀ → γ₂) (Z₀ : Ω₀ → αZ)
    (hRX1 : Realizes T e p₀ (0, aeipXW isConst wX) X₁₀)
    (hRX2 : Realizes T e p₀ (aeipXW isConst wX, aeipXW isConst wX) X₂₀)
    (hRY1 : Realizes T e p₀ (aeipR1 isConst wX, aeipYW isConst wY) Y₁₀)
    (hRY2 : Realizes T e p₀ (aeipR1 isConst wX + aeipYW isConst wY, aeipYW isConst wY) Y₂₀)
    (hRZ : Realizes T e p₀ (aeipR2 isConst wX wY + 2, 1) Z₀) :
    ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv (aeipEHas isConst wX wY true true true true true)) ω₁ =
        T.proj (boolSet nv (aeipEHas isConst wX wY true true true true true)) ω₂ ↔
        (X₁₀ (e ω₁), X₂₀ (e ω₁), Y₁₀ (e ω₁), Y₂₀ (e ω₁), Z₀ (e ω₁)) =
        (X₁₀ (e ω₂), X₂₀ (e ω₂), Y₁₀ (e ω₂), Y₂₀ (e ω₂), Z₀ (e ω₂))) := by
  intro ω₁ ω₂ h1 h2
  rw [realizes_EHas T e p₀ isConst wX wY X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ hRX1 hRX2 hRY1 hRY2 hRZ
    true true true true true h1 h2]
  simp only [true_implies, Prod.mk.injEq]

lemma realizes_EHas_11110 {nv : ℕ} {Ω₀ α₁ α₂ γ₁ γ₂ αZ : Type*} (T : JointDiscreteTuple nv)
    (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀) (isConst : Bool) (wX wY : ℕ)
    (X₁₀ : Ω₀ → α₁) (X₂₀ : Ω₀ → α₂) (Y₁₀ : Ω₀ → γ₁) (Y₂₀ : Ω₀ → γ₂) (Z₀ : Ω₀ → αZ)
    (hRX1 : Realizes T e p₀ (0, aeipXW isConst wX) X₁₀)
    (hRX2 : Realizes T e p₀ (aeipXW isConst wX, aeipXW isConst wX) X₂₀)
    (hRY1 : Realizes T e p₀ (aeipR1 isConst wX, aeipYW isConst wY) Y₁₀)
    (hRY2 : Realizes T e p₀ (aeipR1 isConst wX + aeipYW isConst wY, aeipYW isConst wY) Y₂₀)
    (hRZ : Realizes T e p₀ (aeipR2 isConst wX wY + 2, 1) Z₀) :
    ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv (aeipEHas isConst wX wY true true true true false)) ω₁ =
        T.proj (boolSet nv (aeipEHas isConst wX wY true true true true false)) ω₂ ↔
        (X₁₀ (e ω₁), X₂₀ (e ω₁), Y₁₀ (e ω₁), Y₂₀ (e ω₁)) =
        (X₁₀ (e ω₂), X₂₀ (e ω₂), Y₁₀ (e ω₂), Y₂₀ (e ω₂))) := by
  intro ω₁ ω₂ h1 h2
  rw [realizes_EHas T e p₀ isConst wX wY X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ hRX1 hRX2 hRY1 hRY2 hRZ
    true true true true false h1 h2]
  simp only [true_implies, Bool.false_eq_true, false_implies, and_true, Prod.mk.injEq]

lemma aeipSlot_bound_le (N m n : ℕ) (isConst : Bool) (wX wY : ℕ)
    (bX bY : ℕ) (hbX : varBound isConst bX = if isConst then 2 else m)
    (hbY : varBound isConst bY = if isConst then 2 else n)
    (hwX : aeipXW isConst wX = constWidth isConst bX)
    (hwY : aeipYW isConst wY = constWidth isConst bY) (j : ℕ) :
    let vU2 := unifKVars isConst 2 1 2 3 2
    let vFl := flipVars isConst
    let vS2 := satBaseVars isConst 2 1 2 3 2
    let vS3 := satBaseVars isConst 3 3 2 5 3
    let k := 4 * N
    concatBound (6 * constWidth isConst bX) (fun _ ↦ varBound isConst bX)
      (concatBound (6 * constWidth isConst bY) (fun _ ↦ varBound isConst bY)
        (concatBound 9 (fun _ ↦ 2)
          (concatBound (3 * (k + 1)) (fun _ ↦ 2)
            (concatBound ((k + 4) * vU2) (arrayBound vU2 fun _ ↦ unifKBoundAt isConst 2 1 2 3 2)
              (concatBound (2 * (k + 1) * vFl) (arrayBound vFl fun _ ↦ flipBoundAt isConst)
                (concatBound (4 * vS2)
                  (arrayBound vS2 fun _ ↦ satBaseBoundAt isConst 2 1 2 3 2)
                  (concatBound ((8 * k * k + 2) * vS3)
                    (arrayBound vS3 fun _ ↦ satBaseBoundAt isConst 3 3 2 5 3)
                    (arrayBound (satBaseVars isConst 105 114 17 47 7)
                      fun _ ↦ satBaseBoundAt isConst 105 114 17 47 7)))))))) j ≤
      aeipBoundAt N m n isConst wX wY j := by
  intro vU2 vFl vS2 vS3 k
  have hab : ∀ (step : ℕ) (b : ℕ → ℕ → ℕ) (x : ℕ),
      arrayBound step b x = b (x / step) (x % step) := fun _ _ _ ↦ rfl
  cases isConst
  · rw [aeipBoundAt_def]; simp only [Bool.false_eq_true, ↓reduceIte] at hbX hbY hwX hwY ⊢
    rw [hwX, hwY, hbX, hbY]
    have hxw : aeipXW false wX = 1 := rfl
    have hyw : aeipYW false wY = 1 := rfl
    rw [← hwX, ← hwY, hxw, hyw]
    dsimp only [vU2, vFl, vS2, vS3, k]
    refine concatBound_le _ _ (fun h1 ↦ ?_) (fun h1 ↦ ?_)
    · rw [ite_eq_left h1]
    · refine concatBound_le _ _ (fun h2 ↦ ?_) (fun h2 ↦ ?_)
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      · refine concatBound_le _ _ (fun h3 ↦ ?_) (fun h3 ↦ ?_)
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        · refine concatBound_le _ _ (fun h4 ↦ ?_) (fun h4 ↦ ?_)
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          · refine concatBound_le _ _ (fun h5 ↦ ?_) (fun h5 ↦ ?_)
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_left (by omega), hab]
              exact le_of_eq (congrArg (unifKBoundAt false 2 1 2 3 2)
                (congrArg (· % unifKVars false 2 1 2 3 2) (by omega)))
            · refine concatBound_le _ _ (fun h6 ↦ ?_) (fun h6 ↦ ?_)
              · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_left (by omega), hab]
                exact le_of_eq (congrArg (flipBoundAt false)
                  (congrArg (· % flipVars false) (by omega)))
              · refine concatBound_le _ _ (fun h7 ↦ ?_) (fun h7 ↦ ?_)
                · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hab]
                  exact le_of_eq (congrArg (satBaseBoundAt false 2 1 2 3 2)
                    (congrArg (· % satBaseVars false 2 1 2 3 2) (by omega)))
                · refine concatBound_le _ _ (fun h8 ↦ ?_) (fun h8 ↦ ?_)
                  · rw [ite_eq_right (by omega), ite_eq_right (by omega),
                      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                      ite_eq_right (by omega), ite_eq_left (by omega), hab]
                    exact le_of_eq (congrArg (satBaseBoundAt false 3 3 2 5 3)
                      (congrArg (· % satBaseVars false 3 3 2 5 3) (by omega)))
                  · rw [ite_eq_right (by omega), ite_eq_right (by omega),
                      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                      ite_eq_right (by omega), ite_eq_right (by omega), hab]
                    exact le_of_eq (congrArg (satBaseBoundAt false 105 114 17 47 7)
                      (congrArg (· % satBaseVars false 105 114 17 47 7) (by omega)))
  · rw [aeipBoundAt_def]; simp only [↓reduceIte] at hbX hbY ⊢
    rw [hbX, hbY]
    refine concatBound_le _ _ (fun _ ↦ le_rfl) (fun _ ↦ ?_)
    refine concatBound_le _ _ (fun _ ↦ le_rfl) (fun _ ↦ ?_)
    refine concatBound_le _ _ (fun _ ↦ le_rfl) (fun _ ↦ ?_)
    refine concatBound_le _ _ (fun _ ↦ le_rfl) (fun _ ↦ ?_)
    refine concatBound_le _ _ (fun _ ↦ ?_) (fun _ ↦ ?_)
    · rw [hab, unifKBoundAt_true]
    · refine concatBound_le _ _ (fun _ ↦ ?_) (fun _ ↦ ?_)
      · rw [hab, flipBoundAt_true]
      · refine concatBound_le _ _ (fun _ ↦ ?_) (fun _ ↦ ?_)
        · rw [hab, satBaseBoundAt_true]
        · refine concatBound_le _ _ (fun _ ↦ ?_) (fun _ ↦ ?_)
          · rw [hab, satBaseBoundAt_true]
          · rw [hab, satBaseBoundAt_true]

/-- Witness `SlotBlock` for register R2 (binary indicator `B, F, Z, UX, UY, G` and `F = B`). -/
@[expose] noncomputable def mkSlotR2 {Ω₀ αB αF αZ αUX αUY αG : Type} [Fintype Ω₀] [Fintype αB]
    [Fintype αF]
    (p₀ : PMF Ω₀) (isConst : Bool) (B₀ : Ω₀ → αB) (F₀ : Ω₀ → αF) (Z₀ : Ω₀ → αZ)
    (UX₀ : Ω₀ → αUX) (UY₀ : Ω₀ → αUY) (G₀ : Ω₀ → αG)
    (hBc : supportCardRV p₀ B₀ ≤ 2) (hFc : supportCardRV p₀ F₀ ≤ 2)
    (hZc : supportCardRV p₀ Z₀ ≤ 2) (hUXc : supportCardRV p₀ UX₀ ≤ 2)
    (hUYc : supportCardRV p₀ UY₀ ≤ 2) (hGc : supportCardRV p₀ G₀ ≤ 2)
    (hFB : predUnifEq p₀ F₀ B₀) :
    SlotBlock Ω₀ 9 (fun _ ↦ 2) :=
  have hw2 : constWidth isConst 2 = 1 := by cases isConst <;> decide
  have hb2 : varBound isConst 2 = 2 := by cases isConst <;> decide
  have heq2 : unifEqVars isConst 2 = 3 := by
    have hdef : unifEqVars isConst 2 = 3 * constWidth isConst 2 := rfl
    rw [hdef, hw2]
  castSlot (by rw [hw2, heq2]) (fun j _ ↦ by
      have hcb1 : ∀ (v : ℕ) (b1 b2 : ℕ → ℕ) (x : ℕ),
          concatBound v b1 b2 x = if x < v then b1 x else b2 (x - v) := fun _ _ _ _ ↦ rfl
      have hub : unifEqBoundAt isConst 2 = varBound isConst 2 := rfl
      rw [hcb1, hcb1, hcb1, hcb1, hcb1, hcb1, hub, hb2]; split_ifs <;> rfl)
    (concatSlot (rvSlot p₀ isConst 2 B₀ hBc (by decide))
      (concatSlot (rvSlot p₀ isConst 2 F₀ hFc (by decide))
        (concatSlot (rvSlot p₀ isConst 2 Z₀ hZc (by decide))
          (concatSlot (rvSlot p₀ isConst 2 UX₀ hUXc (by decide))
            (concatSlot (rvSlot p₀ isConst 2 UY₀ hUYc (by decide))
              (concatSlot (rvSlot p₀ isConst 2 G₀ hGc (by decide))
                (mkUnifEqSlot p₀ isConst 2 (by decide) F₀ B₀ hFc hFB)))))))

/-- Witness `SlotBlock` for registers R0 and R1 (`Unif` pairs `(X₁, X₂)` and `(Y₁, Y₂)`). -/
@[expose] noncomputable def mkSlotR01 {Ω₀ α₁ α₂ : Type} [Fintype Ω₀] [Fintype α₁] [Fintype α₂]
    (p₀ : PMF Ω₀) (isConst : Bool) (b : ℕ) (hb : 0 < b)
    (X₁₀ : Ω₀ → α₁) (X₂₀ : Ω₀ → α₂) (h1 : supportCardRV p₀ X₁₀ ≤ b)
    (h2 : supportCardRV p₀ X₂₀ ≤ b) (hU1 : predUnif p₀ X₁₀) (hU2 : predUnif p₀ X₂₀) :
    SlotBlock Ω₀ (6 * constWidth isConst b) (fun _ ↦ varBound isConst b) :=
  castSlot (by
      have huv : unifVars isConst b = 2 * constWidth isConst b := rfl
      rw [huv]; ring)
    (fun j _ ↦ by
      have hcb : ∀ (v : ℕ) (b1 b2 : ℕ → ℕ) (x : ℕ),
          concatBound v b1 b2 x = if x < v then b1 x else b2 (x - v) := fun _ _ _ _ ↦ rfl
      have hub : unifBoundAt isConst b = varBound isConst b := rfl
      rw [hcb, hcb, hcb, hub]; split_ifs <;> rfl)
    (concatSlot (rvSlot p₀ isConst b X₁₀ h1 hb)
      (concatSlot (rvSlot p₀ isConst b X₂₀ h2 hb)
        (concatSlot (mkUnifSlot p₀ isConst b hb X₁₀ h1 hU1)
          (mkUnifSlot p₀ isConst b hb X₂₀ h2 hU2))))

/-- Witness `SlotBlock` for a single index `i` of register R3 (`W_i, V_i, V̄_i`). -/
@[expose] noncomputable def mkSlotR3Item {Ω₀ αW αV αVb : Type} [Fintype Ω₀]
    (p₀ : PMF Ω₀) (isConst : Bool) (k : ℕ) (W₀ : Ω₀ → Fin (k + 1) → αW)
    (V₀ : Ω₀ → Fin (k + 1) → αV) (Vb₀ : Ω₀ → Fin (k + 1) → αVb)
    (hWVVb : ∀ i, supportCardRV p₀ (fun ω ↦ W₀ ω i) ≤ 2 ∧
      supportCardRV p₀ (fun ω ↦ V₀ ω i) ≤ 2 ∧
      supportCardRV p₀ (fun ω ↦ Vb₀ ω i) ≤ 2) (i : Fin (k + 1)) :
    SlotBlock Ω₀ 3 (fun _ ↦ 2) :=
  have hw2 : constWidth isConst 2 = 1 := by cases isConst <;> decide
  have hb2 : varBound isConst 2 = 2 := by cases isConst <;> decide
  castSlot (by rw [hw2]) (fun j _ ↦ by
      have hcb : ∀ (v : ℕ) (b1 b2 : ℕ → ℕ) (x : ℕ),
          concatBound v b1 b2 x = if x < v then b1 x else b2 (x - v) := fun _ _ _ _ ↦ rfl
      rw [hcb, hcb, hb2]; split_ifs <;> rfl)
    (concatSlot (rvSlot p₀ isConst 2 (fun ω ↦ W₀ ω i) (hWVVb i).1 (by decide))
      (concatSlot (rvSlot p₀ isConst 2 (fun ω ↦ V₀ ω i) (hWVVb i).2.1 (by decide))
        (rvSlot p₀ isConst 2 (fun ω ↦ Vb₀ ω i) (hWVVb i).2.2 (by decide))))

/-- Witness `SlotBlock` for register R3 (array of `(W_i, V_i, V̄_i)` triples). -/
@[expose] noncomputable def mkSlotR3 {Ω₀ αW αV αVb : Type} [Fintype Ω₀]
    (p₀ : PMF Ω₀) (isConst : Bool) (k : ℕ) (W₀ : Ω₀ → Fin (k + 1) → αW)
    (V₀ : Ω₀ → Fin (k + 1) → αV) (Vb₀ : Ω₀ → Fin (k + 1) → αVb)
    (hWVVb : ∀ i, supportCardRV p₀ (fun ω ↦ W₀ ω i) ≤ 2 ∧
      supportCardRV p₀ (fun ω ↦ V₀ ω i) ≤ 2 ∧
      supportCardRV p₀ (fun ω ↦ Vb₀ ω i) ≤ 2) :
    SlotBlock Ω₀ (3 * (k + 1)) (fun _ ↦ 2) :=
  castSlot (by ring) (fun j _ ↦ by
      have hab : arrayBound 3 (fun _ _ ↦ 2) j = 2 := rfl
      rw [hab])
    (arraySlot (b := fun _ _ ↦ 2) (k + 1) 3 (mkSlotR3Item p₀ isConst k W₀ V₀ Vb₀ hWVVb))

lemma satBaseVars_pos (isConst : Bool) (kU p₁ q₁ p₂ q₂ : ℕ) :
    0 < satBaseVars isConst kU p₁ q₁ p₂ q₂ := by
  have hdef : satBaseVars isConst kU p₁ q₁ p₂ q₂ =
      constWidth isConst kU + unifKVars isConst kU p₁ q₁ p₂ q₂ := rfl
  rw [hdef]; exact Nat.add_pos_left (constWidth_pos _ _) _

lemma unifKVars_pos (isConst : Bool) (k p₁ q₁ p₂ q₂ : ℕ) :
    0 < unifKVars isConst k p₁ q₁ p₂ q₂ := by
  have huv : unifKVars isConst k p₁ q₁ p₂ q₂ =
      constWidth isConst 2 + constWidth isConst (2 ^ p₁) + constWidth isConst (2 ^ p₂) +
      constWidth isConst (k ^ q₁) + constWidth isConst (k ^ q₂) +
      unifEqVars isConst 2 + unifVars isConst k +
      powVars isConst p₁ 2 (2 ^ p₁) + powVars isConst q₁ k (k ^ q₁) +
      leVars isConst (2 ^ p₁) (k ^ q₁) +
      powVars isConst p₂ 2 (2 ^ p₂) + powVars isConst q₂ k (k ^ q₂) +
      leVars isConst (k ^ q₂) (2 ^ p₂) := rfl
  rw [huv]
  exact Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left
    (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left
      (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left
        (Nat.add_pos_left (constWidth_pos _ _) _) _) _) _) _) _) _) _) _) _) _) _

lemma flipVars_pos (isConst : Bool) : 0 < flipVars isConst := by
  have hfl : flipVars isConst =
      constWidth isConst 4 + constWidth isConst 3 + constWidth isConst 3 +
      unifKVars isConst 4 5 3 9 4 + unifKVars isConst 2 1 2 3 2 +
      unifKVars isConst 3 3 2 5 3 + unifKVars isConst 3 3 2 5 3 := rfl
  rw [hfl]
  exact Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left
    (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left
      (constWidth_pos _ _) _) _) _) _) _) _

lemma witness_prems_lt49 {nv : ℕ} {Ω₀ α₁ α₂ γ₁ γ₂ αZ αB αF αUX αUY : Type} [Fintype Ω₀]
    [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ] [Fintype αB]
    [Fintype αF] [Fintype αUX] [Fintype αUY]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (wX wY bX bY : ℕ)
    (hbX : 0 < bX) (hbY : 0 < bY) (hwX : aeipXW isConst wX = constWidth isConst bX)
    (hwY : aeipYW isConst wY = constWidth isConst bY)
    (hreg3 : aeipR2 isConst wX wY + 9 ≤ nv)
    (X₁₀ : Ω₀ → α₁) (X₂₀ : Ω₀ → α₂) (Y₁₀ : Ω₀ → γ₁) (Y₂₀ : Ω₀ → γ₂) (Z₀ : Ω₀ → αZ)
    (B₀ : Ω₀ → αB) (F₀ : Ω₀ → αF) (UX₀ : Ω₀ → αUX) (UY₀ : Ω₀ → αUY)
    (hX1b : supportCardRV p₀ X₁₀ ≤ bX) (hX2b : supportCardRV p₀ X₂₀ ≤ bX)
    (hY1b : supportCardRV p₀ Y₁₀ ≤ bY) (hY2b : supportCardRV p₀ Y₂₀ ≤ bY)
    (hFc : supportCardRV p₀ F₀ ≤ 2)
    (hRX1 : Realizes T e p₀ (0, aeipXW isConst wX) X₁₀)
    (hRX2 : Realizes T e p₀ (aeipXW isConst wX, aeipXW isConst wX) X₂₀)
    (hRY1 : Realizes T e p₀ (aeipR1 isConst wX, aeipYW isConst wY) Y₁₀)
    (hRY2 : Realizes T e p₀ (aeipR1 isConst wX + aeipYW isConst wY, aeipYW isConst wY) Y₂₀)
    (hRB : Realizes T e p₀ (aeipR2 isConst wX wY, 1) B₀)
    (hRF : Realizes T e p₀ (aeipR2 isConst wX wY + 1, 1) F₀)
    (hRZ : Realizes T e p₀ (aeipR2 isConst wX wY + 2, 1) Z₀)
    (hRUX : Realizes T e p₀ (aeipR2 isConst wX wY + 3, 1) UX₀)
    (hRUY : Realizes T e p₀ (aeipR2 isConst wX wY + 4, 1) UY₀)
    (hUX1 : predUnif p₀ X₁₀) (hUX2 : predUnif p₀ X₂₀)
    (hUY1 : predUnif p₀ Y₁₀) (hUY2 : predUnif p₀ Y₂₀) (hFB : predUnifEq p₀ F₀ B₀)
    (hmUnifX1 : MatchesBlock T e (2 * aeipXW isConst wX) (unifVars isConst bX)
      (mkUnifSlot p₀ isConst bX hbX X₁₀ hX1b hUX1).fn)
    (hmUnifX2 : MatchesBlock T e (4 * aeipXW isConst wX) (unifVars isConst bX)
      (mkUnifSlot p₀ isConst bX hbX X₂₀ hX2b hUX2).fn)
    (hmUnifY1 : MatchesBlock T e (aeipR1 isConst wX + 2 * aeipYW isConst wY) (unifVars isConst bY)
      (mkUnifSlot p₀ isConst bY hbY Y₁₀ hY1b hUY1).fn)
    (hmUnifY2 : MatchesBlock T e (aeipR1 isConst wX + 4 * aeipYW isConst wY) (unifVars isConst bY)
      (mkUnifSlot p₀ isConst bY hbY Y₂₀ hY2b hUY2).fn)
    (hmFB : MatchesBlock T e (aeipR2 isConst wX wY + 6) (unifEqVars isConst 2)
      (mkUnifEqSlot p₀ isConst 2 (by decide) F₀ B₀ hFc hFB).fn)
    (hM_X1U : mutualInfoBits p₀ X₁₀ UX₀ = 0) (hM_X2U : mutualInfoBits p₀ X₂₀ UX₀ = 0)
    (hC_X1 : condEntropyBits p₀ X₁₀ (fun ω ↦ (X₂₀ ω, UX₀ ω)) = 0)
    (hC_X2 : condEntropyBits p₀ X₂₀ (fun ω ↦ (X₁₀ ω, UX₀ ω)) = 0)
    (hC_UX : condEntropyBits p₀ UX₀ (fun ω ↦ (X₁₀ ω, X₂₀ ω)) = 0)
    (hM_Y1U : mutualInfoBits p₀ Y₁₀ UY₀ = 0) (hM_Y2U : mutualInfoBits p₀ Y₂₀ UY₀ = 0)
    (hC_Y1 : condEntropyBits p₀ Y₁₀ (fun ω ↦ (Y₂₀ ω, UY₀ ω)) = 0)
    (hC_Y2 : condEntropyBits p₀ Y₂₀ (fun ω ↦ (Y₁₀ ω, UY₀ ω)) = 0)
    (hC_UY : condEntropyBits p₀ UY₀ (fun ω ↦ (Y₁₀ ω, Y₂₀ ω)) = 0)
    (hI1 : mutualInfoBits p₀ (fun ω ↦ ((X₁₀ ω, X₂₀ ω), (Y₁₀ ω, Y₂₀ ω))) Z₀ = 0)
    (hI2 : mutualInfoBits p₀ (fun ω ↦ ((X₁₀ ω, X₂₀ ω), Z₀ ω)) (fun ω ↦ (Y₁₀ ω, Y₂₀ ω)) = 0)
    (hI3 : mutualInfoBits p₀ (fun ω ↦ ((Y₁₀ ω, Y₂₀ ω), Z₀ ω)) (fun ω ↦ (X₁₀ ω, X₂₀ ω)) = 0)
    (D : TilingSystem) (t : ℕ) (ht49 : t < 49) :
    cmiBit T (aeipPremBit D isConst wX wY t) = 0 := by
  let r1 := aeipR1 isConst wX; let r2 := aeipR2 isConst wX wY
  have hw2 : constWidth isConst 2 = 1 := by cases isConst <;> decide
  rw [cmiBit_congr T fun _ _ _ _ ↦ aeipPremBit_lt49 D isConst wX wY t _ _ ht49]
  have hr1_eq : r1 = 6 * aeipXW isConst wX := rfl
  have hr2_eq : r2 = 6 * aeipXW isConst wX + 6 * aeipYW isConst wY := rfl
  have hr2' : aeipR2 isConst wX wY = 6 * aeipXW isConst wX + 6 * aeipYW isConst wY := rfl
  have huvX : unifVars isConst bX = 2 * constWidth isConst bX := rfl
  have huvY : unifVars isConst bY = 2 * constWidth isConst bY := rfl
  have hueq2 : unifEqVars isConst 2 = 3 * constWidth isConst 2 := rfl
  by_cases ht24 : t < 24
  · let kk := t / 6; let lt := t % 6
    have hkk : kk < 4 := by omega
    have hlt : lt < 6 := Nat.mod_lt _ (by decide)
    have ht_eq : t = 6 * kk + lt := by omega
    rw [ht_eq]
    rcases (by omega : kk = 0 ∨ kk = 1 ∨ kk = 2 ∨ kk = 3) with hk | hk | hk | hk <;> rw [hk]
    · have hsat := mkUnifSlot_sat T e p₀ hpmf isConst bX hbX (0, aeipXW isConst wX)
        X₁₀ hX1b hUX1 (2 * aeipXW isConst wX)
        (by rw [huvX, ← hwX]; rw [hr2'] at hreg3; omega)
        hRX1 hmUnifX1 lt hlt
      rw [← hsat]; exact cmiBit_congr T fun s _ j _ ↦ by
        rw [aeipPreambleBit_lt24 _ _ _ 0 lt s j (by omega) hlt, ite_eq_left rfl]
        have hup : ∀ s j, unifPredHas isConst bX (0, aeipXW isConst wX)
            (2 * aeipXW isConst wX) lt s j =
            triplePredHas (0, aeipXW isConst wX) (2 * aeipXW isConst wX, constWidth isConst bX)
              (2 * aeipXW isConst wX + constWidth isConst bX, constWidth isConst bX) lt s j :=
          fun _ _ ↦ rfl
        rw [hup, hwX]; ring_nf
    · have hsat := mkUnifSlot_sat T e p₀ hpmf isConst bX hbX
        (aeipXW isConst wX, aeipXW isConst wX) X₂₀ hX2b hUX2
        (4 * aeipXW isConst wX)
        (by rw [huvX, ← hwX]; rw [hr2'] at hreg3; omega)
        hRX2 hmUnifX2 lt hlt
      rw [← hsat]; exact cmiBit_congr T fun s _ j _ ↦ by
        rw [aeipPreambleBit_lt24 _ _ _ 1 lt s j (by omega) hlt, ite_eq_right (by decide),
          ite_eq_left rfl]
        have hup : ∀ s j, unifPredHas isConst bX (aeipXW isConst wX, aeipXW isConst wX)
            (4 * aeipXW isConst wX) lt s j =
            triplePredHas (aeipXW isConst wX, aeipXW isConst wX)
              (4 * aeipXW isConst wX, constWidth isConst bX)
              (4 * aeipXW isConst wX + constWidth isConst bX, constWidth isConst bX) lt s j :=
          fun _ _ ↦ rfl
        rw [hup, hwX]; ring_nf
    · have hsat := mkUnifSlot_sat T e p₀ hpmf isConst bY hbY (r1, aeipYW isConst wY)
        Y₁₀ hY1b hUY1 (r1 + 2 * aeipYW isConst wY)
        (by rw [huvY, ← hwY]; rw [hr1_eq]; rw [hr2'] at hreg3; omega)
        hRY1 hmUnifY1 lt hlt
      rw [← hsat]; exact cmiBit_congr T fun s _ j _ ↦ by
        rw [aeipPreambleBit_lt24 _ _ _ 2 lt s j (by omega) hlt, ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_left rfl]
        have hup : ∀ s j, unifPredHas isConst bY (r1, aeipYW isConst wY)
            (r1 + 2 * aeipYW isConst wY) lt s j =
            triplePredHas (r1, aeipYW isConst wY)
              (r1 + 2 * aeipYW isConst wY, constWidth isConst bY)
              (r1 + 2 * aeipYW isConst wY + constWidth isConst bY, constWidth isConst bY)
              lt s j := fun _ _ ↦ rfl
        rw [hup, hwY, hr1_eq]; ring_nf
    · have hsat := mkUnifSlot_sat T e p₀ hpmf isConst bY hbY
        (r1 + aeipYW isConst wY, aeipYW isConst wY) Y₂₀ hY2b hUY2
        (r1 + 4 * aeipYW isConst wY)
        (by rw [huvY, ← hwY]; rw [hr1_eq]; rw [hr2'] at hreg3; omega)
        hRY2 hmUnifY2 lt hlt
      rw [← hsat]; exact cmiBit_congr T fun s _ j _ ↦ by
        rw [aeipPreambleBit_lt24 _ _ _ 3 lt s j (by omega) hlt, ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide)]
        have hup : ∀ s j, unifPredHas isConst bY (r1 + aeipYW isConst wY, aeipYW isConst wY)
            (r1 + 4 * aeipYW isConst wY) lt s j =
            triplePredHas (r1 + aeipYW isConst wY, aeipYW isConst wY)
              (r1 + 4 * aeipYW isConst wY, constWidth isConst bY)
              (r1 + 4 * aeipYW isConst wY + constWidth isConst bY, constWidth isConst bY)
              lt s j := fun _ _ ↦ rfl
        rw [hup, hwY, hr1_eq]; ring_nf
  · by_cases ht37 : t < 37
    · rw [cmiBit_congr T fun s _ j _ ↦
        aeipPreambleBit_t24_36 isConst wX wY t s j (by omega) (by omega)]
      let bX1 := blkMem (0, aeipXW isConst wX)
      let bX2 := blkMem (aeipXW isConst wX, aeipXW isConst wX)
      let bY1 := blkMem (r1, aeipYW isConst wY)
      let bY2 := blkMem (r1 + aeipYW isConst wY, aeipYW isConst wY)
      let bZ := blkMem (r2 + 2, 1)
      let bUX := blkMem (r2 + 3, 1)
      let bUY := blkMem (r2 + 4, 1)
      rcases (by omega : t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 ∨ t = 29 ∨ t = 30 ∨
          t = 31 ∨ t = 32 ∨ t = 33 ∨ t = 34 ∨ t = 35 ∨ t = 36) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (cmiBit_congr T fun _ _ _ _ ↦ by rw [← hr2_eq]; rfl).trans
          (mi_bit_eq_zero_of_realizes T e p₀ hpmf _ _ X₁₀ UX₀ hRX1 hRUX hM_X1U)
      · exact (cmiBit_congr T fun _ _ _ _ ↦ by rw [← hr2_eq]; rfl).trans
          (mi_bit_eq_zero_of_realizes T e p₀ hpmf _ _ X₂₀ UX₀ hRX2 hRUX hM_X2U)
      · exact (cmiBit_congr T fun _ _ _ _ ↦ by
          dsimp only [bX2, bUX]; rw [← hr2_eq]; rfl).trans
          (ce_bit_eq_zero_of_realizes T e p₀ hpmf _ _ X₁₀ (fun ω ↦ (X₂₀ ω, UX₀ ω))
            hRX1 (realizes_union T e p₀ bX2 bUX X₂₀ UX₀ hRX2 hRUX) hC_X1)
      · exact (cmiBit_congr T fun _ _ _ _ ↦ by
          dsimp only [bX1, bUX]; rw [← hr2_eq]; rfl).trans
          (ce_bit_eq_zero_of_realizes T e p₀ hpmf _ _ X₂₀ (fun ω ↦ (X₁₀ ω, UX₀ ω))
            hRX2 (realizes_union T e p₀ bX1 bUX X₁₀ UX₀ hRX1 hRUX) hC_X2)
      · exact (cmiBit_congr T fun _ _ _ _ ↦ by
          dsimp only [bX1, bX2]; rw [← hr2_eq]; rfl).trans
          (ce_bit_eq_zero_of_realizes T e p₀ hpmf _ _ UX₀ (fun ω ↦ (X₁₀ ω, X₂₀ ω))
            hRUX (realizes_union T e p₀ bX1 bX2 X₁₀ X₂₀ hRX1 hRX2) hC_UX)
      · exact (cmiBit_congr T fun _ _ _ _ ↦ by rw [← hr2_eq, ← hr1_eq]; rfl).trans
          (mi_bit_eq_zero_of_realizes T e p₀ hpmf _ _ Y₁₀ UY₀ hRY1 hRUY hM_Y1U)
      · exact (cmiBit_congr T fun _ _ _ _ ↦ by rw [← hr2_eq, ← hr1_eq]; rfl).trans
          (mi_bit_eq_zero_of_realizes T e p₀ hpmf _ _ Y₂₀ UY₀ hRY2 hRUY hM_Y2U)
      · exact (cmiBit_congr T fun _ _ _ _ ↦ by
          dsimp only [bX1, bX2, bY1, bY2, bZ, bUX, bUY]; rw [← hr2_eq, ← hr1_eq]; rfl).trans
          (ce_bit_eq_zero_of_realizes T e p₀ hpmf _ _ Y₁₀ (fun ω ↦ (Y₂₀ ω, UY₀ ω))
            hRY1 (realizes_union T e p₀ bY2 bUY Y₂₀ UY₀ hRY2 hRUY) hC_Y1)
      · exact (cmiBit_congr T fun _ _ _ _ ↦ by
          dsimp only [bX1, bX2, bY1, bY2, bZ, bUX, bUY]; rw [← hr2_eq, ← hr1_eq]; rfl).trans
          (ce_bit_eq_zero_of_realizes T e p₀ hpmf _ _ Y₂₀ (fun ω ↦ (Y₁₀ ω, UY₀ ω))
            hRY2 (realizes_union T e p₀ bY1 bUY Y₁₀ UY₀ hRY1 hRUY) hC_Y2)
      · exact (cmiBit_congr T fun _ _ _ _ ↦ by
          dsimp only [bX1, bX2, bY1, bY2, bZ, bUX, bUY]; rw [← hr2_eq, ← hr1_eq]; rfl).trans
          (ce_bit_eq_zero_of_realizes T e p₀ hpmf _ _ UY₀ (fun ω ↦ (Y₁₀ ω, Y₂₀ ω))
            hRUY (realizes_union T e p₀ bY1 bY2 Y₁₀ Y₂₀ hRY1 hRY2) hC_UY)
      · have hX12 := realizes_union T e p₀ bX1 bX2 X₁₀ X₂₀ hRX1 hRX2
        have hX12Y1 := realizes_union T e p₀ (fun j ↦ bX1 j || bX2 j) bY1
          (fun ω ↦ (X₁₀ ω, X₂₀ ω)) Y₁₀ hX12 hRY1
        have hXY := realizes_union T e p₀ (fun j ↦ (bX1 j || bX2 j) || bY1 j) bY2
          (fun ω ↦ ((X₁₀ ω, X₂₀ ω), Y₁₀ ω)) Y₂₀ hX12Y1 hRY2
        have hmi : mutualInfoBits p₀ (fun ω ↦ (((X₁₀ ω, X₂₀ ω), Y₁₀ ω), Y₂₀ ω)) Z₀ = 0 := by
          rw [mi_congr_of_eq_iff_on_support
            (A₂ := fun ω ↦ ((X₁₀ ω, X₂₀ ω), (Y₁₀ ω, Y₂₀ ω)))
            (fun _ _ _ _ ↦ by simp only [Prod.mk.injEq, and_assoc])
            (fun _ _ _ _ ↦ Iff.rfl)]
          exact hI1
        exact (cmiBit_congr T fun _ _ _ _ ↦ by
          dsimp only [bX1, bX2, bY1, bY2, bZ, bUX, bUY]; rw [← hr2_eq, ← hr1_eq]; rfl).trans
          (mi_bit_eq_zero_of_realizes T e p₀ hpmf _ bZ _ Z₀ hXY hRZ hmi)
      · have hX12 := realizes_union T e p₀ bX1 bX2 X₁₀ X₂₀ hRX1 hRX2
        have hXZ := realizes_union T e p₀ (fun j ↦ bX1 j || bX2 j) bZ
          (fun ω ↦ (X₁₀ ω, X₂₀ ω)) Z₀ hX12 hRZ
        have hYY := realizes_union T e p₀ bY1 bY2 Y₁₀ Y₂₀ hRY1 hRY2
        exact (cmiBit_congr T fun _ _ _ _ ↦ by
          dsimp only [bX1, bX2, bY1, bY2, bZ, bUX, bUY]; rw [← hr2_eq, ← hr1_eq]; rfl).trans
          (mi_bit_eq_zero_of_realizes T e p₀ hpmf _ _ _ _ hXZ hYY hI2)
      · have hY12 := realizes_union T e p₀ bY1 bY2 Y₁₀ Y₂₀ hRY1 hRY2
        have hYZ := realizes_union T e p₀ (fun j ↦ bY1 j || bY2 j) bZ
          (fun ω ↦ (Y₁₀ ω, Y₂₀ ω)) Z₀ hY12 hRZ
        have hXX := realizes_union T e p₀ bX1 bX2 X₁₀ X₂₀ hRX1 hRX2
        exact (cmiBit_congr T fun _ _ _ _ ↦ by
          dsimp only [bX1, bX2, bY1, bY2, bZ, bUX, bUY]; rw [← hr2_eq, ← hr1_eq]; rfl).trans
          (mi_bit_eq_zero_of_realizes T e p₀ hpmf _ _ _ _ hYZ hXX hI3)
    · have ht_eq : t = 37 + (t - 37) := by omega
      have hlt : t - 37 < 12 := by omega
      have hsat := mkUnifEqSlot_sat T e p₀ hpmf isConst 2 (by decide) (r2 + 1, 1) (r2, 1)
        F₀ B₀ hFc hFB (r2 + 6) (by dsimp only [r2]; rw [hueq2, hw2]; omega) hRF hRB hmFB
        (t - 37) (by rw [unifEqPrems_eq]; exact hlt)
      rw [← hsat, ht_eq]
      exact cmiBit_congr T fun s _ j _ ↦ by
        rw [aeipPreambleBit_t37 isConst wX wY (t - 37) s j hlt]
        simp only [Nat.add_sub_cancel_left]; rfl

lemma witness_prems_49_53 {nv N : ℕ} {Ω₀ α₁ α₂ γ₁ γ₂ αZ αF αG αW αV αVb : Type}
    [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ]
    [Fintype αF] [Fintype αG] [Fintype αW] [Fintype αV] [Fintype αVb]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (wX wY : ℕ)
    (hreg4 : aeipR3 isConst wX wY + 3 * (4 * N + 1) ≤ nv)
    (X₁₀ : Ω₀ → α₁) (X₂₀ : Ω₀ → α₂) (Y₁₀ : Ω₀ → γ₁) (Y₂₀ : Ω₀ → γ₂) (Z₀ : Ω₀ → αZ)
    (F₀ : Ω₀ → αF) (G₀ : Ω₀ → αG)
    (W₀ : Ω₀ → Fin (4 * N + 1) → αW) (V₀ : Ω₀ → Fin (4 * N + 1) → αV)
    (Vb₀ : Ω₀ → Fin (4 * N + 1) → αVb)
    (hRF : Realizes T e p₀ (aeipR2 isConst wX wY + 1, 1) F₀)
    (hRG : Realizes T e p₀ (aeipR2 isConst wX wY + 5, 1) G₀)
    (hR_W : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv (aeipIsW N isConst wX wY)) ω₁ =
        T.proj (boolSet nv (aeipIsW N isConst wX wY)) ω₂ ↔ W₀ (e ω₁) = W₀ (e ω₂)))
    (hR_VVbF : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv (aeipIsVVbF N isConst wX wY)) ω₁ =
        T.proj (boolSet nv (aeipIsVVbF N isConst wX wY)) ω₂ ↔
        (V₀ (e ω₁), Vb₀ (e ω₁), F₀ (e ω₁)) = (V₀ (e ω₂), Vb₀ (e ω₂), F₀ (e ω₂))))
    (hR_E : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv (aeipEHas isConst wX wY true true true true true)) ω₁ =
        T.proj (boolSet nv (aeipEHas isConst wX wY true true true true true)) ω₂ ↔
        (X₁₀ (e ω₁), X₂₀ (e ω₁), Y₁₀ (e ω₁), Y₂₀ (e ω₁), Z₀ (e ω₁)) =
        (X₁₀ (e ω₂), X₂₀ (e ω₂), Y₁₀ (e ω₂), Y₂₀ (e ω₂), Z₀ (e ω₂))))
    (hRV : ∀ i : Fin (4 * N + 1), Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 1, 1)
      (fun ω ↦ V₀ ω i))
    (hRVb : ∀ i : Fin (4 * N + 1), Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 2, 1)
      (fun ω ↦ Vb₀ ω i))
    (hMW : mutualInfoBits p₀ W₀ (fun ω ↦ (F₀ ω, G₀ ω)) = 0)
    (hCW : condEntropyBits p₀ W₀ (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) = 0)
    (hCMI : condMutualInfoBits p₀ (fun ω ↦ (V₀ ω, Vb₀ ω, F₀ ω))
      (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) W₀ = 0)
    (hCuV : condEntropyBits p₀ F₀ (fun ω ↦ (maskRV V₀ Finset.univ ω, maskRV Vb₀ ∅ ω, W₀ ω)) = 0)
    (hCuVb : condEntropyBits p₀ F₀ (fun ω ↦ (maskRV V₀ ∅ ω, maskRV Vb₀ Finset.univ ω, W₀ ω)) = 0)
    (D : TilingSystem) (hN : D.numTiles = N) (t : ℕ) (h49 : 49 ≤ t) (h53 : t ≤ 53) :
    cmiBit T (aeipPremBit D isConst wX wY t) = 0 := by
  subst hN
  rw [cmiBit_congr T fun s _ j _ ↦ aeipPremBit_fixed D isConst wX wY t s j h49 h53]
  have hR_Vuniv := realizes_VFilter T e p₀ isConst wX wY hreg4 V₀ hRV Finset.univ
    (fun _ ↦ true) (fun _ ↦ by simp)
  have hR_Vbuniv := realizes_VbFilter T e p₀ isConst wX wY hreg4 Vb₀ hRVb Finset.univ
    (fun _ ↦ true) (fun _ ↦ by simp)
  rcases (by omega : t = 49 ∨ t = 50 ∨ t = 51 ∨ t = 52 ∨ t = 53) with
    rfl | rfl | rfl | rfl | rfl
  · exact (cmiBit_congr T fun _ _ _ _ ↦ by simp).trans
      (mi_bit_eq_zero_of_realizes T e p₀ hpmf _ _ W₀ (fun ω ↦ (F₀ ω, G₀ ω))
        hR_W (realizes_union T e p₀ _ _ F₀ G₀ hRF hRG) hMW)
  · exact (cmiBit_congr T fun _ _ _ _ ↦ by simp).trans
      (ce_bit_eq_zero_of_realizes T e p₀ hpmf _ _ W₀ _ hR_W hR_E hCW)
  · exact (cmiBit_congr T fun _ _ _ _ ↦ by simp).trans
      (cmiBit_eq_zero_of_realizes T e p₀ hpmf
        (fun s j ↦ if s = 0 then aeipIsVVbF D.numTiles isConst wX wY j
          else if s = 1 then aeipEHas isConst wX wY true true true true true j
          else aeipIsW D.numTiles isConst wX wY j)
        (fun ω ↦ (V₀ ω, Vb₀ ω, F₀ ω)) (fun ω ↦ (X₁₀ ω, X₂₀ ω, Y₁₀ ω, Y₂₀ ω, Z₀ ω)) W₀
        (fun ω₁ ω₂ h1 h2 ↦ hR_VVbF ω₁ ω₂ h1 h2)
        (fun ω₁ ω₂ h1 h2 ↦ hR_E ω₁ ω₂ h1 h2)
        (fun ω₁ ω₂ h1 h2 ↦ hR_W ω₁ ω₂ h1 h2) hCMI)
  · obtain ⟨ω₀, _⟩ := p₀.support_nonempty
    have hce : condEntropyBits p₀ F₀ (fun ω ↦ (maskRV V₀ Finset.univ ω, W₀ ω)) = 0 := by
      have h1 := condEntropyBits_comp_inj_right p₀ F₀
        (fun ω ↦ (maskRV V₀ Finset.univ ω, W₀ ω))
        (show Function.Injective (fun z : (Fin (4 * D.numTiles + 1) → Option αV) × _ ↦
          (z.1, maskRV Vb₀ ∅ ω₀, z.2)) from
          fun ⟨a1, a2⟩ ⟨b1, b2⟩ h ↦ by
            simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, _, rfl⟩; rfl)
      have hcomp : (fun ω ↦ (maskRV V₀ Finset.univ ω, maskRV Vb₀ ∅ ω, W₀ ω)) =
          (fun z : (Fin (4 * D.numTiles + 1) → Option αV) × _ ↦
            (z.1, maskRV Vb₀ ∅ ω₀, z.2)) ∘
            (fun ω ↦ (maskRV V₀ Finset.univ ω, W₀ ω)) := by
        ext ω : 1; simp only [Function.comp_apply, Prod.mk.injEq, true_and, and_true]
        ext x; simp
      rw [hcomp] at hCuV; exact h1.1 hCuV
    exact (cmiBit_congr T fun _ _ _ _ ↦ by simp).trans
      (ce_bit_eq_zero_of_realizes T e p₀ hpmf _ _ F₀ _ hRF
        (realizes_union T e p₀ _ _ _ W₀ hR_Vuniv hR_W) hce)
  · obtain ⟨ω₀, _⟩ := p₀.support_nonempty
    have hce : condEntropyBits p₀ F₀ (fun ω ↦ (maskRV Vb₀ Finset.univ ω, W₀ ω)) = 0 := by
      have h1 := condEntropyBits_comp_inj_right p₀ F₀
        (fun ω ↦ (maskRV Vb₀ Finset.univ ω, W₀ ω))
        (show Function.Injective (fun z : (Fin (4 * D.numTiles + 1) → Option αVb) × _ ↦
          (maskRV V₀ ∅ ω₀, z.1, z.2)) from
          fun ⟨a1, a2⟩ ⟨b1, b2⟩ h ↦ by
            simp only [Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; rfl)
      have hcomp : (fun ω ↦ (maskRV V₀ ∅ ω, maskRV Vb₀ Finset.univ ω, W₀ ω)) =
          (fun z : (Fin (4 * D.numTiles + 1) → Option αVb) × _ ↦
            (maskRV V₀ ∅ ω₀, z.1, z.2)) ∘
            (fun ω ↦ (maskRV Vb₀ Finset.univ ω, W₀ ω)) := by
        ext ω : 1; simp only [Function.comp_apply, Prod.mk.injEq, and_true]
        ext x; simp
      rw [hcomp] at hCuVb; exact h1.1 hCuVb
    exact (cmiBit_congr T fun _ _ _ _ ↦ by simp).trans
      (ce_bit_eq_zero_of_realizes T e p₀ hpmf _ _ F₀ _ hRF
        (realizes_union T e p₀ _ _ _ W₀ hR_Vbuniv hR_W) hce)

lemma witness_prems_c0_c1 {nv N : ℕ} {Ω₀ αF αW αV αVb : Type}
    [Fintype αF] [Fintype αW] [Fintype αV] [Fintype αVb]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (hpmf : T.pmf = p₀.map e.symm) (isConst : Bool) (wX wY : ℕ)
    (hreg4 : aeipR3 isConst wX wY + 3 * (4 * N + 1) ≤ nv)
    (F₀ : Ω₀ → αF) (W₀ : Ω₀ → Fin (4 * N + 1) → αW)
    (V₀ : Ω₀ → Fin (4 * N + 1) → αV) (Vb₀ : Ω₀ → Fin (4 * N + 1) → αVb)
    (hRF : Realizes T e p₀ (aeipR2 isConst wX wY + 1, 1) F₀)
    (hRW : ∀ i : Fin (4 * N + 1), Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1, 1)
      (fun ω ↦ W₀ ω i))
    (hRV : ∀ i : Fin (4 * N + 1), Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 1, 1)
      (fun ω ↦ V₀ ω i))
    (hRVb : ∀ i : Fin (4 * N + 1), Realizes T e p₀ (aeipR3 isConst wX wY + 3 * i.1 + 2, 1)
      (fun ω ↦ Vb₀ ω i))
    (hR_W : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv (aeipIsW N isConst wX wY)) ω₁ =
        T.proj (boolSet nv (aeipIsW N isConst wX wY)) ω₂ ↔ W₀ (e ω₁) = W₀ (e ω₂)))
    (hSwCE : ∀ i : Fin (4 * N + 1),
      condEntropyBits p₀ (fun ω ↦ (V₀ ω i, Vb₀ ω i)) (fun ω ↦ (W₀ ω i, F₀ ω)) = 0)
    (hSwCMI : ∀ i : Fin (4 * N + 1),
      condMutualInfoBits p₀ (fun ω ↦ V₀ ω i) (fun ω ↦ Vb₀ ω i) (fun ω ↦ W₀ ω i) = 0)
    (hCol1 : ∀ i j : Fin (4 * N), i < j →
      condEntropyBits p₀ F₀ (fun ω ↦
        (maskRV V₀ {i.castSucc, j.castSucc} ω, maskRV Vb₀ {Fin.last (4 * N)} ω, W₀ ω)) = 0)
    (hCol2 : ∀ i j : Fin (4 * N), i < j →
      condEntropyBits p₀ F₀ (fun ω ↦
        (maskRV V₀ {Fin.last (4 * N)} ω, maskRV Vb₀ {i.castSucc, j.castSucc} ω, W₀ ω)) = 0)
    (D : TilingSystem) (hN : D.numTiles = N) (t : ℕ)
    (ht54 : 54 ≤ t) (htc2 : t < 54 + 2 * (4 * N + 1) + 2 * (4 * N) * (4 * N)) :
    cmiBit T (aeipPremBit D isConst wX wY t) = 0 := by
  subst hN
  let k := 4 * D.numTiles; let c1 := 54 + 2 * (k + 1)
  by_cases htc1 : t < c1
  · let dt := t - 54; let idx := dt / 2; let sub := dt % 2
    have hidx : idx < k + 1 := by omega
    have hsub : sub < 2 := Nat.mod_lt _ (by decide)
    have ht_eq : t = 54 + (2 * idx + sub) := by omega
    rw [ht_eq, cmiBit_congr T fun s _ j _ ↦
      aeipPremBit_c0 D isConst wX wY idx sub s j hidx hsub]
    let ii : Fin (k + 1) := ⟨idx, hidx⟩
    let r2 := aeipR2 isConst wX wY; let r3 := aeipR3 isConst wX wY
    by_cases hs0 : sub = 0
    · refine (cmiBit_congr T fun _ _ _ _ ↦ by dsimp only [r2, r3]; simp [hs0]).trans
        (ce_bit_eq_zero_of_realizes T e p₀ hpmf
          (fun j ↦ blkMem (r3 + 3 * idx + 1, 1) j || blkMem (r3 + 3 * idx + 2, 1) j)
          (fun j ↦ blkMem (r3 + 3 * idx, 1) j || blkMem (r2 + 1, 1) j)
          (fun ω ↦ (V₀ ω ii, Vb₀ ω ii)) (fun ω ↦ (W₀ ω ii, F₀ ω))
          (realizes_union T e p₀ (blkMem (r3 + 3 * idx + 1, 1))
            (blkMem (r3 + 3 * idx + 2, 1)) (fun ω ↦ V₀ ω ii) (fun ω ↦ Vb₀ ω ii)
            (hRV ii) (hRVb ii))
          (realizes_union T e p₀ (blkMem (r3 + 3 * idx, 1))
            (blkMem (r2 + 1, 1)) (fun ω ↦ W₀ ω ii) F₀ (hRW ii) hRF) (hSwCE ii))
    · refine (cmiBit_congr T fun _ _ _ _ ↦ by dsimp only [r2, r3]; simp [hs0]).trans
        (cmiBit_eq_zero_of_realizes T e p₀ hpmf
          (fun s j ↦ if s = 0 then blkMem (r3 + 3 * idx + 1, 1) j
            else if s = 1 then blkMem (r3 + 3 * idx + 2, 1) j else blkMem (r3 + 3 * idx, 1) j)
          (fun ω ↦ V₀ ω ii) (fun ω ↦ Vb₀ ω ii) (fun ω ↦ W₀ ω ii)
          (fun ω₁ ω₂ h1 h2 ↦ by simpa [boolSet_eq_of_forall] using hRV ii ω₁ ω₂ h1 h2)
          (fun ω₁ ω₂ h1 h2 ↦ by simpa [boolSet_eq_of_forall] using hRVb ii ω₁ ω₂ h1 h2)
          (fun ω₁ ω₂ h1 h2 ↦ by simpa [boolSet_eq_of_forall] using hRW ii ω₁ ω₂ h1 h2)
          (hSwCMI ii))
  · have hkk : 2 * (4 * D.numTiles) * (4 * D.numTiles) = k * k + k * k := by dsimp [k]; ring
    rw [hkk] at htc2
    let dt := t - c1; let neg : Bool := decide (k * k ≤ dt)
    let qr := if neg then dt - k * k else dt
    have hqr : qr < k * k := by
      dsimp only [qr, neg]
      by_cases hle : k * k ≤ dt
      · simp only [decide_eq_true hle, ↓reduceIte]; dsimp only [dt, c1] at hle ⊢; omega
      · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]; omega
    have hk0 : 0 < k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      rw [hk0'] at hqr; simp at hqr
    let ii : Fin k := ⟨qr / k, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    let ll : Fin k := ⟨qr % k, Nat.mod_lt _ hk0⟩
    have ht_eq : t = c1 + (if neg then k * k + (ii.1 * k + ll.1) else ii.1 * k + ll.1) := by
      have hdm : ii.1 * k + ll.1 = qr := by dsimp [ii, ll]; rw [mul_comm, Nat.div_add_mod]
      dsimp only [qr, neg] at hdm ⊢
      by_cases hle : k * k ≤ dt
      · simp only [decide_eq_true hle, ↓reduceIte] at hdm ⊢; omega
      · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte] at hdm ⊢; omega
    by_cases hil : ii < ll
    · rw [ht_eq, cmiBit_congr T fun s _ j _ ↦
        aeipPremBit_c1 D isConst wX wY neg ii ll hil s j]
      cases hneg : neg
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hcV : ∀ x : Fin (k + 1),
            x ∈ ({ii.castSucc, ll.castSucc} : Finset (Fin (k + 1))) ↔
              decide (x.1 = ii.1 ∨ x.1 = ll.1) = true := fun x ↦ by simp [Fin.ext_iff]
        have hcVb : ∀ x : Fin (k + 1),
            x ∈ ({Fin.last k} : Finset (Fin (k + 1))) ↔
              decide (x.1 = k) = true := fun x ↦ by simp [Fin.ext_iff]
        let sV := aeipVFilter D.numTiles isConst wX wY (fun x ↦ decide (x = ii.1 ∨ x = ll.1))
        let sVb := aeipVbFilter D.numTiles isConst wX wY (fun x ↦ decide (x = k))
        have hCond := realizes_union T e p₀ (fun j ↦ sV j || sVb j)
          (aeipIsW D.numTiles isConst wX wY)
          (fun ω ↦ (maskRV V₀ {ii.castSucc, ll.castSucc} ω, maskRV Vb₀ {Fin.last k} ω)) W₀
          (realizes_union T e p₀ sV sVb
            (maskRV V₀ {ii.castSucc, ll.castSucc}) (maskRV Vb₀ {Fin.last k})
            (realizes_VFilter T e p₀ isConst wX wY hreg4 V₀ hRV _ _ hcV)
            (realizes_VbFilter T e p₀ isConst wX wY hreg4 Vb₀ hRVb _ _ hcVb)) hR_W
        have hce : condEntropyBits p₀ F₀
            (fun ω ↦ ((maskRV V₀ {ii.castSucc, ll.castSucc} ω,
              maskRV Vb₀ {Fin.last k} ω), W₀ ω)) = 0 := by
          have h1 := condEntropyBits_comp_inj_right p₀ F₀
            (fun ω ↦ (maskRV V₀ {ii.castSucc, ll.castSucc} ω,
              maskRV Vb₀ {Fin.last k} ω, W₀ ω))
            (show Function.Injective (fun z : (Fin (k + 1) → Option αV) ×
                (Fin (k + 1) → Option αVb) × (Fin (k + 1) → αW) ↦ ((z.1, z.2.1), z.2.2)) from
              fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h ↦ by
                simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl)
          exact h1.2 (hCol1 ii ll hil)
        exact ce_bit_eq_zero_of_realizes T e p₀ hpmf _ _ F₀ _ hRF hCond hce
      · simp only [↓reduceIte]
        have hcV : ∀ x : Fin (k + 1),
            x ∈ ({Fin.last k} : Finset (Fin (k + 1))) ↔
              decide (x.1 = k) = true := fun x ↦ by simp [Fin.ext_iff]
        have hcVb : ∀ x : Fin (k + 1),
            x ∈ ({ii.castSucc, ll.castSucc} : Finset (Fin (k + 1))) ↔
              decide (x.1 = ii.1 ∨ x.1 = ll.1) = true := fun x ↦ by simp [Fin.ext_iff]
        let sV := aeipVFilter D.numTiles isConst wX wY (fun x ↦ decide (x = k))
        let sVb := aeipVbFilter D.numTiles isConst wX wY (fun x ↦ decide (x = ii.1 ∨ x = ll.1))
        have hCond := realizes_union T e p₀ (fun j ↦ sV j || sVb j)
          (aeipIsW D.numTiles isConst wX wY)
          (fun ω ↦ (maskRV V₀ {Fin.last k} ω, maskRV Vb₀ {ii.castSucc, ll.castSucc} ω)) W₀
          (realizes_union T e p₀ sV sVb
            (maskRV V₀ {Fin.last k}) (maskRV Vb₀ {ii.castSucc, ll.castSucc})
            (realizes_VFilter T e p₀ isConst wX wY hreg4 V₀ hRV _ _ hcV)
            (realizes_VbFilter T e p₀ isConst wX wY hreg4 Vb₀ hRVb _ _ hcVb)) hR_W
        have hce : condEntropyBits p₀ F₀
            (fun ω ↦ ((maskRV V₀ {Fin.last k} ω,
              maskRV Vb₀ {ii.castSucc, ll.castSucc} ω), W₀ ω)) = 0 := by
          have h1 := condEntropyBits_comp_inj_right p₀ F₀
            (fun ω ↦ (maskRV V₀ {Fin.last k} ω,
              maskRV Vb₀ {ii.castSucc, ll.castSucc} ω, W₀ ω))
            (show Function.Injective (fun z : (Fin (k + 1) → Option αV) ×
                (Fin (k + 1) → Option αVb) × (Fin (k + 1) → αW) ↦ ((z.1, z.2.1), z.2.2)) from
              fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h ↦ by
                simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl)
          exact h1.2 (hCol2 ii ll hil)
        exact ce_bit_eq_zero_of_realizes T e p₀ hpmf _ _ F₀ _ hRF hCond hce
    · rw [← cmiBit_false_eq_zero T]
      refine cmiBit_congr T fun s _ j _ ↦ ?_
      rw [aeipPremBit_def]; dsimp only [k, c1] at *
      rw [← hkk] at htc2
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right htc1, ite_eq_left htc2]
      have hnot : ¬ (if 4 * D.numTiles * (4 * D.numTiles) ≤ t - (54 + 2 * (4 * D.numTiles + 1))
          then t - (54 + 2 * (4 * D.numTiles + 1)) - 4 * D.numTiles * (4 * D.numTiles)
          else t - (54 + 2 * (4 * D.numTiles + 1))) / (4 * D.numTiles) <
          (if 4 * D.numTiles * (4 * D.numTiles) ≤ t - (54 + 2 * (4 * D.numTiles + 1))
          then t - (54 + 2 * (4 * D.numTiles + 1)) - 4 * D.numTiles * (4 * D.numTiles)
          else t - (54 + 2 * (4 * D.numTiles + 1))) % (4 * D.numTiles) := by
        simpa [ii, ll, qr, neg, dt, c1, k] using hil
      rw [ite_eq_right hnot]

end WitnessRegions

end Papers.arxiv_2408_02550
