module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sri Tata, "Rank-$N$ Dimer Models on
   Surfaces", arXiv:2408.12066 (v1), https://arxiv.org/abs/2408.12066. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2408_12066.Blowup
public import Papers.arxiv_2408_12066.ChordPairing
public import Papers.arxiv_2408_12066.SurfaceHomology

import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Basic

/-!
# Global Ciliated Edge Orders and Ordered Inversion Quadratic Form

Formalizes global ciliated edge linear orders and the ordered edge-inversion quadratic form
`orderedInversionForm` for Sections II.B, III, and IV of Sri Tata, *Rank-$N$ Dimer Models on
Surfaces* (`arXiv:2408.12066v1`):

1. **Global ciliated edge orders (`blackEdgeOrder`, `whiteEdgeOrder`)**: sorts all edges of `Γ`
   lexicographically by vertex index and local ciliation position `blackPos` / `whitePos`.
2. **Ordered edge-inversion quadratic form (`orderedInversionForm`)**: proves the general 1-chain
   polarization law (`orderedInversionForm_add_chain`), the dimer-cover inversion identity
   (`orderedInversionForm_add_dimer`), and the 1-cycle quadratic-refinement law
   (`orderedInversionForm_add_cycle`) with respect to `cycleIntersectionForm Γ`.

The loop-system chord-pairing quadratic form `edgeLoopQuadForm`, `invQuadForm`, and click shift
laws live in `Papers.arxiv_2408_12066.LoopQuadForm`.

## Main declarations

- `Papers.arxiv_2408_12066.blackEdgeOrder`, `Papers.arxiv_2408_12066.whiteEdgeOrder`
- `Papers.arxiv_2408_12066.orderedInversionForm`
- `Papers.arxiv_2408_12066.dimerChain`,
  `Papers.arxiv_2408_12066.dimerChain_add_mem_cycleSubmodule`
- `Papers.arxiv_2408_12066.orderedInversionForm_dimerCover`,
  `Papers.arxiv_2408_12066.orderedInversionForm_add_dimer`,
  `Papers.arxiv_2408_12066.orderedInversionForm_add_cycle`

## Source correspondence

- `main.tex`, `arXiv:2408.12066v1`, Sections II.B, III, IV, and
  Appendix B.1.1 (discrete spin quadratic form via ordered edge inversions).
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv Equiv.Perm TauCeti
open scoped BigOperators

universe u

section EdgeOrders

private noncomputable def sortKeyEquiv {α β : Type*} [Fintype α] [LinearOrder β] {n : ℕ}
    (hcard : Fintype.card α = n) (key : α → β) (hinj : Function.Injective key) : Fin n ≃ α := by
  classical
  let S := Finset.univ.image key
  have hS : S.card = n := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
  exact (S.orderIsoOfFin hS).toEquiv.trans (Equiv.ofBijective
    (fun a ↦ (⟨key a, Finset.mem_image_of_mem key (Finset.mem_univ a)⟩ : S))
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun y ↦ let ⟨a, _, ha⟩ := Finset.mem_image.mp y.2; ⟨a, Subtype.ext ha⟩⟩).symm

private lemma sortKeyEquiv_strictMono {α β : Type*} [Fintype α] [LinearOrder β] {n : ℕ}
    (hcard : Fintype.card α = n) (key : α → β) (hinj : Function.Injective key) :
    StrictMono (key ∘ sortKeyEquiv hcard key hinj) := by
  classical
  intro r₁ r₂ hr; dsimp [sortKeyEquiv]
  set S := Finset.univ.image key
  have hS : S.card = n := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
  let ke : α ≃ S := Equiv.ofBijective
    (fun a ↦ ⟨key a, Finset.mem_image_of_mem key (Finset.mem_univ a)⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun y ↦ let ⟨a, _, ha⟩ := Finset.mem_image.mp y.2; ⟨a, Subtype.ext ha⟩⟩
  have hv : ∀ y : S, key (ke.symm y) = y.1 := fun y ↦ congrArg Subtype.val (ke.apply_symm_apply y)
  change key (ke.symm _) < key (ke.symm _); rw [hv, hv]; exact (S.orderIsoOfFin hS).strictMono hr

private lemma sortKeyEquiv_symm_lt_iff {α β : Type*} [Fintype α] [LinearOrder β] {n : ℕ}
    (hcard : Fintype.card α = n) (key : α → β) (hinj : Function.Injective key) (x y : α) :
    (sortKeyEquiv hcard key hinj).symm x < (sortKeyEquiv hcard key hinj).symm y ↔
      key x < key y := by
  have hm := sortKeyEquiv_strictMono hcard key hinj
  simpa [Function.comp_apply] using
    (hm.lt_iff_lt (a := (sortKeyEquiv hcard key hinj).symm x)
      (b := (sortKeyEquiv hcard key hinj).symm y)).symm

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod2_sq (x : ZMod 2) : x * x = x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

private lemma zmod2_two_eq_zero : (2 : ZMod 2) = 0 := by decide

private lemma sum_fiber_eq {Γ : BipartiteRibbonGraph.{u}} {V M : Type*} [AddCommMonoid M]
    [Fintype V] [DecidableEq V] (endMap : Γ.E → V) (f : Γ.E → M) :
    (∑ v : V, ∑ x : {e : Γ.E // endMap e = v}, f x.1) = ∑ e : Γ.E, f e :=
  (Fintype.sum_sigma (f := fun p : (v : V) × {e : Γ.E // endMap e = v} ↦ f p.2.1)).symm.trans
    (Equiv.sum_comp (Equiv.sigmaFiberEquiv endMap) f)

variable {Γ : BipartiteRibbonGraph.{u}}

private noncomputable def blackEdgeKey (cil : Ciliation Γ) {nB : ℕ} (bIdx : Fin nB ≃ Γ.B)
    (e : Γ.E) : Fin nB ×ₗ ℕ :=
  toLex (bIdx.symm (Γ.blackEnd e), (cil.blackPos e).val)

private noncomputable def whiteEdgeKey (cil : Ciliation Γ) {nW : ℕ} (wIdx : Fin nW ≃ Γ.W)
    (e : Γ.E) : Fin nW ×ₗ ℕ :=
  toLex (wIdx.symm (Γ.whiteEnd e), (cil.whitePos e).val)

private lemma blackPos_val_eq {cil : Ciliation Γ} {e : Γ.E} {b : Γ.B} (h : Γ.blackEnd e = b) :
    ((cil.blackOrder b).symm ⟨e, h⟩).val = (cil.blackPos e).val := by
  subst h; rw [cil.blackPos_def]

private lemma whitePos_val_eq {cil : Ciliation Γ} {e : Γ.E} {w : Γ.W} (h : Γ.whiteEnd e = w) :
    ((cil.whiteOrder w).symm ⟨e, h⟩).val = (cil.whitePos e).val := by
  subst h; rw [cil.whitePos_def]

private lemma blackEdgeKey_injective (cil : Ciliation Γ) {nB : ℕ} (bIdx : Fin nB ≃ Γ.B) :
    Function.Injective (blackEdgeKey cil bIdx) := fun e₁ e₂ h ↦ by
  have hb : Γ.blackEnd e₁ = Γ.blackEnd e₂ :=
    bIdx.symm.injective (congrArg (fun p ↦ (ofLex p).1) h)
  have hp : (cil.blackPos e₁).val = (cil.blackPos e₂).val := congrArg (fun p ↦ (ofLex p).2) h
  have hord := Fin.ext ((blackPos_val_eq rfl).trans (hp.trans (blackPos_val_eq hb.symm).symm))
  exact congrArg Subtype.val ((cil.blackOrder (Γ.blackEnd e₁)).symm.injective hord)

private lemma whiteEdgeKey_injective (cil : Ciliation Γ) {nW : ℕ} (wIdx : Fin nW ≃ Γ.W) :
    Function.Injective (whiteEdgeKey cil wIdx) := fun e₁ e₂ h ↦ by
  have hw : Γ.whiteEnd e₁ = Γ.whiteEnd e₂ :=
    wIdx.symm.injective (congrArg (fun p ↦ (ofLex p).1) h)
  have hp : (cil.whitePos e₁).val = (cil.whitePos e₂).val := congrArg (fun p ↦ (ofLex p).2) h
  have hord := Fin.ext ((whitePos_val_eq rfl).trans (hp.trans (whitePos_val_eq hw.symm).symm))
  exact congrArg Subtype.val ((cil.whiteOrder (Γ.whiteEnd e₁)).symm.injective hord)

/-- Global linear order on `Γ.E` sorting by black vertex index `bIdx` then clockwise
`cil.blackPos`. -/
noncomputable def blackEdgeOrder (cil : Ciliation Γ) {nB : ℕ} (bIdx : Fin nB ≃ Γ.B) :
    Fin (Fintype.card Γ.E) ≃ Γ.E :=
  sortKeyEquiv rfl (blackEdgeKey cil bIdx) (blackEdgeKey_injective cil bIdx)

/-- Global linear order on `Γ.E` sorting by white vertex index `wIdx` then `cil.whitePos`. -/
noncomputable def whiteEdgeOrder (cil : Ciliation Γ) {nW : ℕ} (wIdx : Fin nW ≃ Γ.W) :
    Fin (Fintype.card Γ.E) ≃ Γ.E :=
  sortKeyEquiv rfl (whiteEdgeKey cil wIdx) (whiteEdgeKey_injective cil wIdx)

theorem blackEdgeOrder_symm_lt_iff (cil : Ciliation Γ) {nB : ℕ} (bIdx : Fin nB ≃ Γ.B)
    (e₁ e₂ : Γ.E) :
    (blackEdgeOrder cil bIdx).symm e₁ < (blackEdgeOrder cil bIdx).symm e₂ ↔
      bIdx.symm (Γ.blackEnd e₁) < bIdx.symm (Γ.blackEnd e₂) ∨
        (Γ.blackEnd e₁ = Γ.blackEnd e₂ ∧ (cil.blackPos e₁).val < (cil.blackPos e₂).val) := by
  rw [blackEdgeOrder,
    sortKeyEquiv_symm_lt_iff rfl (blackEdgeKey cil bIdx) (blackEdgeKey_injective cil bIdx)]
  simp [blackEdgeKey, Prod.Lex.lt_iff, bIdx.symm.injective.eq_iff]

theorem whiteEdgeOrder_symm_lt_iff (cil : Ciliation Γ) {nW : ℕ} (wIdx : Fin nW ≃ Γ.W)
    (e₁ e₂ : Γ.E) :
    (whiteEdgeOrder cil wIdx).symm e₁ < (whiteEdgeOrder cil wIdx).symm e₂ ↔
      wIdx.symm (Γ.whiteEnd e₁) < wIdx.symm (Γ.whiteEnd e₂) ∨
        (Γ.whiteEnd e₁ = Γ.whiteEnd e₂ ∧ (cil.whitePos e₁).val < (cil.whitePos e₂).val) := by
  rw [whiteEdgeOrder,
    sortKeyEquiv_symm_lt_iff rfl (whiteEdgeKey cil wIdx) (whiteEdgeKey_injective cil wIdx)]
  simp [whiteEdgeKey, Prod.Lex.lt_iff, wIdx.symm.injective.eq_iff]

/-- Ordered edge-inversion quadratic form on 1-chains `z : Γ.E → ZMod 2` comparing
`blackEdgeOrder cil bIdx` and `whiteEdgeOrder cil wIdx`. -/
noncomputable def orderedInversionForm (cil : Ciliation Γ) {nB nW : ℕ}
    (bIdx : Fin nB ≃ Γ.B) (wIdx : Fin nW ≃ Γ.W) (z : Γ.E → ZMod 2) : ZMod 2 := by
  classical
  exact ∑ e₁ : Γ.E, ∑ e₂ : Γ.E,
    if (blackEdgeOrder cil bIdx).symm e₁ < (blackEdgeOrder cil bIdx).symm e₂ ∧
        (whiteEdgeOrder cil wIdx).symm e₂ < (whiteEdgeOrder cil wIdx).symm e₁
    then z e₁ * z e₂ else 0

theorem orderedInversionForm_def (cil : Ciliation Γ) {nB nW : ℕ}
    (bIdx : Fin nB ≃ Γ.B) (wIdx : Fin nW ≃ Γ.W) (z : Γ.E → ZMod 2)
    [∀ e₁ e₂ : Γ.E, Decidable ((blackEdgeOrder cil bIdx).symm e₁ <
      (blackEdgeOrder cil bIdx).symm e₂ ∧ (whiteEdgeOrder cil wIdx).symm e₂ <
      (whiteEdgeOrder cil wIdx).symm e₁)] :
    orderedInversionForm cil bIdx wIdx z =
      ∑ e₁ : Γ.E, ∑ e₂ : Γ.E,
        if (blackEdgeOrder cil bIdx).symm e₁ < (blackEdgeOrder cil bIdx).symm e₂ ∧
            (whiteEdgeOrder cil wIdx).symm e₂ < (whiteEdgeOrder cil wIdx).symm e₁
        then z e₁ * z e₂ else 0 := by
  unfold orderedInversionForm
  refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
  by_cases h : (blackEdgeOrder cil bIdx).symm e₁ < (blackEdgeOrder cil bIdx).symm e₂ ∧
      (whiteEdgeOrder cil wIdx).symm e₂ < (whiteEdgeOrder cil wIdx).symm e₁ <;>
    simp [h]

/-- General polarization identity for `orderedInversionForm` on arbitrary 1-chains `u, v`. -/
theorem orderedInversionForm_add_chain (cil : Ciliation Γ) {nB nW : ℕ}
    (bIdx : Fin nB ≃ Γ.B) (wIdx : Fin nW ≃ Γ.W) (u v : Γ.E → ZMod 2) :
    orderedInversionForm cil bIdx wIdx (u + v) =
      orderedInversionForm cil bIdx wIdx u + orderedInversionForm cil bIdx wIdx v +
        (∑ e₁ : Γ.E, ∑ e₂ : Γ.E,
          if (blackEdgeOrder cil bIdx).symm e₁ < (blackEdgeOrder cil bIdx).symm e₂
          then u e₁ * v e₂ else 0) +
        (∑ e₁ : Γ.E, ∑ e₂ : Γ.E,
          if (whiteEdgeOrder cil wIdx).symm e₁ < (whiteEdgeOrder cil wIdx).symm e₂
          then u e₁ * v e₂ else 0) := by
  classical
  let oB := blackEdgeOrder cil bIdx
  let oW := whiteEdgeOrder cil wIdx
  let I : Γ.E → Γ.E → ZMod 2 := fun e₁ e₂ ↦
    if oB.symm e₁ < oB.symm e₂ ∧ oW.symm e₂ < oW.symm e₁ then 1 else 0
  have hI : ∀ e₁ e₂, I e₁ e₂ + I e₂ e₁ =
      (if oB.symm e₁ < oB.symm e₂ then (1 : ZMod 2) else 0) +
        (if oW.symm e₁ < oW.symm e₂ then 1 else 0) := fun e₁ e₂ ↦ by
    dsimp only [I]
    rcases lt_trichotomy (oB.symm e₁) (oB.symm e₂) with hB | hBeq | hB <;>
      rcases lt_trichotomy (oW.symm e₁) (oW.symm e₂) with hW | hWeq | hW
    · simp [hB, hW, lt_asymm hB, lt_asymm hW, CharTwo.add_self_eq_zero]
    · exact absurd (congrArg oB.symm (oW.symm.injective hWeq)) hB.ne
    · simp [hB, hW, lt_asymm hB, lt_asymm hW]
    · exact absurd (congrArg oW.symm (oB.symm.injective hBeq)) hW.ne
    · simp [hBeq, hWeq]
    · exact absurd (congrArg oW.symm (oB.symm.injective hBeq)) hW.ne'
    · simp [hB, hW, lt_asymm hB, lt_asymm hW]
    · exact absurd (congrArg oB.symm (oW.symm.injective hWeq)) hB.ne'
    · simp [hB, hW, lt_asymm hB, lt_asymm hW, CharTwo.add_self_eq_zero]
  have hrewrite : ∀ w : Γ.E → ZMod 2,
      orderedInversionForm cil bIdx wIdx w = ∑ e₁ : Γ.E, ∑ e₂ : Γ.E, I e₁ e₂ * (w e₁ * w e₂) :=
    fun w ↦ by
      rw [orderedInversionForm_def]
      refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
      dsimp only [I, oB, oW]; split_ifs <;> simp
  rw [hrewrite, hrewrite, hrewrite]
  have hexp : ∑ e₁ : Γ.E, ∑ e₂ : Γ.E, I e₁ e₂ * ((u + v) e₁ * (u + v) e₂) =
      (∑ e₁, ∑ e₂, I e₁ e₂ * (u e₁ * u e₂)) + (∑ e₁, ∑ e₂, I e₁ e₂ * (v e₁ * v e₂)) +
        ∑ e₁ : Γ.E, ∑ e₂ : Γ.E, (I e₁ e₂ + I e₂ e₁) * (u e₁ * v e₂) := by
    have hsw : ∑ e₁ : Γ.E, ∑ e₂ : Γ.E, I e₁ e₂ * (v e₁ * u e₂) =
        ∑ e₁ : Γ.E, ∑ e₂ : Γ.E, I e₂ e₁ * (u e₁ * v e₂) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs : ∀ e₁ e₂, I e₁ e₂ * ((u e₁ + v e₁) * (u e₂ + v e₂)) =
        I e₁ e₂ * (u e₁ * u e₂) + I e₁ e₂ * (v e₁ * v e₂) +
          (I e₁ e₂ * (u e₁ * v e₂) + I e₁ e₂ * (v e₁ * u e₂)) := fun e₁ e₂ ↦ by ring
    simp_rw [Pi.add_apply, hs, Finset.sum_add_distrib, hsw]
    simp_rw [← Finset.sum_add_distrib, add_mul]
  rw [hexp]
  conv_rhs => rw [add_assoc]
  congr 1
  simp_rw [hI, add_mul]
  rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_add_distrib), Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ by
      dsimp only [oB]; split_ifs <;> simp
  · refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ by
      dsimp only [oW]; split_ifs <;> simp

private lemma sum_edgeOrder_eq_raw_plus_cross {V : Type u} [Fintype V] [DecidableEq V] {nV : ℕ}
    (endMap : Γ.E → V) (vIdx : Fin nV ≃ V) (pos : Γ.E → ℕ) (ord : Fin (Fintype.card Γ.E) ≃ Γ.E)
    (hord : ∀ e₁ e₂, ord.symm e₁ < ord.symm e₂ ↔
      vIdx.symm (endMap e₁) < vIdx.symm (endMap e₂) ∨
        (endMap e₁ = endMap e₂ ∧ pos e₁ < pos e₂))
    (u v : Γ.E → ZMod 2) :
    (∑ e₁ : Γ.E, ∑ e₂ : Γ.E, if ord.symm e₁ < ord.symm e₂ then u e₁ * v e₂ else 0) =
      (∑ x : V, ∑ e₁ : {e : Γ.E // endMap e = x}, ∑ e₂ : {e : Γ.E // endMap e = x},
        if pos e₁.1 < pos e₂.1 then u e₁.1 * v e₂.1 else 0) +
      ∑ i : Fin nV, ∑ j : Fin nV,
        if i < j then (∑ e₁ : {e : Γ.E // endMap e = vIdx i}, u e₁.1) *
          (∑ e₂ : {e : Γ.E // endMap e = vIdx j}, v e₂.1) else 0 := by
  rw [← sum_fiber_eq endMap]
  simp_rw [← sum_fiber_eq endMap]
  rw [← vIdx.sum_comp]
  have hswap : ∀ i : Fin nV,
      (∑ e₁ : {e : Γ.E // endMap e = vIdx i}, ∑ y : V, ∑ e₂ : {e : Γ.E // endMap e = y},
        if ord.symm e₁.1 < ord.symm e₂.1 then u e₁.1 * v e₂.1 else 0) =
      ∑ j : Fin nV, ∑ e₁ : {e : Γ.E // endMap e = vIdx i}, ∑ e₂ : {e : Γ.E // endMap e = vIdx j},
        if ord.symm e₁.1 < ord.symm e₂.1 then u e₁.1 * v e₂.1 else 0 := fun i ↦ by
    rw [Finset.sum_comm, ← vIdx.sum_comp]
  rw [Finset.sum_congr rfl fun i _ ↦ hswap i]
  have hsplit : ∀ i j : Fin nV,
      (∑ e₁ : {e : Γ.E // endMap e = vIdx i}, ∑ e₂ : {e : Γ.E // endMap e = vIdx j},
        if ord.symm e₁.1 < ord.symm e₂.1 then u e₁.1 * v e₂.1 else 0) =
      (if i = j then ∑ e₁ : {e : Γ.E // endMap e = vIdx i},
          ∑ e₂ : {e : Γ.E // endMap e = vIdx i},
          if pos e₁.1 < pos e₂.1 then u e₁.1 * v e₂.1 else 0 else 0) +
      (if i < j then (∑ e₁ : {e : Γ.E // endMap e = vIdx i}, u e₁.1) *
          (∑ e₂ : {e : Γ.E // endMap e = vIdx j}, v e₂.1) else 0) := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij.ne), zero_add,
        ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
      rw [ite_eq_left_iff.mpr]; intro h; exact absurd ((hord e₁.1 e₂.1).mpr (Or.inl (by
        rw [e₁.2, e₂.2, vIdx.symm_apply_apply, vIdx.symm_apply_apply]; exact hij))) h
    · simp only [↓reduceIte, lt_self_iff_false, add_zero]
      refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
      have heq : endMap e₁.1 = endMap e₂.1 := e₁.2.trans e₂.2.symm
      by_cases hp : pos e₁.1 < pos e₂.1
      · simp [hp, (hord e₁.1 e₂.1).mpr (Or.inr ⟨heq, hp⟩)]
      · have hnot : ¬ ord.symm e₁.1 < ord.symm e₂.1 := fun h ↦ by
          rcases (hord e₁.1 e₂.1).mp h with hl | ⟨_, hr⟩
          · have he1 : endMap e₁.1 = vIdx i := e₁.2
            have he2 : endMap e₂.1 = vIdx i := e₂.2
            rw [he1, he2, vIdx.symm_apply_apply] at hl
            exact lt_irrefl _ hl
          · exact hp hr
        simp [hp, hnot]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij.ne'), zero_add,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_asymm hij))]
      refine Finset.sum_eq_zero fun e₁ _ ↦ Finset.sum_eq_zero fun e₂ _ ↦ ?_
      rw [ite_eq_right_iff]; intro h
      rcases (hord e₁.1 e₂.1).mp h with hl | ⟨heq, _⟩
      · have he1 : endMap e₁.1 = vIdx i := e₁.2
        have he2 : endMap e₂.1 = vIdx j := e₂.2
        rw [he1, he2, vIdx.symm_apply_apply, vIdx.symm_apply_apply] at hl
        exact absurd hl (lt_asymm hij)
      · exact absurd (vIdx.injective (e₁.2.symm.trans (heq.trans e₂.2))) hij.ne'
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [← vIdx.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Characteristic mod-2 1-chain `fun e ↦ if e ∈ M.edges then 1 else 0` of a dimer cover `M`. -/
def dimerChain (M : DimerCover Γ) : Γ.E → ZMod 2 := by
  classical exact fun e ↦ if e ∈ M.edges then 1 else 0

@[simp]
theorem dimerChain_apply (M : DimerCover Γ) (e : Γ.E) [Decidable (e ∈ M.edges)] :
    dimerChain M e = if e ∈ M.edges then 1 else 0 := by
  unfold dimerChain
  by_cases h : e ∈ M.edges <;> simp [h]

theorem dimerChain_sum_black (M : DimerCover Γ) (b : Γ.B) :
    ∑ x : IncidentBlack Γ b, dimerChain M x.1 = 1 := by
  classical
  rw [Finset.sum_eq_single (M.blackEdge b) (fun x _ hx ↦ by
      simp only [dimerChain_apply, ite_eq_right_iff]
      intro hmem; exact absurd (Subtype.ext (M.eq_blackEdge_of_mem hmem x.2)) hx)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [M.blackEdge_mem b]

theorem dimerChain_sum_white (M : DimerCover Γ) (w : Γ.W) :
    ∑ x : IncidentWhite Γ w, dimerChain M x.1 = 1 := by
  classical
  rw [Finset.sum_eq_single (M.whiteEdge w) (fun x _ hx ↦ by
      simp only [dimerChain_apply, ite_eq_right_iff]
      intro hmem; exact absurd (Subtype.ext (M.eq_whiteEdge_of_mem hmem x.2)) hx)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [M.whiteEdge_mem w]

/-- Symmetric difference `dimerChain M + dimerChain R` of two dimer covers is a mod-2 1-cycle. -/
theorem dimerChain_add_mem_cycleSubmodule (M R : DimerCover Γ) :
    dimerChain M + dimerChain R ∈ CycleSubmodule Γ := by
  rw [mem_cycleSubmodule_iff]
  refine ⟨fun b ↦ ?_, fun w ↦ ?_⟩
  · simp only [Pi.add_apply, Finset.sum_add_distrib, dimerChain_sum_black, CharTwo.add_self_eq_zero]
  · simp only [Pi.add_apply, Finset.sum_add_distrib, dimerChain_sum_white, CharTwo.add_self_eq_zero]

/-- On `dimerChain M`, `orderedInversionForm` equals `permSignZ2 (M.matchingPerm bIdx wIdx)`. -/
theorem orderedInversionForm_dimerCover (cil : Ciliation Γ) {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (M : DimerCover Γ) :
    orderedInversionForm cil bIdx wIdx (dimerChain M) =
      permSignZ2 (M.matchingPerm bIdx wIdx) := by
  classical
  rw [permSignZ2_eq_card_inversions, orderedInversionForm_def]
  let f : Fin n → Γ.E := fun i ↦ (M.blackEdge (bIdx i)).1
  have hf_mem : ∀ i, f i ∈ M.edges := fun i ↦ M.blackEdge_mem (bIdx i)
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
    have := congrArg Γ.blackEnd h
    simp only [f, (M.blackEdge _).2] at this
    exact bIdx.injective this
  have hf_surj : ∀ e ∈ M.edges, ∃ i, f i = e := fun e he ↦
    ⟨bIdx.symm (Γ.blackEnd e), by
      dsimp [f]; rw [bIdx.apply_symm_apply]; exact (M.eq_blackEdge_of_mem he rfl).symm⟩
  have hfib : (∑ e₁ : Γ.E, ∑ e₂ : Γ.E,
      if (blackEdgeOrder cil bIdx).symm e₁ < (blackEdgeOrder cil bIdx).symm e₂ ∧
          (whiteEdgeOrder cil wIdx).symm e₂ < (whiteEdgeOrder cil wIdx).symm e₁
      then dimerChain M e₁ * dimerChain M e₂ else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ M.matchingPerm bIdx wIdx j < M.matchingPerm bIdx wIdx i then 1 else 0 := by
    have hs₁ : Finset.univ.filter (fun e₁ : Γ.E ↦ e₁ ∈ M.edges) = Finset.univ.image f := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨hf_surj e, fun ⟨i, hi⟩ ↦ hi ▸ hf_mem i⟩
    have hkill1 : ∀ e₁ : Γ.E, e₁ ∉ M.edges →
        (∑ e₂ : Γ.E,
          if (blackEdgeOrder cil bIdx).symm e₁ < (blackEdgeOrder cil bIdx).symm e₂ ∧
              (whiteEdgeOrder cil wIdx).symm e₂ < (whiteEdgeOrder cil wIdx).symm e₁
          then dimerChain M e₁ * dimerChain M e₂ else 0) = 0 := fun e₁ he₁ ↦ by
      simp [dimerChain_apply, he₁]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e₁ ↦ e₁ ∈ M.edges), add_comm,
      Finset.sum_eq_zero (fun e₁ h ↦ hkill1 e₁ (Finset.mem_filter.mp h).2), zero_add, hs₁,
      Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
    have hsplit_inner : ∀ e₁ : Γ.E, e₁ ∈ M.edges →
        (∑ e₂ : Γ.E,
          if (blackEdgeOrder cil bIdx).symm e₁ < (blackEdgeOrder cil bIdx).symm e₂ ∧
              (whiteEdgeOrder cil wIdx).symm e₂ < (whiteEdgeOrder cil wIdx).symm e₁
          then dimerChain M e₁ * dimerChain M e₂ else 0) =
        ∑ j : Fin n,
          if (blackEdgeOrder cil bIdx).symm e₁ < (blackEdgeOrder cil bIdx).symm (f j) ∧
              (whiteEdgeOrder cil wIdx).symm (f j) < (whiteEdgeOrder cil wIdx).symm e₁
          then 1 else 0 := fun e₁ he₁ ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e₂ ↦ e₂ ∈ M.edges), add_comm,
        Finset.sum_eq_zero (fun e₂ h ↦ by
          simp [dimerChain_apply, (Finset.mem_filter.mp h).2]), zero_add, hs₁,
        Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp [dimerChain_apply, he₁, hf_mem j]
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit_inner (f i) (hf_mem i)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hB : (blackEdgeOrder cil bIdx).symm (f i) < (blackEdgeOrder cil bIdx).symm (f j) ↔
        i < j := by
      rw [blackEdgeOrder_symm_lt_iff]
      simp only [f, (M.blackEdge _).2, bIdx.symm_apply_apply, bIdx.injective.eq_iff]
      constructor
      · rintro (h | ⟨rfl, hc⟩); exacts [h, absurd hc (lt_irrefl _)]
      · exact Or.inl
    have hW : (whiteEdgeOrder cil wIdx).symm (f j) < (whiteEdgeOrder cil wIdx).symm (f i) ↔
        M.matchingPerm bIdx wIdx j < M.matchingPerm bIdx wIdx i := by
      rw [whiteEdgeOrder_symm_lt_iff]
      have hw : ∀ k, Γ.whiteEnd (f k) = wIdx (M.matchingPerm bIdx wIdx k) := fun k ↦ by
        simp [f, DimerCover.matchingPerm_apply]
      simp only [hw, wIdx.symm_apply_apply, wIdx.injective.eq_iff,
        (M.matchingPerm bIdx wIdx).injective.eq_iff]
      constructor
      · rintro (h | ⟨rfl, hc⟩); exacts [h, absurd hc (lt_irrefl _)]
      · exact Or.inl
    simp only [hB, hW]
  rw [hfib, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  push_cast
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

/-- Under the reference positive ciliation `R.ciliation`, `rawIntersectionForm R.ciliation u
(dimerChain R)` vanishes for every 1-chain `u`. -/
theorem rawIntersectionForm_ciliation_dimer_right (u : Γ.E → ZMod 2) (R : DimerCover Γ) :
    rawIntersectionForm R.ciliation u (dimerChain R) = 0 := by
  classical
  rw [rawIntersectionForm_eq_pos]
  have hB : (∑ b : Γ.B, ∑ x : IncidentBlack Γ b, ∑ y : IncidentBlack Γ b,
      if (R.ciliation.blackPos y.1).val < (R.ciliation.blackPos x.1).val
      then u x.1 * dimerChain R y.1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun x _ ↦
      Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hy : y.1 ∈ R.edges
    · have hlt : ¬ (R.ciliation.blackPos y.1).val < (R.ciliation.blackPos x.1).val := by
        have h1 := R.ciliation_blackPos_ref hy
        have h2 := (R.ciliation.blackPos x.1).2
        have hdeg : Γ.blackDegree (Γ.blackEnd y.1) = Γ.blackDegree (Γ.blackEnd x.1) :=
          congrArg Γ.blackDegree (y.2.trans x.2.symm)
        omega
      simp [hlt]
    · simp [dimerChain_apply, hy]
  have hW : (∑ w : Γ.W, ∑ x : IncidentWhite Γ w, ∑ y : IncidentWhite Γ w,
      if (R.ciliation.whitePos y.1).val < (R.ciliation.whitePos x.1).val
      then u x.1 * dimerChain R y.1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun x _ ↦
      Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hy : y.1 ∈ R.edges
    · have hlt : ¬ (R.ciliation.whitePos y.1).val < (R.ciliation.whitePos x.1).val := by
        have h1 := R.ciliation_whitePos_ref hy
        have h2 := (R.ciliation.whitePos x.1).2
        have hdeg : Γ.whiteDegree (Γ.whiteEnd y.1) = Γ.whiteDegree (Γ.whiteEnd x.1) :=
          congrArg Γ.whiteDegree (y.2.trans x.2.symm)
        omega
      simp [hlt]
    · simp [dimerChain_apply, hy]
  rw [hB, hW, add_zero]

private lemma blackPos_injective {cil : Ciliation Γ} {b : Γ.B} {x y : IncidentBlack Γ b}
    (h : (cil.blackPos x.1).val = (cil.blackPos y.1).val) : x = y := by
  exact (cil.blackOrder b).symm.injective
    (Fin.ext ((blackPos_val_eq x.2).trans (h.trans (blackPos_val_eq y.2).symm)))

private lemma whitePos_injective {cil : Ciliation Γ} {w : Γ.W} {x y : IncidentWhite Γ w}
    (h : (cil.whitePos x.1).val = (cil.whitePos y.1).val) : x = y := by
  exact (cil.whiteOrder w).symm.injective
    (Fin.ext ((whitePos_val_eq x.2).trans (h.trans (whitePos_val_eq y.2).symm)))

/-- Under `R.ciliation`, `rawIntersectionForm R.ciliation (dimerChain R) (dimerChain M)` vanishes
for any dimer cover `M`. -/
theorem rawIntersectionForm_ciliation_dimer_left (M R : DimerCover Γ) :
    rawIntersectionForm R.ciliation (dimerChain R) (dimerChain M) = 0 := by
  classical
  rw [rawIntersectionForm_eq_pos]
  have hB : (∑ b : Γ.B, ∑ x : IncidentBlack Γ b, ∑ y : IncidentBlack Γ b,
      if (R.ciliation.blackPos y.1).val < (R.ciliation.blackPos x.1).val
      then dimerChain R x.1 * dimerChain M y.1 else 0) =
      (Fintype.card Γ.B : ZMod 2) + ∑ e : Γ.E, dimerChain R e * dimerChain M e := by
    have hcard : (Fintype.card Γ.B : ZMod 2) = ∑ _ : Γ.B, (1 : ZMod 2) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hcard, ← sum_fiber_eq Γ.blackEnd (fun e ↦ dimerChain R e * dimerChain M e),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single (R.blackEdge b) (fun x _ hx ↦ by
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hnot : x.1 ∉ R.edges := fun hm ↦ hx (Subtype.ext (R.eq_blackEdge_of_mem hm x.2))
        simp [dimerChain_apply, hnot])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hterm : ∀ y : IncidentBlack Γ b,
        (if (R.ciliation.blackPos y.1).val < (R.ciliation.blackPos (R.blackEdge b).1).val
         then dimerChain R (R.blackEdge b).1 * dimerChain M y.1 else 0) =
        dimerChain M y.1 + dimerChain R y.1 * dimerChain M y.1 := fun y ↦ by
      rw [dimerChain_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (R.blackEdge_mem b) h), one_mul]
      by_cases hy : y = R.blackEdge b
      · subst hy
        simp only [lt_self_iff_false, ↓reduceIte, dimerChain_apply, R.blackEdge_mem b, one_mul,
          CharTwo.add_self_eq_zero]
      · have hne : (R.ciliation.blackPos y.1).val ≠
            (R.ciliation.blackPos (R.blackEdge b).1).val := fun h ↦ hy (blackPos_injective h)
        have h1 := R.ciliation_blackPos_ref (R.blackEdge_mem b)
        have h2 := (R.ciliation.blackPos y.1).2
        have hdeg : Γ.blackDegree (Γ.blackEnd (R.blackEdge b).1) = Γ.blackDegree (Γ.blackEnd y.1) :=
          congrArg Γ.blackDegree ((R.blackEdge b).2.trans y.2.symm)
        have hy_lt : (R.ciliation.blackPos y.1).val <
            (R.ciliation.blackPos (R.blackEdge b).1).val := by omega
        have hnot : y.1 ∉ R.edges := fun hm ↦ hy (Subtype.ext (R.eq_blackEdge_of_mem hm y.2))
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy_lt h), dimerChain_apply R y.1,
          ite_eq_right_iff.mpr (fun hm ↦ absurd hm hnot), zero_mul, add_zero]
    rw [Finset.sum_congr rfl (fun y _ ↦ hterm y), Finset.sum_add_distrib, dimerChain_sum_black]
  have hW : (∑ w : Γ.W, ∑ x : IncidentWhite Γ w, ∑ y : IncidentWhite Γ w,
      if (R.ciliation.whitePos y.1).val < (R.ciliation.whitePos x.1).val
      then dimerChain R x.1 * dimerChain M y.1 else 0) =
      (Fintype.card Γ.W : ZMod 2) + ∑ e : Γ.E, dimerChain R e * dimerChain M e := by
    have hcard : (Fintype.card Γ.W : ZMod 2) = ∑ _ : Γ.W, (1 : ZMod 2) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hcard, ← sum_fiber_eq Γ.whiteEnd (fun e ↦ dimerChain R e * dimerChain M e),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_eq_single (R.whiteEdge w) (fun x _ hx ↦ by
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hnot : x.1 ∉ R.edges := fun hm ↦ hx (Subtype.ext (R.eq_whiteEdge_of_mem hm x.2))
        simp [dimerChain_apply, hnot])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hterm : ∀ y : IncidentWhite Γ w,
        (if (R.ciliation.whitePos y.1).val < (R.ciliation.whitePos (R.whiteEdge w).1).val
         then dimerChain R (R.whiteEdge w).1 * dimerChain M y.1 else 0) =
        dimerChain M y.1 + dimerChain R y.1 * dimerChain M y.1 := fun y ↦ by
      rw [dimerChain_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (R.whiteEdge_mem w) h), one_mul]
      by_cases hy : y = R.whiteEdge w
      · subst hy
        simp only [lt_self_iff_false, ↓reduceIte, dimerChain_apply, R.whiteEdge_mem w, one_mul,
          CharTwo.add_self_eq_zero]
      · have hne : (R.ciliation.whitePos y.1).val ≠
            (R.ciliation.whitePos (R.whiteEdge w).1).val := fun h ↦ hy (whitePos_injective h)
        have h1 := R.ciliation_whitePos_ref (R.whiteEdge_mem w)
        have h2 := (R.ciliation.whitePos y.1).2
        have hdeg : Γ.whiteDegree (Γ.whiteEnd (R.whiteEdge w).1) = Γ.whiteDegree (Γ.whiteEnd y.1) :=
          congrArg Γ.whiteDegree ((R.whiteEdge w).2.trans y.2.symm)
        have hy_lt : (R.ciliation.whitePos y.1).val <
            (R.ciliation.whitePos (R.whiteEdge w).1).val := by omega
        have hnot : y.1 ∉ R.edges := fun hm ↦ hy (Subtype.ext (R.eq_whiteEdge_of_mem hm y.2))
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy_lt h), dimerChain_apply R y.1,
          ite_eq_right_iff.mpr (fun hm ↦ absurd hm hnot), zero_mul, add_zero]
    rw [Finset.sum_congr rfl (fun y _ ↦ hterm y), Finset.sum_add_distrib, dimerChain_sum_white]
  rw [hB, hW, M.card_black_eq_card_white]
  have : ∀ a b : ZMod 2, (a + b) + (a + b) = 0 := fun a b ↦ by
    rw [← two_mul, zmod2_two_eq_zero, zero_mul]
  exact this _ _

/-- For any two dimer covers `M, R` and reference ciliation `R.ciliation`,
`orderedInversionForm R.ciliation bIdx wIdx (dimerChain M + dimerChain R)` equals the sum of
their matching permutation parities. -/
theorem orderedInversionForm_add_dimer {n : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (M R : DimerCover Γ) :
    orderedInversionForm R.ciliation bIdx wIdx (dimerChain M + dimerChain R) =
      permSignZ2 (M.matchingPerm bIdx wIdx) + permSignZ2 (R.matchingPerm bIdx wIdx) := by
  let cil := R.ciliation
  rw [orderedInversionForm_add_chain, orderedInversionForm_dimerCover,
    orderedInversionForm_dimerCover]
  have hB := sum_edgeOrder_eq_raw_plus_cross Γ.blackEnd bIdx (fun e ↦ (cil.blackPos e).val)
    (blackEdgeOrder cil bIdx) (blackEdgeOrder_symm_lt_iff cil bIdx) (dimerChain M) (dimerChain R)
  have hW := sum_edgeOrder_eq_raw_plus_cross Γ.whiteEnd wIdx (fun e ↦ (cil.whitePos e).val)
    (whiteEdgeOrder cil wIdx) (whiteEdgeOrder_symm_lt_iff cil wIdx) (dimerChain M) (dimerChain R)
  have hcrossB : (∑ i : Fin n, ∑ j : Fin n,
      if i < j then (∑ e₁ : IncidentBlack Γ (bIdx i), dimerChain M e₁.1) *
        (∑ e₂ : IncidentBlack Γ (bIdx j), dimerChain R e₂.1) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then (1 : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [dimerChain_sum_black, mul_one]
  have hcrossW : (∑ i : Fin n, ∑ j : Fin n,
      if i < j then (∑ e₁ : IncidentWhite Γ (wIdx i), dimerChain M e₁.1) *
        (∑ e₂ : IncidentWhite Γ (wIdx j), dimerChain R e₂.1) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then (1 : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [dimerChain_sum_white, mul_one]
  rw [hB, hW, hcrossB, hcrossW]
  have hraw : (∑ b : Γ.B, ∑ x : IncidentBlack Γ b, ∑ y : IncidentBlack Γ b,
        if (cil.blackPos x.1).val < (cil.blackPos y.1).val
        then dimerChain M x.1 * dimerChain R y.1 else 0) +
      (∑ w : Γ.W, ∑ x : IncidentWhite Γ w, ∑ y : IncidentWhite Γ w,
        if (cil.whitePos x.1).val < (cil.whitePos y.1).val
        then dimerChain M x.1 * dimerChain R y.1 else 0) =
      rawIntersectionForm cil (dimerChain R) (dimerChain M) := by
    rw [rawIntersectionForm_eq_pos]
    congr 1
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
        split_ifs <;> simp [mul_comm]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
        split_ifs <;> simp [mul_comm]
  set C := ∑ i : Fin n, ∑ j : Fin n, if i < j then (1 : ZMod 2) else 0
  have hC : C + C = 0 := CharTwo.add_self_eq_zero C
  have hadd : ∀ a b c : ZMod 2, (a + (b + C) + (c + C)) = a + ((b + c) + (C + C)) := by
    intro a b c; ring
  rw [hadd, hraw, rawIntersectionForm_ciliation_dimer_left M R, hC, add_zero, add_zero]

/-- On 1-cycles `u, v ∈ CycleSubmodule Γ`, `orderedInversionForm` satisfies the exact
quadratic-refinement law with respect to `cycleIntersectionForm Γ`. -/
theorem orderedInversionForm_add_cycle (cil : Ciliation Γ) {nB nW : ℕ}
    (bIdx : Fin nB ≃ Γ.B) (wIdx : Fin nW ≃ Γ.W) (u v : CycleSubmodule Γ) :
    orderedInversionForm cil bIdx wIdx (u.1 + v.1) =
      orderedInversionForm cil bIdx wIdx u.1 + orderedInversionForm cil bIdx wIdx v.1 +
        cycleIntersectionForm Γ u v := by
  obtain ⟨huB, huW⟩ := (mem_cycleSubmodule_iff Γ).mp u.2
  rw [orderedInversionForm_add_chain]
  have hB := sum_edgeOrder_eq_raw_plus_cross Γ.blackEnd bIdx (fun e ↦ (cil.blackPos e).val)
    (blackEdgeOrder cil bIdx) (blackEdgeOrder_symm_lt_iff cil bIdx) u.1 v.1
  have hW := sum_edgeOrder_eq_raw_plus_cross Γ.whiteEnd wIdx (fun e ↦ (cil.whitePos e).val)
    (whiteEdgeOrder cil wIdx) (whiteEdgeOrder_symm_lt_iff cil wIdx) u.1 v.1
  have hcrossB : (∑ i : Fin nB, ∑ j : Fin nB,
      if i < j then (∑ e₁ : IncidentBlack Γ (bIdx i), u.1 e₁.1) *
        (∑ e₂ : IncidentBlack Γ (bIdx j), v.1 e₂.1) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [huB (bIdx i)]
  have hcrossW : (∑ i : Fin nW, ∑ j : Fin nW,
      if i < j then (∑ e₁ : IncidentWhite Γ (wIdx i), u.1 e₁.1) *
        (∑ e₂ : IncidentWhite Γ (wIdx j), v.1 e₂.1) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [huW (wIdx i)]
  rw [hB, hW, hcrossB, hcrossW, add_zero, add_zero]
  have hraw : (∑ b : Γ.B, ∑ x : IncidentBlack Γ b, ∑ y : IncidentBlack Γ b,
        if (cil.blackPos x.1).val < (cil.blackPos y.1).val then u.1 x.1 * v.1 y.1 else 0) +
      (∑ w : Γ.W, ∑ x : IncidentWhite Γ w, ∑ y : IncidentWhite Γ w,
        if (cil.whitePos x.1).val < (cil.whitePos y.1).val then u.1 x.1 * v.1 y.1 else 0) =
      rawIntersectionForm cil v.1 u.1 := by
    rw [rawIntersectionForm_eq_pos]
    congr 1
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
        split_ifs <;> simp [mul_comm]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
        split_ifs <;> simp [mul_comm]
  rw [add_assoc, hraw, ← cycleIntersectionForm_eq_raw cil v u, cycleIntersectionForm_comm]

end EdgeOrders

end Papers.arxiv_2408_12066
end

