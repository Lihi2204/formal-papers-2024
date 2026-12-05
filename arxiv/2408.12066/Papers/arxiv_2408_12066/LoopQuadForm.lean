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
public import Papers.arxiv_2408_12066.ChordPairingSwap
public import Papers.arxiv_2408_12066.LoopSystem

import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Ring

/-!
# Loop-System Chord-Pairing Quadratic Form and Ciliation Clicks

Constructs the intrinsic loop-system chord-pairing quadratic form `edgeLoopQuadForm` /
`invQuadForm` on mod-2 1-cycles `CycleSubmodule Γ`, equates it to `orderedInversionForm` via
`permLoopQuad_eq_permSignZ2`, and proves the quadratic refinement and ciliation-click shift laws
used in Sections II.B, III, and IV of Sri Tata, *Rank-$N$ Dimer Models on Surfaces*
(`arXiv:2408.12066v1`):

1. **Ciliation click shift identities**: `orderedInversionForm_clickBlack` and
   `orderedInversionForm_clickWhite`.
2. **Intrinsic loop-system spin form (`edgeLoopQuadForm`)**: lifts `chordLoopQuad` to
   `ActiveEdge z.1 := {e : Γ.E // z.1 e = 1}` using local consecutive active edge pairings and
   proves `edgeLoopQuadForm_eq_orderedInversionForm`.
3. **Canonical `invQuadForm` API**: exports `invQuadForm`, `invQuadForm_add`,
   `invQuadForm_clickBlack`, `invQuadForm_clickWhite`, and `invQuadForm_dimer_diff`.

## Main declarations

- `Papers.arxiv_2408_12066.orderedInversionForm_clickBlack`,
  `Papers.arxiv_2408_12066.orderedInversionForm_clickWhite`
- `Papers.arxiv_2408_12066.edgeLoopQuadForm`,
  `Papers.arxiv_2408_12066.edgeLoopQuadForm_eq_orderedInversionForm`
- `Papers.arxiv_2408_12066.invQuadForm`, `Papers.arxiv_2408_12066.invQuadForm_add`,
  `Papers.arxiv_2408_12066.invQuadForm_clickBlack`,
  `Papers.arxiv_2408_12066.invQuadForm_clickWhite`,
  `Papers.arxiv_2408_12066.invQuadForm_dimer_diff`

## Source correspondence

- `main.tex`, `arXiv:2408.12066v1`, Sections II.B, III, IV, and
  Appendix B.1.1 (loop-system quadratic form and ciliation dependence).
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv Equiv.Perm TauCeti
open scoped BigOperators

universe u

section ClickShifts

variable {Γ : BipartiteRibbonGraph.{u}}

private lemma zmod2_eq_zero_or_one' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod2_sq' (x : ZMod 2) : x * x = x := by
  rcases zmod2_eq_zero_or_one' x with rfl | rfl <;> decide

private lemma blackPos_val_eq' {cil : Ciliation Γ} {e : Γ.E} {b : Γ.B} (h : Γ.blackEnd e = b) :
    ((cil.blackOrder b).symm ⟨e, h⟩).val = (cil.blackPos e).val := by
  subst h; rw [cil.blackPos_def]

private lemma whitePos_val_eq' {cil : Ciliation Γ} {e : Γ.E} {w : Γ.W} (h : Γ.whiteEnd e = w) :
    ((cil.whiteOrder w).symm ⟨e, h⟩).val = (cil.whitePos e).val := by
  subst h; rw [cil.whitePos_def]

private lemma blackPos_inj' {cil : Ciliation Γ} {b : Γ.B} {x y : IncidentBlack Γ b}
    (h : (cil.blackPos x.1).val = (cil.blackPos y.1).val) : x = y :=
  (cil.blackOrder b).symm.injective
    (Fin.ext ((blackPos_val_eq' x.2).trans (h.trans (blackPos_val_eq' y.2).symm)))

private lemma whitePos_inj' {cil : Ciliation Γ} {w : Γ.W} {x y : IncidentWhite Γ w}
    (h : (cil.whitePos x.1).val = (cil.whitePos y.1).val) : x = y :=
  (cil.whiteOrder w).symm.injective
    (Fin.ext ((whitePos_val_eq' x.2).trans (h.trans (whitePos_val_eq' y.2).symm)))

private lemma sum_subtype_eq_sum_ite {α M : Type*} [Fintype α] [AddCommMonoid M]
    (p : α → Prop) [DecidablePred p] (f : α → M) :
    (∑ x : {a : α // p a}, f x.1) = ∑ a : α, if p a then f a else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ ↦ x.1)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma equiv_fin_eq_of_lt_iff {α : Type*} [Finite α] {n : ℕ}
    (σ₁ σ₂ : Fin n ≃ α) (h : ∀ a b : α, σ₁.symm a < σ₁.symm b ↔ σ₂.symm a < σ₂.symm b) :
    σ₁ = σ₂ := by
  classical
  let _ := Fintype.ofFinite α
  have hsymm : ∀ a : α, (σ₁.symm a).1 = (σ₂.symm a).1 := fun a ↦ by
    have hc : ∀ σ : Fin n ≃ α,
        (σ.symm a).1 = (Finset.univ.filter fun x : α ↦ σ.symm x < σ.symm a).card := fun σ ↦ by
      have hbij : (Finset.univ.filter fun x : α ↦ σ.symm x < σ.symm a).card =
          (Finset.Iio (σ.symm a)).card :=
        Finset.card_bij (fun x _ ↦ σ.symm x)
          (fun x hx ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ hxy ↦ σ.symm.injective hxy)
          (fun i hi ↦ ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using Finset.mem_Iio.mp hi⟩, σ.symm_apply_apply i⟩)
      rw [hbij, Fin.card_Iio]
    rw [hc σ₁, hc σ₂]
    congr 1; ext x; simp [h x a]
  ext k : 1
  exact σ₁.symm.injective (Fin.ext (by
    simpa [Equiv.symm_apply_apply] using (hsymm (σ₂ k)).symm))

private lemma clickPos_helper {d : ℕ} {α : Type u} (val : α → Γ.E)
    (hinj : Function.Injective val) (σ : Perm Γ.E) (ord ord' : Fin d ≃ α) (e₀ : Γ.E)
    (hord : ∀ k, val (ord k) = (σ ^ k.val) e₀)
    (hord' : ∀ k, val (ord' k) = (σ ^ k.val) (σ e₀))
    (hpow : (σ ^ d) e₀ = e₀) (x : α) :
    (ord'.symm x).val =
      if (ord.symm x).val = 0 then d - 1 else (ord.symm x).val - 1 := by
  let k := ord.symm x
  have hd : 0 < d := Fin.pos k
  let k' : Fin d := ⟨if k.val = 0 then d - 1 else k.val - 1, by split_ifs <;> omega⟩
  have hk_val : val (ord' k') = val x := by
    rw [hord' k', ← Perm.mul_apply, ← pow_succ]
    have hkx : val (ord k) = val x := congrArg val (ord.apply_symm_apply x)
    rw [hord k] at hkx
    by_cases hk0 : k.val = 0
    · have h1 : k'.val + 1 = d := by dsimp [k']; simp [hk0]; omega
      rw [h1, hpow]
      simpa [hk0] using hkx
    · have h1 : k'.val + 1 = k.val := by dsimp [k']; simp [hk0]; omega
      rw [h1]; exact hkx
  exact congrArg Fin.val (ord'.symm_apply_eq.mpr (hinj hk_val).symm)

private lemma clickBlack_blackPos_val' (cil : Ciliation Γ) (b₀ : Γ.B) (e : Γ.E) :
    ((cil.clickBlack b₀).blackPos e).val =
      if Γ.blackEnd e = b₀ then
        let p := (cil.blackPos e).val
        if p = 0 then Γ.blackDegree b₀ - 1 else p - 1
      else (cil.blackPos e).val := by
  by_cases he : Γ.blackEnd e = b₀
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd he h)]
    let x : IncidentBlack Γ b₀ := ⟨e, he⟩
    have hpos := clickPos_helper Subtype.val Subtype.val_injective Γ.rotB⁻¹
      (cil.blackOrder b₀) ((cil.clickBlack b₀).blackOrder b₀) (cil.firstBlack b₀).1
      (fun k ↦ cil.blackOrder_apply b₀ k)
      (fun k ↦ by
        rw [Ciliation.blackOrder_apply, cil.clickBlack_firstBlack_self, coe_rotBInvFiber_apply])
      (rotBInv_pow_blackDegree Γ b₀ (cil.firstBlack b₀)) x
    have hp1 : ((cil.blackOrder b₀).symm x).val = (cil.blackPos e).val := blackPos_val_eq' he
    have hp2 : (((cil.clickBlack b₀).blackOrder b₀).symm x).val =
        ((cil.clickBlack b₀).blackPos e).val := blackPos_val_eq' he
    rw [← hp2, ← hp1]; exact hpos
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he)]
    have hord : (cil.clickBlack b₀).blackOrder (Γ.blackEnd e) = cil.blackOrder (Γ.blackEnd e) := by
      ext k : 1; apply Subtype.ext
      simp [Ciliation.blackOrder_apply, cil.clickBlack_firstBlack_of_ne he]
    rw [Ciliation.blackPos_def, Ciliation.blackPos_def, hord]

private lemma clickWhite_whitePos_val' (cil : Ciliation Γ) (w₀ : Γ.W) (e : Γ.E) :
    ((cil.clickWhite w₀).whitePos e).val =
      if Γ.whiteEnd e = w₀ then
        let p := (cil.whitePos e).val
        if p = 0 then Γ.whiteDegree w₀ - 1 else p - 1
      else (cil.whitePos e).val := by
  by_cases he : Γ.whiteEnd e = w₀
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd he h)]
    let x : IncidentWhite Γ w₀ := ⟨e, he⟩
    have hpos := clickPos_helper Subtype.val Subtype.val_injective Γ.rotW
      (cil.whiteOrder w₀) ((cil.clickWhite w₀).whiteOrder w₀) (cil.firstWhite w₀).1
      (fun k ↦ cil.whiteOrder_apply w₀ k)
      (fun k ↦ by
        rw [Ciliation.whiteOrder_apply, cil.clickWhite_firstWhite_self, coe_rotWFiber_apply])
      (rotW_pow_whiteDegree Γ w₀ (cil.firstWhite w₀)) x
    have hp1 : ((cil.whiteOrder w₀).symm x).val = (cil.whitePos e).val := whitePos_val_eq' he
    have hp2 : (((cil.clickWhite w₀).whiteOrder w₀).symm x).val =
        ((cil.clickWhite w₀).whitePos e).val := whitePos_val_eq' he
    rw [← hp2, ← hp1]; exact hpos
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he)]
    have hord : (cil.clickWhite w₀).whiteOrder (Γ.whiteEnd e) = cil.whiteOrder (Γ.whiteEnd e) := by
      ext k : 1; apply Subtype.ext
      simp [Ciliation.whiteOrder_apply, cil.clickWhite_firstWhite_of_ne he]
    rw [Ciliation.whitePos_def, Ciliation.whitePos_def, hord]

private lemma invCount_click {nE : ℕ} (ord₁ ord₁' ord₂ : Fin nE ≃ Γ.E)
    (z : Γ.E → ZMod 2) (e₀ : Γ.E) (S : Γ.E → Prop) [DecidablePred S]
    (hS0 : S e₀) (hzS : ∑ e : Γ.E, (if S e then z e else 0) = 0)
    (h1 : ∀ {e}, S e → e ≠ e₀ → ord₁.symm e₀ < ord₁.symm e ∧ ¬ ord₁'.symm e₀ < ord₁'.symm e)
    (h2 : ∀ {e}, S e → e ≠ e₀ → ¬ ord₁.symm e < ord₁.symm e₀ ∧ ord₁'.symm e < ord₁'.symm e₀)
    (h3 : ∀ {a b}, ¬ ((a = e₀ ∧ S b ∧ b ≠ e₀) ∨ (b = e₀ ∧ S a ∧ a ≠ e₀)) →
      (ord₁'.symm a < ord₁'.symm b ↔ ord₁.symm a < ord₁.symm b)) :
    (∑ e₁ : Γ.E, ∑ e₂ : Γ.E,
        if ord₁'.symm e₁ < ord₁'.symm e₂ ∧ ord₂.symm e₂ < ord₂.symm e₁
        then z e₁ * z e₂ else 0) =
      (∑ e₁ : Γ.E, ∑ e₂ : Γ.E,
        if ord₁.symm e₁ < ord₁.symm e₂ ∧ ord₂.symm e₂ < ord₂.symm e₁
        then z e₁ * z e₂ else 0) + z e₀ := by
  classical
  let F : (Fin nE ≃ Γ.E) → Γ.E → Γ.E → ZMod 2 := fun ord e₁ e₂ ↦
    if ord.symm e₁ < ord.symm e₂ ∧ ord₂.symm e₂ < ord₂.symm e₁ then z e₁ * z e₂ else 0
  suffices hsum : (∑ e₁ : Γ.E, ∑ e₂ : Γ.E, (F ord₁' e₁ e₂ + F ord₁ e₁ e₂)) = z e₀ by
    have hadd : (∑ e₁ : Γ.E, ∑ e₂ : Γ.E, F ord₁' e₁ e₂) +
        (∑ e₁ : Γ.E, ∑ e₂ : Γ.E, F ord₁ e₁ e₂) = z e₀ := by
      simpa only [Finset.sum_add_distrib] using hsum
    change (∑ e₁ : Γ.E, ∑ e₂ : Γ.E, F ord₁' e₁ e₂) =
      (∑ e₁ : Γ.E, ∑ e₂ : Γ.E, F ord₁ e₁ e₂) + z e₀
    have hsub : ∀ x y w : ZMod 2, x + y = w → x = y + w := fun x y w h ↦ by
      rw [← h, add_comm y (x + y), add_assoc, CharTwo.add_self_eq_zero, add_zero]
    exact hsub _ _ _ hadd
  have hdiff : ∀ e₁ e₂ : Γ.E, F ord₁' e₁ e₂ + F ord₁ e₁ e₂ =
      (if e₁ = e₀ ∧ S e₂ ∧ e₂ ≠ e₀ ∧ ord₂.symm e₂ < ord₂.symm e₀ then z e₀ * z e₂ else 0) +
      (if e₂ = e₀ ∧ S e₁ ∧ e₁ ≠ e₀ ∧ ord₂.symm e₀ < ord₂.symm e₁ then z e₀ * z e₁ else 0) := by
    intro e₁ e₂
    dsimp only [F]
    by_cases hc1 : e₁ = e₀ ∧ S e₂ ∧ e₂ ≠ e₀
    · rcases hc1 with ⟨he10, hS2, hne⟩
      obtain ⟨ho1, hn1⟩ := h1 hS2 hne
      by_cases hlt : ord₂.symm e₂ < ord₂.symm e₀ <;>
        simp [he10, ho1, hn1, hS2, hne, hlt, CharTwo.add_self_eq_zero]
    · by_cases hc2 : e₂ = e₀ ∧ S e₁ ∧ e₁ ≠ e₀
      · rcases hc2 with ⟨he20, hS1, hne⟩
        obtain ⟨hn1, ho1⟩ := h2 hS1 hne
        by_cases hlt : ord₂.symm e₀ < ord₂.symm e₁ <;>
          simp [he20, ho1, hn1, hS1, hne, hlt, mul_comm, CharTwo.add_self_eq_zero]
      · have heq := h3 (a := e₁) (b := e₂) (fun h ↦ h.elim hc1 hc2)
        have hnot1 : ¬ (e₁ = e₀ ∧ S e₂ ∧ e₂ ≠ e₀ ∧ ord₂.symm e₂ < ord₂.symm e₀) :=
          fun ⟨a, b, c, _⟩ ↦ hc1 ⟨a, b, c⟩
        have hnot2 : ¬ (e₂ = e₀ ∧ S e₁ ∧ e₁ ≠ e₀ ∧ ord₂.symm e₀ < ord₂.symm e₁) :=
          fun ⟨a, b, c, _⟩ ↦ hc2 ⟨a, b, c⟩
        simp only [heq, hnot1, hnot2, ↓reduceIte, CharTwo.add_self_eq_zero]
  simp_rw [hdiff, Finset.sum_add_distrib]
  have hs1 : (∑ e₁ : Γ.E, ∑ e₂ : Γ.E,
      if e₁ = e₀ ∧ S e₂ ∧ e₂ ≠ e₀ ∧ ord₂.symm e₂ < ord₂.symm e₀ then z e₀ * z e₂ else 0) =
      ∑ e : Γ.E, if S e ∧ e ≠ e₀ ∧ ord₂.symm e < ord₂.symm e₀ then z e₀ * z e else 0 := by
    rw [Finset.sum_eq_single e₀ (fun e₁ _ he₁ ↦ Finset.sum_eq_zero fun e₂ _ ↦ by simp [he₁])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  have hs2 : (∑ e₁ : Γ.E, ∑ e₂ : Γ.E,
      if e₂ = e₀ ∧ S e₁ ∧ e₁ ≠ e₀ ∧ ord₂.symm e₀ < ord₂.symm e₁ then z e₀ * z e₁ else 0) =
      ∑ e : Γ.E, if S e ∧ e ≠ e₀ ∧ ord₂.symm e₀ < ord₂.symm e then z e₀ * z e else 0 := by
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    rw [Finset.sum_eq_single e₀ (fun e₂ _ he₂ ↦ by simp [he₂])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [hs1, hs2, ← Finset.sum_add_distrib]
  have hcomb : ∀ e : Γ.E,
      (if S e ∧ e ≠ e₀ ∧ ord₂.symm e < ord₂.symm e₀ then z e₀ * z e else 0) +
      (if S e ∧ e ≠ e₀ ∧ ord₂.symm e₀ < ord₂.symm e then z e₀ * z e else 0) =
      z e₀ * (if S e then z e else 0) + (if e = e₀ then z e₀ * z e₀ else 0) := fun e ↦ by
    by_cases he : e = e₀
    · subst he; simp [hS0, CharTwo.add_self_eq_zero]
    · have hne : ord₂.symm e ≠ ord₂.symm e₀ := ord₂.symm.injective.ne he
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · by_cases hSe : S e <;> simp [he, hSe, hlt, lt_asymm hlt]
      · by_cases hSe : S e <;> simp [he, hSe, hgt, lt_asymm hgt]
  simp_rw [hcomb, Finset.sum_add_distrib, ← Finset.mul_sum, hzS, mul_zero, zero_add]
  rw [Finset.sum_eq_single e₀ (fun e _ he ↦ by simp [he]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [zmod2_sq']

/-- Clicking a black ciliation at `b₀` shifts `orderedInversionForm` on any 1-cycle `z` by
`z (cil.firstBlack b₀)`. -/
theorem orderedInversionForm_clickBlack (cil : Ciliation Γ) {nB nW : ℕ}
    (bIdx : Fin nB ≃ Γ.B) (wIdx : Fin nW ≃ Γ.W) (b₀ : Γ.B) (z : CycleSubmodule Γ) :
    orderedInversionForm (cil.clickBlack b₀) bIdx wIdx z.1 =
      orderedInversionForm cil bIdx wIdx z.1 + z.1 (cil.firstBlack b₀).1 := by
  classical
  let e₀ := (cil.firstBlack b₀).1
  have he₀_end : Γ.blackEnd e₀ = b₀ := (cil.firstBlack b₀).2
  have he₀_pos : (cil.blackPos e₀).val = 0 := by
    have h0 : cil.blackOrder b₀ ⟨0, Γ.blackDegree_pos b₀⟩ = cil.firstBlack b₀ := by
      ext; simp [Ciliation.blackOrder_apply]
    have hs := congrArg Fin.val ((cil.blackOrder b₀).symm_apply_eq.mpr h0.symm)
    rw [← blackPos_val_eq' he₀_end]
    exact hs
  have hzB : ∑ e : Γ.E, (if Γ.blackEnd e = b₀ then z.1 e else 0) = 0 := by
    have hsum := ((mem_cycleSubmodule_iff Γ).mp z.2).1 b₀
    rw [sum_subtype_eq_sum_ite (fun e : Γ.E ↦ Γ.blackEnd e = b₀) z.1] at hsum
    exact hsum
  have hw_eq : whiteEdgeOrder (cil.clickBlack b₀) wIdx = whiteEdgeOrder cil wIdx := by
    refine equiv_fin_eq_of_lt_iff _ _ fun e₁ e₂ ↦ ?_
    rw [whiteEdgeOrder_symm_lt_iff, whiteEdgeOrder_symm_lt_iff]
    have hpos : ∀ e, (cil.clickBlack b₀).whitePos e = cil.whitePos e := fun e ↦ by
      have hord : (cil.clickBlack b₀).whiteOrder (Γ.whiteEnd e) =
          cil.whiteOrder (Γ.whiteEnd e) := by
        ext k : 1; apply Subtype.ext; simp [Ciliation.whiteOrder_apply]
      rw [Ciliation.whitePos_def, Ciliation.whitePos_def, hord]
    simp [hpos]
  rw [orderedInversionForm_def, orderedInversionForm_def, hw_eq]
  refine invCount_click (blackEdgeOrder cil bIdx) (blackEdgeOrder (cil.clickBlack b₀) bIdx)
    (whiteEdgeOrder cil wIdx) z.1 e₀ (fun e ↦ Γ.blackEnd e = b₀) he₀_end hzB ?_ ?_ ?_
  · intro e he hne
    have hpos : 0 < (cil.blackPos e).val := Nat.pos_of_ne_zero fun hp ↦ hne <| by
      have := blackPos_inj' (cil := cil) (b := b₀) (x := ⟨e, he⟩) (y := ⟨e₀, he₀_end⟩)
        (hp.trans he₀_pos.symm)
      exact congrArg Subtype.val this
    refine ⟨(blackEdgeOrder_symm_lt_iff _ _ _ _).mpr (Or.inr ⟨he₀_end.trans he.symm,
      he₀_pos.symm ▸ hpos⟩), fun h ↦ ?_⟩
    rw [blackEdgeOrder_symm_lt_iff] at h
    rcases h with hlt | ⟨_, hpos_lt⟩
    · rw [he₀_end, he] at hlt; exact lt_irrefl _ hlt
    · rw [clickBlack_blackPos_val', clickBlack_blackPos_val'] at hpos_lt
      simp only [he₀_end, he, ↓reduceIte, he₀_pos, hpos.ne'] at hpos_lt
      have hlt := (cil.blackPos e).2
      have hdeg : Γ.blackDegree (Γ.blackEnd e) = Γ.blackDegree b₀ := congrArg Γ.blackDegree he
      omega
  · intro e he hne
    have hpos : 0 < (cil.blackPos e).val := Nat.pos_of_ne_zero fun hp ↦ hne <| by
      have := blackPos_inj' (cil := cil) (b := b₀) (x := ⟨e, he⟩) (y := ⟨e₀, he₀_end⟩)
        (hp.trans he₀_pos.symm)
      exact congrArg Subtype.val this
    refine ⟨fun h ↦ ?_, (blackEdgeOrder_symm_lt_iff _ _ _ _).mpr
      (Or.inr ⟨he.trans he₀_end.symm, ?_⟩)⟩
    · rw [blackEdgeOrder_symm_lt_iff] at h
      rcases h with hlt | ⟨_, hpos_lt⟩
      · rw [he, he₀_end] at hlt; exact lt_irrefl _ hlt
      · rw [he₀_pos] at hpos_lt; omega
    · rw [clickBlack_blackPos_val', clickBlack_blackPos_val']
      simp only [he, he₀_end, ↓reduceIte, hpos.ne', he₀_pos]
      have hlt := (cil.blackPos e).2
      have hdeg : Γ.blackDegree (Γ.blackEnd e) = Γ.blackDegree b₀ := congrArg Γ.blackDegree he
      omega
  · intro a b hnot
    rw [blackEdgeOrder_symm_lt_iff, blackEdgeOrder_symm_lt_iff]
    by_cases ha : Γ.blackEnd a = b₀ <;> by_cases hb : Γ.blackEnd b = b₀
    · by_cases ha0 : a = e₀ <;> by_cases hb0 : b = e₀
      · subst ha0; subst hb0; simp [lt_self_iff_false]
      · exact absurd (Or.inl ⟨ha0, hb, hb0⟩) hnot
      · exact absurd (Or.inr ⟨hb0, ha, ha0⟩) hnot
      · have hpa : 0 < (cil.blackPos a).val := Nat.pos_of_ne_zero fun hp ↦ ha0 <| by
          have := blackPos_inj' (cil := cil) (b := b₀) (x := ⟨a, ha⟩) (y := ⟨e₀, he₀_end⟩)
            (hp.trans he₀_pos.symm)
          exact congrArg Subtype.val this
        have hpb : 0 < (cil.blackPos b).val := Nat.pos_of_ne_zero fun hp ↦ hb0 <| by
          have := blackPos_inj' (cil := cil) (b := b₀) (x := ⟨b, hb⟩) (y := ⟨e₀, he₀_end⟩)
            (hp.trans he₀_pos.symm)
          exact congrArg Subtype.val this
        simp [ha, hb, clickBlack_blackPos_val', hpa.ne', hpb.ne']
        omega
    · have hne : Γ.blackEnd a ≠ Γ.blackEnd b := by rw [ha]; exact Ne.symm hb
      simp [hne]
    · have hne : Γ.blackEnd a ≠ Γ.blackEnd b := by rw [hb]; exact ha
      simp [hne]
    · simp [ha, hb, clickBlack_blackPos_val']

private theorem orderedInversionForm_symm (cil : Ciliation Γ) {nB nW : ℕ}
    (bIdx : Fin nB ≃ Γ.B) (wIdx : Fin nW ≃ Γ.W) (z : Γ.E → ZMod 2) :
    orderedInversionForm cil bIdx wIdx z =
      ∑ e₁ : Γ.E, ∑ e₂ : Γ.E,
        if (whiteEdgeOrder cil wIdx).symm e₁ < (whiteEdgeOrder cil wIdx).symm e₂ ∧
            (blackEdgeOrder cil bIdx).symm e₂ < (blackEdgeOrder cil bIdx).symm e₁
        then z e₁ * z e₂ else 0 := by
  classical
  rw [orderedInversionForm_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [and_comm, mul_comm]

/-- Clicking a white ciliation at `w₀` shifts `orderedInversionForm` on any 1-cycle `z` by
`z (cil.firstWhite w₀)`. -/
theorem orderedInversionForm_clickWhite (cil : Ciliation Γ) {nB nW : ℕ}
    (bIdx : Fin nB ≃ Γ.B) (wIdx : Fin nW ≃ Γ.W) (w₀ : Γ.W) (z : CycleSubmodule Γ) :
    orderedInversionForm (cil.clickWhite w₀) bIdx wIdx z.1 =
      orderedInversionForm cil bIdx wIdx z.1 + z.1 (cil.firstWhite w₀).1 := by
  classical
  let e₀ := (cil.firstWhite w₀).1
  have he₀_end : Γ.whiteEnd e₀ = w₀ := (cil.firstWhite w₀).2
  have he₀_pos : (cil.whitePos e₀).val = 0 := by
    have h0 : cil.whiteOrder w₀ ⟨0, Γ.whiteDegree_pos w₀⟩ = cil.firstWhite w₀ := by
      ext; simp [Ciliation.whiteOrder_apply]
    have hs := congrArg Fin.val ((cil.whiteOrder w₀).symm_apply_eq.mpr h0.symm)
    rw [← whitePos_val_eq' he₀_end]
    exact hs
  have hzW : ∑ e : Γ.E, (if Γ.whiteEnd e = w₀ then z.1 e else 0) = 0 := by
    have hsum := ((mem_cycleSubmodule_iff Γ).mp z.2).2 w₀
    rw [sum_subtype_eq_sum_ite (fun e : Γ.E ↦ Γ.whiteEnd e = w₀) z.1] at hsum
    exact hsum
  have hb_eq : blackEdgeOrder (cil.clickWhite w₀) bIdx = blackEdgeOrder cil bIdx := by
    refine equiv_fin_eq_of_lt_iff _ _ fun e₁ e₂ ↦ ?_
    rw [blackEdgeOrder_symm_lt_iff, blackEdgeOrder_symm_lt_iff]
    have hpos : ∀ e, (cil.clickWhite w₀).blackPos e = cil.blackPos e := fun e ↦ by
      have hord : (cil.clickWhite w₀).blackOrder (Γ.blackEnd e) =
          cil.blackOrder (Γ.blackEnd e) := by
        ext k : 1; apply Subtype.ext; simp [Ciliation.blackOrder_apply]
      rw [Ciliation.blackPos_def, Ciliation.blackPos_def, hord]
    simp [hpos]
  rw [orderedInversionForm_symm, orderedInversionForm_symm, hb_eq]
  refine invCount_click (whiteEdgeOrder cil wIdx) (whiteEdgeOrder (cil.clickWhite w₀) wIdx)
    (blackEdgeOrder cil bIdx) z.1 e₀ (fun e ↦ Γ.whiteEnd e = w₀) he₀_end hzW ?_ ?_ ?_
  · intro e he hne
    have hpos : 0 < (cil.whitePos e).val := Nat.pos_of_ne_zero fun hp ↦ hne <| by
      have := whitePos_inj' (cil := cil) (w := w₀) (x := ⟨e, he⟩) (y := ⟨e₀, he₀_end⟩)
        (hp.trans he₀_pos.symm)
      exact congrArg Subtype.val this
    refine ⟨(whiteEdgeOrder_symm_lt_iff _ _ _ _).mpr (Or.inr ⟨he₀_end.trans he.symm,
      he₀_pos.symm ▸ hpos⟩), fun h ↦ ?_⟩
    rw [whiteEdgeOrder_symm_lt_iff] at h
    rcases h with hlt | ⟨_, hpos_lt⟩
    · rw [he₀_end, he] at hlt; exact lt_irrefl _ hlt
    · rw [clickWhite_whitePos_val', clickWhite_whitePos_val'] at hpos_lt
      simp only [he₀_end, he, ↓reduceIte, he₀_pos, hpos.ne'] at hpos_lt
      have hlt := (cil.whitePos e).2
      have hdeg : Γ.whiteDegree (Γ.whiteEnd e) = Γ.whiteDegree w₀ := congrArg Γ.whiteDegree he
      omega
  · intro e he hne
    have hpos : 0 < (cil.whitePos e).val := Nat.pos_of_ne_zero fun hp ↦ hne <| by
      have := whitePos_inj' (cil := cil) (w := w₀) (x := ⟨e, he⟩) (y := ⟨e₀, he₀_end⟩)
        (hp.trans he₀_pos.symm)
      exact congrArg Subtype.val this
    refine ⟨fun h ↦ ?_, (whiteEdgeOrder_symm_lt_iff _ _ _ _).mpr
      (Or.inr ⟨he.trans he₀_end.symm, ?_⟩)⟩
    · rw [whiteEdgeOrder_symm_lt_iff] at h
      rcases h with hlt | ⟨_, hpos_lt⟩
      · rw [he, he₀_end] at hlt; exact lt_irrefl _ hlt
      · rw [he₀_pos] at hpos_lt; omega
    · rw [clickWhite_whitePos_val', clickWhite_whitePos_val']
      simp only [he, he₀_end, ↓reduceIte, hpos.ne', he₀_pos]
      have hlt := (cil.whitePos e).2
      have hdeg : Γ.whiteDegree (Γ.whiteEnd e) = Γ.whiteDegree w₀ := congrArg Γ.whiteDegree he
      omega
  · intro a b hnot
    rw [whiteEdgeOrder_symm_lt_iff, whiteEdgeOrder_symm_lt_iff]
    by_cases ha : Γ.whiteEnd a = w₀ <;> by_cases hb : Γ.whiteEnd b = w₀
    · by_cases ha0 : a = e₀ <;> by_cases hb0 : b = e₀
      · subst ha0; subst hb0; simp [lt_self_iff_false]
      · exact absurd (Or.inl ⟨ha0, hb, hb0⟩) hnot
      · exact absurd (Or.inr ⟨hb0, ha, ha0⟩) hnot
      · have hpa : 0 < (cil.whitePos a).val := Nat.pos_of_ne_zero fun hp ↦ ha0 <| by
          have := whitePos_inj' (cil := cil) (w := w₀) (x := ⟨a, ha⟩) (y := ⟨e₀, he₀_end⟩)
            (hp.trans he₀_pos.symm)
          exact congrArg Subtype.val this
        have hpb : 0 < (cil.whitePos b).val := Nat.pos_of_ne_zero fun hp ↦ hb0 <| by
          have := whitePos_inj' (cil := cil) (w := w₀) (x := ⟨b, hb⟩) (y := ⟨e₀, he₀_end⟩)
            (hp.trans he₀_pos.symm)
          exact congrArg Subtype.val this
        simp [ha, hb, clickWhite_whitePos_val', hpa.ne', hpb.ne']
        omega
    · have hne : Γ.whiteEnd a ≠ Γ.whiteEnd b := by rw [ha]; exact Ne.symm hb
      simp [hne]
    · have hne : Γ.whiteEnd a ≠ Γ.whiteEnd b := by rw [hb]; exact ha
      simp [hne]
    · simp [ha, hb, clickWhite_whitePos_val']

end ClickShifts

/-! ### 2. Intrinsic Chord-Pairing Loop-System Form -/

section LoopSystemForm

variable {Γ : BipartiteRibbonGraph.{u}}

private abbrev ActiveEdge (Γ : BipartiteRibbonGraph.{u}) (z : Γ.E → ZMod 2) : Type u :=
  {e : Γ.E // z e = 1}

private noncomputable instance instFintypeActiveEdge (z : Γ.E → ZMod 2) :
    Fintype (ActiveEdge Γ z) :=
  inferInstanceAs (Fintype {e : Γ.E // z e = 1})

private noncomputable def sortKeyEquiv' {α β : Type*} [Fintype α] [LinearOrder β] {n : ℕ}
    (hcard : Fintype.card α = n) (key : α → β) (hinj : Function.Injective key) : Fin n ≃ α := by
  classical
  let S := Finset.univ.image key
  have hS : S.card = n := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
  exact (S.orderIsoOfFin hS).toEquiv.trans (Equiv.ofBijective
    (fun a ↦ (⟨key a, Finset.mem_image_of_mem key (Finset.mem_univ a)⟩ : S))
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun y ↦ let ⟨a, _, ha⟩ := Finset.mem_image.mp y.2; ⟨a, Subtype.ext ha⟩⟩).symm

private lemma sortKeyEquiv'_strictMono {α β : Type*} [Fintype α] [LinearOrder β] {n : ℕ}
    (hcard : Fintype.card α = n) (key : α → β) (hinj : Function.Injective key) :
    StrictMono (key ∘ sortKeyEquiv' hcard key hinj) := by
  classical
  intro r₁ r₂ hr; dsimp [sortKeyEquiv']
  set S := Finset.univ.image key
  have hS : S.card = n := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
  let ke : α ≃ S := Equiv.ofBijective
    (fun a ↦ ⟨key a, Finset.mem_image_of_mem key (Finset.mem_univ a)⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun y ↦ let ⟨a, _, ha⟩ := Finset.mem_image.mp y.2; ⟨a, Subtype.ext ha⟩⟩
  have hv : ∀ y : S, key (ke.symm y) = y.1 := fun y ↦ congrArg Subtype.val (ke.apply_symm_apply y)
  change key (ke.symm _) < key (ke.symm _); rw [hv, hv]; exact (S.orderIsoOfFin hS).strictMono hr

private lemma sortKeyEquiv'_symm_lt_iff {α β : Type*} [Fintype α] [LinearOrder β] {n : ℕ}
    (hcard : Fintype.card α = n) (key : α → β) (hinj : Function.Injective key) (x y : α) :
    (sortKeyEquiv' hcard key hinj).symm x < (sortKeyEquiv' hcard key hinj).symm y ↔
      key x < key y := by
  have hm := sortKeyEquiv'_strictMono hcard key hinj
  simpa [Function.comp_apply] using
    (hm.lt_iff_lt (a := (sortKeyEquiv' hcard key hinj).symm x)
      (b := (sortKeyEquiv' hcard key hinj).symm y)).symm

private lemma sortKeyEquiv'_symm_val {α β : Type*} [Fintype α] [LinearOrder β] {n : ℕ}
    (hcard : Fintype.card α = n) (key : α → β) (hinj : Function.Injective key) (x : α) :
    ((sortKeyEquiv' hcard key hinj).symm x).1 =
      (Finset.univ.filter fun y : α ↦ key y < key x).card := by
  classical
  let ord := sortKeyEquiv' hcard key hinj
  have hbij : (Finset.univ.filter fun y : α ↦ key y < key x).card =
      (Finset.Iio (ord.symm x)).card :=
    Finset.card_bij (fun y _ ↦ ord.symm y)
      (fun y hy ↦ Finset.mem_Iio.mpr ((sortKeyEquiv'_symm_lt_iff hcard key hinj y x).mpr
        (Finset.mem_filter.mp hy).2))
      (fun _ _ _ _ h ↦ ord.symm.injective h)
      (fun i hi ↦ ⟨ord i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (sortKeyEquiv'_symm_lt_iff hcard key hinj (ord i) x).mp
          (by dsimp only [ord]; rw [Equiv.symm_apply_apply]; exact Finset.mem_Iio.mp hi)⟩,
        ord.symm_apply_apply i⟩)
  rw [hbij, Fin.card_Iio]

private lemma even_card_active_of_sum_zero {ι : Type*} [Fintype ι] (g : ι → ZMod 2)
    (hg : ∑ x : ι, g x = 0) : Even (Fintype.card {x : ι // g x = 1}) := by
  classical
  have hcast : ((Fintype.card {x : ι // g x = 1} : ℕ) : ZMod 2) = 0 := by
    have hsum : (∑ x : ι, g x) = ∑ x : ι, if g x = 1 then (1 : ZMod 2) else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rcases zmod2_eq_zero_or_one' (g x) with hx | hx <;> simp [hx]
    have hcard : Fintype.card {x : ι // g x = 1} =
        (Finset.univ.filter (fun x : ι ↦ g x = 1)).card :=
      Fintype.card_subtype _
    rw [hcard, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    have h1 : (∑ _x ∈ Finset.univ.filter (fun x : ι ↦ g x = 1), (1 : ZMod 2)) =
        ∑ x : ι, if g x = 1 then (1 : ZMod 2) else 0 := by
      rw [← Finset.sum_filter]
    rw [h1, ← hsum, hg]
  exact ZMod.natCast_eq_zero_iff_even.mp hcast

private lemma localFiber_card {V : Type u} [DecidableEq V]
    (endMap : Γ.E → V) (z : Γ.E → ZMod 2)
    (hz : ∀ v, ∑ x : {e : Γ.E // endMap e = v}, z x.1 = 0) (v : V) :
    Fintype.card {x : {e : Γ.E // endMap e = v} // z x.1 = 1} =
      2 * (Fintype.card {x : {e : Γ.E // endMap e = v} // z x.1 = 1} / 2) := by
  have hev := even_card_active_of_sum_zero (fun x : {e : Γ.E // endMap e = v} ↦ z x.1) (hz v)
  obtain ⟨m, hm⟩ := hev; omega

private noncomputable def localFiberOrder {V : Type u} [DecidableEq V]
    (endMap : Γ.E → V) (pos : Γ.E → ℕ)
    (hinj : ∀ v (x y : {e : Γ.E // endMap e = v}), pos x.1 = pos y.1 → x = y)
    (z : Γ.E → ZMod 2) (hz : ∀ v, ∑ x : {e : Γ.E // endMap e = v}, z x.1 = 0) (v : V) :
    Fin (2 * (Fintype.card {x : {e : Γ.E // endMap e = v} // z x.1 = 1} / 2)) ≃
      {x : {e : Γ.E // endMap e = v} // z x.1 = 1} :=
  sortKeyEquiv' (localFiber_card endMap z hz v)
    (fun x ↦ pos x.1.1) (fun _ _ h ↦ Subtype.ext (hinj v _ _ h))

private lemma localFiberOrder_symm_val {V : Type u} [DecidableEq V]
    (endMap : Γ.E → V) (pos : Γ.E → ℕ)
    (hinj : ∀ v (x y : {e : Γ.E // endMap e = v}), pos x.1 = pos y.1 → x = y)
    (z : Γ.E → ZMod 2) (hz : ∀ v, ∑ x : {e : Γ.E // endMap e = v}, z x.1 = 0) (v : V)
    (x : {x : {e : Γ.E // endMap e = v} // z x.1 = 1}) :
    ((localFiberOrder endMap pos hinj z hz v).symm x).1 =
      (Finset.univ.filter fun y : {x : {e : Γ.E // endMap e = v} // z x.1 = 1} ↦
        pos y.1.1 < pos x.1.1).card := by
  unfold localFiberOrder
  exact sortKeyEquiv'_symm_val (localFiber_card endMap z hz v)
    (fun y ↦ pos y.1.1) (fun _ _ h ↦ Subtype.ext (hinj v _ _ h)) x

private noncomputable def fiberPartnerFun {V : Type u} [DecidableEq V]
    (endMap : Γ.E → V) (pos : Γ.E → ℕ)
    (hinj : ∀ v (x y : {e : Γ.E // endMap e = v}), pos x.1 = pos y.1 → x = y)
    (z : Γ.E → ZMod 2) (hz : ∀ v, ∑ x : {e : Γ.E // endMap e = v}, z x.1 = 0)
    (a : ActiveEdge Γ z) : ActiveEdge Γ z :=
  let v := endMap a.1
  let ord := localFiberOrder endMap pos hinj z hz v
  let m := Fintype.card {x : {e : Γ.E // endMap e = v} // z x.1 = 1} / 2
  let y := ord (adjSwap m (ord.symm ⟨⟨a.1, rfl⟩, a.2⟩))
  ⟨y.1.1, y.2⟩

private lemma fiberPartnerFun_end {V : Type u} [DecidableEq V]
    (endMap : Γ.E → V) (pos : Γ.E → ℕ)
    (hinj : ∀ v (x y : {e : Γ.E // endMap e = v}), pos x.1 = pos y.1 → x = y)
    (z : Γ.E → ZMod 2) (hz : ∀ v, ∑ x : {e : Γ.E // endMap e = v}, z x.1 = 0)
    (a : ActiveEdge Γ z) : endMap (fiberPartnerFun endMap pos hinj z hz a).1 = endMap a.1 :=
  let v := endMap a.1
  let ord := localFiberOrder endMap pos hinj z hz v
  let m := Fintype.card {x : {e : Γ.E // endMap e = v} // z x.1 = 1} / 2
  (ord (adjSwap m (ord.symm ⟨⟨a.1, rfl⟩, a.2⟩))).1.2

private lemma fiberPartnerFun_invol {V : Type u} [DecidableEq V]
    (endMap : Γ.E → V) (pos : Γ.E → ℕ)
    (hinj : ∀ v (x y : {e : Γ.E // endMap e = v}), pos x.1 = pos y.1 → x = y)
    (z : Γ.E → ZMod 2) (hz : ∀ v, ∑ x : {e : Γ.E // endMap e = v}, z x.1 = 0)
    (a : ActiveEdge Γ z) :
    fiberPartnerFun endMap pos hinj z hz (fiberPartnerFun endMap pos hinj z hz a) = a := by
  let a' := fiberPartnerFun endMap pos hinj z hz a
  have hv : endMap a'.1 = endMap a.1 := fiberPartnerFun_end endMap pos hinj z hz a
  let v := endMap a.1
  let ord := localFiberOrder endMap pos hinj z hz v
  let m := Fintype.card {x : {e : Γ.E // endMap e = v} // z x.1 = 1} / 2
  have ha'_eq : (⟨⟨a'.1, hv⟩, a'.2⟩ : {x : {e : Γ.E // endMap e = v} // z x.1 = 1}) =
      ord (adjSwap m (ord.symm ⟨⟨a.1, rfl⟩, a.2⟩)) := rfl
  have hsymm : ∀ (v' : V) (hv' : endMap a'.1 = v'),
      fiberPartnerFun endMap pos hinj z hz a' =
      let ord' := localFiberOrder endMap pos hinj z hz v'
      let m' := Fintype.card {x : {e : Γ.E // endMap e = v'} // z x.1 = 1} / 2
      let y := ord' (adjSwap m' (ord'.symm ⟨⟨a'.1, hv'⟩, a'.2⟩))
      ⟨y.1.1, y.2⟩ := fun v' hv' ↦ by subst hv'; rfl
  rw [hsymm v hv]
  dsimp only
  rw [ha'_eq]
  dsimp only [ord, m]
  rw [Equiv.symm_apply_apply, ← Perm.mul_apply, adjSwap_sq, Perm.one_apply,
    Equiv.apply_symm_apply]

private noncomputable def fiberPartner {V : Type u} [DecidableEq V]
    (endMap : Γ.E → V) (pos : Γ.E → ℕ)
    (hinj : ∀ v (x y : {e : Γ.E // endMap e = v}), pos x.1 = pos y.1 → x = y)
    (z : Γ.E → ZMod 2) (hz : ∀ v, ∑ x : {e : Γ.E // endMap e = v}, z x.1 = 0) :
    Perm (ActiveEdge Γ z) :=
  ⟨fiberPartnerFun endMap pos hinj z hz, fiberPartnerFun endMap pos hinj z hz,
    fiberPartnerFun_invol endMap pos hinj z hz, fiberPartnerFun_invol endMap pos hinj z hz⟩

private lemma fiberPartner_sq {V : Type u} [DecidableEq V]
    (endMap : Γ.E → V) (pos : Γ.E → ℕ)
    (hinj : ∀ v (x y : {e : Γ.E // endMap e = v}), pos x.1 = pos y.1 → x = y)
    (z : Γ.E → ZMod 2) (hz : ∀ v, ∑ x : {e : Γ.E // endMap e = v}, z x.1 = 0) :
    fiberPartner endMap pos hinj z hz * fiberPartner endMap pos hinj z hz = 1 := by
  ext a : 1; exact fiberPartnerFun_invol endMap pos hinj z hz a

private noncomputable def fiberParity {V : Type u} [DecidableEq V]
    (endMap : Γ.E → V) (pos : Γ.E → ℕ)
    (hinj : ∀ v (x y : {e : Γ.E // endMap e = v}), pos x.1 = pos y.1 → x = y)
    (z : Γ.E → ZMod 2) (hz : ∀ v, ∑ x : {e : Γ.E // endMap e = v}, z x.1 = 0)
    (a : ActiveEdge Γ z) : ZMod 2 :=
  (((localFiberOrder endMap pos hinj z hz (endMap a.1)).symm ⟨⟨a.1, rfl⟩, a.2⟩).1 : ZMod 2)

private lemma fiberParity_partner {V : Type u} [DecidableEq V]
    (endMap : Γ.E → V) (pos : Γ.E → ℕ)
    (hinj : ∀ v (x y : {e : Γ.E // endMap e = v}), pos x.1 = pos y.1 → x = y)
    (z : Γ.E → ZMod 2) (hz : ∀ v, ∑ x : {e : Γ.E // endMap e = v}, z x.1 = 0)
    (a : ActiveEdge Γ z) :
    fiberParity endMap pos hinj z hz (fiberPartner endMap pos hinj z hz a) =
      fiberParity endMap pos hinj z hz a + 1 := by
  let a' := fiberPartner endMap pos hinj z hz a
  have hv : endMap a'.1 = endMap a.1 := fiberPartnerFun_end endMap pos hinj z hz a
  let v := endMap a.1
  let ord := localFiberOrder endMap pos hinj z hz v
  let m := Fintype.card {x : {e : Γ.E // endMap e = v} // z x.1 = 1} / 2
  have hrew : ∀ (v' : V) (hv' : endMap a'.1 = v'),
      fiberParity endMap pos hinj z hz a' =
      (((localFiberOrder endMap pos hinj z hz v').symm ⟨⟨a'.1, hv'⟩, a'.2⟩).1 : ZMod 2) :=
    fun v' hv' ↦ by subst hv'; rfl
  have ha'_eq : (⟨⟨a'.1, hv⟩, a'.2⟩ : {x : {e : Γ.E // endMap e = v} // z x.1 = 1}) =
      ord (adjSwap m (ord.symm ⟨⟨a.1, rfl⟩, a.2⟩)) := rfl
  rw [hrew v hv, ha'_eq, ord.symm_apply_apply]
  exact adjSwap_mod_two m _

/-- Intrinsic **loop-system chord-pairing quadratic form** `∑_L (1 + wind(L)) mod 2` on a mod-2
1-cycle `z ∈ CycleSubmodule Γ` induced by a ciliation `cil`, independent of vertex labelings. -/
noncomputable def edgeLoopQuadForm (Γ : BipartiteRibbonGraph.{u}) (cil : Ciliation Γ)
    (z : CycleSubmodule Γ) : ZMod 2 :=
  let bP := fiberPartner Γ.blackEnd (fun e ↦ (cil.blackPos e).val)
    (fun _ _ _ h ↦ blackPos_inj' h) z.1 (((mem_cycleSubmodule_iff Γ).mp z.2).1)
  let wP := fiberPartner Γ.whiteEnd (fun e ↦ (cil.whitePos e).val)
    (fun _ _ _ h ↦ whitePos_inj' h) z.1 (((mem_cycleSubmodule_iff Γ).mp z.2).2)
  have hb2 := fiberPartner_sq Γ.blackEnd (fun e ↦ (cil.blackPos e).val)
    (fun _ _ _ h ↦ blackPos_inj' h) z.1 (((mem_cycleSubmodule_iff Γ).mp z.2).1)
  have hw2 := fiberPartner_sq Γ.whiteEnd (fun e ↦ (cil.whitePos e).val)
    (fun _ _ _ h ↦ whitePos_inj' h) z.1 (((mem_cycleSubmodule_iff Γ).mp z.2).2)
  let bPar := fiberParity Γ.blackEnd (fun e ↦ (cil.blackPos e).val)
    (fun _ _ _ h ↦ blackPos_inj' h) z.1 (((mem_cycleSubmodule_iff Γ).mp z.2).1)
  let wPar := fiberParity Γ.whiteEnd (fun e ↦ (cil.whitePos e).val)
    (fun _ _ _ h ↦ whitePos_inj' h) z.1 (((mem_cycleSubmodule_iff Γ).mp z.2).2)
  have hbPar := fiberParity_partner Γ.blackEnd (fun e ↦ (cil.blackPos e).val)
    (fun _ _ _ h ↦ blackPos_inj' h) z.1 (((mem_cycleSubmodule_iff Γ).mp z.2).1)
  have hwPar := fiberParity_partner Γ.whiteEnd (fun e ↦ (cil.whitePos e).val)
    (fun _ _ _ h ↦ whitePos_inj' h) z.1 (((mem_cycleSubmodule_iff Γ).mp z.2).2)
  chordLoopQuad bP wP hb2 hw2 bPar wPar hbPar hwPar

private lemma chordLoopQuad_congr {α : Type*} [Fintype α]
    {bP₁ bP₂ wP₁ wP₂ : Perm α}
    (hb2₁ : bP₁ * bP₁ = 1) (hw2₁ : wP₁ * wP₁ = 1)
    (hb2₂ : bP₂ * bP₂ = 1) (hw2₂ : wP₂ * wP₂ = 1)
    {bPar₁ bPar₂ wPar₁ wPar₂ : α → ZMod 2}
    (hbPar₁ : ∀ x, bPar₁ (bP₁ x) = bPar₁ x + 1)
    (hwPar₁ : ∀ x, wPar₁ (wP₁ x) = wPar₁ x + 1)
    (hbPar₂ : ∀ x, bPar₂ (bP₂ x) = bPar₂ x + 1)
    (hwPar₂ : ∀ x, wPar₂ (wP₂ x) = wPar₂ x + 1)
    (hbP : bP₁ = bP₂) (hwP : wP₁ = wP₂) (hbPar : bPar₁ = bPar₂) (hwPar : wPar₁ = wPar₂) :
    chordLoopQuad bP₁ wP₁ hb2₁ hw2₁ bPar₁ wPar₁ hbPar₁ hwPar₁ =
      chordLoopQuad bP₂ wP₂ hb2₂ hw2₂ bPar₂ wPar₂ hbPar₂ hwPar₂ := by
  subst hbP hwP hbPar hwPar; rfl

private lemma fiberSort_eq {V : Type u} [DecidableEq V] {nV k : ℕ}
    (endMap : Γ.E → V) (vIdx : Fin nV ≃ V) (pos : Γ.E → ℕ)
    (hinj : ∀ v (x y : {e : Γ.E // endMap e = v}), pos x.1 = pos y.1 → x = y)
    (edgeOrd : Fin (Fintype.card Γ.E) ≃ Γ.E)
    (hEdgeOrd : ∀ e₁ e₂, edgeOrd.symm e₁ < edgeOrd.symm e₂ ↔
      vIdx.symm (endMap e₁) < vIdx.symm (endMap e₂) ∨
        (endMap e₁ = endMap e₂ ∧ pos e₁ < pos e₂))
    (z : Γ.E → ZMod 2) (hz : ∀ v, ∑ x : {e : Γ.E // endMap e = v}, z x.1 = 0)
    (hcardA : Fintype.card (ActiveEdge Γ z) = 2 * k) :
    let key : ActiveEdge Γ z → Fin (Fintype.card Γ.E) := fun a ↦ edgeOrd.symm a.1
    let ord : Fin (2 * k) ≃ ActiveEdge Γ z :=
      sortKeyEquiv' hcardA key (fun _ _ h ↦ Subtype.ext (edgeOrd.symm.injective h))
    ord.permCongr (adjSwap k) = fiberPartner endMap pos hinj z hz ∧
      (fun a ↦ ((ord.symm a).1 : ZMod 2)) = fiberParity endMap pos hinj z hz := by
  classical
  intro key ord
  let off : V → ℕ := fun v ↦
    (Finset.univ.filter fun y : ActiveEdge Γ z ↦ vIdx.symm (endMap y.1) < vIdx.symm v).card
  have hev_off : ∀ v, Even (off v) := fun v ↦ by
    have hfib : (Finset.univ.filter fun y : ActiveEdge Γ z ↦
          vIdx.symm (endMap y.1) < vIdx.symm v) =
        (Finset.Iio (vIdx.symm v)).biUnion fun j ↦
          Finset.univ.filter fun y : ActiveEdge Γ z ↦ endMap y.1 = vIdx j := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Iio]
      exact ⟨fun hy ↦ ⟨vIdx.symm (endMap y.1), hy, (vIdx.apply_symm_apply _).symm⟩,
        fun ⟨j, hj, hy⟩ ↦ by rwa [hy, vIdx.symm_apply_apply]⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Iio (vIdx.symm v) : Set (Fin nV))
        fun j ↦ Finset.univ.filter fun y : ActiveEdge Γ z ↦ endMap y.1 = vIdx j :=
      fun j₁ _ j₂ _ hne ↦ Finset.disjoint_filter.mpr fun y _ h1 h2 ↦
        hne (vIdx.injective (h1.symm.trans h2))
    have hsum : off v = ∑ j ∈ Finset.Iio (vIdx.symm v),
        Fintype.card {x : {e : Γ.E // endMap e = vIdx j} // z x.1 = 1} := by
      rw [show off v = (Finset.univ.filter fun y : ActiveEdge Γ z ↦
          vIdx.symm (endMap y.1) < vIdx.symm v).card from rfl, hfib, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun y hy ↦ ⟨y.1, (Finset.mem_filter.mp hy).2⟩)
        (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun p : {e : Γ.E // endMap e = vIdx j} ↦ p.1) h))
        (fun ⟨e, he⟩ hmem ↦ ⟨⟨e, (Finset.mem_filter.mp hmem).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
    rw [hsum]
    exact Finset.even_sum _ fun j _ ↦ even_card_active_of_sum_zero _ (hz (vIdx j))
  have hord_val : ∀ a : ActiveEdge Γ z,
      (ord.symm a).1 = off (endMap a.1) +
        ((localFiberOrder endMap pos hinj z hz (endMap a.1)).symm ⟨⟨a.1, rfl⟩, a.2⟩).1 := by
    intro a
    let v := endMap a.1
    have hsplit : (Finset.univ.filter fun y : ActiveEdge Γ z ↦ key y < key a).card =
        off v + (Finset.univ.filter fun y : ActiveEdge Γ z ↦
          endMap y.1 = v ∧ pos y.1 < pos a.1).card := by
      have hdisj : Disjoint
          (Finset.univ.filter fun y : ActiveEdge Γ z ↦ vIdx.symm (endMap y.1) < vIdx.symm v)
          (Finset.univ.filter fun y : ActiveEdge Γ z ↦ endMap y.1 = v ∧ pos y.1 < pos a.1) :=
        Finset.disjoint_filter.mpr fun y _ h1 ⟨h2, _⟩ ↦ by rw [h2] at h1; exact lt_irrefl _ h1
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, key, hEdgeOrd, v]
    have hloc : (Finset.univ.filter fun y : ActiveEdge Γ z ↦
          endMap y.1 = v ∧ pos y.1 < pos a.1).card =
        ((localFiberOrder endMap pos hinj z hz v).symm ⟨⟨a.1, rfl⟩, a.2⟩).1 := by
      rw [localFiberOrder_symm_val]
      refine Finset.card_bij (fun y hy ↦ ⟨⟨y.1, (Finset.mem_filter.mp hy).2.1⟩, y.2⟩)
        (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg
          (fun p : {x : {e : Γ.E // endMap e = v} // z x.1 = 1} ↦ p.1.1) h))
        (fun ⟨⟨e, he⟩, hze⟩ hp ↦ ⟨⟨e, hze⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
    have hord_eq : (ord.symm a).1 =
        (Finset.univ.filter fun y : ActiveEdge Γ z ↦ key y < key a).card :=
      sortKeyEquiv'_symm_val hcardA key (fun _ _ h ↦ Subtype.ext (edgeOrd.symm.injective h)) a
    rw [hord_eq, hsplit, hloc]
  refine ⟨?_, ?_⟩
  · ext a : 1
    let a' := fiberPartner endMap pos hinj z hz a
    have hv : endMap a'.1 = endMap a.1 := fiberPartnerFun_end endMap pos hinj z hz a
    let v := endMap a.1
    let loc := localFiberOrder endMap pos hinj z hz v
    let m := Fintype.card {x : {e : Γ.E // endMap e = v} // z x.1 = 1} / 2
    let ra := loc.symm ⟨⟨a.1, rfl⟩, a.2⟩
    let ra' := adjSwap m ra
    have hloc_a' : ((localFiberOrder endMap pos hinj z hz (endMap a'.1)).symm
        ⟨⟨a'.1, rfl⟩, a'.2⟩).1 = ra'.1 := by
      have hrew : ∀ (v₁ v₂ : V) (hv₁ : endMap a'.1 = v₁) (hv₂ : endMap a'.1 = v₂),
          ((localFiberOrder endMap pos hinj z hz v₁).symm ⟨⟨a'.1, hv₁⟩, a'.2⟩).1 =
          ((localFiberOrder endMap pos hinj z hz v₂).symm ⟨⟨a'.1, hv₂⟩, a'.2⟩).1 := by
        rintro v₁ v₂ rfl rfl; rfl
      have ha'_eq : (⟨⟨a'.1, hv⟩, a'.2⟩ : {x : {e : Γ.E // endMap e = v} // z x.1 = 1}) =
          loc ra' := rfl
      rw [hrew (endMap a'.1) v rfl hv, ha'_eq, loc.symm_apply_apply]
    obtain ⟨q, hq⟩ := hev_off v
    have h1 := hord_val a
    have h2 := hord_val a'
    have hra_eq : ((localFiberOrder endMap pos hinj z hz (endMap a.1)).symm
        ⟨⟨a.1, rfl⟩, a.2⟩).1 = ra.1 := rfl
    rw [hra_eq, hq, ← two_mul] at h1
    rw [hloc_a'] at h2
    rw [hv, hq, ← two_mul] at h2
    have hadj : (ord.symm a').1 = (adjSwap k (ord.symm a)).1 := by
      rw [adjSwap_apply, h1, h2]
      have hmod : (2 * q + ra.1) % 2 = ra.1 % 2 := by omega
      have hra' : ra'.1 = if ra.1 % 2 = 0 then ra.1 + 1 else ra.1 - 1 := adjSwap_apply m ra
      rw [hmod, hra']
      by_cases hpar : ra.1 % 2 = 0
      · simp [hpar, Nat.add_assoc]
      · have hpos : 1 ≤ ra.1 := Nat.pos_of_ne_zero fun h0 ↦ hpar (by simp [h0])
        simp only [hpar, ↓reduceIte]
        exact (Nat.add_sub_assoc hpos (2 * q)).symm
    exact ord.symm.injective (by
      change ord.symm (ord (adjSwap k (ord.symm a))) = ord.symm a'
      rw [ord.symm_apply_apply]
      exact (Fin.ext hadj).symm)
  · ext a
    obtain ⟨q, hq⟩ := hev_off (endMap a.1)
    rw [hord_val a, hq, ← two_mul]; push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2, fiberParity]

/-- `edgeLoopQuadForm` equals `orderedInversionForm` for any vertex enumerations `bIdx, wIdx`. -/
theorem edgeLoopQuadForm_eq_orderedInversionForm (Γ : BipartiteRibbonGraph.{u}) (cil : Ciliation Γ)
    {nB nW : ℕ} (bIdx : Fin nB ≃ Γ.B) (wIdx : Fin nW ≃ Γ.W) (z : CycleSubmodule Γ) :
    edgeLoopQuadForm Γ cil z = orderedInversionForm cil bIdx wIdx z.1 := by
  classical
  let k : ℕ := ∑ b : Γ.B, Fintype.card {x : IncidentBlack Γ b // z.1 x.1 = 1} / 2
  have hcardA : Fintype.card (ActiveEdge Γ z.1) = 2 * k := by
    have hfib : (∑ b : Γ.B, Fintype.card {x : IncidentBlack Γ b // z.1 x.1 = 1}) =
        Fintype.card (ActiveEdge Γ z.1) := by
      have heq : ActiveEdge Γ z.1 ≃ (b : Γ.B) × {x : IncidentBlack Γ b // z.1 x.1 = 1} :=
        { toFun := fun a ↦ ⟨Γ.blackEnd a.1, ⟨⟨a.1, rfl⟩, a.2⟩⟩
          invFun := fun p ↦ ⟨p.2.1.1, p.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨b, ⟨⟨e, hb⟩, he⟩⟩ ↦ by subst hb; rfl }
      rw [Fintype.card_congr heq, Fintype.card_sigma]
    have htwo : ∀ b : Γ.B,
        Fintype.card {x : IncidentBlack Γ b // z.1 x.1 = 1} =
          2 * (Fintype.card {x : IncidentBlack Γ b // z.1 x.1 = 1} / 2) := fun b ↦ by
      have hev := even_card_active_of_sum_zero (fun x : IncidentBlack Γ b ↦ z.1 x.1)
        (((mem_cycleSubmodule_iff Γ).mp z.2).1 b)
      obtain ⟨m, hm⟩ := hev; omega
    calc
      Fintype.card (ActiveEdge Γ z.1) =
          ∑ b : Γ.B, Fintype.card {x : IncidentBlack Γ b // z.1 x.1 = 1} := hfib.symm
      _ = ∑ b : Γ.B, 2 * (Fintype.card {x : IncidentBlack Γ b // z.1 x.1 = 1} / 2) :=
        Finset.sum_congr rfl fun b _ ↦ htwo b
      _ = 2 * k := (Finset.mul_sum _ _ _).symm
  let bKey : ActiveEdge Γ z.1 → Fin (Fintype.card Γ.E) := fun a ↦ (blackEdgeOrder cil bIdx).symm a.1
  let wKey : ActiveEdge Γ z.1 → Fin (Fintype.card Γ.E) := fun a ↦ (whiteEdgeOrder cil wIdx).symm a.1
  have hbKey_inj : Function.Injective bKey :=
    fun _ _ h ↦ Subtype.ext ((blackEdgeOrder cil bIdx).symm.injective h)
  have hwKey_inj : Function.Injective wKey :=
    fun _ _ h ↦ Subtype.ext ((whiteEdgeOrder cil wIdx).symm.injective h)
  let ordB : Fin (2 * k) ≃ ActiveEdge Γ z.1 := sortKeyEquiv' hcardA bKey hbKey_inj
  let ordW : Fin (2 * k) ≃ ActiveEdge Γ z.1 := sortKeyEquiv' hcardA wKey hwKey_inj
  have ⟨hbP, hbPar⟩ := fiberSort_eq Γ.blackEnd bIdx (fun e ↦ (cil.blackPos e).val)
    (fun _ _ _ h ↦ blackPos_inj' h) (blackEdgeOrder cil bIdx)
    (blackEdgeOrder_symm_lt_iff cil bIdx) z.1 (((mem_cycleSubmodule_iff Γ).mp z.2).1) hcardA
  have ⟨hwP, hwPar⟩ := fiberSort_eq Γ.whiteEnd wIdx (fun e ↦ (cil.whitePos e).val)
    (fun _ _ _ h ↦ whitePos_inj' h) (whiteEdgeOrder cil wIdx)
    (whiteEdgeOrder_symm_lt_iff cil wIdx) z.1 (((mem_cycleSubmodule_iff Γ).mp z.2).2) hcardA
  have hcongr : edgeLoopQuadForm Γ cil z = permLoopQuad ordB ordW := by
    rw [edgeLoopQuadForm, permLoopQuad_def]
    exact chordLoopQuad_congr _ _ _ _ _ _ _ _ hbP.symm hwP.symm hbPar.symm hwPar.symm
  rw [hcongr, permLoopQuad_eq_permSignZ2, permSignZ2_eq_card_inversions, orderedInversionForm_def]
  have hbij : (Finset.univ.filter fun p : Fin (2 * k) × Fin (2 * k) ↦
      p.1 < p.2 ∧ (ordB.trans ordW.symm) p.2 < (ordB.trans ordW.symm) p.1).card =
      (Finset.univ.filter fun p : ActiveEdge Γ z.1 × ActiveEdge Γ z.1 ↦
        bKey p.1 < bKey p.2 ∧ wKey p.2 < wKey p.1).card := by
    refine Finset.card_bij (fun p _ ↦ (ordB p.1, ordB p.2)) ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      obtain ⟨hij, hinv⟩ := (Finset.mem_filter.mp hp).2
      change ordW.symm (ordB j) < ordW.symm (ordB i) at hinv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · refine (sortKeyEquiv'_symm_lt_iff hcardA bKey hbKey_inj (ordB i) (ordB j)).mp ?_
        dsimp only [ordB]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hij
      · exact (sortKeyEquiv'_symm_lt_iff hcardA wKey hwKey_inj (ordB j) (ordB i)).mp hinv
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      injection h with h1 h2
      exact Prod.ext (ordB.injective h1) (ordB.injective h2)
    · rintro ⟨a₁, a₂⟩ hp
      obtain ⟨hb, hw⟩ := (Finset.mem_filter.mp hp).2
      refine ⟨(ordB.symm a₁, ordB.symm a₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        Prod.ext (ordB.apply_symm_apply a₁) (ordB.apply_symm_apply a₂)⟩
      · exact (sortKeyEquiv'_symm_lt_iff hcardA bKey hbKey_inj a₁ a₂).mpr hb
      · change ordW.symm (ordB (ordB.symm a₂)) < ordW.symm (ordB (ordB.symm a₁))
        rw [ordB.apply_symm_apply, ordB.apply_symm_apply]
        exact (sortKeyEquiv'_symm_lt_iff hcardA wKey hwKey_inj a₂ a₁).mpr hw
  rw [hbij, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter,
    Fintype.sum_prod_type]
  have hsub : ∀ f : Γ.E → ZMod 2,
      (∑ a : ActiveEdge Γ z.1, f a.1) = ∑ e : Γ.E, z.1 e * f e := fun f ↦ by
    rw [sum_subtype_eq_sum_ite (fun e : Γ.E ↦ z.1 e = 1) f]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases zmod2_eq_zero_or_one' (z.1 e) with h | h <;> simp [h]
  let P : Γ.E → Γ.E → ZMod 2 := fun e₁ e₂ ↦
    if (blackEdgeOrder cil bIdx).symm e₁ < (blackEdgeOrder cil bIdx).symm e₂ ∧
        (whiteEdgeOrder cil wIdx).symm e₂ < (whiteEdgeOrder cil wIdx).symm e₁
    then 1 else 0
  change (∑ a₁ : ActiveEdge Γ z.1, ∑ a₂ : ActiveEdge Γ z.1, P a₁.1 a₂.1) = _
  simp_rw [fun a₁ : ActiveEdge Γ z.1 ↦ hsub (fun e₂ ↦ P a₁.1 e₂)]
  rw [hsub (fun e₁ ↦ ∑ e₂ : Γ.E, z.1 e₂ * P e₁ e₂)]
  refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
  dsimp only [P]
  split_ifs <;> simp

end LoopSystemForm

/-! ### 3. Canonical Quadratic Form `invQuadForm` API -/

section InvQuadForm

/-- Canonical loop-system / inversion quadratic form `q_{cil}(z) ∈ ZMod 2` on `CycleSubmodule Γ`. -/
noncomputable def invQuadForm {Γ : BipartiteRibbonGraph.{u}} (cil : Ciliation Γ)
    (z : CycleSubmodule Γ) : ZMod 2 :=
  edgeLoopQuadForm Γ cil z

theorem invQuadForm_eq_edgeLoopQuadForm {Γ : BipartiteRibbonGraph.{u}} (cil : Ciliation Γ)
    (z : CycleSubmodule Γ) : invQuadForm cil z = edgeLoopQuadForm Γ cil z := by rfl

theorem invQuadForm_eq_orderedInversionForm {Γ : BipartiteRibbonGraph.{u}} (cil : Ciliation Γ)
    {nB nW : ℕ} (bIdx : Fin nB ≃ Γ.B) (wIdx : Fin nW ≃ Γ.W) (z : CycleSubmodule Γ) :
    invQuadForm cil z = orderedInversionForm cil bIdx wIdx z.1 :=
  edgeLoopQuadForm_eq_orderedInversionForm Γ cil bIdx wIdx z

/-- Quadratic refinement law `invQuadForm cil (u + v) = invQuadForm cil u + invQuadForm cil v +
cycleIntersectionForm Γ u v`. -/
theorem invQuadForm_add {Γ : BipartiteRibbonGraph.{u}} (cil : Ciliation Γ)
    (u v : CycleSubmodule Γ) :
    invQuadForm cil (u + v) =
      invQuadForm cil u + invQuadForm cil v + cycleIntersectionForm Γ u v := by
  classical
  let bIdx := (Fintype.equivFin Γ.B).symm
  let wIdx := (Fintype.equivFin Γ.W).symm
  rw [invQuadForm_eq_orderedInversionForm cil bIdx wIdx,
    invQuadForm_eq_orderedInversionForm cil bIdx wIdx,
    invQuadForm_eq_orderedInversionForm cil bIdx wIdx]
  exact orderedInversionForm_add_cycle cil bIdx wIdx u v

/-- Clicking a black ciliation shifts `invQuadForm` by the value of `z` at the clicked edge. -/
theorem invQuadForm_clickBlack {Γ : BipartiteRibbonGraph.{u}} (cil : Ciliation Γ)
    (b₀ : Γ.B) (z : CycleSubmodule Γ) :
    invQuadForm (cil.clickBlack b₀) z = invQuadForm cil z + z.1 (cil.firstBlack b₀).1 := by
  classical
  let bIdx := (Fintype.equivFin Γ.B).symm
  let wIdx := (Fintype.equivFin Γ.W).symm
  rw [invQuadForm_eq_orderedInversionForm (cil.clickBlack b₀) bIdx wIdx,
    invQuadForm_eq_orderedInversionForm cil bIdx wIdx]
  exact orderedInversionForm_clickBlack cil bIdx wIdx b₀ z

/-- Clicking a white ciliation shifts `invQuadForm` by the value of `z` at the clicked edge. -/
theorem invQuadForm_clickWhite {Γ : BipartiteRibbonGraph.{u}} (cil : Ciliation Γ)
    (w₀ : Γ.W) (z : CycleSubmodule Γ) :
    invQuadForm (cil.clickWhite w₀) z = invQuadForm cil z + z.1 (cil.firstWhite w₀).1 := by
  classical
  let bIdx := (Fintype.equivFin Γ.B).symm
  let wIdx := (Fintype.equivFin Γ.W).symm
  rw [invQuadForm_eq_orderedInversionForm (cil.clickWhite w₀) bIdx wIdx,
    invQuadForm_eq_orderedInversionForm cil bIdx wIdx]
  exact orderedInversionForm_clickWhite cil bIdx wIdx w₀ z

/-- On the symmetric difference of any dimer cover `M` and reference cover `R`, `invQuadForm`
under `R.ciliation` equals `permSignZ2 (M.matchingPerm bIdx wIdx) + permSignZ2
(R.matchingPerm bIdx wIdx)`. -/
theorem invQuadForm_dimer_diff {Γ : BipartiteRibbonGraph.{u}} {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (M R : DimerCover Γ) :
    invQuadForm R.ciliation ⟨dimerChain M + dimerChain R, dimerChain_add_mem_cycleSubmodule M R⟩ =
      permSignZ2 (M.matchingPerm bIdx wIdx) + permSignZ2 (R.matchingPerm bIdx wIdx) := by
  rw [invQuadForm_eq_orderedInversionForm R.ciliation bIdx wIdx]
  exact orderedInversionForm_add_dimer bIdx wIdx M R

end InvQuadForm

end Papers.arxiv_2408_12066
end
