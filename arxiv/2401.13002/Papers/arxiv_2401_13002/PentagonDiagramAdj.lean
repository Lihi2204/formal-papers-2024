module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Todd, "Theorem Discovery Amongst
   Cyclic Polygons", arXiv:2401.13002, https://arxiv.org/abs/2401.13002, DOI:
   https://doi.org/10.4204/EPTCS.398.18. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13002.HexagonDiagrams

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cyclic Pentagon Diagrams: Classification and Adjacent-Merged Orbits (40)

This module sets up the cyclic pentagon angle-pairing diagrams from Section 5 (`main.tex:465`)
of Philip Todd, *Theorem Discovery Amongst Cyclic Polygons* (`arXiv:2401.13002`), classifies
non-degenerate merges of two hexagon vertices into adjacent (tangent/center loop) versus opposite
(two-triangle) cases, and proves that the adjacent-merged case yields exactly **40** $D_5$-orbits.

## Main definitions

* `Papers.arxiv_2401_13002.pentDiagram`, `Papers.arxiv_2401_13002.IsValidPentagonMap`,
  `Papers.arxiv_2401_13002.PentagonDiagram`: angle-pair diagrams arising from merging one pair
  of vertices of a cyclic hexagon into 5 circle points with 6 distinct lines.
* `Papers.arxiv_2401_13002.hasTangentLoop`, `Papers.arxiv_2401_13002.AdjPentagonDiagram`,
  `Papers.arxiv_2401_13002.OppPentagonDiagram`: partition of pentagon diagrams into adjacent
  (tangent/center) and opposite (two-triangle) merges.

## Main results

* `Papers.arxiv_2401_13002.validPentagonMap_cases`: any valid vertex merge identifies either
  two adjacent vertices or two opposite vertices of the hexagon.
* `Papers.arxiv_2401_13002.card_adjPentagonDiagram_orbits`: exact count of `40` distinct
  adjacent-merged pentagon diagrams modulo $D_5$.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2401_13002

/-! ### Private `ZMod` and Burnside-counting helpers -/

private lemma zmod5_cases (x : ZMod 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private lemma zmod6_cases' (x : ZMod (2 * 3)) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private lemma sym2_map_mk' {α β : Type*} (f : α → β) (a b : α) :
    Sym2.map f s(a, b) = s(f a, f b) := rfl

private noncomputable def orbitQuotientEquivOfFiber' {G H X Y : Type*} [Group G] [Group H]
    [MulAction G Y] [MulAction (G × H) X] (f : X → Y) (hsurj : Function.Surjective f)
    (heqv : ∀ (g : G) (h : H) (x : X), f ((g, h) • x) = g • f x)
    (hfiber : ∀ x₁ x₂ : X, f x₁ = f x₂ → ∃ h : H, ((1 : G), h) • x₁ = x₂) :
    MulAction.orbitRel.Quotient G Y ≃ MulAction.orbitRel.Quotient (G × H) X where
  toFun := Quotient.lift
    (fun y => Quotient.mk (MulAction.orbitRel (G × H) X) (hsurj y).choose)
    (by
      intro y₁ y₂ hrel
      rcases hrel with ⟨g, hg⟩
      dsimp only at hg
      have hf1 : f (hsurj y₁).choose = y₁ := (hsurj y₁).choose_spec
      have hf2 : f (hsurj y₂).choose = y₂ := (hsurj y₂).choose_spec
      have heq : f ((g, (1 : H)) • (hsurj y₂).choose) = f (hsurj y₁).choose := by
        rw [heqv, hf2, hg, hf1]
      rcases hfiber _ _ heq with ⟨h, hh⟩
      apply Quotient.sound
      refine ⟨(g, h), ?_⟩
      change (g, h) • (hsurj y₂).choose = (hsurj y₁).choose
      have hmul : ((1 : G), h) * (g, (1 : H)) = (g, h) := by ext <;> simp
      rw [← hmul, mul_smul]
      exact hh)
  invFun := Quotient.lift
    (fun x => Quotient.mk (MulAction.orbitRel G Y) (f x))
    (by
      intro x₁ x₂ hrel
      rcases hrel with ⟨⟨g, h⟩, hgh⟩
      dsimp only at hgh
      apply Quotient.sound
      refine ⟨g, ?_⟩
      change g • f x₂ = f x₁
      rw [← heqv g h x₂, hgh])
  left_inv q := Quotient.inductionOn q fun y => by
    change Quotient.mk (MulAction.orbitRel G Y) (f (hsurj y).choose) = _
    rw [(hsurj y).choose_spec]
  right_inv q := Quotient.inductionOn q fun x => by
    change Quotient.mk (MulAction.orbitRel (G × H) X) (hsurj (f x)).choose = _
    rcases hfiber x (hsurj (f x)).choose (hsurj (f x)).choose_spec.symm with ⟨h, hh⟩
    apply Quotient.sound
    exact ⟨((1 : G), h), hh⟩

private lemma conj_perm_card_eq' {α : Type*} [Fintype α] [DecidableEq α]
    (g₁ g₂ h₁ h₂ : Equiv.Perm α) (τg τh : Equiv.Perm α)
    (hg : τg * g₁ * τg⁻¹ = g₂) (hh : τh * h₁ * τh⁻¹ = h₂) :
    Fintype.card { σ : Equiv.Perm α // g₁ * σ = σ * h₁ } =
      Fintype.card { σ : Equiv.Perm α // g₂ * σ = σ * h₂ } := by
  have he : Nonempty ({ σ : Equiv.Perm α // g₁ * σ = σ * h₁ } ≃
      { σ : Equiv.Perm α // g₂ * σ = σ * h₂ }) := ⟨
    { toFun := fun ⟨σ, hσ⟩ => ⟨τg * σ * τh⁻¹, by
        rw [← hg, ← hh]
        have h1 : τg * g₁ * τg⁻¹ * (τg * σ * τh⁻¹) = τg * (g₁ * σ) * τh⁻¹ := by group
        have h2 : τg * σ * τh⁻¹ * (τh * h₁ * τh⁻¹) = τg * (σ * h₁) * τh⁻¹ := by group
        rw [h1, h2, hσ]⟩
      invFun := fun ⟨σ, hσ⟩ => ⟨τg⁻¹ * σ * τh, by
        have hg' : g₁ = τg⁻¹ * g₂ * τg := by rw [← hg]; group
        have hh' : h₁ = τh⁻¹ * h₂ * τh := by rw [← hh]; group
        rw [hg', hh']
        have h1 : τg⁻¹ * g₂ * τg * (τg⁻¹ * σ * τh) = τg⁻¹ * (g₂ * σ) * τh := by group
        have h2 : τg⁻¹ * σ * τh * (τh⁻¹ * h₂ * τh) = τg⁻¹ * (σ * h₂) * τh := by group
        rw [h1, h2, hσ]⟩
      left_inv := fun ⟨σ, _⟩ => Subtype.ext (by group)
      right_inv := fun ⟨σ, _⟩ => Subtype.ext (by group) }⟩
  rcases he with ⟨e⟩
  exact Fintype.card_congr e

private lemma perm_conj_empty_of_fix_card_ne' {α : Type*} [Fintype α] [DecidableEq α]
    (g h : Equiv.Perm α)
    (hne : Fintype.card { x : α // g x = x } ≠ Fintype.card { x : α // h x = x }) :
    Fintype.card { σ : Equiv.Perm α // g * σ = σ * h } = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨σ, hσ⟩ => hne ?_⟩
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ => ⟨σ.symm x, by
        apply σ.injective
        have h1 : g (σ (σ.symm x)) = σ (h (σ.symm x)) := by
          have := Equiv.congr_fun hσ (σ.symm x)
          simpa [Equiv.Perm.mul_apply] using this
        rw [Equiv.apply_symm_apply] at h1
        exact h1.symm.trans (hx.trans (Equiv.apply_symm_apply σ x).symm)⟩
      invFun := fun ⟨y, hy⟩ => ⟨σ y, by
        have h1 : g (σ y) = σ (h y) := by
          have := Equiv.congr_fun hσ y
          simpa [Equiv.Perm.mul_apply] using this
        rw [h1, hy]⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (Equiv.apply_symm_apply σ x)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (Equiv.symm_apply_apply σ y) }

private lemma card_centralizer_one' {α : Type*} [Fintype α] [DecidableEq α] :
    Fintype.card { σ : Equiv.Perm α // (1 : Equiv.Perm α) * σ = σ * 1 } =
      Nat.factorial (Fintype.card α) := by
  have he : Nonempty ({ σ : Equiv.Perm α // (1 : Equiv.Perm α) * σ = σ * 1 } ≃ Equiv.Perm α) := ⟨
    { toFun := Subtype.val
      invFun := fun σ => ⟨σ, by simp⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }⟩
  rcases he with ⟨e⟩
  rw [Fintype.card_congr e, Fintype.card_perm]

private def sr0ZMod5Fun (bp s1 s2 : Bool) (x : ZMod 5) : ZMod 5 :=
  let v1 : ZMod 5 := if bp then (if s1 then 1 else 4) else (if s1 then 2 else 3)
  let v2 : ZMod 5 := if bp then (if s2 then 2 else 3) else (if s2 then 1 else 4)
  match x.val with
  | 0 => 0 | 1 => v1 | 2 => v2 | 3 => -v2 | _ => -v1

private def sr0ZMod5Inv (bp s1 s2 : Bool) (y : ZMod 5) : ZMod 5 :=
  match y.val with
  | 0 => 0
  | 1 => if bp then (if s1 then 1 else 4) else (if s2 then 2 else 3)
  | 4 => if bp then (if s1 then 4 else 1) else (if s2 then 3 else 2)
  | 2 => if bp then (if s2 then 2 else 3) else (if s1 then 1 else 4)
  | _ => if bp then (if s2 then 3 else 2) else (if s1 then 4 else 1)

private lemma sr0ZMod5_left_inv (bp s1 s2 : Bool) (x : ZMod 5) :
    sr0ZMod5Inv bp s1 s2 (sr0ZMod5Fun bp s1 s2 x) = x := by
  revert bp s1 s2 x; decide

private lemma sr0ZMod5_right_inv (bp s1 s2 : Bool) (y : ZMod 5) :
    sr0ZMod5Fun bp s1 s2 (sr0ZMod5Inv bp s1 s2 y) = y := by
  revert bp s1 s2 y; decide

private lemma sr0ZMod5_comm (bp s1 s2 : Bool) (x : ZMod 5) :
    0 - sr0ZMod5Fun bp s1 s2 x = sr0ZMod5Fun bp s1 s2 (0 - x) := by
  revert bp s1 s2 x; decide

/-! ### Centralizer, fixed-point, and conjugacy lemmas on `ZMod 5` -/

/-- The centralizer of the reflection `sr 0` inside `Equiv.Perm (ZMod 5)` has size `8`. -/
theorem card_centralizer_sr0_zmod5 :
    Fintype.card { σ : Equiv.Perm (ZMod 5) //
      dihedralZModHom 5 (DihedralGroup.sr 0) * σ =
        σ * dihedralZModHom 5 (DihedralGroup.sr 0) } = 8 := by
  have he : Nonempty ({ σ : Equiv.Perm (ZMod 5) //
      dihedralZModHom 5 (DihedralGroup.sr 0) * σ =
        σ * dihedralZModHom 5 (DihedralGroup.sr 0) } ≃ Bool × Bool × Bool) := ⟨
    { toFun := fun ⟨σ, _⟩ =>
        (decide (σ 1 = 1 ∨ σ 1 = 4),
         decide (σ 1 = 1 ∨ σ 1 = 2),
         decide (σ 2 = 2 ∨ σ 2 = 1))
      invFun := fun ⟨bp, s1, s2⟩ =>
        ⟨⟨sr0ZMod5Fun bp s1 s2, sr0ZMod5Inv bp s1 s2,
          sr0ZMod5_left_inv bp s1 s2, sr0ZMod5_right_inv bp s1 s2⟩,
         by
           ext x
           change dihedralZModHom 5 (DihedralGroup.sr 0) (sr0ZMod5Fun bp s1 s2 x) =
             sr0ZMod5Fun bp s1 s2 (dihedralZModHom 5 (DihedralGroup.sr 0) x)
           rw [dihedralZModHom_sr, dihedralZModHom_sr]
           exact sr0ZMod5_comm bp s1 s2 x⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        have hneg : ∀ x : ZMod 5, σ (-x) = -σ x := fun x => by
          have h := (Equiv.congr_fun hσ x).symm
          change σ (dihedralZModHom 5 (DihedralGroup.sr 0) x) =
            dihedralZModHom 5 (DihedralGroup.sr 0) (σ x) at h
          rw [dihedralZModHom_sr, dihedralZModHom_sr, zero_sub, zero_sub] at h
          exact h
        have h0 : σ 0 = 0 := by
          have h := hneg 0; rw [neg_zero] at h
          rcases zmod5_cases (σ 0) with hy | hy | hy | hy | hy
          · exact hy
          · exfalso; rw [hy] at h; exact (by decide : (1 : ZMod 5) ≠ -1) h
          · exfalso; rw [hy] at h; exact (by decide : (2 : ZMod 5) ≠ -2) h
          · exfalso; rw [hy] at h; exact (by decide : (3 : ZMod 5) ≠ -3) h
          · exfalso; rw [hy] at h; exact (by decide : (4 : ZMod 5) ≠ -4) h
        have hne0 : ∀ k : ZMod 5, k ≠ 0 → σ k = 1 ∨ σ k = 4 ∨ σ k = 2 ∨ σ k = 3 := by
          intro k hk
          have hne : σ k ≠ 0 := fun h => hk (σ.injective (h.trans h0.symm))
          rcases zmod5_cases (σ k) with hy | hy | hy | hy | hy
          · exact (hne hy).elim
          · exact Or.inl hy
          · exact Or.inr (Or.inr (Or.inl hy))
          · exact Or.inr (Or.inr (Or.inr hy))
          · exact Or.inr (Or.inl hy)
        have h1_cases := hne0 1 (by decide)
        have h2_cases := hne0 2 (by decide)
        have h12_ne : σ 1 ≠ σ 2 := fun h => (by decide : (1 : ZMod 5) ≠ 2) (σ.injective h)
        have h12_nneg : σ 1 ≠ -σ 2 := fun h => by
          rw [← hneg] at h
          exact (by decide : (1 : ZMod 5) ≠ -2) (σ.injective h)
        have h3 : σ 3 = -σ 2 := by change σ (-2) = -σ 2; exact hneg 2
        have h4 : σ 4 = -σ 1 := by change σ (-1) = -σ 1; exact hneg 1
        apply Subtype.ext
        ext x
        rcases h1_cases with h1 | h1 | h1 | h1 <;>
          rcases h2_cases with h2 | h2 | h2 | h2 <;>
          first
          | (exfalso; rw [h1, h2] at h12_ne; exact h12_ne rfl)
          | (exfalso; rw [h1, h2] at h12_nneg; exact h12_nneg rfl)
          | (rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl <;>
              (simp only [Equiv.coe_fn_mk, h0, h1, h2, h3, h4]; decide))
      right_inv := fun ⟨bp, s1, s2⟩ => by cases bp <;> cases s1 <;> cases s2 <;> decide }⟩
  rcases he with ⟨e⟩
  rw [Fintype.card_congr e]
  decide

/-- Number of fixed points of `dihedralZModHom 5 g` on `ZMod 5`: `5` for the identity, `0` for
non-trivial rotations, and `1` for reflections. -/
theorem card_fix_dihedralZModHom_5 (g : DihedralGroup 5) :
    Fintype.card { x : ZMod 5 // dihedralZModHom 5 g x = x } =
      match g with
      | DihedralGroup.r a => if a.val = 0 then 5 else 0
      | DihedralGroup.sr _ => 1 := by
  cases g with
  | r a =>
    rcases zmod5_cases a with rfl | rfl | rfl | rfl | rfl
    · have he : Nonempty ({ x : ZMod 5 // dihedralZModHom 5 (DihedralGroup.r 0) x = x } ≃
          ZMod 5) := ⟨
        { toFun := Subtype.val
          invFun := fun x => ⟨x, by rw [dihedralZModHom_r]; simp⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }⟩
      rcases he with ⟨e⟩
      rw [Fintype.card_congr e, ZMod.card]; rfl
    · change Fintype.card { x : ZMod 5 // dihedralZModHom 5 (DihedralGroup.r 1) x = x } = 0
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨x, hx⟩ => ?_⟩
      rw [dihedralZModHom_r] at hx
      rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl <;> exact (by decide : _ ≠ _) hx
    · change Fintype.card { x : ZMod 5 // dihedralZModHom 5 (DihedralGroup.r 2) x = x } = 0
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨x, hx⟩ => ?_⟩
      rw [dihedralZModHom_r] at hx
      rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl <;> exact (by decide : _ ≠ _) hx
    · change Fintype.card { x : ZMod 5 // dihedralZModHom 5 (DihedralGroup.r 3) x = x } = 0
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨x, hx⟩ => ?_⟩
      rw [dihedralZModHom_r] at hx
      rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl <;> exact (by decide : _ ≠ _) hx
    · change Fintype.card { x : ZMod 5 // dihedralZModHom 5 (DihedralGroup.r 4) x = x } = 0
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨x, hx⟩ => ?_⟩
      rw [dihedralZModHom_r] at hx
      rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl <;> exact (by decide : _ ≠ _) hx
  | sr a =>
    have he : Nonempty ({ x : ZMod 5 // dihedralZModHom 5 (DihedralGroup.sr a) x = x } ≃ Unit) := ⟨
      { toFun := fun _ => ()
        invFun := fun _ => ⟨3 * a, by
          rw [dihedralZModHom_sr]
          rcases zmod5_cases a with rfl | rfl | rfl | rfl | rfl <;> rfl⟩
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          rw [dihedralZModHom_sr] at hx
          rcases zmod5_cases a with rfl | rfl | rfl | rfl | rfl <;>
            rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl <;>
            first | rfl | exact ((by decide : _ ≠ _) hx).elim
        right_inv := fun _ => rfl }⟩
    rcases he with ⟨e⟩
    rw [Fintype.card_congr e, Fintype.card_unit]

/-- All five reflections in `DihedralGroup 5` are conjugate to `sr 0` in `Equiv.Perm (ZMod 5)`. -/
theorem conj_sr0_zmod5 (k : ZMod 5) :
    ∃ τ : Equiv.Perm (ZMod 5),
      τ * dihedralZModHom 5 (DihedralGroup.sr 0) * τ⁻¹ =
        dihedralZModHom 5 (DihedralGroup.sr k) := by
  refine ⟨dihedralZModHom 5 (DihedralGroup.r (2 * k)), ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  change DihedralGroup.r (2 * k) * DihedralGroup.sr 0 * DihedralGroup.r (-(2 * k)) =
    DihedralGroup.sr k
  simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
  congr 1
  rcases zmod5_cases k with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Explicit expansion of a `Nat`-valued sum over `DihedralGroup 5`. -/
theorem sum_dihedral5 (f : DihedralGroup 5 → ℕ) :
    ∑ g : DihedralGroup 5, f g =
      f (DihedralGroup.r 0) + f (DihedralGroup.r 1) + f (DihedralGroup.r 2) +
      f (DihedralGroup.r 3) + f (DihedralGroup.r 4) + f (DihedralGroup.sr 0) +
      f (DihedralGroup.sr 1) + f (DihedralGroup.sr 2) + f (DihedralGroup.sr 3) +
      f (DihedralGroup.sr 4) := by
  let e : Fin 10 ≃ DihedralGroup 5 :=
    { toFun := fun i => match i.val with
        | 0 => DihedralGroup.r 0 | 1 => DihedralGroup.r 1 | 2 => DihedralGroup.r 2
        | 3 => DihedralGroup.r 3 | 4 => DihedralGroup.r 4 | 5 => DihedralGroup.sr 0
        | 6 => DihedralGroup.sr 1 | 7 => DihedralGroup.sr 2 | 8 => DihedralGroup.sr 3
        | _ => DihedralGroup.sr 4
      invFun := fun g => match g with
        | DihedralGroup.r a => ⟨a.val, by have := a.val_lt; omega⟩
        | DihedralGroup.sr a => ⟨a.val + 5, by have := a.val_lt; omega⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun g => by
        cases g with
        | r a => rcases zmod5_cases a with rfl | rfl | rfl | rfl | rfl <;> rfl
        | sr a => rcases zmod5_cases a with rfl | rfl | rfl | rfl | rfl <;> rfl }
  rw [← Equiv.sum_comp e]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f (DihedralGroup.r 0) + (f (DihedralGroup.r 1) + (f (DihedralGroup.r 2) +
    (f (DihedralGroup.r 3) + (f (DihedralGroup.r 4) + (f (DihedralGroup.sr 0) +
    (f (DihedralGroup.sr 1) + (f (DihedralGroup.sr 2) + (f (DihedralGroup.sr 3) +
    f (DihedralGroup.sr 4))))))))) = _
  ring

private lemma sum_dihedral1 (f : DihedralGroup 1 → ℕ) :
    ∑ h : DihedralGroup 1, f h = f (DihedralGroup.r 0) + f (DihedralGroup.sr 0) := by
  let e : Fin 2 ≃ DihedralGroup 1 :=
    { toFun := fun i => match i.val with | 0 => DihedralGroup.r 0 | _ => DihedralGroup.sr 0
      invFun := fun h => match h with | DihedralGroup.r _ => 0 | DihedralGroup.sr _ => 1
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun h => by
        cases h with
        | r a => have : a = 0 := Subsingleton.elim a 0; subst this; rfl
        | sr a => have : a = 0 := Subsingleton.elim a 0; subst this; rfl }
  rw [← Equiv.sum_comp e, Fin.sum_univ_two]
  rfl

private lemma sideParity_dihedralZModHom_ne' (g : DihedralGroup (2 * 3)) (x y : ZMod (2 * 3)) :
    sideParity 3 (dihedralZModHom (2 * 3) g x) ≠ sideParity 3 (dihedralZModHom (2 * 3) g y) ↔
      sideParity 3 x ≠ sideParity 3 y := by
  cases g with
  | r k => simp only [dihedralZModHom_r, map_sub, ne_eq, sub_left_inj]
  | sr k => simp only [dihedralZModHom_sr, map_sub, ne_eq, sub_right_inj]

/-- Action of `DihedralGroup 6` on `ParityMatching 3` via conjugation by `dihedralZModHom 6`. -/
def pentActMatching (g : DihedralGroup (2 * 3)) (M : ParityMatching 3) : ParityMatching 3 where
  mate x := dihedralZModHom (2 * 3) g (M.mate ((dihedralZModHom (2 * 3) g)⁻¹ x))
  involutive x := by
    dsimp only
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply, M.involutive, Equiv.apply_symm_apply]
  parity_flip x := by
    have h1 := M.parity_flip ((dihedralZModHom (2 * 3) g)⁻¹ x)
    have h2 := (sideParity_dihedralZModHom_ne' g (M.mate ((dihedralZModHom (2 * 3) g)⁻¹ x))
      ((dihedralZModHom (2 * 3) g)⁻¹ x)).mpr h1
    simpa [Equiv.Perm.inv_def] using h2

/-- Mate formula for `pentActMatching`. -/
theorem pentActMatching_mate (g : DihedralGroup (2 * 3)) (M : ParityMatching 3)
    (x : ZMod (2 * 3)) :
    (pentActMatching g M).mate x =
      dihedralZModHom (2 * 3) g (M.mate ((dihedralZModHom (2 * 3) g)⁻¹ x)) := by rfl

/-- Fixed-point characterization of `pentActMatching` matching `MulAction.fixedBy`. -/
theorem pentActMatching_fix_iff (g : DihedralGroup (2 * 3)) (M : ParityMatching 3) :
    pentActMatching g M = M ↔ M ∈ MulAction.fixedBy (ParityMatching 3) g := by
  cases g with
  | r k =>
    rw [mem_fixedBy_r_iff]
    constructor
    · intro h x
      have hx := congrFun (congrArg ParityMatching.mate h) x
      have hinv : (dihedralZModHom (2 * 3) (DihedralGroup.r k))⁻¹ x = x + k := by
        rw [← map_inv]; change dihedralZModHom (2 * 3) (DihedralGroup.r (-k)) x = x + k
        rw [dihedralZModHom_r]; ring
      rw [pentActMatching_mate, dihedralZModHom_r, hinv] at hx
      exact eq_add_of_sub_eq hx
    · intro h
      ext x
      have hinv : (dihedralZModHom (2 * 3) (DihedralGroup.r k))⁻¹ x = x + k := by
        rw [← map_inv]; change dihedralZModHom (2 * 3) (DihedralGroup.r (-k)) x = x + k
        rw [dihedralZModHom_r]; ring
      rw [pentActMatching_mate, dihedralZModHom_r, hinv, h x, add_sub_cancel_right]
  | sr k =>
    rw [mem_fixedBy_sr_iff]
    constructor
    · intro h x
      have hx := congrFun (congrArg ParityMatching.mate h) x
      have hinv : (dihedralZModHom (2 * 3) (DihedralGroup.sr k))⁻¹ x = k - x := by
        rw [← map_inv]; exact dihedralZModHom_sr k x
      rw [pentActMatching_mate, dihedralZModHom_sr, hinv] at hx
      calc M.mate (k - x) = k - (k - M.mate (k - x)) := by ring
        _ = k - M.mate x := by rw [hx]
    · intro h
      ext x
      have hinv : (dihedralZModHom (2 * 3) (DihedralGroup.sr k))⁻¹ x = k - x := by
        rw [← map_inv]; exact dihedralZModHom_sr k x
      rw [pentActMatching_mate, dihedralZModHom_sr, hinv, h x, sub_sub_cancel]

/-! ### Pentagon diagrams and classification of valid vertex merges -/

/-- The angle-pairing diagram formed from a merged-hexagon vertex map `v : ZMod 6 → ZMod 5`
and a conforming side pairing `M : ParityMatching 3`. -/
def pentDiagram (v : ZMod (2 * 3) → ZMod 5) (M : ParityMatching 3) : AngleDiagram 5 :=
  Finset.univ.image fun i : ZMod (2 * 3) =>
    s(s(v i, v (i + 1)), s(v (M.mate i), v (M.mate i + 1)))

/-- Membership characterization for `pentDiagram`. -/
theorem mem_pentDiagram_iff {v : ZMod (2 * 3) → ZMod 5} {M : ParityMatching 3}
    {p : Sym2 (Chord 5)} :
    p ∈ pentDiagram v M ↔
      ∃ i : ZMod (2 * 3), s(s(v i, v (i + 1)), s(v (M.mate i), v (M.mate i + 1))) = p := by
  simp [pentDiagram]

/-- A merged-hexagon vertex map `v : ZMod 6 → ZMod 5` is non-degenerate iff it visits all 5
circle vertices and produces 6 distinct lines (avoiding a collapsed back-and-forth edge). -/
def IsValidPentagonMap (v : ZMod (2 * 3) → ZMod 5) : Prop :=
  Function.Surjective v ∧ Function.Injective (fun i : ZMod (2 * 3) => s(v i, v (i + 1)))

/-- Characterization of `IsValidPentagonMap`. -/
theorem isValidPentagonMap_iff {v : ZMod (2 * 3) → ZMod 5} :
    IsValidPentagonMap v ↔
      Function.Surjective v ∧ Function.Injective (fun i : ZMod (2 * 3) => s(v i, v (i + 1))) :=
  Iff.rfl

/-- A cyclic pentagon angle-pairing diagram obtained by merging one pair of vertices of a cyclic
hexagon (`main.tex:465`). -/
@[ext]
structure PentagonDiagram where
  /-- The set of marked chord pairs. -/
  diagram : AngleDiagram 5
  /-- Witness that the diagram comes from a valid vertex merge and conforming side pairing. -/
  exists_rep : ∃ v M, IsValidPentagonMap v ∧ pentDiagram v M = diagram

/-- Equivariance of `pentDiagram` under the `DihedralGroup 5` vertex action. -/
theorem dihedralActDiagram_pentDiagram (g : DihedralGroup 5)
    (v : ZMod (2 * 3) → ZMod 5) (M : ParityMatching 3) :
    g • pentDiagram v M = pentDiagram (dihedralZModHom 5 g ∘ v) M := by
  rw [smul_angleDiagram_eq]
  unfold pentDiagram
  rw [Finset.image_image]
  congr 1

private lemma isValidPentagonMap_comp (g : DihedralGroup 5) {v : ZMod (2 * 3) → ZMod 5}
    (hv : IsValidPentagonMap v) : IsValidPentagonMap (dihedralZModHom 5 g ∘ v) := by
  refine ⟨(dihedralZModHom 5 g).surjective.comp hv.1, fun i j hij => hv.2 ?_⟩
  have h1 := congrArg (Sym2.map (dihedralZModHom 5 g).symm) hij
  simpa [sym2_map_mk'] using h1

instance instMulActionPentagonDiagram : MulAction (DihedralGroup 5) PentagonDiagram where
  smul g d := ⟨g • d.diagram, by
    rcases d.exists_rep with ⟨v, M, hv, hvd⟩
    exact ⟨dihedralZModHom 5 g ∘ v, M, isValidPentagonMap_comp g hv, by
      rw [← dihedralActDiagram_pentDiagram, hvd]⟩⟩
  one_smul d := PentagonDiagram.ext (one_smul _ d.diagram)
  mul_smul g h d := PentagonDiagram.ext (mul_smul g h d.diagram)

/-- Action of `DihedralGroup 5` on the underlying `AngleDiagram 5` of a `PentagonDiagram`. -/
theorem pentagonDiagram_smul_diagram (g : DihedralGroup 5) (d : PentagonDiagram) :
    (g • d).diagram = g • d.diagram := by rfl

/-- Predicate expressing that an `AngleDiagram 5` contains a merged-vertex tangent/center line
`s(p, p)`. -/
def hasTangentLoop (d : AngleDiagram 5) : Prop :=
  ∃ p : ZMod 5, ∃ e : Chord 5, s(s(p, p), e) ∈ d

/-- Characterization of `hasTangentLoop`. -/
theorem hasTangentLoop_iff {d : AngleDiagram 5} :
    hasTangentLoop d ↔ ∃ p : ZMod 5, ∃ e : Chord 5, s(s(p, p), e) ∈ d := Iff.rfl

/-- `hasTangentLoop` is invariant under the `DihedralGroup 5` action. -/
theorem hasTangentLoop_smul (g : DihedralGroup 5) (d : AngleDiagram 5) :
    hasTangentLoop (g • d) ↔ hasTangentLoop d := by
  constructor
  · rintro ⟨p, e, hp⟩
    rw [smul_angleDiagram_eq, Finset.mem_image] at hp
    rcases hp with ⟨q, hq, hqg⟩
    refine ⟨(dihedralZModHom 5 g).symm p, Sym2.map (dihedralZModHom 5 g).symm e, ?_⟩
    have hinv := congrArg (Sym2.map (Sym2.map (dihedralZModHom 5 g).symm)) hqg
    simp only [Sym2.map_map, Function.comp_def, Equiv.symm_apply_apply, Sym2.map_id',
      id_eq, sym2_map_mk'] at hinv
    rwa [← hinv]
  · rintro ⟨p, e, hp⟩
    refine ⟨dihedralZModHom 5 g p, Sym2.map (dihedralZModHom 5 g) e, ?_⟩
    rw [smul_angleDiagram_eq, Finset.mem_image]
    exact ⟨s(s(p, p), e), hp, rfl⟩

/-- Any non-degenerate vertex merge of a cyclic hexagon into 5 circle points identifies either
two adjacent vertices (`v i = v (i + 1)`) or two opposite vertices (`v i = v (i + 3)`), because
identifying vertices at distance 2 collapses two consecutive edges onto the same chord. -/
theorem validPentagonMap_cases {v : ZMod (2 * 3) → ZMod 5} (hv : IsValidPentagonMap v) :
    (∃ i : ZMod (2 * 3), v i = v (i + 1) ∧ ∀ a b : ZMod (2 * 3),
      v a = v b → a = b ∨ (a = i ∧ b = i + 1) ∨ (a = i + 1 ∧ b = i)) ∨
    (∃ i : ZMod (2 * 3), v i = v (i + 3) ∧ (∀ j, v j ≠ v (j + 1)) ∧ ∀ a b : ZMod (2 * 3),
      v a = v b → a = b ∨ (a = i ∧ b = i + 3) ∨ (a = i + 3 ∧ b = i)) := by
  classical
  have hnot_inj : ¬Function.Injective v := by
    intro hinj
    have hle := Fintype.card_le_of_injective v hinj
    rw [ZMod.card, ZMod.card] at hle; omega
  simp only [Function.Injective, not_forall] at hnot_inj
  rcases hnot_inj with ⟨i₀, j₀, hvij, hij_ne⟩
  have huniq : ∀ a b : ZMod (2 * 3), v a = v b →
      a = b ∨ (a = i₀ ∧ b = j₀) ∨ (a = j₀ ∧ b = i₀) := by
    have himg : (Finset.univ.erase j₀).image v = Finset.univ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
      rcases hv.1 y with ⟨x, rfl⟩
      by_cases hx : x = j₀
      · subst hx; exact ⟨i₀, hij_ne, hvij⟩
      · exact ⟨x, hx, rfl⟩
    have hinj_erase : Set.InjOn v (Finset.univ.erase j₀ : Set (ZMod (2 * 3))) := by
      have hcard : ((Finset.univ.erase j₀).image v).card = (Finset.univ.erase j₀).card := by
        rw [himg, Finset.card_univ, ZMod.card, Finset.card_erase_of_mem (Finset.mem_univ j₀),
          Finset.card_univ, ZMod.card]
      exact Finset.injOn_of_card_image_eq hcard
    intro a b hab
    by_cases ha : a = j₀
    · by_cases hb : b = j₀
      · exact Or.inl (ha.trans hb.symm)
      · have hbi : b = i₀ :=
          hinj_erase (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)
            (Finset.mem_erase.mpr ⟨hij_ne, Finset.mem_univ i₀⟩)
            (hab.symm.trans (by rw [ha, ← hvij]))
        exact Or.inr (Or.inr ⟨ha, hbi⟩)
    · by_cases hb : b = j₀
      · have hai : a = i₀ :=
          hinj_erase (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)
            (Finset.mem_erase.mpr ⟨hij_ne, Finset.mem_univ i₀⟩)
            (hab.trans (by rw [hb, ← hvij]))
        exact Or.inr (Or.inl ⟨hai, hb⟩)
      · exact Or.inl (hinj_erase (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)
          (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩) hab)
  have hd_ne0 : j₀ - i₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hij_ne)
  rcases zmod6_cases' (j₀ - i₀) with hd | hd | hd | hd | hd | hd
  · exact (hd_ne0 hd).elim
  · left
    have hj : j₀ = i₀ + 1 := eq_add_of_sub_eq' hd
    subst hj; exact ⟨i₀, hvij, huniq⟩
  · exfalso
    have hj : j₀ = i₀ + 2 := eq_add_of_sub_eq' hd
    subst hj
    have hdup : s(v i₀, v (i₀ + 1)) = s(v (i₀ + 1), v (i₀ + 1 + 1)) := by
      have h2 : i₀ + 1 + 1 = i₀ + 2 := by ring
      rw [h2, ← hvij, Sym2.eq_swap]
    have := hv.2 hdup
    exact (by decide : (0 : ZMod (2 * 3)) ≠ 1) (by
      have := congrArg (fun t => t - i₀) this; simpa using this)
  · right
    have hj : j₀ = i₀ + 3 := eq_add_of_sub_eq' hd
    subst hj
    refine ⟨i₀, hvij, fun j hj1 => ?_, huniq⟩
    rcases huniq j (j + 1) hj1 with h | ⟨rfl, h⟩ | ⟨h1, h2⟩
    · exact (by decide : (0 : ZMod (2 * 3)) ≠ 1) (by
        have := congrArg (fun t => t - j) h; simpa using this)
    · exact (by decide : (1 : ZMod (2 * 3)) ≠ 3) (by
        have := congrArg (fun t => t - j) h; simpa using this)
    · have h13 : (1 : ZMod (2 * 3)) = -3 := by
        have := congrArg (fun t => t - i₀) h2
        rw [h1] at this
        calc (1 : ZMod (2 * 3)) = (i₀ + 3 + 1 - i₀) - 3 := by ring
          _ = (i₀ - i₀) - 3 := by rw [this]
          _ = -3 := by ring
      exact (by decide : (1 : ZMod (2 * 3)) ≠ -3) h13
  · exfalso
    have hi : i₀ = j₀ + 2 := by
      calc i₀ = j₀ - (j₀ - i₀) := by ring
        _ = j₀ - 4 := by rw [hd]
        _ = j₀ + 2 := by
          have : (-4 : ZMod (2 * 3)) = 2 := rfl
          rw [sub_eq_add_neg, this]
    subst hi
    have hdup : s(v j₀, v (j₀ + 1)) = s(v (j₀ + 1), v (j₀ + 1 + 1)) := by
      have h2 : j₀ + 1 + 1 = j₀ + 2 := by ring
      rw [h2, hvij, Sym2.eq_swap]
    have := hv.2 hdup
    exact (by decide : (0 : ZMod (2 * 3)) ≠ 1) (by
      have := congrArg (fun t => t - j₀) this; simpa using this)
  · left
    have hi : i₀ = j₀ + 1 := by
      calc i₀ = j₀ - (j₀ - i₀) := by ring
        _ = j₀ - 5 := by rw [hd]
        _ = j₀ + 1 := by
          have : (-5 : ZMod (2 * 3)) = 1 := rfl
          rw [sub_eq_add_neg, this]
    subst hi
    refine ⟨j₀, hvij.symm, fun a b hab => ?_⟩
    rcases huniq a b hab with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

/-- Adjacent-merged cyclic pentagon diagram (containing a tangent/center line `s(p, p)`). -/
@[ext]
structure AdjPentagonDiagram where
  /-- The underlying pentagon diagram. -/
  toDiagram : PentagonDiagram
  /-- Witness that the diagram contains a tangent/center line. -/
  hasLoop : hasTangentLoop toDiagram.diagram

/-- Opposite-merged cyclic pentagon diagram (two triangles sharing a vertex, no tangent line). -/
@[ext]
structure OppPentagonDiagram where
  /-- The underlying pentagon diagram. -/
  toDiagram : PentagonDiagram
  /-- Witness that the diagram has no tangent/center line. -/
  noLoop : ¬hasTangentLoop toDiagram.diagram

instance instMulActionAdjPentagon : MulAction (DihedralGroup 5) AdjPentagonDiagram where
  smul g d := ⟨g • d.toDiagram, (hasTangentLoop_smul g d.toDiagram.diagram).mpr d.hasLoop⟩
  one_smul d := AdjPentagonDiagram.ext (one_smul _ d.toDiagram)
  mul_smul g h d := AdjPentagonDiagram.ext (mul_smul g h d.toDiagram)

instance instMulActionOppPentagon : MulAction (DihedralGroup 5) OppPentagonDiagram where
  smul g d :=
    ⟨g • d.toDiagram, fun h => d.noLoop ((hasTangentLoop_smul g d.toDiagram.diagram).mp h)⟩
  one_smul d := OppPentagonDiagram.ext (one_smul _ d.toDiagram)
  mul_smul g h d := OppPentagonDiagram.ext (mul_smul g h d.toDiagram)

/-- Action of `DihedralGroup 5` on `AdjPentagonDiagram.toDiagram`. -/
theorem adjPentagonDiagram_smul_toDiagram (g : DihedralGroup 5) (d : AdjPentagonDiagram) :
    (g • d).toDiagram = g • d.toDiagram := by rfl

/-- Action of `DihedralGroup 5` on `OppPentagonDiagram.toDiagram`. -/
theorem oppPentagonDiagram_smul_toDiagram (g : DihedralGroup 5) (d : OppPentagonDiagram) :
    (g • d).toDiagram = g • d.toDiagram := by rfl

/-! ### Sub-case 1: Adjacent-merged pentagon diagrams (40 orbits) -/

private def adjMap (σ : Equiv.Perm (ZMod 5)) : ZMod (2 * 3) → ZMod 5 := fun i =>
  match i.val with
  | 0 => σ 0 | 1 => σ 1 | 2 => σ 2 | 3 => σ 3 | 4 => σ 4 | _ => σ 0

private lemma adjMap_edge_inj_id :
    ∀ a b : ZMod (2 * 3), s(adjMap 1 a, adjMap 1 (a + 1)) = s(adjMap 1 b, adjMap 1 (b + 1)) →
      a = b := by decide

private lemma isValidPentagonMap_adjMap (σ : Equiv.Perm (ZMod 5)) :
    IsValidPentagonMap (adjMap σ) := by
  constructor
  · intro y
    have hy : y = σ (σ.symm y) := (Equiv.apply_symm_apply σ y).symm
    rw [hy]
    rcases zmod5_cases (σ.symm y) with hz | hz | hz | hz | hz <;> rw [hz]
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  · intro a b hab
    have hcomp : ∀ j : ZMod (2 * 3), σ.symm (adjMap σ j) = adjMap 1 j := fun j => by
      rcases zmod6_cases' j with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Equiv.symm_apply_apply σ _
    have hc := congrArg (Sym2.map σ.symm) hab
    simp only [sym2_map_mk', hcomp] at hc
    exact adjMap_edge_inj_id a b hc

private def adjVertHom : DihedralGroup 1 →* Equiv.Perm (ZMod 5) where
  toFun g := match g with
    | DihedralGroup.r _ => 1
    | DihedralGroup.sr _ => dihedralZModHom 5 (DihedralGroup.sr 0)
  map_one' := rfl
  map_mul' g h := by
    cases g <;> cases h <;> ext x
    · rfl
    · rfl
    · rfl
    · change (1 : Equiv.Perm (ZMod 5)) x =
        (dihedralZModHom 5 (DihedralGroup.sr 0) * dihedralZModHom 5 (DihedralGroup.sr 0)) x
      rw [← map_mul]; simp [DihedralGroup.sr_mul_sr, map_one]

private def adjEdgeHom : DihedralGroup 1 →* DihedralGroup (2 * 3) where
  toFun g := match g with
    | DihedralGroup.r _ => DihedralGroup.r 0
    | DihedralGroup.sr _ => DihedralGroup.sr 4
  map_one' := rfl
  map_mul' g h := by cases g <;> cases h <;> rfl

private local instance instMulActionAdjProd :
    MulAction (DihedralGroup 5 × DihedralGroup 1)
      (Equiv.Perm (ZMod 5) × ParityMatching 3) where
  smul gh x :=
    (dihedralZModHom 5 gh.1 * x.1 * (adjVertHom gh.2)⁻¹, pentActMatching (adjEdgeHom gh.2) x.2)
  one_smul x := by
    apply Prod.ext
    · change dihedralZModHom 5 1 * x.1 * (adjVertHom 1)⁻¹ = x.1
      simp [map_one]
    · ext i
      change dihedralZModHom (2 * 3) (adjEdgeHom 1)
        (x.2.mate ((dihedralZModHom (2 * 3) (adjEdgeHom 1))⁻¹ i)) = x.2.mate i
      simp [map_one]
  mul_smul g h x := by
    apply Prod.ext
    · change dihedralZModHom 5 (g.1 * h.1) * x.1 * (adjVertHom (g.2 * h.2))⁻¹ =
        dihedralZModHom 5 g.1 * (dihedralZModHom 5 h.1 * x.1 * (adjVertHom h.2)⁻¹) *
          (adjVertHom g.2)⁻¹
      simp only [map_mul, mul_inv_rev, mul_assoc]
    · ext i
      change dihedralZModHom (2 * 3) (adjEdgeHom (g.2 * h.2))
        (x.2.mate ((dihedralZModHom (2 * 3) (adjEdgeHom (g.2 * h.2)))⁻¹ i)) =
        dihedralZModHom (2 * 3) (adjEdgeHom g.2) (dihedralZModHom (2 * 3) (adjEdgeHom h.2)
          (x.2.mate ((dihedralZModHom (2 * 3) (adjEdgeHom h.2))⁻¹
            ((dihedralZModHom (2 * 3) (adjEdgeHom g.2))⁻¹ i))))
      simp only [map_mul, mul_inv_rev, Equiv.Perm.mul_apply]

private lemma adjMap_sr_base : ∀ i : ZMod (2 * 3),
    s(0 - adjMap 1 (4 - i), 0 - adjMap 1 (4 - i + 1)) = s(adjMap 1 i, adjMap 1 (i + 1)) := by
  decide

private lemma adjMap_edge_smul (h : DihedralGroup 1) (σ : Equiv.Perm (ZMod 5))
    (i : ZMod (2 * 3)) :
    s(adjMap (σ * (adjVertHom h)⁻¹) (dihedralZModHom (2 * 3) (adjEdgeHom h) i),
      adjMap (σ * (adjVertHom h)⁻¹) (dihedralZModHom (2 * 3) (adjEdgeHom h) i + 1)) =
      s(adjMap σ i, adjMap σ (i + 1)) := by
  cases h with
  | r a =>
    have ha : a = 0 := Subsingleton.elim a 0; subst ha
    have h1 : adjVertHom (DihedralGroup.r 0) = 1 := rfl
    have h2 : adjEdgeHom (DihedralGroup.r 0) = DihedralGroup.r 0 := rfl
    rw [h1, h2, inv_one, mul_one, dihedralZModHom_r, sub_zero]
  | sr a =>
    have ha : a = 0 := Subsingleton.elim a 0; subst ha
    have h1 : adjVertHom (DihedralGroup.sr 0) = dihedralZModHom 5 (DihedralGroup.sr 0) := rfl
    have h2 : adjEdgeHom (DihedralGroup.sr 0) = DihedralGroup.sr 4 := rfl
    have hinv : (dihedralZModHom 5 (DihedralGroup.sr 0))⁻¹ =
        dihedralZModHom 5 (DihedralGroup.sr 0) := by rw [← map_inv]; rfl
    rw [h1, h2, hinv, dihedralZModHom_sr]
    have hcomp : ∀ j : ZMod (2 * 3),
        adjMap (σ * dihedralZModHom 5 (DihedralGroup.sr 0)) j = σ (0 - adjMap 1 j) := fun j => by
      rcases zmod6_cases' j with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (change σ (dihedralZModHom 5 (DihedralGroup.sr 0) _) = _; rw [dihedralZModHom_sr]; rfl)
    have hcomp1 : ∀ j : ZMod (2 * 3), adjMap σ j = σ (adjMap 1 j) := fun j => by
      rcases zmod6_cases' j with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hcomp, hcomp, hcomp1, hcomp1]
    have hbase := congrArg (Sym2.map σ) (adjMap_sr_base i)
    simpa [sym2_map_mk'] using hbase

private lemma pentDiagram_adj_smul (g : DihedralGroup 5) (h : DihedralGroup 1)
    (σ : Equiv.Perm (ZMod 5)) (M : ParityMatching 3) :
    pentDiagram (adjMap (dihedralZModHom 5 g * σ * (adjVertHom h)⁻¹))
      (pentActMatching (adjEdgeHom h) M) = g • pentDiagram (adjMap σ) M := by
  rw [dihedralActDiagram_pentDiagram]
  have hcomp : dihedralZModHom 5 g ∘ adjMap σ = adjMap (dihedralZModHom 5 g * σ) := by
    funext i; rcases zmod6_cases' i with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [hcomp]
  unfold pentDiagram
  ext p
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨(dihedralZModHom (2 * 3) (adjEdgeHom h))⁻¹ j, ?_⟩
    have hj : dihedralZModHom (2 * 3) (adjEdgeHom h)
        ((dihedralZModHom (2 * 3) (adjEdgeHom h))⁻¹ j) = j := Equiv.apply_symm_apply _ j
    have hmate : (pentActMatching (adjEdgeHom h) M).mate j =
        dihedralZModHom (2 * 3) (adjEdgeHom h)
          (M.mate ((dihedralZModHom (2 * 3) (adjEdgeHom h))⁻¹ j)) := rfl
    rw [hmate, ← hj, adjMap_edge_smul, adjMap_edge_smul]
    simp only [hj]
  · rintro ⟨i, rfl⟩
    refine ⟨dihedralZModHom (2 * 3) (adjEdgeHom h) i, ?_⟩
    have hmate : (pentActMatching (adjEdgeHom h) M).mate
        (dihedralZModHom (2 * 3) (adjEdgeHom h) i) =
        dihedralZModHom (2 * 3) (adjEdgeHom h) (M.mate i) := by
      change dihedralZModHom (2 * 3) (adjEdgeHom h) (M.mate
        ((dihedralZModHom (2 * 3) (adjEdgeHom h))⁻¹
          (dihedralZModHom (2 * 3) (adjEdgeHom h) i))) = _
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rw [hmate, adjMap_edge_smul, adjMap_edge_smul]

private def adjPermCnt (g : DihedralGroup 5) (h : DihedralGroup 1) : ℕ :=
  match g, h with
  | DihedralGroup.r k, DihedralGroup.r _ => if k.val = 0 then 120 else 0
  | DihedralGroup.sr _, DihedralGroup.sr _ => 8
  | _, _ => 0

/-- Adjacent-merged cyclic pentagon diagrams (those with a tangent/center line at the merged
vertex) form exactly `40` orbits under $D_5$. -/
theorem card_adjPentagonDiagram_orbits :
    Nat.card (MulAction.orbitRel.Quotient (DihedralGroup 5) AdjPentagonDiagram) = 40 := by
  classical
  let f : Equiv.Perm (ZMod 5) × ParityMatching 3 → AdjPentagonDiagram := fun p =>
    ⟨⟨pentDiagram (adjMap p.1) p.2, ⟨adjMap p.1, p.2, isValidPentagonMap_adjMap p.1, rfl⟩⟩,
     ⟨p.1 0, s(adjMap p.1 (p.2.mate 5), adjMap p.1 (p.2.mate 5 + 1)), by
       rw [mem_pentDiagram_iff]
       exact ⟨5, rfl⟩⟩⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨⟨d, v, M, hv, rfl⟩, hloop⟩
    rcases validPentagonMap_cases hv with ⟨i₀, hi₀, huniq⟩ | ⟨_, _, hne, _⟩
    · let v' : ZMod (2 * 3) → ZMod 5 := fun j => v (j + (i₀ + 1))
      have hv'50 : v' 5 = v' 0 := by
        dsimp only [v']
        have h6 : (5 : ZMod (2 * 3)) + 1 = 0 := rfl
        have h1 : (5 : ZMod (2 * 3)) + (i₀ + 1) = i₀ := by
          calc (5 : ZMod (2 * 3)) + (i₀ + 1) = (5 + 1) + i₀ := by ring
            _ = i₀ := by rw [h6, zero_add]
        have h2 : (0 : ZMod (2 * 3)) + (i₀ + 1) = i₀ + 1 := by ring
        rw [h1, h2, hi₀]
      have h5val : (5 : ZMod (2 * 3)).val = 5 := rfl
      have hv'_inj : Function.Injective (fun a : ZMod 5 => v' (a.val : ZMod (2 * 3))) := by
        intro a b hab
        rcases huniq _ _ hab with h | ⟨h1, _⟩ | ⟨_, h2⟩
        · have hsub : (a.val : ZMod (2 * 3)) = (b.val : ZMod (2 * 3)) := add_right_cancel h
          have hv1 := congrArg ZMod.val hsub
          rw [ZMod.val_natCast_of_lt (by have := a.val_lt; omega),
            ZMod.val_natCast_of_lt (by have := b.val_lt; omega)] at hv1
          exact ZMod.val_injective 5 hv1
        · exfalso
          have h5 : (a.val : ZMod (2 * 3)) = 5 := by
            have hsub := congrArg (fun t => t - (i₀ + 1)) h1
            have hm1 : (-1 : ZMod (2 * 3)) = 5 := rfl
            calc (a.val : ZMod (2 * 3)) = (a.val : ZMod (2 * 3)) + (i₀ + 1) - (i₀ + 1) := by ring
              _ = i₀ - (i₀ + 1) := hsub
              _ = -1 := by ring
              _ = 5 := hm1
          have hv1 := congrArg ZMod.val h5
          rw [ZMod.val_natCast_of_lt (by have := a.val_lt; omega), h5val] at hv1
          have := a.val_lt; omega
        · exfalso
          have h5 : (b.val : ZMod (2 * 3)) = 5 := by
            have hsub := congrArg (fun t => t - (i₀ + 1)) h2
            have hm1 : (-1 : ZMod (2 * 3)) = 5 := rfl
            calc (b.val : ZMod (2 * 3)) = (b.val : ZMod (2 * 3)) + (i₀ + 1) - (i₀ + 1) := by ring
              _ = i₀ - (i₀ + 1) := hsub
              _ = -1 := by ring
              _ = 5 := hm1
          have hv1 := congrArg ZMod.val h5
          rw [ZMod.val_natCast_of_lt (by have := b.val_lt; omega), h5val] at hv1
          have := b.val_lt; omega
      let σ : Equiv.Perm (ZMod 5) :=
        Equiv.ofBijective (fun a : ZMod 5 => v' (a.val : ZMod (2 * 3)))
          ((Finite.injective_iff_bijective).mp hv'_inj)
      have hv'_eq : adjMap σ = v' := by
        funext j; rcases zmod6_cases' j with rfl | rfl | rfl | rfl | rfl | rfl
        · exact rfl
        · exact rfl
        · exact rfl
        · exact rfl
        · exact rfl
        · exact hv'50.symm
      let M' : ParityMatching 3 := pentActMatching (DihedralGroup.r (i₀ + 1)) M
      have hM'mate : ∀ j, M'.mate j = M.mate (j + (i₀ + 1)) - (i₀ + 1) := fun j => by
        rw [pentActMatching_mate, ← map_inv, dihedralZModHom_r]
        change M.mate (dihedralZModHom (2 * 3) (DihedralGroup.r (-(i₀ + 1))) j) - (i₀ + 1) = _
        rw [dihedralZModHom_r, sub_neg_eq_add]
      refine ⟨(σ, M'), AdjPentagonDiagram.ext (PentagonDiagram.ext ?_)⟩
      change pentDiagram (adjMap σ) M' = pentDiagram v M
      rw [hv'_eq]
      unfold pentDiagram
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        refine ⟨j + (i₀ + 1), ?_⟩
        have hmate : M'.mate j + (i₀ + 1) = M.mate (j + (i₀ + 1)) := by
          rw [hM'mate, sub_add_cancel]
        have hj1 : j + 1 + (i₀ + 1) = j + (i₀ + 1) + 1 := by ring
        have hm1 : M'.mate j + 1 + (i₀ + 1) = M.mate (j + (i₀ + 1)) + 1 := by rw [← hmate]; ring
        simp only [v', hmate, hj1, hm1]
      · rintro ⟨j, rfl⟩
        refine ⟨j - (i₀ + 1), ?_⟩
        have hmate : M'.mate (j - (i₀ + 1)) + (i₀ + 1) = M.mate j := by
          rw [hM'mate, sub_add_cancel, sub_add_cancel]
        have hj0 : j - (i₀ + 1) + (i₀ + 1) = j := sub_add_cancel _ _
        have hj1 : j - (i₀ + 1) + 1 + (i₀ + 1) = j + 1 := by ring
        have hm1 : M'.mate (j - (i₀ + 1)) + 1 + (i₀ + 1) = M.mate j + 1 := by rw [← hmate]; ring
        simp only [v', hj0, hj1, hmate, hm1]
    · exfalso
      rcases hloop with ⟨p, e, hp⟩
      rw [mem_pentDiagram_iff] at hp
      rcases hp with ⟨j, hj⟩
      rw [Sym2.eq_iff] at hj
      rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> exact hne j (ha.trans hb.symm)
      · rw [Sym2.eq_iff] at h2
        rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> exact hne (M.mate j) (ha.trans hb.symm)
  have hf_eqv : ∀ (g : DihedralGroup 5) (h : DihedralGroup 1)
      (x : Equiv.Perm (ZMod 5) × ParityMatching 3), f ((g, h) • x) = g • f x :=
    fun g h ⟨σ, M⟩ => AdjPentagonDiagram.ext (PentagonDiagram.ext (pentDiagram_adj_smul g h σ M))
  have hf_fiber : ∀ x₁ x₂ : Equiv.Perm (ZMod 5) × ParityMatching 3,
      f x₁ = f x₂ → ∃ h : DihedralGroup 1, ((1 : DihedralGroup 5), h) • x₁ = x₂ := by
    rintro ⟨σ₁, M₁⟩ ⟨σ₂, M₂⟩ heq
    have hdiag : pentDiagram (adjMap σ₁) M₁ = pentDiagram (adjMap σ₂) M₂ :=
      congrArg (fun d => d.toDiagram.diagram) heq
    have hedges : ∀ i : ZMod (2 * 3), ∃ j : ZMod (2 * 3),
        s(adjMap σ₂ i, adjMap σ₂ (i + 1)) = s(adjMap σ₁ j, adjMap σ₁ (j + 1)) := by
      intro i
      have hmem : s(s(adjMap σ₂ i, adjMap σ₂ (i + 1)),
          s(adjMap σ₂ (M₂.mate i), adjMap σ₂ (M₂.mate i + 1))) ∈ pentDiagram (adjMap σ₁) M₁ := by
        rw [hdiag, mem_pentDiagram_iff]; exact ⟨i, rfl⟩
      rw [mem_pentDiagram_iff] at hmem
      rcases hmem with ⟨j, hj⟩
      rw [Sym2.eq_iff] at hj
      rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ⟨j, h1.symm⟩
      · exact ⟨M₁.mate j, h2.symm⟩
    set τ := σ₁.symm * σ₂
    have hcomp1 : ∀ j : ZMod (2 * 3), σ₁.symm (adjMap σ₁ j) = adjMap 1 j := fun j => by
      rcases zmod6_cases' j with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Equiv.symm_apply_apply σ₁ _
    have hcomp2 : ∀ j : ZMod (2 * 3), σ₁.symm (adjMap σ₂ j) = τ (adjMap 1 j) := fun j => by
      rcases zmod6_cases' j with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hτ0 : τ 0 = 0 := by
      rcases hedges 5 with ⟨j, hj⟩
      have hc := congrArg (Sym2.map σ₁.symm) hj
      simp only [sym2_map_mk', hcomp1, hcomp2] at hc
      have h5 : s(τ (adjMap 1 5), τ (adjMap 1 (5 + 1))) = s(τ 0, τ 0) := rfl
      rw [h5] at hc
      rcases zmod6_cases' j with rfl | rfl | rfl | rfl | rfl | rfl
      · change s(τ 0, τ 0) = s(0, 1) at hc; rw [Sym2.eq_iff] at hc
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ((by decide : _ ≠ _) (h1.symm.trans h2)).elim
      · change s(τ 0, τ 0) = s(1, 2) at hc; rw [Sym2.eq_iff] at hc
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ((by decide : _ ≠ _) (h1.symm.trans h2)).elim
      · change s(τ 0, τ 0) = s(2, 3) at hc; rw [Sym2.eq_iff] at hc
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ((by decide : _ ≠ _) (h1.symm.trans h2)).elim
      · change s(τ 0, τ 0) = s(3, 4) at hc; rw [Sym2.eq_iff] at hc
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ((by decide : _ ≠ _) (h1.symm.trans h2)).elim
      · change s(τ 0, τ 0) = s(4, 0) at hc; rw [Sym2.eq_iff] at hc
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ((by decide : _ ≠ _) (h1.symm.trans h2)).elim
      · change s(τ 0, τ 0) = s(0, 0) at hc; rw [Sym2.eq_iff] at hc
        rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
    have hτ_adj : ∀ k : ZMod 5, τ (k + 1) = τ k + 1 ∨ τ (k + 1) = τ k - 1 := by
      intro k
      rcases hedges (k.val : ZMod (2 * 3)) with ⟨j, hj⟩
      have hc := congrArg (Sym2.map σ₁.symm) hj
      simp only [sym2_map_mk', hcomp1, hcomp2] at hc
      have hlhs : s(τ (adjMap 1 (k.val : ZMod (2 * 3))),
          τ (adjMap 1 ((k.val : ZMod (2 * 3)) + 1))) = s(τ k, τ (k + 1)) := by
        rcases zmod5_cases k with rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hlhs] at hc
      rcases zmod6_cases' j with rfl | rfl | rfl | rfl | rfl | rfl
      · change s(τ k, τ (k + 1)) = s(0, 1) at hc; rw [Sym2.eq_iff] at hc
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;> (rw [h1, h2]; decide)
      · change s(τ k, τ (k + 1)) = s(1, 2) at hc; rw [Sym2.eq_iff] at hc
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;> (rw [h1, h2]; decide)
      · change s(τ k, τ (k + 1)) = s(2, 3) at hc; rw [Sym2.eq_iff] at hc
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;> (rw [h1, h2]; decide)
      · change s(τ k, τ (k + 1)) = s(3, 4) at hc; rw [Sym2.eq_iff] at hc
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;> (rw [h1, h2]; decide)
      · change s(τ k, τ (k + 1)) = s(4, 0) at hc; rw [Sym2.eq_iff] at hc
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;> (rw [h1, h2]; decide)
      · change s(τ k, τ (k + 1)) = s(0, 0) at hc; rw [Sym2.eq_iff] at hc
        have hne : k ≠ k + 1 := fun h =>
          (by decide : (0 : ZMod 5) ≠ 1) (by have := congrArg (fun t => t - k) h; simpa using this)
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact (hne (τ.injective (h1.trans h2.symm))).elim
    have hτ_cases : τ = 1 ∨ τ = dihedralZModHom 5 (DihedralGroup.sr 0) := by
      have h1 : τ 1 = 1 ∨ τ 1 = 4 := by
        have h := hτ_adj 0; rw [zero_add, hτ0] at h
        rcases h with h | h
        · exact Or.inl (by rw [h]; decide)
        · exact Or.inr (by rw [h]; decide)
      have h2 : τ 2 = τ 1 + 1 ∨ τ 2 = τ 1 - 1 := hτ_adj 1
      have h3 : τ 3 = τ 2 + 1 ∨ τ 3 = τ 2 - 1 := hτ_adj 2
      have h4 : τ 4 = τ 3 + 1 ∨ τ 4 = τ 3 - 1 := hτ_adj 3
      rcases h1 with h1 | h1 <;> rw [h1] at h2 <;> rcases h2 with h2 | h2
      · rw [h2] at h3; rcases h3 with h3 | h3
        · rw [h3] at h4; rcases h4 with h4 | h4
          · left; ext x
            rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl <;>
              simp only [Equiv.Perm.one_apply, hτ0, h1, h2, h3, h4] <;> decide
          · exfalso; exact (by decide : (4 : ZMod 5) ≠ 2) (τ.injective (by rw [h4, h2]; decide))
        · exfalso; exact (by decide : (3 : ZMod 5) ≠ 1) (τ.injective (by rw [h3, h1]; decide))
      · exfalso; exact (by decide : (2 : ZMod 5) ≠ 0) (τ.injective (by rw [h2, hτ0]; decide))
      · exfalso; exact (by decide : (2 : ZMod 5) ≠ 0) (τ.injective (by rw [h2, hτ0]; decide))
      · rw [h2] at h3; rcases h3 with h3 | h3
        · exfalso; exact (by decide : (3 : ZMod 5) ≠ 1) (τ.injective (by rw [h3, h1]; decide))
        · rw [h3] at h4; rcases h4 with h4 | h4
          · exfalso; exact (by decide : (4 : ZMod 5) ≠ 2) (τ.injective (by rw [h4, h2]; decide))
          · right; ext x
            rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl <;>
              (rw [dihedralZModHom_sr]; simp only [hτ0, h1, h2, h3, h4]; decide)
    have hτ_h : ∃ h : DihedralGroup 1, τ = (adjVertHom h)⁻¹ := by
      rcases hτ_cases with h | h
      · exact ⟨DihedralGroup.r 0, by rw [h]; rfl⟩
      · refine ⟨DihedralGroup.sr 0, ?_⟩
        change τ = (dihedralZModHom 5 (DihedralGroup.sr 0))⁻¹
        have hinv : (dihedralZModHom 5 (DihedralGroup.sr 0))⁻¹ =
            dihedralZModHom 5 (DihedralGroup.sr 0) := by rw [← map_inv]; rfl
        rw [hinv, h]
    rcases hτ_h with ⟨h, hh⟩
    have hσ_eq : σ₁ * (adjVertHom h)⁻¹ = σ₂ := by rw [← hh]; ext x; simp [τ]
    refine ⟨h, Prod.ext (by
        change dihedralZModHom 5 1 * σ₁ * (adjVertHom h)⁻¹ = σ₂
        rwa [map_one, one_mul]) ?_⟩
    have hdiag2 : pentDiagram (adjMap σ₂) (pentActMatching (adjEdgeHom h) M₁) =
        pentDiagram (adjMap σ₂) M₂ := by
      have hsm := pentDiagram_adj_smul 1 h σ₁ M₁
      simp only [map_one, one_mul, one_smul] at hsm
      rw [hσ_eq] at hsm; rw [hsm, hdiag]
    have hedge_inj := (isValidPentagonMap_adjMap σ₂).2
    ext i
    set M₁' := pentActMatching (adjEdgeHom h) M₁
    have hmem : s(s(adjMap σ₂ i, adjMap σ₂ (i + 1)),
        s(adjMap σ₂ (M₁'.mate i), adjMap σ₂ (M₁'.mate i + 1))) ∈ pentDiagram (adjMap σ₂) M₂ := by
      rw [← hdiag2, mem_pentDiagram_iff]; exact ⟨i, rfl⟩
    rw [mem_pentDiagram_iff] at hmem
    rcases hmem with ⟨j, hj⟩
    rw [Sym2.eq_iff] at hj
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hij : j = i := hedge_inj h1
      subst hij; exact (hedge_inj h2).symm
    · have hmj : M₂.mate j = i := hedge_inj h2
      have hij : j = M₂.mate i := by rw [← hmj, M₂.involutive]
      rw [← hij]; exact (hedge_inj h1).symm
  have horb := orbitQuotientEquivOfFiber' f hf_surj hf_eqv hf_fiber
  rw [Nat.card_congr horb, Nat.card_eq_fintype_card]
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (DihedralGroup 5 × DihedralGroup 1) (Equiv.Perm (ZMod 5) × ParityMatching 3)
  have hcardG : Fintype.card (DihedralGroup 5 × DihedralGroup 1) = 20 := by
    rw [Fintype.card_prod, DihedralGroup.card, DihedralGroup.card]
  rw [hcardG] at hburn
  have hfix : ∀ gh : DihedralGroup 5 × DihedralGroup 1,
      Fintype.card (MulAction.fixedBy (Equiv.Perm (ZMod 5) × ParityMatching 3) gh) =
        Fintype.card { σ : Equiv.Perm (ZMod 5) //
          dihedralZModHom 5 gh.1 * σ = σ * adjVertHom gh.2 } *
        Fintype.card (MulAction.fixedBy (ParityMatching 3) (adjEdgeHom gh.2)) := by
    rintro ⟨g, h⟩
    have he : Nonempty (MulAction.fixedBy (Equiv.Perm (ZMod 5) × ParityMatching 3) (g, h) ≃
        { σ : Equiv.Perm (ZMod 5) // dihedralZModHom 5 g * σ = σ * adjVertHom h } ×
        MulAction.fixedBy (ParityMatching 3) (adjEdgeHom h)) := ⟨
      { toFun := fun ⟨⟨σ, M⟩, hfix⟩ =>
          have h1 : dihedralZModHom 5 g * σ * (adjVertHom h)⁻¹ = σ := congrArg Prod.fst hfix
          have h2 : pentActMatching (adjEdgeHom h) M = M := congrArg Prod.snd hfix
          (⟨σ, by
              calc dihedralZModHom 5 g * σ
                  = (dihedralZModHom 5 g * σ * (adjVertHom h)⁻¹) * adjVertHom h := by group
                _ = σ * adjVertHom h := by rw [h1]⟩,
           ⟨M, (pentActMatching_fix_iff _ M).mp h2⟩)
        invFun := fun ⟨⟨σ, hσ⟩, ⟨M, hM⟩⟩ =>
          ⟨(σ, M), Prod.ext (by
              change dihedralZModHom 5 g * σ * (adjVertHom h)⁻¹ = σ
              rw [hσ]; group)
            ((pentActMatching_fix_iff _ M).mpr hM)⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }⟩
    rcases he with ⟨e⟩
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hperm_cnt : ∀ (g : DihedralGroup 5) (h : DihedralGroup 1),
      Fintype.card { σ : Equiv.Perm (ZMod 5) //
        dihedralZModHom 5 g * σ = σ * adjVertHom h } = adjPermCnt g h := by
    intro g h
    cases h with
    | r a =>
      have ha : a = 0 := Subsingleton.elim a 0; subst ha
      change Fintype.card { σ : Equiv.Perm (ZMod 5) // dihedralZModHom 5 g * σ = σ * 1 } = _
      have hr0 : (1 : Equiv.Perm (ZMod 5)) = dihedralZModHom 5 (DihedralGroup.r 0) :=
        (map_one _).symm
      cases g with
      | r k =>
        rcases zmod5_cases k with rfl | rfl | rfl | rfl | rfl
        · rw [← hr0]
          change Fintype.card { σ : Equiv.Perm (ZMod 5) // 1 * σ = σ * 1 } = 120
          rw [card_centralizer_one', ZMod.card]; rfl
        · exact perm_conj_empty_of_fix_card_ne' _ _ (by
            rw [hr0, card_fix_dihedralZModHom_5, card_fix_dihedralZModHom_5]; decide)
        · exact perm_conj_empty_of_fix_card_ne' _ _ (by
            rw [hr0, card_fix_dihedralZModHom_5, card_fix_dihedralZModHom_5]; decide)
        · exact perm_conj_empty_of_fix_card_ne' _ _ (by
            rw [hr0, card_fix_dihedralZModHom_5, card_fix_dihedralZModHom_5]; decide)
        · exact perm_conj_empty_of_fix_card_ne' _ _ (by
            rw [hr0, card_fix_dihedralZModHom_5, card_fix_dihedralZModHom_5]; decide)
      | sr k =>
        exact perm_conj_empty_of_fix_card_ne' _ _ (by
          rw [hr0, card_fix_dihedralZModHom_5, card_fix_dihedralZModHom_5]; dsimp only; decide)
    | sr a =>
      have ha : a = 0 := Subsingleton.elim a 0; subst ha
      change Fintype.card { σ : Equiv.Perm (ZMod 5) //
        dihedralZModHom 5 g * σ = σ * dihedralZModHom 5 (DihedralGroup.sr 0) } = _
      cases g with
      | r k =>
        rcases zmod5_cases k with rfl | rfl | rfl | rfl | rfl <;>
          exact perm_conj_empty_of_fix_card_ne' _ _ (by
            rw [card_fix_dihedralZModHom_5, card_fix_dihedralZModHom_5]; dsimp only; decide)
      | sr k =>
        rcases conj_sr0_zmod5 k with ⟨τ, hτ⟩
        rw [← conj_perm_card_eq' (dihedralZModHom 5 (DihedralGroup.sr 0)) _
          (dihedralZModHom 5 (DihedralGroup.sr 0)) _ τ 1 hτ (by simp)]
        exact card_centralizer_sr0_zmod5
  have hm_cnt : ∀ h : DihedralGroup 1,
      Fintype.card (MulAction.fixedBy (ParityMatching 3) (adjEdgeHom h)) =
        match h with | DihedralGroup.r _ => 6 | DihedralGroup.sr _ => 2 := by
    intro h
    cases h with
    | r a =>
      have h0 := card_fixedBy_r_even (n := 3) (0 : ZMod (2 * 3)) (by decide)
      have hv0 : (0 : ZMod (2 * 3)).val = 0 := rfl
      change Fintype.card (MulAction.fixedBy (ParityMatching 3) (DihedralGroup.r 0)) = 6
      rw [h0, hv0]; norm_num [Nat.factorial]
    | sr a =>
      have hs4 := card_fixedBy_sr_even_of_odd (n := 3) ⟨1, rfl⟩ (4 : ZMod (2 * 3)) (by decide)
      change Fintype.card (MulAction.fixedBy (ParityMatching 3) (DihedralGroup.sr 4)) = 2
      rw [hs4]; norm_num [Nat.factorial]
  have hsum : ∑ gh : DihedralGroup 5 × DihedralGroup 1,
      Fintype.card (MulAction.fixedBy (Equiv.Perm (ZMod 5) × ParityMatching 3) gh) = 800 := by
    rw [Fintype.sum_prod_type]
    simp only [hfix, hperm_cnt, hm_cnt, sum_dihedral5, sum_dihedral1]
    decide
  rw [hsum] at hburn
  change Fintype.card (Quotient _) = 40
  omega

end Papers.arxiv_2401_13002
