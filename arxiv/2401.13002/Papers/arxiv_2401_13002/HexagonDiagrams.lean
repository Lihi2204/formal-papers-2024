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

public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2401_13002.SidePairingOrbits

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
# Distinct Cyclic Hexagon Diagrams (49)

This module formalizes the cyclic hexagon diagram count in Section 5 (`main.tex:463`) of Philip
Todd, *Theorem Discovery Amongst Cyclic Polygons* (`arXiv:2401.13002`): combining the 3
non-isomorphic conforming side-pair patterns on 6 sides with all permutations of 6 vertices on the
circle and quotienting by rotations and reflections ($D_6$) yields exactly **49** distinct
diagrams.

## Main definitions

* `Papers.arxiv_2401_13002.Chord`, `Papers.arxiv_2401_13002.AngleDiagram`: unordered chords
  (including tangent/radius loops `s(p, p)`) and finite sets of marked chord pairs on `ZMod k`.
* `Papers.arxiv_2401_13002.dihedralZModHom`, `Papers.arxiv_2401_13002.dihedralActDiagram`:
  standard left dihedral action on `ZMod k` and induced action on `AngleDiagram k`.
* `Papers.arxiv_2401_13002.hexDiagram`, `Papers.arxiv_2401_13002.HexagonDiagram`: angle-pair
  diagrams arising from a cyclic hexagon vertex ordering and a conforming side pairing
  (`ParityMatching 3`).

## Main results

* `Papers.arxiv_2401_13002.card_hexagonDiagram_orbits`: exact count of `49` distinct cyclic
  hexagon diagrams modulo $D_6$ (`main.tex:463`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2401_13002

/-! ### Chords, angle diagrams, and dihedral symmetries -/

/-- A line determined by two vertices on the `k`-point circle (a chord `s(u, v)` for `u ≠ v`,
or the tangent/radius line `s(u, u)` at a merged vertex `u`). -/
abbrev Chord (k : ℕ) : Type := Sym2 (ZMod k)

/-- An angle-pairing diagram on `k` labelled circle vertices: a finite set of unordered pairs
of lines whose angles are marked. -/
abbrev AngleDiagram (k : ℕ) : Type := Finset (Sym2 (Chord k))

/-- Standard left dihedral action on `ZMod k`: rotation `r a` acts by `x ↦ x - a`, and
reflection `sr a` acts by `x ↦ a - x`. -/
def dihedralZModHom (k : ℕ) : DihedralGroup k →* Equiv.Perm (ZMod k) where
  toFun g := match g with
    | DihedralGroup.r a => Equiv.subRight a
    | DihedralGroup.sr a => Equiv.subLeft a
  map_one' := by
    ext x
    change x - (0 : ZMod k) = x
    simp
  map_mul' g h := by
    cases g with
    | r a =>
      cases h with
      | r b => ext x; change x - (a + b) = (x - b) - a; ring
      | sr b => ext x; change (b - a) - x = (b - x) - a; ring
    | sr a =>
      cases h with
      | r b => ext x; change (a + b) - x = a - (x - b); ring
      | sr b => ext x; change x - (b - a) = a - (b - x); ring

/-- Natural action of `DihedralGroup k` on `AngleDiagram k` induced by rotating/reflecting
circle vertex labels. -/
def dihedralActDiagram {k : ℕ} (g : DihedralGroup k) (d : AngleDiagram k) : AngleDiagram k :=
  d.image (Sym2.map (Sym2.map (dihedralZModHom k g)))

instance instMulActionDihedralDiagram (k : ℕ) : MulAction (DihedralGroup k) (AngleDiagram k) where
  smul := dihedralActDiagram
  one_smul d := by
    change dihedralActDiagram 1 d = d
    unfold dihedralActDiagram
    have hid : Sym2.map (Sym2.map (dihedralZModHom k 1)) =
        (id : Sym2 (Chord k) → Sym2 (Chord k)) := by
      funext p
      simp [map_one]
    rw [hid, Finset.image_id]
  mul_smul g h d := by
    change dihedralActDiagram (g * h) d = dihedralActDiagram g (dihedralActDiagram h d)
    unfold dihedralActDiagram
    rw [Finset.image_image]
    congr 1
    funext p
    simp [map_mul, Sym2.map_map, Function.comp_def]

/-- Action of a rotation `DihedralGroup.r a` via `dihedralZModHom k`. -/
theorem dihedralZModHom_r {k : ℕ} (a x : ZMod k) :
    dihedralZModHom k (DihedralGroup.r a) x = x - a := by rfl

/-- Action of a reflection `DihedralGroup.sr a` via `dihedralZModHom k`. -/
theorem dihedralZModHom_sr {k : ℕ} (a x : ZMod k) :
    dihedralZModHom k (DihedralGroup.sr a) x = a - x := by rfl

/-- Scalar action of `DihedralGroup k` on `AngleDiagram k` as a `Finset.image`. -/
theorem smul_angleDiagram_eq {k : ℕ} (g : DihedralGroup k) (d : AngleDiagram k) :
    g • d = d.image (Sym2.map (Sym2.map (dihedralZModHom k g))) := by rfl

/-! ### Private `ZMod 6`, orbit-quotient, and centralizer helpers -/

private lemma zmod6_cases (x : ZMod (2 * 3)) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private lemma sym2_map_mk {α β : Type*} (f : α → β) (a b : α) :
    Sym2.map f s(a, b) = s(f a, f b) := rfl

private noncomputable def orbitQuotientEquivOfFiber {G H X Y : Type*} [Group G] [Group H]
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

private lemma conj_perm_card_eq {α : Type*} [Fintype α] [DecidableEq α]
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

private lemma perm_conj_empty_of_fix_card_ne {α : Type*} [Fintype α] [DecidableEq α]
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

private lemma perm_conj_empty_of_pow_ne {α : Type*} [Fintype α] [DecidableEq α]
    (g h : Equiv.Perm α) (k : ℕ) (hg : g ^ k = 1) (hh : h ^ k ≠ 1) :
    Fintype.card { σ : Equiv.Perm α // g * σ = σ * h } = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨σ, hσ⟩ => hh ?_⟩
  have hconj : h = σ⁻¹ * g * (σ⁻¹)⁻¹ := by
    calc h = σ⁻¹ * (σ * h) := by group
      _ = σ⁻¹ * (g * σ) := by rw [← hσ]
      _ = σ⁻¹ * g * (σ⁻¹)⁻¹ := by group
  rw [hconj, conj_pow, hg]
  group

private lemma perm_conj_empty_of_pow_ne' {α : Type*} [Fintype α] [DecidableEq α]
    (g h : Equiv.Perm α) (k : ℕ) (hg : g ^ k ≠ 1) (hh : h ^ k = 1) :
    Fintype.card { σ : Equiv.Perm α // g * σ = σ * h } = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨σ, hσ⟩ => hg ?_⟩
  have hconj : g = σ * h * σ⁻¹ := by
    calc g = (g * σ) * σ⁻¹ := by group
      _ = (σ * h) * σ⁻¹ := by rw [hσ]
      _ = σ * h * σ⁻¹ := by group
  rw [hconj, conj_pow, hh]
  group

private lemma card_centralizer_one {α : Type*} [Fintype α] [DecidableEq α] :
    Fintype.card { σ : Equiv.Perm α // (1 : Equiv.Perm α) * σ = σ * 1 } =
      Nat.factorial (Fintype.card α) := by
  have he : Nonempty ({ σ : Equiv.Perm α // (1 : Equiv.Perm α) * σ = σ * 1 } ≃ Equiv.Perm α) := ⟨
    { toFun := Subtype.val
      invFun := fun σ => ⟨σ, by simp⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }⟩
  rcases he with ⟨e⟩
  rw [Fintype.card_congr e, Fintype.card_perm]

private lemma card_centralizer_r1_zmod6 :
    Fintype.card { σ : Equiv.Perm (ZMod (2 * 3)) //
      dihedralZModHom (2 * 3) (DihedralGroup.r 1) * σ =
        σ * dihedralZModHom (2 * 3) (DihedralGroup.r 1) } = 6 := by
  have he : Nonempty ({ σ : Equiv.Perm (ZMod (2 * 3)) //
      dihedralZModHom (2 * 3) (DihedralGroup.r 1) * σ =
        σ * dihedralZModHom (2 * 3) (DihedralGroup.r 1) } ≃ ZMod (2 * 3)) := ⟨
    { toFun := fun ⟨σ, _⟩ => σ 0
      invFun := fun c => ⟨Equiv.addLeft c, by
        ext x
        change c + x - 1 = c + (x - 1)
        ring⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext
        ext x
        have hstep : ∀ y : ZMod (2 * 3), σ (y - 1) = σ y - 1 := fun y =>
          (Equiv.congr_fun hσ y).symm
        have hstep' : ∀ y : ZMod (2 * 3), σ (y + 1) = σ y + 1 := fun y => by
          have := hstep (y + 1)
          rw [add_sub_cancel_right] at this
          exact eq_add_of_sub_eq this.symm
        have hnat : ∀ k : ℕ, σ (k : ZMod (2 * 3)) = σ 0 + (k : ZMod (2 * 3)) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            push_cast
            rw [hstep', ih]
            ring
        have hx := hnat x.val
        rw [ZMod.natCast_zmod_val] at hx
        exact hx.symm
      right_inv := fun c => by change c + 0 = c; simp }⟩
  rcases he with ⟨e⟩
  rw [Fintype.card_congr e, ZMod.card]

private lemma card_centralizer_r2_zmod6 :
    Fintype.card { σ : Equiv.Perm (ZMod (2 * 3)) //
      dihedralZModHom (2 * 3) (DihedralGroup.r 2) * σ =
        σ * dihedralZModHom (2 * 3) (DihedralGroup.r 2) } = 18 := by
  have he : Nonempty ({ σ : Equiv.Perm (ZMod (2 * 3)) //
      dihedralZModHom (2 * 3) (DihedralGroup.r 2) * σ =
        σ * dihedralZModHom (2 * 3) (DihedralGroup.r 2) } ≃ ZMod (2 * 3) × Fin 3) := ⟨
    { toFun := fun ⟨σ, _⟩ =>
        let d := σ 1 - σ 0
        (σ 0, ⟨d.val / 2, by have := d.val_lt; omega⟩)
      invFun := fun ⟨c₀, k⟩ =>
        let shift : ZMod (2 * 3) := ((2 * k.val : ℕ) : ZMod (2 * 3))
        let f : ZMod (2 * 3) → ZMod (2 * 3) := fun x =>
          if x.val % 2 = 0 then c₀ + x else c₀ + shift + x
        let fInv : ZMod (2 * 3) → ZMod (2 * 3) := fun y =>
          if (y - c₀).val % 2 = 0 then y - c₀ else y - c₀ - shift
        have hshift_even : shift.val % 2 = 0 := by
          simp only [shift, ZMod.val_natCast_of_lt (by omega : 2 * k.val < 2 * 3)]
          omega
        have hpar_add : ∀ a : ZMod (2 * 3), (a + shift).val % 2 = a.val % 2 := by
          intro a
          have hsp : sideParity 3 (a + shift) = sideParity 3 a := by
            rw [map_add, (sideParity_eq_zero_iff shift).mpr hshift_even, add_zero]
          by_cases ha : a.val % 2 = 0
          · rw [ha, (sideParity_eq_zero_iff _).mp (hsp.trans ((sideParity_eq_zero_iff a).mpr ha))]
          · have ha1 : a.val % 2 = 1 := by omega
            rw [ha1, (sideParity_eq_one_iff _).mp (hsp.trans ((sideParity_eq_one_iff a).mpr ha1))]
        ⟨{ toFun := f
           invFun := fInv
           left_inv := fun x => by
             dsimp only [f, fInv]
             by_cases hx : x.val % 2 = 0
             · simp only [hx, ↓reduceIte, add_sub_cancel_left]
             · simp only [hx, ↓reduceIte]
               have heq : c₀ + shift + x - c₀ = x + shift := by ring
               rw [heq, hpar_add]
               simp only [hx, ↓reduceIte]
               ring
           right_inv := fun y => by
             dsimp only [f, fInv]
             by_cases hy : (y - c₀).val % 2 = 0
             · simp only [hy, ↓reduceIte, add_sub_cancel]
             · simp only [hy, ↓reduceIte]
               have hsub : (y - c₀ - shift).val % 2 = (y - c₀).val % 2 := by
                 have h1 := hpar_add (y - c₀ - shift)
                 rw [sub_add_cancel] at h1
                 exact h1.symm
               rw [hsub]
               simp only [hy, ↓reduceIte]
               ring },
         by
           ext x
           simp only [Equiv.Perm.mul_apply, dihedralZModHom_r, Equiv.coe_fn_mk, f]
           have hpar2 : (x - 2).val % 2 = x.val % 2 := by
             rcases zmod6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
           rw [hpar2]
           split_ifs <;> ring⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        have hstep : ∀ y : ZMod (2 * 3), σ (y + 2) = σ y + 2 := fun y => by
          have := (Equiv.congr_fun hσ (y + 2)).symm
          change σ (y + 2 - 2) = σ (y + 2) - 2 at this
          rw [add_sub_cancel_right] at this
          exact eq_add_of_sub_eq this.symm
        have h2 : σ 2 = σ 0 + 2 := by simpa using hstep 0
        have h4 : σ 4 = σ 0 + 4 := by
          have := hstep 2; rw [h2] at this
          calc σ 4 = σ (2 + 2) := rfl
            _ = σ 0 + 2 + 2 := this
            _ = σ 0 + 4 := by ring
        have h3 : σ 3 = σ 1 + 2 := by
          calc σ 3 = σ (1 + 2) := rfl
            _ = σ 1 + 2 := hstep 1
        have h5 : σ 5 = σ 1 + 4 := by
          have := hstep 3; rw [h3] at this
          calc σ 5 = σ (3 + 2) := rfl
            _ = σ 1 + 2 + 2 := this
            _ = σ 1 + 4 := by ring
        have hodd_d : (σ 1 - σ 0).val % 2 = 1 := by
          have hne0 : σ 1 - σ 0 ≠ 0 := sub_ne_zero.mpr fun h =>
            (by decide : (1 : ZMod (2 * 3)) ≠ 0) (σ.injective h)
          have hne2 : σ 1 - σ 0 ≠ 2 := fun h => by
            have h12 : σ 1 = σ 2 := by rw [h2]; exact eq_add_of_sub_eq' h
            exact (by decide : (1 : ZMod (2 * 3)) ≠ 2) (σ.injective h12)
          have hne4 : σ 1 - σ 0 ≠ 4 := fun h => by
            have h14 : σ 1 = σ 4 := by rw [h4]; exact eq_add_of_sub_eq' h
            exact (by decide : (1 : ZMod (2 * 3)) ≠ 4) (σ.injective h14)
          rcases zmod6_cases (σ 1 - σ 0) with hd | hd | hd | hd | hd | hd
          · exact (hne0 hd).elim
          · rw [hd]; rfl
          · exact (hne2 hd).elim
          · rw [hd]; rfl
          · exact (hne4 hd).elim
          · rw [hd]; rfl
        have hd_eq : ((2 * ((σ 1 - σ 0).val / 2) : ℕ) : ZMod (2 * 3)) = σ 1 - σ 0 - 1 := by
          have hnat : 2 * ((σ 1 - σ 0).val / 2) + 1 = (σ 1 - σ 0).val := by omega
          have hcast : ((2 * ((σ 1 - σ 0).val / 2) : ℕ) : ZMod (2 * 3)) + 1 = σ 1 - σ 0 := by
            calc ((2 * ((σ 1 - σ 0).val / 2) : ℕ) : ZMod (2 * 3)) + 1
                = ((2 * ((σ 1 - σ 0).val / 2) + 1 : ℕ) : ZMod (2 * 3)) := by push_cast; rfl
              _ = (((σ 1 - σ 0).val : ℕ) : ZMod (2 * 3)) := by rw [hnat]
              _ = σ 1 - σ 0 := ZMod.natCast_zmod_val _
          exact eq_sub_of_add_eq hcast
        apply Subtype.ext
        ext x
        have hm0 : ((0 : ZMod (2 * 3)).val % 2 = 0) = True := by decide
        have hm1 : ((1 : ZMod (2 * 3)).val % 2 = 0) = False := by decide
        have hm2 : ((2 : ZMod (2 * 3)).val % 2 = 0) = True := by decide
        have hm3 : ((3 : ZMod (2 * 3)).val % 2 = 0) = False := by decide
        have hm4 : ((4 : ZMod (2 * 3)).val % 2 = 0) = True := by decide
        have hm5 : ((5 : ZMod (2 * 3)).val % 2 = 0) = False := by decide
        rcases zmod6_cases x with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [Equiv.coe_fn_mk]
        · dsimp only [Equiv.coe_fn_mk]
          simp only [hm1, ↓reduceIte, hd_eq]; ring
        · dsimp only [Equiv.coe_fn_mk]
          simp only [hm2, ↓reduceIte, h2]
        · dsimp only [Equiv.coe_fn_mk]
          simp only [hm3, ↓reduceIte, hd_eq, h3]; ring
        · dsimp only [Equiv.coe_fn_mk]
          simp only [hm4, ↓reduceIte, h4]
        · dsimp only [Equiv.coe_fn_mk]
          simp only [hm5, ↓reduceIte, hd_eq, h5]; ring
      right_inv := fun ⟨c₀, k⟩ => by
        apply Prod.ext
        · change (if (0 : ZMod (2 * 3)).val % 2 = 0 then c₀ + 0
            else c₀ + ((2 * k.val : ℕ) : ZMod (2 * 3)) + 0) = c₀
          simp
        · ext
          change ZMod.val ((if (1 : ZMod (2 * 3)).val % 2 = 0 then c₀ + 1
            else c₀ + ((2 * k.val : ℕ) : ZMod (2 * 3)) + 1) -
            (if (0 : ZMod (2 * 3)).val % 2 = 0 then c₀ + 0
            else c₀ + ((2 * k.val : ℕ) : ZMod (2 * 3)) + 0)) / 2 = k.val
          have hm0 : ((0 : ZMod (2 * 3)).val % 2 = 0) = True := by decide
          have hm1 : ((1 : ZMod (2 * 3)).val % 2 = 0) = False := by decide
          simp only [hm0, hm1, ↓reduceIte, add_zero]
          have hsub : c₀ + ((2 * k.val : ℕ) : ZMod (2 * 3)) + 1 - c₀ =
              ((2 * k.val + 1 : ℕ) : ZMod (2 * 3)) := by push_cast; ring
          rw [hsub, ZMod.val_natCast_of_lt (by omega : 2 * k.val + 1 < 2 * 3)]
          omega }⟩
  rcases he with ⟨e⟩
  rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card, Fintype.card_fin]

private lemma card_centralizer_r3_zmod6 :
    Fintype.card { σ : Equiv.Perm (ZMod (2 * 3)) //
      dihedralZModHom (2 * 3) (DihedralGroup.r 3) * σ =
        σ * dihedralZModHom (2 * 3) (DihedralGroup.r 3) } = 48 := by
  have hneg3 : ∀ y : ZMod (2 * 3), y - 3 = y + 3 := fun y => by
    rcases zmod6_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hadd33 : ∀ y : ZMod (2 * 3), y + 3 + 3 = y := fun y => by
    rcases zmod6_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hfold : ∀ x : ZMod (2 * 3), (x + 3).val % 3 = x.val % 3 := fun x => by
    rcases zmod6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hrec : ∀ y : ZMod (2 * 3),
      (if decide (y.val < 3) then ((y.val % 3 : ℕ) : ZMod (2 * 3))
       else ((y.val % 3 : ℕ) : ZMod (2 * 3)) + 3) = y := fun y => by
    rcases zmod6_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hlt3_add3 : ∀ y : ZMod (2 * 3), y.val < 3 → ¬(y + 3).val < 3 := fun y hy => by
    rcases zmod6_cases y with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact absurd hy (by decide)
    · exact absurd hy (by decide)
    · exact absurd hy (by decide)
  have he : Nonempty ({ σ : Equiv.Perm (ZMod (2 * 3)) //
      dihedralZModHom (2 * 3) (DihedralGroup.r 3) * σ =
        σ * dihedralZModHom (2 * 3) (DihedralGroup.r 3) } ≃
      Equiv.Perm (Fin 3) × (Fin 3 → Bool)) := ⟨
    { toFun := fun ⟨σ, hσ⟩ =>
        have hstep : ∀ x : ZMod (2 * 3), σ (x + 3) = σ x + 3 := fun x => by
          have := (Equiv.congr_fun hσ x).symm
          change σ (x - 3) = σ x - 3 at this
          simpa [hneg3] using this
        have hstep_s : ∀ x : ZMod (2 * 3), σ.symm (x + 3) = σ.symm x + 3 := fun x => by
          apply σ.injective
          rw [Equiv.apply_symm_apply, hstep, Equiv.apply_symm_apply]
        let π : Equiv.Perm (Fin 3) :=
          { toFun := fun i => ⟨(σ (i.val : ZMod (2 * 3))).val % 3, Nat.mod_lt _ (by omega)⟩
            invFun := fun j => ⟨(σ.symm (j.val : ZMod (2 * 3))).val % 3, Nat.mod_lt _ (by omega)⟩
            left_inv := fun i => by
              ext; dsimp only
              have hy : ∀ y : ZMod (2 * 3), ((y.val % 3 : ℕ) : ZMod (2 * 3)) = y ∨
                  ((y.val % 3 : ℕ) : ZMod (2 * 3)) = y + 3 := fun y => by
                rcases zmod6_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              rcases hy (σ (i.val : ZMod (2 * 3))) with h | h
              · rw [h, Equiv.symm_apply_apply, ZMod.val_natCast_of_lt (by omega : i.val < 2 * 3)]
                exact Nat.mod_eq_of_lt i.isLt
              · rw [h, hstep_s, Equiv.symm_apply_apply, hfold,
                  ZMod.val_natCast_of_lt (by omega : i.val < 2 * 3)]
                exact Nat.mod_eq_of_lt i.isLt
            right_inv := fun j => by
              ext; dsimp only
              have hy : ∀ y : ZMod (2 * 3), ((y.val % 3 : ℕ) : ZMod (2 * 3)) = y ∨
                  ((y.val % 3 : ℕ) : ZMod (2 * 3)) = y + 3 := fun y => by
                rcases zmod6_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              rcases hy (σ.symm (j.val : ZMod (2 * 3))) with h | h
              · rw [h, Equiv.apply_symm_apply, ZMod.val_natCast_of_lt (by omega : j.val < 2 * 3)]
                exact Nat.mod_eq_of_lt j.isLt
              · rw [h, hstep, Equiv.apply_symm_apply, hfold,
                  ZMod.val_natCast_of_lt (by omega : j.val < 2 * 3)]
                exact Nat.mod_eq_of_lt j.isLt }
        (π, fun i => decide ((σ (i.val : ZMod (2 * 3))).val < 3))
      invFun := fun ⟨π, sgn⟩ =>
        let v : Fin 3 → ZMod (2 * 3) := fun i =>
          if sgn i then ((π i).val : ZMod (2 * 3)) else ((π i).val : ZMod (2 * 3)) + 3
        let vInv : Fin 3 → ZMod (2 * 3) := fun j =>
          if sgn (π.symm j) then ((π.symm j).val : ZMod (2 * 3))
          else ((π.symm j).val : ZMod (2 * 3)) + 3
        let f : ZMod (2 * 3) → ZMod (2 * 3) := fun x =>
          let i : Fin 3 := ⟨x.val % 3, Nat.mod_lt _ (by omega)⟩
          if x.val < 3 then v i else v i + 3
        let fInv : ZMod (2 * 3) → ZMod (2 * 3) := fun y =>
          let j : Fin 3 := ⟨y.val % 3, Nat.mod_lt _ (by omega)⟩
          if y.val < 3 then vInv j else vInv j + 3
        have hf_val : ∀ (i : Fin 3), f (i.val : ZMod (2 * 3)) = v i ∧
            f ((i.val : ZMod (2 * 3)) + 3) = v i + 3 := by
          intro i; fin_cases i <;> exact ⟨rfl, rfl⟩
        have hfInv_val : ∀ (j : Fin 3), fInv (j.val : ZMod (2 * 3)) = vInv j ∧
            fInv ((j.val : ZMod (2 * 3)) + 3) = vInv j + 3 := by
          intro j; fin_cases j <;> exact ⟨rfl, rfl⟩
        have hdecomp : ∀ x : ZMod (2 * 3), (∃ i : Fin 3, x = (i.val : ZMod (2 * 3))) ∨
            (∃ i : Fin 3, x = (i.val : ZMod (2 * 3)) + 3) := fun x => by
          rcases zmod6_cases x with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl ⟨0, rfl⟩
          · exact Or.inl ⟨1, rfl⟩
          · exact Or.inl ⟨2, rfl⟩
          · exact Or.inr ⟨0, rfl⟩
          · exact Or.inr ⟨1, rfl⟩
          · exact Or.inr ⟨2, rfl⟩
        ⟨{ toFun := f
           invFun := fInv
           left_inv := fun x => by
             rcases hdecomp x with ⟨i, rfl⟩ | ⟨i, rfl⟩
             · rw [(hf_val i).1]; dsimp only [v]
               cases hs : sgn i
               · simp only [Bool.false_eq_true, ↓reduceIte, (hfInv_val (π i)).2, vInv,
                   Equiv.symm_apply_apply, hs, hadd33]
               · simp only [↓reduceIte, (hfInv_val (π i)).1, vInv, Equiv.symm_apply_apply, hs]
             · rw [(hf_val i).2]; dsimp only [v]
               cases hs : sgn i
               · simp only [Bool.false_eq_true, ↓reduceIte, hadd33, (hfInv_val (π i)).1, vInv,
                   Equiv.symm_apply_apply, hs]
               · simp only [↓reduceIte, (hfInv_val (π i)).2, vInv, Equiv.symm_apply_apply, hs]
           right_inv := fun y => by
             rcases hdecomp y with ⟨j, rfl⟩ | ⟨j, rfl⟩
             · rw [(hfInv_val j).1]; dsimp only [vInv]
               cases hs : sgn (π.symm j)
               · simp only [Bool.false_eq_true, ↓reduceIte, (hf_val (π.symm j)).2, v,
                   Equiv.apply_symm_apply, hs, hadd33]
               · simp only [↓reduceIte, (hf_val (π.symm j)).1, v, Equiv.apply_symm_apply, hs]
             · rw [(hfInv_val j).2]; dsimp only [vInv]
               cases hs : sgn (π.symm j)
               · simp only [Bool.false_eq_true, ↓reduceIte, hadd33, (hf_val (π.symm j)).1, v,
                   Equiv.apply_symm_apply, hs]
               · simp only [↓reduceIte, (hf_val (π.symm j)).2, v, Equiv.apply_symm_apply, hs] },
         by
           ext x
           simp only [Equiv.Perm.mul_apply, dihedralZModHom_r, Equiv.coe_fn_mk, hneg3]
           rcases hdecomp x with ⟨i, rfl⟩ | ⟨i, rfl⟩
           · rw [(hf_val i).1, (hf_val i).2]
           · rw [(hf_val i).2, hadd33, hadd33, (hf_val i).1]⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        have hstep : ∀ x : ZMod (2 * 3), σ (x + 3) = σ x + 3 := fun x => by
          have := (Equiv.congr_fun hσ x).symm
          change σ (x - 3) = σ x - 3 at this
          simpa [hneg3] using this
        apply Subtype.ext
        ext x
        rcases zmod6_cases x with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hrec (σ 0)
        · exact hrec (σ 1)
        · exact hrec (σ 2)
        · change (if decide ((σ 0).val < 3) then (((σ 0).val % 3 : ℕ) : ZMod (2 * 3))
            else (((σ 0).val % 3 : ℕ) : ZMod (2 * 3)) + 3) + 3 = σ 3
          rw [hrec (σ 0), ← hstep 0]; rfl
        · change (if decide ((σ 1).val < 3) then (((σ 1).val % 3 : ℕ) : ZMod (2 * 3))
            else (((σ 1).val % 3 : ℕ) : ZMod (2 * 3)) + 3) + 3 = σ 4
          rw [hrec (σ 1), ← hstep 1]; rfl
        · change (if decide ((σ 2).val < 3) then (((σ 2).val % 3 : ℕ) : ZMod (2 * 3))
            else (((σ 2).val % 3 : ℕ) : ZMod (2 * 3)) + 3) + 3 = σ 5
          rw [hrec (σ 2), ← hstep 2]; rfl
      right_inv := fun ⟨π, sgn⟩ => by
        apply Prod.ext
        · ext i
          have hstep : ∀ j : Fin 3,
              (if sgn j then ((π j).val : ZMod (2 * 3))
               else ((π j).val : ZMod (2 * 3)) + 3).val % 3 = (π j).val := fun j => by
            cases sgn j
            · simp only [Bool.false_eq_true, ↓reduceIte, hfold,
                ZMod.val_natCast_of_lt (by omega : (π j).val < 2 * 3)]
              exact Nat.mod_eq_of_lt (π j).isLt
            · simp only [↓reduceIte, ZMod.val_natCast_of_lt (by omega : (π j).val < 2 * 3)]
              exact Nat.mod_eq_of_lt (π j).isLt
          fin_cases i
          · exact hstep 0
          · exact hstep 1
          · exact hstep 2
        · funext i
          have hstep : ∀ j : Fin 3,
              decide ((if sgn j then ((π j).val : ZMod (2 * 3))
                else ((π j).val : ZMod (2 * 3)) + 3).val < 3) = sgn j := fun j => by
            cases sgn j
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact decide_eq_false (hlt3_add3 _
                (by rw [ZMod.val_natCast_of_lt (by omega : (π j).val < 2 * 3)]; exact (π j).isLt))
            · simp only [↓reduceIte, ZMod.val_natCast_of_lt (by omega : (π j).val < 2 * 3)]
              exact decide_eq_true (π j).isLt
          fin_cases i
          · exact hstep 0
          · exact hstep 1
          · exact hstep 2 }⟩
  rcases he with ⟨e⟩
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num [Nat.factorial]

private def sr0ZMod6Fun (b0 bp s1 s2 : Bool) (x : ZMod (2 * 3)) : ZMod (2 * 3) :=
  let v0 : ZMod (2 * 3) := if b0 then 0 else 3
  let v3 : ZMod (2 * 3) := if b0 then 3 else 0
  let v1 : ZMod (2 * 3) := if bp then (if s1 then 1 else 5) else (if s1 then 2 else 4)
  let v2 : ZMod (2 * 3) := if bp then (if s2 then 2 else 4) else (if s2 then 1 else 5)
  match x.val with
  | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => -v2 | _ => -v1

private def sr0ZMod6Inv (b0 bp s1 s2 : Bool) (y : ZMod (2 * 3)) : ZMod (2 * 3) :=
  match y.val with
  | 0 => if b0 then 0 else 3
  | 3 => if b0 then 3 else 0
  | 1 => if bp then (if s1 then 1 else 5) else (if s2 then 2 else 4)
  | 5 => if bp then (if s1 then 5 else 1) else (if s2 then 4 else 2)
  | 2 => if bp then (if s2 then 2 else 4) else (if s1 then 1 else 5)
  | _ => if bp then (if s2 then 4 else 2) else (if s1 then 5 else 1)

private lemma sr0ZMod6_left_inv :
    ∀ b0 bp s1 s2 : Bool, ∀ x : ZMod (2 * 3),
      sr0ZMod6Inv b0 bp s1 s2 (sr0ZMod6Fun b0 bp s1 s2 x) = x := by decide

private lemma sr0ZMod6_right_inv :
    ∀ b0 bp s1 s2 : Bool, ∀ y : ZMod (2 * 3),
      sr0ZMod6Fun b0 bp s1 s2 (sr0ZMod6Inv b0 bp s1 s2 y) = y := by decide

private lemma sr0ZMod6_neg :
    ∀ b0 bp s1 s2 : Bool, ∀ x : ZMod (2 * 3),
      -sr0ZMod6Fun b0 bp s1 s2 x = sr0ZMod6Fun b0 bp s1 s2 (-x) := by decide

private lemma card_centralizer_sr0_zmod6 :
    Fintype.card { σ : Equiv.Perm (ZMod (2 * 3)) //
      dihedralZModHom (2 * 3) (DihedralGroup.sr 0) * σ =
        σ * dihedralZModHom (2 * 3) (DihedralGroup.sr 0) } = 16 := by
  have he : Nonempty ({ σ : Equiv.Perm (ZMod (2 * 3)) //
      dihedralZModHom (2 * 3) (DihedralGroup.sr 0) * σ =
        σ * dihedralZModHom (2 * 3) (DihedralGroup.sr 0) } ≃
      Bool × Bool × Bool × Bool) := ⟨
    { toFun := fun ⟨σ, _⟩ =>
        (decide (σ 0 = 0),
         decide (σ 1 = 1 ∨ σ 1 = 5),
         decide (σ 1 = 1 ∨ σ 1 = 2),
         decide (σ 2 = 2 ∨ σ 2 = 1))
      invFun := fun ⟨b0, bp, s1, s2⟩ =>
        ⟨⟨sr0ZMod6Fun b0 bp s1 s2, sr0ZMod6Inv b0 bp s1 s2,
          sr0ZMod6_left_inv b0 bp s1 s2, sr0ZMod6_right_inv b0 bp s1 s2⟩,
         by
           ext x
           change 0 - sr0ZMod6Fun b0 bp s1 s2 x = sr0ZMod6Fun b0 bp s1 s2 (0 - x)
           simpa using sr0ZMod6_neg b0 bp s1 s2 x⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        have hneg : ∀ x : ZMod (2 * 3), σ (-x) = -σ x := fun x => by
          have := (Equiv.congr_fun hσ x).symm
          simpa [Equiv.Perm.mul_apply, dihedralZModHom_sr] using this
        have hfix0 : σ 0 = 0 ∨ σ 0 = 3 := by
          have h := hneg 0; rw [neg_zero] at h
          rcases zmod6_cases (σ 0) with hy | hy | hy | hy | hy | hy
          · exact Or.inl hy
          · exfalso; rw [hy] at h; exact (by decide : (1 : ZMod (2 * 3)) ≠ -1) h
          · exfalso; rw [hy] at h; exact (by decide : (2 : ZMod (2 * 3)) ≠ -2) h
          · exact Or.inr hy
          · exfalso; rw [hy] at h; exact (by decide : (4 : ZMod (2 * 3)) ≠ -4) h
          · exfalso; rw [hy] at h; exact (by decide : (5 : ZMod (2 * 3)) ≠ -5) h
        have hfix3 : σ 3 = 0 ∨ σ 3 = 3 := by
          have h := hneg 3
          have h33 : (-3 : ZMod (2 * 3)) = 3 := rfl
          rw [h33] at h
          rcases zmod6_cases (σ 3) with hy | hy | hy | hy | hy | hy
          · exact Or.inl hy
          · exfalso; rw [hy] at h; exact (by decide : (1 : ZMod (2 * 3)) ≠ -1) h
          · exfalso; rw [hy] at h; exact (by decide : (2 : ZMod (2 * 3)) ≠ -2) h
          · exact Or.inr hy
          · exfalso; rw [hy] at h; exact (by decide : (4 : ZMod (2 * 3)) ≠ -4) h
          · exfalso; rw [hy] at h; exact (by decide : (5 : ZMod (2 * 3)) ≠ -5) h
        have hne03 : σ 0 ≠ σ 3 := fun h => (by decide : (0 : ZMod (2 * 3)) ≠ 3) (σ.injective h)
        have h3_val : σ 3 = if σ 0 = 0 then 3 else 0 := by
          rcases hfix0 with h0 | h0 <;> rcases hfix3 with h3 | h3
          · exact (hne03 (h0.trans h3.symm)).elim
          · simp [h0, h3]
          · rw [h0, h3]; decide
          · exact (hne03 (h0.trans h3.symm)).elim
        have hne_fix : ∀ x : ZMod (2 * 3), x ≠ 0 → x ≠ 3 → σ x ≠ 0 ∧ σ x ≠ 3 := by
          intro x hx0 hx3
          rcases hfix0 with h0 | h0 <;> rcases hfix3 with h3 | h3
          · exact (hne03 (h0.trans h3.symm)).elim
          · exact ⟨fun h => hx0 (σ.injective (h.trans h0.symm)),
              fun h => hx3 (σ.injective (h.trans h3.symm))⟩
          · exact ⟨fun h => hx3 (σ.injective (h.trans h3.symm)),
              fun h => hx0 (σ.injective (h.trans h0.symm))⟩
          · exact (hne03 (h0.trans h3.symm)).elim
        have h1_cases : σ 1 = 1 ∨ σ 1 = 5 ∨ σ 1 = 2 ∨ σ 1 = 4 := by
          have ⟨h10, h13⟩ := hne_fix 1 (by decide) (by decide)
          rcases zmod6_cases (σ 1) with hy | hy | hy | hy | hy | hy
          · exact (h10 hy).elim
          · exact Or.inl hy
          · exact Or.inr (Or.inr (Or.inl hy))
          · exact (h13 hy).elim
          · exact Or.inr (Or.inr (Or.inr hy))
          · exact Or.inr (Or.inl hy)
        have h2_cases : σ 2 = 1 ∨ σ 2 = 5 ∨ σ 2 = 2 ∨ σ 2 = 4 := by
          have ⟨h20, h23⟩ := hne_fix 2 (by decide) (by decide)
          rcases zmod6_cases (σ 2) with hy | hy | hy | hy | hy | hy
          · exact (h20 hy).elim
          · exact Or.inl hy
          · exact Or.inr (Or.inr (Or.inl hy))
          · exact (h23 hy).elim
          · exact Or.inr (Or.inr (Or.inr hy))
          · exact Or.inr (Or.inl hy)
        have h12_ne : σ 1 ≠ σ 2 := fun h => (by decide : (1 : ZMod (2 * 3)) ≠ 2) (σ.injective h)
        have h12_nneg : σ 1 ≠ -σ 2 := fun h => by
          rw [← hneg] at h
          exact (by decide : (1 : ZMod (2 * 3)) ≠ -2) (σ.injective h)
        have h4 : σ 4 = -σ 2 := by change σ (-2) = -σ 2; exact hneg 2
        have h5 : σ 5 = -σ 1 := by change σ (-1) = -σ 1; exact hneg 1
        have hstep : ∀ (a0 a1 a2 : ZMod (2 * 3)),
            (a0 = 0 ∨ a0 = 3) → (a1 = 1 ∨ a1 = 5 ∨ a1 = 2 ∨ a1 = 4) →
            (a2 = 1 ∨ a2 = 5 ∨ a2 = 2 ∨ a2 = 4) → a1 ≠ a2 → a1 ≠ -a2 →
            sr0ZMod6Fun (decide (a0 = 0)) (decide (a1 = 1 ∨ a1 = 5))
              (decide (a1 = 1 ∨ a1 = 2)) (decide (a2 = 2 ∨ a2 = 1)) 0 = a0 ∧
            sr0ZMod6Fun (decide (a0 = 0)) (decide (a1 = 1 ∨ a1 = 5))
              (decide (a1 = 1 ∨ a1 = 2)) (decide (a2 = 2 ∨ a2 = 1)) 1 = a1 ∧
            sr0ZMod6Fun (decide (a0 = 0)) (decide (a1 = 1 ∨ a1 = 5))
              (decide (a1 = 1 ∨ a1 = 2)) (decide (a2 = 2 ∨ a2 = 1)) 2 = a2 ∧
            sr0ZMod6Fun (decide (a0 = 0)) (decide (a1 = 1 ∨ a1 = 5))
              (decide (a1 = 1 ∨ a1 = 2)) (decide (a2 = 2 ∨ a2 = 1)) 3 =
              (if a0 = 0 then 3 else 0) ∧
            sr0ZMod6Fun (decide (a0 = 0)) (decide (a1 = 1 ∨ a1 = 5))
              (decide (a1 = 1 ∨ a1 = 2)) (decide (a2 = 2 ∨ a2 = 1)) 4 = -a2 ∧
            sr0ZMod6Fun (decide (a0 = 0)) (decide (a1 = 1 ∨ a1 = 5))
              (decide (a1 = 1 ∨ a1 = 2)) (decide (a2 = 2 ∨ a2 = 1)) 5 = -a1 := by
          intro a0 a1 a2 ha0 ha1 ha2 hne1 hne2
          rcases ha0 with rfl | rfl <;>
            rcases ha1 with rfl | rfl | rfl | rfl <;>
            rcases ha2 with rfl | rfl | rfl | rfl <;>
            first | exact (hne1 rfl).elim | exact (hne2 rfl).elim | decide
        have hall := hstep (σ 0) (σ 1) (σ 2) hfix0 h1_cases h2_cases h12_ne h12_nneg
        apply Subtype.ext
        ext x
        rcases zmod6_cases x with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hall.1
        · exact hall.2.1
        · exact hall.2.2.1
        · rw [h3_val]; exact hall.2.2.2.1
        · rw [h4]; exact hall.2.2.2.2.1
        · rw [h5]; exact hall.2.2.2.2.2
      right_inv := fun ⟨b0, bp, s1, s2⟩ => by
        have h : ∀ a b c d : Bool,
            (decide (sr0ZMod6Fun a b c d 0 = 0),
             decide (sr0ZMod6Fun a b c d 1 = 1 ∨ sr0ZMod6Fun a b c d 1 = 5),
             decide (sr0ZMod6Fun a b c d 1 = 1 ∨ sr0ZMod6Fun a b c d 1 = 2),
             decide (sr0ZMod6Fun a b c d 2 = 2 ∨ sr0ZMod6Fun a b c d 2 = 1)) =
            (a, b, c, d) := by decide
        exact h b0 bp s1 s2 }⟩
  rcases he with ⟨e⟩
  rw [Fintype.card_congr e]
  decide

/-! ### Cyclic hexagon diagrams and the exact count of 49 (`main.tex:463`) -/

/-- The angle-pairing diagram of a cyclic hexagon with vertex ordering `σ : Equiv.Perm (ZMod 6)`
and conforming side pairing `M : ParityMatching 3`: the 3 unordered pairs of side chords
`s(s(σ i, σ (i + 1)), s(σ (M.mate i), σ (M.mate i + 1)))`. -/
def hexDiagram (σ : Equiv.Perm (ZMod (2 * 3))) (M : ParityMatching 3) : AngleDiagram (2 * 3) :=
  Finset.univ.image fun i : ZMod (2 * 3) =>
    s(s(σ i, σ (i + 1)), s(σ (M.mate i), σ (M.mate i + 1)))

/-- A cyclic hexagon angle-pairing diagram (`main.tex:463`). -/
@[ext]
structure HexagonDiagram where
  /-- The set of marked chord pairs. -/
  diagram : AngleDiagram (2 * 3)
  /-- Witness that the diagram comes from a vertex ordering and conforming side pairing. -/
  exists_rep : ∃ σ M, hexDiagram σ M = diagram

private lemma dihedralActDiagram_hexDiagram (g : DihedralGroup (2 * 3))
    (σ : Equiv.Perm (ZMod (2 * 3))) (M : ParityMatching 3) :
    g • hexDiagram σ M = hexDiagram (dihedralZModHom (2 * 3) g * σ) M := by
  change dihedralActDiagram g (hexDiagram σ M) = _
  unfold dihedralActDiagram hexDiagram
  rw [Finset.image_image]
  congr 1

instance instMulActionHexagonDiagram : MulAction (DihedralGroup (2 * 3)) HexagonDiagram where
  smul g d := ⟨g • d.diagram, by
    rcases d.exists_rep with ⟨σ, M, hσM⟩
    exact ⟨dihedralZModHom (2 * 3) g * σ, M, by rw [← dihedralActDiagram_hexDiagram, hσM]⟩⟩
  one_smul d := HexagonDiagram.ext (one_smul _ d.diagram)
  mul_smul g h d := HexagonDiagram.ext (mul_smul g h d.diagram)

private def edgeOfVertex6 : DihedralGroup (2 * 3) →* DihedralGroup (2 * 3) where
  toFun g := match g with
    | DihedralGroup.r a => DihedralGroup.r a
    | DihedralGroup.sr a => DihedralGroup.sr (a - 1)
  map_one' := rfl
  map_mul' g h := by
    cases g <;> cases h <;> simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr] <;> ring

private lemma edgeOfVertex6_chord (h : DihedralGroup (2 * 3)) (i : ZMod (2 * 3)) :
    s(dihedralZModHom (2 * 3) h i, dihedralZModHom (2 * 3) h (i + 1)) =
      s(dihedralZModHom (2 * 3) (edgeOfVertex6 h) i,
        dihedralZModHom (2 * 3) (edgeOfVertex6 h) i + 1) := by
  cases h with
  | r a =>
    change s(i - a, i + 1 - a) = s(i - a, i - a + 1)
    congr 1; ring
  | sr a =>
    change s(a - i, a - (i + 1)) = s(a - 1 - i, a - 1 - i + 1)
    rw [Sym2.eq_swap]
    congr 1 <;> ring

private lemma sideParity_dihedralZModHom_ne (g : DihedralGroup (2 * 3)) (x y : ZMod (2 * 3)) :
    sideParity 3 (dihedralZModHom (2 * 3) g x) ≠ sideParity 3 (dihedralZModHom (2 * 3) g y) ↔
      sideParity 3 x ≠ sideParity 3 y := by
  cases g with
  | r k =>
    simp only [dihedralZModHom_r, map_sub, ne_eq, sub_left_inj]
  | sr k =>
    simp only [dihedralZModHom_sr, map_sub, ne_eq, sub_right_inj]

private def hexActMatching (g : DihedralGroup (2 * 3)) (M : ParityMatching 3) :
    ParityMatching 3 where
  mate x := dihedralZModHom (2 * 3) g (M.mate ((dihedralZModHom (2 * 3) g)⁻¹ x))
  involutive x := by
    dsimp only
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply, M.involutive, Equiv.apply_symm_apply]
  parity_flip x := by
    have h1 := M.parity_flip ((dihedralZModHom (2 * 3) g)⁻¹ x)
    have h2 := (sideParity_dihedralZModHom_ne g (M.mate ((dihedralZModHom (2 * 3) g)⁻¹ x))
      ((dihedralZModHom (2 * 3) g)⁻¹ x)).mpr h1
    simpa [Equiv.Perm.inv_def] using h2

private lemma hexActMatching_fix_iff (g : DihedralGroup (2 * 3)) (M : ParityMatching 3) :
    hexActMatching g M = M ↔ M ∈ MulAction.fixedBy (ParityMatching 3) g := by
  cases g with
  | r k =>
    rw [mem_fixedBy_r_iff]
    constructor
    · intro h x
      have hx := congrFun (congrArg ParityMatching.mate h) x
      have hinv : (dihedralZModHom (2 * 3) (DihedralGroup.r k))⁻¹ x = x + k := by
        rw [← map_inv]; change x - (-k) = x + k; ring
      change M.mate ((dihedralZModHom (2 * 3) (DihedralGroup.r k))⁻¹ x) - k = M.mate x at hx
      rw [hinv] at hx
      exact eq_add_of_sub_eq hx
    · intro h
      ext x
      have hinv : (dihedralZModHom (2 * 3) (DihedralGroup.r k))⁻¹ x = x + k := by
        rw [← map_inv]; change x - (-k) = x + k; ring
      change M.mate ((dihedralZModHom (2 * 3) (DihedralGroup.r k))⁻¹ x) - k = M.mate x
      rw [hinv, h x, add_sub_cancel_right]
  | sr k =>
    rw [mem_fixedBy_sr_iff]
    constructor
    · intro h x
      have hx := congrFun (congrArg ParityMatching.mate h) x
      have hinv : (dihedralZModHom (2 * 3) (DihedralGroup.sr k))⁻¹ x = k - x := by
        rw [← map_inv]; rfl
      change k - M.mate ((dihedralZModHom (2 * 3) (DihedralGroup.sr k))⁻¹ x) = M.mate x at hx
      rw [hinv] at hx
      exact eq_sub_of_add_eq (by rw [add_comm]; exact (eq_add_of_sub_eq hx).symm)
    · intro h
      ext x
      have hinv : (dihedralZModHom (2 * 3) (DihedralGroup.sr k))⁻¹ x = k - x := by
        rw [← map_inv]; rfl
      change k - M.mate ((dihedralZModHom (2 * 3) (DihedralGroup.sr k))⁻¹ x) = M.mate x
      rw [hinv, h x, sub_sub_cancel]

private local instance instHexProdMulAction :
    MulAction (DihedralGroup (2 * 3) × DihedralGroup (2 * 3))
      (Equiv.Perm (ZMod (2 * 3)) × ParityMatching 3) where
  smul gh x :=
    (dihedralZModHom (2 * 3) gh.1 * x.1 * (dihedralZModHom (2 * 3) gh.2)⁻¹,
     hexActMatching (edgeOfVertex6 gh.2) x.2)
  one_smul x := by
    apply Prod.ext
    · change dihedralZModHom (2 * 3) 1 * x.1 * (dihedralZModHom (2 * 3) 1)⁻¹ = x.1
      simp [map_one]
    · ext i
      change dihedralZModHom (2 * 3) (edgeOfVertex6 1)
        (x.2.mate ((dihedralZModHom (2 * 3) (edgeOfVertex6 1))⁻¹ i)) = x.2.mate i
      simp [map_one]
  mul_smul g h x := by
    apply Prod.ext
    · change dihedralZModHom (2 * 3) (g.1 * h.1) * x.1 *
          (dihedralZModHom (2 * 3) (g.2 * h.2))⁻¹ =
        dihedralZModHom (2 * 3) g.1 *
          (dihedralZModHom (2 * 3) h.1 * x.1 * (dihedralZModHom (2 * 3) h.2)⁻¹) *
          (dihedralZModHom (2 * 3) g.2)⁻¹
      simp only [map_mul, mul_inv_rev, mul_assoc]
    · ext i
      change dihedralZModHom (2 * 3) (edgeOfVertex6 (g.2 * h.2))
          (x.2.mate ((dihedralZModHom (2 * 3) (edgeOfVertex6 (g.2 * h.2)))⁻¹ i)) =
        dihedralZModHom (2 * 3) (edgeOfVertex6 g.2)
          (dihedralZModHom (2 * 3) (edgeOfVertex6 h.2)
            (x.2.mate ((dihedralZModHom (2 * 3) (edgeOfVertex6 h.2))⁻¹
              ((dihedralZModHom (2 * 3) (edgeOfVertex6 g.2))⁻¹ i))))
      simp only [map_mul, mul_inv_rev, Equiv.Perm.mul_apply]

private lemma hexDiagram_smul (g h : DihedralGroup (2 * 3))
    (σ : Equiv.Perm (ZMod (2 * 3))) (M : ParityMatching 3) :
    hexDiagram (dihedralZModHom (2 * 3) g * σ * (dihedralZModHom (2 * 3) h)⁻¹)
        (hexActMatching (edgeOfVertex6 h) M) =
      g • hexDiagram σ M := by
  rw [dihedralActDiagram_hexDiagram]
  set σ' := dihedralZModHom (2 * 3) g * σ
  set eh := dihedralZModHom (2 * 3) (edgeOfVertex6 h)
  have hchord : ∀ i : ZMod (2 * 3),
      s((σ' * (dihedralZModHom (2 * 3) h)⁻¹) (eh i),
        (σ' * (dihedralZModHom (2 * 3) h)⁻¹) (eh i + 1)) =
        s(σ' i, σ' (i + 1)) := by
    intro i
    have hc := congrArg (Sym2.map (σ' * (dihedralZModHom (2 * 3) h)⁻¹)) (edgeOfVertex6_chord h i)
    rw [sym2_map_mk, sym2_map_mk] at hc
    have h1 : (σ' * (dihedralZModHom (2 * 3) h)⁻¹) (dihedralZModHom (2 * 3) h i) = σ' i := by
      simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    have h2 : (σ' * (dihedralZModHom (2 * 3) h)⁻¹) (dihedralZModHom (2 * 3) h (i + 1)) =
        σ' (i + 1) := by
      simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    rw [h1, h2] at hc
    exact hc.symm
  unfold hexDiagram
  ext p
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨eh⁻¹ j, ?_⟩
    have hj : eh (eh⁻¹ j) = j := Equiv.apply_symm_apply eh j
    have hmate : (hexActMatching (edgeOfVertex6 h) M).mate j = eh (M.mate (eh⁻¹ j)) := rfl
    rw [hmate, ← hj, hchord, hchord]
    simp only [hj]
  · rintro ⟨i, rfl⟩
    refine ⟨eh i, ?_⟩
    have hmate : (hexActMatching (edgeOfVertex6 h) M).mate (eh i) = eh (M.mate i) := by
      change eh (M.mate (eh⁻¹ (eh i))) = eh (M.mate i)
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rw [hmate, hchord, hchord]

private lemma hexDiagram_edges_eq {σ₁ σ₂ : Equiv.Perm (ZMod (2 * 3))} {M₁ M₂ : ParityMatching 3}
    (h : hexDiagram σ₁ M₁ = hexDiagram σ₂ M₂) :
    ∀ i : ZMod (2 * 3), ∃ j : ZMod (2 * 3), s(σ₂ i, σ₂ (i + 1)) = s(σ₁ j, σ₁ (j + 1)) := by
  intro i
  have hmem : s(s(σ₂ i, σ₂ (i + 1)), s(σ₂ (M₂.mate i), σ₂ (M₂.mate i + 1))) ∈ hexDiagram σ₁ M₁ := by
    rw [h]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [hexDiagram, Finset.mem_image] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [Sym2.eq_iff] at hj
  rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact ⟨j, h1.symm⟩
  · exact ⟨M₁.mate j, h2.symm⟩

private lemma hexDiagram_fiber {σ₁ σ₂ : Equiv.Perm (ZMod (2 * 3))} {M₁ M₂ : ParityMatching 3}
    (h : hexDiagram σ₁ M₁ = hexDiagram σ₂ M₂) :
    ∃ g : DihedralGroup (2 * 3),
      σ₁ * (dihedralZModHom (2 * 3) g)⁻¹ = σ₂ ∧ hexActMatching (edgeOfVertex6 g) M₁ = M₂ := by
  have hedges := hexDiagram_edges_eq h
  set τ := σ₁.symm * σ₂
  have hτ_adj : ∀ i : ZMod (2 * 3), τ (i + 1) = τ i + 1 ∨ τ (i + 1) = τ i - 1 := by
    intro i
    rcases hedges i with ⟨j, hj⟩
    have hc := congrArg (Sym2.map σ₁.symm) hj
    rw [sym2_map_mk, sym2_map_mk, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hc
    rw [Sym2.eq_iff] at hc
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; change τ i = j at h1; change τ (i + 1) = j + 1 at h2; rw [h1, h2]
    · right; change τ i = j + 1 at h1; change τ (i + 1) = j at h2; rw [h1, h2]; ring
  have hτ_form : ∃ g : DihedralGroup (2 * 3), τ = (dihedralZModHom (2 * 3) g)⁻¹ := by
    have hstep0 := hτ_adj 0
    have hnext : ∀ (s : ZMod (2 * 3)) (_ : s = 1 ∨ s = -1) (i : ZMod (2 * 3)),
        τ (i + 1) = τ i + s → τ (i + 2) = τ (i + 1) + s := by
      intro s hs i hi
      have h2eq : i + 1 + 1 = i + 2 := by ring
      rcases hτ_adj (i + 1) with hplus | hminus
      · rw [h2eq] at hplus
        rcases hs with rfl | rfl
        · exact hplus
        · exfalso
          have heq : τ (i + 2) = τ i := by rw [hplus, hi]; ring
          have h20 : (i + 2 : ZMod (2 * 3)) ≠ i := fun h2 =>
            (by decide : (2 : ZMod (2 * 3)) ≠ 0) (by
              have := congrArg (fun t => t - i) h2; simpa using this)
          exact h20 (τ.injective heq)
      · rw [h2eq] at hminus
        rcases hs with rfl | rfl
        · exfalso
          have heq : τ (i + 2) = τ i := by rw [hminus, hi]; ring
          have h20 : (i + 2 : ZMod (2 * 3)) ≠ i := fun h2 =>
            (by decide : (2 : ZMod (2 * 3)) ≠ 0) (by
              have := congrArg (fun t => t - i) h2; simpa using this)
          exact h20 (τ.injective heq)
        · rw [sub_eq_add_neg] at hminus; exact hminus
    rcases hstep0 with h1 | h1
    · refine ⟨DihedralGroup.r (τ 0), ?_⟩
      have hall : ∀ k : ℕ, τ (k : ZMod (2 * 3)) = τ 0 + (k : ZMod (2 * 3)) := by
        have hstep : ∀ k : ℕ, τ ((k + 1 : ℕ) : ZMod (2 * 3)) = τ (k : ZMod (2 * 3)) + 1 := by
          intro k
          induction k with
          | zero => simpa using h1
          | succ k ih =>
            have hcast : ((k + 1 + 1 : ℕ) : ZMod (2 * 3)) = ((k : ℕ) : ZMod (2 * 3)) + 2 := by
              push_cast; ring
            have hcast1 : ((k + 1 : ℕ) : ZMod (2 * 3)) = ((k : ℕ) : ZMod (2 * 3)) + 1 := by
              push_cast; rfl
            rw [hcast, hcast1]
            exact hnext 1 (Or.inl rfl) (k : ZMod (2 * 3)) (by rwa [← hcast1])
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [hstep k, ih]; push_cast; ring
      ext x
      have hx := hall x.val
      rw [ZMod.natCast_zmod_val] at hx
      rw [hx]
      have hinv : (dihedralZModHom (2 * 3) (DihedralGroup.r (τ 0)))⁻¹ =
          dihedralZModHom (2 * 3) (DihedralGroup.r (-τ 0)) := by
        rw [← map_inv]; rfl
      rw [hinv]
      change τ 0 + x = x - (-τ 0)
      ring
    · refine ⟨DihedralGroup.sr (τ 0), ?_⟩
      have hall : ∀ k : ℕ, τ (k : ZMod (2 * 3)) = τ 0 - (k : ZMod (2 * 3)) := by
        have hstep : ∀ k : ℕ, τ ((k + 1 : ℕ) : ZMod (2 * 3)) = τ (k : ZMod (2 * 3)) - 1 := by
          intro k
          induction k with
          | zero => simpa using h1
          | succ k ih =>
            have hcast : ((k + 1 + 1 : ℕ) : ZMod (2 * 3)) = ((k : ℕ) : ZMod (2 * 3)) + 2 := by
              push_cast; ring
            have hcast1 : ((k + 1 : ℕ) : ZMod (2 * 3)) = ((k : ℕ) : ZMod (2 * 3)) + 1 := by
              push_cast; rfl
            rw [hcast, hcast1]
            have hstep' := hnext (-1) (Or.inr rfl) (k : ZMod (2 * 3))
              (by rw [← hcast1, ih]; ring)
            simpa [sub_eq_add_neg] using hstep'
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [hstep k, ih]; push_cast; ring
      ext x
      have hx := hall x.val
      rw [ZMod.natCast_zmod_val] at hx
      rw [hx]
      have hinv : (dihedralZModHom (2 * 3) (DihedralGroup.sr (τ 0)))⁻¹ =
          dihedralZModHom (2 * 3) (DihedralGroup.sr (τ 0)) := by
        rw [← map_inv]; rfl
      rw [hinv]; rfl
  rcases hτ_form with ⟨g, hg⟩
  have hσ_eq : σ₁ * (dihedralZModHom (2 * 3) g)⁻¹ = σ₂ := by
    rw [← hg]; ext x; simp [τ]
  refine ⟨g, hσ_eq, ?_⟩
  have hdiag : hexDiagram σ₂ (hexActMatching (edgeOfVertex6 g) M₁) = hexDiagram σ₂ M₂ := by
    have hsm := hexDiagram_smul 1 g σ₁ M₁
    simp only [map_one, one_mul, one_smul] at hsm
    rw [hσ_eq] at hsm
    rw [hsm, h]
  have hedge_inj : Function.Injective (fun i : ZMod (2 * 3) => s(σ₂ i, σ₂ (i + 1))) := by
    intro a b hab
    have hc := congrArg (Sym2.map σ₂.symm) hab
    rw [sym2_map_mk, sym2_map_mk, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hc
    rw [Sym2.eq_iff] at hc
    rcases hc with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have h2eq : (a : ZMod (2 * 3)) = a + 2 := by
        calc a = b + 1 := h1
          _ = (a + 1) + 1 := by rw [← h2]
          _ = a + 2 := by ring
      have : (0 : ZMod (2 * 3)) = 2 := by
        have := congrArg (fun t => t - a) h2eq
        simpa using this
      exact (by decide : (0 : ZMod (2 * 3)) ≠ 2) this
  ext i
  set M₁' := hexActMatching (edgeOfVertex6 g) M₁
  have hmem : s(s(σ₂ i, σ₂ (i + 1)), s(σ₂ (M₁'.mate i), σ₂ (M₁'.mate i + 1))) ∈
      hexDiagram σ₂ M₂ := by
    rw [← hdiag]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [hexDiagram, Finset.mem_image] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [Sym2.eq_iff] at hj
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hij : j = i := hedge_inj h1
    subst hij
    exact (hedge_inj h2).symm
  · have hmj : M₂.mate j = i := hedge_inj h2
    have hij : j = M₂.mate i := by rw [← hmj, M₂.involutive]
    rw [← hij]
    exact (hedge_inj h1).symm

private def conjClass6 (g : DihedralGroup (2 * 3)) : Fin 5 :=
  match g with
  | DihedralGroup.r a =>
    match a.val with
    | 0 => 0
    | 1 | 5 => 1
    | 2 | 4 => 2
    | _ => 3
  | DihedralGroup.sr a =>
    match a.val with
    | 0 | 2 | 4 => 4
    | _ => 3

private def conjRep6 : Fin 5 → DihedralGroup (2 * 3)
  | ⟨0, _⟩ => DihedralGroup.r 0
  | ⟨1, _⟩ => DihedralGroup.r 1
  | ⟨2, _⟩ => DihedralGroup.r 2
  | ⟨3, _⟩ => DihedralGroup.r 3
  | ⟨4, _⟩ => DihedralGroup.sr 0

private def centralizerSize6 : Fin 5 → ℕ
  | ⟨0, _⟩ => 720
  | ⟨1, _⟩ => 6
  | ⟨2, _⟩ => 18
  | ⟨3, _⟩ => 48
  | ⟨4, _⟩ => 16

private lemma card_conj_zmod6 (g h : DihedralGroup (2 * 3)) :
    Fintype.card { σ : Equiv.Perm (ZMod (2 * 3)) //
      dihedralZModHom (2 * 3) g * σ = σ * dihedralZModHom (2 * 3) h } =
      if conjClass6 g = conjClass6 h then centralizerSize6 (conjClass6 g) else 0 := by
  have hconj_r5 : dihedralZModHom (2 * 3) (DihedralGroup.sr 0) *
      dihedralZModHom (2 * 3) (DihedralGroup.r 1) *
      (dihedralZModHom (2 * 3) (DihedralGroup.sr 0))⁻¹ =
      dihedralZModHom (2 * 3) (DihedralGroup.r 5) := by
    rw [← map_inv, ← map_mul, ← map_mul]; rfl
  have hconj_r4 : dihedralZModHom (2 * 3) (DihedralGroup.sr 0) *
      dihedralZModHom (2 * 3) (DihedralGroup.r 2) *
      (dihedralZModHom (2 * 3) (DihedralGroup.sr 0))⁻¹ =
      dihedralZModHom (2 * 3) (DihedralGroup.r 4) := by
    rw [← map_inv, ← map_mul, ← map_mul]; rfl
  have hconj_sr2 : dihedralZModHom (2 * 3) (DihedralGroup.r 5) *
      dihedralZModHom (2 * 3) (DihedralGroup.sr 0) *
      (dihedralZModHom (2 * 3) (DihedralGroup.r 5))⁻¹ =
      dihedralZModHom (2 * 3) (DihedralGroup.sr 2) := by
    rw [← map_inv, ← map_mul, ← map_mul]; rfl
  have hconj_sr4 : dihedralZModHom (2 * 3) (DihedralGroup.r 4) *
      dihedralZModHom (2 * 3) (DihedralGroup.sr 0) *
      (dihedralZModHom (2 * 3) (DihedralGroup.r 4))⁻¹ =
      dihedralZModHom (2 * 3) (DihedralGroup.sr 4) := by
    rw [← map_inv, ← map_mul, ← map_mul]; rfl
  let τsr1 : Equiv.Perm (ZMod (2 * 3)) := Equiv.swap 1 3
  have hconj_sr1 : τsr1 * dihedralZModHom (2 * 3) (DihedralGroup.r 3) * τsr1⁻¹ =
      dihedralZModHom (2 * 3) (DihedralGroup.sr 1) := by
    ext x
    rcases zmod6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [τsr1, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, dihedralZModHom_r,
        dihedralZModHom_sr] <;> rfl
  have hconj_sr3 : dihedralZModHom (2 * 3) (DihedralGroup.r 5) *
      dihedralZModHom (2 * 3) (DihedralGroup.sr 1) *
      (dihedralZModHom (2 * 3) (DihedralGroup.r 5))⁻¹ =
      dihedralZModHom (2 * 3) (DihedralGroup.sr 3) := by
    rw [← map_inv, ← map_mul, ← map_mul]; rfl
  have hconj_sr5 : dihedralZModHom (2 * 3) (DihedralGroup.r 4) *
      dihedralZModHom (2 * 3) (DihedralGroup.sr 1) *
      (dihedralZModHom (2 * 3) (DihedralGroup.r 4))⁻¹ =
      dihedralZModHom (2 * 3) (DihedralGroup.sr 5) := by
    rw [← map_inv, ← map_mul, ← map_mul]; rfl
  have hpow_ne : ∀ (a : DihedralGroup (2 * 3)) (k : ℕ),
      a ^ k ≠ 1 → (dihedralZModHom (2 * 3) a) ^ k ≠ 1 := by
    intro a k hne h1
    apply hne
    rw [← map_pow] at h1
    have h0 : dihedralZModHom (2 * 3) (a ^ k) 0 = 0 := by rw [h1]; rfl
    have h1' : dihedralZModHom (2 * 3) (a ^ k) 1 = 1 := by rw [h1]; rfl
    cases hm : a ^ k with
    | r c =>
      rw [hm] at h0
      change (0 : ZMod (2 * 3)) - c = 0 at h0
      have hc : c = 0 := by simpa using h0
      subst hc; rfl
    | sr c =>
      rw [hm] at h0 h1'
      change c - 0 = 0 at h0
      change c - 1 = 1 at h1'
      have hc : c = 0 := by simpa using h0
      rw [hc] at h1'
      exact absurd h1' (by decide)
  have hpow_eq : ∀ (a : DihedralGroup (2 * 3)) (k : ℕ),
      a ^ k = 1 → (dihedralZModHom (2 * 3) a) ^ k = 1 := by
    intro a k h1; rw [← map_pow, h1, map_one]
  have h5 : ∀ c₁ c₂ : Fin 5,
      Fintype.card { σ : Equiv.Perm (ZMod (2 * 3)) //
        dihedralZModHom (2 * 3) (conjRep6 c₁) * σ =
          σ * dihedralZModHom (2 * 3) (conjRep6 c₂) } =
        if c₁ = c₂ then centralizerSize6 c₁ else 0 := by
    intro c₁ c₂
    fin_cases c₁ <;> fin_cases c₂
    · change Fintype.card { σ : Equiv.Perm (ZMod (2 * 3)) //
        dihedralZModHom (2 * 3) (DihedralGroup.r 0) * σ =
          σ * dihedralZModHom (2 * 3) (DihedralGroup.r 0) } = 720
      have h1 : dihedralZModHom (2 * 3) (DihedralGroup.r 0) = 1 := map_one _
      have he : { σ : Equiv.Perm (ZMod (2 * 3)) //
          dihedralZModHom (2 * 3) (DihedralGroup.r 0) * σ =
            σ * dihedralZModHom (2 * 3) (DihedralGroup.r 0) } ≃
          { σ : Equiv.Perm (ZMod (2 * 3)) // (1 : Equiv.Perm (ZMod (2 * 3))) * σ = σ * 1 } :=
        { toFun := fun ⟨σ, hσ⟩ => ⟨σ, by rwa [h1] at hσ⟩
          invFun := fun ⟨σ, hσ⟩ => ⟨σ, by rwa [h1]⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [Fintype.card_congr he, card_centralizer_one, ZMod.card]
      norm_num [Nat.factorial]
    · exact perm_conj_empty_of_fix_card_ne _ _ (by decide)
    · exact perm_conj_empty_of_fix_card_ne _ _ (by decide)
    · exact perm_conj_empty_of_fix_card_ne _ _ (by decide)
    · exact perm_conj_empty_of_fix_card_ne _ _ (by decide)
    · exact perm_conj_empty_of_fix_card_ne _ _ (by decide)
    · exact card_centralizer_r1_zmod6
    · exact perm_conj_empty_of_pow_ne' _ _ 3 (hpow_ne _ 3 (by decide)) (hpow_eq _ 3 (by decide))
    · exact perm_conj_empty_of_pow_ne' _ _ 2 (hpow_ne _ 2 (by decide)) (hpow_eq _ 2 (by decide))
    · exact perm_conj_empty_of_fix_card_ne _ _ (by decide)
    · exact perm_conj_empty_of_fix_card_ne _ _ (by decide)
    · exact perm_conj_empty_of_pow_ne _ _ 3 (hpow_eq _ 3 (by decide)) (hpow_ne _ 3 (by decide))
    · exact card_centralizer_r2_zmod6
    · exact perm_conj_empty_of_pow_ne' _ _ 2 (hpow_ne _ 2 (by decide)) (hpow_eq _ 2 (by decide))
    · exact perm_conj_empty_of_fix_card_ne _ _ (by decide)
    · exact perm_conj_empty_of_fix_card_ne _ _ (by decide)
    · exact perm_conj_empty_of_pow_ne _ _ 2 (hpow_eq _ 2 (by decide)) (hpow_ne _ 2 (by decide))
    · exact perm_conj_empty_of_pow_ne _ _ 2 (hpow_eq _ 2 (by decide)) (hpow_ne _ 2 (by decide))
    · exact card_centralizer_r3_zmod6
    · exact perm_conj_empty_of_fix_card_ne _ _ (by decide)
    · exact perm_conj_empty_of_fix_card_ne _ _ (by decide)
    · exact perm_conj_empty_of_fix_card_ne _ _ (by decide)
    · exact perm_conj_empty_of_fix_card_ne _ _ (by decide)
    · exact perm_conj_empty_of_fix_card_ne _ _ (by decide)
    · exact card_centralizer_sr0_zmod6
  have hrep_spec : ∀ a : DihedralGroup (2 * 3),
      ∃ τ : Equiv.Perm (ZMod (2 * 3)),
        τ * dihedralZModHom (2 * 3) (conjRep6 (conjClass6 a)) * τ⁻¹ =
          dihedralZModHom (2 * 3) a := by
    intro a
    cases a with
    | r k =>
      rcases zmod6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, by change 1 * dihedralZModHom (2 * 3) (DihedralGroup.r 0) * 1⁻¹ = _; simp⟩
      · exact ⟨1, by change 1 * dihedralZModHom (2 * 3) (DihedralGroup.r 1) * 1⁻¹ = _; simp⟩
      · exact ⟨1, by change 1 * dihedralZModHom (2 * 3) (DihedralGroup.r 2) * 1⁻¹ = _; simp⟩
      · exact ⟨1, by change 1 * dihedralZModHom (2 * 3) (DihedralGroup.r 3) * 1⁻¹ = _; simp⟩
      · exact ⟨dihedralZModHom (2 * 3) (DihedralGroup.sr 0), hconj_r4⟩
      · exact ⟨dihedralZModHom (2 * 3) (DihedralGroup.sr 0), hconj_r5⟩
    | sr k =>
      rcases zmod6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, by change 1 * dihedralZModHom (2 * 3) (DihedralGroup.sr 0) * 1⁻¹ = _; simp⟩
      · exact ⟨τsr1, hconj_sr1⟩
      · exact ⟨dihedralZModHom (2 * 3) (DihedralGroup.r 5), hconj_sr2⟩
      · refine ⟨dihedralZModHom (2 * 3) (DihedralGroup.r 5) * τsr1, ?_⟩
        change dihedralZModHom (2 * 3) (DihedralGroup.r 5) * τsr1 *
            dihedralZModHom (2 * 3) (DihedralGroup.r 3) *
            (dihedralZModHom (2 * 3) (DihedralGroup.r 5) * τsr1)⁻¹ = _
        calc dihedralZModHom (2 * 3) (DihedralGroup.r 5) * τsr1 *
              dihedralZModHom (2 * 3) (DihedralGroup.r 3) *
              (dihedralZModHom (2 * 3) (DihedralGroup.r 5) * τsr1)⁻¹
            = dihedralZModHom (2 * 3) (DihedralGroup.r 5) *
              (τsr1 * dihedralZModHom (2 * 3) (DihedralGroup.r 3) * τsr1⁻¹) *
              (dihedralZModHom (2 * 3) (DihedralGroup.r 5))⁻¹ := by group
          _ = dihedralZModHom (2 * 3) (DihedralGroup.sr 3) := by rw [hconj_sr1, hconj_sr3]
      · exact ⟨dihedralZModHom (2 * 3) (DihedralGroup.r 4), hconj_sr4⟩
      · refine ⟨dihedralZModHom (2 * 3) (DihedralGroup.r 4) * τsr1, ?_⟩
        change dihedralZModHom (2 * 3) (DihedralGroup.r 4) * τsr1 *
            dihedralZModHom (2 * 3) (DihedralGroup.r 3) *
            (dihedralZModHom (2 * 3) (DihedralGroup.r 4) * τsr1)⁻¹ = _
        calc dihedralZModHom (2 * 3) (DihedralGroup.r 4) * τsr1 *
              dihedralZModHom (2 * 3) (DihedralGroup.r 3) *
              (dihedralZModHom (2 * 3) (DihedralGroup.r 4) * τsr1)⁻¹
            = dihedralZModHom (2 * 3) (DihedralGroup.r 4) *
              (τsr1 * dihedralZModHom (2 * 3) (DihedralGroup.r 3) * τsr1⁻¹) *
              (dihedralZModHom (2 * 3) (DihedralGroup.r 4))⁻¹ := by group
          _ = dihedralZModHom (2 * 3) (DihedralGroup.sr 5) := by rw [hconj_sr1, hconj_sr5]
  rcases hrep_spec g with ⟨τ₁, hτ₁⟩
  rcases hrep_spec h with ⟨τ₂, hτ₂⟩
  rw [← conj_perm_card_eq _ _ _ _ τ₁ τ₂ hτ₁ hτ₂, h5 (conjClass6 g) (conjClass6 h)]

private lemma sum_dihedral6 (f : DihedralGroup (2 * 3) → ℕ) :
    ∑ g : DihedralGroup (2 * 3), f g =
      f (DihedralGroup.r 0) + f (DihedralGroup.r 1) + f (DihedralGroup.r 2) +
      f (DihedralGroup.r 3) + f (DihedralGroup.r 4) + f (DihedralGroup.r 5) +
      f (DihedralGroup.sr 0) + f (DihedralGroup.sr 1) + f (DihedralGroup.sr 2) +
      f (DihedralGroup.sr 3) + f (DihedralGroup.sr 4) + f (DihedralGroup.sr 5) := by
  let e : Fin 12 ≃ DihedralGroup (2 * 3) :=
    { toFun := fun i => match i.val with
        | 0 => DihedralGroup.r 0 | 1 => DihedralGroup.r 1 | 2 => DihedralGroup.r 2
        | 3 => DihedralGroup.r 3 | 4 => DihedralGroup.r 4 | 5 => DihedralGroup.r 5
        | 6 => DihedralGroup.sr 0 | 7 => DihedralGroup.sr 1 | 8 => DihedralGroup.sr 2
        | 9 => DihedralGroup.sr 3 | 10 => DihedralGroup.sr 4 | _ => DihedralGroup.sr 5
      invFun := fun g => match g with
        | DihedralGroup.r a => ⟨a.val, by have := a.val_lt; omega⟩
        | DihedralGroup.sr a => ⟨a.val + 6, by have := a.val_lt; omega⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun g => by
        cases g with
        | r a => rcases zmod6_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        | sr a => rcases zmod6_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl }
  rw [← Equiv.sum_comp e]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f (DihedralGroup.r 0) + (f (DihedralGroup.r 1) + (f (DihedralGroup.r 2) +
    (f (DihedralGroup.r 3) + (f (DihedralGroup.r 4) + (f (DihedralGroup.r 5) +
    (f (DihedralGroup.sr 0) + (f (DihedralGroup.sr 1) + (f (DihedralGroup.sr 2) +
    (f (DihedralGroup.sr 3) + (f (DihedralGroup.sr 4) + f (DihedralGroup.sr 5))))))))))) = _
  ring

/-- Section 5 (`main.tex:463`): combining the 3 conforming side-pair patterns of a cyclic hexagon
with all permutations of 6 vertices on the circle and quotienting by rotations and reflections
($D_6$) yields exactly `49` distinct diagrams. -/
theorem card_hexagonDiagram_orbits :
    Nat.card (MulAction.orbitRel.Quotient (DihedralGroup (2 * 3)) HexagonDiagram) = 49 := by
  classical
  let f : Equiv.Perm (ZMod (2 * 3)) × ParityMatching 3 → HexagonDiagram :=
    fun p => ⟨hexDiagram p.1 p.2, ⟨p.1, p.2, rfl⟩⟩
  have hf_surj : Function.Surjective f := fun ⟨d, σ, M, hd⟩ => ⟨(σ, M), HexagonDiagram.ext hd⟩
  have hf_eqv : ∀ (g h : DihedralGroup (2 * 3))
      (x : Equiv.Perm (ZMod (2 * 3)) × ParityMatching 3), f ((g, h) • x) = g • f x :=
    fun g h ⟨σ, M⟩ => HexagonDiagram.ext (hexDiagram_smul g h σ M)
  have hf_fiber : ∀ x₁ x₂ : Equiv.Perm (ZMod (2 * 3)) × ParityMatching 3,
      f x₁ = f x₂ → ∃ h : DihedralGroup (2 * 3), ((1 : DihedralGroup (2 * 3)), h) • x₁ = x₂ := by
    rintro ⟨σ₁, M₁⟩ ⟨σ₂, M₂⟩ heq
    rcases hexDiagram_fiber (congrArg HexagonDiagram.diagram heq) with ⟨h, hσ, hM⟩
    refine ⟨h, Prod.ext ?_ hM⟩
    change dihedralZModHom (2 * 3) 1 * σ₁ * (dihedralZModHom (2 * 3) h)⁻¹ = σ₂
    rwa [map_one, one_mul]
  have horb := orbitQuotientEquivOfFiber f hf_surj hf_eqv hf_fiber
  rw [Nat.card_congr horb, Nat.card_eq_fintype_card]
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (DihedralGroup (2 * 3) × DihedralGroup (2 * 3))
    (Equiv.Perm (ZMod (2 * 3)) × ParityMatching 3)
  have hcardG : Fintype.card (DihedralGroup (2 * 3) × DihedralGroup (2 * 3)) = 144 := by
    rw [Fintype.card_prod, DihedralGroup.card]
  rw [hcardG] at hburn
  have hfix : ∀ gh : DihedralGroup (2 * 3) × DihedralGroup (2 * 3),
      Fintype.card (MulAction.fixedBy (Equiv.Perm (ZMod (2 * 3)) × ParityMatching 3) gh) =
        Fintype.card { σ : Equiv.Perm (ZMod (2 * 3)) //
          dihedralZModHom (2 * 3) gh.1 * σ = σ * dihedralZModHom (2 * 3) gh.2 } *
        Fintype.card (MulAction.fixedBy (ParityMatching 3) (edgeOfVertex6 gh.2)) := by
    rintro ⟨g, h⟩
    have he : Nonempty (MulAction.fixedBy (Equiv.Perm (ZMod (2 * 3)) × ParityMatching 3) (g, h) ≃
        { σ : Equiv.Perm (ZMod (2 * 3)) //
          dihedralZModHom (2 * 3) g * σ = σ * dihedralZModHom (2 * 3) h } ×
        MulAction.fixedBy (ParityMatching 3) (edgeOfVertex6 h)) := ⟨
      { toFun := fun ⟨⟨σ, M⟩, hfix⟩ =>
          have h1 : dihedralZModHom (2 * 3) g * σ * (dihedralZModHom (2 * 3) h)⁻¹ = σ :=
            congrArg Prod.fst hfix
          have h2 : hexActMatching (edgeOfVertex6 h) M = M := congrArg Prod.snd hfix
          (⟨σ, by
              calc dihedralZModHom (2 * 3) g * σ
                  = (dihedralZModHom (2 * 3) g * σ * (dihedralZModHom (2 * 3) h)⁻¹) *
                    dihedralZModHom (2 * 3) h := by group
                _ = σ * dihedralZModHom (2 * 3) h := by rw [h1]⟩,
           ⟨M, (hexActMatching_fix_iff _ M).mp h2⟩)
        invFun := fun ⟨⟨σ, hσ⟩, ⟨M, hM⟩⟩ =>
          ⟨(σ, M), Prod.ext (by
              change dihedralZModHom (2 * 3) g * σ * (dihedralZModHom (2 * 3) h)⁻¹ = σ
              rw [hσ]; group)
            ((hexActMatching_fix_iff _ M).mpr hM)⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }⟩
    rcases he with ⟨e⟩
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hm_fix : ∀ h : DihedralGroup (2 * 3),
      Fintype.card (MulAction.fixedBy (ParityMatching 3) (edgeOfVertex6 h)) =
        match h with
        | DihedralGroup.r 0 => 6
        | DihedralGroup.r 1 | DihedralGroup.r 5 => 1
        | DihedralGroup.r 2 | DihedralGroup.r 4 => 3
        | DihedralGroup.r 3 => 4
        | DihedralGroup.sr 0 | DihedralGroup.sr 2 | DihedralGroup.sr 4 => 4
        | DihedralGroup.sr 1 | DihedralGroup.sr 3 | DihedralGroup.sr 5 => 2 := by
    intro h
    have h0 := card_fixedBy_r_even (n := 3) (0 : ZMod (2 * 3)) (by decide)
    have h1 := card_fixedBy_r_coprime (n := 3) (1 : ZMod (2 * 3)) (by decide)
    have h2 := card_fixedBy_r_even (n := 3) (2 : ZMod (2 * 3)) (by decide)
    have h3 := card_fixedBy_r_half_odd (n := 3) ⟨1, rfl⟩
    rw [Nat.cast_ofNat] at h3
    have h4 := card_fixedBy_r_even (n := 3) (4 : ZMod (2 * 3)) (by decide)
    have h5 := card_fixedBy_r_coprime (n := 3) (5 : ZMod (2 * 3)) (by decide)
    have hs0 := card_fixedBy_sr_even_of_odd (n := 3) ⟨1, rfl⟩ (0 : ZMod (2 * 3)) (by decide)
    have hs1 := card_fixedBy_sr_odd (n := 3) (1 : ZMod (2 * 3)) (by decide)
    have hs2 := card_fixedBy_sr_even_of_odd (n := 3) ⟨1, rfl⟩ (2 : ZMod (2 * 3)) (by decide)
    have hs3 := card_fixedBy_sr_odd (n := 3) (3 : ZMod (2 * 3)) (by decide)
    have hs4 := card_fixedBy_sr_even_of_odd (n := 3) ⟨1, rfl⟩ (4 : ZMod (2 * 3)) (by decide)
    have hs5 := card_fixedBy_sr_odd (n := 3) (5 : ZMod (2 * 3)) (by decide)
    have hval0 : (0 : ZMod (2 * 3)).val = 0 := rfl
    have hval2 : (2 : ZMod (2 * 3)).val = 2 := rfl
    have hval4 : (4 : ZMod (2 * 3)).val = 4 := rfl
    cases h with
    | r k =>
      rcases zmod6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
      · change Fintype.card (MulAction.fixedBy (ParityMatching 3) (DihedralGroup.r 0)) = 6
        rw [h0, hval0]; norm_num [Nat.factorial]
      · change Fintype.card (MulAction.fixedBy (ParityMatching 3) (DihedralGroup.r 1)) = 1
        rw [h1]; norm_num [Nat.odd_iff]
      · change Fintype.card (MulAction.fixedBy (ParityMatching 3) (DihedralGroup.r 2)) = 3
        rw [h2, hval2]; norm_num [Nat.factorial]
      · change Fintype.card (MulAction.fixedBy (ParityMatching 3) (DihedralGroup.r 3)) = 4
        rw [h3]; norm_num [involutionCount_three]
      · change Fintype.card (MulAction.fixedBy (ParityMatching 3) (DihedralGroup.r 4)) = 3
        rw [h4, hval4]; norm_num [Nat.factorial]
      · change Fintype.card (MulAction.fixedBy (ParityMatching 3) (DihedralGroup.r 5)) = 1
        rw [h5]; norm_num [Nat.odd_iff]
    | sr k =>
      rcases zmod6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
      · change Fintype.card (MulAction.fixedBy (ParityMatching 3) (DihedralGroup.sr 5)) = 4
        rw [hs5]; norm_num [involutionCount_three]
      · change Fintype.card (MulAction.fixedBy (ParityMatching 3) (DihedralGroup.sr 0)) = 2
        rw [hs0]; norm_num [Nat.factorial]
      · change Fintype.card (MulAction.fixedBy (ParityMatching 3) (DihedralGroup.sr 1)) = 4
        rw [hs1]; norm_num [involutionCount_three]
      · change Fintype.card (MulAction.fixedBy (ParityMatching 3) (DihedralGroup.sr 2)) = 2
        rw [hs2]; norm_num [Nat.factorial]
      · change Fintype.card (MulAction.fixedBy (ParityMatching 3) (DihedralGroup.sr 3)) = 4
        rw [hs3]; norm_num [involutionCount_three]
      · change Fintype.card (MulAction.fixedBy (ParityMatching 3) (DihedralGroup.sr 4)) = 2
        rw [hs4]; norm_num [Nat.factorial]
  have hsum : ∑ gh : DihedralGroup (2 * 3) × DihedralGroup (2 * 3),
      Fintype.card (MulAction.fixedBy (Equiv.Perm (ZMod (2 * 3)) × ParityMatching 3) gh) =
        7056 := by
    rw [Fintype.sum_prod_type]
    simp only [hfix, card_conj_zmod6, hm_fix, sum_dihedral6]
    decide
  rw [hsum] at hburn
  change Fintype.card (Quotient _) = 49
  omega

end Papers.arxiv_2401_13002
