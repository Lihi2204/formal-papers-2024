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

public import Papers.arxiv_2401_13002.PentagonDiagramAdj

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Distinct Cyclic Pentagon Diagrams (54)

This module completes the cyclic pentagon diagram count in Section 5 (`main.tex:465`) of Philip
Todd, *Theorem Discovery Amongst Cyclic Polygons* (`arXiv:2401.13002`): proves that opposite-vertex
merges (two triangles sharing a vertex, no tangent line) form **14** $D_5$-orbits, and combines
them with the **40** adjacent-merged orbits from `PentagonDiagramAdj` to establish exactly **54**
distinct cyclic pentagon diagrams modulo $D_5$.

## Main results

* `Papers.arxiv_2401_13002.card_oppPentagonDiagram_orbits`: exact count of `14` distinct
  opposite-merged pentagon diagrams modulo $D_5$.
* `Papers.arxiv_2401_13002.card_pentagonDiagram_orbits`: exact count of `54` distinct cyclic
  pentagon diagrams modulo $D_5$ (`main.tex:465`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2401_13002

/-! ### Private `ZMod` and Burnside helpers -/

private lemma zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma zmod5_cases' (x : ZMod 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private lemma zmod6_cases'' (x : ZMod (2 * 3)) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private lemma sym2_map_mk'' {α β : Type*} (f : α → β) (a b : α) :
    Sym2.map f s(a, b) = s(f a, f b) := rfl

private noncomputable def orbitQuotientEquivOfFiber'' {G H X Y : Type*} [Group G] [Group H]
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

private lemma conj_perm_card_eq'' {α : Type*} [Fintype α] [DecidableEq α]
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

private lemma perm_conj_empty_of_fix_card_ne'' {α : Type*} [Fintype α] [DecidableEq α]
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

private lemma perm_conj_empty_of_pow_ne2 {α : Type*} [Fintype α] [DecidableEq α]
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

private lemma card_centralizer_one'' {α : Type*} [Fintype α] [DecidableEq α] :
    Fintype.card { σ : Equiv.Perm α // (1 : Equiv.Perm α) * σ = σ * 1 } =
      Nat.factorial (Fintype.card α) := by
  have he : Nonempty ({ σ : Equiv.Perm α // (1 : Equiv.Perm α) * σ = σ * 1 } ≃ Equiv.Perm α) := ⟨
    { toFun := Subtype.val
      invFun := fun σ => ⟨σ, by simp⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }⟩
  rcases he with ⟨e⟩
  rw [Fintype.card_congr e, Fintype.card_perm]

private lemma sum_dihedral4 (f : DihedralGroup 4 → ℕ) :
    ∑ h : DihedralGroup 4, f h =
      f (DihedralGroup.r 0) + f (DihedralGroup.r 1) + f (DihedralGroup.r 2) +
      f (DihedralGroup.r 3) + f (DihedralGroup.sr 0) + f (DihedralGroup.sr 1) +
      f (DihedralGroup.sr 2) + f (DihedralGroup.sr 3) := by
  let e : Fin 8 ≃ DihedralGroup 4 :=
    { toFun := fun i => match i.val with
        | 0 => DihedralGroup.r 0 | 1 => DihedralGroup.r 1 | 2 => DihedralGroup.r 2
        | 3 => DihedralGroup.r 3 | 4 => DihedralGroup.sr 0 | 5 => DihedralGroup.sr 1
        | 6 => DihedralGroup.sr 2 | _ => DihedralGroup.sr 3
      invFun := fun h => match h with
        | DihedralGroup.r a => ⟨a.val, by have := a.val_lt; omega⟩
        | DihedralGroup.sr a => ⟨a.val + 4, by have := a.val_lt; omega⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun h => by
        cases h with
        | r a => rcases zmod4_cases a with rfl | rfl | rfl | rfl <;> rfl
        | sr a => rcases zmod4_cases a with rfl | rfl | rfl | rfl <;> rfl }
  rw [← Equiv.sum_comp e, Fin.sum_univ_eight]
  rfl

/-! ### Sub-case 2: Opposite-merged pentagon diagrams (two triangles, 14 orbits) -/

private def oppMap (σ : Equiv.Perm (ZMod 5)) : ZMod (2 * 3) → ZMod 5 := fun i =>
  match i.val with
  | 0 => σ 0 | 1 => σ 1 | 2 => σ 2 | 3 => σ 0 | 4 => σ 3 | _ => σ 4

private lemma oppMap_edge_inj_id :
    ∀ a b : ZMod (2 * 3), s(oppMap 1 a, oppMap 1 (a + 1)) = s(oppMap 1 b, oppMap 1 (b + 1)) →
      a = b := by decide

private lemma isValidPentagonMap_oppMap (σ : Equiv.Perm (ZMod 5)) :
    IsValidPentagonMap (oppMap σ) := by
  rw [isValidPentagonMap_iff]
  constructor
  · intro y
    have hy : y = σ (σ.symm y) := (Equiv.apply_symm_apply σ y).symm
    rw [hy]
    rcases zmod5_cases' (σ.symm y) with hz | hz | hz | hz | hz <;> rw [hz]
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
  · intro a b hab
    have hcomp : ∀ j : ZMod (2 * 3), σ.symm (oppMap σ j) = oppMap 1 j := fun j => by
      rcases zmod6_cases'' j with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Equiv.symm_apply_apply σ _
    have hc := congrArg (Sym2.map σ.symm) hab
    simp only [sym2_map_mk'', hcomp] at hc
    exact oppMap_edge_inj_id a b hc

private def oppR1V : Equiv.Perm (ZMod 5) :=
  ⟨fun x => match x.val with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 2 | _ => 1,
   fun x => match x.val with | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 1 | _ => 2,
   fun x => by rcases zmod5_cases' x with rfl | rfl | rfl | rfl | rfl <;> rfl,
   fun x => by rcases zmod5_cases' x with rfl | rfl | rfl | rfl | rfl <;> rfl⟩

private def oppS0V : Equiv.Perm (ZMod 5) :=
  ⟨fun x => match x.val with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | _ => 2,
   fun x => match x.val with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | _ => 2,
   fun x => by rcases zmod5_cases' x with rfl | rfl | rfl | rfl | rfl <;> rfl,
   fun x => by rcases zmod5_cases' x with rfl | rfl | rfl | rfl | rfl <;> rfl⟩

private def oppVertHom : DihedralGroup 4 →* Equiv.Perm (ZMod 5) where
  toFun g := match g with
    | DihedralGroup.r a => oppR1V ^ a.val
    | DihedralGroup.sr a => oppS0V * oppR1V ^ a.val
  map_one' := rfl
  map_mul' g h := by
    cases g <;> cases h <;> ext x <;>
      (rename_i a b
       rcases zmod4_cases a with rfl | rfl | rfl | rfl <;>
         rcases zmod4_cases b with rfl | rfl | rfl | rfl <;>
         rcases zmod5_cases' x with rfl | rfl | rfl | rfl | rfl <;> rfl)

private def oppR1E : Equiv.Perm (ZMod (2 * 3)) :=
  ⟨fun x => match x.val with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 2 | 4 => 1 | _ => 0,
   fun x => match x.val with | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 0 | 4 => 1 | _ => 2,
   fun x => by rcases zmod6_cases'' x with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl,
   fun x => by rcases zmod6_cases'' x with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl⟩

private def oppS0E : Equiv.Perm (ZMod (2 * 3)) :=
  ⟨fun x => match x.val with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | _ => 2,
   fun x => match x.val with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | _ => 2,
   fun x => by rcases zmod6_cases'' x with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl,
   fun x => by rcases zmod6_cases'' x with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl⟩

private def oppEdgeHom : DihedralGroup 4 →* Equiv.Perm (ZMod (2 * 3)) where
  toFun g := match g with
    | DihedralGroup.r a => oppR1E ^ a.val
    | DihedralGroup.sr a => oppS0E * oppR1E ^ a.val
  map_one' := rfl
  map_mul' g h := by
    cases g <;> cases h <;> ext x <;>
      (rename_i a b
       rcases zmod4_cases a with rfl | rfl | rfl | rfl <;>
         rcases zmod4_cases b with rfl | rfl | rfl | rfl <;>
         rcases zmod6_cases'' x with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)

private lemma oppEdgeHom_parity (h : DihedralGroup 4) (x y : ZMod (2 * 3)) :
    sideParity 3 (oppEdgeHom h x) ≠ sideParity 3 (oppEdgeHom h y) ↔
      sideParity 3 x ≠ sideParity 3 y := by
  simp only [sideParity_val]
  cases h <;>
    (rename_i a
     rcases zmod4_cases a with rfl | rfl | rfl | rfl <;>
       rcases zmod6_cases'' x with rfl | rfl | rfl | rfl | rfl | rfl <;>
       rcases zmod6_cases'' y with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

private def oppActMatching (h : DihedralGroup 4) (M : ParityMatching 3) : ParityMatching 3 where
  mate x := oppEdgeHom h (M.mate ((oppEdgeHom h)⁻¹ x))
  involutive x := by
    dsimp only
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply, M.involutive, Equiv.apply_symm_apply]
  parity_flip x := by
    have h1 := M.parity_flip ((oppEdgeHom h)⁻¹ x)
    have h2 := (oppEdgeHom_parity h (M.mate ((oppEdgeHom h)⁻¹ x)) ((oppEdgeHom h)⁻¹ x)).mpr h1
    simpa [Equiv.Perm.inv_def] using h2

private local instance instMulActionOppProd :
    MulAction (DihedralGroup 5 × DihedralGroup 4)
      (Equiv.Perm (ZMod 5) × ParityMatching 3) where
  smul gh x :=
    (dihedralZModHom 5 gh.1 * x.1 * (oppVertHom gh.2)⁻¹, oppActMatching gh.2 x.2)
  one_smul x := by
    apply Prod.ext
    · change dihedralZModHom 5 1 * x.1 * (oppVertHom 1)⁻¹ = x.1
      simp [map_one]
    · ext i
      change oppEdgeHom 1 (x.2.mate ((oppEdgeHom 1)⁻¹ i)) = x.2.mate i
      simp [map_one]
  mul_smul g h x := by
    apply Prod.ext
    · change dihedralZModHom 5 (g.1 * h.1) * x.1 * (oppVertHom (g.2 * h.2))⁻¹ =
        dihedralZModHom 5 g.1 * (dihedralZModHom 5 h.1 * x.1 * (oppVertHom h.2)⁻¹) *
          (oppVertHom g.2)⁻¹
      simp only [map_mul, mul_inv_rev, mul_assoc]
    · ext i
      change oppEdgeHom (g.2 * h.2) (x.2.mate ((oppEdgeHom (g.2 * h.2))⁻¹ i)) =
        oppEdgeHom g.2 (oppEdgeHom h.2 (x.2.mate ((oppEdgeHom h.2)⁻¹ ((oppEdgeHom g.2)⁻¹ i))))
      simp only [map_mul, mul_inv_rev, Equiv.Perm.mul_apply]

private lemma oppMap_edge_smul (h : DihedralGroup 4) (σ : Equiv.Perm (ZMod 5))
    (i : ZMod (2 * 3)) :
    s(oppMap (σ * (oppVertHom h)⁻¹) (oppEdgeHom h i),
      oppMap (σ * (oppVertHom h)⁻¹) (oppEdgeHom h i + 1)) =
      s(oppMap σ i, oppMap σ (i + 1)) := by
  have hbase : ∀ (h : DihedralGroup 4) (i : ZMod (2 * 3)),
      s(oppMap (oppVertHom h)⁻¹ (oppEdgeHom h i),
        oppMap (oppVertHom h)⁻¹ (oppEdgeHom h i + 1)) =
        s(oppMap 1 i, oppMap 1 (i + 1)) := by
    intro h i
    rw [← map_inv]
    cases h <;>
      (rename_i a
       rcases zmod4_cases a with rfl | rfl | rfl | rfl <;>
         rcases zmod6_cases'' i with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have hcomp : ∀ (τ : Equiv.Perm (ZMod 5)) (j : ZMod (2 * 3)),
      oppMap (σ * τ) j = σ (oppMap τ j) := fun τ j => by
    rcases zmod6_cases'' j with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hcomp1 : ∀ j : ZMod (2 * 3), oppMap σ j = σ (oppMap 1 j) := fun j => by
    rcases zmod6_cases'' j with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [hcomp, hcomp, hcomp1, hcomp1]
  have h1 := congrArg (Sym2.map σ) (hbase h i)
  simpa only [sym2_map_mk''] using h1

private lemma pentDiagram_opp_smul (g : DihedralGroup 5) (h : DihedralGroup 4)
    (σ : Equiv.Perm (ZMod 5)) (M : ParityMatching 3) :
    pentDiagram (oppMap (dihedralZModHom 5 g * σ * (oppVertHom h)⁻¹)) (oppActMatching h M) =
      g • pentDiagram (oppMap σ) M := by
  rw [dihedralActDiagram_pentDiagram]
  have hcomp : dihedralZModHom 5 g ∘ oppMap σ = oppMap (dihedralZModHom 5 g * σ) := by
    funext i; rcases zmod6_cases'' i with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [hcomp]
  ext p
  simp only [mem_pentDiagram_iff]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨(oppEdgeHom h)⁻¹ j, ?_⟩
    have hj : oppEdgeHom h ((oppEdgeHom h)⁻¹ j) = j := Equiv.apply_symm_apply _ j
    have hmate : (oppActMatching h M).mate j =
        oppEdgeHom h (M.mate ((oppEdgeHom h)⁻¹ j)) := rfl
    rw [hmate, ← hj, oppMap_edge_smul, oppMap_edge_smul]
    simp only [hj]
  · rintro ⟨i, rfl⟩
    refine ⟨oppEdgeHom h i, ?_⟩
    have hmate : (oppActMatching h M).mate (oppEdgeHom h i) = oppEdgeHom h (M.mate i) := by
      change oppEdgeHom h (M.mate ((oppEdgeHom h)⁻¹ (oppEdgeHom h i))) = _
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rw [hmate, oppMap_edge_smul, oppMap_edge_smul]

private def oppPermCnt (g : DihedralGroup 5) (h : DihedralGroup 4) : ℕ :=
  match g, h with
  | DihedralGroup.r k, DihedralGroup.r a => if k.val = 0 ∧ a.val = 0 then 120 else 0
  | DihedralGroup.sr _, DihedralGroup.r a => if a.val = 2 then 8 else 0
  | DihedralGroup.sr _, DihedralGroup.sr a => if a.val = 0 ∨ a.val = 2 then 8 else 0
  | _, _ => 0

private def oppR2MatchFun (b : Bool) (x : ZMod (2 * 3)) : ZMod (2 * 3) :=
  match x.val with
  | 0 => if b then 3 else 5
  | 2 => if b then 5 else 3
  | 4 => 1 | 1 => 4
  | 3 => if b then 0 else 2
  | _ => if b then 2 else 0

private lemma oppR2MatchFun_invol (b : Bool) (x : ZMod (2 * 3)) :
    oppR2MatchFun b (oppR2MatchFun b x) = x := by
  revert b x; decide

private lemma oppR2MatchFun_parity (b : Bool) (x : ZMod (2 * 3)) :
    sideParity 3 (oppR2MatchFun b x) ≠ sideParity 3 x := by
  rw [sideParity_val, sideParity_val]
  revert b x; decide

private lemma oppR2MatchFun_fix (b : Bool) (x : ZMod (2 * 3)) :
    oppEdgeHom (DihedralGroup.r 2)
      (oppR2MatchFun b ((oppEdgeHom (DihedralGroup.r 2))⁻¹ x)) = oppR2MatchFun b x := by
  cases b <;> rcases zmod6_cases'' x with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Opposite-merged cyclic pentagon diagrams (two triangles sharing a vertex, no tangent/center
line) form exactly `14` orbits under $D_5$. -/
theorem card_oppPentagonDiagram_orbits :
    Nat.card (MulAction.orbitRel.Quotient (DihedralGroup 5) OppPentagonDiagram) = 14 := by
  classical
  have hno_loop : ∀ (σ : Equiv.Perm (ZMod 5)) (M : ParityMatching 3),
      ¬hasTangentLoop (pentDiagram (oppMap σ) M) := by
    intro σ M hloop
    rw [hasTangentLoop_iff] at hloop
    rcases hloop with ⟨p, e, hp⟩
    rw [mem_pentDiagram_iff] at hp
    rcases hp with ⟨j, hj⟩
    rw [Sym2.eq_iff] at hj
    have hne : ∀ k : ZMod (2 * 3), oppMap σ k ≠ oppMap σ (k + 1) := by
      intro k hk
      have hinj := σ.injective
      rcases zmod6_cases'' k with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (by decide : _ ≠ _) (hinj hk)
    rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> exact hne j (ha.trans hb.symm)
    · rw [Sym2.eq_iff] at h2
      rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> exact hne (M.mate j) (ha.trans hb.symm)
  let f : Equiv.Perm (ZMod 5) × ParityMatching 3 → OppPentagonDiagram := fun p =>
    ⟨⟨pentDiagram (oppMap p.1) p.2, ⟨oppMap p.1, p.2, isValidPentagonMap_oppMap p.1, rfl⟩⟩,
     hno_loop p.1 p.2⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨⟨d, v, M, hv, rfl⟩, hnl⟩
    rcases validPentagonMap_cases hv with ⟨i₀, hi₀, _⟩ | ⟨i₀, hi₀, _, huniq⟩
    · exfalso
      apply hnl
      rw [hasTangentLoop_iff]
      refine ⟨v i₀, s(v (M.mate i₀), v (M.mate i₀ + 1)), ?_⟩
      rw [mem_pentDiagram_iff]
      exact ⟨i₀, by rw [hi₀]⟩
    · let v' : ZMod (2 * 3) → ZMod 5 := fun j => v (j + i₀)
      have hv'03 : v' 3 = v' 0 := by
        dsimp only [v']
        have h1 : (3 : ZMod (2 * 3)) + i₀ = i₀ + 3 := by ring
        have h2 : (0 : ZMod (2 * 3)) + i₀ = i₀ := by ring
        rw [h1, h2, hi₀]
      let idx : ZMod 5 → ZMod (2 * 3) := fun a =>
        match a.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | _ => 5
      have hv'_inj : Function.Injective (fun a : ZMod 5 => v' (idx a)) := by
        intro a b hab
        rcases huniq _ _ hab with h | ⟨_, h2⟩ | ⟨h1, _⟩
        · have hidx : idx a = idx b := add_right_cancel h
          rcases zmod5_cases' a with rfl | rfl | rfl | rfl | rfl <;>
            rcases zmod5_cases' b with rfl | rfl | rfl | rfl | rfl <;>
            first | rfl | (exfalso; exact (by decide : _ ≠ _) hidx)
        · exfalso
          have h3 : idx b = 3 := by have := congrArg (fun t => t - i₀) h2; simpa using this
          rcases zmod5_cases' b with rfl | rfl | rfl | rfl | rfl <;> exact (by decide : _ ≠ _) h3
        · exfalso
          have h3 : idx a = 3 := by have := congrArg (fun t => t - i₀) h1; simpa using this
          rcases zmod5_cases' a with rfl | rfl | rfl | rfl | rfl <;> exact (by decide : _ ≠ _) h3
      let σ : Equiv.Perm (ZMod 5) :=
        Equiv.ofBijective (fun a : ZMod 5 => v' (idx a))
          ((Finite.injective_iff_bijective).mp hv'_inj)
      have hv'_eq : oppMap σ = v' := by
        funext j; rcases zmod6_cases'' j with rfl | rfl | rfl | rfl | rfl | rfl
        · exact rfl
        · exact rfl
        · exact rfl
        · exact hv'03.symm
        · exact rfl
        · exact rfl
      let M' : ParityMatching 3 := pentActMatching (DihedralGroup.r i₀) M
      have hM'mate : ∀ j, M'.mate j = M.mate (j + i₀) - i₀ := fun j => by
        rw [pentActMatching_mate, ← map_inv, dihedralZModHom_r]
        change M.mate (dihedralZModHom (2 * 3) (DihedralGroup.r (-i₀)) j) - i₀ = _
        rw [dihedralZModHom_r, sub_neg_eq_add]
      refine ⟨(σ, M'), OppPentagonDiagram.ext (PentagonDiagram.ext ?_)⟩
      change pentDiagram (oppMap σ) M' = pentDiagram v M
      rw [hv'_eq]
      ext p
      simp only [mem_pentDiagram_iff]
      constructor
      · rintro ⟨j, rfl⟩
        refine ⟨j + i₀, ?_⟩
        have hmate : M'.mate j + i₀ = M.mate (j + i₀) := by rw [hM'mate, sub_add_cancel]
        have hj1 : j + 1 + i₀ = j + i₀ + 1 := by ring
        have hm1 : M'.mate j + 1 + i₀ = M.mate (j + i₀) + 1 := by rw [← hmate]; ring
        simp only [v', hmate, hj1, hm1]
      · rintro ⟨j, rfl⟩
        refine ⟨j - i₀, ?_⟩
        have hmate : M'.mate (j - i₀) + i₀ = M.mate j := by
          rw [hM'mate, sub_add_cancel, sub_add_cancel]
        have hj0 : j - i₀ + i₀ = j := sub_add_cancel _ _
        have hj1 : j - i₀ + 1 + i₀ = j + 1 := by ring
        have hm1 : M'.mate (j - i₀) + 1 + i₀ = M.mate j + 1 := by rw [← hmate]; ring
        simp only [v', hj0, hj1, hmate, hm1]
  have hf_eqv : ∀ (g : DihedralGroup 5) (h : DihedralGroup 4)
      (x : Equiv.Perm (ZMod 5) × ParityMatching 3), f ((g, h) • x) = g • f x :=
    fun g h ⟨σ, M⟩ => OppPentagonDiagram.ext (PentagonDiagram.ext (pentDiagram_opp_smul g h σ M))
  have hf_fiber : ∀ x₁ x₂ : Equiv.Perm (ZMod 5) × ParityMatching 3,
      f x₁ = f x₂ → ∃ h : DihedralGroup 4, ((1 : DihedralGroup 5), h) • x₁ = x₂ := by
    rintro ⟨σ₁, M₁⟩ ⟨σ₂, M₂⟩ heq
    have hdiag : pentDiagram (oppMap σ₁) M₁ = pentDiagram (oppMap σ₂) M₂ :=
      congrArg (fun d => d.toDiagram.diagram) heq
    have hedges : ∀ i : ZMod (2 * 3), ∃ j : ZMod (2 * 3),
        s(oppMap σ₂ i, oppMap σ₂ (i + 1)) = s(oppMap σ₁ j, oppMap σ₁ (j + 1)) := by
      intro i
      have hmem : s(s(oppMap σ₂ i, oppMap σ₂ (i + 1)),
          s(oppMap σ₂ (M₂.mate i), oppMap σ₂ (M₂.mate i + 1))) ∈ pentDiagram (oppMap σ₁) M₁ := by
        rw [hdiag, mem_pentDiagram_iff]; exact ⟨i, rfl⟩
      rw [mem_pentDiagram_iff] at hmem
      rcases hmem with ⟨j, hj⟩
      rw [Sym2.eq_iff] at hj
      rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ⟨j, h1.symm⟩
      · exact ⟨M₁.mate j, h2.symm⟩
    set τ := σ₁.symm * σ₂
    have hcomp1 : ∀ j : ZMod (2 * 3), σ₁.symm (oppMap σ₁ j) = oppMap 1 j := fun j => by
      rcases zmod6_cases'' j with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Equiv.symm_apply_apply σ₁ _
    have hcomp2 : ∀ j : ZMod (2 * 3), σ₁.symm (oppMap σ₂ j) = τ (oppMap 1 j) := fun j => by
      rcases zmod6_cases'' j with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    let baseEdges : Finset (Sym2 (ZMod 5)) :=
      {s(0, 1), s(1, 2), s(2, 0), s(0, 3), s(3, 4), s(4, 0)}
    have hτ_edge : ∀ e ∈ baseEdges, Sym2.map τ e ∈ baseEdges := by
      have himg : ∀ i : ZMod (2 * 3), Sym2.map τ s(oppMap 1 i, oppMap 1 (i + 1)) ∈ baseEdges := by
        intro i
        rcases hedges i with ⟨j, hj⟩
        have hc := congrArg (Sym2.map σ₁.symm) hj
        simp only [sym2_map_mk'', hcomp1, hcomp2] at hc
        rw [sym2_map_mk'', hc]
        rcases zmod6_cases'' j with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      intro e he
      simp only [baseEdges, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact himg 0
      · exact himg 1
      · exact himg 2
      · exact himg 3
      · exact himg 4
      · exact himg 5
    have hτ0 : τ 0 = 0 := by
      have hadj : ∀ x : ZMod 5, x ≠ 0 → s(τ 0, τ x) ∈ baseEdges := by
        intro x hx
        have hmem : s(0, x) ∈ baseEdges := by
          rcases zmod5_cases' x with rfl | rfl | rfl | rfl | rfl
          · exact (hx rfl).elim
          · decide
          · decide
          · decide
          · decide
        simpa [sym2_map_mk''] using hτ_edge _ hmem
      by_contra hne0
      have hcard : ∀ y : ZMod 5, y ≠ 0 → ∃ z : ZMod 5, z ≠ y ∧ s(y, z) ∉ baseEdges := by
        intro y hy
        rcases zmod5_cases' y with rfl | rfl | rfl | rfl | rfl
        · exact (hy rfl).elim
        · exact ⟨3, by decide, by decide⟩
        · exact ⟨3, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
      rcases hcard (τ 0) hne0 with ⟨z, hzy, hznot⟩
      have hsz : τ.symm z ≠ 0 := fun h => hzy (by rw [← h, Equiv.apply_symm_apply])
      have hmem := hadj (τ.symm z) hsz
      rw [Equiv.apply_symm_apply] at hmem
      exact hznot hmem
    have hpair : ∀ a b : ZMod 5, s(a, b) ∈ baseEdges → a ≠ 0 → b ≠ 0 →
        s(τ a, τ b) = s(1, 2) ∨ s(τ a, τ b) = s(3, 4) := by
      intro a b hab ha hb
      have hm := hτ_edge s(a, b) hab
      have hane : τ a ≠ 0 := fun h => ha (τ.injective (h.trans hτ0.symm))
      have hbne : τ b ≠ 0 := fun h => hb (τ.injective (h.trans hτ0.symm))
      simp only [sym2_map_mk'', baseEdges, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h | h
      · rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (hane h1).elim
        · exact (hbne h2).elim
      · exact Or.inl h
      · rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact (hbne h2).elim
        · exact (hane h1).elim
      · rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (hane h1).elim
        · exact (hbne h2).elim
      · exact Or.inr h
      · rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact (hbne h2).elim
        · exact (hane h1).elim
    have h12 := hpair 1 2 (by decide) (by decide) (by decide)
    have h34 := hpair 3 4 (by decide) (by decide) (by decide)
    have hτ_h : ∃ h : DihedralGroup 4, τ = (oppVertHom h)⁻¹ := by
      rw [Sym2.eq_iff, Sym2.eq_iff] at h12 h34
      have h13 : τ 1 ≠ τ 3 := fun h => (by decide : (1 : ZMod 5) ≠ 3) (τ.injective h)
      have h14 : τ 1 ≠ τ 4 := fun h => (by decide : (1 : ZMod 5) ≠ 4) (τ.injective h)
      rcases h12 with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
        rcases h34 with (⟨h3, h4⟩ | ⟨h3, h4⟩) | (⟨h3, h4⟩ | ⟨h3, h4⟩)
      · exact (h13 (h1.trans h3.symm)).elim
      · exact (h14 (h1.trans h4.symm)).elim
      · refine ⟨DihedralGroup.r 0, ?_⟩; rw [← map_inv]; ext x
        rcases zmod5_cases' x with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [hτ0, h1, h2, h3, h4]; rfl)
      · refine ⟨DihedralGroup.sr 1, ?_⟩; rw [← map_inv]; ext x
        rcases zmod5_cases' x with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [hτ0, h1, h2, h3, h4]; rfl)
      · exact (h14 (h1.trans h4.symm)).elim
      · exact (h13 (h1.trans h3.symm)).elim
      · refine ⟨DihedralGroup.sr 3, ?_⟩; rw [← map_inv]; ext x
        rcases zmod5_cases' x with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [hτ0, h1, h2, h3, h4]; rfl)
      · refine ⟨DihedralGroup.r 2, ?_⟩; rw [← map_inv]; ext x
        rcases zmod5_cases' x with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [hτ0, h1, h2, h3, h4]; rfl)
      · refine ⟨DihedralGroup.sr 0, ?_⟩; rw [← map_inv]; ext x
        rcases zmod5_cases' x with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [hτ0, h1, h2, h3, h4]; rfl)
      · refine ⟨DihedralGroup.r 3, ?_⟩; rw [← map_inv]; ext x
        rcases zmod5_cases' x with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [hτ0, h1, h2, h3, h4]; rfl)
      · exact (h13 (h1.trans h3.symm)).elim
      · exact (h14 (h1.trans h4.symm)).elim
      · refine ⟨DihedralGroup.r 1, ?_⟩; rw [← map_inv]; ext x
        rcases zmod5_cases' x with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [hτ0, h1, h2, h3, h4]; rfl)
      · refine ⟨DihedralGroup.sr 2, ?_⟩; rw [← map_inv]; ext x
        rcases zmod5_cases' x with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [hτ0, h1, h2, h3, h4]; rfl)
      · exact (h14 (h1.trans h4.symm)).elim
      · exact (h13 (h1.trans h3.symm)).elim
    rcases hτ_h with ⟨h, hh⟩
    have hσ_eq : σ₁ * (oppVertHom h)⁻¹ = σ₂ := by rw [← hh]; ext x; simp [τ]
    refine ⟨h, Prod.ext (by
        change dihedralZModHom 5 1 * σ₁ * (oppVertHom h)⁻¹ = σ₂
        rwa [map_one, one_mul]) ?_⟩
    have hdiag2 : pentDiagram (oppMap σ₂) (oppActMatching h M₁) = pentDiagram (oppMap σ₂) M₂ := by
      have hsm := pentDiagram_opp_smul 1 h σ₁ M₁
      simp only [map_one, one_mul, one_smul] at hsm
      rw [hσ_eq] at hsm; rw [hsm, hdiag]
    have hedge_inj := ((isValidPentagonMap_iff).mp (isValidPentagonMap_oppMap σ₂)).2
    ext i
    set M₁' := oppActMatching h M₁
    have hmem : s(s(oppMap σ₂ i, oppMap σ₂ (i + 1)),
        s(oppMap σ₂ (M₁'.mate i), oppMap σ₂ (M₁'.mate i + 1))) ∈ pentDiagram (oppMap σ₂) M₂ := by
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
  have horb := orbitQuotientEquivOfFiber'' f hf_surj hf_eqv hf_fiber
  rw [Nat.card_congr horb, Nat.card_eq_fintype_card]
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (DihedralGroup 5 × DihedralGroup 4) (Equiv.Perm (ZMod 5) × ParityMatching 3)
  have hcardG : Fintype.card (DihedralGroup 5 × DihedralGroup 4) = 80 := by
    rw [Fintype.card_prod, DihedralGroup.card, DihedralGroup.card]
  rw [hcardG] at hburn
  have hfix : ∀ gh : DihedralGroup 5 × DihedralGroup 4,
      Fintype.card (MulAction.fixedBy (Equiv.Perm (ZMod 5) × ParityMatching 3) gh) =
        Fintype.card { σ : Equiv.Perm (ZMod 5) //
          dihedralZModHom 5 gh.1 * σ = σ * oppVertHom gh.2 } *
        Fintype.card { M : ParityMatching 3 // oppActMatching gh.2 M = M } := by
    rintro ⟨g, h⟩
    have he : Nonempty (MulAction.fixedBy (Equiv.Perm (ZMod 5) × ParityMatching 3) (g, h) ≃
        { σ : Equiv.Perm (ZMod 5) // dihedralZModHom 5 g * σ = σ * oppVertHom h } ×
        { M : ParityMatching 3 // oppActMatching h M = M }) := ⟨
      { toFun := fun ⟨⟨σ, M⟩, hfix⟩ =>
          have h1 : dihedralZModHom 5 g * σ * (oppVertHom h)⁻¹ = σ := congrArg Prod.fst hfix
          (⟨σ, by
              calc dihedralZModHom 5 g * σ
                  = (dihedralZModHom 5 g * σ * (oppVertHom h)⁻¹) * oppVertHom h := by group
                _ = σ * oppVertHom h := by rw [h1]⟩,
           ⟨M, congrArg Prod.snd hfix⟩)
        invFun := fun ⟨⟨σ, hσ⟩, ⟨M, hM⟩⟩ =>
          ⟨(σ, M), Prod.ext (by
              change dihedralZModHom 5 g * σ * (oppVertHom h)⁻¹ = σ
              rw [hσ]; group) hM⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }⟩
    rcases he with ⟨e⟩
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hconj_h : ∀ h : DihedralGroup 4,
      (h = DihedralGroup.r 2 ∨ h = DihedralGroup.sr 0 ∨ h = DihedralGroup.sr 2) →
      ∃ τ : Equiv.Perm (ZMod 5),
        τ * dihedralZModHom 5 (DihedralGroup.sr 0) * τ⁻¹ = oppVertHom h := by
    rintro h (rfl | rfl | rfl)
    · refine ⟨Equiv.swap 2 4, ?_⟩
      ext x
      rcases zmod5_cases' x with rfl | rfl | rfl | rfl | rfl <;>
        (simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, dihedralZModHom_sr]; rfl)
    · refine ⟨Equiv.swap 3 4, ?_⟩
      ext x
      rcases zmod5_cases' x with rfl | rfl | rfl | rfl | rfl <;>
        (simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, dihedralZModHom_sr]; rfl)
    · refine ⟨1, ?_⟩
      ext x
      rcases zmod5_cases' x with rfl | rfl | rfl | rfl | rfl <;>
        (simp [dihedralZModHom_sr]; rfl)
  have hsr_sq : ∀ k : ZMod 5, (dihedralZModHom 5 (DihedralGroup.sr k)) ^ 2 = 1 := fun k => by
    rw [← map_pow, sq, DihedralGroup.sr_mul_sr, sub_self]; exact map_one _
  have hperm_cnt : ∀ (g : DihedralGroup 5) (h : DihedralGroup 4),
      Fintype.card { σ : Equiv.Perm (ZMod 5) //
        dihedralZModHom 5 g * σ = σ * oppVertHom h } = oppPermCnt g h := by
    intro g h
    have hr0 : (1 : Equiv.Perm (ZMod 5)) = dihedralZModHom 5 (DihedralGroup.r 0) :=
      (map_one _).symm
    cases h with
    | r a =>
      rcases zmod4_cases a with rfl | rfl | rfl | rfl
      · cases g with
        | r k =>
          rcases zmod5_cases' k with rfl | rfl | rfl | rfl | rfl
          · change Fintype.card { σ : Equiv.Perm (ZMod 5) //
                dihedralZModHom 5 (DihedralGroup.r 0) * σ = σ * 1 } = 120
            rw [← hr0, card_centralizer_one'', ZMod.card]; rfl
          · exact perm_conj_empty_of_fix_card_ne'' _ _ (by
              rw [card_fix_dihedralZModHom_5]; decide)
          · exact perm_conj_empty_of_fix_card_ne'' _ _ (by
              rw [card_fix_dihedralZModHom_5]; decide)
          · exact perm_conj_empty_of_fix_card_ne'' _ _ (by
              rw [card_fix_dihedralZModHom_5]; decide)
          · exact perm_conj_empty_of_fix_card_ne'' _ _ (by
              rw [card_fix_dihedralZModHom_5]; decide)
        | sr k =>
          exact perm_conj_empty_of_fix_card_ne'' _ _ (by
            rw [card_fix_dihedralZModHom_5]; dsimp only; decide)
      · cases g with
        | r k =>
          rcases zmod5_cases' k with rfl | rfl | rfl | rfl | rfl <;>
            exact perm_conj_empty_of_fix_card_ne'' _ _ (by
              rw [card_fix_dihedralZModHom_5]; dsimp only; decide)
        | sr k =>
          exact perm_conj_empty_of_pow_ne2 _ _ 2 (hsr_sq k) (by decide)
      · cases g with
        | r k =>
          rcases zmod5_cases' k with rfl | rfl | rfl | rfl | rfl <;>
            exact perm_conj_empty_of_fix_card_ne'' _ _ (by
              rw [card_fix_dihedralZModHom_5]; dsimp only; decide)
        | sr k =>
          rcases conj_sr0_zmod5 k with ⟨τ₁, hτ₁⟩
          rcases hconj_h (DihedralGroup.r 2) (Or.inl rfl) with ⟨τ₂, hτ₂⟩
          rw [← conj_perm_card_eq'' _ _ _ _ τ₁ τ₂ hτ₁ hτ₂]
          exact card_centralizer_sr0_zmod5
      · cases g with
        | r k =>
          rcases zmod5_cases' k with rfl | rfl | rfl | rfl | rfl <;>
            exact perm_conj_empty_of_fix_card_ne'' _ _ (by
              rw [card_fix_dihedralZModHom_5]; dsimp only; decide)
        | sr k =>
          exact perm_conj_empty_of_pow_ne2 _ _ 2 (hsr_sq k) (by decide)
    | sr a =>
      rcases zmod4_cases a with rfl | rfl | rfl | rfl
      · cases g with
        | r k =>
          rcases zmod5_cases' k with rfl | rfl | rfl | rfl | rfl <;>
            exact perm_conj_empty_of_fix_card_ne'' _ _ (by
              rw [card_fix_dihedralZModHom_5]; dsimp only; decide)
        | sr k =>
          rcases conj_sr0_zmod5 k with ⟨τ₁, hτ₁⟩
          rcases hconj_h (DihedralGroup.sr 0) (Or.inr (Or.inl rfl)) with ⟨τ₂, hτ₂⟩
          rw [← conj_perm_card_eq'' _ _ _ _ τ₁ τ₂ hτ₁ hτ₂]
          exact card_centralizer_sr0_zmod5
      · cases g with
        | r k =>
          rcases zmod5_cases' k with rfl | rfl | rfl | rfl | rfl <;>
            exact perm_conj_empty_of_fix_card_ne'' _ _ (by
              rw [card_fix_dihedralZModHom_5]; dsimp only; decide)
        | sr k =>
          exact perm_conj_empty_of_fix_card_ne'' _ _ (by
            rw [card_fix_dihedralZModHom_5]; dsimp only; decide)
      · cases g with
        | r k =>
          rcases zmod5_cases' k with rfl | rfl | rfl | rfl | rfl <;>
            exact perm_conj_empty_of_fix_card_ne'' _ _ (by
              rw [card_fix_dihedralZModHom_5]; dsimp only; decide)
        | sr k =>
          rcases conj_sr0_zmod5 k with ⟨τ₁, hτ₁⟩
          rcases hconj_h (DihedralGroup.sr 2) (Or.inr (Or.inr rfl)) with ⟨τ₂, hτ₂⟩
          rw [← conj_perm_card_eq'' _ _ _ _ τ₁ τ₂ hτ₁ hτ₂]
          exact card_centralizer_sr0_zmod5
      · cases g with
        | r k =>
          rcases zmod5_cases' k with rfl | rfl | rfl | rfl | rfl <;>
            exact perm_conj_empty_of_fix_card_ne'' _ _ (by
              rw [card_fix_dihedralZModHom_5]; dsimp only; decide)
        | sr k =>
          exact perm_conj_empty_of_fix_card_ne'' _ _ (by
            rw [card_fix_dihedralZModHom_5]; dsimp only; decide)
  have hm_r0 : Fintype.card { M : ParityMatching 3 // oppActMatching (DihedralGroup.r 0) M = M } =
      6 := by
    have he : Nonempty ({ M : ParityMatching 3 // oppActMatching (DihedralGroup.r 0) M = M } ≃
        ParityMatching 3) := ⟨
      { toFun := Subtype.val
        invFun := fun M => ⟨M, by ext x; simp [oppActMatching, map_one]⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }⟩
    rcases he with ⟨e⟩
    rw [Fintype.card_congr e, ParityMatching.card_parityMatching]
    norm_num [Nat.factorial]
  have hm_r2 : Fintype.card { M : ParityMatching 3 // oppActMatching (DihedralGroup.r 2) M = M } =
      2 := by
    have he : Nonempty ({ M : ParityMatching 3 // oppActMatching (DihedralGroup.r 2) M = M } ≃
        Bool) := ⟨
      { toFun := fun ⟨M, _⟩ => decide (M.mate 0 = 3)
        invFun := fun b =>
          ⟨⟨oppR2MatchFun b, oppR2MatchFun_invol b, oppR2MatchFun_parity b⟩,
           by ext x; exact oppR2MatchFun_fix b x⟩
        left_inv := fun ⟨M, hM⟩ => by
          have heqv : ∀ x : ZMod (2 * 3), M.mate (oppEdgeHom (DihedralGroup.r 2) x) =
              oppEdgeHom (DihedralGroup.r 2) (M.mate x) := fun x => by
            have hx := congrFun (congrArg ParityMatching.mate hM) (oppEdgeHom (DihedralGroup.r 2) x)
            change oppEdgeHom (DihedralGroup.r 2) (M.mate ((oppEdgeHom (DihedralGroup.r 2))⁻¹
              (oppEdgeHom (DihedralGroup.r 2) x))) = _ at hx
            rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hx
            exact hx.symm
          have h4_fix : oppEdgeHom (DihedralGroup.r 2) (M.mate 4) = M.mate 4 := by
            have := heqv 4
            have h44 : oppEdgeHom (DihedralGroup.r 2) 4 = 4 := rfl
            rw [h44] at this; exact this.symm
          have h4_odd : sideParity 3 (M.mate 4) = 1 := by
            rw [M.parity_mate, sideParity_val]; decide
          have hM4 : M.mate 4 = 1 := by
            rcases zmod6_cases'' (M.mate 4) with hy | hy | hy | hy | hy | hy
            · exfalso; rw [hy, sideParity_val] at h4_odd; exact (by decide : _ ≠ _) h4_odd
            · exact hy
            · exfalso; rw [hy, sideParity_val] at h4_odd; exact (by decide : _ ≠ _) h4_odd
            · exfalso; rw [hy] at h4_fix; exact (by decide : _ ≠ _) h4_fix
            · exfalso; rw [hy, sideParity_val] at h4_odd; exact (by decide : _ ≠ _) h4_odd
            · exfalso; rw [hy] at h4_fix; exact (by decide : _ ≠ _) h4_fix
          have hM1 : M.mate 1 = 4 := by rw [← hM4, M.involutive]
          have h0_odd : sideParity 3 (M.mate 0) = 1 := by
            rw [M.parity_mate, sideParity_val]; decide
          have h0_ne1 : M.mate 0 ≠ 1 := fun h =>
            (by decide : (0 : ZMod (2 * 3)) ≠ 4) (by
              have h' := congrArg M.mate (h.trans hM4.symm)
              rw [M.involutive, M.involutive] at h'
              exact h')
          have hM0_cases : M.mate 0 = 3 ∨ M.mate 0 = 5 := by
            rcases zmod6_cases'' (M.mate 0) with hy | hy | hy | hy | hy | hy
            · exfalso; rw [hy, sideParity_val] at h0_odd; exact (by decide : _ ≠ _) h0_odd
            · exact (h0_ne1 hy).elim
            · exfalso; rw [hy, sideParity_val] at h0_odd; exact (by decide : _ ≠ _) h0_odd
            · exact Or.inl hy
            · exfalso; rw [hy, sideParity_val] at h0_odd; exact (by decide : _ ≠ _) h0_odd
            · exact Or.inr hy
          have hM2 : M.mate 2 = oppEdgeHom (DihedralGroup.r 2) (M.mate 0) := by
            have := heqv 0
            have h02 : oppEdgeHom (DihedralGroup.r 2) 0 = 2 := rfl
            rwa [h02] at this
          apply Subtype.ext; ext x
          rcases hM0_cases with h0 | h0
          · have h2 : M.mate 2 = 5 := by rw [hM2, h0]; rfl
            have h3 : M.mate 3 = 0 := by rw [← h0, M.involutive]
            have h5 : M.mate 5 = 2 := by rw [← h2, M.involutive]
            rcases zmod6_cases'' x with rfl | rfl | rfl | rfl | rfl | rfl <;>
              (simp only [h0, hM1, h2, h3, hM4, h5]; decide)
          · have h2 : M.mate 2 = 3 := by rw [hM2, h0]; rfl
            have h5 : M.mate 5 = 0 := by rw [← h0, M.involutive]
            have h3 : M.mate 3 = 2 := by rw [← h2, M.involutive]
            rcases zmod6_cases'' x with rfl | rfl | rfl | rfl | rfl | rfl <;>
              (simp only [h0, hM1, h2, h3, hM4, h5]; decide)
        right_inv := fun b => by cases b <;> decide }⟩
    rcases he with ⟨e⟩
    rw [Fintype.card_congr e, Fintype.card_bool]
  have hm_sr0 : Fintype.card { M : ParityMatching 3 // oppActMatching (DihedralGroup.sr 0) M = M } =
      4 := by
    have hiff : ∀ M : ParityMatching 3,
        oppActMatching (DihedralGroup.sr 0) M = M ↔
          M ∈ MulAction.fixedBy (ParityMatching 3) (DihedralGroup.r (3 : ZMod (2 * 3))) := by
      intro M
      rw [← pentActMatching_fix_iff]
      have h1 : ∀ y : ZMod (2 * 3), oppEdgeHom (DihedralGroup.sr 0) y =
          dihedralZModHom (2 * 3) (DihedralGroup.r 3) y := fun y => by
        rw [dihedralZModHom_r]
        rcases zmod6_cases'' y with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have h2 : ∀ y : ZMod (2 * 3), (oppEdgeHom (DihedralGroup.sr 0))⁻¹ y =
          (dihedralZModHom (2 * 3) (DihedralGroup.r 3))⁻¹ y := fun y => by
        rw [← map_inv, ← map_inv]; change oppEdgeHom (DihedralGroup.sr 0) y =
          dihedralZModHom (2 * 3) (DihedralGroup.r (-3)) y
        rw [dihedralZModHom_r]
        rcases zmod6_cases'' y with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have hsame : oppActMatching (DihedralGroup.sr 0) M =
          pentActMatching (DihedralGroup.r 3) M := by
        ext x
        rw [pentActMatching_mate]
        change oppEdgeHom (DihedralGroup.sr 0) (M.mate ((oppEdgeHom (DihedralGroup.sr 0))⁻¹ x)) = _
        rw [h1, h2]
      rw [hsame]
    have he : Nonempty ({ M : ParityMatching 3 // oppActMatching (DihedralGroup.sr 0) M = M } ≃
        MulAction.fixedBy (ParityMatching 3) (DihedralGroup.r (3 : ZMod (2 * 3)))) := ⟨
      { toFun := fun ⟨M, hM⟩ => ⟨M, (hiff M).mp hM⟩
        invFun := fun ⟨M, hM⟩ => ⟨M, (hiff M).mpr hM⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }⟩
    rcases he with ⟨e⟩
    rw [Fintype.card_congr e]
    have h3 := card_fixedBy_r_half_odd (n := 3) ⟨1, rfl⟩
    rw [Nat.cast_ofNat] at h3
    rw [h3]; norm_num [involutionCount_three]
  have hm_sr2 : Fintype.card { M : ParityMatching 3 // oppActMatching (DihedralGroup.sr 2) M = M } =
      4 := by
    have hiff : ∀ M : ParityMatching 3,
        oppActMatching (DihedralGroup.sr 2) M = M ↔
          M ∈ MulAction.fixedBy (ParityMatching 3) (DihedralGroup.sr (5 : ZMod (2 * 3))) := by
      intro M
      rw [← pentActMatching_fix_iff]
      have h1 : ∀ y : ZMod (2 * 3), oppEdgeHom (DihedralGroup.sr 2) y =
          dihedralZModHom (2 * 3) (DihedralGroup.sr 5) y := fun y => by
        rw [dihedralZModHom_sr]
        rcases zmod6_cases'' y with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have h2 : ∀ y : ZMod (2 * 3), (oppEdgeHom (DihedralGroup.sr 2))⁻¹ y =
          (dihedralZModHom (2 * 3) (DihedralGroup.sr 5))⁻¹ y := fun y => by
        rw [← map_inv, ← map_inv]; change oppEdgeHom (DihedralGroup.sr 2) y =
          dihedralZModHom (2 * 3) (DihedralGroup.sr 5) y
        exact h1 y
      have hsame : oppActMatching (DihedralGroup.sr 2) M =
          pentActMatching (DihedralGroup.sr 5) M := by
        ext x
        rw [pentActMatching_mate]
        change oppEdgeHom (DihedralGroup.sr 2) (M.mate ((oppEdgeHom (DihedralGroup.sr 2))⁻¹ x)) = _
        rw [h1, h2]
      rw [hsame]
    have he : Nonempty ({ M : ParityMatching 3 // oppActMatching (DihedralGroup.sr 2) M = M } ≃
        MulAction.fixedBy (ParityMatching 3) (DihedralGroup.sr (5 : ZMod (2 * 3)))) := ⟨
      { toFun := fun ⟨M, hM⟩ => ⟨M, (hiff M).mp hM⟩
        invFun := fun ⟨M, hM⟩ => ⟨M, (hiff M).mpr hM⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }⟩
    rcases he with ⟨e⟩
    rw [Fintype.card_congr e]
    have hs5 := card_fixedBy_sr_odd (n := 3) (5 : ZMod (2 * 3)) (by decide)
    rw [hs5]; norm_num [involutionCount_three]
  have hsum : ∑ gh : DihedralGroup 5 × DihedralGroup 4,
      Fintype.card (MulAction.fixedBy (Equiv.Perm (ZMod 5) × ParityMatching 3) gh) = 1120 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ g : DihedralGroup 5,
        ∑ h : DihedralGroup 4,
          Fintype.card (MulAction.fixedBy (Equiv.Perm (ZMod 5) × ParityMatching 3) (g, h)) =
          match g with
          | DihedralGroup.r k => if k.val = 0 then 720 else 0
          | DihedralGroup.sr _ => 80 := by
      intro g
      simp only [hfix, hperm_cnt, sum_dihedral4]
      have hv40 : (0 : ZMod 4).val = 0 := rfl
      have hv41 : (1 : ZMod 4).val = 1 := rfl
      have hv42 : (2 : ZMod 4).val = 2 := rfl
      have hv43 : (3 : ZMod 4).val = 3 := rfl
      have hv50 : (0 : ZMod 5).val = 0 := rfl
      have hv51 : (1 : ZMod 5).val = 1 := rfl
      have hv52 : (2 : ZMod 5).val = 2 := rfl
      have hv53 : (3 : ZMod 5).val = 3 := rfl
      have hv54 : (4 : ZMod 5).val = 4 := rfl
      cases g with
      | r k =>
        rcases zmod5_cases' k with rfl | rfl | rfl | rfl | rfl
        · rw [hm_r0]; simp [oppPermCnt, hv40, hv41, hv42, hv43, hv50]
        · simp [oppPermCnt, hv40, hv41, hv42, hv43, hv51]
        · simp [oppPermCnt, hv40, hv41, hv42, hv43, hv52]
        · simp [oppPermCnt, hv40, hv41, hv42, hv43, hv53]
        · simp [oppPermCnt, hv40, hv41, hv42, hv43, hv54]
      | sr k =>
        simp [oppPermCnt, hv40, hv41, hv42, hv43, hm_r2, hm_sr0, hm_sr2]
    simp only [hinner, sum_dihedral5]
    decide
  rw [hsum] at hburn
  change Fintype.card (Quotient _) = 14
  omega

/-- Section 5 (`main.tex:465`): merging any pair of vertices of a cyclic hexagon into 5 circle
points (without collapsing two sides onto the same chord) and quotienting by rotations and
reflections ($D_5$) yields exactly `54` distinct pentagon diagrams (`40` adjacent/tangent-center
diagrams plus `14` opposite/two-triangle diagrams). -/
theorem card_pentagonDiagram_orbits :
    Nat.card (MulAction.orbitRel.Quotient (DihedralGroup 5) PentagonDiagram) = 54 := by
  classical
  have he : MulAction.orbitRel.Quotient (DihedralGroup 5) PentagonDiagram ≃
      MulAction.orbitRel.Quotient (DihedralGroup 5) AdjPentagonDiagram ⊕
      MulAction.orbitRel.Quotient (DihedralGroup 5) OppPentagonDiagram :=
    { toFun := Quotient.lift
        (fun d : PentagonDiagram =>
          if h : hasTangentLoop d.diagram then
            Sum.inl (Quotient.mk (MulAction.orbitRel (DihedralGroup 5) AdjPentagonDiagram) ⟨d, h⟩)
          else
            Sum.inr (Quotient.mk (MulAction.orbitRel (DihedralGroup 5) OppPentagonDiagram) ⟨d, h⟩))
        (by
          intro d₁ d₂ hrel
          rcases hrel with ⟨g, hg⟩
          dsimp only at hg
          have hiff : hasTangentLoop d₁.diagram ↔ hasTangentLoop d₂.diagram := by
            rw [← hg, pentagonDiagram_smul_diagram]; exact hasTangentLoop_smul g d₂.diagram
          by_cases h2 : hasTangentLoop d₂.diagram
          · have h1 : hasTangentLoop d₁.diagram := hiff.mpr h2
            simp only [h1, h2, ↓reduceDIte]
            exact congrArg Sum.inl (Quotient.sound ⟨g, AdjPentagonDiagram.ext hg⟩)
          · have h1 : ¬hasTangentLoop d₁.diagram := fun h => h2 (hiff.mp h)
            simp only [h1, h2, ↓reduceDIte]
            exact congrArg Sum.inr (Quotient.sound ⟨g, OppPentagonDiagram.ext hg⟩))
      invFun := Sum.elim
        (Quotient.lift (fun d : AdjPentagonDiagram =>
          Quotient.mk (MulAction.orbitRel (DihedralGroup 5) PentagonDiagram) d.toDiagram)
          (fun _ _ ⟨g, hg⟩ => Quotient.sound ⟨g, congrArg AdjPentagonDiagram.toDiagram hg⟩))
        (Quotient.lift (fun d : OppPentagonDiagram =>
          Quotient.mk (MulAction.orbitRel (DihedralGroup 5) PentagonDiagram) d.toDiagram)
          (fun _ _ ⟨g, hg⟩ => Quotient.sound ⟨g, congrArg OppPentagonDiagram.toDiagram hg⟩))
      left_inv := fun q => Quotient.inductionOn q fun d => by
        by_cases h : hasTangentLoop d.diagram <;> simp [h]
      right_inv := fun s => by
        rcases s with q | q
        · refine Quotient.inductionOn q fun ⟨d, hd⟩ => ?_
          simp [hd]
        · refine Quotient.inductionOn q fun ⟨d, hd⟩ => ?_
          simp [hd] }
  have hfinAdj : Finite (MulAction.orbitRel.Quotient (DihedralGroup 5) AdjPentagonDiagram) :=
    Nat.finite_of_card_ne_zero (by rw [card_adjPentagonDiagram_orbits]; decide)
  have hfinOpp : Finite (MulAction.orbitRel.Quotient (DihedralGroup 5) OppPentagonDiagram) :=
    Nat.finite_of_card_ne_zero (by rw [card_oppPentagonDiagram_orbits]; decide)
  rw [Nat.card_congr he, @Nat.card_sum _ _ hfinAdj hfinOpp, card_adjPentagonDiagram_orbits,
    card_oppPentagonDiagram_orbits]

end Papers.arxiv_2401_13002
