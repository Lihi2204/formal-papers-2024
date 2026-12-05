module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas Mifrani, "Efficient points in a sum of
   sets of alternatives", arXiv:2412.16331, https://arxiv.org/abs/2412.16331. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16331.Defs
public import Papers.arxiv_2412_16331.SumEquality
public import Papers.arxiv_2412_16331.IncomparableShifts
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Abelian and Euclidean Joint-Satisfiability Witnesses for Incomparable Shifts

This module provides non-vacuity and joint-satisfiability witnesses for Theorems 7–10 (`thm5`,
`thm6`, `thm7`, `thm8`) from Anas Mifrani, *Efficient points in a sum of sets of alternatives*
(`arXiv:2412.16331`), both on the canonical non-abelian ordered group
`Additive (TauCeti.HeisenbergGroup ℤ) × ℤ` and on the Euclidean plane `Fin 2 → ℝ` under
coordinatewise `(· ≥ ·)`.

## Main declarations

- `Papers.arxiv_2412_16331.heisProdOrder`, `Papers.arxiv_2412_16331.heisB1`,
  `Papers.arxiv_2412_16331.heisB2`.
- `Papers.arxiv_2412_16331.thm5_heisProd_nonvacuous`,
  `Papers.arxiv_2412_16331.thm6_heisProd_nonvacuous`,
  `Papers.arxiv_2412_16331.thm7_heisProd_nonvacuous`,
  `Papers.arxiv_2412_16331.thm8_heisProd_nonvacuous`.
- `Papers.arxiv_2412_16331.thm5_fin2_nonvacuous`,
  `Papers.arxiv_2412_16331.thm6_fin2_nonvacuous`,
  `Papers.arxiv_2412_16331.thm7_fin2_nonvacuous`,
  `Papers.arxiv_2412_16331.thm8_fin2_nonvacuous`.

## Source correspondence

- Section 3 & Section 5 (`sn-article.tex`, lines 775–1177, 1281–1468): joint-satisfiability
  witnesses for `thm5`–`thm8`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_16331

open Order
open scoped Pointwise

/-! ### Non-abelian Heisenberg-product ordered group and non-vacuity checks -/

section NonabelianWitness

/-- Property (P4) is downward-monotone with respect to subset inclusion on `B`. -/
theorem IsPropP4.mono {G : Type*} [AddGroup G] {R : G → G → Prop} {B₁ B₂ : Set G}
    (hSub : B₁ ⊆ B₂) (hP4 : IsPropP4 R B₂) : IsPropP4 R B₁ :=
  fun m p b hp hb hsum ↦ hP4 m p b hp (fun i ↦ hSub (hb i)) hsum

/-- Property (P5) is downward-monotone with respect to subset inclusion on `B`. -/
theorem IsPropP5.mono {G : Type*} [AddGroup G] {R : G → G → Prop} {B₁ B₂ : Set G}
    (hSub : B₁ ⊆ B₂) (hP5 : IsPropP5 R B₂) : IsPropP5 R B₁ :=
  IsPropP4.mono (R := flip R) hSub hP5

/-- Bi-invariant partial order on the non-abelian group
`Additive (TauCeti.HeisenbergGroup ℤ) × ℤ`: `u` dominates `v` when `d = u + (-v)` either satisfies
`0 < d.1.toMul.x + d.1.toMul.y ∧ 0 < d.2` or `d.1.toMul.x = 0 ∧ d.1.toMul.y = 0 ∧ d.1.toMul.z = 0
∧ 0 ≤ d.2`. -/
def heisProdOrder (u v : Additive (TauCeti.HeisenbergGroup ℤ) × ℤ) : Prop :=
  let d := u + (-v)
  (0 < d.1.toMul.x + d.1.toMul.y ∧ 0 < d.2) ∨
    (d.1.toMul.x = 0 ∧ d.1.toMul.y = 0 ∧ d.1.toMul.z = 0 ∧ 0 ≤ d.2)

/-- Definitional equality for `heisProdOrder`. -/
theorem heisProdOrder_def (u v : Additive (TauCeti.HeisenbergGroup ℤ) × ℤ) :
    heisProdOrder u v = (let d := u + (-v)
      (0 < d.1.toMul.x + d.1.toMul.y ∧ 0 < d.2) ∨
        (d.1.toMul.x = 0 ∧ d.1.toMul.y = 0 ∧ d.1.toMul.z = 0 ∧ 0 ≤ d.2)) := rfl

/-- Characterization of `heisProdOrder`. -/
@[simp, grind =]
lemma heisProdOrder_iff {u v : Additive (TauCeti.HeisenbergGroup ℤ) × ℤ} :
    heisProdOrder u v ↔
      ((0 < (u + (-v)).1.toMul.x + (u + (-v)).1.toMul.y ∧ 0 < (u + (-v)).2) ∨
        ((u + (-v)).1.toMul.x = 0 ∧ (u + (-v)).1.toMul.y = 0 ∧
          (u + (-v)).1.toMul.z = 0 ∧ 0 ≤ (u + (-v)).2)) :=
  Iff.rfl

/-- Reflexivity of `heisProdOrder`. -/
theorem heisProdOrder_refl (u : Additive (TauCeti.HeisenbergGroup ℤ) × ℤ) :
    heisProdOrder u u := by
  rw [heisProdOrder_iff, add_neg_cancel]
  simp

/-- Property (P1): transitivity of `heisProdOrder`. -/
theorem heisProdOrder_trans (u v w : Additive (TauCeti.HeisenbergGroup ℤ) × ℤ) :
    heisProdOrder u v → heisProdOrder v w → heisProdOrder u w := by
  simp only [heisProdOrder_iff]
  have hsum : u + (-w) = (u + (-v)) + (v + (-w)) := by
    rw [add_assoc, neg_add_cancel_left]
  rw [hsum]
  generalize u + (-v) = d₁
  generalize v + (-w) = d₂
  simp only [Prod.fst_add, Prod.snd_add, toMul_add, TauCeti.HeisenbergGroup.mul_x,
    TauCeti.HeisenbergGroup.mul_y, TauCeti.HeisenbergGroup.mul_z]
  rintro (⟨hxy₁, hw₁⟩ | ⟨hx₁, hy₁, hz₁, hw₁⟩) (⟨hxy₂, hw₂⟩ | ⟨hx₂, hy₂, hz₂, hw₂⟩)
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega, by simp [hx₁, hy₂, hz₁, hz₂], by omega⟩

/-- Property (P2): antisymmetry of `heisProdOrder`. -/
theorem heisProdOrder_antisymm (u v : Additive (TauCeti.HeisenbergGroup ℤ) × ℤ) :
    heisProdOrder u v → heisProdOrder v u → u = v := by
  simp only [heisProdOrder_iff]
  have hneg : v + (-u) = -(u + (-v)) := by rw [neg_add_rev, neg_neg]
  rw [hneg]
  intro h₁ h₂
  have hd0 : u + (-v) = 0 := by
    generalize u + (-v) = d at h₁ h₂
    simp only [Prod.fst_neg, Prod.snd_neg, toMul_neg, TauCeti.HeisenbergGroup.inv_x,
      TauCeti.HeisenbergGroup.inv_y, TauCeti.HeisenbergGroup.inv_z] at h₂
    rcases h₁ with ⟨hxy₁, hw₁⟩ | ⟨hx₁, hy₁, hz₁, hw₁⟩ <;>
      rcases h₂ with ⟨hxy₂, hw₂⟩ | ⟨hx₂, hy₂, hz₂, hw₂⟩
    · omega
    · omega
    · omega
    · ext <;> simp <;> omega
  exact eq_of_add_neg_eq_zero hd0

/-- Property (P3): bi-invariant isotonicity of `heisProdOrder`. -/
theorem isIsotone_heisProdOrder : IsIsotone heisProdOrder := by
  intro u v c h
  refine ⟨?_, ?_⟩
  · simp only [heisProdOrder_iff] at h ⊢
    have hconj : (c + u) + (-(c + v)) = (c + (u + (-v))) + (-c) := by
      rw [neg_add_rev]
      simp only [add_assoc]
    rw [hconj]
    generalize u + (-v) = d at h
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, toMul_add,
      toMul_neg, TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
      TauCeti.HeisenbergGroup.mul_z, TauCeti.HeisenbergGroup.inv_x, TauCeti.HeisenbergGroup.inv_y,
      TauCeti.HeisenbergGroup.inv_z] at h ⊢
    rcases h with ⟨hxy, hw⟩ | ⟨hx, hy, hz, hw⟩
    · exact Or.inl ⟨by ring_nf; omega, by ring_nf; omega⟩
    · exact Or.inr ⟨by omega, by omega, by simp [hx, hy, hz], by omega⟩
  · simp only [heisProdOrder_iff] at h ⊢
    rwa [neg_add_rev, add_assoc, ← add_assoc c (-c) (-v), add_neg_cancel, zero_add]

/-- First standard non-abelian incomparable shift `(Additive.ofMul ⟨1, 0, 0⟩, -1)` in
`Additive (TauCeti.HeisenbergGroup ℤ) × ℤ`. -/
def heisB1 : Additive (TauCeti.HeisenbergGroup ℤ) × ℤ :=
  (Additive.ofMul ⟨1, 0, 0⟩, -1)

/-- Definitional equality for `heisB1`. -/
theorem heisB1_def : heisB1 = (Additive.ofMul ⟨1, 0, 0⟩, -1) := rfl

/-- Second standard non-abelian incomparable shift `(Additive.ofMul ⟨0, 1, 0⟩, -1)` in
`Additive (TauCeti.HeisenbergGroup ℤ) × ℤ`. -/
def heisB2 : Additive (TauCeti.HeisenbergGroup ℤ) × ℤ :=
  (Additive.ofMul ⟨0, 1, 0⟩, -1)

/-- Definitional equality for `heisB2`. -/
theorem heisB2_def : heisB2 = (Additive.ofMul ⟨0, 1, 0⟩, -1) := rfl

/-- Non-commutativity of `Additive (TauCeti.HeisenbergGroup ℤ) × ℤ` witnessed on `heisB1` and
`heisB2`. -/
theorem heisB1_add_heisB2_ne : heisB1 + heisB2 ≠ heisB2 + heisB1 := by
  intro h
  have hz := congrArg (fun p : Additive (TauCeti.HeisenbergGroup ℤ) × ℤ ↦ p.1.toMul.z) h
  simp [heisB1, heisB2] at hz

/-- `heisB1` is incomparable with `0` under `heisProdOrder`. -/
theorem incomp_heisB1_zero : incomp heisProdOrder heisB1 0 := by
  simp [incomp_iff, heisProdOrder_iff, heisB1]

/-- `heisB2` is incomparable with `0` under `heisProdOrder`. -/
theorem incomp_heisB2_zero : incomp heisProdOrder heisB2 0 := by
  simp [incomp_iff, heisProdOrder_iff, heisB2]

private lemma heis_list_sum_props (L : List (Additive (TauCeti.HeisenbergGroup ℤ) × ℤ))
    (hL : ∀ g ∈ L, g ∈ ({0, heisB1, heisB2} : Set (Additive (TauCeti.HeisenbergGroup ℤ) × ℤ))) :
    0 ≤ L.sum.1.toMul.x ∧ 0 ≤ L.sum.1.toMul.y ∧ L.sum.2 ≤ 0 ∧
      L.sum.1.toMul.x + L.sum.1.toMul.y = -L.sum.2 := by
  induction L with
  | nil => simp
  | cons g gs ih =>
    have hgs := ih fun u hu ↦ hL u (List.mem_cons_of_mem g hu)
    have hg := hL g List.mem_cons_self
    rw [List.sum_cons]
    simp only [Prod.fst_add, Prod.snd_add, toMul_add, TauCeti.HeisenbergGroup.mul_x,
      TauCeti.HeisenbergGroup.mul_y]
    rcases hg with rfl | rfl | rfl
    · simp only [Prod.fst_zero, Prod.snd_zero, toMul_zero, TauCeti.HeisenbergGroup.one_x,
        TauCeti.HeisenbergGroup.one_y]
      omega
    · simp only [heisB1, toMul_ofMul]
      omega
    · simp only [heisB2, toMul_ofMul]
      omega

private lemma heis_eq_zero_of_mem_xy {g : Additive (TauCeti.HeisenbergGroup ℤ) × ℤ}
    (hg : g ∈ ({0, heisB1, heisB2} : Set (Additive (TauCeti.HeisenbergGroup ℤ) × ℤ)))
    (hx : g.1.toMul.x = 0) (hy : g.1.toMul.y = 0) : g = 0 := by
  rcases hg with rfl | rfl | rfl
  · rfl
  · simp [heisB1] at hx
  · simp [heisB2] at hy

/-- Property (P4) holds for `heisProdOrder` on `{0, heisB1, heisB2}`. -/
theorem isPropP4_heisProdOrder_set :
    IsPropP4 heisProdOrder {0, heisB1, heisB2} := by
  rw [isPropP4_iff_list]
  intro L hne hmem hsum
  obtain ⟨hxL, hyL, hwL, hbal⟩ := heis_list_sum_props L hmem
  simp only [heisProdOrder_iff, neg_zero, add_zero] at hsum
  have hxy0 : L.sum.1.toMul.x = 0 ∧ L.sum.1.toMul.y = 0 := by
    rcases hsum with ⟨_, hwPos⟩ | ⟨hx0, hy0, _, _⟩
    · omega
    · exact ⟨hx0, hy0⟩
  cases L with
  | nil => exact (hne rfl).elim
  | cons g gs =>
    have hgs := heis_list_sum_props gs fun u hu ↦ hmem u (List.mem_cons_of_mem g hu)
    have hgMem := hmem g List.mem_cons_self
    have hgBounds : 0 ≤ g.1.toMul.x ∧ 0 ≤ g.1.toMul.y := by
      rcases hgMem with rfl | rfl | rfl <;> simp [heisB1, heisB2]
    rw [List.sum_cons] at hxy0
    simp only [Prod.fst_add, toMul_add, TauCeti.HeisenbergGroup.mul_x,
      TauCeti.HeisenbergGroup.mul_y] at hxy0
    have hg0 : g = 0 := heis_eq_zero_of_mem_xy hgMem (by omega) (by omega)
    exact ⟨g, List.mem_cons_self, hg0 ▸ heisProdOrder_refl 0⟩

/-- Property (P5) holds for `heisProdOrder` on `{0, heisB1, heisB2}`. -/
theorem isPropP5_heisProdOrder_set :
    IsPropP5 heisProdOrder {0, heisB1, heisB2} := by
  rw [isPropP5_iff_list]
  intro L hne hmem hsum
  obtain ⟨hxL, hyL, hwL, hbal⟩ := heis_list_sum_props L hmem
  simp only [heisProdOrder_iff, zero_add, Prod.fst_neg, Prod.snd_neg, toMul_neg,
    TauCeti.HeisenbergGroup.inv_x, TauCeti.HeisenbergGroup.inv_y,
    TauCeti.HeisenbergGroup.inv_z] at hsum
  have hxy0 : L.sum.1.toMul.x = 0 ∧ L.sum.1.toMul.y = 0 := by
    rcases hsum with ⟨hnegxy, _⟩ | ⟨hx0, hy0, _, _⟩ <;> omega
  cases L with
  | nil => exact (hne rfl).elim
  | cons g gs =>
    have hgs := heis_list_sum_props gs fun u hu ↦ hmem u (List.mem_cons_of_mem g hu)
    have hgMem := hmem g List.mem_cons_self
    have hgBounds : 0 ≤ g.1.toMul.x ∧ 0 ≤ g.1.toMul.y := by
      rcases hgMem with rfl | rfl | rfl <;> simp [heisB1, heisB2]
    rw [List.sum_cons] at hxy0
    simp only [Prod.fst_add, toMul_add, TauCeti.HeisenbergGroup.mul_x,
      TauCeti.HeisenbergGroup.mul_y] at hxy0
    have hg0 : g = 0 := heis_eq_zero_of_mem_xy hgMem (by omega) (by omega)
    exact ⟨g, List.mem_cons_self, hg0 ▸ heisProdOrder_refl 0⟩

private def heisA : Set (Additive (TauCeti.HeisenbergGroup ℤ) × ℤ) :=
  {(Additive.ofMul ⟨1, 0, 0⟩, 1), (Additive.ofMul ⟨0, 1, 0⟩, 1), (0, 0)}

private lemma heisA_props :
    heisA.Finite ∧ heisA.Nonempty ∧ heisA.Nontrivial ∧
      (efficientSet heisProdOrder heisA).Nontrivial ∧
      efficientSet heisProdOrder heisA ≠ heisA := by
  let a₁ : Additive (TauCeti.HeisenbergGroup ℤ) × ℤ := (Additive.ofMul ⟨1, 0, 0⟩, 1)
  let a₂ : Additive (TauCeti.HeisenbergGroup ℤ) × ℤ := (Additive.ofMul ⟨0, 1, 0⟩, 1)
  let a₀ : Additive (TauCeti.HeisenbergGroup ℤ) × ℤ := (0, 0)
  have ha₁ : a₁ ∈ efficientSet heisProdOrder heisA := by
    refine ⟨by simp [heisA, a₁], ?_⟩
    rintro g (rfl | rfl | rfl) hsp
    · exact strictPart_irrefl _ _ hsp
    · have h1 := hsp.1
      simp [a₁] at h1
    · have h1 := hsp.1
      simp [a₁] at h1
  have ha₂ : a₂ ∈ efficientSet heisProdOrder heisA := by
    refine ⟨by simp [heisA, a₂], ?_⟩
    rintro g (rfl | rfl | rfl) hsp
    · have h1 := hsp.1
      simp [a₂] at h1
    · exact strictPart_irrefl _ _ hsp
    · have h1 := hsp.1
      simp [a₂] at h1
  have ha₁₂ : a₁ ≠ a₂ := by
    intro h
    have hx := congrArg (fun p : Additive (TauCeti.HeisenbergGroup ℤ) × ℤ ↦ p.1.toMul.x) h
    simp [a₁, a₂] at hx
  refine ⟨((Set.finite_singleton _).insert _).insert _, ⟨a₁, by simp [heisA, a₁]⟩,
    ⟨a₁, by simp [heisA, a₁], a₂, by simp [heisA, a₂], ha₁₂⟩, ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩, ?_⟩
  intro hEff
  have ha₀Eff : a₀ ∈ efficientSet heisProdOrder heisA := hEff.symm ▸ (by simp [heisA, a₀])
  have hsp : StrictPart heisProdOrder a₁ a₀ := by
    simp [strictPart_iff, heisProdOrder_iff, a₁, a₀]
  exact ha₀Eff.2 a₁ (by simp [heisA, a₁]) hsp

/-- Non-vacuity check for `thm5` on the non-abelian group
`Additive (TauCeti.HeisenbergGroup ℤ) × ℤ`. -/
theorem thm5_heisProd_nonvacuous :
    ∃ (A : Set (Additive (TauCeti.HeisenbergGroup ℤ) × ℤ))
      (b : Additive (TauCeti.HeisenbergGroup ℤ) × ℤ),
      (∃ u v : Additive (TauCeti.HeisenbergGroup ℤ) × ℤ, u + v ≠ v + u) ∧
      (∀ x, heisProdOrder x x) ∧
      (∀ x y z, heisProdOrder x y → heisProdOrder y z → heisProdOrder x z) ∧
      IsIsotone heisProdOrder ∧ IsPropP4 heisProdOrder {b} ∧
      A.Finite ∧ A.Nonempty ∧ A.Nontrivial ∧
      (efficientSet heisProdOrder A).Nontrivial ∧ efficientSet heisProdOrder A ≠ A ∧
      incomp heisProdOrder b 0 ∧
      efficientSet heisProdOrder (A + {b}) ≠ efficientSet heisProdOrder A := by
  obtain ⟨hAfin, hAne, hAnt, hEnt, hEffNe⟩ := heisA_props
  have hP4 : IsPropP4 heisProdOrder {heisB1} :=
    isPropP4_heisProdOrder_set.mono (by simp)
  exact ⟨heisA, heisB1, ⟨heisB1, heisB2, heisB1_add_heisB2_ne⟩, heisProdOrder_refl,
    heisProdOrder_trans, isIsotone_heisProdOrder, hP4, hAfin, hAne, hAnt, hEnt, hEffNe,
    incomp_heisB1_zero, thm5 heisProdOrder_refl heisProdOrder_trans isIsotone_heisProdOrder
      hP4 hAfin hAne incomp_heisB1_zero⟩

/-- Non-vacuity check for `thm6` on the non-abelian group
`Additive (TauCeti.HeisenbergGroup ℤ) × ℤ`. -/
theorem thm6_heisProd_nonvacuous :
    ∃ (A : Set (Additive (TauCeti.HeisenbergGroup ℤ) × ℤ))
      (b : Fin 2 → Additive (TauCeti.HeisenbergGroup ℤ) × ℤ),
      b 0 + b 1 ≠ b 1 + b 0 ∧
      (∀ x, heisProdOrder x x) ∧
      (∀ x y z, heisProdOrder x y → heisProdOrder y z → heisProdOrder x z) ∧
      IsIsotone heisProdOrder ∧ IsPropP4 heisProdOrder (Set.range b) ∧
      A.Finite ∧ A.Nonempty ∧ A.Nontrivial ∧
      (efficientSet heisProdOrder A).Nontrivial ∧ efficientSet heisProdOrder A ≠ A ∧
      (∀ l, incomp heisProdOrder (b l) 0) ∧
      efficientSet heisProdOrder (A + Set.range b) ≠ efficientSet heisProdOrder A := by
  obtain ⟨hAfin, hAne, hAnt, hEnt, hEffNe⟩ := heisA_props
  let b : Fin 2 → Additive (TauCeti.HeisenbergGroup ℤ) × ℤ := ![heisB1, heisB2]
  have hSub : Set.range b ⊆ {0, heisB1, heisB2} := by
    rintro _ ⟨i, rfl⟩
    match i with
    | ⟨0, _⟩ => simp [b]
    | ⟨1, _⟩ => simp [b]
  have hP4 : IsPropP4 heisProdOrder (Set.range b) := isPropP4_heisProdOrder_set.mono hSub
  have hbI : ∀ l, incomp heisProdOrder (b l) 0 := by
    intro l
    match l with
    | ⟨0, _⟩ => exact incomp_heisB1_zero
    | ⟨1, _⟩ => exact incomp_heisB2_zero
  exact ⟨heisA, b, heisB1_add_heisB2_ne, heisProdOrder_refl, heisProdOrder_trans,
    isIsotone_heisProdOrder, hP4, hAfin, hAne, hAnt, hEnt, hEffNe, hbI,
    thm6 b heisProdOrder_refl heisProdOrder_trans isIsotone_heisProdOrder hP4 hAfin hAne hbI⟩

/-- Non-vacuity check for `thm7` on the non-abelian group
`Additive (TauCeti.HeisenbergGroup ℤ) × ℤ`. -/
theorem thm7_heisProd_nonvacuous :
    ∃ (A : Set (Additive (TauCeti.HeisenbergGroup ℤ) × ℤ))
      (b : Additive (TauCeti.HeisenbergGroup ℤ) × ℤ),
      (∃ u v : Additive (TauCeti.HeisenbergGroup ℤ) × ℤ, u + v ≠ v + u) ∧
      (∀ x, heisProdOrder x x) ∧
      (∀ x y z, heisProdOrder x y → heisProdOrder y z → heisProdOrder x z) ∧
      IsIsotone heisProdOrder ∧ IsPropP5 heisProdOrder {0, b} ∧
      A.Finite ∧ A.Nonempty ∧ A.Nontrivial ∧
      (efficientSet heisProdOrder A).Nontrivial ∧ efficientSet heisProdOrder A ≠ A ∧
      incomp heisProdOrder b 0 ∧
      efficientSet heisProdOrder (A + {0, b}) ≠ efficientSet heisProdOrder A := by
  obtain ⟨hAfin, hAne, hAnt, hEnt, hEffNe⟩ := heisA_props
  have hP5 : IsPropP5 heisProdOrder {0, heisB1} :=
    isPropP5_heisProdOrder_set.mono (by simp [Set.insert_subset_iff])
  exact ⟨heisA, heisB1, ⟨heisB1, heisB2, heisB1_add_heisB2_ne⟩, heisProdOrder_refl,
    heisProdOrder_trans, isIsotone_heisProdOrder, hP5, hAfin, hAne, hAnt, hEnt, hEffNe,
    incomp_heisB1_zero, thm7 heisProdOrder_refl heisProdOrder_trans isIsotone_heisProdOrder
      hP5 hAfin hAne incomp_heisB1_zero⟩

/-- Non-vacuity check for `thm8` on the non-abelian group
`Additive (TauCeti.HeisenbergGroup ℤ) × ℤ`. -/
theorem thm8_heisProd_nonvacuous :
    ∃ (A : Set (Additive (TauCeti.HeisenbergGroup ℤ) × ℤ))
      (b : Fin 2 → Additive (TauCeti.HeisenbergGroup ℤ) × ℤ),
      b 0 + b 1 ≠ b 1 + b 0 ∧
      (∀ x, heisProdOrder x x) ∧
      (∀ x y z, heisProdOrder x y → heisProdOrder y z → heisProdOrder x z) ∧
      IsIsotone heisProdOrder ∧ IsPropP5 heisProdOrder (insert 0 (Set.range b)) ∧
      A.Finite ∧ A.Nonempty ∧ A.Nontrivial ∧
      (efficientSet heisProdOrder A).Nontrivial ∧ efficientSet heisProdOrder A ≠ A ∧
      (∀ l, incomp heisProdOrder (b l) 0) ∧
      efficientSet heisProdOrder (A + insert 0 (Set.range b)) ≠ efficientSet heisProdOrder A := by
  obtain ⟨hAfin, hAne, hAnt, hEnt, hEffNe⟩ := heisA_props
  let b : Fin 2 → Additive (TauCeti.HeisenbergGroup ℤ) × ℤ := ![heisB1, heisB2]
  have hSub : insert 0 (Set.range b) ⊆ {0, heisB1, heisB2} := by
    rintro x (rfl | ⟨i, rfl⟩)
    · simp
    · match i with
      | ⟨0, _⟩ => simp [b]
      | ⟨1, _⟩ => simp [b]
  have hP5 : IsPropP5 heisProdOrder (insert 0 (Set.range b)) :=
    isPropP5_heisProdOrder_set.mono hSub
  have hbI : ∀ l, incomp heisProdOrder (b l) 0 := by
    intro l
    match l with
    | ⟨0, _⟩ => exact incomp_heisB1_zero
    | ⟨1, _⟩ => exact incomp_heisB2_zero
  exact ⟨heisA, b, heisB1_add_heisB2_ne, heisProdOrder_refl, heisProdOrder_trans,
    isIsotone_heisProdOrder, hP5, hAfin, hAne, hAnt, hEnt, hEffNe, hbI,
    thm8 b heisProdOrder_refl heisProdOrder_trans isIsotone_heisProdOrder hP5 hAfin hAne hbI⟩

end NonabelianWitness

/-! ### Euclidean `Fin 2 → ℝ` non-vacuity checks -/

section EuclideanNonVacuity

private lemma fin2_list_sum_bounds (b₁ b₂ : Fin 2 → ℝ) (hb₁0 : 0 ≤ b₁ 0) (hb₁1 : b₁ 1 ≤ 0)
    (hb₂0 : 0 ≤ b₂ 0) (hb₂1 : b₂ 1 ≤ 0) (L : List (Fin 2 → ℝ))
    (hL : ∀ g ∈ L, g ∈ ({0, b₁, b₂} : Set (Fin 2 → ℝ))) :
    0 ≤ L.sum 0 ∧ L.sum 1 ≤ 0 := by
  induction L with
  | nil => simp
  | cons g gs ih =>
    have hgs := ih fun u hu ↦ hL u (List.mem_cons_of_mem g hu)
    have hg := hL g List.mem_cons_self
    rw [List.sum_cons, Pi.add_apply, Pi.add_apply]
    rcases hg with rfl | rfl | rfl
    · simpa using hgs
    · exact ⟨add_nonneg hb₁0 hgs.1, add_nonpos hb₁1 hgs.2⟩
    · exact ⟨add_nonneg hb₂0 hgs.1, add_nonpos hb₂1 hgs.2⟩

private lemma isPropP4_ge_incomp_set :
    IsPropP4 (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) {0, ![1, -2], ![2, -1]} := by
  rw [isPropP4_iff_list]
  intro L hne hmem hsum
  cases L with
  | nil => exact (hne rfl).elim
  | cons g gs =>
    have hgs := fin2_list_sum_bounds ![1, -2] ![2, -1] (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) gs fun u hu ↦ hmem u (List.mem_cons_of_mem g hu)
    have hg := hmem g List.mem_cons_self
    have h1 : 0 ≤ g 1 + gs.sum 1 := by simpa using hsum 1
    rcases hg with rfl | rfl | rfl
    · exact ⟨0, List.mem_cons_self, fun _ ↦ le_rfl⟩
    · exfalso
      have hneg : (![1, -2] : Fin 2 → ℝ) 1 + gs.sum 1 < 0 + 0 :=
        add_lt_add_of_lt_of_le (by norm_num) hgs.2
      rw [add_zero] at hneg
      exact (not_le_of_gt hneg) h1
    · exfalso
      have hneg : (![2, -1] : Fin 2 → ℝ) 1 + gs.sum 1 < 0 + 0 :=
        add_lt_add_of_lt_of_le (by norm_num) hgs.2
      rw [add_zero] at hneg
      exact (not_le_of_gt hneg) h1

private lemma isPropP5_ge_incomp_set :
    IsPropP5 (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) {0, ![1, -2], ![2, -1]} := by
  rw [isPropP5_iff_list]
  intro L hne hmem hsum
  cases L with
  | nil => exact (hne rfl).elim
  | cons g gs =>
    have hgs := fin2_list_sum_bounds ![1, -2] ![2, -1] (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) gs fun u hu ↦ hmem u (List.mem_cons_of_mem g hu)
    have hg := hmem g List.mem_cons_self
    have h0 : g 0 + gs.sum 0 ≤ 0 := by simpa using hsum 0
    rcases hg with rfl | rfl | rfl
    · exact ⟨0, List.mem_cons_self, fun _ ↦ le_rfl⟩
    · exfalso
      have hpos : 0 < (![1, -2] : Fin 2 → ℝ) 0 + gs.sum 0 :=
        add_pos_of_pos_of_nonneg (by norm_num) hgs.1
      exact (not_le_of_gt hpos) h0
    · exfalso
      have hpos : 0 < (![2, -1] : Fin 2 → ℝ) 0 + gs.sum 0 :=
        add_pos_of_pos_of_nonneg (by norm_num) hgs.1
      exact (not_le_of_gt hpos) h0

private lemma fin2A_props :
    ({![1, 0], ![0, 1], ![0, 0]} : Set (Fin 2 → ℝ)).Finite ∧
      ({![1, 0], ![0, 1], ![0, 0]} : Set (Fin 2 → ℝ)).Nonempty ∧
      ({![1, 0], ![0, 1], ![0, 0]} : Set (Fin 2 → ℝ)).Nontrivial ∧
      (efficientSet (· ≥ ·) ({![1, 0], ![0, 1], ![0, 0]} : Set (Fin 2 → ℝ))).Nontrivial ∧
      efficientSet (· ≥ ·) ({![1, 0], ![0, 1], ![0, 0]} : Set (Fin 2 → ℝ)) ≠
        {![1, 0], ![0, 1], ![0, 0]} := by
  let a₁ : Fin 2 → ℝ := ![1, 0]
  let a₂ : Fin 2 → ℝ := ![0, 1]
  let a₀ : Fin 2 → ℝ := ![0, 0]
  let A : Set (Fin 2 → ℝ) := {a₁, a₂, a₀}
  have ha₁ : a₁ ∈ efficientSet (· ≥ ·) A := by
    refine ⟨by simp [A], ?_⟩
    rintro g (rfl | rfl | rfl) hsp
    · exact strictPart_irrefl _ _ hsp
    · have h0 := hsp.1 0
      norm_num [a₁, a₂] at h0
    · have h0 := hsp.1 0
      norm_num [a₁, a₀] at h0
  have ha₂ : a₂ ∈ efficientSet (· ≥ ·) A := by
    refine ⟨by simp [A], ?_⟩
    rintro g (rfl | rfl | rfl) hsp
    · have h1 := hsp.1 1
      norm_num [a₁, a₂] at h1
    · exact strictPart_irrefl _ _ hsp
    · have h1 := hsp.1 1
      norm_num [a₂, a₀] at h1
  have ha₁₂ : a₁ ≠ a₂ := by
    intro h
    have h0 := congrFun h 0
    norm_num [a₁, a₂] at h0
  refine ⟨((Set.finite_singleton a₀).insert a₂).insert a₁, ⟨a₁, by simp [a₁]⟩,
    ⟨a₁, by simp [a₁], a₂, by simp [a₂], ha₁₂⟩, ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩, ?_⟩
  intro hEff
  have ha₀Eff : a₀ ∈ efficientSet (· ≥ ·) A := hEff.symm ▸ (by simp [a₀])
  have hsp : StrictPart (· ≥ ·) a₁ a₀ := by
    refine ⟨fun i ↦ ?_, fun hle ↦ ?_⟩
    · match i with
      | ⟨0, _⟩ => norm_num [a₁, a₀]
      | ⟨1, _⟩ => norm_num [a₁, a₀]
    · have h0 := hle 0
      norm_num [a₁, a₀] at h0
  exact ha₀Eff.2 a₁ (by simp [A, a₁]) hsp

private lemma incomp_ge_1_neg2 :
    incomp (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) ![1, -2] 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h 1
    norm_num at h1
  · have h0 := h 0
    norm_num at h0

private lemma incomp_ge_2_neg1 :
    incomp (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) ![2, -1] 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h 1
    norm_num at h1
  · have h0 := h 0
    norm_num at h0

/-- Non-vacuity check for `thm5` on `Fin 2 → ℝ` under `(· ≥ ·)`. -/
theorem thm5_fin2_nonvacuous :
    ∃ (A : Set (Fin 2 → ℝ)) (b : Fin 2 → ℝ),
      (∀ x : Fin 2 → ℝ, x ≥ x) ∧
      (∀ x y z : Fin 2 → ℝ, x ≥ y → y ≥ z → x ≥ z) ∧
      IsIsotone (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) ∧
      IsPropP4 (· ≥ ·) {b} ∧ A.Finite ∧ A.Nonempty ∧ A.Nontrivial ∧
      (efficientSet (· ≥ ·) A).Nontrivial ∧ efficientSet (· ≥ ·) A ≠ A ∧
      incomp (· ≥ ·) b 0 ∧
      efficientSet (· ≥ ·) (A + {b}) ≠ efficientSet (· ≥ ·) A := by
  obtain ⟨hAfin, hAne, hAnt, hEnt, hEffNe⟩ := fin2A_props
  let A : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1], ![0, 0]}
  let b : Fin 2 → ℝ := ![1, -2]
  have hRefl : ∀ x : Fin 2 → ℝ, x ≥ x := fun _ ↦ le_rfl
  have hTrans : ∀ x y z : Fin 2 → ℝ, x ≥ y → y ≥ z → x ≥ z := fun _ _ _ h1 h2 ↦ le_trans h2 h1
  have hP4 : IsPropP4 (· ≥ ·) {b} := isPropP4_ge_singleton 2 b
  exact ⟨A, b, hRefl, hTrans, isIsotone_ge, hP4, hAfin, hAne, hAnt, hEnt, hEffNe,
    incomp_ge_1_neg2, thm5 hRefl hTrans isIsotone_ge hP4 hAfin hAne incomp_ge_1_neg2⟩

/-- Non-vacuity check for `thm6` on `Fin 2 → ℝ` under `(· ≥ ·)`. -/
theorem thm6_fin2_nonvacuous :
    ∃ (A : Set (Fin 2 → ℝ)) (b : Fin 2 → Fin 2 → ℝ),
      b 0 ≠ b 1 ∧ (∀ x : Fin 2 → ℝ, x ≥ x) ∧
      (∀ x y z : Fin 2 → ℝ, x ≥ y → y ≥ z → x ≥ z) ∧
      IsIsotone (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) ∧
      IsPropP4 (· ≥ ·) (Set.range b) ∧ A.Finite ∧ A.Nonempty ∧ A.Nontrivial ∧
      (efficientSet (· ≥ ·) A).Nontrivial ∧ efficientSet (· ≥ ·) A ≠ A ∧
      (∀ l, incomp (· ≥ ·) (b l) 0) ∧
      efficientSet (· ≥ ·) (A + Set.range b) ≠ efficientSet (· ≥ ·) A := by
  obtain ⟨hAfin, hAne, hAnt, hEnt, hEffNe⟩ := fin2A_props
  let A : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1], ![0, 0]}
  let b : Fin 2 → Fin 2 → ℝ := ![![1, -2], ![2, -1]]
  have hRefl : ∀ x : Fin 2 → ℝ, x ≥ x := fun _ ↦ le_rfl
  have hTrans : ∀ x y z : Fin 2 → ℝ, x ≥ y → y ≥ z → x ≥ z := fun _ _ _ h1 h2 ↦ le_trans h2 h1
  have hSub : Set.range b ⊆ {0, ![1, -2], ![2, -1]} := by
    rintro _ ⟨i, rfl⟩
    match i with
    | ⟨0, _⟩ => simp [b]
    | ⟨1, _⟩ => simp [b]
  have hP4 : IsPropP4 (· ≥ ·) (Set.range b) := isPropP4_ge_incomp_set.mono hSub
  have hbI : ∀ l, incomp (· ≥ ·) (b l) 0 := by
    intro l
    match l with
    | ⟨0, _⟩ => exact incomp_ge_1_neg2
    | ⟨1, _⟩ => exact incomp_ge_2_neg1
  have hne : b 0 ≠ b 1 := by
    intro h
    have h0 := congrFun h 0
    norm_num [b] at h0
  exact ⟨A, b, hne, hRefl, hTrans, isIsotone_ge, hP4, hAfin, hAne, hAnt, hEnt, hEffNe, hbI,
    thm6 b hRefl hTrans isIsotone_ge hP4 hAfin hAne hbI⟩

/-- Non-vacuity check for `thm7` on `Fin 2 → ℝ` under `(· ≥ ·)`. -/
theorem thm7_fin2_nonvacuous :
    ∃ (A : Set (Fin 2 → ℝ)) (b : Fin 2 → ℝ),
      (∀ x : Fin 2 → ℝ, x ≥ x) ∧
      (∀ x y z : Fin 2 → ℝ, x ≥ y → y ≥ z → x ≥ z) ∧
      IsIsotone (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) ∧
      IsPropP5 (· ≥ ·) {0, b} ∧ A.Finite ∧ A.Nonempty ∧ A.Nontrivial ∧
      (efficientSet (· ≥ ·) A).Nontrivial ∧ efficientSet (· ≥ ·) A ≠ A ∧
      incomp (· ≥ ·) b 0 ∧
      efficientSet (· ≥ ·) (A + {0, b}) ≠ efficientSet (· ≥ ·) A := by
  obtain ⟨hAfin, hAne, hAnt, hEnt, hEffNe⟩ := fin2A_props
  let A : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1], ![0, 0]}
  let b : Fin 2 → ℝ := ![1, -2]
  have hRefl : ∀ x : Fin 2 → ℝ, x ≥ x := fun _ ↦ le_rfl
  have hTrans : ∀ x y z : Fin 2 → ℝ, x ≥ y → y ≥ z → x ≥ z := fun _ _ _ h1 h2 ↦ le_trans h2 h1
  have hP5 : IsPropP5 (· ≥ ·) {0, b} :=
    isPropP5_ge_incomp_set.mono (by simp [b, Set.insert_subset_iff])
  exact ⟨A, b, hRefl, hTrans, isIsotone_ge, hP5, hAfin, hAne, hAnt, hEnt, hEffNe,
    incomp_ge_1_neg2, thm7 hRefl hTrans isIsotone_ge hP5 hAfin hAne incomp_ge_1_neg2⟩

/-- Non-vacuity check for `thm8` on `Fin 2 → ℝ` under `(· ≥ ·)`. -/
theorem thm8_fin2_nonvacuous :
    ∃ (A : Set (Fin 2 → ℝ)) (b : Fin 2 → Fin 2 → ℝ),
      b 0 ≠ b 1 ∧ (∀ x : Fin 2 → ℝ, x ≥ x) ∧
      (∀ x y z : Fin 2 → ℝ, x ≥ y → y ≥ z → x ≥ z) ∧
      IsIsotone (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) ∧
      IsPropP5 (· ≥ ·) (insert 0 (Set.range b)) ∧ A.Finite ∧ A.Nonempty ∧ A.Nontrivial ∧
      (efficientSet (· ≥ ·) A).Nontrivial ∧ efficientSet (· ≥ ·) A ≠ A ∧
      (∀ l, incomp (· ≥ ·) (b l) 0) ∧
      efficientSet (· ≥ ·) (A + insert 0 (Set.range b)) ≠ efficientSet (· ≥ ·) A := by
  obtain ⟨hAfin, hAne, hAnt, hEnt, hEffNe⟩ := fin2A_props
  let A : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1], ![0, 0]}
  let b : Fin 2 → Fin 2 → ℝ := ![![1, -2], ![2, -1]]
  have hRefl : ∀ x : Fin 2 → ℝ, x ≥ x := fun _ ↦ le_rfl
  have hTrans : ∀ x y z : Fin 2 → ℝ, x ≥ y → y ≥ z → x ≥ z := fun _ _ _ h1 h2 ↦ le_trans h2 h1
  have hSub : insert 0 (Set.range b) ⊆ {0, ![1, -2], ![2, -1]} := by
    rintro x (rfl | ⟨i, rfl⟩)
    · simp
    · match i with
      | ⟨0, _⟩ => simp [b]
      | ⟨1, _⟩ => simp [b]
  have hP5 : IsPropP5 (· ≥ ·) (insert 0 (Set.range b)) := isPropP5_ge_incomp_set.mono hSub
  have hbI : ∀ l, incomp (· ≥ ·) (b l) 0 := by
    intro l
    match l with
    | ⟨0, _⟩ => exact incomp_ge_1_neg2
    | ⟨1, _⟩ => exact incomp_ge_2_neg1
  have hne : b 0 ≠ b 1 := by
    intro h
    have h0 := congrFun h 0
    norm_num [b] at h0
  exact ⟨A, b, hne, hRefl, hTrans, isIsotone_ge, hP5, hAfin, hAne, hAnt, hEnt, hEffNe, hbI,
    thm8 b hRefl hTrans isIsotone_ge hP5 hAfin hAne hbI⟩

end EuclideanNonVacuity

end Papers.arxiv_2412_16331
