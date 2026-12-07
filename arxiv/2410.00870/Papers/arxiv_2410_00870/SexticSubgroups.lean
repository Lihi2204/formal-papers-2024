module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malcolm Hoong Wai Chen, "Elementary
   characterization of the Galois groups of $x^{12}+ax^6+b$", arXiv:2410.00870,
   https://arxiv.org/abs/2410.00870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00870.QuarticSextic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Transitive Subgroup Classification Inside the Degree-6 Wreath Group

This module classifies transitive subgroups `H ≤ wreathGroup6` possessing a fiber-negating element
(`HasComplexConj6 H`) up to `Equiv.Perm (Fin 6)`-conjugacy into the five canonical degree-`6`
reference subgroups `group6T2`, `group6T1`, `group6T5`, `group6T3`, and `group6T9`, characterized
by the three coordinate invariants `HasEqualParity6`, `HasInvariantSum6`, and `HasInvariantRoot6`.

## Main declarations

- `HasEqualParity6`, `HasInvariantSum6`, `HasInvariantRoot6`, `HasComplexConj6`: coordinate
  criteria on subgroups `H ≤ wreathGroup6`.
- `subgroup_wreathGroup6_classification`: five-way conjugacy classification of transitive
  subgroups `H ≤ wreathGroup6` satisfying `HasComplexConj6 H`.

## Source correspondence

Corresponds to `dodecics-v2.tex` (`arXiv:2410.00870v3`),
Section `\label{prelim}`, Proposition `\label{g6}`, lines 117–126.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_00870

open Equiv Equiv.Perm MulAction

/-! ### Finite subgroup classification inside `wreathGroup6` -/

private abbrev W6Coord := Bool × Bool × ZMod 3 × ZMod 3

/-- Coordinate criterion on `H ≤ wreathGroup6` corresponding to `d = 3(4b - a²) ∈ ℚ²`. -/
def HasEqualParity6 (H : Subgroup (Perm (Fin 6))) : Prop :=
  ∀ k s u₀ u₁, wreathPerm6 k s u₀ u₁ ∈ H → k = s

/-- Unfolding lemma for `HasEqualParity6`. -/
theorem hasEqualParity6_def (H : Subgroup (Perm (Fin 6))) :
    HasEqualParity6 H ↔ ∀ k s u₀ u₁, wreathPerm6 k s u₀ u₁ ∈ H → k = s := Iff.rfl

/-- Coordinate criterion on `H ≤ wreathGroup6` corresponding to `b ∈ ℚ³`. -/
def HasInvariantSum6 (H : Subgroup (Perm (Fin 6))) : Prop :=
  ∃ r : ZMod 3, ∀ k s u₀ u₁, wreathPerm6 k s u₀ u₁ ∈ H →
    (if k then -r else r) + (u₀ + u₁) = r

/-- Unfolding lemma for `HasInvariantSum6`. -/
theorem hasInvariantSum6_def (H : Subgroup (Perm (Fin 6))) :
    HasInvariantSum6 H ↔ ∃ r : ZMod 3, ∀ k s u₀ u₁, wreathPerm6 k s u₀ u₁ ∈ H →
      (if k then -r else r) + (u₀ + u₁) = r := Iff.rfl

/-- Coordinate criterion on `H ≤ wreathGroup6` corresponding to reducibility of `x³ - 3bx + ab`. -/
def HasInvariantRoot6 (H : Subgroup (Perm (Fin 6))) : Prop :=
  ∃ j : ZMod 3, ∀ k s u₀ u₁, wreathPerm6 k s u₀ u₁ ∈ H →
    (if xor k s then -j else j) + (if s then u₀ + 2 * u₁ else 2 * u₀ + u₁) = j

/-- Unfolding lemma for `HasInvariantRoot6`. -/
theorem hasInvariantRoot6_def (H : Subgroup (Perm (Fin 6))) :
    HasInvariantRoot6 H ↔ ∃ j : ZMod 3, ∀ k s u₀ u₁, wreathPerm6 k s u₀ u₁ ∈ H →
      (if xor k s then -j else j) + (if s then u₀ + 2 * u₁ else 2 * u₀ + u₁) = j := Iff.rfl

/-- Existence of an element in `H ≤ wreathGroup6` acting by fiber negation (`k = true`). -/
def HasComplexConj6 (H : Subgroup (Perm (Fin 6))) : Prop :=
  ∃ s u₀ u₁, wreathPerm6 true s u₀ u₁ ∈ H

/-- Unfolding lemma for `HasComplexConj6`. -/
theorem hasComplexConj6_def (H : Subgroup (Perm (Fin 6))) :
    HasComplexConj6 H ↔ ∃ s u₀ u₁, wreathPerm6 true s u₀ u₁ ∈ H := Iff.rfl

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

private lemma zmod3_sub_eq_iff (a b : ZMod 3) : a - b = b - a ↔ a = b := by
  revert a b; decide

private lemma zmod3_eq_neg_iff_zero (d : ZMod 3) : d = -d ↔ d = 0 := by
  revert d; decide

private lemma zmod3_add_self_iff_zero (d : ZMod 3) : d + d = 0 ↔ d = 0 := by
  revert d; decide

private lemma zmod3_not_add_two (c : ZMod 3) : (if false then -c else c) + (1 + 1) ≠ c := by
  revert c; decide

private lemma zmod3_not_add_one (c : ZMod 3) : (if false then -c else c) + (1 + 0) ≠ c := by
  revert c; decide

private lemma zmod3_root_diag (k s : Bool) (a : ZMod 3) :
    (if xor k s then -(0 : ZMod 3) else 0) + (if s then a + 2 * a else 2 * a + a) = 0 := by
  revert k s a; decide

private lemma zmod3_not_root_12 (j : ZMod 3) :
    (if xor false false then -j else j) + (if false then 1 + 2 * 2 else 2 * 1 + 2) ≠ j := by
  revert j; decide

private lemma zmod3_not_root_10 (j : ZMod 3) :
    (if xor false false then -j else j) + (if false then 1 + 2 * 0 else 2 * 1 + 0) ≠ j := by
  revert j; decide

private lemma zmod3_pair_subgroup_cases (T : Finset (ZMod 3 × ZMod 3))
    (h0 : (0, 0) ∈ T)
    (hadd : ∀ u v, u ∈ T → v ∈ T → (u.1 + v.1, u.2 + v.2) ∈ T)
    (hneg : ∀ u, u ∈ T → (-u.1, -u.2) ∈ T)
    (hswap : ∀ u, u ∈ T → (u.2, u.1) ∈ T)
    (hne : ∃ u ∈ T, u ≠ (0, 0)) :
    T = Finset.univ.filter (fun u ↦ u.1 = u.2) ∨
    T = Finset.univ.filter (fun u ↦ u.1 + u.2 = 0) ∨
    T = Finset.univ := by
  by_cases hex : ∃ u ∈ T, u.1 ≠ u.2 ∧ u.1 + u.2 ≠ 0
  · right; right
    obtain ⟨⟨a, b⟩, huT, hu1, hu2⟩ := hex
    have h10 : (1, 0) ∈ T := by
      have hsw_u := hswap (a, b) huT
      have hneg_u := hneg (a, b) huT
      have hnsw_u := hneg (b, a) hsw_u
      rcases zmod3_cases a with rfl | rfl | rfl <;>
        rcases zmod3_cases b with rfl | rfl | rfl
      · exact absurd rfl hu1
      · exact hsw_u
      · exact hnsw_u
      · exact huT
      · exact absurd rfl hu1
      · exact absurd rfl hu2
      · exact hneg_u
      · exact absurd rfl hu2
      · exact absurd rfl hu1
    have h01 : (0, 1) ∈ T := hswap (1, 0) h10
    ext ⟨c, d⟩
    simp only [Finset.mem_univ, iff_true]
    rcases zmod3_cases c with rfl | rfl | rfl <;>
      rcases zmod3_cases d with rfl | rfl | rfl
    · exact h0
    · exact h01
    · exact hneg (0, 1) h01
    · exact h10
    · exact hadd (1, 0) (0, 1) h10 h01
    · exact hadd (1, 0) (0, 2) h10 (hneg (0, 1) h01)
    · exact hneg (1, 0) h10
    · exact hadd (2, 0) (0, 1) (hneg (1, 0) h10) h01
    · exact hadd (2, 0) (0, 2) (hneg (1, 0) h10) (hneg (0, 1) h01)
  · have hex' : ∀ a b, (a, b) ∈ T → a ≠ b → a + b = 0 := fun a b h1 h2 ↦ by
      by_contra h3; exact hex ⟨(a, b), h1, h2, h3⟩
    by_cases h11 : (1, 1) ∈ T
    · by_cases h12 : (1, 2) ∈ T
      · exfalso
        have h20 : (2, 0) ∈ T := hadd (1, 1) (1, 2) h11 h12
        exact absurd (hex' 2 0 h20 (by decide)) (by decide)
      · left
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hab
          by_cases h : a = b
          · exact h
          · exfalso; apply h12
            have hsum := hex' a b hab h
            have hsw := hswap (a, b) hab
            rcases zmod3_cases a with rfl | rfl | rfl <;>
              rcases zmod3_cases b with rfl | rfl | rfl <;>
              first | exact absurd rfl h | exact absurd hsum (by decide) |
                exact hab | exact hsw
        · rintro rfl
          rcases zmod3_cases a with rfl | rfl | rfl
          · exact h0
          · exact h11
          · exact hneg (1, 1) h11
    · by_cases h12 : (1, 2) ∈ T
      · right; left
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hab
          by_cases h : a = b
          · subst h
            rcases zmod3_cases a with rfl | rfl | rfl
            · rfl
            · exact absurd hab h11
            · exact absurd (hneg (2, 2) hab) h11
          · exact hex' a b hab h
        · intro hsum
          have h21 := hswap (1, 2) h12
          rcases zmod3_cases a with rfl | rfl | rfl <;>
            rcases zmod3_cases b with rfl | rfl | rfl <;>
            first | exact absurd hsum (by decide) | exact h0 | exact h12 | exact h21
      · exfalso
        obtain ⟨⟨a, b⟩, hab, hne0⟩ := hne
        by_cases h : a = b
        · subst h
          rcases zmod3_cases a with rfl | rfl | rfl
          · exact hne0 rfl
          · exact h11 hab
          · exact h11 (hneg (2, 2) hab)
        · have hsum := hex' a b hab h
          have hsw := hswap (a, b) hab
          rcases zmod3_cases a with rfl | rfl | rfl <;>
            rcases zmod3_cases b with rfl | rfl | rfl <;>
            first | exact absurd rfl h | exact absurd hsum (by decide) |
              exact h12 hab | exact h12 hsw

private lemma wreathPerm6_inj {k₁ s₁ k₂ s₂ : Bool} {u₁₀ u₁₁ u₂₀ u₂₁ : ZMod 3}
    (h : wreathPerm6 k₁ s₁ u₁₀ u₁₁ = wreathPerm6 k₂ s₂ u₂₀ u₂₁) :
    k₁ = k₂ ∧ s₁ = s₂ ∧ u₁₀ = u₂₀ ∧ u₁₁ = u₂₁ := by
  have hinj := @wreathPerm6_injective (k₁, s₁, u₁₀, u₁₁) (k₂, s₂, u₂₀, u₂₁) h
  simpa only [Prod.mk.injEq] using hinj

private lemma wreathPerm6_inv (k s : Bool) (u₀ u₁ : ZMod 3) :
    (wreathPerm6 k s u₀ u₁)⁻¹ =
      wreathPerm6 k s (-((if k then (-1 : ZMod 3) else 1) * if s then u₁ else u₀))
        (-((if k then (-1 : ZMod 3) else 1) * if s then u₀ else u₁)) := by
  rw [inv_eq_iff_mul_eq_one, wreathPerm6_mul]
  cases k <;> cases s <;> simp [wreathPerm6_one]

private lemma wreathPerm6_comm_ft0 (k : Bool) (a b : ZMod 3) :
    wreathPerm6 k false a b * wreathPerm6 false true 0 0 *
        ((wreathPerm6 k false a b)⁻¹ * wreathPerm6 false true 0 0) =
      wreathPerm6 false false (a - b) (b - a) := by
  rw [wreathPerm6_inv, wreathPerm6_mul, wreathPerm6_mul, wreathPerm6_mul]
  congr 1 <;> cases k <;> simp <;> ring

private lemma wreathPerm6_shift_inv (r : ZMod 3) :
    (wreathPerm6 false false 0 r)⁻¹ = wreathPerm6 false false 0 (-r) := by
  simp [wreathPerm6_inv]

private lemma flipBlock1_6_inv : flipBlock1_6⁻¹ = flipBlock1_6 := by
  rw [inv_eq_iff_mul_eq_one]
  have h := flipBlock1_6_conj_wreathPerm6 false false 0 0
  simpa [wreathPerm6_one] using h

private lemma exists_map_conj_refl (G : Subgroup (Perm (Fin 6))) :
    ∃ τ : Perm (Fin 6), G.map (MulAut.conj τ).toMonoidHom = G :=
  ⟨1, by ext x; simp⟩

private lemma exists_map_conj_symm {G₁ G₂ : Subgroup (Perm (Fin 6))}
    (h : ∃ τ : Perm (Fin 6), G₁.map (MulAut.conj τ).toMonoidHom = G₂) :
    ∃ τ : Perm (Fin 6), G₂.map (MulAut.conj τ).toMonoidHom = G₁ := by
  obtain ⟨τ, rfl⟩ := h
  refine ⟨τ⁻¹, ?_⟩
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    convert hy using 1; group
  · intro hx
    exact ⟨τ * x * τ⁻¹, ⟨x, hx, rfl⟩, by group⟩

private lemma exists_map_conj_trans {G₁ G₂ G₃ : Subgroup (Perm (Fin 6))}
    (h₁₂ : ∃ τ : Perm (Fin 6), G₁.map (MulAut.conj τ).toMonoidHom = G₂)
    (h₂₃ : ∃ τ : Perm (Fin 6), G₂.map (MulAut.conj τ).toMonoidHom = G₃) :
    ∃ τ : Perm (Fin 6), G₁.map (MulAut.conj τ).toMonoidHom = G₃ := by
  obtain ⟨σ, rfl⟩ := h₁₂
  obtain ⟨τ, rfl⟩ := h₂₃
  refine ⟨τ * σ, ?_⟩
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_inv_rev]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨σ * y * σ⁻¹, ⟨y, hy, rfl⟩, by group⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, by group⟩

private def group6T2Diag : Subgroup (Perm (Fin 6)) :=
  wreathSubgroup6 (fun k s u₀ u₁ ↦ k = s ∧ u₀ = u₁) ⟨rfl, rfl⟩
    (by rintro k₁ _ _ _ k₂ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩; cases k₁ <;> cases k₂ <;> simp)
    (by rintro k _ _ _ ⟨rfl, rfl⟩; cases k <;> simp)

private def group6T1Anti : Subgroup (Perm (Fin 6)) :=
  wreathSubgroup6 (fun k s u₀ u₁ ↦ k = s ∧ u₀ + u₁ = 0) ⟨rfl, by simp⟩
    (by rintro k₁ _ _ _ k₂ _ _ _ ⟨rfl, h1⟩ ⟨rfl, h2⟩
        refine ⟨rfl, ?_⟩
        cases k₁ <;> cases k₂ <;>
          simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] <;>
          first | linear_combination h1 + h2 | linear_combination h1 - h2)
    (by rintro k _ _ _ ⟨rfl, h⟩
        refine ⟨rfl, ?_⟩
        cases k <;>
          simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_neg] <;>
          first | linear_combination h | linear_combination -h)

private def group6T5Diag : Subgroup (Perm (Fin 6)) :=
  wreathSubgroup6 (fun k s _ _ ↦ k = s) rfl
    (by rintro _ _ _ _ _ _ _ _ rfl rfl; rfl)
    (by rintro _ _ _ _ rfl; rfl)

private lemma exists_map_conj_group6T2Diag :
    ∃ τ : Perm (Fin 6), group6T2Diag.map (MulAut.conj τ).toMonoidHom = group6T2 := by
  refine ⟨flipBlock1_6, ?_⟩
  ext σ
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, group6T2Diag,
    mem_wreathSubgroup6_iff, mem_group6T2_iff, flipBlock1_6_inv]
  constructor
  · rintro ⟨_, ⟨k, _, u₀, _, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
    rw [flipBlock1_6_conj_wreathPerm6]
    refine ⟨xor k k, k, if k then -u₀ else u₀, if k then u₀ else -u₀, ?_, rfl⟩
    cases k <;> simp
  · rintro ⟨_, s, u₀, u₁, ⟨rfl, hu⟩, rfl⟩
    have hu_eq : u₁ = -u₀ := eq_neg_of_add_eq_zero_right hu
    subst hu_eq
    refine ⟨wreathPerm6 s s (if s then -u₀ else u₀) (if s then -u₀ else u₀),
      ⟨s, s, _, _, ⟨rfl, rfl⟩, rfl⟩, ?_⟩
    rw [flipBlock1_6_conj_wreathPerm6]
    cases s <;> simp

private lemma exists_map_conj_group6T1Anti :
    ∃ τ : Perm (Fin 6), group6T1Anti.map (MulAut.conj τ).toMonoidHom = group6T1 := by
  refine ⟨flipBlock1_6, ?_⟩
  ext σ
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, group6T1Anti,
    mem_wreathSubgroup6_iff, mem_group6T1_iff, flipBlock1_6_inv]
  constructor
  · rintro ⟨_, ⟨k, _, u₀, u₁, ⟨rfl, hu⟩, rfl⟩, rfl⟩
    have hu_eq : u₁ = -u₀ := eq_neg_of_add_eq_zero_right hu
    subst hu_eq
    rw [flipBlock1_6_conj_wreathPerm6]
    refine ⟨xor k k, k, if k then -u₀ else u₀, if k then -u₀ else -(-u₀), ?_, rfl⟩
    cases k <;> simp
  · rintro ⟨_, s, u₀, _, ⟨rfl, rfl⟩, rfl⟩
    refine ⟨wreathPerm6 s s (if s then -u₀ else u₀) (if s then u₀ else -u₀),
      ⟨s, s, _, _, ⟨rfl, by cases s <;> simp⟩, rfl⟩, ?_⟩
    rw [flipBlock1_6_conj_wreathPerm6]
    cases s <;> simp

private lemma exists_map_conj_group6T5Diag :
    ∃ τ : Perm (Fin 6), group6T5Diag.map (MulAut.conj τ).toMonoidHom = group6T5 := by
  refine ⟨flipBlock1_6, ?_⟩
  ext σ
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, group6T5Diag,
    mem_wreathSubgroup6_iff, mem_group6T5_iff, flipBlock1_6_inv]
  constructor
  · rintro ⟨_, ⟨k, _, u₀, u₁, rfl, rfl⟩, rfl⟩
    rw [flipBlock1_6_conj_wreathPerm6]
    exact ⟨xor k k, k, _, _, Bool.xor_self k, rfl⟩
  · rintro ⟨_, s, u₀, u₁, rfl, rfl⟩
    refine ⟨wreathPerm6 s s (if s then -u₀ else u₀) (if s then u₁ else -u₁),
      ⟨s, s, _, _, rfl, rfl⟩, ?_⟩
    rw [flipBlock1_6_conj_wreathPerm6]
    cases s <;> simp

private lemma conj_by_shift_wreathPerm6 (r : ZMod 3) (k s : Bool) (u₀ u₁ : ZMod 3) :
    wreathPerm6 false false 0 r * wreathPerm6 k s u₀ u₁ * wreathPerm6 false false 0 (-r) =
      wreathPerm6 k s (u₀ + if s then r else 0)
        (u₁ + (if s then 0 else r) - (if k then -1 else 1) * r) := by
  rw [wreathPerm6_mul, wreathPerm6_mul]
  congr 1 <;> cases k <;> cases s <;> simp <;> ring

private lemma mem_map_conj_shift_wreathPerm6_iff (r : ZMod 3)
    {H : Subgroup (Perm (Fin 6))} (hle : H ≤ wreathGroup6)
    (k s : Bool) (u₀ u₁ : ZMod 3) :
    wreathPerm6 k s u₀ u₁ ∈
        H.map (MulAut.conj (wreathPerm6 false false 0 r)).toMonoidHom ↔
      wreathPerm6 k s (u₀ - if s then r else 0)
        (u₁ - (if s then 0 else r) + (if k then -1 else 1) * r) ∈ H := by
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, wreathPerm6_shift_inv]
  constructor
  · rintro ⟨g, hgH, hgeq⟩
    obtain ⟨k', s', v₀, v₁, rfl⟩ := hle hgH
    rw [conj_by_shift_wreathPerm6] at hgeq
    obtain ⟨rfl, rfl, hu₀, hu₁⟩ := wreathPerm6_inj hgeq
    convert hgH using 2
    · linear_combination -hu₀
    · linear_combination -hu₁
  · intro hmem
    refine ⟨_, hmem, ?_⟩
    rw [conj_by_shift_wreathPerm6]
    congr 1 <;> ring

private lemma shift_conj_preserves_properties (r : ZMod 3) (H : Subgroup (Perm (Fin 6)))
    (hle : H ≤ wreathGroup6) :
    let τ := wreathPerm6 false false 0 r
    let H' := H.map (MulAut.conj τ).toMonoidHom
    H' ≤ wreathGroup6 ∧
      (HasEqualParity6 H' ↔ HasEqualParity6 H) ∧
      (HasInvariantSum6 H' ↔ HasInvariantSum6 H) ∧
      (HasInvariantRoot6 H' ↔ HasInvariantRoot6 H) ∧
      (HasComplexConj6 H' ↔ HasComplexConj6 H) := by
  dsimp only
  have hmem_iff := fun k s u₀ u₁ ↦ mem_map_conj_shift_wreathPerm6_iff r hle k s u₀ u₁
  have h3 : (3 : ZMod 3) = 0 := rfl
  have hback : ∀ k s (u₀ u₁ : ZMod 3),
      wreathPerm6 k s u₀ u₁ ∈ H →
        wreathPerm6 k s
          ((u₀ + if s then r else 0) - if s then r else 0)
          ((u₁ + (if s then 0 else r) - (if k then -1 else 1) * r) -
            (if s then 0 else r) + (if k then -1 else 1) * r) ∈ H := by
    intro k s u₀ u₁ hm
    have h1 : (u₀ + if s then r else 0) - (if s then r else 0) = u₀ := by ring
    have h2 : (u₁ + (if s then 0 else r) - (if k then -1 else 1) * r) -
        (if s then 0 else r) + (if k then -1 else 1) * r = u₁ := by ring
    rwa [h1, h2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨k, s, u₀, u₁, rfl⟩ := hle hg
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, wreathPerm6_shift_inv,
      conj_by_shift_wreathPerm6]
    exact ⟨_, _, _, _, rfl⟩
  · simp only [HasEqualParity6, hmem_iff]
    exact ⟨fun h k s u₀ u₁ hm ↦ h k s _ _ (hback k s u₀ u₁ hm),
      fun h k s u₀ u₁ hm ↦ h k s _ _ hm⟩
  · simp only [HasInvariantSum6, hmem_iff]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c - r, fun k s u₀ u₁ hm ↦ ?_⟩
      have h1 := hc k s _ _ (hback k s u₀ u₁ hm)
      cases k <;> cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;>
        linear_combination h1
    · rintro ⟨c, hc⟩
      refine ⟨c + r, fun k s u₀ u₁ hm ↦ ?_⟩
      have h1 := hc k s _ _ hm
      cases k <;> cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;>
        linear_combination h1
  · simp only [HasInvariantRoot6, hmem_iff]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j - r, fun k s u₀ u₁ hm ↦ ?_⟩
      have h1 := hj k s _ _ (hback k s u₀ u₁ hm)
      cases k <;> cases s <;>
        simp only [Bool.false_eq_true, Bool.xor_self, Bool.true_xor, Bool.false_xor,
          Bool.not_false, ↓reduceIte] at h1 ⊢
      · linear_combination h1
      · linear_combination h1 + r * h3
      · linear_combination h1
      · linear_combination h1 - r * h3
    · rintro ⟨j, hj⟩
      refine ⟨j + r, fun k s u₀ u₁ hm ↦ ?_⟩
      have h1 := hj k s _ _ hm
      cases k <;> cases s <;>
        simp only [Bool.false_eq_true, Bool.xor_self, Bool.true_xor, Bool.false_xor,
          Bool.not_false, ↓reduceIte] at h1 ⊢
      · linear_combination h1
      · linear_combination h1 - r * h3
      · linear_combination h1
      · linear_combination h1 + r * h3
  · simp only [HasComplexConj6, hmem_iff]
    exact ⟨fun ⟨s, u₀, u₁, hm⟩ ↦ ⟨s, _, _, hm⟩,
      fun ⟨s, u₀, u₁, hm⟩ ↦ ⟨s, _, _, hback true s u₀ u₁ hm⟩⟩

/-- Five-way conjugacy classification of transitive subgroups `H ≤ wreathGroup6` possessing an
element with `k = true` (`HasComplexConj6 H`) in terms of `HasEqualParity6`, `HasInvariantSum6`,
and `HasInvariantRoot6`. -/
theorem subgroup_wreathGroup6_classification {H : Subgroup (Perm (Fin 6))}
    (hle : H ≤ wreathGroup6) (htrans : IsPretransitive H (Fin 6))
    (hconj6 : HasComplexConj6 H) :
    (HasEqualParity6 H ∧ HasInvariantRoot6 H ↔
        ∃ τ : Perm (Fin 6), H.map (MulAut.conj τ).toMonoidHom = group6T2) ∧
    (HasEqualParity6 H ∧ HasInvariantSum6 H ∧ ¬ HasInvariantRoot6 H ↔
        ∃ τ : Perm (Fin 6), H.map (MulAut.conj τ).toMonoidHom = group6T1) ∧
    (HasEqualParity6 H ∧ ¬ HasInvariantSum6 H ∧ ¬ HasInvariantRoot6 H ↔
        ∃ τ : Perm (Fin 6), H.map (MulAut.conj τ).toMonoidHom = group6T5) ∧
    (¬ HasEqualParity6 H ∧ (HasInvariantSum6 H ∨ HasInvariantRoot6 H) ↔
        ∃ τ : Perm (Fin 6), H.map (MulAut.conj τ).toMonoidHom = group6T3) ∧
    (¬ HasEqualParity6 H ∧ ¬ HasInvariantSum6 H ∧ ¬ HasInvariantRoot6 H ↔
        ∃ τ : Perm (Fin 6), H.map (MulAut.conj τ).toMonoidHom = group6T9) := by
  have hrep : ∃ r : ZMod 3,
      let H' := H.map (MulAut.conj (wreathPerm6 false false 0 r)).toMonoidHom
      H' = group6T1 ∨ H' = group6T2Diag ∨ H' = group6T2 ∨ H' = group6T1Anti ∨
      H' = group6T3 ∨ H' = group6T3Alt ∨ H' = group6T5 ∨ H' = group6T5Diag ∨ H' = group6T9 := by
    classical
    have hmem_coord : ∀ g : H, ∃ p : W6Coord,
        (g : Perm (Fin 6)) = wreathPerm6 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
      rintro ⟨σ, hσ⟩
      obtain ⟨k, s, u₀, u₁, rfl⟩ := hle hσ
      exact ⟨(k, s, u₀, u₁), rfl⟩
    let S : Finset W6Coord :=
      Finset.univ.filter fun p ↦ wreathPerm6 p.1 p.2.1 p.2.2.1 p.2.2.2 ∈ H
    have hcard_H : Nat.card H = S.card := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      refine Fintype.card_congr (Equiv.ofBijective
        (fun g : H ↦ ⟨Classical.choose (hmem_coord g), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [← Classical.choose_spec (hmem_coord g)]; exact g.2⟩⟩)
        ⟨fun g₁ g₂ h ↦ Subtype.ext ((Classical.choose_spec (hmem_coord g₁)).trans
          ((congrArg (fun p : S ↦ wreathPerm6 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) h).trans
            (Classical.choose_spec (hmem_coord g₂)).symm)),
         fun ⟨p, hp⟩ ↦ ⟨⟨wreathPerm6 p.1 p.2.1 p.2.2.1 p.2.2.2, (Finset.mem_filter.mp hp).2⟩,
           Subtype.ext (wreathPerm6_injective (Classical.choose_spec (hmem_coord _)).symm)⟩⟩)
    have h6dvd : 6 ∣ S.card := by
      have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H (0 : Fin 6)
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        MulAction.orbit_eq_univ H (0 : Fin 6), Nat.card_coe_set_eq, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin, hcard_H] at horb
      exact ⟨_, horb.symm⟩
    let T : Finset (ZMod 3 × ZMod 3) :=
      Finset.univ.filter fun u ↦ wreathPerm6 false false u.1 u.2 ∈ H
    have hT_zero : (0, 0) ∈ T := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [wreathPerm6_one]; exact H.one_mem⟩
    have hT_add : ∀ u v, u ∈ T → v ∈ T → (u.1 + v.1, u.2 + v.2) ∈ T := by
      intro u v hu hv
      rw [Finset.mem_filter] at hu hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hm := H.mul_mem hu.2 hv.2
      rw [wreathPerm6_mul] at hm
      simpa [add_comm] using hm
    have hT_neg : ∀ u, u ∈ T → (-u.1, -u.2) ∈ T := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hi := H.inv_mem hu.2
      simpa [wreathPerm6_inv] using hi
    obtain ⟨⟨g_swap, hg_swap⟩, hswap0⟩ := MulAction.exists_smul_eq H (0 : Fin 6) (3 : Fin 6)
    obtain ⟨k_sw, s_sw, v₀_sw, v₁_sw, rfl⟩ := hle hg_swap
    have hs_sw : s_sw = true := by
      have hv3 := congrArg Fin.val hswap0
      have hv_lt := v₀_sw.val_lt
      rw [Subgroup.smul_def, Perm.smul_def, wreathPerm6_apply, wreathStep6_def] at hv3
      simp only [Fin.val_zero] at hv3
      cases s_sw
      · simp at hv3; omega
      · rfl
    subst hs_sw
    have hT_swap : ∀ u, u ∈ T → (u.2, u.1) ∈ T := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hconj := H.mul_mem (H.mul_mem hg_swap hu.2) (H.inv_mem hg_swap)
      rw [wreathPerm6_inv, wreathPerm6_mul, wreathPerm6_mul] at hconj
      have heq : wreathPerm6 (xor (xor k_sw false) k_sw) (xor (xor true false) true)
          ((if xor k_sw false then (-1 : ZMod 3) else 1) *
              (-((if k_sw then (-1 : ZMod 3) else 1) * if true then v₁_sw else v₀_sw)) +
            if true then
              (if k_sw then (-1 : ZMod 3) else 1) * u.2 + if false then v₀_sw else v₁_sw
            else
              (if k_sw then (-1 : ZMod 3) else 1) * u.1 + if false then v₁_sw else v₀_sw)
          ((if xor k_sw false then (-1 : ZMod 3) else 1) *
              (-((if k_sw then (-1 : ZMod 3) else 1) * if true then v₀_sw else v₁_sw)) +
            if true then
              (if k_sw then (-1 : ZMod 3) else 1) * u.1 + if false then v₁_sw else v₀_sw
            else
              (if k_sw then (-1 : ZMod 3) else 1) * u.2 + if false then v₀_sw else v₁_sw) =
          wreathPerm6 false false ((if k_sw then (-1 : ZMod 3) else 1) * u.2)
            ((if k_sw then (-1 : ZMod 3) else 1) * u.1) := by
        congr 1 <;> cases k_sw <;> simp
      rw [heq] at hconj
      cases k_sw
      · simpa using hconj
      · have hneg := (Finset.mem_filter.mp (hT_neg (-u.2, -u.1) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa using hconj⟩))).2
        simpa using hneg
    let P_proj : Finset (Bool × Bool) :=
      Finset.univ.filter fun ks ↦ ∃ u₀ u₁, wreathPerm6 ks.1 ks.2 u₀ u₁ ∈ H
    let wCoord (k s : Bool) : ZMod 3 × ZMod 3 :=
      if h : ∃ u₀ u₁, wreathPerm6 k s u₀ u₁ ∈ H then
        (Classical.choose h, Classical.choose (Classical.choose_spec h))
      else (0, 0)
    have hwCoord : ∀ {k s}, (k, s) ∈ P_proj →
        wreathPerm6 k s (wCoord k s).1 (wCoord k s).2 ∈ H := by
      intro k s hks
      have hex := (Finset.mem_filter.mp hks).2
      dsimp only [wCoord]
      split_ifs with h
      · exact Classical.choose_spec (Classical.choose_spec h)
      · exact absurd hex h
    have hS_card : S.card = T.card * P_proj.card := by
      have hbij : S.card = (T ×ˢ P_proj).card := by
        refine Finset.card_bij
          (fun p _ ↦ ((p.2.2.1 - (wCoord p.1 p.2.1).1, p.2.2.2 - (wCoord p.1 p.2.1).2),
            (p.1, p.2.1)))
          ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_product]
          have hpH := (Finset.mem_filter.mp hp).2
          have hks : (p.1, p.2.1) ∈ P_proj :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.2.1, p.2.2.2, hpH⟩
          set w₀ := (wCoord p.1 p.2.1).1
          set w₁ := (wCoord p.1 p.2.1).2
          have hwH : wreathPerm6 p.1 p.2.1 w₀ w₁ ∈ H := hwCoord hks
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hks⟩
          have hmul := H.mul_mem hpH (H.inv_mem hwH)
          rw [wreathPerm6_inv, wreathPerm6_mul] at hmul
          have heq : wreathPerm6 (xor p.1 p.1) (xor p.2.1 p.2.1)
              ((if p.1 then (-1 : ZMod 3) else 1) *
                  (-((if p.1 then (-1 : ZMod 3) else 1) * if p.2.1 then w₁ else w₀)) +
                if p.2.1 then p.2.2.2 else p.2.2.1)
              ((if p.1 then (-1 : ZMod 3) else 1) *
                  (-((if p.1 then (-1 : ZMod 3) else 1) * if p.2.1 then w₀ else w₁)) +
                if p.2.1 then p.2.2.1 else p.2.2.2) =
              wreathPerm6 false false (if p.2.1 then p.2.2.2 - w₁ else p.2.2.1 - w₀)
                (if p.2.1 then p.2.2.1 - w₀ else p.2.2.2 - w₁) := by
            congr 1 <;> cases p.1 <;> cases p.2.1 <;> simp <;> ring
          rw [heq] at hmul
          rcases p with ⟨k_p, s_p, u₀_p, u₁_p⟩
          dsimp only at hmul ⊢
          cases s_p
          · simpa using hmul
          · exact (Finset.mem_filter.mp (hT_swap (u₁_p - w₁, u₀_p - w₀)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hmul⟩))).2
        · intro ⟨k₁, s₁, a₁, b₁⟩ _ ⟨k₂, s₂, a₂, b₂⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨⟨hu₀, hu₁⟩, rfl, rfl⟩
          exact Prod.ext rfl (Prod.ext rfl
            (Prod.ext (sub_left_inj.mp hu₀) (sub_left_inj.mp hu₁)))
        · intro ⟨⟨d₀, d₁⟩, ⟨k, s⟩⟩ hmem
          rw [Finset.mem_product] at hmem
          rcases hmem with ⟨hd, hks⟩
          set w₀ := (wCoord k s).1
          set w₁ := (wCoord k s).2
          have hwH : wreathPerm6 k s w₀ w₁ ∈ H := hwCoord hks
          have hdH : wreathPerm6 false false (if s then d₁ else d₀)
              (if s then d₀ else d₁) ∈ H := by
            cases s
            · exact (Finset.mem_filter.mp hd).2
            · exact (Finset.mem_filter.mp (hT_swap _ hd)).2
          have hmul := H.mul_mem hdH hwH
          rw [wreathPerm6_mul] at hmul
          have heq : wreathPerm6 (xor false k) (xor false s)
              ((if false then (-1 : ZMod 3) else 1) * w₀ +
                if s then (if s then d₀ else d₁) else (if s then d₁ else d₀))
              ((if false then (-1 : ZMod 3) else 1) * w₁ +
                if s then (if s then d₁ else d₀) else (if s then d₀ else d₁)) =
              wreathPerm6 k s (d₀ + w₀) (d₁ + w₁) := by
            congr 1 <;> cases k <;> cases s <;> simp <;> ring
          rw [heq] at hmul
          exact ⟨(k, s, d₀ + w₀, d₁ + w₁),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmul⟩, by simp [w₀, w₁]⟩
      rw [hbij, Finset.card_product]
    have hP_le : P_proj.card ≤ 4 :=
      (Finset.card_le_univ P_proj).trans (by decide)
    have hP_ge : 2 ≤ P_proj.card := by
      have h00 : (false, false) ∈ P_proj :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, 0, by rw [wreathPerm6_one]; exact H.one_mem⟩
      have hsw : (k_sw, true) ∈ P_proj :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, v₀_sw, v₁_sw, hg_swap⟩
      have hne : (false, false) ≠ (k_sw, true) := by simp
      calc 2 = ({(false, false), (k_sw, true)} : Finset (Bool × Bool)).card :=
            (Finset.card_pair hne).symm
        _ ≤ P_proj.card := Finset.card_le_card
            (Finset.insert_subset h00 (Finset.singleton_subset_iff.mpr hsw))
    let T_eq : Finset (ZMod 3 × ZMod 3) := Finset.univ.filter fun u ↦ u.1 = u.2
    let T_sum : Finset (ZMod 3 × ZMod 3) := Finset.univ.filter fun u ↦ u.1 + u.2 = 0
    have hT_ne : ∃ u ∈ T, u ≠ (0, 0) := by
      by_contra hsub
      have hT_sub : T ⊆ {(0, 0)} := fun u hu ↦ by
        rw [Finset.mem_singleton]
        by_contra hne
        exact hsub ⟨u, hu, hne⟩
      have hT_le1 : T.card ≤ 1 := by
        simpa only [Finset.card_singleton] using Finset.card_le_card hT_sub
      rw [hS_card] at h6dvd
      have hbound : T.card * P_proj.card ≤ 4 := Nat.mul_le_mul hT_le1 hP_le
      have hpos : 0 < T.card * P_proj.card :=
        Nat.mul_pos (Finset.card_pos.mpr ⟨_, hT_zero⟩) (by omega)
      omega
    have hT_cases : T = T_eq ∨ T = T_sum ∨ T = Finset.univ :=
      zmod3_pair_subgroup_cases T hT_zero hT_add hT_neg hT_swap hT_ne
    have h3 : (3 : ZMod 3) = 0 := rfl
    rcases hT_cases with hT_eq | hT_sum | hT_univ
    · -- Case `T = T_eq`: every translation `(false, false, u₀, u₁) ∈ H` has `u₀ = u₁`
      have hmem_Teq : ∀ u₀ : ZMod 3, wreathPerm6 false false u₀ u₀ ∈ H := fun u₀ ↦ by
        have h : (u₀, u₀) ∈ T := by
          rw [hT_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        exact (Finset.mem_filter.mp h).2
      by_cases hft : (false, true) ∈ P_proj
      · obtain ⟨w₀, w₁, hwH⟩ := (Finset.mem_filter.mp hft).2
        refine ⟨w₀ - w₁, ?_⟩
        set H' := H.map (MulAut.conj (wreathPerm6 false false 0 (w₀ - w₁))).toMonoidHom
        have hH'_le : H' ≤ wreathGroup6 := (shift_conj_preserves_properties (w₀ - w₁) H hle).1
        have hdiag_H' : ∀ u₀ : ZMod 3, wreathPerm6 false false u₀ u₀ ∈ H' := fun u₀ ↦ by
          rw [mem_map_conj_shift_wreathPerm6_iff (w₀ - w₁) hle]
          simpa using hmem_Teq u₀
        have hft0_H' : wreathPerm6 false true 0 0 ∈ H' := by
          have hw_H' : wreathPerm6 false true (-w₀ - w₁) (-w₀ - w₁) ∈ H' := by
            rw [mem_map_conj_shift_wreathPerm6_iff (w₀ - w₁) hle]
            have hc0 : (-w₀ - w₁) - (if true then w₀ - w₁ else 0) = w₀ := by
              simp only [↓reduceIte]; linear_combination -w₀ * h3
            have hc1 : (-w₀ - w₁) - (if true then 0 else w₀ - w₁) +
                (if false then -1 else 1) * (w₀ - w₁) = w₁ := by
              simp only [Bool.false_eq_true, ↓reduceIte]; linear_combination -w₁ * h3
            rwa [hc0, hc1]
          have hmul := H'.mul_mem (hdiag_H' (w₀ + w₁)) hw_H'
          rw [wreathPerm6_mul] at hmul
          have hz : (-w₀ - w₁) + (w₀ + w₁) = 0 := by ring
          simpa [hz] using hmul
        have hH'_eq : ∀ k s u₀ u₁, wreathPerm6 k s u₀ u₁ ∈ H' → u₀ = u₁ := by
          intro k s u₀ u₁ hm
          set a := if s then u₁ else u₀
          set b := if s then u₀ else u₁
          have hm0 : wreathPerm6 k false a b ∈ H' := by
            cases s
            · exact hm
            · have h2 := H'.mul_mem hm hft0_H'
              rw [wreathPerm6_mul] at h2; simpa [a, b] using h2
          have hcomm := H'.mul_mem (H'.mul_mem hm0 hft0_H')
            (H'.mul_mem (H'.inv_mem hm0) hft0_H')
          rw [wreathPerm6_comm_ft0, mem_map_conj_shift_wreathPerm6_iff (w₀ - w₁) hle] at hcomm
          have hT0 : (a - b - 0, b - a - (w₀ - w₁) + 1 * (w₀ - w₁)) ∈ T :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomm⟩
          rw [hT_eq, Finset.mem_filter] at hT0
          have hab : a = b := (zmod3_sub_eq_iff a b).mp (by linear_combination hT0.2)
          cases s <;> simpa [a, b, eq_comm] using hab
        by_cases htf : ∃ u₀ u₁, wreathPerm6 true false u₀ u₁ ∈ H'
        · right; right; right; right; left
          obtain ⟨u₀, u₁, htf_H'⟩ := htf
          have hu_eq : u₀ = u₁ := hH'_eq true false u₀ u₁ htf_H'
          subst hu_eq
          have htf0 : wreathPerm6 true false 0 0 ∈ H' := by
            have hmul := H'.mul_mem (hdiag_H' (-u₀)) htf_H'
            rw [wreathPerm6_mul] at hmul; simpa using hmul
          ext σ
          rw [mem_group6T3_iff]
          constructor
          · intro hσ
            obtain ⟨k, s, a, b, rfl⟩ := hH'_le hσ
            exact ⟨k, s, a, b, hH'_eq k s a b hσ, rfl⟩
          · rintro ⟨k, s, a, _, rfl, rfl⟩
            have hks_mem : wreathPerm6 k s 0 0 ∈ H' := by
              cases k <;> cases s
              · rw [wreathPerm6_one]; exact H'.one_mem
              · exact hft0_H'
              · exact htf0
              · have h11 := H'.mul_mem htf0 hft0_H'
                rw [wreathPerm6_mul] at h11; simpa using h11
            have hmul := H'.mul_mem (hdiag_H' a) hks_mem
            rw [wreathPerm6_mul] at hmul; simpa using hmul
        · left
          ext σ
          rw [mem_group6T1_iff]
          constructor
          · intro hσ
            obtain ⟨k, s, a, b, rfl⟩ := hH'_le hσ
            have hab := hH'_eq k s a b hσ
            subst hab
            have hk : k = false := by
              cases k
              · rfl
              · exfalso; apply htf
                cases s
                · exact ⟨a, a, hσ⟩
                · have h2 := H'.mul_mem hσ hft0_H'
                  rw [wreathPerm6_mul] at h2; exact ⟨a, a, by simpa using h2⟩
            exact ⟨k, s, a, a, ⟨hk, rfl⟩, rfl⟩
          · rintro ⟨_, s, a, _, ⟨rfl, rfl⟩, rfl⟩
            cases s
            · exact hdiag_H' a
            · have hmul := H'.mul_mem (hdiag_H' a) hft0_H'
              rw [wreathPerm6_mul] at hmul; simpa using hmul
      · -- `(false, true) ∉ P_proj`, so `k_sw = true` and `H'` is `group6T2Diag`
        have hk_sw : k_sw = true := by
          cases k_sw
          · exfalso; exact hft (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v₀_sw, v₁_sw, hg_swap⟩)
          · rfl
        subst hk_sw
        refine ⟨-v₀_sw, ?_⟩
        set H' := H.map (MulAut.conj (wreathPerm6 false false 0 (-v₀_sw))).toMonoidHom
        have hH'_le : H' ≤ wreathGroup6 := (shift_conj_preserves_properties (-v₀_sw) H hle).1
        have hdiag_H' : ∀ u₀ : ZMod 3, wreathPerm6 false false u₀ u₀ ∈ H' := fun u₀ ↦ by
          rw [mem_map_conj_shift_wreathPerm6_iff (-v₀_sw) hle]
          simpa using hmem_Teq u₀
        have htt0_H' : wreathPerm6 true true 0 0 ∈ H' := by
          set d := v₁_sw - v₀_sw
          have hsw_H' : wreathPerm6 true true 0 d ∈ H' := by
            rw [mem_map_conj_shift_wreathPerm6_iff (-v₀_sw) hle]
            have hc0 : (0 : ZMod 3) - (if true then -v₀_sw else 0) = v₀_sw := by simp
            have hc1 : d - (if true then 0 else -v₀_sw) +
                (if true then -1 else 1) * (-v₀_sw) = v₁_sw := by
              dsimp [d]; simp
            rwa [hc0, hc1]
          have hsq := H'.mul_mem hsw_H' hsw_H'
          rw [wreathPerm6_mul] at hsq
          have hsq' : wreathPerm6 false false d (-d) ∈ H' := by simpa using hsq
          rw [mem_map_conj_shift_wreathPerm6_iff (-v₀_sw) hle] at hsq'
          have hT0 : (d - 0, -d - (-v₀_sw) + 1 * (-v₀_sw)) ∈ T :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq'⟩
          rw [hT_eq, Finset.mem_filter] at hT0
          have hd0 : d = 0 := (zmod3_eq_neg_iff_zero d).mp (by linear_combination hT0.2)
          rwa [hd0] at hsw_H'
        right; left
        ext σ
        rw [group6T2Diag, mem_wreathSubgroup6_iff]
        constructor
        · intro hσ
          obtain ⟨k, s, a, b, rfl⟩ := hH'_le hσ
          have hks : k = s := by
            cases k <;> cases s
            · rfl
            · exfalso; apply hft
              rw [mem_map_conj_shift_wreathPerm6_iff (-v₀_sw) hle] at hσ
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, _, hσ⟩
            · exfalso; apply hft
              have h2 := H'.mul_mem hσ htt0_H'
              rw [wreathPerm6_mul, mem_map_conj_shift_wreathPerm6_iff (-v₀_sw) hle] at h2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, _, h2⟩
            · rfl
          subst hks
          have hab : a = b := by
            have hm0 : wreathPerm6 false false (if k then b else a)
                (if k then a else b) ∈ H' := by
              cases k
              · simpa using hσ
              · have h2 := H'.mul_mem hσ htt0_H'
                rw [wreathPerm6_mul] at h2; simpa using h2
            rw [mem_map_conj_shift_wreathPerm6_iff (-v₀_sw) hle] at hm0
            have hT0 : ((if k then b else a) - 0,
                (if k then a else b) - (-v₀_sw) + 1 * (-v₀_sw)) ∈ T :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0⟩
            rw [hT_eq, Finset.mem_filter] at hT0
            have hab0 := hT0.2
            cases k <;> simp only [Bool.false_eq_true, ↓reduceIte] at hab0 <;>
              first | linear_combination hab0 | linear_combination -hab0
          exact ⟨k, k, a, b, ⟨rfl, hab⟩, rfl⟩
        · rintro ⟨k, _, a, _, ⟨rfl, rfl⟩, rfl⟩
          cases k
          · exact hdiag_H' a
          · have hmul := H'.mul_mem (hdiag_H' a) htt0_H'
            rw [wreathPerm6_mul] at hmul; simpa using hmul
    · -- Case `T = T_sum`: every translation `(false, false, u₀, u₁) ∈ H` has `u₀ + u₁ = 0`
      have hmem_Tsum : ∀ {u₀ u₁ : ZMod 3}, u₀ + u₁ = 0 → wreathPerm6 false false u₀ u₁ ∈ H := by
        intro u₀ u₁ hsum
        have h : (u₀, u₁) ∈ T := by
          rw [hT_sum]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum⟩
        exact (Finset.mem_filter.mp h).2
      by_cases hft : (false, true) ∈ P_proj
      · obtain ⟨w₀, w₁, hwH⟩ := (Finset.mem_filter.mp hft).2
        have hw_sum : w₀ + w₁ = 0 := by
          have hsq := H.mul_mem hwH hwH
          rw [wreathPerm6_mul] at hsq
          have hT_sq : (w₀ + w₁, w₀ + w₁) ∈ T :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [add_comm w₁ w₀] using hsq⟩
          rw [hT_sum, Finset.mem_filter] at hT_sq
          exact (zmod3_add_self_iff_zero (w₀ + w₁)).mp hT_sq.2
        have hft0_H : wreathPerm6 false true 0 0 ∈ H := by
          have hmul := H.mul_mem
            (hmem_Tsum (u₀ := -w₁) (u₁ := -w₀) (by linear_combination -hw_sum)) hwH
          rw [wreathPerm6_mul] at hmul; simpa using hmul
        by_cases htf : ∃ u₀ u₁, wreathPerm6 true false u₀ u₁ ∈ H
        · obtain ⟨u₀, u₁, htf_H⟩ := htf
          set r_sh := u₀ + u₁
          refine ⟨r_sh, ?_⟩
          set H' := H.map (MulAut.conj (wreathPerm6 false false 0 r_sh)).toMonoidHom
          have hH'_le : H' ≤ wreathGroup6 := (shift_conj_preserves_properties r_sh H hle).1
          have hsum_H' : ∀ {a b : ZMod 3}, a + b = 0 → wreathPerm6 false false a b ∈ H' := by
            intro a b hab
            rw [mem_map_conj_shift_wreathPerm6_iff r_sh hle]
            simpa using hmem_Tsum hab
          have hft0_H' : wreathPerm6 false true 0 0 ∈ H' := by
            have hft_r : wreathPerm6 false true r_sh (-r_sh) ∈ H' := by
              rw [mem_map_conj_shift_wreathPerm6_iff r_sh hle]
              simpa using hft0_H
            have hmul := H'.mul_mem (hsum_H' (a := r_sh) (b := -r_sh) (by ring)) hft_r
            rw [wreathPerm6_mul] at hmul; simpa using hmul
          have htf0_H' : wreathPerm6 true false 0 0 ∈ H' := by
            have htf_u : wreathPerm6 true false u₀ (-u₀) ∈ H' := by
              rw [mem_map_conj_shift_wreathPerm6_iff r_sh hle]
              have hc0 : u₀ - (if false then r_sh else 0) = u₀ := by simp
              have hc1 : -u₀ - (if false then 0 else r_sh) +
                  (if true then -1 else 1) * r_sh = u₁ := by
                dsimp [r_sh]
                linear_combination -(u₀ + u₁) * h3
              rwa [hc0, hc1]
            have hmul := H'.mul_mem (hsum_H' (a := -u₀) (b := u₀) (by ring)) htf_u
            rw [wreathPerm6_mul] at hmul; simpa using hmul
          right; right; right; right; right; left
          ext σ
          rw [mem_group6T3Alt_iff]
          constructor
          · intro hσ
            obtain ⟨k, s, a, b, rfl⟩ := hH'_le hσ
            refine ⟨k, s, a, b, ?_, rfl⟩
            set c := if s then b else a
            set d := if s then a else b
            have hm1 : wreathPerm6 k false c d ∈ H' := by
              cases s
              · exact hσ
              · have h2 := H'.mul_mem hσ hft0_H'
                rw [wreathPerm6_mul] at h2; simpa [c, d] using h2
            have hm2 : wreathPerm6 false false (if k then -c else c)
                (if k then -d else d) ∈ H' := by
              cases k
              · simpa using hm1
              · have h2 := H'.mul_mem htf0_H' hm1
                rw [wreathPerm6_mul] at h2; simpa using h2
            rw [mem_map_conj_shift_wreathPerm6_iff r_sh hle] at hm2
            have hT0 : ((if k then -c else c) - 0,
                (if k then -d else d) - r_sh + 1 * r_sh) ∈ T :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm2⟩
            rw [hT_sum, Finset.mem_filter] at hT0
            have hs0 := hT0.2
            cases k <;> cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, c, d] at hs0 <;>
              first | linear_combination hs0 | linear_combination -hs0
          · rintro ⟨k, s, a, b, hab, rfl⟩
            have hks_mem : wreathPerm6 k s 0 0 ∈ H' := by
              cases k <;> cases s
              · rw [wreathPerm6_one]; exact H'.one_mem
              · exact hft0_H'
              · exact htf0_H'
              · have h11 := H'.mul_mem htf0_H' hft0_H'
                rw [wreathPerm6_mul] at h11; simpa using h11
            have htr := hsum_H' (a := if s then b else a) (b := if s then a else b)
              (by cases s <;> simp <;> linear_combination hab)
            have hmul := H'.mul_mem htr hks_mem
            rw [wreathPerm6_mul] at hmul
            cases s <;> simpa using hmul
        · refine ⟨0, ?_⟩
          have hH'_eq_H :
              H.map (MulAut.conj (wreathPerm6 false false 0 0)).toMonoidHom = H := by
            ext x; simp [wreathPerm6_one]
          rw [hH'_eq_H]
          right; right; left
          ext σ
          rw [mem_group6T2_iff]
          constructor
          · intro hσ
            obtain ⟨k, s, a, b, rfl⟩ := hle hσ
            have hk : k = false := by
              cases k
              · rfl
              · exfalso; apply htf
                cases s
                · exact ⟨a, b, hσ⟩
                · have h2 := H.mul_mem hσ hft0_H
                  rw [wreathPerm6_mul] at h2
                  exact ⟨b, a, by simpa using h2⟩
            subst hk
            have hab : a + b = 0 := by
              have hm0 : wreathPerm6 false false (if s then b else a)
                  (if s then a else b) ∈ H := by
                cases s
                · exact hσ
                · have h2 := H.mul_mem hσ hft0_H
                  rw [wreathPerm6_mul] at h2; simpa using h2
              have hT0 : (if s then b else a, if s then a else b) ∈ T :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0⟩
              rw [hT_sum, Finset.mem_filter] at hT0
              have hs0 := hT0.2
              cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs0 <;>
                linear_combination hs0
            exact ⟨false, s, a, b, ⟨rfl, hab⟩, rfl⟩
          · rintro ⟨_, s, a, b, ⟨rfl, hab⟩, rfl⟩
            cases s
            · exact hmem_Tsum hab
            · have hmul := H.mul_mem
                (hmem_Tsum (u₀ := b) (u₁ := a) (by linear_combination hab)) hft0_H
              rw [wreathPerm6_mul] at hmul; simpa using hmul
      · -- `(false, true) ∉ P_proj`, so `k_sw = true` and `H'` is `group6T1Anti`
        have hk_sw : k_sw = true := by
          cases k_sw
          · exfalso; exact hft (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v₀_sw, v₁_sw, hg_swap⟩)
          · rfl
        subst hk_sw
        refine ⟨v₀_sw + v₁_sw, ?_⟩
        set d_sw := v₀_sw + v₁_sw
        set H' := H.map (MulAut.conj (wreathPerm6 false false 0 d_sw)).toMonoidHom
        have hH'_le : H' ≤ wreathGroup6 := (shift_conj_preserves_properties d_sw H hle).1
        have hsum_H' : ∀ {a b : ZMod 3}, a + b = 0 → wreathPerm6 false false a b ∈ H' := by
          intro a b hab
          rw [mem_map_conj_shift_wreathPerm6_iff d_sw hle]
          simpa using hmem_Tsum hab
        have htt0_H' : wreathPerm6 true true 0 0 ∈ H' := by
          have hsw_H' : wreathPerm6 true true (v₀_sw + d_sw) (v₁_sw + d_sw) ∈ H' := by
            rw [mem_map_conj_shift_wreathPerm6_iff d_sw hle]
            have hc0 : v₀_sw + d_sw - (if true then d_sw else 0) = v₀_sw := by simp
            have hc1 : v₁_sw + d_sw - (if true then 0 else d_sw) +
                (if true then -1 else 1) * d_sw = v₁_sw := by simp
            rwa [hc0, hc1]
          have hw'_sum : (-(v₁_sw + d_sw)) + (-(v₀_sw + d_sw)) = 0 := by
            dsimp [d_sw]; linear_combination -(v₀_sw + v₁_sw) * h3
          have hmul := H'.mul_mem (hsum_H' hw'_sum) hsw_H'
          rw [wreathPerm6_mul] at hmul
          simpa using hmul
        right; right; right; left
        ext σ
        rw [group6T1Anti, mem_wreathSubgroup6_iff]
        constructor
        · intro hσ
          obtain ⟨k, s, a, b, rfl⟩ := hH'_le hσ
          have hks : k = s := by
            cases k <;> cases s
            · rfl
            · exfalso; apply hft
              rw [mem_map_conj_shift_wreathPerm6_iff d_sw hle] at hσ
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, _, hσ⟩
            · exfalso; apply hft
              have h2 := H'.mul_mem hσ htt0_H'
              rw [wreathPerm6_mul, mem_map_conj_shift_wreathPerm6_iff d_sw hle] at h2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, _, h2⟩
            · rfl
          subst hks
          have hab : a + b = 0 := by
            have hm0 : wreathPerm6 false false (if k then b else a)
                (if k then a else b) ∈ H' := by
              cases k
              · simpa using hσ
              · have h2 := H'.mul_mem hσ htt0_H'
                rw [wreathPerm6_mul] at h2; simpa using h2
            rw [mem_map_conj_shift_wreathPerm6_iff d_sw hle] at hm0
            have hT0 : ((if k then b else a) - 0,
                (if k then a else b) - d_sw + 1 * d_sw) ∈ T :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0⟩
            rw [hT_sum, Finset.mem_filter] at hT0
            have hab0 := hT0.2
            cases k <;> simp only [Bool.false_eq_true, ↓reduceIte] at hab0 <;>
              linear_combination hab0
          exact ⟨k, k, a, b, ⟨rfl, hab⟩, rfl⟩
        · rintro ⟨k, _, a, b, ⟨rfl, hab⟩, rfl⟩
          cases k
          · exact hsum_H' hab
          · have hmul := H'.mul_mem
              (hsum_H' (a := b) (b := a) (by linear_combination hab)) htt0_H'
            rw [wreathPerm6_mul] at hmul; simpa using hmul
    · -- Case `T = Finset.univ`: every translation `(false, false, u₀, u₁) ∈ H`
      refine ⟨0, ?_⟩
      have hH_trans : ∀ u₀ u₁ : ZMod 3, wreathPerm6 false false u₀ u₁ ∈ H := fun u₀ u₁ ↦ by
        have h : (u₀, u₁) ∈ T := by rw [hT_univ]; exact Finset.mem_univ _
        exact (Finset.mem_filter.mp h).2
      have hH_proj : ∀ k s u₀ u₁, (k, s) ∈ P_proj → wreathPerm6 k s u₀ u₁ ∈ H := by
        intro k s u₀ u₁ hks
        obtain ⟨w₀, w₁, hwH⟩ := (Finset.mem_filter.mp hks).2
        dsimp only at hwH
        have hdiff := hH_trans (if s then u₁ - w₁ else u₀ - w₀) (if s then u₀ - w₀ else u₁ - w₁)
        have hmul := H.mul_mem hdiff hwH
        rw [wreathPerm6_mul] at hmul
        have heq : wreathPerm6 (xor false k) (xor false s)
            ((if false then (-1 : ZMod 3) else 1) * w₀ +
              if s then (if s then u₀ - w₀ else u₁ - w₁) else (if s then u₁ - w₁ else u₀ - w₀))
            ((if false then (-1 : ZMod 3) else 1) * w₁ +
              if s then (if s then u₁ - w₁ else u₀ - w₀) else (if s then u₀ - w₀ else u₁ - w₁)) =
            wreathPerm6 k s u₀ u₁ := by
          congr 1 <;> cases k <;> cases s <;> simp
        rwa [heq] at hmul
      have hH_id : H.map (MulAut.conj (wreathPerm6 false false 0 0)).toMonoidHom = H := by
        ext x; simp [wreathPerm6_one]
      rw [hH_id]
      by_cases htf : (true, false) ∈ P_proj
      · right; right; right; right; right; right; right; right
        ext σ
        rw [group6T9_eq_wreathGroup6, mem_wreathGroup6_iff]
        refine ⟨fun h ↦ hle h, ?_⟩
        rintro ⟨k, s, u₀, u₁, rfl⟩
        apply hH_proj k s u₀ u₁
        cases k <;> cases s
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, 0, 0, by rw [wreathPerm6_one]; exact H.one_mem⟩
        · cases k_sw
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v₀_sw, v₁_sw, hg_swap⟩
          · have h01 := H.mul_mem (hH_proj true false 0 0 htf) hg_swap
            rw [wreathPerm6_mul] at h01
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, _, h01⟩
        · exact htf
        · cases k_sw
          · have h11 := H.mul_mem (hH_proj true false 0 0 htf) hg_swap
            rw [wreathPerm6_mul] at h11
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, _, h11⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v₀_sw, v₁_sw, hg_swap⟩
      · cases k_sw
        · right; right; right; right; right; right; left
          ext σ
          rw [mem_group6T5_iff]
          constructor
          · intro hσ
            obtain ⟨k, s, a, b, rfl⟩ := hle hσ
            have hk : k = false := by
              cases k
              · rfl
              · exfalso; apply htf
                cases s
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, hσ⟩
                · have h2 := H.mul_mem hσ hg_swap
                  rw [wreathPerm6_mul] at h2
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, _, h2⟩
            exact ⟨k, s, a, b, hk, rfl⟩
          · rintro ⟨_, s, a, b, rfl, rfl⟩
            apply hH_proj false s a b
            cases s
            · exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, 0, 0, by rw [wreathPerm6_one]; exact H.one_mem⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v₀_sw, v₁_sw, hg_swap⟩
        · right; right; right; right; right; right; right; left
          ext σ
          rw [group6T5Diag, mem_wreathSubgroup6_iff]
          constructor
          · intro hσ
            obtain ⟨k, s, a, b, rfl⟩ := hle hσ
            have hks : k = s := by
              cases k <;> cases s
              · rfl
              · exfalso; apply htf
                have h2 := H.mul_mem hσ hg_swap
                rw [wreathPerm6_mul] at h2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, _, h2⟩
              · exfalso; exact htf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, hσ⟩)
              · rfl
            exact ⟨k, s, a, b, hks, rfl⟩
          · rintro ⟨k, _, a, b, rfl, rfl⟩
            apply hH_proj k k a b
            cases k
            · exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, 0, 0, by rw [wreathPerm6_one]; exact H.one_mem⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v₀_sw, v₁_sw, hg_swap⟩
  -- Combine the 9 canonical representatives with `HasComplexConj6`, invariant truth values,
  -- and pairwise non-conjugacy of `group6T2, group6T1, group6T5, group6T3, group6T9`.
  obtain ⟨r, hr⟩ := hrep
  dsimp only at hr
  obtain ⟨_, hpar, hsum, hroot, hcc⟩ := shift_conj_preserves_properties r H hle
  set τ := wreathPerm6 false false 0 r
  generalize hH'_def : H.map (MulAut.conj τ).toMonoidHom = H'
  rw [hH'_def] at hr hpar hsum hroot hcc
  have hcc' : HasComplexConj6 H' := hcc.mpr hconj6
  have hconj_iff : ∀ G : Subgroup (Perm (Fin 6)),
      (∃ σ : Perm (Fin 6), H'.map (MulAut.conj σ).toMonoidHom = G) ↔
        (∃ σ : Perm (Fin 6), H.map (MulAut.conj σ).toMonoidHom = G) :=
    fun G ↦ ⟨fun h ↦ exists_map_conj_trans ⟨τ, hH'_def⟩ h,
      fun h ↦ exists_map_conj_trans (exists_map_conj_symm ⟨τ, hH'_def⟩) h⟩
  rw [← hpar, ← hsum, ← hroot, ← hconj_iff group6T2, ← hconj_iff group6T1, ← hconj_iff group6T5,
    ← hconj_iff group6T3, ← hconj_iff group6T9]
  have hnot_6T1 : ¬ HasComplexConj6 group6T1 := by
    rintro ⟨s, u₀, u₁, hm⟩
    obtain ⟨_, _, _, _, ⟨rfl, _⟩, heq⟩ := mem_group6T1_iff.mp hm
    exact Bool.noConfusion (wreathPerm6_inj heq).1
  have hnot_6T2 : ¬ HasComplexConj6 group6T2 := by
    rintro ⟨s, u₀, u₁, hm⟩
    obtain ⟨_, _, _, _, ⟨rfl, _⟩, heq⟩ := mem_group6T2_iff.mp hm
    exact Bool.noConfusion (wreathPerm6_inj heq).1
  have hnot_6T5 : ¬ HasComplexConj6 group6T5 := by
    rintro ⟨s, u₀, u₁, hm⟩
    obtain ⟨_, _, _, _, rfl, heq⟩ := mem_group6T5_iff.mp hm
    exact Bool.noConfusion (wreathPerm6_inj heq).1
  have inv_6T2Diag :
      HasEqualParity6 group6T2Diag ∧ ¬ HasInvariantSum6 group6T2Diag ∧
        HasInvariantRoot6 group6T2Diag := by
    refine ⟨?_, ?_, ?_⟩
    · intro k s u₀ u₁ hm
      obtain ⟨k', _, _, _, ⟨rfl, _⟩, heq⟩ := mem_wreathSubgroup6_iff.mp hm
      obtain ⟨rfl, rfl, _, _⟩ := wreathPerm6_inj heq; rfl
    · rintro ⟨c, hc⟩
      exact zmod3_not_add_two c
        (hc false false 1 1 (mem_wreathSubgroup6_iff.mpr ⟨false, false, 1, 1, ⟨rfl, rfl⟩, rfl⟩))
    · refine ⟨0, fun k s u₀ u₁ hm ↦ ?_⟩
      obtain ⟨k', _, a, _, ⟨rfl, rfl⟩, heq⟩ := mem_wreathSubgroup6_iff.mp hm
      obtain ⟨rfl, rfl, rfl, rfl⟩ := wreathPerm6_inj heq
      exact zmod3_root_diag _ _ _
  have inv_6T1Anti :
      HasEqualParity6 group6T1Anti ∧ HasInvariantSum6 group6T1Anti ∧
        ¬ HasInvariantRoot6 group6T1Anti := by
    refine ⟨?_, ?_, ?_⟩
    · intro k s u₀ u₁ hm
      obtain ⟨k', _, _, _, ⟨rfl, _⟩, heq⟩ := mem_wreathSubgroup6_iff.mp hm
      obtain ⟨rfl, rfl, _, _⟩ := wreathPerm6_inj heq; rfl
    · refine ⟨0, fun k s u₀ u₁ hm ↦ ?_⟩
      obtain ⟨k', _, a, b, ⟨rfl, hab⟩, heq⟩ := mem_wreathSubgroup6_iff.mp hm
      obtain ⟨rfl, rfl, rfl, rfl⟩ := wreathPerm6_inj heq
      simp [hab]
    · rintro ⟨j, hj⟩
      exact zmod3_not_root_12 j
        (hj false false 1 2 (mem_wreathSubgroup6_iff.mpr ⟨false, false, 1, 2, ⟨rfl, rfl⟩, rfl⟩))
  have inv_6T5Diag :
      HasEqualParity6 group6T5Diag ∧ ¬ HasInvariantSum6 group6T5Diag ∧
        ¬ HasInvariantRoot6 group6T5Diag := by
    refine ⟨?_, ?_, ?_⟩
    · intro k s u₀ u₁ hm
      obtain ⟨k', _, _, _, rfl, heq⟩ := mem_wreathSubgroup6_iff.mp hm
      obtain ⟨rfl, rfl, _, _⟩ := wreathPerm6_inj heq; rfl
    · rintro ⟨c, hc⟩
      exact zmod3_not_add_one c
        (hc false false 1 0 (mem_wreathSubgroup6_iff.mpr ⟨false, false, 1, 0, rfl, rfl⟩))
    · rintro ⟨j, hj⟩
      exact zmod3_not_root_10 j
        (hj false false 1 0 (mem_wreathSubgroup6_iff.mpr ⟨false, false, 1, 0, rfl, rfl⟩))
  have inv_6T3 :
      ¬ HasEqualParity6 group6T3 ∧ ¬ HasInvariantSum6 group6T3 ∧
        HasInvariantRoot6 group6T3 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact Bool.noConfusion
        (h true false 0 0 (mem_group6T3_iff.mpr ⟨true, false, 0, 0, rfl, rfl⟩))
    · rintro ⟨c, hc⟩
      exact zmod3_not_add_two c
        (hc false false 1 1 (mem_group6T3_iff.mpr ⟨false, false, 1, 1, rfl, rfl⟩))
    · refine ⟨0, fun k s u₀ u₁ hm ↦ ?_⟩
      obtain ⟨k', s', a, _, rfl, heq⟩ := mem_group6T3_iff.mp hm
      obtain ⟨rfl, rfl, rfl, rfl⟩ := wreathPerm6_inj heq
      exact zmod3_root_diag _ _ _
  have inv_6T3Alt :
      ¬ HasEqualParity6 group6T3Alt ∧ HasInvariantSum6 group6T3Alt ∧
        ¬ HasInvariantRoot6 group6T3Alt := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact Bool.noConfusion
        (h true false 0 0 (mem_group6T3Alt_iff.mpr ⟨true, false, 0, 0, rfl, rfl⟩))
    · refine ⟨0, fun k s u₀ u₁ hm ↦ ?_⟩
      obtain ⟨k', s', a, b, hab, heq⟩ := mem_group6T3Alt_iff.mp hm
      obtain ⟨rfl, rfl, rfl, rfl⟩ := wreathPerm6_inj heq
      simp [hab]
    · rintro ⟨j, hj⟩
      exact zmod3_not_root_12 j
        (hj false false 1 2 (mem_group6T3Alt_iff.mpr ⟨false, false, 1, 2, rfl, rfl⟩))
  have inv_6T9 :
      ¬ HasEqualParity6 group6T9 ∧ ¬ HasInvariantSum6 group6T9 ∧
        ¬ HasInvariantRoot6 group6T9 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact Bool.noConfusion
        (h true false 0 0 (mem_group6T9_iff.mpr ⟨true, false, 0, 0, trivial, rfl⟩))
    · rintro ⟨c, hc⟩
      exact zmod3_not_add_one c
        (hc false false 1 0 (mem_group6T9_iff.mpr ⟨false, false, 1, 0, trivial, rfl⟩))
    · rintro ⟨j, hj⟩
      exact zmod3_not_root_10 j
        (hj false false 1 0 (mem_group6T9_iff.mpr ⟨false, false, 1, 0, trivial, rfl⟩))
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hcc' hnot_6T1
  · have hc2 := exists_map_conj_group6T2Diag
    refine ⟨⟨fun _ ↦ hc2, fun _ ↦ ⟨inv_6T2Diag.1, inv_6T2Diag.2.2⟩⟩,
      ⟨fun h ↦ absurd h.2.1 inv_6T2Diag.2.1, fun h ↦
        (not_conj_group6T1_group6T2 (exists_map_conj_trans (exists_map_conj_symm h) hc2)).elim⟩,
      ⟨fun h ↦ absurd inv_6T2Diag.2.2 h.2.2, fun h ↦
        (not_conj_group6T2_group6T5 (exists_map_conj_trans (exists_map_conj_symm hc2) h)).elim⟩,
      ⟨fun h ↦ absurd inv_6T2Diag.1 h.1, fun h ↦
        (not_conj_group6T2_group6T3 (exists_map_conj_trans (exists_map_conj_symm hc2) h)).elim⟩,
      ⟨fun h ↦ absurd inv_6T2Diag.1 h.1, fun h ↦
        (not_conj_group6T2_group6T9 (exists_map_conj_trans (exists_map_conj_symm hc2) h)).elim⟩⟩
  · exact absurd hcc' hnot_6T2
  · have hc1 := exists_map_conj_group6T1Anti
    refine ⟨⟨fun h ↦ absurd h.2 inv_6T1Anti.2.2, fun h ↦
        (not_conj_group6T1_group6T2 (exists_map_conj_trans (exists_map_conj_symm hc1) h)).elim⟩,
      ⟨fun _ ↦ hc1, fun _ ↦ inv_6T1Anti⟩,
      ⟨fun h ↦ absurd inv_6T1Anti.2.1 h.2.1, fun h ↦
        (not_conj_group6T1_group6T5 (exists_map_conj_trans (exists_map_conj_symm hc1) h)).elim⟩,
      ⟨fun h ↦ absurd inv_6T1Anti.1 h.1, fun h ↦
        (not_conj_group6T1_group6T3 (exists_map_conj_trans (exists_map_conj_symm hc1) h)).elim⟩,
      ⟨fun h ↦ absurd inv_6T1Anti.1 h.1, fun h ↦
        (not_conj_group6T1_group6T9 (exists_map_conj_trans (exists_map_conj_symm hc1) h)).elim⟩⟩
  · refine ⟨⟨fun h ↦ absurd h.1 inv_6T3.1, fun h ↦
        (not_conj_group6T2_group6T3 (exists_map_conj_symm h)).elim⟩,
      ⟨fun h ↦ absurd h.1 inv_6T3.1, fun h ↦
        (not_conj_group6T1_group6T3 (exists_map_conj_symm h)).elim⟩,
      ⟨fun h ↦ absurd h.1 inv_6T3.1, fun h ↦ (not_conj_group6T3_group6T5 h).elim⟩,
      ⟨fun _ ↦ exists_map_conj_refl group6T3, fun _ ↦ ⟨inv_6T3.1, Or.inr inv_6T3.2.2⟩⟩,
      ⟨fun h ↦ absurd inv_6T3.2.2 h.2.2, fun h ↦ (not_conj_group6T3_group6T9 h).elim⟩⟩
  · have hc3 := exists_map_conj_group6T3_group6T3Alt
    refine ⟨⟨fun h ↦ absurd h.1 inv_6T3Alt.1, fun h ↦
        (not_conj_group6T2_group6T3 (exists_map_conj_symm (exists_map_conj_trans hc3 h))).elim⟩,
      ⟨fun h ↦ absurd h.1 inv_6T3Alt.1, fun h ↦
        (not_conj_group6T1_group6T3 (exists_map_conj_symm (exists_map_conj_trans hc3 h))).elim⟩,
      ⟨fun h ↦ absurd h.1 inv_6T3Alt.1, fun h ↦
        (not_conj_group6T3_group6T5 (exists_map_conj_trans hc3 h)).elim⟩,
      ⟨fun _ ↦ exists_map_conj_symm hc3, fun _ ↦ ⟨inv_6T3Alt.1, Or.inl inv_6T3Alt.2.1⟩⟩,
      ⟨fun h ↦ absurd inv_6T3Alt.2.1 h.2.1, fun h ↦
        (not_conj_group6T3_group6T9 (exists_map_conj_trans hc3 h)).elim⟩⟩
  · exact absurd hcc' hnot_6T5
  · have hc5 := exists_map_conj_group6T5Diag
    refine ⟨⟨fun h ↦ absurd h.2 inv_6T5Diag.2.2, fun h ↦
        (not_conj_group6T2_group6T5 (exists_map_conj_symm
          (exists_map_conj_trans (exists_map_conj_symm hc5) h))).elim⟩,
      ⟨fun h ↦ absurd h.2.1 inv_6T5Diag.2.1, fun h ↦
        (not_conj_group6T1_group6T5 (exists_map_conj_symm
          (exists_map_conj_trans (exists_map_conj_symm hc5) h))).elim⟩,
      ⟨fun _ ↦ hc5, fun _ ↦ inv_6T5Diag⟩,
      ⟨fun h ↦ absurd inv_6T5Diag.1 h.1, fun h ↦
        (not_conj_group6T3_group6T5 (exists_map_conj_symm
          (exists_map_conj_trans (exists_map_conj_symm hc5) h))).elim⟩,
      ⟨fun h ↦ absurd inv_6T5Diag.1 h.1, fun h ↦
        (not_conj_group6T5_group6T9 (exists_map_conj_trans (exists_map_conj_symm hc5) h)).elim⟩⟩
  · refine ⟨⟨fun h ↦ absurd h.1 inv_6T9.1, fun h ↦
        (not_conj_group6T2_group6T9 (exists_map_conj_symm h)).elim⟩,
      ⟨fun h ↦ absurd h.1 inv_6T9.1, fun h ↦
        (not_conj_group6T1_group6T9 (exists_map_conj_symm h)).elim⟩,
      ⟨fun h ↦ absurd h.1 inv_6T9.1, fun h ↦
        (not_conj_group6T5_group6T9 (exists_map_conj_symm h)).elim⟩,
      ⟨fun h ↦ h.2.elim (fun hs ↦ absurd hs inv_6T9.2.1) (fun hr ↦ absurd hr inv_6T9.2.2),
        fun h ↦ (not_conj_group6T3_group6T9 (exists_map_conj_symm h)).elim⟩,
      ⟨fun _ ↦ exists_map_conj_refl group6T9, fun _ ↦ inv_6T9⟩⟩

end Papers.arxiv_2410_00870

end
