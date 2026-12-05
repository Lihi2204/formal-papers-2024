module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Bardakov, A. L. Iskra, "Orders of
   products of horizontal class transpositions", arXiv:2409.13341,
   https://arxiv.org/abs/2409.13341. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.ClassTransposition
public import Mathlib.Data.Int.GCD
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Preliminaries on Class Transpositions and Horizontal Class Transpositions

This module formalizes Section 2 and Kohl's identity from Section 3 of Bardakov and Iskra,
*Orders of products of horizontal class transpositions* (`arXiv:2409.13341`), building on
`PaperLib.GroupTheory.SpecificGroups.ClassTransposition`.

## Main declarations

- **Geometric interpretation & classification (Section 2)**: `classTranspositionVertices`,
  `IsVerticalClassParams`, `IsHorizontalClassParams`, `IsObliqueClassParams`,
  `classParams_trichotomy`, and `isHorizontal_or_isOblique_of_disjoint`.
- **Disjointness criterion (Section 2, Lemma `\ref{LD}`)**: `disjoint_residueClass_iff_not_gcd_dvd`
  and `not_disjoint_residueClass_of_vertical`.
- **Kohl's monomorphism (Section 2)**: `kohlMonomorphism`, `kohlMonomorphism_injective`,
  `kohlMonomorphism_range`, `kohlMonomorphism_range_map`, `kohlMonomorphism_apply`, and
  `kohlMonomorphism_swap`.
- **Kohl's identity (Section 3)**: `kohl_two_four_identity` and
  `horizClassTransposition_two_zero_one_apply`.

## Source correspondence

- `main.tex`:
  - Section 2 (`Preliminaries`): geometric classification (lines 170–175), Lemma `\ref{LD}`
    (lines 177–184), Kohl's monomorphism $\varphi_m : S_m \to CT(\mathbb{Z})$ (lines 194–202).
  - Section 3 (`Some properties of the group CT(\mathbb{Z})`): Kohl's identity (lines 208–211).
-/

@[expose] public section

namespace Papers.arxiv_2409_13341

open Equiv (Perm)
open Equiv.Perm

/-! ### 1. Geometric interpretation and classification of class transposition parameters -/

/-- The plane vertices `((r₁, m₁), (r₂, m₂))` attached to residue-class parameters
`r₁(m₁)` and `r₂(m₂)`. -/
def classTranspositionVertices (r₁ : ℤ) (m₁ : ℕ) (r₂ : ℤ) (m₂ : ℕ) : (ℤ × ℕ) × (ℤ × ℕ) :=
  ((r₁, m₁), (r₂, m₂))

theorem classTranspositionVertices_def (r₁ : ℤ) (m₁ : ℕ) (r₂ : ℤ) (m₂ : ℕ) :
    classTranspositionVertices r₁ m₁ r₂ m₂ = ((r₁, m₁), (r₂, m₂)) := rfl

/-- Parameters `(r₁, m₁)` and `(r₂, m₂)` are **vertical** if `r₁ = r₂`. -/
def IsVerticalClassParams (r₁ r₂ : ℤ) : Prop := r₁ = r₂

theorem isVerticalClassParams_def (r₁ r₂ : ℤ) : IsVerticalClassParams r₁ r₂ ↔ r₁ = r₂ := Iff.rfl

/-- Parameters `(r₁, m₁)` and `(r₂, m₂)` are **horizontal** if `m₁ = m₂`. -/
def IsHorizontalClassParams (m₁ m₂ : ℕ) : Prop := m₁ = m₂

theorem isHorizontalClassParams_def (m₁ m₂ : ℕ) :
    IsHorizontalClassParams m₁ m₂ ↔ m₁ = m₂ := Iff.rfl

/-- Parameters `(r₁, m₁)` and `(r₂, m₂)` are **oblique** if they are neither vertical nor
horizontal, i.e., `r₁ ≠ r₂` and `m₁ ≠ m₂`. -/
def IsObliqueClassParams (r₁ : ℤ) (m₁ : ℕ) (r₂ : ℤ) (m₂ : ℕ) : Prop := r₁ ≠ r₂ ∧ m₁ ≠ m₂

theorem isObliqueClassParams_def (r₁ : ℤ) (m₁ : ℕ) (r₂ : ℤ) (m₂ : ℕ) :
    IsObliqueClassParams r₁ m₁ r₂ m₂ ↔ r₁ ≠ r₂ ∧ m₁ ≠ m₂ := Iff.rfl

theorem isObliqueClassParams_iff_not_vertical_not_horizontal (r₁ : ℤ) (m₁ : ℕ) (r₂ : ℤ) (m₂ : ℕ) :
    IsObliqueClassParams r₁ m₁ r₂ m₂ ↔
      ¬ IsVerticalClassParams r₁ r₂ ∧ ¬ IsHorizontalClassParams m₁ m₂ := Iff.rfl

/-- Every parameter tuple `(r₁, m₁, r₂, m₂)` is vertical, horizontal-nonvertical, or oblique. -/
theorem classParams_trichotomy (r₁ : ℤ) (m₁ : ℕ) (r₂ : ℤ) (m₂ : ℕ) :
    IsVerticalClassParams r₁ r₂ ∨
      (¬ IsVerticalClassParams r₁ r₂ ∧ IsHorizontalClassParams m₁ m₂) ∨
      IsObliqueClassParams r₁ m₁ r₂ m₂ := by
  by_cases hr : r₁ = r₂
  · exact Or.inl hr
  · by_cases hm : m₁ = m₂
    · exact Or.inr (Or.inl ⟨hr, hm⟩)
    · exact Or.inr (Or.inr ⟨hr, hm⟩)

theorem not_isVertical_and_isOblique {r₁ : ℤ} {m₁ : ℕ} {r₂ : ℤ} {m₂ : ℕ} :
    ¬ (IsVerticalClassParams r₁ r₂ ∧ IsObliqueClassParams r₁ m₁ r₂ m₂) := by
  rintro ⟨hr, hne, _⟩; exact hne hr

theorem not_isHorizontal_and_isOblique {r₁ : ℤ} {m₁ : ℕ} {r₂ : ℤ} {m₂ : ℕ} :
    ¬ (IsHorizontalClassParams m₁ m₂ ∧ IsObliqueClassParams r₁ m₁ r₂ m₂) := by
  rintro ⟨hm, _, hne⟩; exact hne hm

/-! ### 2. Disjointness criterion for residue classes -/

/-- Two residue classes `r₁(m₁)` and `r₂(m₂)` are disjoint if and only if
`gcd(m₁, m₂)` does not divide `|r₁ - r₂|`. -/
theorem disjoint_residueClass_iff_not_gcd_dvd (r₁ r₂ : ℤ) (m₁ m₂ : ℕ) :
    Disjoint (Int.residueClass r₁ m₁) (Int.residueClass r₂ m₂) ↔
      ¬ ((Nat.gcd m₁ m₂ : ℤ) ∣ |r₁ - r₂|) := by
  rw [Set.disjoint_left]
  constructor
  · intro hdisj hdvd
    have hsub : (Nat.gcd m₁ m₂ : ℤ) ∣ r₁ - r₂ := by
      rcases abs_choice (r₁ - r₂) with h | h
      · rwa [← h]
      · rw [h] at hdvd; exact dvd_neg.mp hdvd
    obtain ⟨t, ht⟩ := hsub
    have hbez := Nat.gcd_eq_gcd_ab m₁ m₂
    let k : ℤ := -(Nat.gcdA m₁ m₂ * t)
    let l : ℤ := Nat.gcdB m₁ m₂ * t
    have heq : r₁ + k * (m₁ : ℤ) = r₂ + l * (m₂ : ℤ) := by
      have h1 : (Nat.gcd m₁ m₂ : ℤ) * t =
          (m₁ : ℤ) * (Nat.gcdA m₁ m₂ * t) + (m₂ : ℤ) * (Nat.gcdB m₁ m₂ * t) := by
        rw [hbez]; ring
      dsimp only [k, l]
      linarith
    have hm1 : r₁ + k * (m₁ : ℤ) ∈ Int.residueClass r₁ m₁ := Int.add_mul_mem_residueClass r₁ k m₁
    have hm2 : r₁ + k * (m₁ : ℤ) ∈ Int.residueClass r₂ m₂ := by
      rw [heq]; exact Int.add_mul_mem_residueClass r₂ l m₂
    exact hdisj hm1 hm2
  · intro hndvd z hz₁ hz₂
    obtain ⟨k, hk⟩ := Int.mem_residueClass_iff.mp hz₁
    obtain ⟨l, hl⟩ := Int.mem_residueClass_iff.mp hz₂
    have hdiff : r₁ - r₂ = l * (m₂ : ℤ) - k * (m₁ : ℤ) := by linarith
    have hg₁ : (Nat.gcd m₁ m₂ : ℤ) ∣ (m₁ : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m₁ m₂)
    have hg₂ : (Nat.gcd m₁ m₂ : ℤ) ∣ (m₂ : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m₁ m₂)
    have hdvd_diff : (Nat.gcd m₁ m₂ : ℤ) ∣ r₁ - r₂ := by
      rw [hdiff]
      exact dvd_sub (dvd_mul_of_dvd_right hg₂ l) (dvd_mul_of_dvd_right hg₁ k)
    exact hndvd ((dvd_abs _ _).mpr hdvd_diff)

/-- Vertical residue classes are never disjoint. -/
theorem not_disjoint_residueClass_of_vertical {r₁ r₂ : ℤ} (m₁ m₂ : ℕ)
    (hv : IsVerticalClassParams r₁ r₂) :
    ¬ Disjoint (Int.residueClass r₁ m₁) (Int.residueClass r₂ m₂) := by
  rw [disjoint_residueClass_iff_not_gcd_dvd, not_not, hv, sub_self, abs_zero]
  exact dvd_zero _

/-- Every disjoint pair of residue classes is uniquely either horizontal or oblique. -/
theorem isHorizontal_or_isOblique_of_disjoint {r₁ r₂ : ℤ} {m₁ m₂ : ℕ}
    (hdisj : Disjoint (Int.residueClass r₁ m₁) (Int.residueClass r₂ m₂)) :
    (IsHorizontalClassParams m₁ m₂ ∧ ¬ IsObliqueClassParams r₁ m₁ r₂ m₂) ∨
      (IsObliqueClassParams r₁ m₁ r₂ m₂ ∧ ¬ IsHorizontalClassParams m₁ m₂) := by
  have hnv : ¬ IsVerticalClassParams r₁ r₂ := fun hv ↦
    not_disjoint_residueClass_of_vertical m₁ m₂ hv hdisj
  rcases classParams_trichotomy r₁ m₁ r₂ m₂ with hv | ⟨_, hh⟩ | ho
  · exact absurd hv hnv
  · exact Or.inl ⟨hh, fun ho ↦ not_isHorizontal_and_isOblique ⟨hh, ho⟩⟩
  · exact Or.inr ⟨ho, fun hh ↦ not_isHorizontal_and_isOblique ⟨hh, ho⟩⟩

/-! ### 3. Kohl's monomorphism $\varphi_m : S_m \to CT(\mathbb{Z})$ -/

/-- Kohl's monomorphism `S_m →* CT(ℤ)` embedding `Equiv.Perm (Fin m)` onto the horizontal
class transposition subgroup `CT_m ≤ CT(ℤ)`. -/
noncomputable def kohlMonomorphism (m : ℕ) : Perm (Fin m) →* classTranspositionGroup :=
  (Subgroup.inclusion (horizontalClassTranspositionGroup_le_classTranspositionGroup m)).comp
    (horizClassTranspositionGroupMulEquivPerm m).symm.toMonoidHom

theorem kohlMonomorphism_injective (m : ℕ) : Function.Injective (kohlMonomorphism m) :=
  (Subgroup.inclusion_injective
    (horizontalClassTranspositionGroup_le_classTranspositionGroup m)).comp
    (horizClassTranspositionGroupMulEquivPerm m).symm.injective

theorem kohlMonomorphism_range (m : ℕ) :
    (kohlMonomorphism m).range =
      Subgroup.comap classTranspositionGroup.subtype (horizontalClassTranspositionGroup m) := by
  ext x
  simp only [MonoidHom.mem_range, Subgroup.mem_comap, Subgroup.coe_subtype, kohlMonomorphism,
    MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ((horizClassTranspositionGroupMulEquivPerm m).symm σ).2
  · intro hx
    refine ⟨horizClassTranspositionGroupMulEquivPerm m ⟨x.1, hx⟩, ?_⟩
    apply Subtype.ext
    rw [Subgroup.coe_inclusion]
    change (((horizClassTranspositionGroupMulEquivPerm m).symm
      (horizClassTranspositionGroupMulEquivPerm m ⟨x.1, hx⟩) :
        horizontalClassTranspositionGroup m) : Perm ℤ) = x.1
    rw [(horizClassTranspositionGroupMulEquivPerm m).symm_apply_apply]

theorem kohlMonomorphism_range_map (m : ℕ) :
    (kohlMonomorphism m).range.map classTranspositionGroup.subtype =
      horizontalClassTranspositionGroup m := by
  rw [kohlMonomorphism_range, Subgroup.map_comap_eq, Subgroup.range_subtype,
    inf_of_le_right (horizontalClassTranspositionGroup_le_classTranspositionGroup m)]

/-- Explicit pointwise formula for Kohl's monomorphism on `ℤ` when `0 < m`:
`φ_m(σ)(z) = z + σ(z mod m) - (z mod m)`. -/
theorem kohlMonomorphism_apply (m : ℕ) (hm : 0 < m) (σ : Perm (Fin m)) (z : ℤ) :
    ((kohlMonomorphism m σ : classTranspositionGroup) : Perm ℤ) z =
      z + ((σ ⟨(z % (m : ℤ)).toNat, by
        have hm_pos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
        have h0 := Int.emod_nonneg z hm_pos.ne'
        have hlt := Int.emod_lt_of_pos z hm_pos
        omega⟩ : Fin m) : ℤ) - z % (m : ℤ) := by
  have hm_pos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have h0 := Int.emod_nonneg z hm_pos.ne'
  have hlt := Int.emod_lt_of_pos z hm_pos
  let s : Fin m := ⟨(z % (m : ℤ)).toNat, by omega⟩
  have hs_cast : (s : ℤ) = z % (m : ℤ) := by simp [s]; omega
  set g := (horizClassTranspositionGroupMulEquivPerm m).symm σ
  have hg_coe : ((kohlMonomorphism m σ : classTranspositionGroup) : Perm ℤ) = g.1 := rfl
  have hblock : blockRestrictHom m 0 g = σ :=
    (horizClassTranspositionGroupMulEquivPerm m).apply_symm_apply σ
  have hs_val := blockRestrictHom_apply_cast m 0 g s
  rw [hblock] at hs_val
  simp only [zero_mul, zero_add, sub_zero] at hs_val
  have hsync := horizClassTranspositionGroup_sync_apply g.2 (z / (m : ℤ)) s
  have hq := Int.mul_ediv_add_emod z (m : ℤ)
  have hz_eq : z = (z / (m : ℤ)) * (m : ℤ) + (s : ℤ) := by
    rw [hs_cast, mul_comm]; exact hq.symm
  rw [hg_coe]
  conv_lhs => rw [hz_eq, hsync, ← hs_val]
  have hq' : (z / (m : ℤ)) * (m : ℤ) = z - z % (m : ℤ) := by linarith
  rw [hq']
  ring

/-- `kohlMonomorphism m` sends the transposition `Equiv.swap r₁ r₂` to
`horizClassTransposition m r₁ r₂`. -/
@[simp]
theorem kohlMonomorphism_swap (m : ℕ) (r₁ r₂ : Fin m) :
    ((kohlMonomorphism m (Equiv.swap r₁ r₂) : classTranspositionGroup) : Perm ℤ) =
      horizClassTransposition m r₁ r₂ := by
  have h := blockRestrictHom_horizClassTransposition m 0 r₁ r₂
  have h' : (horizClassTranspositionGroupMulEquivPerm m).symm (Equiv.swap r₁ r₂) =
      ⟨horizClassTransposition m r₁ r₂,
        horizClassTransposition_mem_horizClassTranspositionGroup r₁ r₂⟩ := by
    apply (horizClassTranspositionGroupMulEquivPerm m).injective
    rw [MulEquiv.apply_symm_apply]
    exact h.symm
  exact congrArg Subtype.val h'

/-! ### 4. Kohl's identity in Section 3 -/

/-- Kohl's identity: $\tau_{0(2), 1(2)} = \tau_{0(4), 1(4)} \cdot \tau_{2(4), 3(4)}$. -/
theorem kohl_two_four_identity :
    horizClassTransposition 2 0 1 =
      horizClassTransposition 4 0 1 * horizClassTransposition 4 2 3 := by
  ext z
  have hmod : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
  have hq : z = 4 * (z / 4) + z % 4 := (Int.mul_ediv_add_emod z 4).symm
  rcases hmod with h | h | h | h
  · have h1 : z = ((0 : Fin 2) : ℤ) + (2 * (z / 4)) * ((2 : ℕ) : ℤ) := by simp; omega
    have h2 : z = ((0 : Fin 4) : ℤ) + (z / 4) * ((4 : ℕ) : ℤ) := by simp; omega
    have hfix : horizClassTransposition 4 2 3 z = z :=
      horizClassTransposition_apply_of_emod_ne (by simp [h]) (by simp [h])
    rw [Perm.mul_apply, hfix]
    conv_lhs => rw [h1, horizClassTransposition_apply_add_mul]
    conv_rhs => rw [h2, horizClassTransposition_apply_add_mul]
    simp; ring
  · have h1 : z = ((1 : Fin 2) : ℤ) + (2 * (z / 4)) * ((2 : ℕ) : ℤ) := by simp; omega
    have h2 : z = ((1 : Fin 4) : ℤ) + (z / 4) * ((4 : ℕ) : ℤ) := by simp; omega
    have hfix : horizClassTransposition 4 2 3 z = z :=
      horizClassTransposition_apply_of_emod_ne (by simp [h]) (by simp [h])
    rw [Perm.mul_apply, hfix]
    conv_lhs => rw [h1, horizClassTransposition_apply_add_mul_right]
    conv_rhs => rw [h2, horizClassTransposition_apply_add_mul_right]
    simp; ring
  · have h1 : z = ((0 : Fin 2) : ℤ) + (2 * (z / 4) + 1) * ((2 : ℕ) : ℤ) := by simp; omega
    have h2 : z = ((2 : Fin 4) : ℤ) + (z / 4) * ((4 : ℕ) : ℤ) := by simp; omega
    have hstep : horizClassTransposition 4 2 3 z = ((3 : Fin 4) : ℤ) + (z / 4) * ((4 : ℕ) : ℤ) := by
      conv_lhs => rw [h2, horizClassTransposition_apply_add_mul]
    have hmod0 :
        (((3 : Fin 4) : ℤ) + (z / 4) * ((4 : ℕ) : ℤ)) % ((4 : ℕ) : ℤ) ≠ ((0 : Fin 4) : ℤ) := by
      rw [Int.add_mul_emod_self_right]; decide
    have hmod1 :
        (((3 : Fin 4) : ℤ) + (z / 4) * ((4 : ℕ) : ℤ)) % ((4 : ℕ) : ℤ) ≠ ((1 : Fin 4) : ℤ) := by
      rw [Int.add_mul_emod_self_right]; decide
    rw [Perm.mul_apply, hstep, horizClassTransposition_apply_of_emod_ne hmod0 hmod1]
    conv_lhs => rw [h1, horizClassTransposition_apply_add_mul]
    simp; ring
  · have h1 : z = ((1 : Fin 2) : ℤ) + (2 * (z / 4) + 1) * ((2 : ℕ) : ℤ) := by simp; omega
    have h2 : z = ((3 : Fin 4) : ℤ) + (z / 4) * ((4 : ℕ) : ℤ) := by simp; omega
    have hstep : horizClassTransposition 4 2 3 z = ((2 : Fin 4) : ℤ) + (z / 4) * ((4 : ℕ) : ℤ) := by
      conv_lhs => rw [h2, horizClassTransposition_apply_add_mul_right]
    have hmod0 :
        (((2 : Fin 4) : ℤ) + (z / 4) * ((4 : ℕ) : ℤ)) % ((4 : ℕ) : ℤ) ≠ ((0 : Fin 4) : ℤ) := by
      rw [Int.add_mul_emod_self_right]; decide
    have hmod1 :
        (((2 : Fin 4) : ℤ) + (z / 4) * ((4 : ℕ) : ℤ)) % ((4 : ℕ) : ℤ) ≠ ((1 : Fin 4) : ℤ) := by
      rw [Int.add_mul_emod_self_right]; decide
    rw [Perm.mul_apply, hstep, horizClassTransposition_apply_of_emod_ne hmod0 hmod1]
    conv_lhs => rw [h1, horizClassTransposition_apply_add_mul_right]
    simp; ring

/-- Pointwise evaluation of $\tau_{0(2), 1(2)}$: $z \mapsto z + (-1)^{|z|}$. -/
theorem horizClassTransposition_two_zero_one_apply (z : ℤ) :
    horizClassTransposition 2 0 1 z = z + (-1 : ℤ) ^ z.natAbs := by
  have hmod : z % 2 = 0 ∨ z % 2 = 1 := by omega
  have hq : z = (z / 2) * 2 + z % 2 := by linarith [Int.mul_ediv_add_emod z 2]
  rcases hmod with h | h
  · have hev : Even z.natAbs := Int.natAbs_even.mpr (Int.even_iff.mpr h)
    rw [hev.neg_one_pow]
    have hz : z = ((0 : Fin 2) : ℤ) + (z / 2) * ((2 : ℕ) : ℤ) := by simp; omega
    conv_lhs => rw [hz, horizClassTransposition_apply_add_mul]
    simp; omega
  · have hodd : Odd z.natAbs := by
      rw [← Nat.not_even_iff_odd, Int.natAbs_even, Int.even_iff]; omega
    rw [hodd.neg_one_pow]
    have hz : z = ((1 : Fin 2) : ℤ) + (z / 2) * ((2 : ℕ) : ℤ) := by simp; omega
    conv_lhs => rw [hz, horizClassTransposition_apply_add_mul_right]
    simp; omega

end Papers.arxiv_2409_13341
