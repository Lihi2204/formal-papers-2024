module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Busenhart, "Maximal Circular Point
   Sets over Arbitrary Fields and an Application to Cryptography", arXiv:2411.00648 (v1),
   https://arxiv.org/abs/2411.00648v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00648.Parametrization
public import Mathlib.Algebra.Group.Subgroup.Even

import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Encodable

/-!
# Maximal Circular Point Sets over Prime Fields

Formalization of Section 3.1 of Chris Busenhart, *Maximal Circular Point Sets over Arbitrary
Fields and an Application to Cryptography* (`arXiv:2411.00648v1`).

## Main declarations

- **Uniformity property**: `FieldPlane.HasUniformityProperty`,
  `FieldPlane.not_hasUniformityProperty_parabola_zmod_five`,
  `FieldPlane.hasUniformityProperty_line`, `FieldPlane.hasUniformityProperty_circle`.
- **Coset partition & finite prime fields**: `FieldPlane.circleCosetMap`,
  `FieldPlane.hasRationalSqDist_iff_circleCosetMap_eq`, `FieldPlane.signHom`,
  `FieldPlane.primeOddClassOne`, `FieldPlane.primeOddClassTwo`,
  `FieldPlane.isEMaximalCircularPointSet_primeOddClassOne`,
  `FieldPlane.isEMaximalCircularPointSet_primeOddClassTwo`,
  `FieldPlane.isEMaximalCircularPointSet_iff_eq_primeOddClass_of_finite`,
  `FieldPlane.natCard_primeOddClassOne`, `FieldPlane.natCard_primeOddClassTwo`,
  `FieldPlane.cardinal_units_quotient_square_of_char_ne_two`,
  `FieldPlane.cardinal_units_quotient_square_of_char_two`,
  `FieldPlane.circle_zmod_thirteen_eq`, `FieldPlane.natCard_circle_zmod_thirteen`,
  `FieldPlane.isSquare_zmod_thirteen_iff`, `FieldPlane.natCard_eMaximal_zmod_thirteen`.
- **Cosets of `ℚˣ` and infinite prime fields**: `FieldPlane.ratUnitsCosetEquiv`,
  `FieldPlane.cardinal_rat_units_quotient_square`,
  `FieldPlane.cardinal_eMaximal_rat_eq_aleph0`,
  `FieldPlane.cardinal_eMaximal_set_rat_eq_aleph0`.
- **Prime-field classification**: `FieldPlane.theorem_prime_field_partition`,
  `FieldPlane.isCMaximal_iff_isEMaximal_of_isPrimeField`.

## Source correspondence

- `arXiv:2411.00648v1`, Section 3.1: `\label{F_13_with_distances}`
  (`FieldPlane.circle_zmod_thirteen_eq`, `FieldPlane.natCard_circle_zmod_thirteen`,
  `FieldPlane.isSquare_zmod_thirteen_iff`, `FieldPlane.natCard_eMaximal_zmod_thirteen`);
  uniformity definition, `\label{ex_uniform_prop}` (`FieldPlane.HasUniformityProperty`,
  `FieldPlane.not_hasUniformityProperty_parabola_zmod_five`,
  `FieldPlane.hasUniformityProperty_line`);
  `\label{lemma_uniform_prop}` (`FieldPlane.hasUniformityProperty_circle`);
  `\label{prop_fin_prim_field}` (`FieldPlane.signHom`, `FieldPlane.primeOddClassOne`,
  `FieldPlane.primeOddClassTwo`, `FieldPlane.isEMaximalCircularPointSet_primeOddClassOne`,
  `FieldPlane.isEMaximalCircularPointSet_primeOddClassTwo`,
  `FieldPlane.isEMaximalCircularPointSet_iff_eq_primeOddClass_of_finite`,
  `FieldPlane.natCard_primeOddClassOne`, `FieldPlane.natCard_primeOddClassTwo`);
  `\label{lemma_cosets_of_Q}` (`FieldPlane.ratUnitsCosetEquiv`,
  `FieldPlane.cardinal_rat_units_quotient_square`);
  `\label{prop_infin_prim_field}` (`FieldPlane.cardinal_eMaximal_rat_eq_aleph0`,
  `FieldPlane.cardinal_eMaximal_set_rat_eq_aleph0`);
  `\label{theorem_prime_field}` (`FieldPlane.theorem_prime_field_partition`,
  `FieldPlane.isCMaximal_iff_isEMaximal_of_isPrimeField`).

## Formalization Notes

None.
-/

namespace FieldPlane

@[expose] public section

/-! ### 1. The Uniformity Property -/

section Uniformity

variable {F : Type*} [Field F]

/-- A subset `C ⊆ F × F` satisfies the uniformity property if for any `P, Q ∈ C`, `n : ℕ`, and
`d : F`, whenever `n` distinct points of `C` have squared distance `d` from `P`, there exist `n`
distinct points of `C` having squared distance `d` from `Q`. -/
def HasUniformityProperty (C : Set (F × F)) : Prop :=
  ∀ P ∈ C, ∀ Q ∈ C, ∀ (n : ℕ) (d : F),
    (∃ S : Finset (F × F), S.card = n ∧ (↑S : Set (F × F)) ⊆ C ∧ ∀ R ∈ S, sqDist P R = d) →
    (∃ T : Finset (F × F), T.card = n ∧ (↑T : Set (F × F)) ⊆ C ∧ ∀ R ∈ T, sqDist Q R = d)

theorem hasUniformityProperty_def (C : Set (F × F)) :
    HasUniformityProperty C ↔
      ∀ P ∈ C, ∀ Q ∈ C, ∀ (n : ℕ) (d : F),
        (∃ S : Finset (F × F),
          S.card = n ∧ (↑S : Set (F × F)) ⊆ C ∧ ∀ R ∈ S, sqDist P R = d) →
        (∃ T : Finset (F × F),
          T.card = n ∧ (↑T : Set (F × F)) ⊆ C ∧ ∀ R ∈ T, sqDist Q R = d) := Iff.rfl

theorem hasUniformityProperty_iff (C : Set (F × F)) :
    HasUniformityProperty C ↔
      ∀ P ∈ C, ∀ Q ∈ C, ∀ (d : F) (S : Finset (F × F)),
        (↑S : Set (F × F)) ⊆ C → (∀ R ∈ S, sqDist P R = d) →
        ∃ T : Finset (F × F),
          T.card = S.card ∧ (↑T : Set (F × F)) ⊆ C ∧ ∀ R ∈ T, sqDist Q R = d :=
  ⟨fun h P hP Q hQ d S hSC hS ↦ h P hP Q hQ S.card d ⟨S, rfl, hSC, hS⟩, by
    rintro h P hP Q hQ n d ⟨S, rfl, hSC, hS⟩; exact h P hP Q hQ d S hSC hS⟩

private lemma hasUniformityProperty_of_transitive_isometry {C : Set (F × F)}
    (h : ∀ P ∈ C, ∀ Q ∈ C, ∃ σ : Equiv.Perm (F × F),
      σ P = Q ∧ Set.MapsTo σ C C ∧ ∀ X Y : F × F, sqDist (σ X) (σ Y) = sqDist X Y) :
    HasUniformityProperty C := by
  rw [hasUniformityProperty_iff]
  intro P hP Q hQ d S hSC hS
  obtain ⟨σ, hPQ, hmaps, hisom⟩ := h P hP Q hQ
  refine ⟨S.map σ.toEmbedding, Finset.card_map _, ?_, ?_⟩
  · rintro _ hR'; rcases Finset.mem_map.mp hR' with ⟨R, hRS, rfl⟩; exact hmaps (hSC hRS)
  · rintro _ hR'; rcases Finset.mem_map.mp hR' with ⟨R, hRS, rfl⟩
    change sqDist Q (σ R) = d; rw [← hPQ, hisom, hS R hRS]

local instance instFactPrimeFiveUniform : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Over `ZMod 5`, the parabola `y = x ^ 2` does not satisfy the uniformity property: `(2, 4)`
has a point `(3, 4)` at squared distance `1`, whereas `(0, 0)` has none. -/
theorem not_hasUniformityProperty_parabola_zmod_five :
    ¬ HasUniformityProperty {P : ZMod 5 × ZMod 5 | P.2 = P.1 ^ 2} := by
  intro h
  have hP : ((2 : ZMod 5), (4 : ZMod 5)) ∈ {P : ZMod 5 × ZMod 5 | P.2 = P.1 ^ 2} := by decide
  have hQ : ((0 : ZMod 5), (0 : ZMod 5)) ∈ {P : ZMod 5 × ZMod 5 | P.2 = P.1 ^ 2} := by decide
  have hS : (↑({((3 : ZMod 5), (4 : ZMod 5))} : Finset (ZMod 5 × ZMod 5)) :
      Set (ZMod 5 × ZMod 5)) ⊆ {P : ZMod 5 × ZMod 5 | P.2 = P.1 ^ 2} := by
    intro R hR; rw [Finset.coe_singleton, Set.mem_singleton_iff] at hR; subst hR; decide
  have hSd : ∀ R ∈ ({((3 : ZMod 5), (4 : ZMod 5))} : Finset (ZMod 5 × ZMod 5)),
      sqDist ((2 : ZMod 5), 4) R = 1 := by
    intro R hR; rw [Finset.mem_singleton] at hR; subst hR; rw [sqDist_apply]; decide
  obtain ⟨T, hTcard, hTC, hTd⟩ := h _ hP _ hQ 1 1 ⟨{((3 : ZMod 5), 4)}, by decide, hS, hSd⟩
  obtain ⟨R, hRT⟩ := Finset.card_eq_one.mp hTcard
  have hRmem : R ∈ T := hRT ▸ Finset.mem_singleton_self R
  have hRC := hTC hRmem; have hRd := hTd R hRmem
  rcases R with ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, sqDist_apply, zero_sub, neg_sq] at hRC hRd
  rw [hRC] at hRd; fin_cases x <;> revert hRd <;> decide

/-- Every line `y = a * x + b` over any field `F` satisfies the uniformity property. -/
theorem hasUniformityProperty_line (a b : F) :
    HasUniformityProperty {P : F × F | P.2 = a * P.1 + b} := by
  refine hasUniformityProperty_of_transitive_isometry fun P hP Q hQ ↦ ?_
  simp only [Set.mem_ofPred_eq] at hP hQ
  refine ⟨translation (Q.1 - P.1, Q.2 - P.2), by ext <;> simp, ?_,
    fun X Y ↦ sqDist_translation _ X Y⟩
  intro R hR; simp only [Set.mem_ofPred_eq, translation_apply] at hR ⊢
  linear_combination hR + hQ - hP

/-- Every circle of nonzero radius over an arbitrary field satisfies the uniformity property. -/
theorem hasUniformityProperty_circle (M : F × F) {r : F} (hr : r ≠ 0) :
    HasUniformityProperty (circle M r) := by
  refine hasUniformityProperty_of_transitive_isometry fun P hP Q hQ ↦ ?_
  obtain ⟨σ, hσ, hPQ⟩ := rotationSubgroup_transitive_on_circle hr hP hQ
  exact ⟨σ, hPQ, rotationSubgroup_mapsTo_circle hσ r, fun X Y ↦ sqDist_rotationSubgroup hσ X Y⟩

end Uniformity

/-! ### 2. Coset Map and E-Maximal Partitions over Prime Fields -/

section CosetPartition

variable {F : Type*} [Field F]

private lemma units_isSquare_iff_coe (u : Fˣ) : IsSquare u ↔ IsSquare (u : F) := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨(x : F), by rw [← Units.val_mul, ← hx]⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  have hy0 : y ≠ 0 := fun h0 ↦ u.ne_zero (by rw [h0, mul_zero] at hy; exact hy)
  exact ⟨Units.mk0 y hy0, Units.ext hy⟩

private lemma isSquare_units_mul_iff_eq_mk (u v : Fˣ) :
    IsSquare ((u : F) * (v : F)) ↔
      (QuotientGroup.mk u : Fˣ ⧸ Subgroup.square Fˣ) = QuotientGroup.mk v := by
  rw [← Units.val_mul, ← units_isSquare_iff_coe, QuotientGroup.eq, Subgroup.mem_square]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨u⁻¹ * w, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨u * w, ?_⟩⟩
  · calc u⁻¹ * v = (u⁻¹ * u⁻¹) * (u * v) := by group
      _ = (u⁻¹ * u⁻¹) * (w * w) := by rw [hw]
      _ = (u⁻¹ * w) * (u⁻¹ * w) := by rw [mul_mul_mul_comm]
  · calc u * v = (u * u) * (u⁻¹ * v) := by group
      _ = (u * u) * (w * w) := by rw [hw]
      _ = (u * w) * (u * w) := by rw [mul_mul_mul_comm]

private lemma isSquare_div_sq_iff {a b : F} (ha : a ≠ 0) :
    IsSquare (a ^ 2 / b) ↔ IsSquare b := by
  by_cases hb : b = 0
  · subst hb; simp [IsSquare.zero]
  · refine ⟨fun ⟨w, hw⟩ ↦ ⟨a / w, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨a / y, ?_⟩⟩
    · have hw0 : w ≠ 0 := fun h0 ↦ div_ne_zero (pow_ne_zero 2 ha) hb (by simpa [h0] using hw)
      have h : w ^ 2 * b = a ^ 2 := by field_simp at hw; linear_combination -hw
      field_simp; linear_combination h
    · have hy0 : y ≠ 0 := fun h0 ↦ hb (by rw [h0, mul_zero] at hy; exact hy)
      rw [hy]; field_simp

/-- In characteristic `≠ 2` with `r ≠ 0`, `circleCosetMap` assigns to `(M.1, M.2 + r)` the trivial
coset `1` and to `paramNeTwo M.1 M.2 r t` the coset of `t ^ 2 + 1` in `Fˣ ⧸ Subgroup.square Fˣ`. -/
noncomputable def circleCosetMap (hchar : ringChar F ≠ 2) (M : F × F) {r : F} (hr : r ≠ 0) :
    ↥(circle M r) → Fˣ ⧸ Subgroup.square Fˣ :=
  fun P ↦ match (circleEquivOptionOfCharNeTwo hchar M hr).symm P with
    | none => 1
    | some t => QuotientGroup.mk (Units.mk0 (t.1 ^ 2 + 1) t.2)

@[simp] theorem circleCosetMap_north (hchar : ringChar F ≠ 2) (M : F × F) {r : F} (hr : r ≠ 0) :
    circleCosetMap hchar M hr ⟨(M.1, M.2 + r), add_radius_snd_mem_circle M r⟩ = 1 := by
  have h : (⟨(M.1, M.2 + r), add_radius_snd_mem_circle M r⟩ : ↥(circle M r)) =
      circleEquivOptionOfCharNeTwo hchar M hr none := Subtype.ext rfl
  rw [circleCosetMap, h, Equiv.symm_apply_apply]

theorem circleCosetMap_paramNeTwo (hchar : ringChar F ≠ 2) (M : F × F) {r : F}
    (hr : r ≠ 0) {t : F} (ht : t ^ 2 + 1 ≠ 0) :
    circleCosetMap hchar M hr ⟨paramNeTwo M.1 M.2 r t, paramNeTwo_mem_circle ht⟩ =
      QuotientGroup.mk (Units.mk0 (t ^ 2 + 1) ht) := by
  have h : (⟨paramNeTwo M.1 M.2 r t, paramNeTwo_mem_circle ht⟩ : ↥(circle M r)) =
      circleEquivOptionOfCharNeTwo hchar M hr (some ⟨t, ht⟩) := Subtype.ext rfl
  rw [circleCosetMap, h, Equiv.symm_apply_apply]

/-- Over a prime field of characteristic `≠ 2`, two points on `circle M r` (`r ≠ 0`) have rational
squared distance if and only if they share the same `circleCosetMap` coset. -/
theorem hasRationalSqDist_iff_circleCosetMap_eq (hprime : IsPrimeField F)
    (hchar : ringChar F ≠ 2) (M : F × F) {r : F} (hr : r ≠ 0) (P Q : ↥(circle M r)) :
    HasRationalSqDist (P : F × F) (Q : F × F) ↔
      circleCosetMap hchar M hr P = circleCosetMap hchar M hr Q := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hnone : circleEquivOptionOfCharNeTwo hchar M hr none =
      ⟨(M.1, M.2 + r), add_radius_snd_mem_circle M r⟩ := Subtype.ext rfl
  have hsome : ∀ t : {t : F // t ^ 2 + 1 ≠ 0}, circleEquivOptionOfCharNeTwo hchar M hr (some t) =
      ⟨paramNeTwo M.1 M.2 r t.1, paramNeTwo_mem_circle t.2⟩ := fun _ ↦ Subtype.ext rfl
  obtain ⟨o₁, rfl⟩ := (circleEquivOptionOfCharNeTwo hchar M hr).surjective P
  obtain ⟨o₂, rfl⟩ := (circleEquivOptionOfCharNeTwo hchar M hr).surjective Q
  cases o₁ with
  | none => cases o₂ with
    | none => simp
    | some t₂ =>
      rw [hnone, hsome t₂, circleCosetMap_north, circleCosetMap_paramNeTwo hchar M hr t₂.2,
        hasRationalSqDist_comm, hasRationalSqDist_def, isPrimeSquare_iff_isSquare hprime,
        sqDist_paramNeTwo_north M.1 M.2 r t₂.2,
        show 4 * r ^ 2 / (t₂.1 ^ 2 + 1) = (2 * r) ^ 2 / (t₂.1 ^ 2 + 1) by ring,
        isSquare_div_sq_iff (mul_ne_zero h2 hr), eq_comm, QuotientGroup.eq_one_iff,
        Subgroup.mem_square, units_isSquare_iff_coe, Units.val_mk0]
  | some t₁ => cases o₂ with
    | none =>
      rw [hsome t₁, hnone, circleCosetMap_paramNeTwo hchar M hr t₁.2, circleCosetMap_north,
        hasRationalSqDist_def, isPrimeSquare_iff_isSquare hprime,
        sqDist_paramNeTwo_north M.1 M.2 r t₁.2,
        show 4 * r ^ 2 / (t₁.1 ^ 2 + 1) = (2 * r) ^ 2 / (t₁.1 ^ 2 + 1) by ring,
        isSquare_div_sq_iff (mul_ne_zero h2 hr), QuotientGroup.eq_one_iff, Subgroup.mem_square,
        units_isSquare_iff_coe, Units.val_mk0]
    | some t₂ =>
      rw [hsome t₁, hsome t₂, circleCosetMap_paramNeTwo hchar M hr t₁.2,
        circleCosetMap_paramNeTwo hchar M hr t₂.2]
      by_cases hteq : t₁.1 = t₂.1
      · simp [hteq]
      · rw [hasRationalSqDist_def, isPrimeSquare_iff_isSquare hprime,
          sqDist_paramNeTwo M.1 M.2 r t₁.2 t₂.2,
          show 4 * r ^ 2 * (t₁.1 - t₂.1) ^ 2 / ((t₁.1 ^ 2 + 1) * (t₂.1 ^ 2 + 1)) =
            (2 * r * (t₁.1 - t₂.1)) ^ 2 / ((t₁.1 ^ 2 + 1) * (t₂.1 ^ 2 + 1)) by ring,
          isSquare_div_sq_iff (mul_ne_zero (mul_ne_zero h2 hr) (sub_ne_zero.mpr hteq))]
        exact isSquare_units_mul_iff_eq_mk (Units.mk0 _ t₁.2) (Units.mk0 _ t₂.2)

/-- Fiber of `circle M r` above a coset `c : Fˣ ⧸ Subgroup.square Fˣ`. -/
def circleCosetFiber (hchar : ringChar F ≠ 2) (M : F × F) {r : F} (hr : r ≠ 0)
    (c : Fˣ ⧸ Subgroup.square Fˣ) : Set (F × F) :=
  {P : F × F | ∃ hP : P ∈ circle M r, circleCosetMap hchar M hr ⟨P, hP⟩ = c}

@[simp] theorem mem_circleCosetFiber_iff (hchar : ringChar F ≠ 2) (M : F × F) {r : F}
    (hr : r ≠ 0) (c : Fˣ ⧸ Subgroup.square Fˣ) (P : F × F) :
    P ∈ circleCosetFiber hchar M hr c ↔
      ∃ hP : P ∈ circle M r, circleCosetMap hchar M hr ⟨P, hP⟩ = c := Iff.rfl

/-- Over a prime field of characteristic `≠ 2`, e-maximal circular point sets on `circle M r`
(`r ≠ 0`) are precisely the nonempty fibers of `circleCosetMap`. -/
theorem isEMaximalCircularPointSet_iff_exists_circleCosetFiber (hprime : IsPrimeField F)
    (hchar : ringChar F ≠ 2) (M : F × F) {r : F} (hr : r ≠ 0) (S : Set (F × F)) :
    IsEMaximalCircularPointSet M r S ↔
      ∃ c ∈ Set.range (circleCosetMap hchar M hr), S = circleCosetFiber hchar M hr c := by
  constructor
  · intro hS
    obtain ⟨P, hPS⟩ := hS.nonempty
    have hPc := hS.1.2 hPS
    refine ⟨circleCosetMap hchar M hr ⟨P, hPc⟩, ⟨⟨P, hPc⟩, rfl⟩, ?_⟩
    rw [isEMaximalCircularPointSet_iff_maximal] at hS
    refine hS.eq_of_le ⟨fun A ⟨hAc, hA⟩ B ⟨hBc, hB⟩ ↦ ?_, fun _ h ↦ h.1⟩
      fun Q hQS ↦ ⟨hS.1.2 hQS, ?_⟩
    · rw [hasRationalSqDist_iff_circleCosetMap_eq hprime hchar M hr ⟨A, hAc⟩ ⟨B, hBc⟩, hA, hB]
    · rw [← hasRationalSqDist_iff_circleCosetMap_eq hprime hchar M hr ⟨Q, hS.1.2 hQS⟩ ⟨P, hPc⟩]
      exact hS.1.1 hQS hPS
  · rintro ⟨c, ⟨⟨P₀, hP₀⟩, hc⟩, rfl⟩
    rw [isEMaximalCircularPointSet_iff_forall_mem, isCircularPointSet_def]
    refine ⟨⟨fun A ⟨hAc, hA⟩ B ⟨hBc, hB⟩ ↦ ?_, fun _ h ↦ h.1⟩, fun P hP hPQ ↦ ⟨hP, ?_⟩⟩
    · rw [hasRationalSqDist_iff_circleCosetMap_eq hprime hchar M hr ⟨A, hAc⟩ ⟨B, hBc⟩, hA, hB]
    · rw [← hc]
      exact (hasRationalSqDist_iff_circleCosetMap_eq hprime hchar M hr ⟨P, hP⟩ ⟨P₀, hP₀⟩).mp
        (hPQ P₀ ⟨hP₀, hc⟩)

/-- Over any prime field, distinct e-maximal circular point sets on `circle M r` (`r ≠ 0`) are
pairwise disjoint. -/
theorem isEMaximalCircularPointSet_pairwiseDisjoint_of_isPrimeField (hprime : IsPrimeField F)
    (M : F × F) {r : F} (hr : r ≠ 0) :
    {S : Set (F × F) | IsEMaximalCircularPointSet M r S}.PairwiseDisjoint id := by
  intro S₁ hS₁ S₂ hS₂ hne
  by_cases hchar : ringChar F = 2
  · rw [Set.mem_ofPred_eq, isEMaximalCircularPointSet_iff_eq_circle_of_char_two hchar] at hS₁ hS₂
    exact (hne (hS₁.trans hS₂.symm)).elim
  · rw [Set.mem_ofPred_eq, isEMaximalCircularPointSet_iff_exists_circleCosetFiber
      hprime hchar M hr] at hS₁ hS₂
    rcases hS₁ with ⟨c₁, -, rfl⟩; rcases hS₂ with ⟨c₂, -, rfl⟩
    rw [Function.onFun, id, Set.disjoint_left]
    rintro P ⟨_, hc₁⟩ ⟨_, hc₂⟩
    exact hne (congrArg (circleCosetFiber hchar M hr) (hc₁.symm.trans hc₂))

/-- Over any prime field, the union of all e-maximal circular point sets on `circle M r`
(`r ≠ 0`) equals `circle M r`. -/
theorem sUnion_isEMaximalCircularPointSet_of_isPrimeField (hprime : IsPrimeField F)
    (M : F × F) {r : F} (hr : r ≠ 0) :
    ⋃₀ {S : Set (F × F) | IsEMaximalCircularPointSet M r S} = circle M r := by
  ext P
  refine ⟨fun ⟨S, hS, hPS⟩ ↦ hS.1.2 hPS, fun hP ↦ ?_⟩
  by_cases hchar : ringChar F = 2
  · exact ⟨circle M r, (isEMaximalCircularPointSet_iff_eq_circle_of_char_two hchar M r _).mpr rfl,
      hP⟩
  · refine ⟨circleCosetFiber hchar M hr (circleCosetMap hchar M hr ⟨P, hP⟩), ?_, ⟨hP, rfl⟩⟩
    exact (isEMaximalCircularPointSet_iff_exists_circleCosetFiber hprime hchar M hr _).mpr
      ⟨_, ⟨⟨P, hP⟩, rfl⟩, rfl⟩

/-- Over any prime field, any two e-maximal circular point sets on `circle M r` (`r ≠ 0`) have the
same cardinality. -/
theorem cardinal_eq_of_isEMaximal_of_isPrimeField (hprime : IsPrimeField F) (M : F × F)
    {r : F} (hr : r ≠ 0) {S₁ S₂ : Set (F × F)}
    (hS₁ : IsEMaximalCircularPointSet M r S₁) (hS₂ : IsEMaximalCircularPointSet M r S₂) :
    Cardinal.mk S₁ = Cardinal.mk S₂ := by
  obtain ⟨P₁, hP₁⟩ := hS₁.nonempty; obtain ⟨P₂, hP₂⟩ := hS₂.nonempty
  obtain ⟨a, b, hab, hrot⟩ := exists_rotationAround_apply_eq hr (hS₁.1.2 hP₁) (hS₂.1.2 hP₂)
  have hS₁' := (isEMaximalCircularPointSet_image_rotationAround M hab r S₁).mpr hS₁
  have heq : rotationAround M a b hab '' S₁ = S₂ := by
    by_contra hne
    exact Set.disjoint_left.mp (isEMaximalCircularPointSet_pairwiseDisjoint_of_isPrimeField
      hprime M hr hS₁' hS₂ hne) ⟨P₁, hP₁, hrot⟩ hP₂
  rw [← heq]
  exact Cardinal.mk_congr (Equiv.Set.imageOfInjOn (rotationAround M a b hab) S₁
    (rotationAround M a b hab).injective.injOn)

end CosetPartition

/-! ### 3. Finite Prime Fields and the Quadratic Sign Homomorphism -/

section FinitePrimeFields

/-- Multiplicative quadratic sign homomorphism `Fˣ →* ℤˣ` on a finite field of odd
characteristic, sending squares to `1` and non-squares to `-1`. -/
noncomputable def signHom {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2) :
    Fˣ →* ℤˣ where
  toFun u := @ite ℤˣ (IsSquare u) (Classical.propDecidable _) 1 (-1)
  map_one' := by simp [IsSquare.one]
  map_mul' u v := by
    classical
    have instFin : Fintype F := Fintype.ofFinite F
    have hm : 2 * (Fintype.card F / 2) = Fintype.card F - 1 :=
      Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two hchar)
    have hpow_dich : ∀ x : Fˣ, x ^ (Fintype.card F / 2) = 1 ∨ x ^ (Fintype.card F / 2) = -1 := by
      intro x
      have hsq1 : ((x ^ (Fintype.card F / 2) : Fˣ) : F) ^ 2 = 1 := by
        push_cast; rw [← pow_mul, mul_comm, hm]
        exact FiniteField.pow_card_sub_one_eq_one (x : F) x.ne_zero
      rcases sq_eq_one_iff.mp hsq1 with h1 | h1
      exacts [Or.inl (Units.ext h1), Or.inr (Units.ext h1)]
    have hne : (-1 : Fˣ) ≠ 1 := fun h ↦
      Ring.neg_one_ne_one_of_char_ne_two hchar (congrArg Units.val h)
    have hu := FiniteField.unit_isSquare_iff hchar u
    have hv := FiniteField.unit_isSquare_iff hchar v
    have huv := FiniteField.unit_isSquare_iff hchar (u * v)
    rcases hpow_dich u with hu1 | hu1 <;> rcases hpow_dich v with hv1 | hv1 <;>
      simp [hu, hv, huv, mul_pow, hu1, hv1, hne]

/-- `signHom` evaluates to `1` on unit squares. -/
theorem signHom_apply_of_isSquare {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2)
    {u : Fˣ} (hu : IsSquare u) : signHom hchar u = 1 := by
  classical
  change (if IsSquare u then (1 : ℤˣ) else -1) = 1
  simp [hu]

/-- `signHom` evaluates to `-1` on non-square units. -/
theorem signHom_apply_of_not_isSquare {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2)
    {u : Fˣ} (hu : ¬ IsSquare u) : signHom hchar u = -1 := by
  classical
  change (if IsSquare u then (1 : ℤˣ) else -1) = -1
  simp [hu]

@[simp] theorem signHom_eq_one_iff {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2)
    (u : Fˣ) : signHom hchar u = 1 ↔ IsSquare u := by
  by_cases hu : IsSquare u
  · simp [signHom_apply_of_isSquare hchar hu, hu]
  · simp [signHom_apply_of_not_isSquare hchar hu, hu]

@[simp] theorem signHom_eq_neg_one_iff {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2)
    (u : Fˣ) : signHom hchar u = -1 ↔ ¬ IsSquare u := by
  by_cases hu : IsSquare u
  · simp [signHom_apply_of_isSquare hchar hu, hu]
  · simp [signHom_apply_of_not_isSquare hchar hu, hu]

/-- The kernel of `signHom` is `Subgroup.square Fˣ`. -/
theorem ker_signHom {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2) :
    MonoidHom.ker (signHom hchar) = Subgroup.square Fˣ := by
  ext u; rw [MonoidHom.mem_ker, Subgroup.mem_square, signHom_eq_one_iff]

/-- Over a finite field of odd characteristic, `signHom` is surjective onto `ℤˣ`. -/
theorem signHom_surjective {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2) :
    Function.Surjective (signHom hchar) := by
  intro z; rcases Int.units_eq_one_or z with rfl | rfl
  · exact ⟨1, map_one _⟩
  · obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
    have ha0 : a ≠ 0 := by rintro rfl; exact ha IsSquare.zero
    refine ⟨Units.mk0 a ha0, (signHom_eq_neg_one_iff hchar _).mpr ?_⟩
    rwa [units_isSquare_iff_coe, Units.val_mk0]

/-- For a finite field `F` of odd characteristic, `Fˣ ⧸ Subgroup.square Fˣ` is multiplicatively
isomorphic to `ℤˣ`. -/
noncomputable def unitsQuotientSquareEquivIntUnits {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) : (Fˣ ⧸ Subgroup.square Fˣ) ≃* ℤˣ :=
  (QuotientGroup.quotientMulEquivOfEq (ker_signHom hchar).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (signHom hchar) (signHom_surjective hchar))

/-- For a finite field `F` of odd characteristic, `[Fˣ : Subgroup.square Fˣ] = 2`. -/
theorem cardinal_units_quotient_square_of_char_ne_two {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) : Cardinal.mk (Fˣ ⧸ Subgroup.square Fˣ) = 2 := by
  let e := (unitsQuotientSquareEquivIntUnits hchar).toEquiv
  have _ : Fintype (Fˣ ⧸ Subgroup.square Fˣ) := Fintype.ofEquiv ℤˣ e.symm
  rw [Cardinal.mk_fintype, Fintype.card_congr e]; norm_num

/-- For a finite field `F` of characteristic `2`, `[Fˣ : Subgroup.square Fˣ] = 1`. -/
theorem cardinal_units_quotient_square_of_char_two {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F = 2) : Cardinal.mk (Fˣ ⧸ Subgroup.square Fˣ) = 1 := by
  have htop : Subgroup.square Fˣ = ⊤ := by
    rw [eq_top_iff]; intro u _
    rw [Subgroup.mem_square, units_isSquare_iff_coe]
    exact FiniteField.isSquare_of_char_two hchar (u : F)
  have _ : Subsingleton (Fˣ ⧸ Subgroup.square Fˣ) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ QuotientGroup.eq.mpr (htop ▸ trivial)⟩
  exact Cardinal.mk_eq_one _

section OddClassDefs

variable {F : Type*} [Field F]

/-- The first parity class on `circle M r`: points parametrized by `t` with `t ^ 2 + 1 ≠ 0` and
`t ^ 2 + 1` a non-square in `F`. -/
def primeOddClassOne (M : F × F) (r : F) : Set (F × F) :=
  {P : F × F | ∃ t : F, t ^ 2 + 1 ≠ 0 ∧ ¬ IsSquare (t ^ 2 + 1) ∧ paramNeTwo M.1 M.2 r t = P}

/-- The second parity class on `circle M r`: points parametrized by `t` with `t ^ 2 + 1 ≠ 0` and
`t ^ 2 + 1` a square in `F`, together with the north pole `(M.1, M.2 + r)`. -/
def primeOddClassTwo (M : F × F) (r : F) : Set (F × F) :=
  {P : F × F | (∃ t : F, t ^ 2 + 1 ≠ 0 ∧ IsSquare (t ^ 2 + 1) ∧ paramNeTwo M.1 M.2 r t = P) ∨
    P = (M.1, M.2 + r)}

theorem primeOddClassOne_def (M : F × F) (r : F) :
    primeOddClassOne M r =
      {P : F × F | ∃ t : F, t ^ 2 + 1 ≠ 0 ∧ ¬ IsSquare (t ^ 2 + 1) ∧ paramNeTwo M.1 M.2 r t = P} :=
  rfl

theorem primeOddClassTwo_def (M : F × F) (r : F) :
    primeOddClassTwo M r =
      {P : F × F | (∃ t : F, t ^ 2 + 1 ≠ 0 ∧ IsSquare (t ^ 2 + 1) ∧ paramNeTwo M.1 M.2 r t = P) ∨
        P = (M.1, M.2 + r)} := rfl

@[simp, grind =] theorem mem_primeOddClassOne_iff (M : F × F) (r : F) (P : F × F) :
    P ∈ primeOddClassOne M r ↔
      ∃ t : F, t ^ 2 + 1 ≠ 0 ∧ ¬ IsSquare (t ^ 2 + 1) ∧ paramNeTwo M.1 M.2 r t = P := Iff.rfl

@[simp, grind =] theorem mem_primeOddClassTwo_iff (M : F × F) (r : F) (P : F × F) :
    P ∈ primeOddClassTwo M r ↔
      (∃ t : F, t ^ 2 + 1 ≠ 0 ∧ IsSquare (t ^ 2 + 1) ∧ paramNeTwo M.1 M.2 r t = P) ∨
        P = (M.1, M.2 + r) := Iff.rfl

/-- `primeOddClassOne M r` is contained in `circle M r`. -/
theorem primeOddClassOne_subset_circle (M : F × F) (r : F) :
    primeOddClassOne M r ⊆ circle M r := by
  rintro P ⟨t, ht, -, rfl⟩; exact paramNeTwo_mem_circle ht

/-- `primeOddClassTwo M r` is contained in `circle M r`. -/
theorem primeOddClassTwo_subset_circle (M : F × F) (r : F) :
    primeOddClassTwo M r ⊆ circle M r := by
  rintro P (⟨t, ht, -, rfl⟩ | rfl)
  exacts [paramNeTwo_mem_circle ht, add_radius_snd_mem_circle M r]

/-- `primeOddClassTwo M r` is nonempty, containing the north pole `(M.1, M.2 + r)`. -/
theorem primeOddClassTwo_nonempty (M : F × F) (r : F) : (primeOddClassTwo M r).Nonempty :=
  ⟨(M.1, M.2 + r), Or.inr rfl⟩

/-- In characteristic `≠ 2` with `r ≠ 0`, `primeOddClassOne M r` and `primeOddClassTwo M r` are
disjoint. -/
theorem primeOddClassOne_disjoint_primeOddClassTwo (hchar : ringChar F ≠ 2) (M : F × F) {r : F}
    (hr : r ≠ 0) : Disjoint (primeOddClassOne M r) (primeOddClassTwo M r) := by
  rw [Set.disjoint_left]
  rintro P ⟨t₁, ht₁, hnsq₁, rfl⟩ (⟨t₂, ht₂, hsq₂, hparam⟩ | hnorth)
  · rw [paramNeTwo_injOn hchar hr ht₂ ht₁ hparam] at hsq₂; exact hnsq₁ hsq₂
  · exact paramNeTwo_ne_north hchar hr ht₁ hnorth

/-- In characteristic `≠ 2` with `r ≠ 0`, `primeOddClassOne M r` and `primeOddClassTwo M r` cover
`circle M r`. -/
theorem primeOddClassOne_union_primeOddClassTwo (hchar : ringChar F ≠ 2) (M : F × F) {r : F}
    (hr : r ≠ 0) : primeOddClassOne M r ∪ primeOddClassTwo M r = circle M r := by
  refine Set.Subset.antisymm (Set.union_subset (primeOddClassOne_subset_circle M r)
    (primeOddClassTwo_subset_circle M r)) fun P hP ↦ ?_
  rw [circle_eq_image_union_of_char_ne_two hchar hr] at hP
  rcases hP with ⟨t, ht, rfl⟩ | rfl
  · by_cases hsq : IsSquare (t ^ 2 + 1)
    exacts [Or.inr (Or.inl ⟨t, ht, hsq, rfl⟩), Or.inl ⟨t, ht, hsq, rfl⟩]
  · exact Or.inr (Or.inr rfl)

end OddClassDefs

section FiniteOddCounting

private lemma natCard_sq_sub_sq_eq_one {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) :
    Nat.card {p : F × F // p.1 ^ 2 - p.2 ^ 2 = 1} = Nat.card F - 1 := by
  classical
  have instFin : Fintype F := Fintype.ofFinite F
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  let e₁ : {p : F × F // p.1 ^ 2 - p.2 ^ 2 = 1} ≃ {q : F × F // q.1 * q.2 = 1} :=
    { toFun := fun p ↦ ⟨(p.1.1 - p.1.2, p.1.1 + p.1.2), by linear_combination p.2⟩
      invFun := fun q ↦ ⟨((q.1.1 + q.1.2) / 2, (q.1.2 - q.1.1) / 2), by
        calc ((q.1.1 + q.1.2) / 2) ^ 2 - ((q.1.2 - q.1.1) / 2) ^ 2 = q.1.1 * q.1.2 := by
              field_simp; ring
          _ = 1 := q.2⟩
      left_inv := fun p ↦ by ext <;> dsimp <;> field_simp <;> ring
      right_inv := fun q ↦ by ext <;> dsimp <;> field_simp <;> ring }
  let e₂ : Fˣ ≃ {q : F × F // q.1 * q.2 = 1} :=
    { toFun := fun u ↦ ⟨((u : F), (u⁻¹ : Fˣ)), by simp⟩
      invFun := fun q ↦ Units.mk0 q.1.1 (left_ne_zero_of_mul_eq_one q.2)
      left_inv := fun u ↦ by ext; rfl
      right_inv := fun q ↦ by
        ext
        · rfl
        · dsimp; rw [Units.val_inv_eq_inv_val, Units.val_mk0]
          exact inv_eq_of_mul_eq_one_right q.2 }
  rw [Nat.card_congr (e₁.trans e₂.symm), Nat.card_eq_fintype_card, Fintype.card_units,
    Nat.card_eq_fintype_card]

private lemma natCard_fiber_sq_eq_add_one {F : Type*} [Field F]
    (hchar : ringChar F ≠ 2) (t : F) :
    Nat.card {u : F // u ^ 2 = t ^ 2 + 1} =
      @ite ℕ (t ^ 2 + 1 = 0) (Classical.propDecidable _) 1
        (@ite ℕ (IsSquare (t ^ 2 + 1)) (Classical.propDecidable _) 2 0) := by
  classical
  split_ifs with h0 hsq
  · have e : {u : F // u ^ 2 = t ^ 2 + 1} ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨0, by rw [h0, zero_pow (by decide)]⟩
        left_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (sq_eq_zero_iff.mp (hu.trans h0)).symm
        right_inv := fun () ↦ rfl }
    rw [Nat.card_congr e, Nat.card_unique]
  · rcases hsq with ⟨a, ha⟩
    have ha2 : a ^ 2 = t ^ 2 + 1 := by simpa [sq] using ha.symm
    have ha0 : a ≠ 0 := fun h ↦ h0 (by rw [h, zero_pow (by decide)] at ha2; exact ha2.symm)
    have hane : a ≠ -a := fun h ↦
      ha0 (Ring.eq_self_iff_eq_zero_of_char_ne_two hchar |>.mp h.symm)
    let e : {u : F // u ^ 2 = t ^ 2 + 1} ≃ Bool :=
      { toFun := fun u ↦ if u.1 = a then true else false
        invFun := fun b ↦ if b then ⟨a, ha2⟩ else ⟨-a, by simpa [neg_sq] using ha2⟩
        left_inv := fun ⟨u, hu⟩ ↦ by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hu.trans ha2.symm) with rfl | rfl <;>
            simp [hane.symm]
        right_inv := fun b ↦ by cases b <;> simp [hane.symm] }
    rw [Nat.card_congr e]; simp
  · have _ : IsEmpty {u : F // u ^ 2 = t ^ 2 + 1} :=
      ⟨fun ⟨u, hu⟩ ↦ hsq ⟨u, by simpa [sq] using hu.symm⟩⟩
    exact Nat.card_of_isEmpty

private lemma natCard_paramNeTwo_classes_aux {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) :
    let nSq := Nat.card {t : F // t ^ 2 + 1 ≠ 0 ∧ IsSquare (t ^ 2 + 1)}
    let nNsq := Nat.card {t : F // t ^ 2 + 1 ≠ 0 ∧ ¬ IsSquare (t ^ 2 + 1)}
    (IsSquare (-1 : F) → nSq + 1 = (Nat.card F - 1) / 2 ∧ nNsq = (Nat.card F - 1) / 2) ∧
    (¬ IsSquare (-1 : F) → nSq + 1 = (Nat.card F + 1) / 2 ∧ nNsq = (Nat.card F + 1) / 2) := by
  classical
  have instFin : Fintype F := Fintype.ofFinite F
  let sZero := Finset.univ.filter (fun t : F ↦ t ^ 2 + 1 = 0)
  let sSq := Finset.univ.filter (fun t : F ↦ t ^ 2 + 1 ≠ 0 ∧ IsSquare (t ^ 2 + 1))
  let sNsq := Finset.univ.filter (fun t : F ↦ t ^ 2 + 1 ≠ 0 ∧ ¬ IsSquare (t ^ 2 + 1))
  have hpart : sZero.card + sSq.card + sNsq.card = Nat.card F := by
    have h1 : ∀ t : F, (if t ^ 2 + 1 = 0 then 1 else 0) +
        (if t ^ 2 + 1 ≠ 0 ∧ IsSquare (t ^ 2 + 1) then 1 else 0) +
        (if t ^ 2 + 1 ≠ 0 ∧ ¬ IsSquare (t ^ 2 + 1) then 1 else 0) = 1 := fun t ↦ by
      by_cases h0 : t ^ 2 + 1 = 0 <;> by_cases hsq : IsSquare (t ^ 2 + 1) <;> simp [h0, hsq]
    simp_rw [sZero, sSq, sNsq, Finset.card_filter, ← Finset.sum_add_distrib, h1, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one, Nat.card_eq_fintype_card]
  have eSigma : {p : F × F // p.1 ^ 2 - p.2 ^ 2 = 1} ≃
      (t : F) × {u : F // u ^ 2 = t ^ 2 + 1} :=
    { toFun := fun p ↦ ⟨p.1.2, ⟨p.1.1, by linear_combination p.2⟩⟩
      invFun := fun x ↦ ⟨(x.2.1, x.1), by linear_combination x.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum : Nat.card F - 1 = sZero.card + 2 * sSq.card := by
    rw [← natCard_sq_sub_sq_eq_one hchar, Nat.card_congr eSigma, Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    have hite : ∀ t : F, Fintype.card {u : F // u ^ 2 = t ^ 2 + 1} =
        (if t ^ 2 + 1 = 0 then 1 else 0) +
          2 * (if t ^ 2 + 1 ≠ 0 ∧ IsSquare (t ^ 2 + 1) then 1 else 0) := by
      intro t; rw [← Nat.card_eq_fintype_card, natCard_fiber_sq_eq_add_one hchar]
      by_cases h0 : t ^ 2 + 1 = 0 <;> by_cases hsq : IsSquare (t ^ 2 + 1) <;> simp [h0, hsq]
    simp_rw [hite, Finset.sum_add_distrib, ← Finset.mul_sum, sZero, sSq, Finset.card_filter]
  have eSq : {t : F // t ^ 2 + 1 ≠ 0 ∧ IsSquare (t ^ 2 + 1)} ≃ sSq :=
    { toFun := fun t ↦ ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩⟩
      invFun := fun t ↦ ⟨t.1, (Finset.mem_filter.mp t.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have eNsq : {t : F // t ^ 2 + 1 ≠ 0 ∧ ¬ IsSquare (t ^ 2 + 1)} ≃ sNsq :=
    { toFun := fun t ↦ ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩⟩
      invFun := fun t ↦ ⟨t.1, (Finset.mem_filter.mp t.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsSq : Nat.card {t : F // t ^ 2 + 1 ≠ 0 ∧ IsSquare (t ^ 2 + 1)} = sSq.card := by
    rw [Nat.card_congr eSq, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hsNsq : Nat.card {t : F // t ^ 2 + 1 ≠ 0 ∧ ¬ IsSquare (t ^ 2 + 1)} = sNsq.card := by
    rw [Nat.card_congr eNsq, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hodd : Nat.card F % 2 = 1 :=
    Nat.card_eq_fintype_card (α := F) ▸ FiniteField.odd_card_of_char_ne_two hchar
  have h3 : 3 ≤ Nat.card F := by
    rw [Nat.card_eq_fintype_card] at hodd ⊢; have := Fintype.one_lt_card (α := F); omega
  rw [hsSq, hsNsq]
  constructor
  · rintro ⟨i, hi⟩
    have hi2 : i ^ 2 + 1 = 0 := by linear_combination (by simpa [sq] using hi.symm : i ^ 2 = -1)
    have hi0 : i ≠ 0 := fun h0 ↦
      one_ne_zero (by rw [h0, zero_pow (by decide), zero_add] at hi2; exact hi2)
    have hine : i ≠ -i := fun h ↦ hi0 (Ring.eq_self_iff_eq_zero_of_char_ne_two hchar |>.mp h.symm)
    have hsZero : sZero = {i, -i} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, sZero]
      exact ⟨fun ht ↦ sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination ht - hi2),
        by rintro (rfl | rfl); exacts [hi2, by simpa [neg_sq] using hi2]⟩
    have hsZcard : sZero.card = 2 := by rw [hsZero, Finset.card_pair hine]
    omega
  · intro hnsq
    have hsZero : sZero = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht ↦ hnsq
      ⟨t, by simpa [sq] using (eq_neg_of_add_eq_zero_left (Finset.mem_filter.mp ht).2).symm⟩
    have hsZcard : sZero.card = 0 := by rw [hsZero, Finset.card_empty]
    omega

private noncomputable def primeOddClassOneEquiv {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    (M : F × F) {r : F} (hr : r ≠ 0) :
    {t : F // t ^ 2 + 1 ≠ 0 ∧ ¬ IsSquare (t ^ 2 + 1)} ≃ ↥(primeOddClassOne M r) where
  toFun t := ⟨paramNeTwo M.1 M.2 r t.1, ⟨t.1, t.2.1, t.2.2, rfl⟩⟩
  invFun P := ⟨(P.1.1 - M.1) / (r - (P.1.2 - M.2)), by
    rcases P.2 with ⟨t, ht, hnsq, hpt⟩
    have hinv := paramNeTwo_inv_mem_and_eq hchar hr (hpt ▸ paramNeTwo_mem_circle ht)
      (hpt ▸ paramNeTwo_ne_north hchar hr ht)
    refine ⟨hinv.1, ?_⟩; rwa [paramNeTwo_injOn hchar hr hinv.1 ht (hinv.2.trans hpt.symm)]⟩
  left_inv t := by ext; exact inv_paramNeTwo_eq hchar hr t.2.1
  right_inv P := Subtype.ext <| by
    rcases P.2 with ⟨t, ht, -, hpt⟩
    exact (paramNeTwo_inv_mem_and_eq hchar hr (hpt ▸ paramNeTwo_mem_circle ht)
      (hpt ▸ paramNeTwo_ne_north hchar hr ht)).2

private noncomputable def primeOddClassTwoEquiv {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    (M : F × F) {r : F} (hr : r ≠ 0) :
    Option {t : F // t ^ 2 + 1 ≠ 0 ∧ IsSquare (t ^ 2 + 1)} ≃ ↥(primeOddClassTwo M r) where
  toFun
    | some t => ⟨paramNeTwo M.1 M.2 r t.1, Or.inl ⟨t.1, t.2.1, t.2.2, rfl⟩⟩
    | none => ⟨(M.1, M.2 + r), Or.inr rfl⟩
  invFun P := @dite _ ((P : F × F) = (M.1, M.2 + r)) (Classical.propDecidable _) (fun _ ↦ none)
    fun hne ↦ some ⟨(P.1.1 - M.1) / (r - (P.1.2 - M.2)), by
      have hinv := paramNeTwo_inv_mem_and_eq hchar hr (primeOddClassTwo_subset_circle M r P.2) hne
      refine ⟨hinv.1, ?_⟩
      rcases P.2 with ⟨t, ht, hsq, hpt⟩ | heq
      · rwa [paramNeTwo_injOn hchar hr hinv.1 ht (hinv.2.trans hpt.symm)]
      · exact (hne heq).elim⟩
  left_inv
    | some t => by
      have hne := paramNeTwo_ne_north hchar hr (m₁ := M.1) (m₂ := M.2) t.2.1
      dsimp only; split_ifs with h
      · exact (hne h).elim
      · congr 1; ext; exact inv_paramNeTwo_eq hchar hr t.2.1
    | none => by dsimp only; split_ifs with h <;> [rfl; exact (h rfl).elim]
  right_inv P := Subtype.ext <| by
    dsimp only; split_ifs with h
    · exact h.symm
    · exact (paramNeTwo_inv_mem_and_eq hchar hr (primeOddClassTwo_subset_circle M r P.2) h).2

/-- Over a finite field of odd characteristic, `primeOddClassOne M r` has cardinality
`(Nat.card F - 1) / 2` if `-1` is a square and `(Nat.card F + 1) / 2` otherwise. -/
theorem natCard_primeOddClassOne {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2)
    (M : F × F) {r : F} (hr : r ≠ 0) :
    Nat.card (primeOddClassOne M r) =
      @ite ℕ (IsSquare (-1 : F)) (Classical.propDecidable _)
        ((Nat.card F - 1) / 2) ((Nat.card F + 1) / 2) := by
  classical
  have hcard : Nat.card (primeOddClassOne M r) =
      Nat.card {t : F // t ^ 2 + 1 ≠ 0 ∧ ¬ IsSquare (t ^ 2 + 1)} :=
    Nat.card_congr (primeOddClassOneEquiv hchar M hr).symm
  have haux := natCard_paramNeTwo_classes_aux hchar
  rw [hcard]; split_ifs with hsq; exacts [(haux.1 hsq).2, (haux.2 hsq).2]

/-- Over a finite field of odd characteristic, `primeOddClassTwo M r` has cardinality
`(Nat.card F - 1) / 2` if `-1` is a square and `(Nat.card F + 1) / 2` otherwise. -/
theorem natCard_primeOddClassTwo {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2)
    (M : F × F) {r : F} (hr : r ≠ 0) :
    Nat.card (primeOddClassTwo M r) =
      @ite ℕ (IsSquare (-1 : F)) (Classical.propDecidable _)
        ((Nat.card F - 1) / 2) ((Nat.card F + 1) / 2) := by
  classical
  have instFin : Fintype F := Fintype.ofFinite F
  have hcard : Nat.card (primeOddClassTwo M r) =
      Nat.card {t : F // t ^ 2 + 1 ≠ 0 ∧ IsSquare (t ^ 2 + 1)} + 1 := by
    rw [Nat.card_congr (primeOddClassTwoEquiv hchar M hr).symm, Nat.card_eq_fintype_card,
      Fintype.card_option, ← Nat.card_eq_fintype_card]
  have haux := natCard_paramNeTwo_classes_aux hchar
  rw [hcard]; split_ifs with hsq; exacts [(haux.1 hsq).1, (haux.2 hsq).1]

/-- Over a finite field of odd characteristic, `primeOddClassOne M r` is nonempty. -/
theorem primeOddClassOne_nonempty {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2)
    (M : F × F) {r : F} (hr : r ≠ 0) : (primeOddClassOne M r).Nonempty := by
  classical
  have instFin : Fintype F := Fintype.ofFinite F
  have h3 : 3 ≤ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    have := FiniteField.odd_card_of_char_ne_two hchar
    have := Fintype.one_lt_card (α := F); omega
  have hpos : 0 < Nat.card (primeOddClassOne M r) := by
    rw [natCard_primeOddClassOne hchar M hr]; split_ifs <;> omega
  have _ : Nonempty ↥(primeOddClassOne M r) := (Nat.card_pos_iff.mp hpos).1
  exact ⟨(Classical.arbitrary ↥(primeOddClassOne M r)).1,
    (Classical.arbitrary ↥(primeOddClassOne M r)).2⟩

end FiniteOddCounting

section FiniteOddMaximal

private lemma isSquare_mul_iff_of_finite {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSquare (a * b) ↔ (IsSquare a ↔ IsSquare b) := by
  let ua := Units.mk0 a ha; let ub := Units.mk0 b hb
  have huab : Units.mk0 (a * b) (mul_ne_zero ha hb) = ua * ub := Units.ext rfl
  have h1 : IsSquare a ↔ signHom hchar ua = 1 := by
    rw [signHom_eq_one_iff, units_isSquare_iff_coe]; rfl
  have h2 : IsSquare b ↔ signHom hchar ub = 1 := by
    rw [signHom_eq_one_iff, units_isSquare_iff_coe]; rfl
  have h3 : IsSquare (a * b) ↔ signHom hchar (ua * ub) = 1 := by
    rw [signHom_eq_one_iff, units_isSquare_iff_coe, ← huab]; rfl
  rw [h1, h2, h3, map_mul]
  rcases Int.units_eq_one_or (signHom hchar ua) with hu | hu <;>
    rcases Int.units_eq_one_or (signHom hchar ub) with hv | hv <;> simp [hu, hv]

private lemma primeOddClassTwo_eq_fiber {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    (M : F × F) {r : F} (hr : r ≠ 0) :
    primeOddClassTwo M r = circleCosetFiber hchar M hr 1 := by
  ext P
  rw [mem_primeOddClassTwo_iff, mem_circleCosetFiber_iff]
  constructor
  · rintro (⟨t, ht, hsq, rfl⟩ | rfl)
    · refine ⟨paramNeTwo_mem_circle ht, ?_⟩
      rwa [circleCosetMap_paramNeTwo, QuotientGroup.eq_one_iff, Subgroup.mem_square,
        units_isSquare_iff_coe, Units.val_mk0]
    · exact ⟨add_radius_snd_mem_circle M r, circleCosetMap_north hchar M hr⟩
  · rintro ⟨hP, hmap⟩
    rw [circle_eq_image_union_of_char_ne_two hchar hr] at hP
    rcases hP with ⟨t, ht, rfl⟩ | rfl
    · rw [Set.mem_ofPred_eq] at ht
      rw [circleCosetMap_paramNeTwo hchar M hr ht, QuotientGroup.eq_one_iff, Subgroup.mem_square,
        units_isSquare_iff_coe, Units.val_mk0] at hmap
      exact Or.inl ⟨t, ht, hmap, rfl⟩
    · exact Or.inr rfl

private lemma primeOddClassOne_eq_fiber {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) (M : F × F) {r : F} (hr : r ≠ 0) :
    ∃ c : Fˣ ⧸ Subgroup.square Fˣ,
      c ≠ 1 ∧ primeOddClassOne M r = circleCosetFiber hchar M hr c := by
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
  have ha0 : a ≠ 0 := by rintro rfl; exact ha IsSquare.zero
  let c : Fˣ ⧸ Subgroup.square Fˣ := QuotientGroup.mk (Units.mk0 a ha0)
  have hc1 : c ≠ 1 := by
    rw [Ne, QuotientGroup.eq_one_iff, Subgroup.mem_square, units_isSquare_iff_coe, Units.val_mk0]
    exact ha
  refine ⟨c, hc1, ?_⟩
  ext P
  rw [mem_primeOddClassOne_iff, mem_circleCosetFiber_iff]
  constructor
  · rintro ⟨t, ht, hnsq, rfl⟩
    refine ⟨paramNeTwo_mem_circle ht, ?_⟩
    rw [circleCosetMap_paramNeTwo hchar M hr ht, ← isSquare_units_mul_iff_eq_mk, Units.val_mk0,
      Units.val_mk0, isSquare_mul_iff_of_finite hchar ht ha0]
    exact iff_of_false hnsq ha
  · rintro ⟨hP, hmap⟩
    rw [circle_eq_image_union_of_char_ne_two hchar hr] at hP
    rcases hP with ⟨t, ht, rfl⟩ | rfl
    · rw [Set.mem_ofPred_eq] at ht
      rw [circleCosetMap_paramNeTwo hchar M hr ht] at hmap
      have hmul : IsSquare ((t ^ 2 + 1) * a) := by
        simpa using (isSquare_units_mul_iff_eq_mk (Units.mk0 _ ht) (Units.mk0 a ha0)).mpr hmap
      rw [isSquare_mul_iff_of_finite hchar ht ha0] at hmul
      exact ⟨t, ht, fun hsq ↦ ha (hmul.mp hsq), rfl⟩
    · rw [circleCosetMap_north] at hmap; exact (hc1 hmap.symm).elim

/-- Over a finite prime field of odd characteristic, `primeOddClassOne M r` is an e-maximal
circular point set on `circle M r`. -/
theorem isEMaximalCircularPointSet_primeOddClassOne {F : Type*} [Field F] [Finite F]
    (hprime : IsPrimeField F) (hchar : ringChar F ≠ 2) (M : F × F) {r : F} (hr : r ≠ 0) :
    IsEMaximalCircularPointSet M r (primeOddClassOne M r) := by
  obtain ⟨c, -, hceq⟩ := primeOddClassOne_eq_fiber hchar M hr
  obtain ⟨P, hP⟩ := primeOddClassOne_nonempty hchar M hr
  have hcP : P ∈ circleCosetFiber hchar M hr c := hceq ▸ hP
  rw [hceq]
  exact (isEMaximalCircularPointSet_iff_exists_circleCosetFiber hprime hchar M hr _).mpr
    ⟨c, ⟨⟨P, hcP.1⟩, hcP.2⟩, rfl⟩

/-- Over a finite prime field of odd characteristic, `primeOddClassTwo M r` is an e-maximal
circular point set on `circle M r`. -/
theorem isEMaximalCircularPointSet_primeOddClassTwo {F : Type*} [Field F]
    (hprime : IsPrimeField F) (hchar : ringChar F ≠ 2) (M : F × F) {r : F} (hr : r ≠ 0) :
    IsEMaximalCircularPointSet M r (primeOddClassTwo M r) := by
  rw [primeOddClassTwo_eq_fiber hchar M hr]
  exact (isEMaximalCircularPointSet_iff_exists_circleCosetFiber hprime hchar M hr _).mpr
    ⟨1, ⟨⟨(M.1, M.2 + r), add_radius_snd_mem_circle M r⟩, circleCosetMap_north hchar M hr⟩, rfl⟩

/-- Over a finite prime field of odd characteristic, the only e-maximal circular point sets on
`circle M r` are `primeOddClassOne M r` and `primeOddClassTwo M r`. -/
theorem isEMaximalCircularPointSet_iff_eq_primeOddClass_of_finite {F : Type*} [Field F] [Finite F]
    (hprime : IsPrimeField F) (hchar : ringChar F ≠ 2) (M : F × F) {r : F} (hr : r ≠ 0)
    (S : Set (F × F)) :
    IsEMaximalCircularPointSet M r S ↔ S = primeOddClassOne M r ∨ S = primeOddClassTwo M r := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · obtain ⟨P, hPS⟩ := hS.nonempty
    have hPc := hS.1.2 hPS
    rw [← primeOddClassOne_union_primeOddClassTwo hchar M hr] at hPc
    rcases hPc with h1 | h2
    · left; by_contra hne
      exact Set.disjoint_left.mp (isEMaximalCircularPointSet_pairwiseDisjoint_of_isPrimeField
        hprime M hr hS (isEMaximalCircularPointSet_primeOddClassOne hprime hchar M hr) hne) hPS h1
    · right; by_contra hne
      exact Set.disjoint_left.mp (isEMaximalCircularPointSet_pairwiseDisjoint_of_isPrimeField
        hprime M hr hS (isEMaximalCircularPointSet_primeOddClassTwo hprime hchar M hr) hne) hPS h2
  · rintro (rfl | rfl)
    exacts [isEMaximalCircularPointSet_primeOddClassOne hprime hchar M hr,
      isEMaximalCircularPointSet_primeOddClassTwo hprime hchar M hr]

/-- Over a finite prime field of odd characteristic, `primeOddClassOne M r` is c-maximal. -/
theorem isCMaximalCircularPointSet_primeOddClassOne {F : Type*} [Field F] [Finite F]
    (hprime : IsPrimeField F) (hchar : ringChar F ≠ 2) (M : F × F) {r : F} (hr : r ≠ 0) :
    IsCMaximalCircularPointSet M r (primeOddClassOne M r) :=
  ⟨isEMaximalCircularPointSet_primeOddClassOne hprime hchar M hr, fun _ hT ↦
    le_of_eq (cardinal_eq_of_isEMaximal_of_isPrimeField hprime M hr hT
      (isEMaximalCircularPointSet_primeOddClassOne hprime hchar M hr))⟩

/-- Over a finite prime field of odd characteristic, `primeOddClassTwo M r` is c-maximal. -/
theorem isCMaximalCircularPointSet_primeOddClassTwo {F : Type*} [Field F]
    (hprime : IsPrimeField F) (hchar : ringChar F ≠ 2) (M : F × F) {r : F} (hr : r ≠ 0) :
    IsCMaximalCircularPointSet M r (primeOddClassTwo M r) :=
  ⟨isEMaximalCircularPointSet_primeOddClassTwo hprime hchar M hr, fun _ hT ↦
    le_of_eq (cardinal_eq_of_isEMaximal_of_isPrimeField hprime M hr hT
      (isEMaximalCircularPointSet_primeOddClassTwo hprime hchar M hr))⟩

end FiniteOddMaximal

end FinitePrimeFields

/-! ### 4. Concrete Example over `ZMod 13` -/

section ZModThirteenExamples

local instance instFactPrimeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The squares in `ZMod 13` are precisely `0, 1, 3, 4, 9, 10, 12`. -/
theorem isSquare_zmod_thirteen_iff (x : ZMod 13) :
    IsSquare x ↔ x ∈ ({0, 1, 3, 4, 9, 10, 12} : Set (ZMod 13)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, ?_⟩
  · subst hy; fin_cases y <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨4, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
      ⟨6, by decide⟩, ⟨5, by decide⟩]

/-- The prime-field squares in `ZMod 13` are precisely `0, 1, 3, 4, 9, 10, 12`. -/
theorem isPrimeSquare_zmod_thirteen_iff (x : ZMod 13) :
    IsPrimeSquare x ↔ x ∈ ({0, 1, 3, 4, 9, 10, 12} : Set (ZMod 13)) := by
  rw [isPrimeSquare_zmod_iff, isSquare_zmod_thirteen_iff]

/-- Over `ZMod 13`, the circle `C((7, 11), 6)` has cardinality `12`. -/
theorem natCard_circle_zmod_thirteen : Nat.card (circle (7, 11) (6 : ZMod 13)) = 12 := by
  have hchar : ringChar (ZMod 13) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  rw [natCard_circle_of_char_ne_two_of_isSquare_neg_one hchar (7, 11) (by decide) ⟨5, by decide⟩,
    Nat.card_zmod]

/-- Exact enumeration of the `12`-point circle `C((7, 11), 6)` over `ZMod 13`. -/
theorem circle_zmod_thirteen_eq :
    circle (7, 11) (6 : ZMod 13) =
      {(7, 5), (0, 11), (4, 12), (8, 8), (6, 1), (10, 10),
       (4, 10), (8, 1), (6, 8), (10, 12), (1, 11), (7, 4)} := by
  let s : Finset (ZMod 13 × ZMod 13) :=
    {(7, 5), (0, 11), (4, 12), (8, 8), (6, 1), (10, 10),
     (4, 10), (8, 1), (6, 8), (10, 12), (1, 11), (7, 4)}
  have hs_sub : (s : Set (ZMod 13 × ZMod 13)) ⊆ circle (7, 11) (6 : ZMod 13) := by
    intro P hP
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, s] at hP
    rw [mem_circle_iff]
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have heq : (s : Set (ZMod 13 × ZMod 13)) = circle (7, 11) (6 : ZMod 13) := by
    apply Set.eq_of_subset_of_ncard_le hs_sub
    rw [Set.ncard_coe_finset, (by decide : s.card = 12), ← Nat.card_coe_set_eq,
      natCard_circle_zmod_thirteen]
  rw [← heq]; simp [s]

/-- Over `ZMod 13`, every e-maximal circular point set on `C((7, 11), 6)` has cardinality `6`. -/
theorem natCard_eMaximal_zmod_thirteen {S : Set (ZMod 13 × ZMod 13)}
    (hS : IsEMaximalCircularPointSet (7, 11) (6 : ZMod 13) S) : Nat.card S = 6 := by
  have hchar : ringChar (ZMod 13) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hr : (6 : ZMod 13) ≠ 0 := by decide
  have hsq : IsSquare (-1 : ZMod 13) := ⟨5, by decide⟩
  rw [isEMaximalCircularPointSet_iff_eq_primeOddClass_of_finite (isPrimeField_zmod 13) hchar
    (7, 11) hr S] at hS
  rcases hS with rfl | rfl
  · rw [natCard_primeOddClassOne hchar (7, 11) hr, Nat.card_zmod]; simp [hsq]
  · rw [natCard_primeOddClassTwo hchar (7, 11) hr, Nat.card_zmod]; simp [hsq]

/-- Over `ZMod 13`, every c-maximal circular point set on `C((7, 11), 6)` has cardinality `6`. -/
theorem natCard_cMaximal_zmod_thirteen {S : Set (ZMod 13 × ZMod 13)}
    (hS : IsCMaximalCircularPointSet (7, 11) (6 : ZMod 13) S) : Nat.card S = 6 :=
  natCard_eMaximal_zmod_thirteen hS.1

end ZModThirteenExamples

end

/-! ### 5. Cosets of `ℚˣ` and Infinite Prime Fields -/

public section

section RatAndInfinitePrimeFields

private lemma rat_abs_eq_num_natAbs_div_den (x : ℚ) :
    |x| = (x.num.natAbs : ℚ) / x.den := by
  conv_lhs => rw [← Rat.num_div_den x]
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg x.den : (0 : ℚ) ≤ x.den), ← Int.cast_abs,
    Int.abs_eq_natAbs, Int.cast_natCast]

/-- Every nonzero rational `q : ℚˣ` decomposes as `± u ^ 2 * ∏ p ∈ S, p` for some finite set
`S` of primes and `u : ℚˣ`. -/
theorem rat_eq_sign_mul_sq_mul_prod_primeFactors (q : ℚˣ) :
    ∃ (k : Fin 2) (S : Finset ℕ) (_ : ∀ p ∈ S, Nat.Prime p) (u : ℚˣ),
      (q : ℚ) = (if k = 0 then 1 else -1) * (u : ℚ) ^ 2 * ∏ p ∈ S, (p : ℚ) := by
  have ha : 0 < (q : ℚ).num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr q.ne_zero)
  have hb : 0 < (q : ℚ).den := Rat.den_pos (q : ℚ)
  obtain ⟨d, c, -, hc_pos, hcd, hd_sq⟩ := Nat.sq_mul_squarefree_of_pos (Nat.mul_pos ha hb)
  let u : ℚˣ := Units.mk0 ((c : ℚ) / (q : ℚ).den)
    (div_ne_zero (Nat.cast_ne_zero.mpr hc_pos.ne') (Nat.cast_ne_zero.mpr hb.ne'))
  refine ⟨if 0 < (q : ℚ) then 0 else 1, d.primeFactors,
    fun _ hp ↦ Nat.prime_of_mem_primeFactors hp, u, ?_⟩
  have hprod : ∏ p ∈ d.primeFactors, (p : ℚ) = d := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd_sq]
  have habs : |(q : ℚ)| = (u : ℚ) ^ 2 * (d : ℚ) := by
    rw [rat_abs_eq_num_natAbs_div_den, Units.val_mk0, div_pow, div_mul_eq_mul_div,
      show (c : ℚ) ^ 2 * d = (((q : ℚ).num.natAbs * (q : ℚ).den : ℕ) : ℚ) from by
        exact_mod_cast hcd]
    push_cast; have hb0 : ((q : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'; field_simp
  rw [hprod]
  by_cases hpos : 0 < (q : ℚ)
  · simp [hpos, ← habs, abs_of_pos hpos]
  · simp only [hpos, ite_false, show ((1 : Fin 2) = 0) ↔ False by decide, neg_mul, one_mul]
    rw [← habs, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) q.ne_zero)]; ring

private def ratOddPrimes (q : ℚˣ) : {S : Finset ℕ // ∀ p ∈ S, Nat.Prime p} :=
  ⟨((q : ℚ).num.natAbs * (q : ℚ).den).primeFactors.filter
      (fun p ↦ Odd (((q : ℚ).num.natAbs * (q : ℚ).den).factorization p)),
    fun _ hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1⟩

private lemma mem_ratOddPrimes_iff (q : ℚˣ) (p : ℕ) :
    p ∈ (ratOddPrimes q).1 ↔ Odd (((q : ℚ).num.natAbs * (q : ℚ).den).factorization p) := by
  simp only [ratOddPrimes, Finset.mem_filter, and_iff_right_iff_imp]
  intro hodd; rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  intro h0; rw [h0] at hodd; exact Nat.not_odd_zero hodd

private noncomputable def ratBackUnit (x : Fin 2 × {S : Finset ℕ // ∀ p ∈ S, Nat.Prime p}) :
    ℚˣ :=
  (if x.1 = 0 then (1 : ℚˣ) else -1) *
    Units.mk0 (∏ p ∈ x.2.1, (p : ℚ))
      (Finset.prod_ne_zero_iff.mpr fun p hp ↦ Nat.cast_ne_zero.mpr (x.2.2 p hp).ne_zero)

private lemma factorization_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q) (p : ℕ) :
    (∏ q ∈ S, q).factorization p = if p ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod (fun q hq ↦ (hS q hq).ne_zero), Finset.sum_apply']
  have h1 : ∀ q ∈ S, q.factorization p = if q = p then 1 else 0 :=
    fun q hq ↦ by rw [(hS q hq).factorization, Finsupp.single_apply]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']

private lemma ratUnitInvariant_well_defined {q₁ q₂ : ℚˣ}
    (h : (QuotientGroup.leftRel (Subgroup.square ℚˣ)) q₁ q₂) :
    (if 0 < (q₁ : ℚ) then (0 : Fin 2) else 1, ratOddPrimes q₁) =
      (if 0 < (q₂ : ℚ) then (0 : Fin 2) else 1, ratOddPrimes q₂) := by
  rw [QuotientGroup.leftRel_apply, Subgroup.mem_square] at h
  rcases h with ⟨u, hu⟩
  have hq2 : q₂ = q₁ * u ^ 2 := by
    calc q₂ = q₁ * (q₁⁻¹ * q₂) := (mul_inv_cancel_left q₁ q₂).symm
      _ = q₁ * u ^ 2 := by rw [hu, sq]
  have hq2_val : (q₂ : ℚ) = (q₁ : ℚ) * (u : ℚ) ^ 2 := by push_cast [hq2]; rfl
  have hpos : 0 < (q₁ : ℚ) ↔ 0 < (q₂ : ℚ) := by
    rw [hq2_val]; exact (mul_pos_iff_of_pos_right (sq_pos_of_ne_zero u.ne_zero)).symm
  refine Prod.ext (by simp [hpos]) (Subtype.ext (Finset.ext fun p ↦ ?_))
  rw [mem_ratOddPrimes_iff, mem_ratOddPrimes_iff]
  have ha₁ : (q₁ : ℚ).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr q₁.ne_zero)
  have hb₁ : (q₁ : ℚ).den ≠ 0 := (Rat.den_pos (q₁ : ℚ)).ne'
  have ha₂ : (q₂ : ℚ).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr q₂.ne_zero)
  have hb₂ : (q₂ : ℚ).den ≠ 0 := (Rat.den_pos (q₂ : ℚ)).ne'
  have hru : (u : ℚ).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr u.ne_zero)
  have hsu : (u : ℚ).den ≠ 0 := (Rat.den_pos (u : ℚ)).ne'
  have habs : |(q₂ : ℚ)| = |(q₁ : ℚ)| * |(u : ℚ)| ^ 2 := by rw [hq2_val, abs_mul, abs_pow]
  rw [rat_abs_eq_num_natAbs_div_den, rat_abs_eq_num_natAbs_div_den,
    rat_abs_eq_num_natAbs_div_den] at habs
  have hnat : (q₂ : ℚ).num.natAbs * (q₁ : ℚ).den * (u : ℚ).den ^ 2 =
      (q₁ : ℚ).num.natAbs * (q₂ : ℚ).den * (u : ℚ).num.natAbs ^ 2 := by
    have hb1q : ((q₁ : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁
    have hb2q : ((q₂ : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂
    have hsuq : ((u : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hsu
    exact_mod_cast (by field_simp at habs; linear_combination habs :
      ((q₂ : ℚ).num.natAbs : ℚ) * (q₁ : ℚ).den * (u : ℚ).den ^ 2 =
        ((q₁ : ℚ).num.natAbs : ℚ) * (q₂ : ℚ).den * (u : ℚ).num.natAbs ^ 2)
  have hfac := congrArg (fun n ↦ n.factorization p) hnat
  rw [Nat.factorization_mul (mul_ne_zero ha₂ hb₁) (pow_ne_zero 2 hsu),
    Nat.factorization_mul ha₂ hb₁, Nat.factorization_pow,
    Nat.factorization_mul (mul_ne_zero ha₁ hb₂) (pow_ne_zero 2 hru),
    Nat.factorization_mul ha₁ hb₂, Nat.factorization_pow] at hfac
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfac
  rw [Nat.factorization_mul ha₁ hb₁, Nat.factorization_mul ha₂ hb₂]
  simp only [Finsupp.coe_add, Pi.add_apply, Nat.odd_iff]; omega

/-- Explicit classification of the cosets `ℚˣ ⧸ Subgroup.square ℚˣ` by sign (`Fin 2`) and
finite set of primes appearing to an odd exponent. -/
noncomputable def ratUnitsCosetEquiv :
    (ℚˣ ⧸ Subgroup.square ℚˣ) ≃ (Fin 2 × {S : Finset ℕ // ∀ p ∈ S, Nat.Prime p}) where
  toFun := Quotient.lift
    (fun q : ℚˣ ↦ (if 0 < (q : ℚ) then 0 else 1, ratOddPrimes q))
    (fun _ _ h ↦ ratUnitInvariant_well_defined h)
  invFun x := QuotientGroup.mk (ratBackUnit x)
  left_inv c := Quotient.inductionOn c fun q ↦ by
    change QuotientGroup.mk (ratBackUnit (if 0 < (q : ℚ) then 0 else 1, ratOddPrimes q)) =
      QuotientGroup.mk q
    rw [eq_comm, QuotientGroup.eq, Subgroup.mem_square, units_isSquare_iff_coe]
    suffices hprod : IsSquare ((q : ℚ) *
        (ratBackUnit (if 0 < (q : ℚ) then 0 else 1, ratOddPrimes q) : ℚ)) by
      have heq : ((q⁻¹ * ratBackUnit (if 0 < (q : ℚ) then 0 else 1, ratOddPrimes q) : ℚˣ) : ℚ) =
          ((q : ℚ)⁻¹) ^ 2 * ((q : ℚ) *
            (ratBackUnit (if 0 < (q : ℚ) then 0 else 1, ratOddPrimes q) : ℚ)) := by
        push_cast; have hq0 : (q : ℚ) ≠ 0 := q.ne_zero; field_simp
      rw [heq]; exact IsSquare.mul ⟨(q : ℚ)⁻¹, by ring⟩ hprod
    have hsign : (q : ℚ) * (if (if 0 < (q : ℚ) then (0 : Fin 2) else 1) = 0 then (1 : ℚ) else -1) =
        |(q : ℚ)| := by
      by_cases hpos : 0 < (q : ℚ)
      · simp [hpos, abs_of_pos hpos]
      · simp [hpos, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) q.ne_zero)]
    have hprod_eq : (q : ℚ) *
        (ratBackUnit (if 0 < (q : ℚ) then 0 else 1, ratOddPrimes q) : ℚ) =
        (((q : ℚ).num.natAbs * (q : ℚ).den * ∏ p ∈ (ratOddPrimes q).1, p : ℕ) : ℚ) /
          ((q : ℚ).den : ℚ) ^ 2 := by
      simp only [ratBackUnit, Units.val_mul, Units.val_mk0]; rw [← mul_assoc]
      have h1 : ((if (if 0 < (q : ℚ) then (0 : Fin 2) else 1) = 0 then (1 : ℚˣ) else -1 : ℚˣ) : ℚ) =
          (if (if 0 < (q : ℚ) then (0 : Fin 2) else 1) = 0 then (1 : ℚ) else -1) := by
        split_ifs <;> simp
      rw [h1, hsign, rat_abs_eq_num_natAbs_div_den]; push_cast
      have hb0 : ((q : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos (q : ℚ)).ne'
      field_simp
    rw [hprod_eq]
    have hnat_sq : IsSquare ((q : ℚ).num.natAbs * (q : ℚ).den *
        ∏ p ∈ (ratOddPrimes q).1, p) := by
      rw [Nat.isSquare_iff_even_factorization]; intro p _
      have ha0 : (q : ℚ).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr q.ne_zero)
      have hb0 : (q : ℚ).den ≠ 0 := (Rat.den_pos (q : ℚ)).ne'
      have hprod0 : ∏ r ∈ (ratOddPrimes q).1, r ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r hr ↦ ((ratOddPrimes q).2 r hr).ne_zero
      rw [Nat.factorization_mul (mul_ne_zero ha0 hb0) hprod0, Finsupp.coe_add, Pi.add_apply,
        factorization_prod_primes (ratOddPrimes q).2 p]
      simp only [mem_ratOddPrimes_iff]
      split_ifs with hodd
      · exact hodd.add_one
      · simpa using Nat.not_odd_iff_even.mp hodd
    rcases hnat_sq with ⟨k, hk⟩
    refine ⟨(k : ℚ) / (q : ℚ).den, ?_⟩
    rw [show (k : ℚ) / (q : ℚ).den * ((k : ℚ) / (q : ℚ).den) = ((k * k : ℕ) : ℚ) /
      ((q : ℚ).den : ℚ) ^ 2 by push_cast; ring, hk]
  right_inv x := by
    rcases x with ⟨s, ⟨S, hS⟩⟩
    change (if 0 < (ratBackUnit (s, ⟨S, hS⟩) : ℚ) then 0 else 1,
      ratOddPrimes (ratBackUnit (s, ⟨S, hS⟩))) = (s, ⟨S, hS⟩)
    let m : ℕ := ∏ p ∈ S, p
    have hm_pos : 0 < m := Finset.prod_pos fun p hp ↦ (hS p hp).pos
    have hm_val : (ratBackUnit (s, ⟨S, hS⟩) : ℚ) = if s = 0 then (m : ℚ) else -(m : ℚ) := by
      simp only [ratBackUnit, Units.val_mul, Units.val_mk0]; split_ifs <;> simp [m]
    have hs_eq : (if 0 < (ratBackUnit (s, ⟨S, hS⟩) : ℚ) then (0 : Fin 2) else 1) = s := by
      rw [hm_val]; by_cases hs0 : s = 0
      · subst hs0; simp [hm_pos]
      · have hs1 : s = 1 := by omega
        subst hs1; simp
    refine Prod.ext hs_eq (Subtype.ext (Finset.ext fun p ↦ ?_))
    rw [mem_ratOddPrimes_iff]
    have hnum : (ratBackUnit (s, ⟨S, hS⟩) : ℚ).num.natAbs = m := by
      rw [hm_val]; split_ifs <;> simp [Rat.num_natCast]
    have hden : (ratBackUnit (s, ⟨S, hS⟩) : ℚ).den = 1 := by
      rw [hm_val]; split_ifs <;> simp [Rat.den_natCast]
    rw [hnum, hden, mul_one, factorization_prod_primes hS p]; split_ifs with hp <;> simp [hp]

theorem ratUnitsCosetEquiv_apply_mk (q : ℚˣ) :
    (ratUnitsCosetEquiv (QuotientGroup.mk q)).1 = (if 0 < (q : ℚ) then 0 else 1) ∧
      ∀ p : ℕ, p ∈ (ratUnitsCosetEquiv (QuotientGroup.mk q)).2.1 ↔
        Odd (((q : ℚ).num.natAbs * (q : ℚ).den).factorization p) :=
  ⟨by change (if 0 < (q : ℚ) then (0 : Fin 2) else 1) = _; rfl,
   fun p ↦ by change p ∈ (ratOddPrimes q).1 ↔ _; exact mem_ratOddPrimes_iff q p⟩

theorem ratUnitsCosetEquiv_symm_apply (k : Fin 2)
    (S : {S : Finset ℕ // ∀ p ∈ S, Nat.Prime p}) :
    ratUnitsCosetEquiv.symm (k, S) =
      QuotientGroup.mk ((if k = 0 then (1 : ℚˣ) else -1) *
        Units.mk0 (∏ p ∈ S.1, (p : ℚ))
          (Finset.prod_ne_zero_iff.mpr fun p hp ↦
            Nat.cast_ne_zero.mpr (S.2 p hp).ne_zero)) := by
  change QuotientGroup.mk (ratBackUnit (k, S)) = _; rfl

/-- `[ℚˣ : Subgroup.square ℚˣ] = ℵ₀`. -/
theorem cardinal_rat_units_quotient_square :
    Cardinal.mk (ℚˣ ⧸ Subgroup.square ℚˣ) = Cardinal.aleph0 := by
  rw [Cardinal.mk_congr ratUnitsCosetEquiv]
  have _ : Infinite {S : Finset ℕ // ∀ p ∈ S, Nat.Prime p} := by
    have hinj : Function.Injective (fun p : {p : ℕ // Nat.Prime p} ↦
        (⟨{p.1}, by simpa using p.2⟩ : {S : Finset ℕ // ∀ q ∈ S, Nat.Prime q})) :=
      fun p₁ p₂ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
    have _ : Infinite {p : ℕ // Nat.Prime p} := Nat.infinite_setOfPred_prime.to_subtype
    exact Infinite.of_injective _ hinj
  exact Cardinal.mk_eq_aleph0 _

private lemma ringChar_rat_ne_two : ringChar ℚ ≠ 2 := by rw [ringChar.eq_zero]; decide

/-- Over `ℚ`, every e-maximal circular point set on `circle M r` (`r ≠ 0`) has cardinality `ℵ₀`. -/
theorem cardinal_eMaximal_rat_eq_aleph0 (M : ℚ × ℚ) {r : ℚ} (hr : r ≠ 0)
    {S : Set (ℚ × ℚ)} (hS : IsEMaximalCircularPointSet M r S) :
    Cardinal.mk S = Cardinal.aleph0 := by
  let S₀ := circleCosetFiber ringChar_rat_ne_two M hr 1
  have hS₀ : IsEMaximalCircularPointSet M r S₀ :=
    (isEMaximalCircularPointSet_iff_exists_circleCosetFiber isPrimeField_rat
      ringChar_rat_ne_two M hr _).mpr
      ⟨1, ⟨⟨(M.1, M.2 + r), add_radius_snd_mem_circle M r⟩,
        circleCosetMap_north ringChar_rat_ne_two M hr⟩, rfl⟩
  rw [cardinal_eq_of_isEMaximal_of_isPrimeField isPrimeField_rat M hr hS hS₀]
  have _ : Countable ↥S₀ := Function.Injective.countable Subtype.val_injective
  let f : ℕ → ℚ := fun n ↦ ((n + 1 : ℚ) - (n + 1 : ℚ)⁻¹) / 2
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have hm : (0 : ℚ) < m + 1 := by positivity
    have hn : (0 : ℚ) < n + 1 := by positivity
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : (m + 1 : ℚ) < n + 1 := by exact_mod_cast Nat.succ_lt_succ hlt
      have h2 : (n + 1 : ℚ)⁻¹ < (m + 1 : ℚ)⁻¹ := (inv_lt_inv₀ hn hm).mpr h1
      exact (show f m < f n by dsimp [f]; linarith).ne hmn
    · have h1 : (n + 1 : ℚ) < m + 1 := by exact_mod_cast Nat.succ_lt_succ hlt
      have h2 : (m + 1 : ℚ)⁻¹ < (n + 1 : ℚ)⁻¹ := (inv_lt_inv₀ hm hn).mpr h1
      exact (show f n < f m by dsimp [f]; linarith).ne hmn.symm
  have hft : ∀ n : ℕ, (f n) ^ 2 + 1 ≠ 0 := fun n ↦ by positivity
  let g : ℕ → ↥S₀ := fun n ↦ ⟨paramNeTwo M.1 M.2 r (f n), by
    refine ⟨paramNeTwo_mem_circle (hft n), ?_⟩
    rw [circleCosetMap_paramNeTwo ringChar_rat_ne_two M hr (hft n), QuotientGroup.eq_one_iff,
      Subgroup.mem_square, units_isSquare_iff_coe, Units.val_mk0]
    refine ⟨((n + 1 : ℚ) + (n + 1 : ℚ)⁻¹) / 2, ?_⟩
    have hn0 : (n + 1 : ℚ) ≠ 0 := by positivity
    dsimp [f]; field_simp; ring⟩
  have _ : Infinite ↥S₀ := Infinite.of_injective g fun m n hmn ↦
    hf_inj (paramNeTwo_injOn ringChar_rat_ne_two hr (hft m) (hft n) (congrArg Subtype.val hmn))
  exact Cardinal.mk_eq_aleph0 _

private lemma isSquare_of_isSquare_mul_coprime {a b : ℕ} (hab : Nat.Coprime a b)
    (hsq : IsSquare (a * b)) : IsSquare a := by
  by_cases ha : a = 0
  · subst ha; exact IsSquare.zero
  by_cases hb : b = 0
  · subst hb; rw [Nat.coprime_zero_right] at hab; subst hab; exact IsSquare.one
  rw [Nat.isSquare_iff_even_factorization] at hsq ⊢
  intro p hp
  have hp_even := hsq p hp
  rw [Nat.factorization_mul ha hb, Finsupp.coe_add, Pi.add_apply] at hp_even
  by_cases hpa : p ∣ a
  · have hpb : ¬ p ∣ b := fun hpb ↦ hp.not_dvd_one (hab ▸ Nat.dvd_gcd hpa hpb)
    rwa [Nat.factorization_eq_zero_of_not_dvd hpb, add_zero] at hp_even
  · rw [Nat.factorization_eq_zero_of_not_dvd hpa]; exact ⟨0, rfl⟩

private lemma infinite_range_circleCosetMap_rat (M : ℚ × ℚ) {r : ℚ} (hr : r ≠ 0) :
    Set.Infinite (Set.range (circleCosetMap ringChar_rat_ne_two M hr)) := by
  rw [← Set.not_finite]
  intro hfin
  let C : Finset (ℚˣ ⧸ Subgroup.square ℚˣ) := hfin.toFinset
  let rep : (ℚˣ ⧸ Subgroup.square ℚˣ) → ℕ := fun c ↦ ∏ p ∈ (ratUnitsCosetEquiv c).2.1, p
  let P : ℕ := ∏ c ∈ C, rep c
  have hP_pos : 1 ≤ P := Finset.prod_pos fun c _ ↦
    Finset.prod_pos fun p hp ↦ ((ratUnitsCosetEquiv c).2.2 p hp).pos
  have hPt : (P : ℚ) ^ 2 + 1 ≠ 0 := by positivity
  let c₀ : ℚˣ ⧸ Subgroup.square ℚˣ := QuotientGroup.mk (Units.mk0 ((P : ℚ) ^ 2 + 1) hPt)
  have hc₀_C : c₀ ∈ C := hfin.mem_toFinset.mpr
    ⟨⟨paramNeTwo M.1 M.2 r (P : ℚ), paramNeTwo_mem_circle hPt⟩,
      circleCosetMap_paramNeTwo ringChar_rat_ne_two M hr hPt⟩
  have hc₀_eq : c₀ = QuotientGroup.mk (ratBackUnit (ratUnitsCosetEquiv c₀)) := by
    have h1 := (ratUnitsCosetEquiv.symm_apply_apply c₀).symm
    change c₀ = ratUnitsCosetEquiv.symm (ratUnitsCosetEquiv c₀) at h1; exact h1
  have hsign_zero : (ratUnitsCosetEquiv c₀).1 = 0 := by
    by_contra hne0
    have h1 : (ratUnitsCosetEquiv c₀).1 = 1 := by omega
    dsimp only [c₀] at hc₀_eq
    rw [QuotientGroup.eq, Subgroup.mem_square, units_isSquare_iff_coe] at hc₀_eq
    rcases hc₀_eq with ⟨w, hw⟩
    have hpos : 0 < ((Units.mk0 ((P : ℚ) ^ 2 + 1) hPt : ℚˣ) : ℚ)⁻¹ := by
      simp only [Units.val_mk0]; positivity
    have hneg : (ratBackUnit (ratUnitsCosetEquiv c₀) : ℚ) < 0 := by
      simp only [ratBackUnit, h1, Units.val_mul, Units.val_mk0]
      have h1u : ((if (1 : Fin 2) = 0 then (1 : ℚˣ) else -1 : ℚˣ) : ℚ) = -1 := by decide
      rw [h1u]
      have : (0 : ℚ) < ∏ p ∈ (ratUnitsCosetEquiv c₀).2.1, (p : ℚ) :=
        Finset.prod_pos fun p hp ↦ Nat.cast_pos.mpr ((ratUnitsCosetEquiv c₀).2.2 p hp).pos
      linarith
    have hlt : (((Units.mk0 ((P : ℚ) ^ 2 + 1) hPt)⁻¹ *
        ratBackUnit (ratUnitsCosetEquiv c₀) : ℚˣ) : ℚ) < 0 := by
      push_cast; exact mul_neg_of_pos_of_neg hpos hneg
    rw [hw] at hlt; exact not_lt.mpr (mul_self_nonneg (w : ℚ)) hlt
  have hmul_sq : IsSquare ((P ^ 2 + 1) * rep c₀) := by
    dsimp only [c₀] at hc₀_eq
    rw [QuotientGroup.eq, Subgroup.mem_square, units_isSquare_iff_coe] at hc₀_eq
    have hback : (ratBackUnit (ratUnitsCosetEquiv c₀) : ℚ) = (rep c₀ : ℚ) := by
      simp [ratBackUnit, hsign_zero, rep]
    have hprod_sq : IsSquare (((P : ℚ) ^ 2 + 1) * (rep c₀ : ℚ)) := by
      rcases hc₀_eq with ⟨w, hw⟩; refine ⟨((P : ℚ) ^ 2 + 1) * (w : ℚ), ?_⟩
      have hw' : (((P : ℚ) ^ 2 + 1)⁻¹ * (rep c₀ : ℚ)) = (w : ℚ) * (w : ℚ) := by
        rw [← hback]; simpa using hw
      have hw'' : (rep c₀ : ℚ) = ((P : ℚ) ^ 2 + 1) * ((w : ℚ) * (w : ℚ)) := by
        rw [← hw']; field_simp
      rw [hw'']; ring
    rw [← Rat.isSquare_natCast_iff]; exact_mod_cast hprod_sq
  have hcop_P : Nat.Coprime (P ^ 2 + 1) P := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right (dvd_pow (Nat.gcd_dvd_right _ _)
      (by decide))).mp (Nat.gcd_dvd_left _ _))
  rcases isSquare_of_isSquare_mul_coprime
    (hcop_P.coprime_dvd_right (Finset.dvd_prod_of_mem rep hc₀_C)) hmul_sq with ⟨k, hk⟩
  have hlt1 : P < k := by nlinarith
  have hlt2 : k < P + 1 := by nlinarith
  omega

/-- Over `ℚ`, there are `ℵ₀` distinct e-maximal circular point sets on `circle M r` (`r ≠ 0`). -/
theorem cardinal_eMaximal_set_rat_eq_aleph0 (M : ℚ × ℚ) {r : ℚ} (hr : r ≠ 0) :
    Cardinal.mk {S : Set (ℚ × ℚ) | IsEMaximalCircularPointSet M r S} = Cardinal.aleph0 := by
  let φ : ↥(Set.range (circleCosetMap ringChar_rat_ne_two M hr)) →
      {S : Set (ℚ × ℚ) | IsEMaximalCircularPointSet M r S} :=
    fun c ↦ ⟨circleCosetFiber ringChar_rat_ne_two M hr c.1,
      (isEMaximalCircularPointSet_iff_exists_circleCosetFiber isPrimeField_rat
        ringChar_rat_ne_two M hr _).mpr ⟨c.1, c.2, rfl⟩⟩
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun S ↦ ?_⟩
    · have hS : circleCosetFiber ringChar_rat_ne_two M hr c₁.1 =
          circleCosetFiber ringChar_rat_ne_two M hr c₂.1 := congrArg Subtype.val h
      rcases c₁.2 with ⟨P, hP⟩
      have hP' : P.1 ∈ circleCosetFiber ringChar_rat_ne_two M hr c₂.1 := hS ▸ ⟨P.2, hP⟩
      exact Subtype.ext (hP.symm.trans hP'.2)
    · obtain ⟨c, hc, hSc⟩ := (isEMaximalCircularPointSet_iff_exists_circleCosetFiber
        isPrimeField_rat ringChar_rat_ne_two M hr S.1).mp S.2
      exact ⟨⟨c, hc⟩, Subtype.ext hSc.symm⟩
  rw [← Cardinal.mk_congr (Equiv.ofBijective φ hφ_bij)]
  have _ : Countable (ℚˣ ⧸ Subgroup.square ℚˣ) :=
    Function.Injective.countable ratUnitsCosetEquiv.injective
  have _ : Countable ↥(Set.range (circleCosetMap ringChar_rat_ne_two M hr)) :=
    Function.Injective.countable Subtype.val_injective
  have _ : Infinite ↥(Set.range (circleCosetMap ringChar_rat_ne_two M hr)) :=
    (infinite_range_circleCosetMap_rat M hr).to_subtype
  exact Cardinal.mk_eq_aleph0 _

end RatAndInfinitePrimeFields

end

/-! ### 6. Main Theorem over Arbitrary Prime Fields -/

@[expose] public section

section MainPrimeFieldTheorem

private lemma isPrimeSquare_map_ringEquiv {K L : Type*} [Field K] [Field L] (e : K ≃+* L)
    (x : K) : IsPrimeSquare (e x) ↔ IsPrimeSquare x :=
  ⟨fun h ↦ by simpa using h.map_ringHom e.symm.toRingHom,
    fun h ↦ h.map_ringHom e.toRingHom⟩

private lemma prod_map_image_cancel {α β : Type*} (f : α → β) (g : β → α)
    (hgf : ∀ x, g (f x) = x) (S : Set (α × α)) :
    Prod.map g g '' (Prod.map f f '' S) = S := by
  ext p; constructor
  · rintro ⟨q, ⟨⟨a, b⟩, hab, rfl⟩, rfl⟩
    rw [Prod.map_apply, Prod.map_apply, hgf, hgf]; exact hab
  · intro hp; exact ⟨Prod.map f f p, ⟨p, hp, rfl⟩, by
      rw [Prod.map_apply, Prod.map_apply, hgf, hgf]⟩

private lemma isEMaximal_map_ringEquiv {K L : Type*} [Field K] [Field L] (e : K ≃+* L)
    (M : K × K) (r : K) (S : Set (K × K)) :
    IsEMaximalCircularPointSet (e M.1, e M.2) (e r) (Prod.map e e '' S) ↔
      IsEMaximalCircularPointSet M r S := by
  let f : K × K ≃ L × L := Equiv.prodCongr e.toEquiv e.toEquiv
  have hf : ∀ P : K × K, f P = (e P.1, e P.2) := fun _ ↦ rfl
  have himg : Prod.map (e : K → L) e '' S = f '' S := rfl
  have hcir : ∀ P : K × K, f P ∈ circle (e M.1, e M.2) (e r) ↔ P ∈ circle M r := fun P ↦ by
    rw [mem_circle_iff, mem_circle_iff, hf, ← map_sub, ← map_sub, ← map_pow, ← map_pow,
      ← map_add, ← map_pow, e.injective.eq_iff]
  have hdist : ∀ P Q : K × K, HasRationalSqDist (f P) (f Q) ↔ HasRationalSqDist P Q := fun P Q ↦ by
    rw [hasRationalSqDist_def, hasRationalSqDist_def, sqDist_apply, sqDist_apply, hf, hf,
      ← map_sub, ← map_sub, ← map_pow, ← map_pow, ← map_add, isPrimeSquare_map_ringEquiv]
  rw [himg, isEMaximalCircularPointSet_iff_forall_mem, isEMaximalCircularPointSet_iff_forall_mem,
    isCircularPointSet_def, isCircularPointSet_def]
  constructor
  · rintro ⟨⟨h1, h2⟩, hmax⟩
    refine ⟨⟨fun P hP Q hQ ↦ (hdist P Q).mp (h1 ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩),
      fun P hP ↦ (hcir P).mp (h2 ⟨P, hP, rfl⟩)⟩, fun P hP hPQ ↦ ?_⟩
    obtain ⟨Q, hQ, hPQ'⟩ := hmax (f P) ((hcir P).mpr hP) (by
      rintro _ ⟨Q, hQ, rfl⟩; exact (hdist P Q).mpr (hPQ Q hQ))
    rwa [← f.injective hPQ']
  · rintro ⟨⟨h1, h2⟩, hmax⟩
    refine ⟨⟨by rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩; exact (hdist P Q).mpr (h1 hP hQ),
      by rintro _ ⟨P, hP, rfl⟩; exact (hcir P).mpr (h2 hP)⟩, fun P hP hPQ ↦ ?_⟩
    have hmem : f.symm P ∈ S := hmax (f.symm P) ((hcir _).mp (by simpa using hP)) fun Q hQ ↦
      (hdist (f.symm P) Q).mp (by simpa using hPQ (f Q) ⟨Q, hQ, rfl⟩)
    exact ⟨f.symm P, hmem, f.apply_symm_apply P⟩

private noncomputable def unitsQuotientSquareRingEquiv {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) : (Kˣ ⧸ Subgroup.square Kˣ) ≃* (Lˣ ⧸ Subgroup.square Lˣ) :=
  let φ : Kˣ ≃* Lˣ := Units.mapEquiv e.toMulEquiv
  have hker : Subgroup.map φ.toMonoidHom (Subgroup.square Kˣ) = Subgroup.square Lˣ := by
    ext v; simp only [Subgroup.mem_map, Subgroup.mem_square, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, φ]
    refine ⟨by rintro ⟨u, ⟨w, rfl⟩, rfl⟩; exact ⟨φ w, map_mul _ _ _⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    exact ⟨φ.symm v, ⟨φ.symm w, by rw [← map_mul, ← hw]⟩, φ.apply_symm_apply v⟩
  QuotientGroup.congr (Subgroup.square Kˣ) (Subgroup.square Lˣ) φ hker

private lemma cardinal_mk_eq_aleph0_of_ringEquiv_rat {F : Type*} [Field F] (e : F ≃+* ℚ) :
    Cardinal.mk F = Cardinal.aleph0 := by
  have _ : Countable F := Function.Injective.countable e.injective
  have _ : Infinite F := Infinite.of_injective e.symm e.symm.injective
  exact Cardinal.mk_eq_aleph0 F

/-- For any prime field `F`, `Cardinal.mk {S | IsEMaximalCircularPointSet M r S}` equals the index
`Cardinal.mk (Fˣ ⧸ Subgroup.square Fˣ)`. -/
theorem cardinal_eMaximal_set_of_isPrimeField {F : Type*} [Field F] (hprime : IsPrimeField F)
    (M : F × F) {r : F} (hr : r ≠ 0) :
    Cardinal.mk {S : Set (F × F) | IsEMaximalCircularPointSet M r S} =
      Cardinal.mk (Fˣ ⧸ Subgroup.square Fˣ) := by
  rcases primeField_char_cases hprime with ⟨_, ⟨e⟩⟩ | ⟨p, hp, hcharp, ⟨e⟩⟩
  · have hq : Cardinal.mk {S : Set (ℚ × ℚ) | IsEMaximalCircularPointSet (e M.1, e M.2) (e r) S} =
        Cardinal.aleph0 :=
      cardinal_eMaximal_set_rat_eq_aleph0 (e M.1, e M.2) (e.map_ne_zero_iff.mpr hr)
    let φ : {S : Set (F × F) | IsEMaximalCircularPointSet M r S} ≃
        {S : Set (ℚ × ℚ) | IsEMaximalCircularPointSet (e M.1, e M.2) (e r) S} :=
      { toFun := fun S ↦ ⟨Prod.map e e '' S.1, (isEMaximal_map_ringEquiv e M r S.1).mpr S.2⟩
        invFun := fun S ↦ ⟨Prod.map e.symm e.symm '' S.1, by
          rw [Set.mem_ofPred_eq, ← isEMaximal_map_ringEquiv e M r,
            prod_map_image_cancel e.symm e e.apply_symm_apply]
          exact S.2⟩
        left_inv := fun S ↦ Subtype.ext (prod_map_image_cancel e e.symm e.symm_apply_apply S.1)
        right_inv := fun S ↦ Subtype.ext (prod_map_image_cancel e.symm e e.apply_symm_apply S.1) }
    have _ : Countable {S : Set (ℚ × ℚ) | IsEMaximalCircularPointSet (e M.1, e M.2) (e r) S} :=
      Cardinal.mk_le_aleph0_iff.mp hq.le
    have _ : Infinite {S : Set (ℚ × ℚ) | IsEMaximalCircularPointSet (e M.1, e M.2) (e r) S} :=
      Cardinal.aleph0_le_mk_iff.mp hq.symm.le
    have _ : Countable {S : Set (F × F) | IsEMaximalCircularPointSet M r S} :=
      Function.Injective.countable φ.injective
    have _ : Infinite {S : Set (F × F) | IsEMaximalCircularPointSet M r S} :=
      Infinite.of_injective φ.symm φ.symm.injective
    have _ : Countable (ℚˣ ⧸ Subgroup.square ℚˣ) :=
      Cardinal.mk_le_aleph0_iff.mp cardinal_rat_units_quotient_square.le
    have _ : Infinite (ℚˣ ⧸ Subgroup.square ℚˣ) :=
      Cardinal.aleph0_le_mk_iff.mp cardinal_rat_units_quotient_square.symm.le
    have ψ := unitsQuotientSquareRingEquiv e
    have _ : Countable (Fˣ ⧸ Subgroup.square Fˣ) := Function.Injective.countable ψ.injective
    have _ : Infinite (Fˣ ⧸ Subgroup.square Fˣ) := Infinite.of_injective ψ.symm ψ.symm.injective
    rw [Cardinal.mk_eq_aleph0 _, Cardinal.mk_eq_aleph0 _]
  · have _ : Fact p.Prime := ⟨hp⟩
    have _ : Finite F := Finite.of_equiv (ZMod p) e.symm.toEquiv
    have hrc : ringChar F = p := ringChar.eq_iff.mpr hcharp
    by_cases hp2 : p = 2
    · have h2 : ringChar F = 2 := hrc.trans hp2
      have hset : {S : Set (F × F) | IsEMaximalCircularPointSet M r S} = {circle M r} := by
        ext S; exact isEMaximalCircularPointSet_iff_eq_circle_of_char_two h2 M r S
      rw [hset, Cardinal.mk_singleton, cardinal_units_quotient_square_of_char_two h2]
    · have hne2 : ringChar F ≠ 2 := by rw [hrc]; exact hp2
      have hset : {S : Set (F × F) | IsEMaximalCircularPointSet M r S} =
          {primeOddClassOne M r, primeOddClassTwo M r} := by
        ext S; exact isEMaximalCircularPointSet_iff_eq_primeOddClass_of_finite hprime hne2 M hr S
      have hne : primeOddClassOne M r ≠ primeOddClassTwo M r := fun h ↦ by
        obtain ⟨P, hP⟩ := primeOddClassOne_nonempty hne2 M hr
        exact Set.disjoint_left.mp (primeOddClassOne_disjoint_primeOddClassTwo hne2 M hr)
          hP (h ▸ hP)
      rw [hset, Cardinal.mk_insert (by simpa using hne), Cardinal.mk_singleton, one_add_one_eq_two,
        cardinal_units_quotient_square_of_char_ne_two hne2]

/-- Cardinality of every e-maximal circular point set on `circle M r` (`r ≠ 0`) over any prime
field `F`. -/
theorem cardinal_of_isEMaximal_of_isPrimeField {F : Type*} [Field F] (hprime : IsPrimeField F)
    (M : F × F) {r : F} (hr : r ≠ 0) {S : Set (F × F)}
    (hS : IsEMaximalCircularPointSet M r S) :
    (ringChar F = 2 → Cardinal.mk S = Cardinal.mk F) ∧
    (Finite F → ringChar F ≠ 2 → IsSquare (-1 : F) →
      Cardinal.mk S = ((Nat.card F - 1) / 2 : ℕ)) ∧
    (Finite F → ringChar F ≠ 2 → ¬ IsSquare (-1 : F) →
      Cardinal.mk S = ((Nat.card F + 1) / 2 : ℕ)) ∧
    (CharZero F → Cardinal.mk S = Cardinal.aleph0) ∧
    (ringChar F ≠ 2 → IsSquare (-1 : F) → (2 : Cardinal) * Cardinal.mk S + 1 = Cardinal.mk F) ∧
    (ringChar F ≠ 2 → ¬ IsSquare (-1 : F) →
      (2 : Cardinal) * Cardinal.mk S = Cardinal.mk F + 1) := by
  have h2_char : ringChar F = 2 → Cardinal.mk S = Cardinal.mk F := fun h2 ↦ by
    rw [(isEMaximalCircularPointSet_iff_eq_circle_of_char_two h2 M r S).mp hS]
    exact cardinal_circle_of_char_two h2 M r
  have hfin_sq : Finite F → ringChar F ≠ 2 → IsSquare (-1 : F) →
      Cardinal.mk S = ((Nat.card F - 1) / 2 : ℕ) := fun _ hne2 hsq ↦ by
    have _ : Finite ↥S := Set.Finite.to_subtype (Set.toFinite S)
    rw [isEMaximalCircularPointSet_iff_eq_primeOddClass_of_finite hprime hne2 M hr] at hS
    rw [← Nat.cast_card]; rcases hS with rfl | rfl
    · rw [natCard_primeOddClassOne hne2 M hr]; simp [hsq]
    · rw [natCard_primeOddClassTwo hne2 M hr]; simp [hsq]
  have hfin_nsq : Finite F → ringChar F ≠ 2 → ¬ IsSquare (-1 : F) →
      Cardinal.mk S = ((Nat.card F + 1) / 2 : ℕ) := fun _ hne2 hnsq ↦ by
    have _ : Finite ↥S := Set.Finite.to_subtype (Set.toFinite S)
    rw [isEMaximalCircularPointSet_iff_eq_primeOddClass_of_finite hprime hne2 M hr] at hS
    rw [← Nat.cast_card]; rcases hS with rfl | rfl
    · rw [natCard_primeOddClassOne hne2 M hr]; simp [hnsq]
    · rw [natCard_primeOddClassTwo hne2 M hr]; simp [hnsq]
  have hcz : CharZero F → Cardinal.mk S = Cardinal.aleph0 := fun _ ↦ by
    obtain ⟨e⟩ := (isPrimeField_charZero_iff_nonempty_ringEquiv_rat (F := F)).mp hprime
    let f : F × F ≃ ℚ × ℚ := Equiv.prodCongr e.toEquiv e.toEquiv
    have hq := cardinal_eMaximal_rat_eq_aleph0 (e M.1, e M.2) (e.map_ne_zero_iff.mpr hr)
      ((isEMaximal_map_ringEquiv e M r S).mpr hS)
    let g : ↥S ≃ ↥(Prod.map e e '' S) := Equiv.Set.imageOfInjOn f S f.injective.injOn
    have _ : Countable ↥(Prod.map e e '' S) := Cardinal.mk_le_aleph0_iff.mp hq.le
    have _ : Infinite ↥(Prod.map e e '' S) := Cardinal.aleph0_le_mk_iff.mp hq.symm.le
    have _ : Countable ↥S := Function.Injective.countable g.injective
    have _ : Infinite ↥S := Infinite.of_injective g.symm g.symm.injective
    exact Cardinal.mk_eq_aleph0 _
  have hcases : Finite F ∨ CharZero F := by
    rcases primeField_char_cases hprime with ⟨hcz', -⟩ | ⟨p, hp, -, ⟨e⟩⟩
    · exact Or.inr hcz'
    · have _ : Fact p.Prime := ⟨hp⟩; exact Or.inl (Finite.of_equiv (ZMod p) e.symm.toEquiv)
  refine ⟨h2_char, hfin_sq, hfin_nsq, hcz, ?_, ?_⟩
  · intro hne2 hsq; rcases hcases with hfin | hcz'
    · have _ : Fintype F := Fintype.ofFinite F
      have hodd := FiniteField.odd_card_of_char_ne_two hne2
      have hlt := Fintype.one_lt_card (α := F)
      rw [hfin_sq hfin hne2 hsq, ← Nat.cast_card, Nat.card_eq_fintype_card]; norm_cast; omega
    · obtain ⟨e⟩ := (isPrimeField_charZero_iff_nonempty_ringEquiv_rat (F := F)).mp hprime
      rw [hcz hcz', cardinal_mk_eq_aleph0_of_ringEquiv_rat e]; simp
  · intro hne2 hnsq; rcases hcases with hfin | hcz'
    · have _ : Fintype F := Fintype.ofFinite F
      have hodd := FiniteField.odd_card_of_char_ne_two hne2
      rw [hfin_nsq hfin hne2 hnsq, ← Nat.cast_card, Nat.card_eq_fintype_card]; norm_cast; omega
    · obtain ⟨e⟩ := (isPrimeField_charZero_iff_nonempty_ringEquiv_rat (F := F)).mp hprime
      rw [hcz hcz', cardinal_mk_eq_aleph0_of_ringEquiv_rat e]; simp

/-- Main classification theorem for e-maximal circular point sets over any prime field `F`: the
e-maximal circular point sets on `circle M r` (`r ≠ 0`) form a pairwise-disjoint cover of
`circle M r` of cardinality `[Fˣ : Subgroup.square Fˣ]`, and every e-maximal set has uniform
cardinality given by the characteristic and `-1` squareness case split. -/
theorem theorem_prime_field_partition {F : Type*} [Field F] (hprime : IsPrimeField F)
    (M : F × F) {r : F} (hr : r ≠ 0) :
    let ℰ := {S : Set (F × F) | IsEMaximalCircularPointSet M r S}
    ℰ.PairwiseDisjoint id ∧
      ⋃₀ ℰ = circle M r ∧
      Cardinal.mk ℰ = Cardinal.mk (Fˣ ⧸ Subgroup.square Fˣ) ∧
      ∀ S ∈ ℰ,
        (ringChar F = 2 → Cardinal.mk S = Cardinal.mk F) ∧
        (Finite F → ringChar F ≠ 2 → IsSquare (-1 : F) →
          Cardinal.mk S = ((Nat.card F - 1) / 2 : ℕ)) ∧
        (Finite F → ringChar F ≠ 2 → ¬ IsSquare (-1 : F) →
          Cardinal.mk S = ((Nat.card F + 1) / 2 : ℕ)) ∧
        (CharZero F → Cardinal.mk S = Cardinal.aleph0) ∧
        (ringChar F ≠ 2 → IsSquare (-1 : F) →
          (2 : Cardinal) * Cardinal.mk S + 1 = Cardinal.mk F) ∧
        (ringChar F ≠ 2 → ¬ IsSquare (-1 : F) →
          (2 : Cardinal) * Cardinal.mk S = Cardinal.mk F + 1) :=
  ⟨isEMaximalCircularPointSet_pairwiseDisjoint_of_isPrimeField hprime M hr,
    sUnion_isEMaximalCircularPointSet_of_isPrimeField hprime M hr,
    cardinal_eMaximal_set_of_isPrimeField hprime M hr,
    fun _ hS ↦ cardinal_of_isEMaximal_of_isPrimeField hprime M hr hS⟩

/-- Over any prime field, a circular point set on a circle of nonzero radius is c-maximal if and
only if it is e-maximal. -/
theorem isCMaximal_iff_isEMaximal_of_isPrimeField {F : Type*} [Field F] (hprime : IsPrimeField F)
    (M : F × F) {r : F} (hr : r ≠ 0) (S : Set (F × F)) :
    IsCMaximalCircularPointSet M r S ↔ IsEMaximalCircularPointSet M r S :=
  ⟨fun h ↦ h.1, fun hS ↦ ⟨hS, fun _ hT ↦
    le_of_eq (cardinal_eq_of_isEMaximal_of_isPrimeField hprime M hr hT hS)⟩⟩

end MainPrimeFieldTheorem

end

end FieldPlane
