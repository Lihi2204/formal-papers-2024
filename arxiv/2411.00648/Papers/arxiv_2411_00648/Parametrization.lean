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

public import Papers.arxiv_2411_00648.Basic

/-!
# Circle Parametrizations, Squared Distances, and Vanishing Conditions

Formalization of Section 2.2 of Chris Busenhart, *Maximal Circular Point Sets over Arbitrary
Fields and an Application to Cryptography* (`arXiv:2411.00648v1`).

## Main declarations

- **Circle parametrizations**: `FieldPlane.paramCharTwo`, `FieldPlane.paramNeTwo`,
  `FieldPlane.paramCharTwo_mem_circle`, `FieldPlane.paramCharTwo_injective`,
  `FieldPlane.paramNeTwo_mem_circle`, `FieldPlane.paramNeTwo_ne_north`,
  `FieldPlane.paramNeTwo_injOn`, `FieldPlane.existsUnique_paramNeTwo_of_mem_circle`.
- **Circle characterizations & cardinalities**: `FieldPlane.circle_eq_range_of_char_two`,
  `FieldPlane.circle_eq_image_union_of_char_ne_two`,
  `FieldPlane.circle_eq_image_union_of_char_ne_two_ne_neg_one`,
  `FieldPlane.circleEquivOfCharTwo`, `FieldPlane.circleEquivOptionOfCharNeTwo`,
  `FieldPlane.cardinal_circle_of_char_two`,
  `FieldPlane.cardinal_circle_of_char_ne_two_of_isSquare_neg_one`,
  `FieldPlane.cardinal_circle_of_char_ne_two_of_not_isSquare_neg_one`,
  `FieldPlane.cardinal_circle_of_infinite`, `FieldPlane.cardinal_circle`,
  `FieldPlane.card_circle_of_finite`, `FieldPlane.natCard_circle_of_finite`.
- **Squared distances on circles & vanishing criteria**: `FieldPlane.sqDist_paramNeTwo`,
  `FieldPlane.sqDist_paramNeTwo_north`, `FieldPlane.sqDist_eq_zero_of_mem_circle_of_char_two`,
  `FieldPlane.hasRationalSqDist_of_mem_circle_of_char_two`,
  `FieldPlane.isEMaximalCircularPointSet_iff_eq_circle_of_char_two`,
  `FieldPlane.isCMaximalCircularPointSet_iff_eq_circle_of_char_two`,
  `FieldPlane.sqDist_ne_zero_of_mem_circle`, `FieldPlane.sqDist_eq_zero_iff_of_mem_circle`,
  `FieldPlane.exists_ne_sqDist_eq_zero_iff_isSquare_neg_one`.
- **`ZMod 5` degenerate-radius example**: `FieldPlane.sqDist_zmod_five_example`,
  `FieldPlane.not_exists_circle_mem_zmod_five_pair`, `FieldPlane.circle_zero_zmod_five_collinear`,
  `FieldPlane.circle_zero_zero_zmod_five_eq_union`,
  `FieldPlane.natCard_circle_zero_zero_zmod_five`, `FieldPlane.natCard_circle_zmod_five`.

## Source correspondence

- `arXiv:2411.00648v1`, Section 2.2: secant derivation and `\label{coro_parametrisation}`
  (`FieldPlane.paramCharTwo`, `FieldPlane.paramNeTwo`, `FieldPlane.circle_eq_range_of_char_two`,
  `FieldPlane.circle_eq_image_union_of_char_ne_two`, `FieldPlane.cardinal_circle`,
  `FieldPlane.card_circle_of_finite`, `FieldPlane.cardinal_circle_of_infinite`);
  `\label{dist_lemma}` (`FieldPlane.sqDist_paramNeTwo`, `FieldPlane.sqDist_paramNeTwo_north`,
  `FieldPlane.sqDist_eq_zero_of_mem_circle_of_char_two`,
  `FieldPlane.hasRationalSqDist_of_mem_circle_of_char_two`);
  `\label{coro_no_vanish}` (`FieldPlane.sqDist_ne_zero_of_mem_circle`,
  `FieldPlane.sqDist_eq_zero_iff_of_mem_circle`);
  `\label{ex_f5_zero_radius}` (`FieldPlane.sqDist_zmod_five_example`,
  `FieldPlane.not_exists_circle_mem_zmod_five_pair`, `FieldPlane.circle_zero_zmod_five_collinear`,
  `FieldPlane.circle_zero_zero_zmod_five_eq_union`,
  `FieldPlane.natCard_circle_zero_zero_zmod_five`, `FieldPlane.natCard_circle_zmod_five`).

## Formalization Notes

- In Section 2.2 (`arXiv:2411.00648v1`), the discussion preceding Corollary 2.13 states that every
  admissible parameter `t` gives a point different from `(0, ±r)`, whereas `t = 0` yields `(0, -r)`;
  Corollary 2.13 itself correctly retains all `t` with `t ^ 2 ≠ -1` and adjoins `(m₁, m₂ + r)`.
- In Example 2.16, the closing remark states that the parabola
  `y = x ^ 2` over `𝔽₅` contains both `P₁ = (1, 2)` and `P₂ = (2, 4)`, whereas `1 ^ 2 = 1 ≠ 2` in
  `𝔽₅` (both points lie on the line `y = 2 * x`).
-/

@[expose] public section

namespace FieldPlane

/-! ### 1. Circle Parametrizations in Characteristic `2` and Characteristic `≠ 2` -/

section Parametrizations

variable {F : Type*} [Field F]

private lemma two_ne_zero_of_ringChar_ne_two (hchar : ringChar F ≠ 2) : (2 : F) ≠ 0 :=
  Ring.two_ne_zero hchar

private lemma four_ne_zero_of_ringChar_ne_two (hchar : ringChar F ≠ 2) : (4 : F) ≠ 0 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  rw [show (4 : F) = 2 * 2 by norm_num]
  exact mul_ne_zero h2 h2

private lemma two_eq_zero_of_ringChar_eq_two (hchar : ringChar F = 2) : (2 : F) = 0 := by
  have _ : CharP F 2 := ringChar.of_eq hchar
  exact CharTwo.two_eq_zero

/-- Parametrization `(m₁ + t, m₂ + t + r)` of a circle of center `(m₁, m₂)` and radius `r` in
characteristic `2`. -/
def paramCharTwo (m₁ m₂ r t : F) : F × F := (m₁ + t, m₂ + t + r)

theorem paramCharTwo_def (m₁ m₂ r t : F) :
    paramCharTwo m₁ m₂ r t = (m₁ + t, m₂ + t + r) := rfl

@[simp, grind =] theorem paramCharTwo_apply (m₁ m₂ r t : F) :
    paramCharTwo m₁ m₂ r t = (m₁ + t, m₂ + t + r) := rfl

/-- Translating the origin-centered characteristic-`2` parametrization yields `paramCharTwo`. -/
theorem translation_paramCharTwo (m₁ m₂ r t : F) :
    translation (m₁, m₂) (paramCharTwo 0 0 r t) = paramCharTwo m₁ m₂ r t := by
  ext <;> simp <;> ring

/-- In characteristic `2`, every `paramCharTwo m₁ m₂ r t` lies on `circle (m₁, m₂) r`. -/
theorem paramCharTwo_mem_circle (hchar : ringChar F = 2) (m₁ m₂ r t : F) :
    paramCharTwo m₁ m₂ r t ∈ circle (m₁, m₂) r := by
  have h2 : (2 : F) = 0 := two_eq_zero_of_ringChar_eq_two hchar
  rw [mem_circle_iff, paramCharTwo_apply]
  linear_combination (t ^ 2 + t * r) * h2

/-- `paramCharTwo m₁ m₂ r` is injective in the parameter `t`. -/
theorem paramCharTwo_injective (m₁ m₂ r : F) : Function.Injective (paramCharTwo m₁ m₂ r) := by
  intro t₁ t₂ h
  have h1 : m₁ + t₁ = m₁ + t₂ := congrArg Prod.fst h
  exact add_left_cancel h1

theorem paramCharTwo_inj (m₁ m₂ r t₁ t₂ : F) :
    paramCharTwo m₁ m₂ r t₁ = paramCharTwo m₁ m₂ r t₂ ↔ t₁ = t₂ :=
  (paramCharTwo_injective m₁ m₂ r).eq_iff

/-- Rational secant parametrization of a circle of center `(m₁, m₂)` and radius `r` in
characteristic `≠ 2` from the base point `(m₁, m₂ - r)`. -/
def paramNeTwo (m₁ m₂ r t : F) : F × F :=
  (m₁ + 2 * t * r / (t ^ 2 + 1), m₂ + r * (t ^ 2 - 1) / (t ^ 2 + 1))

theorem paramNeTwo_def (m₁ m₂ r t : F) :
    paramNeTwo m₁ m₂ r t =
      (m₁ + 2 * t * r / (t ^ 2 + 1), m₂ + r * (t ^ 2 - 1) / (t ^ 2 + 1)) := rfl

@[simp, grind =] theorem paramNeTwo_apply (m₁ m₂ r t : F) :
    paramNeTwo m₁ m₂ r t =
      (m₁ + 2 * t * r / (t ^ 2 + 1), m₂ + r * (t ^ 2 - 1) / (t ^ 2 + 1)) := rfl

/-- Translating the origin-centered parametrization yields `paramNeTwo`. -/
theorem translation_paramNeTwo (m₁ m₂ r t : F) :
    translation (m₁, m₂) (paramNeTwo 0 0 r t) = paramNeTwo m₁ m₂ r t := by
  ext <;> simp [add_comm]

/-- Whenever `t ^ 2 + 1 ≠ 0`, `paramNeTwo m₁ m₂ r t` lies on `circle (m₁, m₂) r`. -/
theorem paramNeTwo_mem_circle {m₁ m₂ r t : F} (ht : t ^ 2 + 1 ≠ 0) :
    paramNeTwo m₁ m₂ r t ∈ circle (m₁, m₂) r := by
  rw [mem_circle_iff, paramNeTwo_apply]
  field_simp
  ring

/-- In characteristic `≠ 2` with `r ≠ 0`, `paramNeTwo m₁ m₂ r t` never equals `(m₁, m₂ + r)` when
`t ^ 2 + 1 ≠ 0`. -/
theorem paramNeTwo_ne_north (hchar : ringChar F ≠ 2) {m₁ m₂ r t : F} (hr : r ≠ 0)
    (ht : t ^ 2 + 1 ≠ 0) : paramNeTwo m₁ m₂ r t ≠ (m₁, m₂ + r) := by
  intro h
  have hsnd : m₂ + r * (t ^ 2 - 1) / (t ^ 2 + 1) = m₂ + r := congrArg Prod.snd h
  have heq : r * (t ^ 2 - 1) / (t ^ 2 + 1) = r := add_left_cancel hsnd
  rw [div_eq_iff ht] at heq
  have h2 : (2 : F) = 0 := by
    apply mul_left_cancel₀ hr
    linear_combination -heq
  exact two_ne_zero_of_ringChar_ne_two hchar h2

/-- Left inverse of `paramNeTwo m₁ m₂ r` on `{t : F | t ^ 2 + 1 ≠ 0}` when `ringChar F ≠ 2` and
`r ≠ 0`. -/
theorem inv_paramNeTwo_eq (hchar : ringChar F ≠ 2) {m₁ m₂ r t : F} (hr : r ≠ 0)
    (ht : t ^ 2 + 1 ≠ 0) :
    ((paramNeTwo m₁ m₂ r t).1 - m₁) / (r - ((paramNeTwo m₁ m₂ r t).2 - m₂)) = t := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  rw [paramNeTwo_apply, add_sub_cancel_left, add_sub_cancel_left]
  have hden : r - r * (t ^ 2 - 1) / (t ^ 2 + 1) = 2 * r / (t ^ 2 + 1) := by
    field_simp
    ring
  rw [hden]
  field_simp

/-- In characteristic `≠ 2` with `r ≠ 0`, `paramNeTwo m₁ m₂ r` is injective on
`{t : F | t ^ 2 + 1 ≠ 0}`. -/
theorem paramNeTwo_injOn (hchar : ringChar F ≠ 2) {m₁ m₂ r : F} (hr : r ≠ 0) :
    Set.InjOn (paramNeTwo m₁ m₂ r) {t : F | t ^ 2 + 1 ≠ 0} := by
  intro t₁ ht₁ t₂ ht₂ h
  have hinv₁ := inv_paramNeTwo_eq (m₁ := m₁) (m₂ := m₂) hchar hr ht₁
  have hinv₂ := inv_paramNeTwo_eq (m₁ := m₁) (m₂ := m₂) hchar hr ht₂
  rw [← hinv₁, ← hinv₂, h]

/-- Explicit parameter recovery for any point on `circle (m₁, m₂) r` distinct from `(m₁, m₂ + r)`
when `ringChar F ≠ 2` and `r ≠ 0`. -/
theorem paramNeTwo_inv_mem_and_eq (hchar : ringChar F ≠ 2) {m₁ m₂ r : F} (hr : r ≠ 0)
    {P : F × F} (hP : P ∈ circle (m₁, m₂) r) (hne : P ≠ (m₁, m₂ + r)) :
    let t := (P.1 - m₁) / (r - (P.2 - m₂))
    t ^ 2 + 1 ≠ 0 ∧ paramNeTwo m₁ m₂ r t = P := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  rw [mem_circle_iff] at hP
  dsimp only at hP
  have hden : r - (P.2 - m₂) ≠ 0 := by
    intro h0
    have h2eq : P.2 = m₂ + r := by linear_combination -h0
    have h1sq : (P.1 - m₁) ^ 2 = 0 := by linear_combination hP - (P.2 - m₂ + r) * (-h0)
    have h1eq : P.1 = m₁ := sub_eq_zero.mp (sq_eq_zero_iff.mp h1sq)
    exact hne (Prod.ext h1eq h2eq)
  dsimp only
  have hsq : ((P.1 - m₁) / (r - (P.2 - m₂))) ^ 2 + 1 =
      2 * r / (r - (P.2 - m₂)) := by
    field_simp
    linear_combination hP
  refine ⟨?_, ?_⟩
  · rw [hsq]
    exact div_ne_zero (mul_ne_zero h2 hr) hden
  · ext <;> dsimp only [paramNeTwo_apply]
    · rw [hsq]
      field_simp
      ring
    · rw [hsq]
      field_simp
      linear_combination hP

/-- Every point on `circle (m₁, m₂) r` distinct from `(m₁, m₂ + r)` corresponds to a unique
parameter `t` with `t ^ 2 + 1 ≠ 0` when `ringChar F ≠ 2` and `r ≠ 0`. -/
theorem existsUnique_paramNeTwo_of_mem_circle (hchar : ringChar F ≠ 2) {m₁ m₂ r : F}
    (hr : r ≠ 0) {P : F × F} (hP : P ∈ circle (m₁, m₂) r) (hne : P ≠ (m₁, m₂ + r)) :
    ∃! t : F, t ^ 2 + 1 ≠ 0 ∧ paramNeTwo m₁ m₂ r t = P := by
  obtain ⟨ht, hparam⟩ := paramNeTwo_inv_mem_and_eq hchar hr hP hne
  refine ⟨(P.1 - m₁) / (r - (P.2 - m₂)), ⟨ht, hparam⟩, ?_⟩
  rintro t' ⟨ht', rfl⟩
  exact (inv_paramNeTwo_eq hchar hr ht').symm

end Parametrizations

/-! ### 2. Parametrization Equality and Cardinality of Circles -/

section CircleParametrizationAndCard

variable {F : Type*} [Field F]

/-- In characteristic `2`, `circle (m₁, m₂) r` equals the range of `paramCharTwo m₁ m₂ r`. -/
theorem circle_eq_range_of_char_two (hchar : ringChar F = 2) (m₁ m₂ r : F) :
    circle (m₁, m₂) r = Set.range (paramCharTwo m₁ m₂ r) := by
  have _ : CharP F 2 := ringChar.of_eq hchar
  ext P
  refine ⟨fun hP ↦ ?_, by rintro ⟨t, rfl⟩; exact paramCharTwo_mem_circle hchar m₁ m₂ r t⟩
  rw [mem_circle_iff] at hP
  dsimp only at hP
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hsq : (P.2 - m₂) ^ 2 = (P.1 - m₁ + r) ^ 2 := by
    linear_combination hP - ((P.1 - m₁) ^ 2 + (P.1 - m₁) * r) * h2
  have hsnd : P.2 - m₂ = P.1 - m₁ + r := CharTwo.sq_inj.mp hsq
  refine ⟨P.1 - m₁, ?_⟩
  ext <;> simp only [paramCharTwo_apply]
  · ring
  · linear_combination -hsnd

/-- In characteristic `≠ 2` with `r ≠ 0`, `circle (m₁, m₂) r` is the image of
`{t : F | t ^ 2 + 1 ≠ 0}` under `paramNeTwo m₁ m₂ r` together with `(m₁, m₂ + r)`. -/
theorem circle_eq_image_union_of_char_ne_two (hchar : ringChar F ≠ 2) {m₁ m₂ r : F}
    (hr : r ≠ 0) :
    circle (m₁, m₂) r =
      (paramNeTwo m₁ m₂ r '' {t : F | t ^ 2 + 1 ≠ 0}) ∪ {(m₁, m₂ + r)} := by
  ext P
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hP ↦ ?_, ?_⟩
  · by_cases hne : P = (m₁, m₂ + r)
    · exact Or.inr hne
    · left
      obtain ⟨t, ⟨ht, hparam⟩, _⟩ := existsUnique_paramNeTwo_of_mem_circle hchar hr hP hne
      exact ⟨t, ht, hparam⟩
  · rintro (⟨t, ht, rfl⟩ | rfl)
    · exact paramNeTwo_mem_circle ht
    · exact add_radius_snd_mem_circle (m₁, m₂) r

/-- Variant of `circle_eq_image_union_of_char_ne_two` indexed by `{t : F | t ^ 2 ≠ -1}`. -/
theorem circle_eq_image_union_of_char_ne_two_ne_neg_one (hchar : ringChar F ≠ 2)
    {m₁ m₂ r : F} (hr : r ≠ 0) :
    circle (m₁, m₂) r =
      (paramNeTwo m₁ m₂ r '' {t : F | t ^ 2 ≠ -1}) ∪ {(m₁, m₂ + r)} := by
  have hset : {t : F | t ^ 2 + 1 ≠ 0} = {t : F | t ^ 2 ≠ -1} := by
    ext t
    simp [add_eq_zero_iff_eq_neg]
  rw [← hset]
  exact circle_eq_image_union_of_char_ne_two hchar hr

/-- Explicit equivalence `F ≃ ↥(circle M r)` in characteristic `2`. -/
noncomputable def circleEquivOfCharTwo (hchar : ringChar F = 2) (M : F × F) (r : F) :
    F ≃ ↥(circle M r) where
  toFun t := ⟨paramCharTwo M.1 M.2 r t, paramCharTwo_mem_circle hchar M.1 M.2 r t⟩
  invFun P := (P : F × F).1 - M.1
  left_inv t := by simp
  right_inv P := by
    apply Subtype.ext
    have hP := P.prop
    have _ : CharP F 2 := ringChar.of_eq hchar
    rw [mem_circle_iff] at hP
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    have hsq : ((P : F × F).2 - M.2) ^ 2 = ((P : F × F).1 - M.1 + r) ^ 2 := by
      linear_combination hP - (((P : F × F).1 - M.1) ^ 2 + ((P : F × F).1 - M.1) * r) * h2
    have hsnd : (P : F × F).2 - M.2 = (P : F × F).1 - M.1 + r := CharTwo.sq_inj.mp hsq
    ext <;> simp only [paramCharTwo_apply]
    · ring
    · linear_combination -hsnd

@[simp] theorem circleEquivOfCharTwo_apply (hchar : ringChar F = 2) (M : F × F) (r t : F) :
    ((circleEquivOfCharTwo hchar M r t : ↥(circle M r)) : F × F) =
      paramCharTwo M.1 M.2 r t := rfl

@[simp] theorem circleEquivOfCharTwo_symm_apply (hchar : ringChar F = 2) (M : F × F) (r : F)
    (P : ↥(circle M r)) :
    (circleEquivOfCharTwo hchar M r).symm P = (P : F × F).1 - M.1 := rfl

/-- Explicit equivalence `Option {t : F // t ^ 2 + 1 ≠ 0} ≃ ↥(circle M r)` in characteristic `≠ 2`
when `r ≠ 0`. -/
noncomputable def circleEquivOptionOfCharNeTwo (hchar : ringChar F ≠ 2) (M : F × F) {r : F}
    (hr : r ≠ 0) : Option {t : F // t ^ 2 + 1 ≠ 0} ≃ ↥(circle M r) where
  toFun
    | some t => ⟨paramNeTwo M.1 M.2 r t.1, paramNeTwo_mem_circle t.2⟩
    | none => ⟨(M.1, M.2 + r), add_radius_snd_mem_circle M r⟩
  invFun P :=
    @dite _ ((P : F × F) = (M.1, M.2 + r)) (Classical.propDecidable _)
      (fun _ ↦ none)
      (fun h ↦ some ⟨((P : F × F).1 - M.1) / (r - ((P : F × F).2 - M.2)),
        (paramNeTwo_inv_mem_and_eq hchar hr P.prop h).1⟩)
  left_inv
    | some t => by
        have hne : paramNeTwo M.1 M.2 r t.1 ≠ (M.1, M.2 + r) :=
          paramNeTwo_ne_north hchar hr t.2
        dsimp only
        split_ifs with h
        · exact (hne h).elim
        · congr 1
          ext
          exact inv_paramNeTwo_eq hchar hr t.2
    | none => by
        dsimp only
        split_ifs with h
        · rfl
        · exact (h rfl).elim
  right_inv P := by
    dsimp only
    split_ifs with h
    · exact Subtype.ext h.symm
    · exact Subtype.ext (paramNeTwo_inv_mem_and_eq hchar hr P.prop h).2

@[simp] theorem circleEquivOptionOfCharNeTwo_apply_some (hchar : ringChar F ≠ 2) (M : F × F)
    {r : F} (hr : r ≠ 0) (t : {t : F // t ^ 2 + 1 ≠ 0}) :
    ((circleEquivOptionOfCharNeTwo hchar M hr (some t) : ↥(circle M r)) : F × F) =
      paramNeTwo M.1 M.2 r t.1 := rfl

@[simp] theorem circleEquivOptionOfCharNeTwo_apply_none (hchar : ringChar F ≠ 2) (M : F × F)
    {r : F} (hr : r ≠ 0) :
    ((circleEquivOptionOfCharNeTwo hchar M hr none : ↥(circle M r)) : F × F) =
      (M.1, M.2 + r) := rfl

private lemma cardinal_circle_option_eq (hchar : ringChar F ≠ 2) (M : F × F) {r : F}
    (hr : r ≠ 0) :
    Cardinal.mk ↥(circle M r) = Cardinal.mk {t : F // t ^ 2 + 1 ≠ 0} + 1 := by
  rw [← Cardinal.mk_congr (circleEquivOptionOfCharNeTwo hchar M hr)]
  simp

private lemma cardinal_roots_neg_one_of_isSquare (hchar : ringChar F ≠ 2)
    (hsq : IsSquare (-1 : F)) :
    Cardinal.mk ↥({t : F | t ^ 2 + 1 ≠ 0}ᶜ) = 2 := by
  rcases hsq with ⟨i, hi⟩
  have hi2 : i ^ 2 = -1 := by simpa [sq] using hi.symm
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  have hi0 : i ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hi2
    exact zero_ne_one (by linear_combination -hi2 : (0 : F) = 1)
  have hine : i ≠ -i := by
    intro h
    have : 2 * i = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h20 | hi0'
    · exact h2 h20
    · exact hi0 hi0'
  have hset : ({t : F | t ^ 2 + 1 ≠ 0}ᶜ : Set F) = {i, -i} := by
    ext t
    simp only [Set.mem_compl_iff, not_not, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · intro ht
      have hfac : (t - i) * (t + i) = 0 := by linear_combination ht - hi2
      rcases mul_eq_zero.mp hfac with hsub | hadd
      · exact Or.inl (sub_eq_zero.mp hsub)
      · exact Or.inr (eq_neg_of_add_eq_zero_left hadd)
    · rintro (rfl | rfl)
      · linear_combination hi2
      · linear_combination hi2
  rw [hset, Cardinal.mk_insert (by simpa using hine), Cardinal.mk_singleton]
  norm_num

/-- In characteristic `2`, every circle has the same cardinality as `F`. -/
theorem cardinal_circle_of_char_two (hchar : ringChar F = 2) (M : F × F) (r : F) :
    Cardinal.mk ↥(circle M r) = Cardinal.mk F :=
  (Cardinal.mk_congr (circleEquivOfCharTwo hchar M r)).symm

/-- In characteristic `≠ 2` with `r ≠ 0`, if `-1` is a square in `F`, then
`Cardinal.mk ↥(circle M r) + 1 = Cardinal.mk F`. -/
theorem cardinal_circle_of_char_ne_two_of_isSquare_neg_one (hchar : ringChar F ≠ 2)
    (M : F × F) {r : F} (hr : r ≠ 0) (hsq : IsSquare (-1 : F)) :
    Cardinal.mk ↥(circle M r) + 1 = Cardinal.mk F := by
  have hsum : Cardinal.mk ↥{t : F | t ^ 2 + 1 ≠ 0} +
      Cardinal.mk ↥({t : F | t ^ 2 + 1 ≠ 0}ᶜ) = Cardinal.mk F :=
    Cardinal.mk_sum_compl {t : F | t ^ 2 + 1 ≠ 0}
  have hcomp : Cardinal.mk ↥({t : F | t ^ 2 + 1 ≠ 0}ᶜ) = 2 :=
    cardinal_roots_neg_one_of_isSquare hchar hsq
  rw [cardinal_circle_option_eq hchar M hr, add_assoc]
  rw [one_add_one_eq_two, ← hcomp]
  exact hsum

/-- In characteristic `≠ 2` with `r ≠ 0`, if `-1` is not a square in `F`, then
`Cardinal.mk ↥(circle M r) = Cardinal.mk F + 1`. -/
theorem cardinal_circle_of_char_ne_two_of_not_isSquare_neg_one (hchar : ringChar F ≠ 2)
    (M : F × F) {r : F} (hr : r ≠ 0) (hnsq : ¬ IsSquare (-1 : F)) :
    Cardinal.mk ↥(circle M r) = Cardinal.mk F + 1 := by
  have huniv : ∀ t : F, t ^ 2 + 1 ≠ 0 := fun t ht ↦
    hnsq ⟨t, by linear_combination -ht⟩
  have heq : Cardinal.mk {t : F // t ^ 2 + 1 ≠ 0} = Cardinal.mk F :=
    Cardinal.mk_congr (Equiv.subtypeUnivEquiv huniv)
  rw [cardinal_circle_option_eq hchar M hr, heq]

/-- Over an infinite field of characteristic `≠ 2`, if `-1` is a square and `r ≠ 0`, then
`circle M r` has the same cardinality as `F`. -/
theorem cardinal_circle_of_infinite_of_char_ne_two_of_isSquare_neg_one [Infinite F]
    (hchar : ringChar F ≠ 2) (M : F × F) {r : F} (hr : r ≠ 0) (hsq : IsSquare (-1 : F)) :
    Cardinal.mk ↥(circle M r) = Cardinal.mk F := by
  have h := cardinal_circle_of_char_ne_two_of_isSquare_neg_one hchar M hr hsq
  have hle : Cardinal.aleph0 ≤ Cardinal.mk ↥(circle M r) := by
    by_contra hlt
    rw [not_le] at hlt
    have hlt1 : Cardinal.mk ↥(circle M r) + 1 < Cardinal.aleph0 :=
      Cardinal.add_lt_aleph0 hlt Cardinal.one_lt_aleph0
    rw [h] at hlt1
    exact (not_le_of_gt hlt1) (Cardinal.aleph0_le_mk F)
  rwa [Cardinal.add_one_eq hle] at h

/-- Over an infinite field of characteristic `≠ 2`, if `-1` is not a square and `r ≠ 0`, then
`circle M r` has the same cardinality as `F`. -/
theorem cardinal_circle_of_infinite_of_char_ne_two_of_not_isSquare_neg_one [Infinite F]
    (hchar : ringChar F ≠ 2) (M : F × F) {r : F} (hr : r ≠ 0) (hnsq : ¬ IsSquare (-1 : F)) :
    Cardinal.mk ↥(circle M r) = Cardinal.mk F := by
  rw [cardinal_circle_of_char_ne_two_of_not_isSquare_neg_one hchar M hr hnsq,
    Cardinal.mk_add_one_eq]

/-- Over any infinite field, every circle of nonzero radius has cardinality `Cardinal.mk F`. -/
theorem cardinal_circle_of_infinite [Infinite F] (M : F × F) {r : F} (hr : r ≠ 0) :
    Cardinal.mk ↥(circle M r) = Cardinal.mk F := by
  by_cases hchar : ringChar F = 2
  · exact cardinal_circle_of_char_two hchar M r
  · by_cases hsq : IsSquare (-1 : F)
    · exact cardinal_circle_of_infinite_of_char_ne_two_of_isSquare_neg_one hchar M hr hsq
    · exact cardinal_circle_of_infinite_of_char_ne_two_of_not_isSquare_neg_one hchar M hr hsq

/-- Unified cardinality relation for a circle of nonzero radius over an arbitrary field `F`. -/
theorem cardinal_circle (M : F × F) {r : F} (hr : r ≠ 0) :
    (ringChar F = 2 → Cardinal.mk ↥(circle M r) = Cardinal.mk F) ∧
    (ringChar F ≠ 2 → IsSquare (-1 : F) → Cardinal.mk ↥(circle M r) + 1 = Cardinal.mk F) ∧
    (ringChar F ≠ 2 → ¬ IsSquare (-1 : F) → Cardinal.mk ↥(circle M r) = Cardinal.mk F + 1) :=
  ⟨fun hchar ↦ cardinal_circle_of_char_two hchar M r,
   fun hchar hsq ↦ cardinal_circle_of_char_ne_two_of_isSquare_neg_one hchar M hr hsq,
   fun hchar hnsq ↦ cardinal_circle_of_char_ne_two_of_not_isSquare_neg_one hchar M hr hnsq⟩

/-- Over a finite field of characteristic `2`, `Fintype.card ↥(circle M r) = Fintype.card F`. -/
theorem card_circle_of_char_two [Fintype F] (hchar : ringChar F = 2) (M : F × F) (r : F)
    [Fintype ↥(circle M r)] :
    Fintype.card ↥(circle M r) = Fintype.card F :=
  (Fintype.card_congr (circleEquivOfCharTwo hchar M r)).symm

/-- Over a finite field of characteristic `≠ 2` in which `-1` is a square, every circle of nonzero
radius has `Fintype.card F - 1` points. -/
theorem card_circle_of_char_ne_two_of_isSquare_neg_one [Fintype F]
    (hchar : ringChar F ≠ 2) (M : F × F) {r : F} [Fintype ↥(circle M r)]
    (hr : r ≠ 0) (hsq : IsSquare (-1 : F)) :
    Fintype.card ↥(circle M r) = Fintype.card F - 1 := by
  have h := cardinal_circle_of_char_ne_two_of_isSquare_neg_one hchar M hr hsq
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj] at h
  omega

/-- Over a finite field of characteristic `≠ 2` in which `-1` is not a square, every circle of
nonzero radius has `Fintype.card F + 1` points. -/
theorem card_circle_of_char_ne_two_of_not_isSquare_neg_one [Fintype F]
    (hchar : ringChar F ≠ 2) (M : F × F) {r : F} [Fintype ↥(circle M r)]
    (hr : r ≠ 0) (hnsq : ¬ IsSquare (-1 : F)) :
    Fintype.card ↥(circle M r) = Fintype.card F + 1 := by
  have h := cardinal_circle_of_char_ne_two_of_not_isSquare_neg_one hchar M hr hnsq
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj] at h
  exact h

/-- Unified `Fintype.card` formula for a circle of nonzero radius over a finite field. -/
theorem card_circle_of_finite [Fintype F] [Decidable (IsSquare (-1 : F))]
    (M : F × F) {r : F} [Fintype ↥(circle M r)] (hr : r ≠ 0) :
    Fintype.card ↥(circle M r) =
      if ringChar F = 2 then Fintype.card F
      else if IsSquare (-1 : F) then Fintype.card F - 1
      else Fintype.card F + 1 := by
  split_ifs with hchar hsq
  · exact card_circle_of_char_two hchar M r
  · exact card_circle_of_char_ne_two_of_isSquare_neg_one hchar M hr hsq
  · exact card_circle_of_char_ne_two_of_not_isSquare_neg_one hchar M hr hsq

/-- Unified `Fintype.card` formula for a circle of nonzero radius over a finite field using
`Fintype.card F % 4 = 3`. -/
theorem card_circle_of_finite_mod_four [Fintype F]
    (M : F × F) {r : F} [Fintype ↥(circle M r)] (hr : r ≠ 0) :
    Fintype.card ↥(circle M r) =
      if ringChar F = 2 then Fintype.card F
      else if Fintype.card F % 4 = 3 then Fintype.card F + 1
      else Fintype.card F - 1 := by
  classical
  rw [card_circle_of_finite M hr]
  by_cases hchar : ringChar F = 2
  · simp [hchar]
  · by_cases hsq : IsSquare (-1 : F)
    · have hmod : ¬ (Fintype.card F % 4 = 3) := by
        rwa [← finiteField_not_isSquare_neg_one_iff F, not_not]
      simp [hchar, hsq, hmod]
    · have hmod : Fintype.card F % 4 = 3 :=
        (finiteField_not_isSquare_neg_one_iff F).mp hsq
      simp [hchar, hsq, hmod]

/-- In characteristic `2`, `Nat.card ↥(circle M r) = Nat.card F`. -/
theorem natCard_circle_of_char_two (hchar : ringChar F = 2) (M : F × F) (r : F) :
    Nat.card ↥(circle M r) = Nat.card F :=
  (Nat.card_congr (circleEquivOfCharTwo hchar M r)).symm

/-- Over a finite field of characteristic `≠ 2` with `-1` a square, `Nat.card ↥(circle M r)` equals
`Nat.card F - 1` when `r ≠ 0`. -/
theorem natCard_circle_of_char_ne_two_of_isSquare_neg_one [Finite F]
    (hchar : ringChar F ≠ 2) (M : F × F) {r : F} (hr : r ≠ 0) (hsq : IsSquare (-1 : F)) :
    Nat.card ↥(circle M r) = Nat.card F - 1 := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  have _ : Fintype ↥(circle M r) := Fintype.ofFinite ↥(circle M r)
  simp only [Nat.card_eq_fintype_card]
  exact card_circle_of_char_ne_two_of_isSquare_neg_one hchar M hr hsq

/-- Over a finite field of characteristic `≠ 2` with `-1` not a square, `Nat.card ↥(circle M r)`
equals `Nat.card F + 1` when `r ≠ 0`. -/
theorem natCard_circle_of_char_ne_two_of_not_isSquare_neg_one [Finite F]
    (hchar : ringChar F ≠ 2) (M : F × F) {r : F} (hr : r ≠ 0) (hnsq : ¬ IsSquare (-1 : F)) :
    Nat.card ↥(circle M r) = Nat.card F + 1 := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  have _ : Fintype ↥(circle M r) := Fintype.ofFinite ↥(circle M r)
  simp only [Nat.card_eq_fintype_card]
  exact card_circle_of_char_ne_two_of_not_isSquare_neg_one hchar M hr hnsq

/-- Unified `Nat.card` formula for a circle of nonzero radius over a finite field. -/
theorem natCard_circle_of_finite [Finite F] [Decidable (IsSquare (-1 : F))]
    (M : F × F) {r : F} (hr : r ≠ 0) :
    Nat.card ↥(circle M r) =
      if ringChar F = 2 then Nat.card F
      else if IsSquare (-1 : F) then Nat.card F - 1
      else Nat.card F + 1 := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  have _ : Fintype ↥(circle M r) := Fintype.ofFinite ↥(circle M r)
  simp only [Nat.card_eq_fintype_card]
  exact card_circle_of_finite M hr

end CircleParametrizationAndCard

/-! ### 3. Squared Distances on Circles and Non-Vanishing in Characteristic `≠ 2` -/

section SqDistParametrization

variable {F : Type*} [Field F]

/-- Squared distance between two parameterized points `paramNeTwo m₁ m₂ r t₁` and
`paramNeTwo m₁ m₂ r t₂`. -/
theorem sqDist_paramNeTwo (m₁ m₂ r : F) {t₁ t₂ : F}
    (ht₁ : t₁ ^ 2 + 1 ≠ 0) (ht₂ : t₂ ^ 2 + 1 ≠ 0) :
    sqDist (paramNeTwo m₁ m₂ r t₁) (paramNeTwo m₁ m₂ r t₂) =
      4 * r ^ 2 * (t₁ - t₂) ^ 2 / ((t₁ ^ 2 + 1) * (t₂ ^ 2 + 1)) := by
  rw [sqDist_apply, paramNeTwo_apply, paramNeTwo_apply]
  field_simp
  ring

/-- Squared distance between `paramNeTwo m₁ m₂ r t` and the north pole `(m₁, m₂ + r)`. -/
theorem sqDist_paramNeTwo_north (m₁ m₂ r : F) {t : F} (ht : t ^ 2 + 1 ≠ 0) :
    sqDist (paramNeTwo m₁ m₂ r t) (m₁, m₂ + r) = 4 * r ^ 2 / (t ^ 2 + 1) := by
  rw [sqDist_apply, paramNeTwo_apply]
  field_simp
  ring

/-- In characteristic `2`, the squared distance between any two points on `circle M r` is `0`. -/
theorem sqDist_eq_zero_of_mem_circle_of_char_two (hchar : ringChar F = 2) {M : F × F} {r : F}
    {P Q : F × F} (hP : P ∈ circle M r) (hQ : Q ∈ circle M r) : sqDist P Q = 0 := by
  have h2 : (2 : F) = 0 := two_eq_zero_of_ringChar_eq_two hchar
  rcases M with ⟨m₁, m₂⟩
  rw [circle_eq_range_of_char_two hchar] at hP hQ
  rcases hP with ⟨t₁, rfl⟩
  rcases hQ with ⟨t₂, rfl⟩
  rw [sqDist_apply, paramCharTwo_apply, paramCharTwo_apply]
  linear_combination ((t₁ - t₂) ^ 2) * h2

/-- In characteristic `2`, any two points on `circle M r` have rational squared distance. -/
theorem hasRationalSqDist_of_mem_circle_of_char_two (hchar : ringChar F = 2) {M : F × F} {r : F}
    {P Q : F × F} (hP : P ∈ circle M r) (hQ : Q ∈ circle M r) : HasRationalSqDist P Q := by
  rw [hasRationalSqDist_def, sqDist_eq_zero_of_mem_circle_of_char_two hchar hP hQ]
  exact isPrimeSquare_zero

/-- In characteristic `2`, the entire `circle M r` is a circular point set. -/
theorem isCircularPointSet_circle_of_char_two (hchar : ringChar F = 2) (M : F × F) (r : F) :
    IsCircularPointSet M r (circle M r) := by
  rw [isCircularPointSet_def]
  exact ⟨fun _ hP _ hQ ↦ hasRationalSqDist_of_mem_circle_of_char_two hchar hP hQ, Set.Subset.rfl⟩

/-- In characteristic `2`, `circle M r` is an e-maximal circular point set. -/
theorem isEMaximalCircularPointSet_circle_of_char_two (hchar : ringChar F = 2)
    (M : F × F) (r : F) : IsEMaximalCircularPointSet M r (circle M r) := by
  rw [isEMaximalCircularPointSet_iff_forall_mem]
  exact ⟨isCircularPointSet_circle_of_char_two hchar M r, fun _ hP _ ↦ hP⟩

/-- In characteristic `2`, `circle M r` is the unique e-maximal circular point set on itself. -/
theorem isEMaximalCircularPointSet_iff_eq_circle_of_char_two (hchar : ringChar F = 2)
    (M : F × F) (r : F) (S : Set (F × F)) :
    IsEMaximalCircularPointSet M r S ↔ S = circle M r := by
  refine ⟨fun hS ↦ Set.Subset.antisymm hS.1.2 fun P hP ↦ ?_, ?_⟩
  · exact (isEMaximalCircularPointSet_iff_forall_mem M r S).mp hS |>.2 P hP
      fun Q hQ ↦ hasRationalSqDist_of_mem_circle_of_char_two hchar hP (hS.1.2 hQ)
  · rintro rfl
    exact isEMaximalCircularPointSet_circle_of_char_two hchar M r

/-- In characteristic `2`, `circle M r` is a c-maximal circular point set. -/
theorem isCMaximalCircularPointSet_circle_of_char_two (hchar : ringChar F = 2)
    (M : F × F) (r : F) : IsCMaximalCircularPointSet M r (circle M r) := by
  rw [isCMaximalCircularPointSet_def]
  refine ⟨isEMaximalCircularPointSet_circle_of_char_two hchar M r, fun T hT ↦ ?_⟩
  rw [(isEMaximalCircularPointSet_iff_eq_circle_of_char_two hchar M r T).mp hT]

/-- In characteristic `2`, `circle M r` is the unique c-maximal circular point set on itself. -/
theorem isCMaximalCircularPointSet_iff_eq_circle_of_char_two (hchar : ringChar F = 2)
    (M : F × F) (r : F) (S : Set (F × F)) :
    IsCMaximalCircularPointSet M r S ↔ S = circle M r := by
  refine ⟨fun hS ↦ (isEMaximalCircularPointSet_iff_eq_circle_of_char_two hchar M r S).mp hS.1,
    ?_⟩
  rintro rfl
  exact isCMaximalCircularPointSet_circle_of_char_two hchar M r

/-- In characteristic `≠ 2`, distinct points on a circle of nonzero radius have nonzero squared
distance. -/
theorem sqDist_ne_zero_of_mem_circle (hchar : ringChar F ≠ 2) {M : F × F} {r : F} (hr : r ≠ 0)
    {P Q : F × F} (hP : P ∈ circle M r) (hQ : Q ∈ circle M r) (hPQ : P ≠ Q) :
    sqDist P Q ≠ 0 := by
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_ringChar_ne_two hchar
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  rcases M with ⟨m₁, m₂⟩
  rw [circle_eq_image_union_of_char_ne_two hchar hr] at hP hQ
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hP hQ
  rcases hP with ⟨t₁, ht₁, rfl⟩ | rfl <;> rcases hQ with ⟨t₂, ht₂, rfl⟩ | rfl
  · have htne : t₁ ≠ t₂ := fun h ↦ hPQ (by rw [h])
    rw [sqDist_paramNeTwo m₁ m₂ r ht₁ ht₂]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h4 hr2) (pow_ne_zero 2 (sub_ne_zero.mpr htne)))
      (mul_ne_zero ht₁ ht₂)
  · rw [sqDist_paramNeTwo_north m₁ m₂ r ht₁]
    exact div_ne_zero (mul_ne_zero h4 hr2) ht₁
  · rw [sqDist_comm, sqDist_paramNeTwo_north m₁ m₂ r ht₂]
    exact div_ne_zero (mul_ne_zero h4 hr2) ht₂
  · exact (hPQ rfl).elim

/-- In characteristic `≠ 2`, two points on a circle of nonzero radius have squared distance `0`
if and only if they are equal. -/
theorem sqDist_eq_zero_iff_of_mem_circle (hchar : ringChar F ≠ 2) {M : F × F} {r : F}
    (hr : r ≠ 0) {P Q : F × F} (hP : P ∈ circle M r) (hQ : Q ∈ circle M r) :
    sqDist P Q = 0 ↔ P = Q :=
  ⟨fun h ↦ by_contra fun hne ↦ sqDist_ne_zero_of_mem_circle hchar hr hP hQ hne h,
    by rintro rfl; exact sqDist_self P⟩

/-- An affine plane `F × F` contains two distinct points at squared distance `0` if and only if
`-1` is a square in `F`. -/
theorem exists_ne_sqDist_eq_zero_iff_isSquare_neg_one :
    (∃ P Q : F × F, P ≠ Q ∧ sqDist P Q = 0) ↔ IsSquare (-1 : F) := by
  refine ⟨fun ⟨P, Q, hne, h0⟩ ↦ by_contra fun hnsq ↦
    hne ((sqDist_eq_zero_iff_of_not_isSquare_neg_one hnsq P Q).mp h0), ?_⟩
  rintro ⟨i, hi⟩
  refine ⟨(0, 0), (1, i), fun h ↦ zero_ne_one (congrArg Prod.fst h), ?_⟩
  rw [sqDist_apply]
  linear_combination -hi

end SqDistParametrization

/-! ### 4. Concrete Example over `ZMod 5` with Vanishing Radius -/

section ZModFiveExamples

/-- Primality of `5` for the `ZMod 5` field instance in concrete examples. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Over `ZMod 5`, the distinct points `(1, 2)` and `(2, 4)` have squared distance `0`. -/
theorem sqDist_zmod_five_example : sqDist ((1 : ZMod 5), 2) (2, 4) = 0 := by
  rw [sqDist_apply]
  decide

/-- Over `ZMod 5`, no circle of nonzero radius contains both `(1, 2)` and `(2, 4)`. -/
theorem not_exists_circle_mem_zmod_five_pair :
    ¬ ∃ (M : ZMod 5 × ZMod 5) (r : ZMod 5),
      r ≠ 0 ∧ ((1 : ZMod 5), 2) ∈ circle M r ∧ ((2 : ZMod 5), 4) ∈ circle M r := by
  rintro ⟨M, r, hr, hP, hQ⟩
  have hchar : ringChar (ZMod 5) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  have hne : ((1 : ZMod 5), (2 : ZMod 5)) ≠ ((2 : ZMod 5), (4 : ZMod 5)) := by decide
  exact sqDist_ne_zero_of_mem_circle hchar hr hP hQ hne sqDist_zmod_five_example

/-- A center `M : ZMod 5 × ZMod 5` satisfies `(1, 2) ∈ circle M 0` and `(2, 4) ∈ circle M 0`
if and only if `2 * M.1 = M.2`. -/
theorem mem_circle_zero_zmod_five_pair_iff (M : ZMod 5 × ZMod 5) :
    ((1 : ZMod 5), 2) ∈ circle M 0 ∧ ((2 : ZMod 5), 4) ∈ circle M 0 ↔ 2 * M.1 = M.2 := by
  rcases M with ⟨m₁, m₂⟩
  simp only [mem_circle_iff]
  have h5 : (5 : ZMod 5) = 0 := by decide
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
  · linear_combination h1 - h2 + (3 - m₂) * h5
  · have hm : m₂ = 2 * m₁ := h.symm
    subst hm
    constructor
    · linear_combination (1 - m₁) ^ 2 * h5
    · linear_combination (2 - m₁) ^ 2 * h5

/-- Any center `M : ZMod 5 × ZMod 5` of a zero-radius circle containing `(1, 2)` and `(2, 4)`
satisfies `2 * M.1 = M.2` (collinearity with `(1, 2)` and `(2, 4)`). -/
theorem circle_zero_zmod_five_collinear {M : ZMod 5 × ZMod 5}
    (h₁ : ((1 : ZMod 5), 2) ∈ circle M 0) (h₂ : ((2 : ZMod 5), 4) ∈ circle M 0) :
    2 * M.1 = M.2 :=
  (mem_circle_zero_zmod_five_pair_iff M).mp ⟨h₁, h₂⟩

/-- Over `ZMod 5`, `circle (0, 0) 0` splits into the union of the lines `y + 2x = 0` and
`y + 3x = 0`. -/
theorem circle_zero_zero_zmod_five_eq_union :
    circle (0, 0) (0 : ZMod 5) =
      {P : ZMod 5 × ZMod 5 | P.2 + 2 * P.1 = 0} ∪
        {P : ZMod 5 × ZMod 5 | P.2 + 3 * P.1 = 0} := by
  ext ⟨x, y⟩
  simp only [mem_circle_zero_origin_iff, zero_pow (by decide : 2 ≠ 0), Set.mem_union,
    Set.mem_ofPred_eq]
  fin_cases x <;> fin_cases y <;> decide

/-- Exact enumeration of the degenerate circle `circle (0, 0) (0 : ZMod 5)`. -/
theorem circle_zero_zero_zmod_five_eq :
    circle (0, 0) (0 : ZMod 5) =
      {(0, 0), (1, 2), (1, 3), (2, 1), (2, 4), (3, 1), (3, 4), (4, 2), (4, 3)} := by
  ext ⟨x, y⟩
  simp only [mem_circle_zero_origin_iff, zero_pow (by decide : 2 ≠ 0), Set.mem_insert_iff,
    Set.mem_singleton_iff]
  fin_cases x <;> fin_cases y <;> decide

/-- Over `ZMod 5`, the degenerate circle `circle (0, 0) 0` has `9` points. -/
theorem natCard_circle_zero_zero_zmod_five : Nat.card (circle (0, 0) (0 : ZMod 5)) = 9 := by
  let s : Finset (ZMod 5 × ZMod 5) :=
    {(0, 0), (1, 2), (1, 3), (2, 1), (2, 4), (3, 1), (3, 4), (4, 2), (4, 3)}
  have hs : (s : Set (ZMod 5 × ZMod 5)) = circle (0, 0) (0 : ZMod 5) := by
    rw [circle_zero_zero_zmod_five_eq]
    simp [s]
  rw [← hs, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

/-- Over `ZMod 5`, every circle of nonzero radius has `4` points. -/
theorem natCard_circle_zmod_five {M : ZMod 5 × ZMod 5} {r : ZMod 5} (hr : r ≠ 0) :
    Nat.card (circle M r) = 4 := by
  have hchar : ringChar (ZMod 5) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  have hsq : IsSquare (-1 : ZMod 5) := ⟨2, by decide⟩
  rw [natCard_circle_of_char_ne_two_of_isSquare_neg_one hchar M hr hsq, Nat.card_zmod]

end ZModFiveExamples

end FieldPlane
