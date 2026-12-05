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

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2411_00648.PerfectDistances

import PaperLib.FieldTheory.Finite.QuadraticSquareRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Rat.Encodable
import Mathlib.NumberTheory.Real.Irrational

/-!
# Maximal Circular Point Sets over General Fields

Formalization of Section 3.3 (Theorem 3.23, Table 1, and Corollary 3.24) of Chris Busenhart,
*Maximal Circular Point Sets over Arbitrary Fields and an Application to Cryptography*
(`arXiv:2411.00648v1`).

## Main declarations

- **Perfect-distance parameter map & orbits**: `FieldPlane.perfectParam`,
  `FieldPlane.perfectParam_def`, `FieldPlane.perfectParam_apply`, `FieldPlane.perfectParam_neg`,
  `FieldPlane.perfectParam_inv_sq`, `FieldPlane.perfectParam_eq_four_mul_sq_iff`,
  `FieldPlane.perfectParam_eq_iff`.
- **Explicit circular point sets for `r ^ 2 ∈ (⊥ : Subfield F)`**:
  `FieldPlane.generalParamPt`, `FieldPlane.generalParamPt_def`, `FieldPlane.generalParamPt_apply`,
  `FieldPlane.generalParamPt_eq_iff`, `FieldPlane.generalRatCircleSet`,
  `FieldPlane.generalRatCircleSet_def`, `FieldPlane.mem_generalRatCircleSet_iff`,
  `FieldPlane.isCircularPointSet_generalRatCircleSet`,
  `FieldPlane.cardinal_generalRatCircleSet_of_three_lt_char`,
  `FieldPlane.cardinal_generalRatCircleSet_of_charZero`.
- **Upper bounds, universal existence, & Table 1 classification**:
  `FieldPlane.cardinal_le_two_of_r_sq_notMem_bot`, `FieldPlane.cardinal_le_two_of_char_three`,
  `FieldPlane.cardinal_cMaximal_of_char_three_of_r_sq_mem_bot`,
  `FieldPlane.cardinal_cMaximal_of_three_lt_char`, `FieldPlane.cardinal_le_aleph0_of_charZero`,
  `FieldPlane.cardinal_cMaximal_of_charZero_of_r_sq_mem_bot`,
  `FieldPlane.exists_isCMaximalCircularPointSet`, `FieldPlane.theorem_general_cMaximal`.
- **Finite-field congruence modulo `4`**:
  `FieldPlane.finiteField_isSquare_neg_one_iff_mod_four`.
- **Concrete non-prime-field witnesses**:
  `FieldPlane.F₉`, `FieldPlane.rootF₉`, `FieldPlane.rootF₉_def`,
  `FieldPlane.irreducible_X_sq_add_one_zmod_three`, `FieldPlane.exists_cMaximal_F₉_root`,
  `FieldPlane.exists_cMaximal_F₉_root_add_one`, `FieldPlane.exists_cMaximal_F₄₉_root`,
  `FieldPlane.exists_cMaximal_F₄₉_root_add_one`, `FieldPlane.exists_cMaximal_real_sqrt_two`,
  `FieldPlane.exists_mem_bot_sq_add_sq_eq_zero_complex`, `FieldPlane.exists_cMaximal_complex_I`.

## Source correspondence

- `arXiv:2411.00648v1`, Section 3.3:
  - Theorem 3.23 and Table 1
    (`FieldPlane.perfectParam`, `FieldPlane.perfectParam_eq_iff`, `FieldPlane.generalParamPt`,
    `FieldPlane.generalRatCircleSet`, `FieldPlane.isCircularPointSet_generalRatCircleSet`,
    `FieldPlane.exists_isCMaximalCircularPointSet`, `FieldPlane.theorem_general_cMaximal`);
  - Corollary 3.24 (`FieldPlane.finiteField_isSquare_neg_one_iff_mod_four`).

## Formalization Notes

- In Section 3.3 (`arXiv:2411.00648v1`), the characteristic-zero paragraph of the proof of
  Theorem 3.23 (`\label{theo_general_c-maximal}`, line 1439) states that
  `r ^ 2 + t ^ 2 = 0` never occurs for `t ∈ P(F)` when `char(F) = 0` and `r ≠ 0`. Over `F = ℂ`
  with `r = i`, one has `r ^ 2 = -1 ∈ P(ℂ)` and `r ^ 2 + 1 ^ 2 = 0` for `1 ∈ P(ℂ)`
  (`FieldPlane.exists_mem_bot_sq_add_sq_eq_zero_complex`). The Table 1 cardinality `ℵ₀` still holds
  unconditionally (`FieldPlane.cardinal_generalRatCircleSet_of_charZero`,
  `FieldPlane.exists_cMaximal_complex_I`) because at most two elements `t ∈ P(F)` can satisfy
  `t ^ 2 + r ^ 2 = 0`.
-/

@[expose] public section

namespace FieldPlane

/-! ### 1. The Perfect-Distance Parameter Map and Its Fibers -/

section PerfectParam

variable {F : Type*} [Field F]

private lemma two_ne_zero_of_char_ne_two (hchar : ringChar F ≠ 2) : (2 : F) ≠ 0 :=
  Ring.two_ne_zero hchar

private lemma four_ne_zero_of_char_ne_two (hchar : ringChar F ≠ 2) : (4 : F) ≠ 0 := by
  have h2 := two_ne_zero_of_char_ne_two hchar
  rw [show (4 : F) = 2 * 2 by norm_num]
  exact mul_ne_zero h2 h2

/-- Rational perfect-distance parameter map `q_r(t) = (4 * t * r ^ 2 / (t ^ 2 + r ^ 2)) ^ 2`. -/
def perfectParam (r t : F) : F := (4 * t * r ^ 2 / (t ^ 2 + r ^ 2)) ^ 2

theorem perfectParam_def (r t : F) :
    perfectParam r t = (4 * t * r ^ 2 / (t ^ 2 + r ^ 2)) ^ 2 := rfl

@[simp, grind =] theorem perfectParam_apply (r t : F) :
    perfectParam r t = (4 * t * r ^ 2 / (t ^ 2 + r ^ 2)) ^ 2 := rfl

/-- `perfectParam r` is invariant under negation of the parameter `t`. -/
theorem perfectParam_neg (r t : F) : perfectParam r (-t) = perfectParam r t := by
  simp only [perfectParam_apply, neg_sq]; ring

/-- `perfectParam r` is invariant under the inversion `t ↦ r ^ 2 / t`. -/
theorem perfectParam_inv_sq (r t : F) : perfectParam r (r ^ 2 / t) = perfectParam r t := by
  rcases eq_or_ne t 0 with rfl | ht; · simp
  rcases eq_or_ne r 0 with rfl | hr; · simp
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hnum : 4 * (r ^ 2 / t) * r ^ 2 = (r ^ 2 / t ^ 2) * (4 * t * r ^ 2) := by field_simp
  have hden : (r ^ 2 / t) ^ 2 + r ^ 2 = (r ^ 2 / t ^ 2) * (t ^ 2 + r ^ 2) := by field_simp; ring
  rw [perfectParam_apply, perfectParam_apply, hnum, hden,
    mul_div_mul_left _ _ (div_ne_zero hr2 ht2)]

/-- `perfectParam r` is invariant under `t ↦ -(r ^ 2 / t)`. -/
theorem perfectParam_neg_inv_sq (r t : F) :
    perfectParam r (-(r ^ 2 / t)) = perfectParam r t := by
  rw [perfectParam_neg, perfectParam_inv_sq]

/-- For `ringChar F ≠ 2`, `r ≠ 0`, `t ≠ 0`, and `t ^ 2 + r ^ 2 ≠ 0`, `perfectParam r t ≠ 0`. -/
theorem perfectParam_ne_zero (hchar : ringChar F ≠ 2) {r t : F} (hr : r ≠ 0) (ht : t ≠ 0)
    (htr : t ^ 2 + r ^ 2 ≠ 0) : perfectParam r t ≠ 0 := by
  rw [perfectParam_apply]
  exact pow_ne_zero 2 (div_ne_zero
    (mul_ne_zero (mul_ne_zero (four_ne_zero_of_char_ne_two hchar) ht) (pow_ne_zero 2 hr)) htr)

/-- In characteristic `≠ 2` with `r ≠ 0` and `t ^ 2 + r ^ 2 ≠ 0`, `perfectParam r t = 4 * r ^ 2`
holds if and only if `t ^ 2 = r ^ 2`. -/
theorem perfectParam_eq_four_mul_sq_iff (hchar : ringChar F ≠ 2) {r t : F} (hr : r ≠ 0)
    (htr : t ^ 2 + r ^ 2 ≠ 0) :
    perfectParam r t = 4 * r ^ 2 ↔ t ^ 2 = r ^ 2 := by
  have h4r2 : 4 * r ^ 2 ≠ 0 := mul_ne_zero (four_ne_zero_of_char_ne_two hchar) (pow_ne_zero 2 hr)
  rw [perfectParam_apply, div_pow, div_eq_iff (pow_ne_zero 2 htr)]
  exact ⟨fun h ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (by linear_combination -h : 4 * r ^ 2 * (t ^ 2 - r ^ 2) ^ 2 = 0)).resolve_left h4r2)),
    fun h ↦ by linear_combination -4 * r ^ 2 * (t ^ 2 - r ^ 2) * h⟩

/-- Four-element fiber characterization of `perfectParam r` in characteristic `≠ 2`: for `r ≠ 0`,
`t₁ ≠ 0`, `t₁ ^ 2 + r ^ 2 ≠ 0`, and `t₂ ^ 2 + r ^ 2 ≠ 0`, `perfectParam r t₁ = perfectParam r t₂`
holds if and only if `t₂ ∈ {t₁, -t₁, r ^ 2 / t₁, -(r ^ 2 / t₁)}`. -/
theorem perfectParam_eq_iff (hchar : ringChar F ≠ 2) {r t₁ t₂ : F} (hr : r ≠ 0) (ht₁ : t₁ ≠ 0)
    (htr₁ : t₁ ^ 2 + r ^ 2 ≠ 0) (htr₂ : t₂ ^ 2 + r ^ 2 ≠ 0) :
    perfectParam r t₁ = perfectParam r t₂ ↔
      t₂ = t₁ ∨ t₂ = -t₁ ∨ t₂ = r ^ 2 / t₁ ∨ t₂ = -(r ^ 2 / t₁) := by
  have h4r2 : 4 * r ^ 2 ≠ 0 := mul_ne_zero (four_ne_zero_of_char_ne_two hchar) (pow_ne_zero 2 hr)
  constructor
  · intro heq
    rw [perfectParam_apply, perfectParam_apply, sq_eq_sq_iff_eq_or_eq_neg] at heq
    rcases heq with hpos | hneg
    · rw [div_eq_div_iff htr₁ htr₂] at hpos
      rcases mul_eq_zero.mp
          (by linear_combination hpos : 4 * r ^ 2 * (t₂ - t₁) * (t₁ * t₂ - r ^ 2) = 0) with
        hleft | hinv
      · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp hleft).resolve_left h4r2))
      · exact Or.inr (Or.inr (Or.inl (by rw [eq_div_iff ht₁, mul_comm]; exact sub_eq_zero.mp hinv)))
    · rw [← neg_div, div_eq_div_iff htr₁ htr₂] at hneg
      rcases mul_eq_zero.mp
          (by linear_combination hneg : 4 * r ^ 2 * (t₂ + t₁) * (t₁ * t₂ + r ^ 2) = 0) with
        hleft | hinv
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left
          ((mul_eq_zero.mp hleft).resolve_left h4r2)))
      · exact Or.inr (Or.inr (Or.inr (by rw [← neg_div, eq_div_iff ht₁]; linear_combination hinv)))
  · rintro (rfl | rfl | rfl | rfl)
    exacts [rfl, (perfectParam_neg r t₁).symm, (perfectParam_inv_sq r t₁).symm,
      (perfectParam_neg_inv_sq r t₁).symm]

private def perfectOrbitFinset [DecidableEq F] (c t : F) : Finset F :=
  {t, -t, c / t, -(c / t)}

private lemma mem_perfectOrbitFinset_iff [DecidableEq F] (c t s : F) :
    s ∈ perfectOrbitFinset c t ↔ s = t ∨ s = -t ∨ s = c / t ∨ s = -(c / t) := by
  simp [perfectOrbitFinset]

private lemma perfectOrbitFinset_admissible [DecidableEq F] {c t s : F} (hc : c ≠ 0)
    (ht : t ≠ 0) (htc : t ^ 2 + c ≠ 0) (hs : s ∈ perfectOrbitFinset c t) :
    s ≠ 0 ∧ s ^ 2 + c ≠ 0 ∧ (s ^ 2 = c ↔ t ^ 2 = c) := by
  rw [mem_perfectOrbitFinset_iff] at hs
  have hinv_add : (c / t) ^ 2 + c = (c / t ^ 2) * (c + t ^ 2) := by field_simp
  have hinv_ne : (c / t) ^ 2 + c ≠ 0 := by
    rw [hinv_add]
    exact mul_ne_zero (div_ne_zero hc (pow_ne_zero 2 ht)) (by rwa [add_comm])
  have hinv_sq : (c / t) ^ 2 = c ↔ t ^ 2 = c := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 ht)]
    exact ⟨fun h ↦ (mul_right_cancel₀ hc (by linear_combination h)).symm,
      fun h ↦ by rw [h]; ring⟩
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨ht, htc, Iff.rfl⟩
  · exact ⟨neg_ne_zero.mpr ht, by simpa [neg_sq] using htc, by simp⟩
  · exact ⟨div_ne_zero hc ht, hinv_ne, hinv_sq⟩
  · exact ⟨neg_ne_zero.mpr (div_ne_zero hc ht), by simpa [neg_sq] using hinv_ne,
      by simpa [neg_sq] using hinv_sq⟩

private lemma card_perfectOrbitFinset [DecidableEq F] (hchar : ringChar F ≠ 2) {c t : F}
    (hc : c ≠ 0) (ht : t ≠ 0) (htc : t ^ 2 + c ≠ 0) :
    (perfectOrbitFinset c t).card = if t ^ 2 = c then 2 else 4 := by
  have h2 := two_ne_zero_of_char_ne_two hchar
  have ht_neg : t ≠ -t := fun h ↦
    h2 ((mul_eq_zero.mp (by linear_combination h : 2 * t = 0)).resolve_right ht)
  split_ifs with hsq
  · have hdiv : c / t = t := by rw [← hsq, sq, mul_div_cancel_right₀ t ht]
    have hset : perfectOrbitFinset c t = {t, -t} := by
      ext s; simp only [mem_perfectOrbitFinset_iff, hdiv, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hset, Finset.card_pair ht_neg]
  · have h13 : t ≠ c / t := fun h ↦ hsq (by rw [eq_div_iff ht] at h; linear_combination h)
    have h14 : t ≠ -(c / t) := fun h ↦ htc (by
      rw [← neg_div, eq_div_iff ht] at h; linear_combination h)
    have h23 : -t ≠ c / t := fun h ↦ htc (by
      rw [eq_div_iff ht] at h; linear_combination -h)
    have h24 : -t ≠ -(c / t) := fun h ↦ h13 (neg_inj.mp h)
    have hct : c / t ≠ 0 := div_ne_zero hc ht
    have h34 : c / t ≠ -(c / t) := fun h ↦
      h2 ((mul_eq_zero.mp (by linear_combination h : 2 * (c / t) = 0)).resolve_right hct)
    simp only [perfectOrbitFinset]
    rw [Finset.card_insert_of_notMem (by simp [ht_neg, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]

private lemma card_eq_mul_card_image_of_fiber {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) {k : ℕ}
    (hfib : ∀ y ∈ s.image f, (s.filter (fun x ↦ f x = y)).card = k) :
    s.card = k * (s.image f).card := by
  classical
  have hbiU : (s.image f).biUnion (fun y ↦ s.filter (fun x ↦ f x = y)) = s := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦ ⟨f x, ⟨x, hx, rfl⟩, hx, rfl⟩⟩
  have hdisj : ((s.image f : Finset β) : Set β).PairwiseDisjoint
      (fun y ↦ s.filter (fun x ↦ f x = y)) := fun y₁ _ y₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    exact fun x h₁ h₂ ↦ hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  conv_lhs => rw [← hbiU]
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib, Finset.sum_const,
    smul_eq_mul, mul_comm]

end PerfectParam

/-! ### 2. Explicit Circular Point Set Construction (`generalRatCircleSet`) -/

section GeneralRatCircleSet

variable {F : Type*} [Field F]

/-- Circle point `paramNeTwo M.1 M.2 r ((s ^ 2 - r ^ 2) / (2 * s * r))` associated to a parameter
`s : F`. -/
def generalParamPt (M : F × F) (r s : F) : F × F :=
  paramNeTwo M.1 M.2 r ((s ^ 2 - r ^ 2) / (2 * s * r))

theorem generalParamPt_def (M : F × F) (r s : F) :
    generalParamPt M r s = paramNeTwo M.1 M.2 r ((s ^ 2 - r ^ 2) / (2 * s * r)) := rfl

@[simp, grind =] theorem generalParamPt_apply (M : F × F) (r s : F) :
    generalParamPt M r s = paramNeTwo M.1 M.2 r ((s ^ 2 - r ^ 2) / (2 * s * r)) := rfl

/-- Explicit circular point set on `circle M r` consisting of `(M.1, M.2 + r)` together with all
points `generalParamPt M r s` for admissible `s ∈ (⊥ : Subfield F)`. -/
def generalRatCircleSet (M : F × F) (r : F) : Set (F × F) :=
  insert (M.1, M.2 + r)
    {P | ∃ s : (⊥ : Subfield F), (s : F) ≠ 0 ∧ (s : F) ^ 2 + r ^ 2 ≠ 0 ∧ generalParamPt M r s = P}

theorem generalRatCircleSet_def (M : F × F) (r : F) :
    generalRatCircleSet M r =
      insert (M.1, M.2 + r)
        {P | ∃ s : (⊥ : Subfield F),
          (s : F) ≠ 0 ∧ (s : F) ^ 2 + r ^ 2 ≠ 0 ∧ generalParamPt M r s = P} := rfl

@[simp, grind =] theorem mem_generalRatCircleSet_iff (M : F × F) (r : F) (P : F × F) :
    P ∈ generalRatCircleSet M r ↔
      P = (M.1, M.2 + r) ∨
        ∃ s : (⊥ : Subfield F),
          (s : F) ≠ 0 ∧ (s : F) ^ 2 + r ^ 2 ≠ 0 ∧ generalParamPt M r s = P := Iff.rfl

private lemma generalParam_sq_add_one_eq (hchar : ringChar F ≠ 2) {r s : F} (hr : r ≠ 0)
    (hs : s ≠ 0) :
    ((s ^ 2 - r ^ 2) / (2 * s * r)) ^ 2 + 1 = (s ^ 2 + r ^ 2) ^ 2 / (2 * s * r) ^ 2 := by
  have h2sr : 2 * s * r ≠ 0 := mul_ne_zero (mul_ne_zero (two_ne_zero_of_char_ne_two hchar) hs) hr
  rw [div_pow, div_add_one (pow_ne_zero 2 h2sr)]; congr 1; ring

/-- For admissible `s` (`s ≠ 0`, `s ^ 2 + r ^ 2 ≠ 0`) with `ringChar F ≠ 2` and `r ≠ 0`, the
secant parameter `(s ^ 2 - r ^ 2) / (2 * s * r)` satisfies `u ^ 2 + 1 ≠ 0`. -/
theorem generalParam_sq_add_one_ne_zero (hchar : ringChar F ≠ 2) {r s : F} (hr : r ≠ 0)
    (hs : s ≠ 0) (hsr : s ^ 2 + r ^ 2 ≠ 0) :
    ((s ^ 2 - r ^ 2) / (2 * s * r)) ^ 2 + 1 ≠ 0 := by
  rw [generalParam_sq_add_one_eq hchar hr hs]
  exact div_ne_zero (pow_ne_zero 2 hsr)
    (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (two_ne_zero_of_char_ne_two hchar) hs) hr))

/-- Every admissible `generalParamPt M r s` lies on `circle M r`. -/
theorem generalParamPt_mem_circle (hchar : ringChar F ≠ 2) (M : F × F) {r s : F} (hr : r ≠ 0)
    (hs : s ≠ 0) (hsr : s ^ 2 + r ^ 2 ≠ 0) : generalParamPt M r s ∈ circle M r :=
  paramNeTwo_mem_circle (generalParam_sq_add_one_ne_zero hchar hr hs hsr)

/-- Every admissible `generalParamPt M r s` is distinct from the north pole `(M.1, M.2 + r)`. -/
theorem generalParamPt_ne_north (hchar : ringChar F ≠ 2) (M : F × F) {r s : F} (hr : r ≠ 0)
    (hs : s ≠ 0) (hsr : s ^ 2 + r ^ 2 ≠ 0) : generalParamPt M r s ≠ (M.1, M.2 + r) :=
  paramNeTwo_ne_north hchar hr (generalParam_sq_add_one_ne_zero hchar hr hs hsr)

/-- The squared distance from `generalParamPt M r s` to `(M.1, M.2 + r)` equals
`perfectParam r s`. -/
theorem sqDist_generalParamPt_north (hchar : ringChar F ≠ 2) (M : F × F) {r s : F} (hr : r ≠ 0)
    (hs : s ≠ 0) (hsr : s ^ 2 + r ^ 2 ≠ 0) :
    sqDist (generalParamPt M r s) (M.1, M.2 + r) = perfectParam r s := by
  have h2 := two_ne_zero_of_char_ne_two hchar
  have hu := generalParam_sq_add_one_ne_zero hchar hr hs hsr
  rw [generalParamPt_apply, sqDist_paramNeTwo_north M.1 M.2 r hu,
    generalParam_sq_add_one_eq hchar hr hs, perfectParam_apply]
  field_simp; ring

/-- Algebraic factorization of `sqDist (generalParamPt M r s₁) (generalParamPt M r s₂)` in terms of
`perfectParam` and `r ^ 2`. -/
theorem sqDist_generalParamPt (hchar : ringChar F ≠ 2) (M : F × F) {r s₁ s₂ : F} (hr : r ≠ 0)
    (hs₁ : s₁ ≠ 0) (hsr₁ : s₁ ^ 2 + r ^ 2 ≠ 0) (hs₂ : s₂ ≠ 0) (hsr₂ : s₂ ^ 2 + r ^ 2 ≠ 0) :
    sqDist (generalParamPt M r s₁) (generalParamPt M r s₂) =
      perfectParam r s₁ * perfectParam r s₂ *
        ((s₁ ^ 2 - r ^ 2) / (4 * s₁ * r ^ 2) - (s₂ ^ 2 - r ^ 2) / (4 * s₂ * r ^ 2)) ^ 2 := by
  have h2 := two_ne_zero_of_char_ne_two hchar
  have h4 := four_ne_zero_of_char_ne_two hchar
  have hu₁ := generalParam_sq_add_one_ne_zero hchar hr hs₁ hsr₁
  have hu₂ := generalParam_sq_add_one_ne_zero hchar hr hs₂ hsr₂
  rw [generalParamPt_apply, generalParamPt_apply, sqDist_paramNeTwo M.1 M.2 r hu₁ hu₂,
    generalParam_sq_add_one_eq hchar hr hs₁, generalParam_sq_add_one_eq hchar hr hs₂,
    perfectParam_apply, perfectParam_apply]
  field_simp; ring

/-- Two admissible parameters `s₁, s₂` yield the same `generalParamPt M r` point if and only if
`s₂ = s₁` or `s₂ = -(r ^ 2 / s₁)`. -/
theorem generalParamPt_eq_iff (hchar : ringChar F ≠ 2) (M : F × F) {r s₁ s₂ : F} (hr : r ≠ 0)
    (hs₁ : s₁ ≠ 0) (hsr₁ : s₁ ^ 2 + r ^ 2 ≠ 0) (hs₂ : s₂ ≠ 0) (hsr₂ : s₂ ^ 2 + r ^ 2 ≠ 0) :
    generalParamPt M r s₁ = generalParamPt M r s₂ ↔ s₂ = s₁ ∨ s₂ = -(r ^ 2 / s₁) := by
  have h2 := two_ne_zero_of_char_ne_two hchar
  have hu₁ := generalParam_sq_add_one_ne_zero hchar hr hs₁ hsr₁
  have hu₂ := generalParam_sq_add_one_ne_zero hchar hr hs₂ hsr₂
  have h2s₁r : 2 * s₁ * r ≠ 0 := mul_ne_zero (mul_ne_zero h2 hs₁) hr
  have h2s₂r : 2 * s₂ * r ≠ 0 := mul_ne_zero (mul_ne_zero h2 hs₂) hr
  constructor
  · intro hpt
    have hueq := paramNeTwo_injOn hchar hr hu₁ hu₂ hpt
    rw [div_eq_div_iff h2s₁r h2s₂r] at hueq
    rcases mul_eq_zero.mp
        (by linear_combination -hueq : 2 * r * (s₂ - s₁) * (s₁ * s₂ + r ^ 2) = 0) with hleft | hinv
    · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp hleft).resolve_left (mul_ne_zero h2 hr)))
    · exact Or.inr (by rw [← neg_div, eq_div_iff hs₁]; linear_combination hinv)
  · rintro (rfl | rfl)
    · rfl
    · rw [generalParamPt_apply, generalParamPt_apply]; congr 1; field_simp; ring

/-- Whenever `ringChar F ≠ 2`, `r ≠ 0`, and `r ^ 2 ∈ (⊥ : Subfield F)`, `generalRatCircleSet M r`
is a circular point set on `circle M r`. -/
theorem isCircularPointSet_generalRatCircleSet (hchar : ringChar F ≠ 2) (M : F × F) {r : F}
    (hr : r ≠ 0) (hr2 : r ^ 2 ∈ (⊥ : Subfield F)) :
    IsCircularPointSet M r (generalRatCircleSet M r) := by
  have hperf_sq : ∀ s : (⊥ : Subfield F), IsPrimeSquare (perfectParam r (s : F)) := fun s ↦ by
    rw [perfectParam_apply]
    exact isPrimeSquare_sq_of_mem_bot
      (div_mem (mul_mem (mul_mem (ofNat_mem (⊥ : Subfield F) 4) s.prop) hr2)
        (add_mem (pow_mem s.prop 2) hr2))
  rw [isCircularPointSet_def]
  refine ⟨fun P hP Q hQ ↦ ?_, fun P hP ↦ ?_⟩
  · rw [mem_generalRatCircleSet_iff] at hP hQ
    rcases hP with rfl | ⟨s₁, hs₁, hsr₁, rfl⟩ <;> rcases hQ with rfl | ⟨s₂, hs₂, hsr₂, rfl⟩
    · exact hasRationalSqDist_self _
    · rw [hasRationalSqDist_comm, hasRationalSqDist_def,
        sqDist_generalParamPt_north hchar M hr hs₂ hsr₂]; exact hperf_sq s₂
    · rw [hasRationalSqDist_def, sqDist_generalParamPt_north hchar M hr hs₁ hsr₁]; exact hperf_sq s₁
    · rw [hasRationalSqDist_def, sqDist_generalParamPt hchar M hr hs₁ hsr₁ hs₂ hsr₂]
      have hterm : ∀ s : (⊥ : Subfield F),
          ((s : F) ^ 2 - r ^ 2) / (4 * (s : F) * r ^ 2) ∈ (⊥ : Subfield F) := fun s ↦
        div_mem (sub_mem (pow_mem s.prop 2) hr2)
          (mul_mem (mul_mem (ofNat_mem (⊥ : Subfield F) 4) s.prop) hr2)
      exact ((hperf_sq s₁).mul (hperf_sq s₂)).mul
        (isPrimeSquare_sq_of_mem_bot (sub_mem (hterm s₁) (hterm s₂)))
  · rw [mem_generalRatCircleSet_iff] at hP
    rcases hP with rfl | ⟨s, hs, hsr, rfl⟩
    exacts [add_radius_snd_mem_circle M r, generalParamPt_mem_circle hchar M hr hs hsr]

end GeneralRatCircleSet

/-! ### 3. Prime-Subfield Admissible Counts and Cardinality of `generalRatCircleSet` -/

section GeneralRatCircleSetCard

private lemma finiteField_isSquare_mul_iff {K : Type*} [Field K] [Finite K]
    (hchar : ringChar K ≠ 2) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSquare (a * b) ↔ (IsSquare a ↔ IsSquare b) := by
  let _ : Fintype K := Fintype.ofFinite K
  have hm : 2 * (Fintype.card K / 2) = Fintype.card K - 1 :=
    Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two hchar)
  have hunit : ∀ {x : K} (hx : x ≠ 0), IsSquare x ↔ IsSquare (Units.mk0 x hx) := fun {x} hx ↦
    ⟨fun ⟨y, hy⟩ ↦ ⟨Units.mk0 y (fun h0 ↦ hx (by rw [h0, mul_zero] at hy; exact hy)),
        Units.ext hy⟩,
      fun ⟨u, hu⟩ ↦ ⟨(u : K), by simpa using congrArg Units.val hu⟩⟩
  let ua := Units.mk0 a ha; let ub := Units.mk0 b hb
  have hdich : ∀ w : Kˣ, w ^ (Fintype.card K / 2) = 1 ∨ w ^ (Fintype.card K / 2) = -1 := fun w ↦ by
    have hsq1 : ((w ^ (Fintype.card K / 2) : Kˣ) : K) ^ 2 = 1 := by
      push_cast; rw [← pow_mul, mul_comm, hm]
      exact FiniteField.pow_card_sub_one_eq_one (w : K) w.ne_zero
    rcases sq_eq_one_iff.mp hsq1 with h1 | h1
    exacts [Or.inl (Units.ext h1), Or.inr (Units.ext h1)]
  have hne : (-1 : Kˣ) ≠ 1 := fun h ↦
    Ring.neg_one_ne_one_of_char_ne_two hchar (congrArg Units.val h)
  have huab : Units.mk0 (a * b) (mul_ne_zero ha hb) = ua * ub := Units.ext rfl
  rw [hunit ha, hunit hb, hunit (mul_ne_zero ha hb), huab,
    FiniteField.unit_isSquare_iff hchar ua, FiniteField.unit_isSquare_iff hchar ub,
    FiniteField.unit_isSquare_iff hchar (ua * ub), mul_pow]
  rcases hdich ua with hu | hu <;> rcases hdich ub with hv | hv <;> simp [hu, hv, hne]

private lemma card_admissible_finset {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hchar : ringChar K ≠ 2) {c : K} (hc : c ≠ 0) :
    (Finset.univ.filter (fun s : K ↦ s ≠ 0 ∧ s ^ 2 + c ≠ 0)).card =
      @ite ℕ (IsSquare (-c)) (Classical.propDecidable _)
        (Fintype.card K - 3) (Fintype.card K - 1) := by
  classical
  have h2 := two_ne_zero_of_char_ne_two hchar
  let A := Finset.univ.filter (fun s : K ↦ s ≠ 0 ∧ s ^ 2 + c ≠ 0)
  let Z := Finset.univ.filter (fun s : K ↦ s ^ 2 + c = 0)
  have h0Z : (0 : K) ∉ Z := by simp [Z, hc]
  have hdisj : Disjoint A (insert (0 : K) Z) := by
    rw [Finset.disjoint_left]
    intro s hsA hsZ
    rcases Finset.mem_insert.mp hsZ with rfl | hsZ'
    · exact (Finset.mem_filter.mp hsA).2.1 rfl
    · exact (Finset.mem_filter.mp hsA).2.2 (Finset.mem_filter.mp hsZ').2
  have hunion : A ∪ insert (0 : K) Z = Finset.univ := by
    ext s; simp only [A, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_univ, true_and]; tauto
  have htot : A.card + (Z.card + 1) = Fintype.card K := by
    rw [← Finset.card_insert_of_notMem h0Z, ← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_univ]
  change A.card = _
  split_ifs with hsq
  · rcases hsq with ⟨w, hw⟩
    have hw2 : w ^ 2 + c = 0 := by linear_combination -hw
    have hw0 : w ≠ 0 := fun h0 ↦ hc (by rw [h0, zero_pow two_ne_zero, zero_add] at hw2; exact hw2)
    have hwne : w ≠ -w := fun h ↦
      h2 ((mul_eq_zero.mp (by linear_combination h : 2 * w = 0)).resolve_right hw0)
    have hZeq : Z = {w, -w} := by
      ext s; simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun hs ↦ sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination hs - hw2),
        by rintro (rfl | rfl); exacts [hw2, by simpa [neg_sq] using hw2]⟩
    have hZcard : Z.card = 2 := by rw [hZeq, Finset.card_pair hwne]
    omega
  · have hZeq : Z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun s hs ↦
      hsq ⟨s, by linear_combination -(Finset.mem_filter.mp hs).2⟩
    have hZcard : Z.card = 0 := by rw [hZeq, Finset.card_empty]
    omega

private lemma prime_and_odd_of_three_lt_char {F : Type*} [Field F] (hp : 3 < ringChar F) :
    Nat.Prime (ringChar F) ∧ ringChar F % 2 = 1 := by
  set p := ringChar F
  have _ : CharP F p := ringChar.of_eq rfl
  rcases CharP.char_is_prime_or_zero F p with hprime | hzero
  · exact ⟨hprime, hprime.eq_two_or_odd.resolve_left (by omega)⟩
  · omega

private lemma isSquare_neg_r_sq_bot_iff {F : Type*} [Field F] (hp : 3 < ringChar F) {r : F}
    (hr : r ≠ 0) (hr2 : r ^ 2 ∈ (⊥ : Subfield F)) :
    IsSquare (-⟨r ^ 2, hr2⟩ : (⊥ : Subfield F)) ↔
      ((∃ t ∈ (⊥ : Subfield F), t ^ 2 + 1 = 0) ↔ r ∈ (⊥ : Subfield F)) := by
  set p := ringChar F
  obtain ⟨hprime, _⟩ := prime_and_odd_of_three_lt_char hp
  have _ : Fact p.Prime := ⟨hprime⟩
  have _ : CharP F p := ringChar.of_eq rfl
  have _ : Algebra (ZMod p) F := ZMod.algebra F p
  let e := Subfield.botEquivZMod F p
  have _ : Finite (⊥ : Subfield F) := Finite.of_equiv (ZMod p) e.symm.toEquiv
  have hchar_bot : ringChar (⊥ : Subfield F) ≠ 2 := by
    have _ : CharP (⊥ : Subfield F) p := Subfield.charP (⊥ : Subfield F) p
    rw [ringChar.eq (⊥ : Subfield F) p]; omega
  have hr2_bot_ne : (⟨r ^ 2, hr2⟩ : (⊥ : Subfield F)) ≠ 0 :=
    fun h ↦ pow_ne_zero 2 hr (congrArg Subtype.val h)
  have hmul : (-⟨r ^ 2, hr2⟩ : (⊥ : Subfield F)) = -1 * ⟨r ^ 2, hr2⟩ := by ring
  rw [hmul, finiteField_isSquare_mul_iff hchar_bot (neg_ne_zero.mpr one_ne_zero) hr2_bot_ne]
  have h1 : IsSquare (-1 : (⊥ : Subfield F)) ↔ ∃ t ∈ (⊥ : Subfield F), t ^ 2 + 1 = 0 := by
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨(u : F), u.prop, ?_⟩, fun ⟨t, ht_mem, ht⟩ ↦ ⟨⟨t, ht_mem⟩, ?_⟩⟩
    · have hu' : (-1 : F) = (u : F) * (u : F) := congrArg Subtype.val hu
      linear_combination -hu'
    · apply Subtype.ext; change (-1 : F) = t * t; linear_combination -ht
  have h2 : IsSquare (⟨r ^ 2, hr2⟩ : (⊥ : Subfield F)) ↔ r ∈ (⊥ : Subfield F) := by
    rw [← isPrimeSquare_sq_iff_mem_bot r, isPrimeSquare_def]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, by simpa [sq] using (congrArg Subtype.val hu).symm⟩,
      fun ⟨u, hu⟩ ↦ ⟨u, Subtype.ext (by simpa [sq] using hu.symm)⟩⟩
  rw [h1, h2]

private lemma generalRatCircleSet_card_of_three_lt_char_aux {F : Type*} [Field F]
    (hp : 3 < ringChar F) (M : F × F) {r : F} (hr : r ≠ 0) (hr2 : r ^ 2 ∈ (⊥ : Subfield F)) :
    Cardinal.mk (generalRatCircleSet M r) =
      @ite Cardinal (IsSquare (-⟨r ^ 2, hr2⟩ : (⊥ : Subfield F))) (Classical.propDecidable _)
        ↑((ringChar F - 1) / 2) ↑((ringChar F + 1) / 2) := by
  classical
  obtain ⟨hprime, hodd⟩ := prime_and_odd_of_three_lt_char hp
  set p := ringChar F
  have hchar2 : ringChar F ≠ 2 := by omega
  have _ : Fact p.Prime := ⟨hprime⟩
  have _ : CharP F p := ringChar.of_eq rfl
  have _ : Algebra (ZMod p) F := ZMod.algebra F p
  let e := Subfield.botEquivZMod F p
  let _ : Fintype (⊥ : Subfield F) := Fintype.ofEquiv (ZMod p) e.symm.toEquiv
  have hcard_bot : Fintype.card (⊥ : Subfield F) = p := by
    rw [Fintype.card_congr e.toEquiv, ZMod.card]
  have hchar_bot : ringChar (⊥ : Subfield F) ≠ 2 := by
    have _ : CharP (⊥ : Subfield F) p := Subfield.charP (⊥ : Subfield F) p
    rw [ringChar.eq (⊥ : Subfield F) p]; omega
  let r2b : (⊥ : Subfield F) := ⟨r ^ 2, hr2⟩
  have hr2b0 : r2b ≠ 0 := fun h ↦ pow_ne_zero 2 hr (congrArg Subtype.val h)
  let A : Finset (⊥ : Subfield F) := Finset.univ.filter (fun s ↦ s ≠ 0 ∧ s ^ 2 + r2b ≠ 0)
  have hA_mem : ∀ s : (⊥ : Subfield F), s ∈ A ↔ (s : F) ≠ 0 ∧ (s : F) ^ 2 + r ^ 2 ≠ 0 := fun s ↦ by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Ne, Subtype.ext_iff]; rfl
  let B : Finset (F × F) := A.image (fun s : (⊥ : Subfield F) ↦ generalParamPt M r (s : F))
  have hnorth : (M.1, M.2 + r) ∉ B := by
    rintro hm; rcases Finset.mem_image.mp hm with ⟨s, hsA, hpt⟩
    obtain ⟨hs0, hsr0⟩ := (hA_mem s).mp hsA
    exact generalParamPt_ne_north hchar2 M hr hs0 hsr0 hpt
  have hset_eq : generalRatCircleSet M r =
      ((insert (M.1, M.2 + r) B : Finset (F × F)) : Set (F × F)) := by
    ext P
    simp only [mem_generalRatCircleSet_iff, Finset.coe_insert, Set.mem_insert_iff,
      Finset.mem_coe, B, Finset.mem_image]
    exact or_congr Iff.rfl (exists_congr fun s ↦ by rw [hA_mem, and_assoc])
  have hfib_card : ∀ P ∈ B,
      (A.filter (fun s : (⊥ : Subfield F) ↦ generalParamPt M r (s : F) = P)).card = 2 := by
    intro P hPB
    rcases Finset.mem_image.mp hPB with ⟨s₀, hs₀A, rfl⟩
    obtain ⟨hs₀_ne, hs₀_add⟩ := (Finset.mem_filter.mp hs₀A).2
    obtain ⟨hs₀0, hsr₀0⟩ := (hA_mem s₀).mp hs₀A
    let s₁ : (⊥ : Subfield F) := -(r2b / s₀)
    have hs₁_coe : (s₁ : F) = -(r ^ 2 / (s₀ : F)) := rfl
    have hs₁A : s₁ ∈ A := by
      have hadm := perfectOrbitFinset_admissible hr2b0 hs₀_ne hs₀_add
        (mem_perfectOrbitFinset_iff r2b s₀ s₁ |>.mpr (Or.inr (Or.inr (Or.inr rfl))))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadm.1, hadm.2.1⟩
    have hsne : s₀ ≠ s₁ := fun h ↦ hs₀_add (by
      change s₀ = -(r2b / s₀) at h; rw [← neg_div, eq_div_iff hs₀_ne] at h; linear_combination h)
    have hfilt : A.filter (fun s : (⊥ : Subfield F) ↦
        generalParamPt M r (s : F) = generalParamPt M r (s₀ : F)) = {s₀, s₁} := by
      ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hsA, hpt⟩ ↦ ?_, ?_⟩
      · obtain ⟨hs0, hsr0⟩ := (hA_mem s).mp hsA
        rcases (generalParamPt_eq_iff hchar2 M hr hs₀0 hsr₀0 hs0 hsr0).mp hpt.symm with h | h
        exacts [Or.inl (Subtype.ext h), Or.inr (Subtype.ext (h.trans hs₁_coe.symm))]
      · rintro (rfl | rfl)
        · exact ⟨hs₀A, rfl⟩
        · obtain ⟨hs₁0, hsr₁0⟩ := (hA_mem s₁).mp hs₁A
          exact ⟨hs₁A, ((generalParamPt_eq_iff hchar2 M hr hs₀0 hsr₀0 hs₁0 hsr₁0).mpr
            (Or.inr hs₁_coe)).symm⟩
    rw [hfilt, Finset.card_pair hsne]
  have h2B : A.card = 2 * B.card := card_eq_mul_card_image_of_fiber A _ hfib_card
  have hAcard := card_admissible_finset hchar_bot hr2b0
  rw [hcard_bot] at hAcard; change A.card = _ at hAcard
  have hmk : Cardinal.mk ((insert (M.1, M.2 + r) B : Finset (F × F)) : Set (F × F)) =
      ↑(insert (M.1, M.2 + r) B).card := Cardinal.mk_coe_finset
  rw [hset_eq, hmk, Finset.card_insert_of_notMem hnorth]
  split_ifs with hsq
  · rw [ite_eq_left hsq] at hAcard
    exact congrArg Nat.cast (by omega : B.card + 1 = (p - 1) / 2)
  · rw [ite_eq_right hsq] at hAcard
    exact congrArg Nat.cast (by omega : B.card + 1 = (p + 1) / 2)

/-- Exact cardinality of `generalRatCircleSet M r` in finite characteristic `3 < ringChar F` when
`r ≠ 0` and `r ^ 2 ∈ (⊥ : Subfield F)`. -/
theorem cardinal_generalRatCircleSet_of_three_lt_char {F : Type*} [Field F] (hp : 3 < ringChar F)
    (M : F × F) {r : F} (hr : r ≠ 0) (hr2 : r ^ 2 ∈ (⊥ : Subfield F)) :
    ((¬ ∃ t ∈ (⊥ : Subfield F), t ^ 2 + 1 = 0) → r ∈ (⊥ : Subfield F) →
      Cardinal.mk (generalRatCircleSet M r) = ↑((ringChar F + 1) / 2)) ∧
    ((¬ ∃ t ∈ (⊥ : Subfield F), t ^ 2 + 1 = 0) → r ∉ (⊥ : Subfield F) →
      Cardinal.mk (generalRatCircleSet M r) = ↑((ringChar F - 1) / 2)) ∧
    ((∃ t ∈ (⊥ : Subfield F), t ^ 2 + 1 = 0) → r ∈ (⊥ : Subfield F) →
      Cardinal.mk (generalRatCircleSet M r) = ↑((ringChar F - 1) / 2)) ∧
    ((∃ t ∈ (⊥ : Subfield F), t ^ 2 + 1 = 0) → r ∉ (⊥ : Subfield F) →
      Cardinal.mk (generalRatCircleSet M r) = ↑((ringChar F + 1) / 2)) := by
  have haux := generalRatCircleSet_card_of_three_lt_char_aux hp M hr hr2
  have hiff := isSquare_neg_r_sq_bot_iff hp hr hr2
  exact ⟨fun hnt hr_mem ↦ by
      rw [haux, ite_eq_right (fun h ↦ hnt ((hiff.mp h).mpr hr_mem))],
    fun hnt hr_nmem ↦ by rw [haux, ite_eq_left (hiff.mpr (iff_of_false hnt hr_nmem))],
    fun ht hr_mem ↦ by rw [haux, ite_eq_left (hiff.mpr (iff_of_true ht hr_mem))],
    fun ht hr_nmem ↦ by rw [haux, ite_eq_right (fun h ↦ hr_nmem ((hiff.mp h).mp ht))]⟩

/-- In characteristic zero, for any `r ≠ 0` with `r ^ 2 ∈ (⊥ : Subfield F)`, `generalRatCircleSet`
has countably infinite cardinality `Cardinal.aleph0` (including when `-r ^ 2` is a rational
square). -/
theorem cardinal_generalRatCircleSet_of_charZero {F : Type*} [Field F] [CharZero F]
    (M : F × F) {r : F} (hr : r ≠ 0) (hr2 : r ^ 2 ∈ (⊥ : Subfield F)) :
    Cardinal.mk (generalRatCircleSet M r) = Cardinal.aleph0 := by
  have hchar2 : ringChar F ≠ 2 := by rw [ringChar.eq_zero]; decide
  let e := Subfield.botEquivRat F
  have _ : Countable (⊥ : Subfield F) := Countable.of_equiv ℚ e.symm.toEquiv
  have hcnt : (generalRatCircleSet M r).Countable := by
    rw [generalRatCircleSet_def]
    refine Set.Countable.insert _ (Set.Countable.mono ?_
      (Set.countable_range (fun s : (⊥ : Subfield F) ↦ generalParamPt M r (s : F))))
    rintro P ⟨s, -, -, rfl⟩; exact ⟨s, rfl⟩
  let q₀ : ℚ := e ⟨r ^ 2, hr2⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt |q₀|
  let N : ℕ := N₀ + 1
  have hN1 : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N₀)
  have hNgt : |q₀| < (N : ℚ) := lt_trans hN₀ (by exact_mod_cast Nat.lt_succ_self N₀)
  have hNsq : |q₀| < (N : ℚ) ^ 2 := lt_of_lt_of_le hNgt (by nlinarith)
  have hneg_q₀ : -q₀ ≤ |q₀| := neg_le_abs q₀
  let sNat : ℕ → (⊥ : Subfield F) := fun k ↦ ((N + k : ℕ) : (⊥ : Subfield F))
  have hs_adm : ∀ k : ℕ, ((sNat k : (⊥ : Subfield F)) : F) ≠ 0 ∧
      ((sNat k : (⊥ : Subfield F)) : F) ^ 2 + r ^ 2 ≠ 0 := fun k ↦ by
    have hcoe : ((sNat k : (⊥ : Subfield F)) : F) = ((N + k : ℕ) : F) := rfl
    refine ⟨by rw [hcoe]; exact Nat.cast_ne_zero.mpr (by omega), fun h0 ↦ ?_⟩
    have hrat : ((N + k : ℕ) : ℚ) ^ 2 + q₀ = 0 := by
      simpa [sNat, q₀, map_add, map_pow, map_natCast] using
        congrArg e (Subtype.ext h0 : sNat k ^ 2 + ⟨r ^ 2, hr2⟩ = 0)
    have hge : (N : ℚ) ≤ ((N + k : ℕ) : ℚ) := by exact_mod_cast Nat.le_add_right N k
    nlinarith
  have hinj : Function.Injective (fun k : ℕ ↦
      (⟨generalParamPt M r (sNat k : F),
        Or.inr ⟨sNat k, (hs_adm k).1, (hs_adm k).2, rfl⟩⟩ : ↥(generalRatCircleSet M r))) := by
    intro j k hjk
    have hpt := congrArg Subtype.val hjk
    rcases (generalParamPt_eq_iff hchar2 M hr (hs_adm j).1 (hs_adm j).2
        (hs_adm k).1 (hs_adm k).2).mp hpt with heq | hinv
    · have hjk' : N + k = N + j := Nat.cast_injective (heq : ((N + k : ℕ) : F) = ((N + j : ℕ) : F))
      omega
    · exfalso
      have hmul0 : ((sNat j : (⊥ : Subfield F)) : F) * ((sNat k : (⊥ : Subfield F)) : F) +
          r ^ 2 = 0 := by rw [← neg_div, eq_div_iff (hs_adm j).1] at hinv; linear_combination hinv
      have hrat : ((N + j : ℕ) : ℚ) * ((N + k : ℕ) : ℚ) + q₀ = 0 := by
        simpa [sNat, q₀, map_add, map_mul, map_natCast] using
          congrArg e (Subtype.ext hmul0 : sNat j * sNat k + ⟨r ^ 2, hr2⟩ = 0)
      have hge_j : (N : ℚ) ≤ ((N + j : ℕ) : ℚ) := by exact_mod_cast Nat.le_add_right N j
      have hge_k : (N : ℚ) ≤ ((N + k : ℕ) : ℚ) := by exact_mod_cast Nat.le_add_right N k
      nlinarith
  exact le_antisymm hcnt.le_aleph0 (Cardinal.aleph0_le_mk_iff.mpr (Infinite.of_injective _ hinj))

end GeneralRatCircleSetCard

/-! ### 4. Upper Bounds, Universal Existence, and General C-Maximal Classification -/

section GeneralCMaximal

private lemma cardinal_le_two_of_not_three_le {α : Type*} {S : Set α}
    (h : ¬ (3 : Cardinal) ≤ Cardinal.mk S) : Cardinal.mk S ≤ 2 := by
  rw [not_le] at h
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (lt_trans h (by simp))
  rw [hn] at h ⊢
  have hn3 : n < 3 := by exact_mod_cast h
  exact_mod_cast (by omega : n ≤ 2)

private lemma exists_three_of_three_le_cardinal {α : Type*} {S : Set α}
    (h : (3 : Cardinal) ≤ Cardinal.mk S) :
    ∃ P₁ ∈ S, ∃ P₂ ∈ S, ∃ P₃ ∈ S, P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₂ ≠ P₃ := by
  have hne : S.Nonempty := by
    by_contra h0; rw [Set.not_nonempty_iff_eq_empty] at h0; subst h0; simp at h
  rcases hne with ⟨P₁, hP₁⟩
  obtain ⟨⟨P₂, hP₂⟩, h12, _⟩ := Cardinal.exists_ne_ne_of_three_le h ⟨P₁, hP₁⟩ ⟨P₁, hP₁⟩
  obtain ⟨⟨P₃, hP₃⟩, h13, h23⟩ := Cardinal.exists_ne_ne_of_three_le h ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩
  exact ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, fun e ↦ h12 (Subtype.ext e.symm),
    fun e ↦ h13 (Subtype.ext e.symm), fun e ↦ h23 (Subtype.ext e.symm)⟩

private lemma exists_isCMaximalCircularPointSet_of_cardinal_le_nat {F : Type*} [Field F]
    (M : F × F) (r : F) {B : ℕ}
    (hB : ∀ T : Set (F × F), IsCircularPointSet M r T → Cardinal.mk T ≤ B) :
    ∃ S : Set (F × F), IsCMaximalCircularPointSet M r S := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ T : Set (F × F), IsEMaximalCircularPointSet M r T ∧
    Cardinal.mk T = n
  obtain ⟨T₀, hT₀⟩ := exists_isEMaximalCircularPointSet M r
  obtain ⟨n₀, hn₀⟩ := Cardinal.lt_aleph0.mp
    (lt_of_le_of_lt (hB T₀ hT₀.1) Cardinal.natCast_lt_aleph0)
  have hn₀B : n₀ ≤ B := by have hle := hB T₀ hT₀.1; rw [hn₀] at hle; exact_mod_cast hle
  obtain ⟨S, hSe, hScard⟩ := Nat.findGreatest_spec (P := P) hn₀B ⟨T₀, hT₀, hn₀⟩
  refine ⟨S, hSe, fun T hT ↦ ?_⟩
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp (lt_of_le_of_lt (hB T hT.1) Cardinal.natCast_lt_aleph0)
  have hmB : m ≤ B := by have hle := hB T hT.1; rw [hm] at hle; exact_mod_cast hle
  have hm_le : m ≤ Nat.findGreatest P B := Nat.le_findGreatest hmB ⟨T, hT, hm⟩
  rw [hm, hScard]
  exact_mod_cast hm_le

/-- In characteristic `≠ 2`, when `r ≠ 0` and `r ^ 2 ∉ (⊥ : Subfield F)`, every circular point set
on `circle M r` has cardinality at most `2`. -/
theorem cardinal_le_two_of_r_sq_notMem_bot {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    {M : F × F} {r : F} (hr : r ≠ 0) (hr2 : r ^ 2 ∉ (⊥ : Subfield F)) {T : Set (F × F)}
    (hT : IsCircularPointSet M r T) : Cardinal.mk T ≤ 2 :=
  cardinal_le_two_of_not_three_le fun h3 ↦
    hr2 (r_sq_mem_primeField_of_card_ge_three hchar hr hT h3)

private lemma zmod_three_eq_zero_or_one_or_neg_one :
    ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = -1 := by decide

private lemma isPrimeSquare_iff_zero_or_one_of_char_three {F : Type*} [Field F]
    (hchar : ringChar F = 3) {x : F} : IsPrimeSquare x ↔ x = 0 ∨ x = 1 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have _ : CharP F 3 := ringChar.of_eq hchar
  have _ : Algebra (ZMod 3) F := ZMod.algebra F 3
  let e := Subfield.botEquivZMod F 3
  rw [isPrimeSquare_def]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hy
    rcases zmod_three_eq_zero_or_one_or_neg_one (e y) with h0 | h1 | hm1
    · have hy0 : y = 0 := e.injective (h0.trans e.map_zero.symm)
      exact Or.inl (by rw [hy0]; simp)
    · have hy1 : y = 1 := e.injective (h1.trans e.map_one.symm)
      exact Or.inr (by rw [hy1]; simp)
    · have hym1 : y = -1 := e.injective (hm1.trans (by simp))
      exact Or.inr (by rw [hym1]; simp)
  · rcases h with rfl | rfl
    exacts [(isPrimeSquare_def (0 : F)).mp isPrimeSquare_zero,
      (isPrimeSquare_def (1 : F)).mp isPrimeSquare_one]

/-- In characteristic `3`, every circular point set on a circle of nonzero radius has cardinality
at most `2` (no three distinct points form a circular point set). -/
theorem cardinal_le_two_of_char_three {F : Type*} [Field F] (hchar : ringChar F = 3)
    {M : F × F} {r : F} (hr : r ≠ 0) {T : Set (F × F)} (hT : IsCircularPointSet M r T) :
    Cardinal.mk T ≤ 2 := by
  have hchar2 : ringChar F ≠ 2 := by omega
  have _ : CharP F 3 := ringChar.of_eq hchar
  have h4_1 : (4 : F) = 1 := by linear_combination (CharP.cast_eq_zero F 3 : (3 : F) = 0)
  refine cardinal_le_two_of_not_three_le fun h3 ↦ ?_
  obtain ⟨P₁, hP₁T, P₂, hP₂T, P₃, hP₃T, h12, h13, h23⟩ := exists_three_of_three_le_cardinal h3
  have hP₁ := hT.2 hP₁T; have hP₂ := hT.2 hP₂T; have hP₃ := hT.2 hP₃T
  have hperf : IsPerfectDistance M r (sqDist P₁ P₂) := by
    rw [isPerfectDistance_iff]
    exact ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, h12, h13, h23, rfl,
      hT.1 hP₁T hP₂T, hT.1 hP₁T hP₃T, hT.1 hP₂T hP₃T⟩
  have hq12_eq : sqDist P₁ P₂ = 1 :=
    ((isPrimeSquare_iff_zero_or_one_of_char_three hchar).mp hperf.isPrimeSquare).resolve_left
      (sqDist_ne_zero_of_mem_circle hchar2 hr hP₁ hP₂ h12)
  have hq13_eq : sqDist P₁ P₃ = 1 :=
    ((isPrimeSquare_iff_zero_or_one_of_char_three hchar).mp
      ((hasRationalSqDist_def _ _).mp (hT.1 hP₁T hP₃T))).resolve_left
      (sqDist_ne_zero_of_mem_circle hchar2 hr hP₁ hP₃ h13)
  have hperf1 : IsPerfectDistance M r 1 := hq12_eq ▸ hperf
  have hacp := hasAlgCircleProp_of_isPerfectDistance hchar2 hr hperf1
  rw [hasAlgCircleProp_def] at hacp
  have h4r2_eq : 4 * r ^ 2 = 1 := by
    rcases (isPrimeSquare_iff_zero_or_one_of_char_three hchar).mp hacp.2 with h0 | h1
    · exact (div_eq_one_iff_eq (by rw [h4_1, one_mul]; exact pow_ne_zero 2 hr)).mp
        (by linear_combination -h0) |>.symm
    · have hdiv0 : (1 : F) / (4 * r ^ 2) = 0 := by linear_combination -h1
      exact (div_ne_zero one_ne_zero
        (mul_ne_zero (four_ne_zero_of_char_ne_two hchar2) (pow_ne_zero 2 hr)) hdiv0).elim
  exact (exists_two_mem_circle_sqDist_eq_iff hchar2 hr hperf1 P₁ hP₁).mp
    ⟨P₂, hP₂, P₃, hP₃, h23, hq12_eq, hq13_eq⟩ h4r2_eq.symm

private lemma exists_two_point_circularSet_char_three {F : Type*} [Field F]
    (hchar : ringChar F = 3) (M : F × F) {r : F} (hr : r ≠ 0) (hr2 : r ^ 2 ∈ (⊥ : Subfield F)) :
    ∃ T : Set (F × F), IsCircularPointSet M r T ∧ Cardinal.mk T = 2 := by
  have hchar2 : ringChar F ≠ 2 := by omega
  have h2 := two_ne_zero_of_char_ne_two hchar2
  by_cases hr_mem : r ∈ (⊥ : Subfield F)
  · refine ⟨{(M.1 + r, M.2), (M.1 - r, M.2)}, ?_, ?_⟩
    · rw [isCircularPointSet_insert_iff, isCircularPointSet_singleton_iff]
      refine ⟨add_radius_fst_mem_circle M r, sub_radius_fst_mem_circle M r, fun Q hQ ↦ ?_⟩
      rw [Set.mem_singleton_iff] at hQ; subst hQ
      rw [hasRationalSqDist_def, sqDist_apply,
        show (M.1 + r - (M.1 - r)) ^ 2 + (M.2 - M.2) ^ 2 = (2 * r) ^ 2 by ring]
      exact isPrimeSquare_sq_of_mem_bot (mul_mem (ofNat_mem (⊥ : Subfield F) 2) hr_mem)
    · have hne : (M.1 + r, M.2) ≠ (M.1 - r, M.2) := fun h ↦
        (mul_ne_zero h2 hr) (by linear_combination congrArg Prod.fst h)
      rw [Cardinal.mk_insert (by simp [hne]), Cardinal.mk_singleton]; norm_num
  · have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have _ : CharP F 3 := ringChar.of_eq hchar
    have _ : Algebra (ZMod 3) F := ZMod.algebra F 3
    let e := Subfield.botEquivZMod F 3
    have h3_0 : (3 : F) = 0 := CharP.cast_eq_zero F 3
    have hr2_eq : r ^ 2 = -1 := by
      rcases zmod_three_eq_zero_or_one_or_neg_one (e ⟨r ^ 2, hr2⟩) with h0 | h1 | hm1
      · exact (pow_ne_zero 2 hr
          (congrArg Subtype.val (e.injective (h0.trans e.map_zero.symm)))).elim
      · exfalso
        rcases sq_eq_one_iff.mp
            (congrArg Subtype.val (e.injective (h1.trans e.map_one.symm)) : r ^ 2 = 1) with
          rfl | rfl
        exacts [hr_mem (one_mem _), hr_mem (neg_mem (one_mem _))]
      · have hm1' : e ⟨r ^ 2, hr2⟩ = e (-1) := by simpa only [map_neg, map_one] using hm1
        exact congrArg Subtype.val (e.injective hm1')
    refine ⟨{(M.1 + r, M.2), (M.1, M.2 + r)}, ?_, ?_⟩
    · rw [isCircularPointSet_insert_iff, isCircularPointSet_singleton_iff]
      refine ⟨add_radius_fst_mem_circle M r, add_radius_snd_mem_circle M r, fun Q hQ ↦ ?_⟩
      rw [Set.mem_singleton_iff] at hQ; subst hQ
      rw [hasRationalSqDist_def, sqDist_apply,
        show (M.1 + r - M.1) ^ 2 + (M.2 - (M.2 + r)) ^ 2 = 1 by
          linear_combination 2 * hr2_eq - h3_0]
      exact isPrimeSquare_one
    · have hne : (M.1 + r, M.2) ≠ (M.1, M.2 + r) := fun h ↦
        hr (by linear_combination congrArg Prod.fst h)
      rw [Cardinal.mk_insert (by simp [hne]), Cardinal.mk_singleton]; norm_num

/-- In characteristic `3`, whenever `r ≠ 0` and `r ^ 2 ∈ (⊥ : Subfield F)`, every c-maximal
circular point set on `circle M r` has cardinality `2`. -/
theorem cardinal_cMaximal_of_char_three_of_r_sq_mem_bot {F : Type*} [Field F]
    (hchar : ringChar F = 3) {M : F × F} {r : F} (hr : r ≠ 0) (hr2 : r ^ 2 ∈ (⊥ : Subfield F))
    {S : Set (F × F)} (hS : IsCMaximalCircularPointSet M r S) : Cardinal.mk S = 2 := by
  obtain ⟨T, hTcir, hTcard⟩ := exists_two_point_circularSet_char_three hchar M hr hr2
  exact le_antisymm (cardinal_le_two_of_char_three hchar hr hS.1.1)
    (hTcard ▸ hS.card_le_of_isCircularPointSet hTcir)

private lemma exists_admissible_perfectParam_of_isPerfectDistance {F : Type*} [Field F]
    (hchar2 : ringChar F ≠ 2) {M : F × F} {r q : F} (hr : r ≠ 0)
    (hperf : IsPerfectDistance M r q) :
    ∃ s : (⊥ : Subfield F), (s : F) ≠ 0 ∧ (s : F) ^ 2 + r ^ 2 ≠ 0 ∧
      perfectParam r (s : F) = q := by
  by_cases hq4 : q = 4 * r ^ 2
  · subst hq4
    have hsq4 := hperf.isPrimeSquare
    rw [show (4 : F) * r ^ 2 = (2 : F) ^ 2 * r ^ 2 by ring,
      isPrimeSquare_sq_mul_iff (ofNat_mem (⊥ : Subfield F) 2) (two_ne_zero_of_char_ne_two hchar2),
      isPrimeSquare_sq_iff_mem_bot] at hsq4
    have hrr0 : r ^ 2 + r ^ 2 ≠ 0 := by
      rw [show r ^ 2 + r ^ 2 = 2 * r ^ 2 by ring]
      exact mul_ne_zero (two_ne_zero_of_char_ne_two hchar2) (pow_ne_zero 2 hr)
    exact ⟨⟨r, hsq4⟩, hr, hrr0, (perfectParam_eq_four_mul_sq_iff hchar2 hr hrr0).mpr rfl⟩
  · obtain ⟨_, s, hs0, hsr0, hqeq⟩ := (isPerfectDistance_iff_exists_param hchar2 M hr hq4).mp hperf
    exact ⟨s, hs0, hsr0, hqeq.symm⟩

private lemma cardinal_le_of_three_lt_char_aux {F : Type*} [Field F] (hp : 3 < ringChar F)
    {M : F × F} {r : F} (hr : r ≠ 0) (hr2 : r ^ 2 ∈ (⊥ : Subfield F)) {T : Set (F × F)}
    (hT : IsCircularPointSet M r T) :
    Cardinal.mk T ≤
      @ite Cardinal (IsSquare (-⟨r ^ 2, hr2⟩ : (⊥ : Subfield F))) (Classical.propDecidable _)
        ↑((ringChar F - 1) / 2) ↑((ringChar F + 1) / 2) := by
  classical
  obtain ⟨hprime, hodd⟩ := prime_and_odd_of_three_lt_char hp
  set p := ringChar F
  have hchar2 : ringChar F ≠ 2 := by omega
  by_cases h3 : (3 : Cardinal) ≤ Cardinal.mk T
  · have _ : Fact p.Prime := ⟨hprime⟩
    have _ : CharP F p := ringChar.of_eq rfl
    have _ : Algebra (ZMod p) F := ZMod.algebra F p
    let e := Subfield.botEquivZMod F p
    let _ : Fintype (⊥ : Subfield F) := Fintype.ofEquiv (ZMod p) e.symm.toEquiv
    have hcard_bot : Fintype.card (⊥ : Subfield F) = p := by
      rw [Fintype.card_congr e.toEquiv, ZMod.card]
    have hchar_bot : ringChar (⊥ : Subfield F) ≠ 2 := by
      have _ : CharP (⊥ : Subfield F) p := Subfield.charP (⊥ : Subfield F) p
      rw [ringChar.eq (⊥ : Subfield F) p]; omega
    let r2b : (⊥ : Subfield F) := ⟨r ^ 2, hr2⟩
    have hr2b0 : r2b ≠ 0 := fun h ↦ pow_ne_zero 2 hr (congrArg Subtype.val h)
    let A : Finset (⊥ : Subfield F) := Finset.univ.filter (fun s ↦ s ≠ 0 ∧ s ^ 2 + r2b ≠ 0)
    have hA_mem : ∀ s : (⊥ : Subfield F), s ∈ A ↔ (s : F) ≠ 0 ∧ (s : F) ^ 2 + r ^ 2 ≠ 0 :=
      fun s ↦ by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Ne, Subtype.ext_iff]; rfl
    obtain ⟨P₀, hP₀T, _, _, _, _, _, _, _⟩ := exists_three_of_three_le_cardinal h3
    have hP₀c : P₀ ∈ circle M r := hT.2 hP₀T
    have hQ_perf : ∀ Q ∈ T, Q ≠ P₀ → IsPerfectDistance M r (sqDist P₀ Q) := fun Q hQT hQP ↦ by
      obtain ⟨⟨R, hRT⟩, hRP₀, hRQ⟩ := Cardinal.exists_ne_ne_of_three_le h3 ⟨P₀, hP₀T⟩ ⟨Q, hQT⟩
      rw [isPerfectDistance_iff]
      exact ⟨P₀, hP₀c, Q, hT.2 hQT, R, hT.2 hRT, hQP.symm,
        fun h ↦ hRP₀ (Subtype.ext h.symm), fun h ↦ hRQ (Subtype.ext h.symm), rfl,
        hT.1 hP₀T hQT, hT.1 hP₀T hRT, hT.1 hQT hRT⟩
    let Dfin : Finset F := A.image (fun s : (⊥ : Subfield F) ↦ perfectParam r (s : F))
    have hT_sub : T ⊆ insert P₀ (⋃ q ∈ (Dfin : Set F), {Q ∈ circle M r | sqDist P₀ Q = q}) := by
      intro Q hQT
      rcases eq_or_ne Q P₀ with rfl | hQP
      · exact Set.mem_insert Q _
      · obtain ⟨s, hs0, hsr0, hsq⟩ :=
          exists_admissible_perfectParam_of_isPerfectDistance hchar2 hr (hQ_perf Q hQT hQP)
        exact Or.inr (Set.mem_biUnion
          (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, (hA_mem s).mpr ⟨hs0, hsr0⟩, hsq⟩))
          ⟨hT.2 hQT, rfl⟩)
    have hT_fin : T.Finite := (Set.Finite.insert P₀ (Dfin.finite_toSet.biUnion fun q _ ↦
      (circle_sqDist_eq_set_finite_and_ncard_le hchar2 M hr P₀ hP₀c q).1)).subset hT_sub
    let T' : Finset (F × F) := hT_fin.toFinset.erase P₀
    let D : Finset F := T'.image (sqDist P₀)
    let Fq : F → Finset (F × F) := fun q ↦ T'.filter (fun Q ↦ sqDist P₀ Q = q)
    let Gq : F → Finset (⊥ : Subfield F) := fun q ↦
      A.filter (fun s : (⊥ : Subfield F) ↦ perfectParam r (s : F) = q)
    have hT'_biU : D.biUnion Fq = T' := by
      ext Q; simp only [Fq, D, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
      exact ⟨fun ⟨_, _, hQ, _⟩ ↦ hQ, fun hQ ↦ ⟨_, ⟨Q, hQ, rfl⟩, hQ, rfl⟩⟩
    have hFq_disj : (D : Set F).PairwiseDisjoint Fq := fun _ _ _ _ hne ↦
      Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    have hGq_disj : (D : Set F).PairwiseDisjoint Gq := fun _ _ _ _ hne ↦
      Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    have hGq_sub : D.biUnion Gq ⊆ A := fun _ hs ↦ by
      rcases Finset.mem_biUnion.mp hs with ⟨_, _, hsG⟩; exact (Finset.mem_filter.mp hsG).1
    have hle_each : ∀ q ∈ D, 2 * (Fq q).card ≤ (Gq q).card := by
      intro q hqD
      rcases Finset.mem_image.mp hqD with ⟨Q, hQT', rfl⟩
      have hQP : Q ≠ P₀ := (Finset.mem_erase.mp hQT').1
      have hQT : Q ∈ T := hT_fin.mem_toFinset.mp (Finset.mem_erase.mp hQT').2
      obtain ⟨s₀, hs₀0, hsr₀0, hs₀q⟩ :=
        exists_admissible_perfectParam_of_isPerfectDistance hchar2 hr (hQ_perf Q hQT hQP)
      have hs₀_ne : s₀ ≠ 0 := fun h0 ↦ hs₀0 (congrArg Subtype.val h0)
      have hs₀_add : s₀ ^ 2 + r2b ≠ 0 := fun h0 ↦ hsr₀0 (congrArg Subtype.val h0)
      have hFq_le : (Fq (sqDist P₀ Q)).card ≤
          if sqDist P₀ Q = 4 * r ^ 2 then 1 else 2 := by
        have hb := circle_sqDist_eq_set_finite_and_ncard_le hchar2 M hr P₀ hP₀c (sqDist P₀ Q)
        have hsub : (Fq (sqDist P₀ Q) : Set (F × F)) ⊆
            {R ∈ circle M r | sqDist P₀ R = sqDist P₀ Q} := fun R hR ↦ by
          obtain ⟨hRT', hdist⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hR)
          exact ⟨hT.2 (hT_fin.mem_toFinset.mp (Finset.mem_erase.mp hRT').2), hdist⟩
        have hnc := (Set.ncard_le_ncard hsub hb.1).trans hb.2
        rw [Set.ncard_coe_finset] at hnc; split_ifs at hnc ⊢ <;> exact hnc
      have hGq_eq : Gq (sqDist P₀ Q) = perfectOrbitFinset r2b s₀ := by
        ext s; simp only [Gq, Finset.mem_filter, mem_perfectOrbitFinset_iff]
        refine ⟨fun ⟨hsA, hps⟩ ↦ ?_, fun horb ↦ ?_⟩
        · obtain ⟨_, hsr0⟩ := (hA_mem s).mp hsA
          rcases (perfectParam_eq_iff hchar2 hr hs₀0 hsr₀0 hsr0).mp (hs₀q.trans hps.symm) with
            h | h | h | h
          exacts [Or.inl (Subtype.ext h), Or.inr (Or.inl (Subtype.ext h)),
            Or.inr (Or.inr (Or.inl (Subtype.ext h))), Or.inr (Or.inr (Or.inr (Subtype.ext h)))]
        · have hadm := perfectOrbitFinset_admissible hr2b0 hs₀_ne hs₀_add
            (mem_perfectOrbitFinset_iff r2b s₀ s |>.mpr horb)
          have hsA : s ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadm.1, hadm.2.1⟩
          obtain ⟨_, hsr0⟩ := (hA_mem s).mp hsA
          have horbF : (s : F) = (s₀ : F) ∨ (s : F) = -(s₀ : F) ∨
              (s : F) = r ^ 2 / (s₀ : F) ∨ (s : F) = -(r ^ 2 / (s₀ : F)) := by
            rcases horb with rfl | rfl | rfl | rfl
            exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
              Or.inr (Or.inr (Or.inr rfl))]
          exact ⟨hsA, ((perfectParam_eq_iff hchar2 hr hs₀0 hsr₀0 hsr0).mpr horbF).symm.trans hs₀q⟩
      have hsq_iff : s₀ ^ 2 = r2b ↔ sqDist P₀ Q = 4 * r ^ 2 := by
        rw [Subtype.ext_iff]; change (s₀ : F) ^ 2 = r ^ 2 ↔ sqDist P₀ Q = 4 * r ^ 2
        rw [← hs₀q, perfectParam_eq_four_mul_sq_iff hchar2 hr hsr₀0]
      rw [hGq_eq, card_perfectOrbitFinset hchar_bot hr2b0 hs₀_ne hs₀_add]
      by_cases h4 : sqDist P₀ Q = 4 * r ^ 2
      · rw [ite_eq_left h4] at hFq_le; rw [ite_eq_left (hsq_iff.mpr h4)]; omega
      · rw [ite_eq_right h4] at hFq_le
        rw [ite_eq_right (fun h ↦ h4 (hsq_iff.mp h))]; omega
    have h2T' : 2 * T'.card ≤ A.card := calc
      2 * T'.card = 2 * (D.biUnion Fq).card := by rw [hT'_biU]
      _ = ∑ q ∈ D, 2 * (Fq q).card := by rw [Finset.card_biUnion hFq_disj, Finset.mul_sum]
      _ ≤ ∑ q ∈ D, (Gq q).card := Finset.sum_le_sum hle_each
      _ ≤ A.card := by rw [← Finset.card_biUnion hGq_disj]; exact Finset.card_le_card hGq_sub
    have hT_card : hT_fin.toFinset.card = T'.card + 1 :=
      (Finset.card_erase_add_one (hT_fin.mem_toFinset.mpr hP₀T)).symm
    have hmk_T : Cardinal.mk T = (hT_fin.toFinset.card : Cardinal) := by
      conv_lhs => rw [← hT_fin.coe_toFinset]; exact Cardinal.mk_coe_finset
    have hAcard := card_admissible_finset hchar_bot hr2b0
    rw [hcard_bot] at hAcard; change A.card = _ at hAcard; rw [hmk_T]
    split_ifs with hsq
    · rw [ite_eq_left hsq] at hAcard
      exact_mod_cast (by omega : hT_fin.toFinset.card ≤ (p - 1) / 2)
    · rw [ite_eq_right hsq] at hAcard
      exact_mod_cast (by omega : hT_fin.toFinset.card ≤ (p + 1) / 2)
  · have hle2 := cardinal_le_two_of_not_three_le h3
    split_ifs <;> exact hle2.trans (by exact_mod_cast (by omega))

/-- Exact c-maximal cardinality in finite characteristic `3 < ringChar F` when `r ≠ 0` and
`r ^ 2 ∈ (⊥ : Subfield F)`. -/
theorem cardinal_cMaximal_of_three_lt_char {F : Type*} [Field F] (hp : 3 < ringChar F)
    {M : F × F} {r : F} (hr : r ≠ 0) (hr2 : r ^ 2 ∈ (⊥ : Subfield F)) {S : Set (F × F)}
    (hS : IsCMaximalCircularPointSet M r S) :
    ((¬ ∃ t ∈ (⊥ : Subfield F), t ^ 2 + 1 = 0) → r ∈ (⊥ : Subfield F) →
      Cardinal.mk S = ↑((ringChar F + 1) / 2)) ∧
    ((¬ ∃ t ∈ (⊥ : Subfield F), t ^ 2 + 1 = 0) → r ∉ (⊥ : Subfield F) →
      Cardinal.mk S = ↑((ringChar F - 1) / 2)) ∧
    ((∃ t ∈ (⊥ : Subfield F), t ^ 2 + 1 = 0) → r ∈ (⊥ : Subfield F) →
      Cardinal.mk S = ↑((ringChar F - 1) / 2)) ∧
    ((∃ t ∈ (⊥ : Subfield F), t ^ 2 + 1 = 0) → r ∉ (⊥ : Subfield F) →
      Cardinal.mk S = ↑((ringChar F + 1) / 2)) := by
  have hchar2 : ringChar F ≠ 2 := by omega
  have hge := hS.card_le_of_isCircularPointSet
    (isCircularPointSet_generalRatCircleSet hchar2 M hr hr2)
  rw [generalRatCircleSet_card_of_three_lt_char_aux hp M hr hr2] at hge
  have heq := le_antisymm (cardinal_le_of_three_lt_char_aux hp hr hr2 hS.1.1) hge
  have hiff := isSquare_neg_r_sq_bot_iff hp hr hr2
  exact ⟨fun hnt hr_mem ↦ by
      rw [heq, ite_eq_right (fun h ↦ hnt ((hiff.mp h).mpr hr_mem))],
    fun hnt hr_nmem ↦ by rw [heq, ite_eq_left (hiff.mpr (iff_of_false hnt hr_nmem))],
    fun ht hr_mem ↦ by rw [heq, ite_eq_left (hiff.mpr (iff_of_true ht hr_mem))],
    fun ht hr_nmem ↦ by rw [heq, ite_eq_right (fun h ↦ hr_nmem ((hiff.mp h).mp ht))]⟩

/-- Over any field of characteristic zero, every circular point set on a circle of nonzero radius
is at most countable (`Cardinal.mk T ≤ Cardinal.aleph0`). -/
theorem cardinal_le_aleph0_of_charZero {F : Type*} [Field F] [CharZero F] {M : F × F} {r : F}
    (hr : r ≠ 0) {T : Set (F × F)} (hT : IsCircularPointSet M r T) :
    Cardinal.mk T ≤ Cardinal.aleph0 := by
  by_cases hne : T.Nonempty
  · rcases hne with ⟨P₀, hP₀T⟩
    have hchar2 : ringChar F ≠ 2 := by rw [ringChar.eq_zero]; decide
    let e := Subfield.botEquivRat F
    have _ : Countable (⊥ : Subfield F) := Countable.of_equiv ℚ e.symm.toEquiv
    have hsub : T ⊆ ⋃ d : (⊥ : Subfield F), {Q ∈ circle M r | sqDist P₀ Q = (d : F)} :=
      fun Q hQT ↦ Set.mem_iUnion.mpr
        ⟨⟨sqDist P₀ Q, ((hasRationalSqDist_def P₀ Q).mp (hT.1 hP₀T hQT)).mem_bot⟩, hT.2 hQT, rfl⟩
    exact (Set.Countable.mono hsub (Set.countable_iUnion fun d ↦
      (circle_sqDist_eq_set_finite_and_ncard_le hchar2 M hr P₀
        (hT.2 hP₀T) (d : F)).1.countable)).le_aleph0
  · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne; simp

/-- In characteristic zero, whenever `r ≠ 0` and `r ^ 2 ∈ (⊥ : Subfield F)`, every c-maximal
circular point set on `circle M r` has cardinality `Cardinal.aleph0`. -/
theorem cardinal_cMaximal_of_charZero_of_r_sq_mem_bot {F : Type*} [Field F] [CharZero F]
    {M : F × F} {r : F} (hr : r ≠ 0) (hr2 : r ^ 2 ∈ (⊥ : Subfield F)) {S : Set (F × F)}
    (hS : IsCMaximalCircularPointSet M r S) : Cardinal.mk S = Cardinal.aleph0 := by
  have hchar2 : ringChar F ≠ 2 := by rw [ringChar.eq_zero]; decide
  have hge := hS.card_le_of_isCircularPointSet
    (isCircularPointSet_generalRatCircleSet hchar2 M hr hr2)
  rw [cardinal_generalRatCircleSet_of_charZero M hr hr2] at hge
  exact le_antisymm (cardinal_le_aleph0_of_charZero hr hS.1.1) hge

/-- Universal existence of a c-maximal circular point set on any circle of nonzero radius over an
arbitrary field `F`. -/
theorem exists_isCMaximalCircularPointSet {F : Type*} [Field F] (M : F × F) {r : F}
    (hr : r ≠ 0) : ∃ S : Set (F × F), IsCMaximalCircularPointSet M r S := by
  by_cases hchar2 : ringChar F = 2
  · exact ⟨circle M r, isCMaximalCircularPointSet_circle_of_char_two hchar2 M r⟩
  · by_cases hr2 : r ^ 2 ∈ (⊥ : Subfield F)
    · set p := ringChar F
      have _ : CharP F p := ringChar.of_eq rfl
      rcases CharP.char_is_prime_or_zero F p with hp_prime | hp_zero
      · have hp_ge : 2 ≤ p := hp_prime.two_le
        by_cases hp3 : p = 3
        · exact exists_isCMaximalCircularPointSet_of_cardinal_le_nat M r (B := 2)
            fun T hT ↦ cardinal_le_two_of_char_three hp3 hr hT
        · refine exists_isCMaximalCircularPointSet_of_cardinal_le_nat M r (B := (p + 1) / 2)
            fun T hT ↦ (cardinal_le_of_three_lt_char_aux (by omega) hr hr2 hT).trans ?_
          split_ifs <;> exact_mod_cast (by omega)
      · have _ : CharP F 0 := ringChar.of_eq hp_zero
        have _ : CharZero F := CharP.charP_to_charZero F
        obtain ⟨S, hsub, hSe⟩ := exists_isEMaximalCircularPointSet_of_isCircularPointSet
          (isCircularPointSet_generalRatCircleSet hchar2 M hr hr2)
        have hScard : Cardinal.mk S = Cardinal.aleph0 := le_antisymm
          (cardinal_le_aleph0_of_charZero hr hSe.1)
          ((cardinal_generalRatCircleSet_of_charZero M hr hr2) ▸ Cardinal.mk_le_mk_of_subset hsub)
        exact ⟨S, hSe, fun T hT ↦ hScard ▸ cardinal_le_aleph0_of_charZero hr hT.1⟩
    · exact exists_isCMaximalCircularPointSet_of_cardinal_le_nat M r (B := 2)
        fun T hT ↦ cardinal_le_two_of_r_sq_notMem_bot hchar2 hr hr2 hT

/-- Complete cardinality classification of c-maximal circular point sets on `circle M r`
(`r ≠ 0`) over an arbitrary field `F` across all 15 characteristic and radius-membership cases. -/
theorem theorem_general_cMaximal {F : Type*} [Field F] (M : F × F) {r : F} (hr : r ≠ 0)
    {S : Set (F × F)} (hS : IsCMaximalCircularPointSet M r S) :
    (ringChar F = 2 →
      (r ∈ (⊥ : Subfield F) → Cardinal.mk S = Cardinal.mk F) ∧
      (r ^ 2 ∈ (⊥ : Subfield F) ∧ r ∉ (⊥ : Subfield F) → Cardinal.mk S = Cardinal.mk F) ∧
      (r ^ 2 ∉ (⊥ : Subfield F) → Cardinal.mk S = Cardinal.mk F)) ∧
    (ringChar F = 3 →
      (r ∈ (⊥ : Subfield F) → Cardinal.mk S = 2) ∧
      (r ^ 2 ∈ (⊥ : Subfield F) ∧ r ∉ (⊥ : Subfield F) → Cardinal.mk S = 2) ∧
      (r ^ 2 ∉ (⊥ : Subfield F) → Cardinal.mk S ≤ 2)) ∧
    (3 < ringChar F → (¬ ∃ t ∈ (⊥ : Subfield F), t ^ 2 + 1 = 0) →
      (r ∈ (⊥ : Subfield F) → Cardinal.mk S = ↑((ringChar F + 1) / 2)) ∧
      (r ^ 2 ∈ (⊥ : Subfield F) ∧ r ∉ (⊥ : Subfield F) →
        Cardinal.mk S = ↑((ringChar F - 1) / 2)) ∧
      (r ^ 2 ∉ (⊥ : Subfield F) → Cardinal.mk S ≤ 2)) ∧
    (3 < ringChar F → (∃ t ∈ (⊥ : Subfield F), t ^ 2 + 1 = 0) →
      (r ∈ (⊥ : Subfield F) → Cardinal.mk S = ↑((ringChar F - 1) / 2)) ∧
      (r ^ 2 ∈ (⊥ : Subfield F) ∧ r ∉ (⊥ : Subfield F) →
        Cardinal.mk S = ↑((ringChar F + 1) / 2)) ∧
      (r ^ 2 ∉ (⊥ : Subfield F) → Cardinal.mk S ≤ 2)) ∧
    (CharZero F →
      (r ∈ (⊥ : Subfield F) → Cardinal.mk S = Cardinal.aleph0) ∧
      (r ^ 2 ∈ (⊥ : Subfield F) ∧ r ∉ (⊥ : Subfield F) → Cardinal.mk S = Cardinal.aleph0) ∧
      (r ^ 2 ∉ (⊥ : Subfield F) → Cardinal.mk S ≤ 2)) := by
  refine ⟨fun hchar2 ↦ ?_, fun hchar3 ↦ ?_, fun hp hnt ↦ ?_, fun hp ht ↦ ?_, fun hcz ↦ ?_⟩
  · have hScir := (isCMaximalCircularPointSet_iff_eq_circle_of_char_two hchar2 M r S).mp hS
    have hcard : Cardinal.mk S = Cardinal.mk F := hScir ▸ cardinal_circle_of_char_two hchar2 M r
    exact ⟨fun _ ↦ hcard, fun _ ↦ hcard, fun _ ↦ hcard⟩
  · exact ⟨fun hr_mem ↦ cardinal_cMaximal_of_char_three_of_r_sq_mem_bot hchar3 hr
        (pow_mem hr_mem 2) hS,
      fun ⟨hr2, _⟩ ↦ cardinal_cMaximal_of_char_three_of_r_sq_mem_bot hchar3 hr hr2 hS,
      fun hr2 ↦ cardinal_le_two_of_r_sq_notMem_bot (by omega) hr hr2 hS.1.1⟩
  · exact ⟨fun hr_mem ↦ (cardinal_cMaximal_of_three_lt_char hp hr (pow_mem hr_mem 2) hS).1 hnt
        hr_mem,
      fun ⟨hr2, hr_nmem⟩ ↦ (cardinal_cMaximal_of_three_lt_char hp hr hr2 hS).2.1 hnt hr_nmem,
      fun hr2 ↦ cardinal_le_two_of_r_sq_notMem_bot (by omega) hr hr2 hS.1.1⟩
  · exact ⟨fun hr_mem ↦ (cardinal_cMaximal_of_three_lt_char hp hr (pow_mem hr_mem 2) hS).2.2.1 ht
        hr_mem,
      fun ⟨hr2, hr_nmem⟩ ↦ (cardinal_cMaximal_of_three_lt_char hp hr hr2 hS).2.2.2 ht hr_nmem,
      fun hr2 ↦ cardinal_le_two_of_r_sq_notMem_bot (by omega) hr hr2 hS.1.1⟩
  · have _ : CharZero F := hcz
    have hchar2 : ringChar F ≠ 2 := by rw [ringChar.eq_zero]; decide
    exact ⟨fun hr_mem ↦ cardinal_cMaximal_of_charZero_of_r_sq_mem_bot hr (pow_mem hr_mem 2) hS,
      fun ⟨hr2, _⟩ ↦ cardinal_cMaximal_of_charZero_of_r_sq_mem_bot hr hr2 hS,
      fun hr2 ↦ cardinal_le_two_of_r_sq_notMem_bot hchar2 hr hr2 hS.1.1⟩

end GeneralCMaximal

/-! ### 5. Finite-Field `-1`-Square Criterion via `perfectParam 1` Orbits -/

section ModFourCorollary

/-- Over a finite field `F` of characteristic `≠ 2`, `-1` is a square in `F` iff
`Fintype.card F ≡ 1 [MOD 4]`, and `-1` is not a square in `F` iff `Fintype.card F ≡ 3 [MOD 4]`,
proved by partitioning `{t : F | t ≠ 0 ∧ t ^ 2 + 1 ≠ 0 ∧ t ^ 2 ≠ 1}` into `4`-element fibers of
`perfectParam 1`. -/
theorem finiteField_isSquare_neg_one_iff_mod_four (F : Type*) [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) :
    (IsSquare (-1 : F) ↔ Fintype.card F % 4 = 1) ∧
      (¬ IsSquare (-1 : F) ↔ Fintype.card F % 4 = 3) := by
  classical
  have h2 := two_ne_zero_of_char_ne_two hchar
  let A : Finset F := Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ t ^ 2 + 1 ≠ 0)
  let U : Finset F := Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ t ^ 2 + 1 ≠ 0 ∧ t ^ 2 ≠ 1)
  let E : Finset F := {1, -1}
  have hE_card : E.card = 2 := Finset.card_pair (Ring.neg_one_ne_one_of_char_ne_two hchar).symm
  have hU_disj : Disjoint U E := by
    rw [Finset.disjoint_left]
    intro t htU htE
    rcases Finset.mem_insert.mp htE with rfl | ht'
    · exact (Finset.mem_filter.mp htU).2.2.2 (one_pow 2)
    · rw [Finset.mem_singleton.mp ht'] at htU
      exact (Finset.mem_filter.mp htU).2.2.2 neg_one_sq
  have hUE_eq : U ∪ E = A := by
    ext t
    simp only [U, E, A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun ⟨ht0, ht1⟩ ↦ ?_⟩
    · rintro (⟨ht0, ht1, _⟩ | rfl | rfl)
      · exact ⟨ht0, ht1⟩
      · exact ⟨one_ne_zero, by rw [one_pow, one_add_one_eq_two]; exact h2⟩
      · exact ⟨neg_ne_zero.mpr one_ne_zero, by rw [neg_one_sq, one_add_one_eq_two]; exact h2⟩
    · by_cases hsq1 : t ^ 2 = 1
      exacts [Or.inr (sq_eq_one_iff.mp hsq1), Or.inl ⟨ht0, ht1, hsq1⟩]
  have hA_split : A.card = U.card + 2 := by
    rw [← hUE_eq, Finset.card_union_of_disjoint hU_disj, hE_card]
  have hfib_card : ∀ q ∈ U.image (perfectParam 1),
      (U.filter (fun t ↦ perfectParam 1 t = q)).card = 4 := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨t₀, ht₀U, rfl⟩
    obtain ⟨ht₀0, ht₀1, ht₀sq1⟩ := (Finset.mem_filter.mp ht₀U).2
    have htr₀ : t₀ ^ 2 + (1 : F) ^ 2 ≠ 0 := by simpa using ht₀1
    have hfilt : U.filter (fun t ↦ perfectParam 1 t = perfectParam 1 t₀) =
        perfectOrbitFinset 1 t₀ := by
      ext t
      simp only [Finset.mem_filter, U, Finset.mem_univ, true_and, mem_perfectOrbitFinset_iff]
      refine ⟨fun ⟨⟨_, ht1, _⟩, hpt⟩ ↦ ?_, fun horb ↦ ?_⟩
      · have htr : t ^ 2 + (1 : F) ^ 2 ≠ 0 := by simpa using ht1
        simpa [one_pow] using (perfectParam_eq_iff hchar one_ne_zero ht₀0 htr₀ htr).mp hpt.symm
      · have hadm := perfectOrbitFinset_admissible one_ne_zero ht₀0 ht₀1
          (mem_perfectOrbitFinset_iff 1 t₀ t |>.mpr horb)
        have htr : t ^ 2 + (1 : F) ^ 2 ≠ 0 := by simpa using hadm.2.1
        have horb' : t = t₀ ∨ t = -t₀ ∨ t = (1 : F) ^ 2 / t₀ ∨ t = -((1 : F) ^ 2 / t₀) := by
          simpa [one_pow] using horb
        exact ⟨⟨hadm.1, hadm.2.1, fun h1 ↦ ht₀sq1 (hadm.2.2.mp h1)⟩,
          ((perfectParam_eq_iff hchar one_ne_zero ht₀0 htr₀ htr).mpr horb').symm⟩
    rw [hfilt, card_perfectOrbitFinset hchar one_ne_zero ht₀0 ht₀1, ite_eq_right ht₀sq1]
  have hU_card : U.card = 4 * (U.image (perfectParam 1)).card :=
    card_eq_mul_card_image_of_fiber U (perfectParam 1) hfib_card
  have hA_card := card_admissible_finset hchar (one_ne_zero : (1 : F) ≠ 0)
  have h3_le : 3 ≤ Fintype.card F := by
    have hodd := FiniteField.odd_card_of_char_ne_two hchar
    have h1lt := Fintype.one_lt_card (α := F); omega
  have hfwd_pos : IsSquare (-1 : F) → Fintype.card F % 4 = 1 := fun hsq ↦ by
    have hA' : A.card = Fintype.card F - 3 := by
      change (Finset.univ.filter (fun s : F ↦ s ≠ 0 ∧ s ^ 2 + 1 ≠ 0)).card = _
      rw [hA_card, ite_eq_left hsq]
    omega
  have hfwd_neg : ¬ IsSquare (-1 : F) → Fintype.card F % 4 = 3 := fun hnsq ↦ by
    have hA' : A.card = Fintype.card F - 1 := by
      change (Finset.univ.filter (fun s : F ↦ s ≠ 0 ∧ s ^ 2 + 1 ≠ 0)).card = _
      rw [hA_card, ite_eq_right hnsq]
    omega
  exact ⟨⟨hfwd_pos, fun hmod ↦ by_contra fun hnsq ↦ by have := hfwd_neg hnsq; omega⟩,
    ⟨hfwd_neg, fun hmod hsq ↦ by have := hfwd_pos hsq; omega⟩⟩

end ModFourCorollary

/-! ### 6. Concrete Non-Prime-Field Witnesses and Characteristic-Zero Erratum -/

section ConcreteWitnesses

open scoped Polynomial

local instance instFactPrimeThreeWitness : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance instFactPrimeSevenWitness : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Irreducibility of `X ^ 2 + 1` over `ZMod 3`. -/
theorem irreducible_X_sq_add_one_zmod_three :
    Irreducible (Polynomial.X ^ 2 + 1 : (ZMod 3)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · have hdeg : (Polynomial.X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by
      simpa only [Polynomial.C_1] using
        Polynomial.natDegree_X_pow_add_C (n := 2) (r := (1 : ZMod 3))
    rw [hdeg]; decide
  · intro x hx
    rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hx
    fin_cases x <;> revert hx <;> decide

local instance instFactIrredF9 :
    Fact (Irreducible (Polynomial.X ^ 2 + 1 : (ZMod 3)[X])) :=
  ⟨irreducible_X_sq_add_one_zmod_three⟩

local instance instFactIrredF49Witness :
    Fact (Irreducible (Polynomial.X ^ 2 + 1 : (ZMod 7)[X])) :=
  ⟨irreducible_X_sq_add_one_zmod_seven⟩

/-- The finite field `𝔽₉ = 𝔽₃[a]` obtained by adjoining a root `a` of `X ^ 2 + 1` to `ZMod 3`. -/
abbrev F₉ : Type := AdjoinRoot (Polynomial.X ^ 2 + 1 : (ZMod 3)[X])

/-- The adjoined root `a` of `X ^ 2 + 1` in `F₉`. -/
noncomputable def rootF₉ : F₉ := AdjoinRoot.root (Polynomial.X ^ 2 + 1 : (ZMod 3)[X])

/-- Definitional characterization of `rootF₉`. -/
theorem rootF₉_def : rootF₉ = AdjoinRoot.root (Polynomial.X ^ 2 + 1 : (ZMod 3)[X]) := rfl

private lemma adjoinRoot_X_sq_add_one_props (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    [Fact (Irreducible (Polynomial.X ^ 2 + 1 : (ZMod p)[X]))] :
    let K := AdjoinRoot (Polynomial.X ^ 2 + 1 : (ZMod p)[X])
    let a := AdjoinRoot.root (Polynomial.X ^ 2 + 1 : (ZMod p)[X])
    ringChar K = p ∧ a ≠ 0 ∧ a ^ 2 ∈ (⊥ : Subfield K) ∧ a ∉ (⊥ : Subfield K) ∧
      a + 1 ≠ 0 ∧ (a + 1) ^ 2 ∉ (⊥ : Subfield K) := by
  intro K a
  have _ : CharP K p := (Algebra.charP_iff (ZMod p) K p).mp inferInstance
  have hmonic : (Polynomial.X ^ 2 + 1 : (ZMod p)[X]).Monic := by
    simpa only [Polynomial.C_1] using Polynomial.monic_X_pow_add_C (1 : ZMod p) two_ne_zero
  have hdeg : (Polynomial.X ^ 2 + 1 : (ZMod p)[X]).natDegree = 2 := by
    simpa only [Polynomial.C_1] using Polynomial.natDegree_X_pow_add_C (n := 2) (r := (1 : ZMod p))
  have ha_sq : a ^ 2 = -1 := by
    have hroot : (Polynomial.X ^ 2 + 1 : (ZMod p)[X]).eval₂
        (AdjoinRoot.of (Polynomial.X ^ 2 + 1 : (ZMod p)[X])) a = 0 := AdjoinRoot.eval₂_root _
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one] at hroot; linear_combination hroot
  have ha0 : a ≠ 0 := fun h0 ↦
    one_ne_zero (by rw [h0, zero_pow two_ne_zero] at ha_sq; linear_combination ha_sq)
  have hbot : (⊥ : Subfield K) = (algebraMap (ZMod p) K).fieldRange :=
    Subfield.bot_eq_of_zmod_algebra p
  have ha1_ne : a + 1 ≠ 0 := fun h0 ↦ one_ne_zero <|
    ((AdjoinRoot.linear_rep_eq_zero_iff hmonic hdeg).mp
      (by simpa [map_one, add_comm] using h0 :
        algebraMap (ZMod p) K 1 + algebraMap (ZMod p) K 1 * a = 0)).1
  have ha1_sq_nmem : (a + 1) ^ 2 ∉ (⊥ : Subfield K) := by
    rw [hbot]; rintro ⟨c, hc⟩
    have hlin : algebraMap (ZMod p) K c + algebraMap (ZMod p) K 0 * a =
        algebraMap (ZMod p) K 0 + algebraMap (ZMod p) K 2 * a := by
      simp only [map_zero, zero_mul, add_zero, zero_add, map_ofNat]
      exact hc.trans (by linear_combination ha_sq)
    have hp_dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp
      ((AdjoinRoot.linear_rep_eq_iff hmonic hdeg).mp hlin).2.symm
    exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hp_dvd) (Fact.out : p.Prime).two_le)
  exact ⟨ringChar.eq K p, ha0, ha_sq ▸ neg_mem (one_mem _),
    hbot ▸ AdjoinRoot.root_notMem_range_algebraMap hmonic hdeg, ha1_ne, ha1_sq_nmem⟩

private lemma not_exists_mem_bot_sq_add_one_F₄₉ :
    ¬ ∃ t ∈ (⊥ : Subfield F₄₉), t ^ 2 + 1 = 0 := by
  have _ : CharP F₄₉ 7 := (Algebra.charP_iff (ZMod 7) F₄₉ 7).mp inferInstance
  rintro ⟨t, ht_mem, ht⟩
  rw [Subfield.bot_eq_of_zmod_algebra 7] at ht_mem
  rcases ht_mem with ⟨z, rfl⟩
  have hz : z ^ 2 + 1 = 0 := (algebraMap (ZMod 7) F₄₉).injective (by simpa using ht)
  fin_cases z <;> revert hz <;> decide

/-- Non-vacuity witness over `F₉` (`ringChar F₉ = 3`) with `r = rootF₉`
(`r ^ 2 ∈ ⊥ ∧ r ∉ ⊥`): c-maximal circular point sets exist and have cardinality `2`. -/
theorem exists_cMaximal_F₉_root :
    rootF₉ ≠ 0 ∧ rootF₉ ^ 2 ∈ (⊥ : Subfield F₉) ∧ rootF₉ ∉ (⊥ : Subfield F₉) ∧
      (∃ S : Set (F₉ × F₉), IsCMaximalCircularPointSet (0, 0) rootF₉ S ∧ Cardinal.mk S = 2) ∧
      (∀ S : Set (F₉ × F₉), IsCMaximalCircularPointSet (0, 0) rootF₉ S → Cardinal.mk S = 2) := by
  obtain ⟨hchar, ha0, ha2, ha_nmem, _, _⟩ := adjoinRoot_X_sq_add_one_props 3 (by decide)
  change ringChar F₉ = 3 at hchar; change rootF₉ ≠ 0 at ha0
  change rootF₉ ^ 2 ∈ (⊥ : Subfield F₉) at ha2; change rootF₉ ∉ (⊥ : Subfield F₉) at ha_nmem
  obtain ⟨S₀, hS₀⟩ := exists_isCMaximalCircularPointSet (0, 0) ha0
  have hcard : ∀ S : Set (F₉ × F₉), IsCMaximalCircularPointSet (0, 0) rootF₉ S →
      Cardinal.mk S = 2 := fun S hS ↦
    ((theorem_general_cMaximal (0, 0) ha0 hS).2.1 hchar).2.1 ⟨ha2, ha_nmem⟩
  exact ⟨ha0, ha2, ha_nmem, ⟨S₀, hS₀, hcard S₀ hS₀⟩, hcard⟩

/-- Non-vacuity witness over `F₉` (`ringChar F₉ = 3`) with `r = rootF₉ + 1` (`r ^ 2 ∉ ⊥`):
c-maximal circular point sets exist and have cardinality at most `2`. -/
theorem exists_cMaximal_F₉_root_add_one :
    rootF₉ + 1 ≠ 0 ∧ (rootF₉ + 1) ^ 2 ∉ (⊥ : Subfield F₉) ∧
      (∃ S : Set (F₉ × F₉),
        IsCMaximalCircularPointSet (0, 0) (rootF₉ + 1) S ∧ Cardinal.mk S ≤ 2) ∧
      (∀ S : Set (F₉ × F₉),
        IsCMaximalCircularPointSet (0, 0) (rootF₉ + 1) S → Cardinal.mk S ≤ 2) := by
  obtain ⟨hchar, _, _, _, ha1_ne, ha1_sq⟩ := adjoinRoot_X_sq_add_one_props 3 (by decide)
  change ringChar F₉ = 3 at hchar; change rootF₉ + 1 ≠ 0 at ha1_ne
  change (rootF₉ + 1) ^ 2 ∉ (⊥ : Subfield F₉) at ha1_sq
  obtain ⟨S₀, hS₀⟩ := exists_isCMaximalCircularPointSet (0, 0) ha1_ne
  have hle : ∀ S : Set (F₉ × F₉), IsCMaximalCircularPointSet (0, 0) (rootF₉ + 1) S →
      Cardinal.mk S ≤ 2 := fun S hS ↦
    ((theorem_general_cMaximal (0, 0) ha1_ne hS).2.1 hchar).2.2 ha1_sq
  exact ⟨ha1_ne, ha1_sq, ⟨S₀, hS₀, hle S₀ hS₀⟩, hle⟩

/-- Non-vacuity witness over `F₄₉` (`ringChar F₄₉ = 7`) with `r = rootF₄₉`
(`r ^ 2 ∈ ⊥ ∧ r ∉ ⊥`): c-maximal circular point sets exist and have cardinality `3`. -/
theorem exists_cMaximal_F₄₉_root :
    rootF₄₉ ≠ 0 ∧ rootF₄₉ ^ 2 ∈ (⊥ : Subfield F₄₉) ∧ rootF₄₉ ∉ (⊥ : Subfield F₄₉) ∧
      (∃ S : Set (F₄₉ × F₄₉), IsCMaximalCircularPointSet (0, 0) rootF₄₉ S ∧ Cardinal.mk S = 3) ∧
      (∀ S : Set (F₄₉ × F₄₉),
        IsCMaximalCircularPointSet (0, 0) rootF₄₉ S → Cardinal.mk S = 3) := by
  obtain ⟨hchar, ha0, ha2, ha_nmem, _, _⟩ := adjoinRoot_X_sq_add_one_props 7 (by decide)
  have hroot : rootF₄₉ = AdjoinRoot.root (Polynomial.X ^ 2 + 1 : (ZMod 7)[X]) := rfl
  rw [← hroot] at ha0 ha2 ha_nmem; change ringChar F₄₉ = 7 at hchar
  have hp7 : 3 < ringChar F₄₉ := by rw [hchar]; decide
  obtain ⟨S₀, hS₀⟩ := exists_isCMaximalCircularPointSet (0, 0) ha0
  have hcard : ∀ S : Set (F₄₉ × F₄₉), IsCMaximalCircularPointSet (0, 0) rootF₄₉ S →
      Cardinal.mk S = 3 := fun S hS ↦ by
    have h := ((theorem_general_cMaximal (0, 0) ha0 hS).2.2.1 hp7
      not_exists_mem_bot_sq_add_one_F₄₉).2.1 ⟨ha2, ha_nmem⟩
    rw [hchar] at h; norm_num at h; exact h
  exact ⟨ha0, ha2, ha_nmem, ⟨S₀, hS₀, hcard S₀ hS₀⟩, hcard⟩

/-- Non-vacuity witness over `F₄₉` (`ringChar F₄₉ = 7`) with `r = rootF₄₉ + 1` (`r ^ 2 ∉ ⊥`):
c-maximal circular point sets exist and have cardinality at most `2`. -/
theorem exists_cMaximal_F₄₉_root_add_one :
    rootF₄₉ + 1 ≠ 0 ∧ (rootF₄₉ + 1) ^ 2 ∉ (⊥ : Subfield F₄₉) ∧
      (∃ S : Set (F₄₉ × F₄₉),
        IsCMaximalCircularPointSet (0, 0) (rootF₄₉ + 1) S ∧ Cardinal.mk S ≤ 2) ∧
      (∀ S : Set (F₄₉ × F₄₉),
        IsCMaximalCircularPointSet (0, 0) (rootF₄₉ + 1) S → Cardinal.mk S ≤ 2) := by
  obtain ⟨hchar, _, _, _, ha1_ne, ha1_sq⟩ := adjoinRoot_X_sq_add_one_props 7 (by decide)
  have hroot : rootF₄₉ = AdjoinRoot.root (Polynomial.X ^ 2 + 1 : (ZMod 7)[X]) := rfl
  rw [← hroot] at ha1_ne ha1_sq; change ringChar F₄₉ = 7 at hchar
  have hp7 : 3 < ringChar F₄₉ := by rw [hchar]; decide
  obtain ⟨S₀, hS₀⟩ := exists_isCMaximalCircularPointSet (0, 0) ha1_ne
  have hle : ∀ S : Set (F₄₉ × F₄₉), IsCMaximalCircularPointSet (0, 0) (rootF₄₉ + 1) S →
      Cardinal.mk S ≤ 2 := fun S hS ↦
    ((theorem_general_cMaximal (0, 0) ha1_ne hS).2.2.1 hp7
      not_exists_mem_bot_sq_add_one_F₄₉).2.2 ha1_sq
  exact ⟨ha1_ne, ha1_sq, ⟨S₀, hS₀, hle S₀ hS₀⟩, hle⟩

/-- Non-vacuity witness over `ℝ` (`CharZero ℝ`) with `r = Real.sqrt 2` (`r ^ 2 ∈ ⊥ ∧ r ∉ ⊥`):
c-maximal circular point sets exist and have cardinality `Cardinal.aleph0`. -/
theorem exists_cMaximal_real_sqrt_two :
    Real.sqrt 2 ≠ 0 ∧ Real.sqrt 2 ^ 2 ∈ (⊥ : Subfield ℝ) ∧ Real.sqrt 2 ∉ (⊥ : Subfield ℝ) ∧
      (∃ S : Set (ℝ × ℝ),
        IsCMaximalCircularPointSet (0, 0) (Real.sqrt 2) S ∧ Cardinal.mk S = Cardinal.aleph0) ∧
      (∀ S : Set (ℝ × ℝ),
        IsCMaximalCircularPointSet (0, 0) (Real.sqrt 2) S → Cardinal.mk S = Cardinal.aleph0) := by
  have hr0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hr2 : Real.sqrt 2 ^ 2 ∈ (⊥ : Subfield ℝ) := by
    rw [Real.sq_sqrt (by norm_num)]; exact ofNat_mem (⊥ : Subfield ℝ) 2
  have hr_nmem : Real.sqrt 2 ∉ (⊥ : Subfield ℝ) := by
    rw [Subfield.bot_eq_of_charZero]; rintro ⟨q, hq⟩; exact irrational_sqrt_two ⟨q, hq⟩
  obtain ⟨S₀, hS₀⟩ := exists_isCMaximalCircularPointSet (0, 0) hr0
  have hcard : ∀ S : Set (ℝ × ℝ), IsCMaximalCircularPointSet (0, 0) (Real.sqrt 2) S →
      Cardinal.mk S = Cardinal.aleph0 := fun S hS ↦
    ((theorem_general_cMaximal (0, 0) hr0 hS).2.2.2.2 inferInstance).2.1 ⟨hr2, hr_nmem⟩
  exact ⟨hr0, hr2, hr_nmem, ⟨S₀, hS₀, hcard S₀ hS₀⟩, hcard⟩

/-- Over `ℂ`, the nonzero radius `Complex.I` satisfies `Complex.I ^ 2 ∈ (⊥ : Subfield ℂ)` and
`Complex.I ∉ (⊥ : Subfield ℂ)`, while `1 ∈ (⊥ : Subfield ℂ)` satisfies
`Complex.I ^ 2 + 1 ^ 2 = 0`. -/
theorem exists_mem_bot_sq_add_sq_eq_zero_complex :
    Complex.I ≠ 0 ∧ Complex.I ^ 2 ∈ (⊥ : Subfield ℂ) ∧ Complex.I ∉ (⊥ : Subfield ℂ) ∧
      ∃ t ∈ (⊥ : Subfield ℂ), t ≠ 0 ∧ Complex.I ^ 2 + t ^ 2 = 0 := by
  have hi2 : Complex.I ^ 2 ∈ (⊥ : Subfield ℂ) := by
    rw [Complex.I_sq]; exact neg_mem (one_mem _)
  have hi_nmem : Complex.I ∉ (⊥ : Subfield ℂ) := by
    rw [Subfield.bot_eq_of_charZero]; rintro ⟨q, hq⟩
    have him := congrArg Complex.im hq; simp at him
  exact ⟨Complex.I_ne_zero, hi2, hi_nmem, 1, one_mem _, one_ne_zero, by simp [Complex.I_sq]⟩

/-- Non-vacuity and repaired proof witness over `ℂ` (`CharZero ℂ`) with `r = Complex.I`
(`r ^ 2 ∈ ⊥ ∧ r ∉ ⊥`): c-maximal circular point sets exist and have cardinality
`Cardinal.aleph0`. -/
theorem exists_cMaximal_complex_I :
    (∃ S : Set (ℂ × ℂ),
      IsCMaximalCircularPointSet (0, 0) Complex.I S ∧ Cardinal.mk S = Cardinal.aleph0) ∧
    (∀ S : Set (ℂ × ℂ),
      IsCMaximalCircularPointSet (0, 0) Complex.I S → Cardinal.mk S = Cardinal.aleph0) := by
  obtain ⟨hi0, hi2, hi_nmem, _⟩ := exists_mem_bot_sq_add_sq_eq_zero_complex
  obtain ⟨S₀, hS₀⟩ := exists_isCMaximalCircularPointSet (0, 0) hi0
  have hcard : ∀ S : Set (ℂ × ℂ), IsCMaximalCircularPointSet (0, 0) Complex.I S →
      Cardinal.mk S = Cardinal.aleph0 := fun S hS ↦
    ((theorem_general_cMaximal (0, 0) hi0 hS).2.2.2.2 inferInstance).2.1 ⟨hi2, hi_nmem⟩
  exact ⟨⟨S₀, hS₀, hcard S₀ hS₀⟩, hcard⟩

end ConcreteWitnesses

end FieldPlane
