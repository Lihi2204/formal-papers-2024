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

public import Papers.arxiv_2411_00648.PerfectDistances
public import Papers.arxiv_2411_00648.RotationGroup

import Papers.arxiv_2411_00648.PrimeField

/-!
# Square Roots in Circle Rotation Groups and Induced Perfect Distances

Formalization of the second part of Section 4.1 (Definition 4.8, Proposition 4.9, Example 4.10,
and Example 4.11) of Chris Busenhart, *Maximal Circular Point Sets over Arbitrary Fields and an
Application to Cryptography* (`arXiv:2411.00648v1`).

## Main declarations

- **Induced squared distance and circle square roots (Definition 4.8)**:
  `FieldPlane.inducedSqDist`, `FieldPlane.inducedSqDist_def`, `FieldPlane.inducedSqDist_apply`,
  `FieldPlane.inducedSqDist_eq_two_mul_radius_sub`, `FieldPlane.inducedSqDist_rotMul_self`,
  `FieldPlane.HasCircleSqrt`, `FieldPlane.hasCircleSqrt_def`, `FieldPlane.hasCircleSqrt_iff`,
  `FieldPlane.hasCircleSqrt_iff_exists_rotPow`, `FieldPlane.hasCircleSqrt_iff_exists_sq`,
  `FieldPlane.hasCircleSqrt_rotOne`, `FieldPlane.hasCircleSqrt_neg_radius_zero`,
  `FieldPlane.hasCircleSqrt_iff_isSquare_inducedSqDist`.
- **Perfect distances and square roots over prime fields (Proposition 4.9)**:
  `FieldPlane.isPerfectDistance_four_mul_sq_of_primeField`,
  `FieldPlane.not_prop_perf_and_square_root_as_stated`,
  `FieldPlane.hasCircleSqrt_iff_isPerfectDistance_induced`,
  `FieldPlane.primeField_ringChar_ne_iff_isEmpty_ringEquiv_zmod`,
  `FieldPlane.primeField_ringChar_notMem_two_three_five_iff`,
  `FieldPlane.hasCircleSqrt_iff_isPerfectDistance_induced_of_isEmpty_zmod`,
  `FieldPlane.hasCircleSqrt_zmod_seven_zero_one`,
  `FieldPlane.isPerfectDistance_induced_zmod_seven_zero_one`,
  `FieldPlane.hasCircleSqrt_zmod_seven_neg_one_zero`,
  `FieldPlane.isPerfectDistance_induced_zmod_seven_neg_one_zero`,
  `FieldPlane.hasCircleSqrt_and_not_isPerfectDistance_zmod_five`,
  `FieldPlane.hasCircleSqrt_and_not_isPerfectDistance_zmod_three`.
- **Pythagorean square-root example on `C((0, 0), 2)_ℚ` (Example 4.10)**:
  `FieldPlane.eight_fifths_six_fifths_mem_circle_two`,
  `FieldPlane.not_mem_circle_one_eight_fifths_six_fifths`,
  `FieldPlane.inducedSqDist_two_eight_fifths_six_fifths`,
  `FieldPlane.inducedSqDist_two_six_fifths_eight_fifths`,
  `FieldPlane.not_hasRationalSqDist_eight_fifths_six_fifths`,
  `FieldPlane.rotMul_two_eight_fifths_six_fifths`,
  `FieldPlane.inducedSqDist_two_fourteen_twentyfifths`,
  `FieldPlane.hasRationalSqDist_fourteen_twentyfifths_two_zero`,
  `FieldPlane.isPerfectDistance_two_fourteen_twentyfifths_sqDist`.
- **Parametrized maximal circular point set on `C((0, 0), 1)_ℚ` (Example 4.11)**:
  `FieldPlane.rotMul_one_paramNeTwo_sq`, `FieldPlane.rotMul_one_paramNeTwo_sq_neg_inv`,
  `FieldPlane.hasRationalSqDist_rotMul_one_paramNeTwo_sq_one_zero`,
  `FieldPlane.not_hasRationalSqDist_one_zero_zero_one`,
  `FieldPlane.range_rotMul_one_paramNeTwo_sq_eq`,
  `FieldPlane.range_rotMul_one_paramNeTwo_sq_nonneg_eq`,
  `FieldPlane.neg_one_zero_notMem_pos_range_rotMul_one_paramNeTwo_sq`,
  `FieldPlane.isCMaximalCircularPointSet_hasRationalSqDist_of_isPrimeField`,
  `FieldPlane.isCMaximal_range_rotMul_one_paramNeTwo_sq`.

## Source correspondence

- `arXiv:2411.00648v1`, Section 4.1:
  - Definition 4.8 (`FieldPlane.inducedSqDist`, `FieldPlane.HasCircleSqrt`);
  - Proposition 4.9, `\label{prop_perf_and_square_root}`
    (`FieldPlane.not_prop_perf_and_square_root_as_stated`,
    `FieldPlane.isPerfectDistance_four_mul_sq_of_primeField`,
    `FieldPlane.hasCircleSqrt_iff_isPerfectDistance_induced`,
    `FieldPlane.hasCircleSqrt_iff_isPerfectDistance_induced_of_isEmpty_zmod`);
  - Example 4.10 (`FieldPlane.eight_fifths_six_fifths_mem_circle_two`,
    `FieldPlane.inducedSqDist_two_eight_fifths_six_fifths`,
    `FieldPlane.not_hasRationalSqDist_eight_fifths_six_fifths`,
    `FieldPlane.rotMul_two_eight_fifths_six_fifths`,
    `FieldPlane.inducedSqDist_two_fourteen_twentyfifths`,
    `FieldPlane.hasRationalSqDist_fourteen_twentyfifths_two_zero`,
    `FieldPlane.isPerfectDistance_two_fourteen_twentyfifths_sqDist`);
  - Example 4.11 (`FieldPlane.rotMul_one_paramNeTwo_sq`,
    `FieldPlane.rotMul_one_paramNeTwo_sq_neg_inv`,
    `FieldPlane.hasRationalSqDist_rotMul_one_paramNeTwo_sq_one_zero`,
    `FieldPlane.not_hasRationalSqDist_one_zero_zero_one`,
    `FieldPlane.range_rotMul_one_paramNeTwo_sq_eq`,
    `FieldPlane.isCMaximal_range_rotMul_one_paramNeTwo_sq`).

## Formalization Notes

- In Section 4.1 (`arXiv:2411.00648v1`), Proposition 4.9
  omits the hypothesis `(a₁, a₂) ≠ (r, 0)`: the neutral element `(r, 0)` has square root `(r, 0)`
  while its induced squared distance `0` is not perfect
  (`FieldPlane.not_prop_perf_and_square_root_as_stated`). In addition, the forward proof invokes
  Lemma 3.19, which requires `q ≠ 4 * r ^ 2`, without separately
  treating the antipodal point `(-r, 0)` where the induced squared distance equals `4 * r ^ 2`
  (handled here via `FieldPlane.isPerfectDistance_four_mul_sq_of_primeField`, where
  `ringChar F ∉ {2, 3, 5}` is used), and the display in line 1666 omits dividing
  `(a₁ - r) ^ 2 + a₂ ^ 2 = 2 * r ^ 2 - 2 * a₁ * r` by `4` (the following sentence correctly divides
  the square root by `2`).
- In Example 4.10 (line 1679), `(8 / 5, 6 / 5)` is written as a member of `C((0, 0), 1)_ℚ` rather
  than `C((0, 0), 2)_ℚ`, and line 1680 writes `D²((8 / 5, 6 / 5), (2, 0)) = (64 + 16) / 25 = 16 / 5`
  (the value for `(6 / 5, 8 / 5)`) instead of `(4 + 36) / 25 = 8 / 5`; both `8 / 5` and `16 / 5`
  are non-squares in `ℚ`, so `¬ HasRationalSqDist (8 / 5, 6 / 5) (2, 0)` still holds.
- In Example 4.11 (line 1691), the base point of the rational-distance set is written `(0, 1)`
  instead of `(1, 0)` (`FieldPlane.not_hasRationalSqDist_one_zero_zero_one`), and restricting the
  parameter strictly to `t ∈ ℚ₊` (`0 < t`) omits `t = 0` corresponding to `(-1, 0)`
  (`FieldPlane.neg_one_zero_notMem_pos_range_rotMul_one_paramNeTwo_sq`, whereas `0 ≤ t` or `t ∈ ℚ`
  yields the full maximal circular point set).
-/

@[expose] public section

namespace FieldPlane

/-! ### 1. Induced Squared Distance and Circle Square Roots (Definition 4.8) -/

section InducedSqDistAndCircleSqrt

variable {F : Type*} [Field F]

/-- The squared distance `D²(A, (r, 0))` induced by `A : F × F` with respect to
`circle (0, 0) r`. -/
def inducedSqDist (r : F) (A : F × F) : F := sqDist A (r, 0)

theorem inducedSqDist_def (r : F) (A : F × F) :
    inducedSqDist r A = sqDist A (r, 0) := rfl

@[simp, grind =] theorem inducedSqDist_apply (r : F) (A : F × F) :
    inducedSqDist r A = (A.1 - r) ^ 2 + A.2 ^ 2 := by
  simp [inducedSqDist_def]

/-- `inducedSqDist r A` is the squared distance from `A` to the rotation identity `rotOne r`. -/
theorem inducedSqDist_eq_sqDist_rotOne (r : F) (A : F × F) :
    inducedSqDist r A = sqDist A (rotOne r) := rfl

/-- The induced squared distance at `(r, 0)` vanishes. -/
theorem inducedSqDist_self (r : F) : inducedSqDist r (r, 0) = 0 := by simp

/-- The induced squared distance at `rotOne r` vanishes. -/
theorem inducedSqDist_rotOne (r : F) : inducedSqDist r (rotOne r) = 0 := by simp

/-- At the antipodal point `(-r, 0)`, the induced squared distance equals `4 * r ^ 2`. -/
theorem inducedSqDist_neg_radius_zero (r : F) : inducedSqDist r (-r, 0) = 4 * r ^ 2 := by
  rw [inducedSqDist_apply]
  ring

/-- For any `A ∈ circle (0, 0) r`, `inducedSqDist r A = 2 * r ^ 2 - 2 * A.1 * r`. -/
theorem inducedSqDist_eq_two_mul_radius_sub {r : F} {A : F × F} (hA : A ∈ circle (0, 0) r) :
    inducedSqDist r A = 2 * r ^ 2 - 2 * A.1 * r := by
  rw [mem_circle_zero_origin_iff] at hA
  rw [inducedSqDist_apply]
  linear_combination hA

/-- For `B ∈ circle (0, 0) r` and `r ≠ 0`, the squared distance induced by `rotMul r B B` equals
`4 * B.2 ^ 2`. -/
theorem inducedSqDist_rotMul_self {r : F} (hr : r ≠ 0) {B : F × F} (hB : B ∈ circle (0, 0) r) :
    inducedSqDist r (rotMul r B B) = 4 * B.2 ^ 2 := by
  rw [mem_circle_zero_origin_iff] at hB
  rw [inducedSqDist_apply, rotMul_apply]
  field_simp
  linear_combination (B.1 ^ 2 + B.2 ^ 2 - r ^ 2) * hB

/-- A point `A : F × F` has a square root in the rotation group on `circle (0, 0) r` if
`A ∈ circle (0, 0) r` and `rotMul r B B = A` for some `B ∈ circle (0, 0) r`. -/
def HasCircleSqrt (r : F) (A : F × F) : Prop :=
  A ∈ circle (0, 0) r ∧ ∃ B ∈ circle (0, 0) r, rotMul r B B = A

theorem hasCircleSqrt_def (r : F) (A : F × F) :
    HasCircleSqrt r A ↔ A ∈ circle (0, 0) r ∧ ∃ B ∈ circle (0, 0) r, rotMul r B B = A := Iff.rfl

theorem hasCircleSqrt_iff (r : F) (A : F × F) :
    HasCircleSqrt r A ↔
      A ∈ circle (0, 0) r ∧
        ∃ b₁ b₂ : F, b₁ ^ 2 + b₂ ^ 2 = r ^ 2 ∧
          ((b₁ ^ 2 - b₂ ^ 2) / r, 2 * b₁ * b₂ / r) = A := by
  rw [hasCircleSqrt_def]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨⟨b₁, b₂⟩, hB, rfl⟩
    rw [mem_circle_zero_origin_iff] at hB
    refine ⟨b₁, b₂, hB, ?_⟩
    ext <;> simp only [rotMul_apply] <;> ring
  · rintro ⟨b₁, b₂, hB, hrot⟩
    refine ⟨(b₁, b₂), (mem_circle_zero_origin_iff r (b₁, b₂)).mpr hB, ?_⟩
    rw [← hrot]
    ext <;> simp only [rotMul_apply] <;> ring

/-- When `r ≠ 0`, `HasCircleSqrt r A` holds iff `rotPow r B 2 = A` for some
`B ∈ circle (0, 0) r`. -/
theorem hasCircleSqrt_iff_exists_rotPow {r : F} (hr : r ≠ 0) (A : F × F) :
    HasCircleSqrt r A ↔ ∃ B ∈ circle (0, 0) r, rotPow r B 2 = A := by
  rw [hasCircleSqrt_def]
  have hpow : ∀ B : F × F, rotPow r B 2 = rotMul r B B := fun B ↦ by
    rw [rotPow_succ, rotPow_one hr]
  constructor
  · rintro ⟨_, B, hB, hBB⟩
    exact ⟨B, hB, (hpow B).trans hBB⟩
  · rintro ⟨B, hB, rfl⟩
    exact ⟨rotPow_mem_circle hr hB 2, B, hB, (hpow B).symm⟩

/-- Characterization of `HasCircleSqrt r A` as existence of a square root in
`circleCommGroup hr`. -/
theorem hasCircleSqrt_iff_exists_sq {r : F} (hr : r ≠ 0) {A : F × F} (hA : A ∈ circle (0, 0) r) :
    HasCircleSqrt r A ↔
      let _ := circleCommGroup hr
      ∃ B : ↥(circle (0, 0) r), B ^ 2 = ⟨A, hA⟩ := by
  rw [hasCircleSqrt_iff_exists_rotPow hr]
  let _ := circleCommGroup hr
  dsimp only
  constructor
  · rintro ⟨B, hB, hpow⟩
    refine ⟨⟨B, hB⟩, Subtype.ext ?_⟩
    simpa [coe_pow_circleCommGroup hr] using hpow
  · rintro ⟨B, hpow⟩
    refine ⟨B.1, B.2, ?_⟩
    have hval := congrArg Subtype.val hpow
    simpa [coe_pow_circleCommGroup hr] using hval

/-- The rotation identity `rotOne r = (r, 0)` has itself as a circle square root when `r ≠ 0`. -/
theorem hasCircleSqrt_rotOne {r : F} (hr : r ≠ 0) : HasCircleSqrt r (rotOne r) :=
  ⟨rotOne_mem_circle r, rotOne r, rotOne_mem_circle r, rotOne_rotMul hr (rotOne r)⟩

/-- The antipodal point `(-r, 0)` has `(0, r)` as a circle square root when `r ≠ 0`. -/
theorem hasCircleSqrt_neg_radius_zero {r : F} (hr : r ≠ 0) : HasCircleSqrt r (-r, 0) := by
  refine ⟨by simp, (0, r), by simp, ?_⟩
  ext <;> simp only [rotMul_apply] <;> field_simp <;> ring

/-- Over any field `F` of characteristic `≠ 2` with `r ≠ 0`, a point `A ∈ circle (0, 0) r` has a
square root in the rotation group if and only if `inducedSqDist r A` is a square in `F`. -/
theorem hasCircleSqrt_iff_isSquare_inducedSqDist (h2 : ringChar F ≠ 2) {r : F} (hr : r ≠ 0)
    {A : F × F} (hA : A ∈ circle (0, 0) r) :
    HasCircleSqrt r A ↔ IsSquare (inducedSqDist r A) := by
  have h2F : (2 : F) ≠ 0 := Ring.two_ne_zero h2
  constructor
  · rintro ⟨_, B, hB, rfl⟩
    rw [inducedSqDist_rotMul_self hr hB]
    exact ⟨2 * B.2, by ring⟩
  · rintro ⟨d, hd⟩
    by_cases hAne : A = (r, 0)
    · subst hAne
      exact hasCircleSqrt_rotOne hr
    · set q : F := inducedSqDist r A
      have hq_sub : q = 2 * r ^ 2 - 2 * A.1 * r := inducedSqDist_eq_two_mul_radius_sub hA
      have hq0 : q ≠ 0 :=
        sqDist_ne_zero_of_mem_circle h2 hr hA (rotOne_mem_circle r) hAne
      have hd2 : d ^ 2 = q := by simpa [sq] using hd.symm
      have hd0 : d ≠ 0 := fun h0 ↦ hq0 (by rw [← hd2, h0, zero_pow two_ne_zero])
      let b₂ : F := d / 2
      let b₁ : F := r * A.2 / (2 * b₂)
      have h2b2_d : 2 * b₂ = d := mul_div_cancel₀ d h2F
      have hb₁d : b₁ * d = r * A.2 := by
        dsimp [b₁]
        rw [h2b2_d, div_mul_cancel₀ _ hd0]
      have hA_eq : A.1 ^ 2 + A.2 ^ 2 = r ^ 2 := (mem_circle_zero_origin_iff r A).mp hA
      have h2b2 : 2 * b₂ ^ 2 = r * (r - A.1) := by
        have hmul : 2 * (2 * b₂ ^ 2 - r * (r - A.1)) = 0 := by
          linear_combination (2 * b₂ + d) * h2b2_d + hd2 + hq_sub
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2F)
      have h2b1 : 2 * b₁ ^ 2 = r * (r + A.1) := by
        have hmul : (2 * b₁ ^ 2 - r * (r + A.1)) * q = 0 := by
          linear_combination
            -2 * b₁ ^ 2 * hd2 + 2 * (b₁ * d + r * A.2) * hb₁d -
            r * (r + A.1) * hq_sub + 2 * r ^ 2 * hA_eq
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hq0)
      have hb_cir : b₁ ^ 2 + b₂ ^ 2 = r ^ 2 := by
        have hmul : 2 * (b₁ ^ 2 + b₂ ^ 2 - r ^ 2) = 0 := by
          linear_combination h2b1 + h2b2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2F)
      have hb_diff : b₁ ^ 2 - b₂ ^ 2 = r * A.1 := by
        have hmul : 2 * (b₁ ^ 2 - b₂ ^ 2 - r * A.1) = 0 := by
          linear_combination h2b1 - h2b2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2F)
      refine ⟨hA, (b₁, b₂), (mem_circle_zero_origin_iff r (b₁, b₂)).mpr hb_cir, ?_⟩
      ext <;> simp only [rotMul_apply]
      · rw [show b₁ * b₁ - b₂ * b₂ = b₁ ^ 2 - b₂ ^ 2 by ring, hb_diff, mul_div_cancel_left₀ _ hr]
      · rw [show b₁ * b₂ + b₂ * b₁ = b₁ * (2 * b₂) by ring, h2b2_d, hb₁d,
          mul_div_cancel_left₀ _ hr]

end InducedSqDistAndCircleSqrt

/-! ### 2. Antipodal Perfect Distance, Erratum 2, and Proposition 4.9 -/

section PrimeFieldSqrtAndPerfectDistances

private lemma natCast_ne_zero_of_prime_ne_ringChar {F : Type*} [Field F] {p : ℕ}
    (hp : p.Prime) (hchar : ringChar F ≠ p) : (p : F) ≠ 0 := by
  intro hp0
  rcases hp.eq_one_or_self_of_dvd (ringChar F) (ringChar.dvd hp0) with h1 | hp'
  · exact CharP.char_ne_one F (ringChar F) h1
  · exact hchar hp'

/-- Over any prime field `F` of characteristic different from `2, 3, 5`, the diameter squared
distance `4 * r ^ 2` is perfect with respect to `circle M r` whenever `r ≠ 0`, witnessed after
translation to `(0, 0)` by `(r, 0)`, `(-r, 0)`, and `(-7 / 25 * r, 24 / 25 * r)`. -/
theorem isPerfectDistance_four_mul_sq_of_primeField {F : Type*} [Field F] (hF : IsPrimeField F)
    (h2 : ringChar F ≠ 2) (h3 : ringChar F ≠ 3) (h5 : ringChar F ≠ 5) (M : F × F)
    {r : F} (hr : r ≠ 0) : IsPerfectDistance M r (4 * r ^ 2) := by
  rw [isPerfectDistance_zero_origin, isPerfectDistance_iff]
  have h2F : (2 : F) ≠ 0 := Ring.two_ne_zero h2
  have h3F : (3 : F) ≠ 0 := natCast_ne_zero_of_prime_ne_ringChar (by decide) h3
  have h5F : (5 : F) ≠ 0 := natCast_ne_zero_of_prime_ne_ringChar (by decide) h5
  have h25 : (25 : F) ≠ 0 := by
    rw [show (25 : F) = 5 * 5 by norm_num]
    exact mul_ne_zero h5F h5F
  have h24 : (24 : F) ≠ 0 := by
    rw [show (24 : F) = 2 * 2 * 2 * 3 by norm_num]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2F h2F) h2F) h3F
  let P₁ : F × F := (r, 0)
  let P₂ : F × F := (-r, 0)
  let P₃ : F × F := (-7 / 25 * r, 24 / 25 * r)
  have hP₁ : P₁ ∈ circle (0, 0) r := by simp [P₁]
  have hP₂ : P₂ ∈ circle (0, 0) r := by simp [P₂]
  have hP₃ : P₃ ∈ circle (0, 0) r := by
    rw [mem_circle_zero_origin_iff]
    dsimp [P₃]
    field_simp
    ring
  have h12 : P₁ ≠ P₂ := fun h ↦
    (mul_eq_zero.mp (by linear_combination congrArg Prod.fst h : 2 * r = 0)).elim h2F hr
  have hy3_ne : (24 : F) / 25 * r ≠ 0 := mul_ne_zero (div_ne_zero h24 h25) hr
  have h13 : P₁ ≠ P₃ := fun h ↦ hy3_ne (congrArg Prod.snd h).symm
  have h23 : P₂ ≠ P₃ := fun h ↦ hy3_ne (congrArg Prod.snd h).symm
  have hbot : ∀ x : F, IsPrimeSquare (x ^ 2) := fun x ↦
    isPrimeSquare_sq_of_mem_bot ((isPrimeField_iff_forall_mem_bot F).mp hF x)
  refine ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, h12, h13, h23,
    by rw [sqDist_apply]; dsimp [P₁, P₂]; ring, ?_, ?_, ?_⟩
  · rw [hasRationalSqDist_def, sqDist_apply,
      show (P₁.1 - P₂.1) ^ 2 + (P₁.2 - P₂.2) ^ 2 = (2 * r) ^ 2 by dsimp [P₁, P₂]; ring]
    exact hbot (2 * r)
  · rw [hasRationalSqDist_def, sqDist_apply,
      show (P₁.1 - P₃.1) ^ 2 + (P₁.2 - P₃.2) ^ 2 = (8 / 5 * r) ^ 2 by
        dsimp [P₁, P₃]; field_simp; ring]
    exact hbot (8 / 5 * r)
  · rw [hasRationalSqDist_def, sqDist_apply,
      show (P₂.1 - P₃.1) ^ 2 + (P₂.2 - P₃.2) ^ 2 = (6 / 5 * r) ^ 2 by
        dsimp [P₂, P₃]; field_simp; ring]
    exact hbot (6 / 5 * r)

/-- Over the prime field `ℚ` (`ringChar ℚ ∉ {2, 3, 5}`) with radius `1 ≠ 0`, the rotation
identity `(1, 0) ∈ circle (0, 0) 1` has a circle square root while `inducedSqDist 1 (1, 0)` is
not a perfect distance. -/
theorem not_prop_perf_and_square_root_as_stated :
    IsPrimeField ℚ ∧
      (ringChar ℚ ≠ 2 ∧ ringChar ℚ ≠ 3 ∧ ringChar ℚ ≠ 5) ∧
      (1 : ℚ) ≠ 0 ∧
      ((1 : ℚ), 0) ∈ circle (0, 0) (1 : ℚ) ∧
      HasCircleSqrt (1 : ℚ) (1, 0) ∧
      ¬ IsPerfectDistance (0, 0) (1 : ℚ) (inducedSqDist 1 (1, 0)) := by
  have hchar2 : ringChar ℚ ≠ 2 := by rw [ringChar.eq_zero]; decide
  refine ⟨isPrimeField_rat, ⟨hchar2, by rw [ringChar.eq_zero]; decide,
      by rw [ringChar.eq_zero]; decide⟩,
    one_ne_zero, rotOne_mem_circle 1, hasCircleSqrt_rotOne one_ne_zero, fun hperf ↦ ?_⟩
  exact hperf.ne_zero hchar2 one_ne_zero (inducedSqDist_self 1)

/-- Over a prime field `F` of characteristic different from `2, 3, 5`, for `r ≠ 0` and
`A ∈ circle (0, 0) r` with `A ≠ (r, 0)`, `A` has a square root in the rotation group if and only
if `inducedSqDist r A` is perfect with respect to `circle (0, 0) r`. -/
theorem hasCircleSqrt_iff_isPerfectDistance_induced {F : Type*} [Field F] (hF : IsPrimeField F)
    (h2 : ringChar F ≠ 2) (h3 : ringChar F ≠ 3) (h5 : ringChar F ≠ 5) {r : F} (hr : r ≠ 0)
    {A : F × F} (hA : A ∈ circle (0, 0) r) (hAne : A ≠ (r, 0)) :
    HasCircleSqrt r A ↔ IsPerfectDistance (0, 0) r (inducedSqDist r A) := by
  rw [hasCircleSqrt_iff_isSquare_inducedSqDist h2 hr hA]
  constructor
  · intro hsq
    have hqsq : IsPrimeSquare (inducedSqDist r A) := (isPrimeSquare_iff_isSquare hF).mpr hsq
    have hq0 : inducedSqDist r A ≠ 0 :=
      sqDist_ne_zero_of_mem_circle h2 hr hA (rotOne_mem_circle r) hAne
    by_cases hq4 : inducedSqDist r A = 4 * r ^ 2
    · rw [hq4]
      exact isPerfectDistance_four_mul_sq_of_primeField hF h2 h3 h5 (0, 0) hr
    · exact isPerfectDistance_of_mem_circle_primeField hF h2 hr hqsq hq0 hq4 hA
        (rotOne_mem_circle r) (inducedSqDist_def r A).symm
  · intro hperf
    exact hperf.isPrimeSquare.isSquare

/-- For any prime field `F` and prime `p`, `ringChar F ≠ p` holds if and only if `F` is not
ring-isomorphic to `ZMod p`. -/
theorem primeField_ringChar_ne_iff_isEmpty_ringEquiv_zmod {F : Type*} [Field F]
    (hF : IsPrimeField F) {p : ℕ} (hp : p.Prime) :
    ringChar F ≠ p ↔ IsEmpty (F ≃+* ZMod p) := by
  rw [← not_nonempty_iff]
  refine not_congr ⟨fun hchar ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have hFact : Fact p.Prime := ⟨hp⟩
    have hCharP : CharP F p := ringChar.of_eq hchar
    exact (isPrimeField_charP_iff_nonempty_ringEquiv_zmod p).mp hF
  · by_contra hne
    have hp0 : (p : F) = 0 := e.injective (by rw [map_natCast, ZMod.natCast_self, map_zero])
    exact natCast_ne_zero_of_prime_ne_ringChar hp hne hp0

/-- For any prime field `F`, `ringChar F ∉ {2, 3, 5}` is equivalent to `F` not being
ring-isomorphic to `ZMod 2`, `ZMod 3`, or `ZMod 5`. -/
theorem primeField_ringChar_notMem_two_three_five_iff {F : Type*} [Field F]
    (hF : IsPrimeField F) :
    ringChar F ∉ ({2, 3, 5} : Set ℕ) ↔
      IsEmpty (F ≃+* ZMod 2) ∧ IsEmpty (F ≃+* ZMod 3) ∧ IsEmpty (F ≃+* ZMod 5) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, ← ne_eq]
  rw [primeField_ringChar_ne_iff_isEmpty_ringEquiv_zmod hF (by decide),
    primeField_ringChar_ne_iff_isEmpty_ringEquiv_zmod hF (by decide),
    primeField_ringChar_ne_iff_isEmpty_ringEquiv_zmod hF (by decide)]

/-- Over a prime field `F` not ring-isomorphic to `ZMod 2`, `ZMod 3`, or `ZMod 5`, for `r ≠ 0`
and `A ∈ circle (0, 0) r` with `A ≠ (r, 0)`, `A` has a circle square root if and only if
`inducedSqDist r A` is perfect with respect to `circle (0, 0) r`. -/
theorem hasCircleSqrt_iff_isPerfectDistance_induced_of_isEmpty_zmod {F : Type*} [Field F]
    (hF : IsPrimeField F) (h2 : IsEmpty (F ≃+* ZMod 2)) (h3 : IsEmpty (F ≃+* ZMod 3))
    (h5 : IsEmpty (F ≃+* ZMod 5)) {r : F} (hr : r ≠ 0) {A : F × F}
    (hA : A ∈ circle (0, 0) r) (hAne : A ≠ (r, 0)) :
    HasCircleSqrt r A ↔ IsPerfectDistance (0, 0) r (inducedSqDist r A) := by
  obtain ⟨hc2, hc3, hc5⟩ := by
    have h := (primeField_ringChar_notMem_two_three_five_iff hF).mpr ⟨h2, h3, h5⟩
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, ← ne_eq] using h
  exact hasCircleSqrt_iff_isPerfectDistance_induced hF hc2 hc3 hc5 hr hA hAne

section ZModNonVacuityAndSharpness

local instance instFactPrimeSevenSqrt : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrimeFiveSqrt : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeThreeSqrt : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Over `ZMod 7`, `(5, 5)` squares to `(0, 1)` under `rotMul 1`. -/
theorem rotMul_one_zmod_seven_five_five :
    rotMul (1 : ZMod 7) (5, 5) (5, 5) = (0, 1) := by
  ext <;> simp only [rotMul_apply, div_one] <;> decide

/-- Non-vacuity check on `ZMod 7`: `(0, 1) ∈ circle (0, 0) 1` has circle square root `(5, 5)`. -/
theorem hasCircleSqrt_zmod_seven_zero_one : HasCircleSqrt (1 : ZMod 7) (0, 1) :=
  ⟨by rw [mem_circle_zero_origin_iff]; decide, (5, 5),
    by rw [mem_circle_zero_origin_iff]; decide, rotMul_one_zmod_seven_five_five⟩

/-- Over `ZMod 7`, the squared distance `inducedSqDist 1 (0, 1)` is perfect with respect to
`circle (0, 0) 1`. -/
theorem isPerfectDistance_induced_zmod_seven_zero_one :
    IsPerfectDistance (0, 0) (1 : ZMod 7) (inducedSqDist 1 (0, 1)) := by
  refine (hasCircleSqrt_iff_isPerfectDistance_induced (isPrimeField_zmod 7)
    (by rw [ZMod.ringChar_zmod_n]; decide) (by rw [ZMod.ringChar_zmod_n]; decide)
    (by rw [ZMod.ringChar_zmod_n]; decide) (by decide)
    hasCircleSqrt_zmod_seven_zero_one.1 (by decide)).mp hasCircleSqrt_zmod_seven_zero_one

/-- Over `ZMod 7`, `(0, 1)` squares to `(-1, 0)` under `rotMul 1`. -/
theorem rotMul_one_zmod_seven_zero_one :
    rotMul (1 : ZMod 7) (0, 1) (0, 1) = (-1, 0) := by
  ext <;> simp only [rotMul_apply, div_one] <;> decide

/-- Non-vacuity check on `ZMod 7`: `(-1, 0) ∈ circle (0, 0) 1` has circle square root `(0, 1)`. -/
theorem hasCircleSqrt_zmod_seven_neg_one_zero : HasCircleSqrt (1 : ZMod 7) (-1, 0) :=
  hasCircleSqrt_neg_radius_zero (by decide)

/-- Over `ZMod 7`, the squared distance `inducedSqDist 1 (-1, 0)` at the antipodal point is
perfect with respect to `circle (0, 0) 1`. -/
theorem isPerfectDistance_induced_zmod_seven_neg_one_zero :
    IsPerfectDistance (0, 0) (1 : ZMod 7) (inducedSqDist 1 (-1, 0)) := by
  refine (hasCircleSqrt_iff_isPerfectDistance_induced (isPrimeField_zmod 7)
    (by rw [ZMod.ringChar_zmod_n]; decide) (by rw [ZMod.ringChar_zmod_n]; decide)
    (by rw [ZMod.ringChar_zmod_n]; decide) (by decide)
    hasCircleSqrt_zmod_seven_neg_one_zero.1 (by decide)).mp hasCircleSqrt_zmod_seven_neg_one_zero

/-- Over `ZMod 7`, `(2, 2) ∈ circle (0, 0) 1` has no circle square root (`inducedSqDist = 5`). -/
theorem not_hasCircleSqrt_zmod_seven_two_two : ¬ HasCircleSqrt (1 : ZMod 7) (2, 2) := by
  rw [hasCircleSqrt_iff_isSquare_inducedSqDist (by rw [ZMod.ringChar_zmod_n]; decide)
    (by decide) (by rw [mem_circle_zero_origin_iff]; decide), isSquare_zmod_seven_iff,
    inducedSqDist_apply]
  decide

/-- Hypothesis sharpness for `ringChar F ≠ 5`: on `circle (0, 0) (1 : ZMod 5)`, the antipodal
point `(-1, 0) ≠ (1, 0)` has circle square root `(0, 1)`, whereas `inducedSqDist 1 (-1, 0) = 4`
is not perfect. -/
theorem hasCircleSqrt_and_not_isPerfectDistance_zmod_five :
    ((-1 : ZMod 5), 0) ≠ (1, 0) ∧
      HasCircleSqrt (1 : ZMod 5) (-1, 0) ∧
      ¬ IsPerfectDistance (0, 0) (1 : ZMod 5) (inducedSqDist 1 (-1, 0)) := by
  refine ⟨by decide, hasCircleSqrt_neg_radius_zero (by decide), ?_⟩
  rw [inducedSqDist_neg_radius_zero, one_pow, mul_one]
  exact not_isPerfectDistance_zmod_five_four

/-- Hypothesis sharpness for `ringChar F ≠ 3`: on `circle (0, 0) (1 : ZMod 3)`, the antipodal
point `(-1, 0) ≠ (1, 0)` has circle square root `(0, 1)`, whereas `inducedSqDist 1 (-1, 0)` is
not perfect. -/
theorem hasCircleSqrt_and_not_isPerfectDistance_zmod_three :
    ((-1 : ZMod 3), 0) ≠ (1, 0) ∧
      HasCircleSqrt (1 : ZMod 3) (-1, 0) ∧
      ¬ IsPerfectDistance (0, 0) (1 : ZMod 3) (inducedSqDist 1 (-1, 0)) := by
  refine ⟨by decide, hasCircleSqrt_neg_radius_zero (by decide), ?_⟩
  rw [isPerfectDistance_iff]
  rintro ⟨⟨x₁, y₁⟩, h1, ⟨x₂, y₂⟩, h2, ⟨x₃, y₃⟩, h3, h12, h13, h23, -, r12, r13, r23⟩
  rw [mem_circle_zero_origin_iff] at h1 h2 h3
  rw [hasRationalSqDist_def, isPrimeSquare_zmod_iff, sqDist_apply] at r12 r13 r23
  have hsq3 : ∀ z : ZMod 3, IsSquare z ↔ z = 0 ∨ z = 1 := fun z ↦ by
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, by rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩
    subst hw
    fin_cases w <;> decide
  rw [hsq3] at r12 r13 r23
  fin_cases x₁ <;> fin_cases y₁ <;> try (revert h1; decide)
  all_goals
    fin_cases x₂ <;> fin_cases y₂ <;> try (revert h2; decide)
    all_goals
      fin_cases x₃ <;> fin_cases y₃ <;>
        revert h3 h12 h13 h23 r12 r13 r23 <;> decide

end ZModNonVacuityAndSharpness

end PrimeFieldSqrtAndPerfectDistances

/-! ### 3. Example 4.10: Constructing Perfect Distances on `C((0, 0), 2)_ℚ` -/

section ExampleFourTen

/-- The rational point `(8 / 5, 6 / 5)` lies on `circle (0, 0) (2 : ℚ)`. -/
theorem eight_fifths_six_fifths_mem_circle_two :
    ((8 / 5 : ℚ), 6 / 5) ∈ circle (0, 0) (2 : ℚ) := by
  rw [mem_circle_zero_origin_iff]
  norm_num

/-- The rational point `(8 / 5, 6 / 5)` does not lie on `circle (0, 0) (1 : ℚ)`. -/
theorem not_mem_circle_one_eight_fifths_six_fifths :
    ((8 / 5 : ℚ), 6 / 5) ∉ circle (0, 0) (1 : ℚ) := by
  rw [mem_circle_zero_origin_iff]
  norm_num

/-- The squared distance induced by `(8 / 5, 6 / 5)` on `circle (0, 0) (2 : ℚ)` equals `8 / 5`. -/
theorem inducedSqDist_two_eight_fifths_six_fifths :
    inducedSqDist (2 : ℚ) (8 / 5, 6 / 5) = 8 / 5 := by
  rw [inducedSqDist_apply]
  norm_num

/-- The squared distance induced by `(6 / 5, 8 / 5)` on `circle (0, 0) (2 : ℚ)` equals `16 / 5`. -/
theorem inducedSqDist_two_six_fifths_eight_fifths :
    inducedSqDist (2 : ℚ) (6 / 5, 8 / 5) = 16 / 5 := by
  rw [inducedSqDist_apply]
  norm_num

/-- Over `ℚ`, the points `(8 / 5, 6 / 5)` and `(2, 0)` do not have rational squared distance. -/
theorem not_hasRationalSqDist_eight_fifths_six_fifths :
    ¬ HasRationalSqDist ((8 / 5 : ℚ), 6 / 5) (2, 0) := by
  rw [hasRationalSqDist_def, isPrimeSquare_rat_iff, ← inducedSqDist_def,
    inducedSqDist_two_eight_fifths_six_fifths]
  intro hsq
  have h40 : IsSquare ((40 : ℕ) : ℚ) := by
    rw [show ((40 : ℕ) : ℚ) = (8 / 5 : ℚ) * (5 : ℚ) ^ 2 by norm_num]
    exact hsq.mul ⟨5, by ring⟩
  rcases Rat.isSquare_natCast_iff.mp h40 with ⟨n, hn⟩
  by_cases hn6 : n ≤ 6
  · have hle : n * n ≤ 36 := Nat.mul_le_mul hn6 hn6
    omega
  · have hn7 : 7 ≤ n := by omega
    have hge : 49 ≤ n * n := Nat.mul_le_mul hn7 hn7
    omega

/-- Squaring `(8 / 5, 6 / 5)` under `rotMul (2 : ℚ)` yields `(14 / 25, 48 / 25)`. -/
theorem rotMul_two_eight_fifths_six_fifths :
    rotMul (2 : ℚ) (8 / 5, 6 / 5) (8 / 5, 6 / 5) = (14 / 25, 48 / 25) := by
  ext <;> simp only [rotMul_apply] <;> norm_num

/-- `(14 / 25, 48 / 25)` lies on `circle (0, 0) (2 : ℚ)`. -/
theorem fourteen_twentyfifths_mem_circle_two :
    ((14 / 25 : ℚ), 48 / 25) ∈ circle (0, 0) (2 : ℚ) := by
  rw [← rotMul_two_eight_fifths_six_fifths]
  exact rotMul_mem_circle (by norm_num) eight_fifths_six_fifths_mem_circle_two
    eight_fifths_six_fifths_mem_circle_two

/-- `(14 / 25, 48 / 25)` has circle square root `(8 / 5, 6 / 5)` on `circle (0, 0) (2 : ℚ)`. -/
theorem hasCircleSqrt_two_fourteen_twentyfifths :
    HasCircleSqrt (2 : ℚ) (14 / 25, 48 / 25) :=
  ⟨fourteen_twentyfifths_mem_circle_two, (8 / 5, 6 / 5),
    eight_fifths_six_fifths_mem_circle_two, rotMul_two_eight_fifths_six_fifths⟩

/-- The squared distance induced by `(14 / 25, 48 / 25)` on `circle (0, 0) (2 : ℚ)` equals
`(12 / 5) ^ 2`. -/
theorem inducedSqDist_two_fourteen_twentyfifths :
    inducedSqDist (2 : ℚ) (14 / 25, 48 / 25) = (12 / 5) ^ 2 := by
  rw [inducedSqDist_apply]
  norm_num

/-- Over `ℚ`, the points `(14 / 25, 48 / 25)` and `(2, 0)` have rational squared distance. -/
theorem hasRationalSqDist_fourteen_twentyfifths_two_zero :
    HasRationalSqDist ((14 / 25 : ℚ), 48 / 25) (2, 0) := by
  rw [hasRationalSqDist_def, isPrimeSquare_rat_iff, ← inducedSqDist_def,
    inducedSqDist_two_fourteen_twentyfifths]
  exact ⟨12 / 5, by ring⟩

/-- Over `ℚ`, `inducedSqDist 2 (14 / 25, 48 / 25)` is a perfect distance with respect to
`circle (0, 0) (2 : ℚ)`. -/
theorem isPerfectDistance_two_fourteen_twentyfifths_sqDist :
    IsPerfectDistance (0, 0) (2 : ℚ) (inducedSqDist 2 (14 / 25, 48 / 25)) := by
  refine (hasCircleSqrt_iff_isPerfectDistance_induced isPrimeField_rat
    (by rw [ringChar.eq_zero]; decide) (by rw [ringChar.eq_zero]; decide)
    (by rw [ringChar.eq_zero]; decide) (by norm_num)
    fourteen_twentyfifths_mem_circle_two (by norm_num)).mp
    hasCircleSqrt_two_fourteen_twentyfifths

end ExampleFourTen

/-! ### 4. Example 4.11: Parametrized Maximal Circular Point Set on `C((0, 0), 1)_ℚ` -/

section ExampleFourEleven

/-- Explicit rational coordinate formula for the rotation square of `paramNeTwo 0 0 1 t` on
`circle (0, 0) (1 : ℚ)`. -/
theorem rotMul_one_paramNeTwo_sq (t : ℚ) :
    rotMul 1 (paramNeTwo 0 0 1 t) (paramNeTwo 0 0 1 t) =
      ((-t ^ 4 + 6 * t ^ 2 - 1) / (t ^ 2 + 1) ^ 2,
       4 * t * (t ^ 2 - 1) / (t ^ 2 + 1) ^ 2) := by
  have ht : t ^ 2 + 1 ≠ 0 := by positivity
  ext <;> simp only [rotMul_apply, paramNeTwo_apply] <;> field_simp <;> ring

/-- For `t : ℚ` with `t ≠ 0`, parameters `-t⁻¹` and `t` yield the same rotation square on
`circle (0, 0) (1 : ℚ)`. -/
theorem rotMul_one_paramNeTwo_sq_neg_inv {t : ℚ} (ht : t ≠ 0) :
    rotMul 1 (paramNeTwo 0 0 1 (-t⁻¹)) (paramNeTwo 0 0 1 (-t⁻¹)) =
      rotMul 1 (paramNeTwo 0 0 1 t) (paramNeTwo 0 0 1 t) := by
  have ht1 : t ^ 2 + 1 ≠ 0 := by positivity
  have ht2 : (-t⁻¹) ^ 2 + 1 ≠ 0 := by positivity
  rw [rotMul_one_paramNeTwo_sq, rotMul_one_paramNeTwo_sq]
  ext <;> field_simp <;> ring

/-- For every `t : ℚ`, `rotMul 1 (paramNeTwo 0 0 1 t) (paramNeTwo 0 0 1 t)` has rational squared
distance to `(1, 0)`. -/
theorem hasRationalSqDist_rotMul_one_paramNeTwo_sq_one_zero (t : ℚ) :
    HasRationalSqDist (rotMul 1 (paramNeTwo 0 0 1 t) (paramNeTwo 0 0 1 t)) (1, 0) := by
  have ht : t ^ 2 + 1 ≠ 0 := by positivity
  rw [hasRationalSqDist_def, isPrimeSquare_rat_iff, ← inducedSqDist_def,
    inducedSqDist_rotMul_self one_ne_zero (paramNeTwo_mem_circle ht)]
  exact ⟨2 * (paramNeTwo 0 0 1 t).2, by ring⟩

/-- Over `ℚ`, the points `(1, 0)` and `(0, 1)` do not have rational squared distance. -/
theorem not_hasRationalSqDist_one_zero_zero_one :
    ¬ HasRationalSqDist ((1 : ℚ), 0) (0, 1) := by
  rw [hasRationalSqDist_def, isPrimeSquare_rat_iff, sqDist_apply]
  intro hsq
  have h2 : IsSquare ((2 : ℕ) : ℚ) := by
    rwa [show ((2 : ℕ) : ℚ) = (1 - 0) ^ 2 + (0 - 1) ^ 2 by norm_num]
  rcases Rat.isSquare_natCast_iff.mp h2 with ⟨n, hn⟩
  by_cases hn1 : n ≤ 1
  · have hle : n * n ≤ 1 := Nat.mul_le_mul hn1 hn1
    omega
  · have hn2 : 2 ≤ n := by omega
    have hge : 4 ≤ n * n := Nat.mul_le_mul hn2 hn2
    omega

/-- As `t` ranges over `ℚ`, the squared points `rotMul 1 (paramNeTwo 0 0 1 t) (paramNeTwo 0 0 1 t)`
are precisely the points on `circle (0, 0) (1 : ℚ)` at rational squared distance from `(1, 0)`. -/
theorem range_rotMul_one_paramNeTwo_sq_eq :
    {P : ℚ × ℚ | ∃ t : ℚ, P = rotMul 1 (paramNeTwo 0 0 1 t) (paramNeTwo 0 0 1 t)} =
      {P ∈ circle (0, 0) (1 : ℚ) | HasRationalSqDist P (1, 0)} := by
  have hchar : ringChar ℚ ≠ 2 := by rw [ringChar.eq_zero]; decide
  ext P
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    have ht : t ^ 2 + 1 ≠ 0 := by positivity
    exact ⟨rotMul_mem_circle one_ne_zero (paramNeTwo_mem_circle ht) (paramNeTwo_mem_circle ht),
      hasRationalSqDist_rotMul_one_paramNeTwo_sq_one_zero t⟩
  · rintro ⟨hP, hrat⟩
    rw [hasRationalSqDist_def, isPrimeSquare_rat_iff, ← inducedSqDist_def,
      ← hasCircleSqrt_iff_isSquare_inducedSqDist hchar one_ne_zero hP, hasCircleSqrt_def] at hrat
    rcases hrat.2 with ⟨B, hB, rfl⟩
    by_cases hnorth : B = (0, 0 + 1)
    · refine ⟨0, ?_⟩
      rw [hnorth]
      ext <;> simp only [rotMul_apply, paramNeTwo_apply] <;> norm_num
    · obtain ⟨t, ⟨-, rfl⟩, -⟩ :=
        existsUnique_paramNeTwo_of_mem_circle hchar one_ne_zero hB hnorth
      exact ⟨t, rfl⟩

/-- Restricting the parameter `t : ℚ` to `0 ≤ t` still yields the entire rational-distance locus
`{P ∈ circle (0, 0) (1 : ℚ) | HasRationalSqDist P (1, 0)}`. -/
theorem range_rotMul_one_paramNeTwo_sq_nonneg_eq :
    {P : ℚ × ℚ | ∃ t : ℚ, 0 ≤ t ∧ P = rotMul 1 (paramNeTwo 0 0 1 t) (paramNeTwo 0 0 1 t)} =
      {P ∈ circle (0, 0) (1 : ℚ) | HasRationalSqDist P (1, 0)} := by
  rw [← range_rotMul_one_paramNeTwo_sq_eq]
  ext P
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨t, _, hP⟩ ↦ ⟨t, hP⟩, fun ⟨t, hP⟩ ↦ ?_⟩
  rcases le_or_gt 0 t with ht | ht
  · exact ⟨t, ht, hP⟩
  · refine ⟨-t⁻¹, by linarith [inv_lt_zero.mpr ht], ?_⟩
    rw [rotMul_one_paramNeTwo_sq_neg_inv ht.ne, hP]

/-- The antipodal point `(-1, 0)` is not attained by
`rotMul 1 (paramNeTwo 0 0 1 t) (paramNeTwo 0 0 1 t)` for any strictly positive `t : ℚ`. -/
theorem neg_one_zero_notMem_pos_range_rotMul_one_paramNeTwo_sq :
    ((-1 : ℚ), 0) ∉
      {P : ℚ × ℚ | ∃ t : ℚ, 0 < t ∧ P = rotMul 1 (paramNeTwo 0 0 1 t) (paramNeTwo 0 0 1 t)} := by
  rintro ⟨t, ht, hP⟩
  rw [rotMul_one_paramNeTwo_sq] at hP
  have ht1 : t ^ 2 + 1 ≠ 0 := by positivity
  have hsnd : 4 * t * (t ^ 2 - 1) / (t ^ 2 + 1) ^ 2 = 0 := (congrArg Prod.snd hP).symm
  rw [div_eq_zero_iff] at hsnd
  have ht2_eq : t ^ 2 = 1 := by
    rcases hsnd with hnum | hden
    · rcases mul_eq_zero.mp hnum with h4t | ht2
      · linarith
      · linear_combination ht2
    · exact absurd hden (pow_ne_zero 2 ht1)
  have hfst : (-t ^ 4 + 6 * t ^ 2 - 1) / (t ^ 2 + 1) ^ 2 = -1 := (congrArg Prod.fst hP).symm
  have ht4_eq : t ^ 4 = 1 := by linear_combination (t ^ 2 + 1) * ht2_eq
  rw [ht4_eq, ht2_eq] at hfst
  norm_num at hfst

/-- Over any prime field `F`, for any circle `circle M r` of nonzero radius and base point
`Q₀ ∈ circle M r`, the set `{P ∈ circle M r | HasRationalSqDist P Q₀}` is a c-maximal circular
point set on `circle M r`. -/
theorem isCMaximalCircularPointSet_hasRationalSqDist_of_isPrimeField {F : Type*} [Field F]
    (hF : IsPrimeField F) {M : F × F} {r : F} (hr : r ≠ 0) {Q₀ : F × F} (hQ₀ : Q₀ ∈ circle M r) :
    IsCMaximalCircularPointSet M r {P ∈ circle M r | HasRationalSqDist P Q₀} := by
  rw [isCMaximal_iff_isEMaximal_of_isPrimeField hF M hr]
  by_cases hchar : ringChar F = 2
  · rw [isEMaximalCircularPointSet_iff_eq_circle_of_char_two hchar]
    ext P
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    exact fun hP ↦ hasRationalSqDist_of_mem_circle_of_char_two hchar hP hQ₀
  · let c := circleCosetMap hchar M hr ⟨Q₀, hQ₀⟩
    have hfib : {P ∈ circle M r | HasRationalSqDist P Q₀} = circleCosetFiber hchar M hr c := by
      ext P
      simp only [Set.mem_ofPred_eq, mem_circleCosetFiber_iff]
      exact ⟨fun ⟨hP, hrat⟩ ↦ ⟨hP,
          (hasRationalSqDist_iff_circleCosetMap_eq hF hchar M hr ⟨P, hP⟩ ⟨Q₀, hQ₀⟩).mp hrat⟩,
        fun ⟨hP, hmap⟩ ↦ ⟨hP,
          (hasRationalSqDist_iff_circleCosetMap_eq hF hchar M hr ⟨P, hP⟩ ⟨Q₀, hQ₀⟩).mpr hmap⟩⟩
    rw [hfib, isEMaximalCircularPointSet_iff_exists_circleCosetFiber hF hchar M hr]
    exact ⟨c, ⟨⟨Q₀, hQ₀⟩, rfl⟩, rfl⟩

/-- The parametrized locus
`{P : ℚ × ℚ | ∃ t : ℚ, P = rotMul 1 (paramNeTwo 0 0 1 t) (paramNeTwo 0 0 1 t)}` is a c-maximal
circular point set on `circle (0, 0) (1 : ℚ)`. -/
theorem isCMaximal_range_rotMul_one_paramNeTwo_sq :
    IsCMaximalCircularPointSet (0, 0) (1 : ℚ)
      {P : ℚ × ℚ | ∃ t : ℚ, P = rotMul 1 (paramNeTwo 0 0 1 t) (paramNeTwo 0 0 1 t)} := by
  rw [range_rotMul_one_paramNeTwo_sq_eq]
  exact isCMaximalCircularPointSet_hasRationalSqDist_of_isPrimeField isPrimeField_rat one_ne_zero
    (rotOne_mem_circle 1)

end ExampleFourEleven

end FieldPlane
