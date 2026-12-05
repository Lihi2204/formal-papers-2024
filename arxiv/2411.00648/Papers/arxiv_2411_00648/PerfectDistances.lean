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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2411_00648.Parametrization

import PaperLib.FieldTheory.Finite.QuadraticSquareRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.Real.Irrational

/-!
# Perfect Distances, Extension Property, and Algebraic Criterion

Formalization of Sections 3.2 and 3.3 (up to Lemma 3.22) of Chris Busenhart, *Maximal Circular
Point Sets over Arbitrary Fields and an Application to Cryptography* (`arXiv:2411.00648v1`).

## Main declarations

- **Definitions & invariances**: `FieldPlane.IsPerfectDistance`,
  `FieldPlane.isPerfectDistance_def`, `FieldPlane.isPerfectDistance_iff`,
  `FieldPlane.IsPerfectDistance.ne_zero`, `FieldPlane.IsPerfectDistance.isPrimeSquare`,
  `FieldPlane.HasExtensionProperty`, `FieldPlane.hasExtensionProperty_def`,
  `FieldPlane.hasExtensionProperty_iff`, `FieldPlane.HasAlgCircleProp`,
  `FieldPlane.hasAlgCircleProp_def`, `FieldPlane.hasAlgCircleProp_iff`.
- **Algebraic criterion & equivalence**: `FieldPlane.hasAlgCircleProp_of_isPerfectDistance`,
  `FieldPlane.r_sq_mem_primeField_of_card_ge_three`,
  `FieldPlane.r_sq_mem_primeField_of_isPerfectDistance`,
  `FieldPlane.hasExtensionProperty_of_hasAlgCircleProp`,
  `FieldPlane.hasExtensionProperty_iff_isPerfectDistance`.
- **Prime-field criteria**: `FieldPlane.isPerfectDistance_of_mem_circle_primeField`,
  `FieldPlane.hasRationalSqDist_third_side_of_primeField`.
- **Parametric criterion & erratum**: `FieldPlane.not_prop_alg_crit_as_stated`,
  `FieldPlane.isPerfectDistance_iff_exists_param`.
- **Multiplicity on circles**: `FieldPlane.circle_sqDist_eq_set_finite_and_ncard_le`,
  `FieldPlane.exists_mem_circle_sqDist_eq_of_isPerfectDistance`,
  `FieldPlane.exists_two_mem_circle_sqDist_eq_iff`, `FieldPlane.circle_sqDist_eq_set_ncard`.
- **Concrete examples (`ZMod 5`, `ZMod 7`, `F₄₉`)**:
  `FieldPlane.circle_zero_one_zmod_five_eq`, `FieldPlane.hasAlgCircleProp_zmod_five_four`,
  `FieldPlane.not_isPerfectDistance_zmod_five_four`,
  `FieldPlane.not_hasExtensionProperty_zmod_five_four`,
  `FieldPlane.isPerfectDistance_zmod_seven_two`, `FieldPlane.isPerfectDistance_zmod_seven_four`,
  `FieldPlane.not_isPerfectDistance_zmod_seven_one`, `FieldPlane.F₄₉`, `FieldPlane.rootF₄₉`,
  `FieldPlane.mem_circle_F₄₉_example`, `FieldPlane.isPerfectDistance_F₄₉_two`,
  `FieldPlane.isPerfectDistance_F₄₉_four`, `FieldPlane.not_isPerfectDistance_F₄₉_one`,
  `FieldPlane.exists_three_isEMaximalCircularPointSet_F₄₉`,
  `FieldPlane.isCMaximalCircularPointSet_F₄₉_example`.

## Source correspondence

- `arXiv:2411.00648v1`, Section 3.2: Example 3.10, `\label{ex_F7_extended}` (`FieldPlane.F₄₉`,
  `FieldPlane.mem_circle_F₄₉_example`, `FieldPlane.isPerfectDistance_F₄₉_two`,
  `FieldPlane.isPerfectDistance_F₄₉_four`, `FieldPlane.not_isPerfectDistance_F₄₉_one`,
  `FieldPlane.exists_three_isEMaximalCircularPointSet_F₄₉`,
  `FieldPlane.isCMaximalCircularPointSet_F₄₉_example`); Definition 3.11
  (`FieldPlane.IsPerfectDistance`); Definition 3.12 (`FieldPlane.HasExtensionProperty`);
  Proposition 3.13, `\label{prop_algebraic_con}`
  (`FieldPlane.hasAlgCircleProp_of_isPerfectDistance`);
  Definition 3.14 (`FieldPlane.HasAlgCircleProp`); Corollary 3.15, `\label{coro_radius}`
  (`FieldPlane.r_sq_mem_primeField_of_card_ge_three`,
  `FieldPlane.r_sq_mem_primeField_of_isPerfectDistance`); Lemma 3.16,
  `\label{lem_perfect_means_propagation}` (`FieldPlane.hasExtensionProperty_of_hasAlgCircleProp`,
  `FieldPlane.hasExtensionProperty_iff_isPerfectDistance`); Example 3.17, `\label{ex_non_perf}`
  (`FieldPlane.circle_zero_one_zmod_five_eq`, `FieldPlane.hasAlgCircleProp_zmod_five_four`,
  `FieldPlane.not_isPerfectDistance_zmod_five_four`,
  `FieldPlane.not_hasExtensionProperty_zmod_five_four`); Example 3.18
  (`FieldPlane.isPerfectDistance_zmod_seven_two`, `FieldPlane.isPerfectDistance_zmod_seven_four`,
  `FieldPlane.not_isPerfectDistance_zmod_seven_one`); Lemma 3.19, `\label{perf_vers_occurring}`
  (`FieldPlane.isPerfectDistance_of_mem_circle_primeField`); Example 3.20
  (`FieldPlane.hasRationalSqDist_third_side_of_primeField`).
- `arXiv:2411.00648v1`, Section 3.3: Proposition 3.21, `\label{prop_alg_crit}`
  (`FieldPlane.not_prop_alg_crit_as_stated`, `FieldPlane.isPerfectDistance_iff_exists_param`);
  Lemma 3.22, `\label{lemma_two_points}`
  (`FieldPlane.exists_mem_circle_sqDist_eq_of_isPerfectDistance`,
  `FieldPlane.exists_two_mem_circle_sqDist_eq_iff`, `FieldPlane.circle_sqDist_eq_set_ncard`,
  `FieldPlane.circle_sqDist_eq_set_finite_and_ncard_le`).

## Formalization Notes

- Section 3.3 (`arXiv:2411.00648v1`), Proposition 3.21 omits
  `r ^ 2 ∈ P(F)` and `t ^ 2 + r ^ 2 ≠ 0` (invoking `\Cref{coro_radius}` in the converse before
  `IsPerfectDistance` is established). `FieldPlane.not_prop_alg_crit_as_stated` gives an `ℝ`
  counterexample (`M = (0, 0)`, `r = 1 + √2`, `t = 1`), and
  `FieldPlane.isPerfectDistance_iff_exists_param` states the repaired equivalence.
- Section 3.2 (`arXiv:2411.00648v1`), Example 3.17 lists `(4, 1)` instead
  of `(0, 4)` in `C((0, 0), 1)_{𝔽₅}`, and Lemma 3.19's proof writes `D^2(P₂, P₃) = 4q` instead
  of `4y^2 = 4q(1 - q/(4r^2))`.
-/

@[expose] public section

namespace FieldPlane

/-! ### 1. Perfect Distances, Extension Property, and Algebraic Circle Property -/

section PerfectDistanceDefs

variable {F : Type*} [Field F]

private lemma two_ne_zero_of_ne_two (hchar : ringChar F ≠ 2) : (2 : F) ≠ 0 :=
  Ring.two_ne_zero hchar

private lemma four_ne_zero_of_ne_two (hchar : ringChar F ≠ 2) : (4 : F) ≠ 0 := by
  have h2 := two_ne_zero_of_ne_two hchar; rw [show (4 : F) = 2 * 2 by norm_num]
  exact mul_ne_zero h2 h2

private lemma translation_neg_self (M : F × F) : translation (-M) M = (0, 0) := by ext <;> simp

private lemma translation_symm_mem_circle_iff (R M : F × F) (r : F) (P : F × F) :
    (translation R).symm P ∈ circle M r ↔ P ∈ circle (translation R M) r := by
  rw [← translation_mem_circle_iff R M r ((translation R).symm P), Equiv.apply_symm_apply]

private lemma exists_perm_circle_origin {M : F × F} {r : F} (hr : r ≠ 0)
    {P T : F × F} (hP : P ∈ circle M r) (hT : T ∈ circle (0, 0) r) :
    ∃ σ : Equiv.Perm (F × F),
      (∀ R : F × F, σ R ∈ circle (0, 0) r ↔ R ∈ circle M r) ∧
      (∀ R₁ R₂ : F × F, sqDist (σ R₁) (σ R₂) = sqDist R₁ R₂) ∧
      (∀ R₁ R₂ : F × F, HasRationalSqDist (σ R₁) (σ R₂) ↔ HasRationalSqDist R₁ R₂) ∧
      σ P = T := by
  have hP₀ : translation (-M) P ∈ circle (0, 0) r := by
    have h := (translation_mem_circle_iff (-M) M r P).mpr hP; rwa [translation_neg_self] at h
  obtain ⟨a, b, hab, hrot⟩ := exists_rotationAround_apply_eq hr hP₀ hT
  refine ⟨(translation (-M)).trans (rotationAround (0, 0) a b hab), fun R ↦ ?_,
    fun R₁ R₂ ↦ ?_, fun R₁ R₂ ↦ ?_, hrot⟩
  · rw [Equiv.trans_apply, rotationAround_mem_circle_iff (0, 0) hab r]
    have h := translation_mem_circle_iff (-M) M r R; rwa [translation_neg_self] at h
  · rw [Equiv.trans_apply, Equiv.trans_apply, sqDist_rotationAround, sqDist_translation]
  · rw [Equiv.trans_apply, Equiv.trans_apply, hasRationalSqDist_rotationAround,
      hasRationalSqDist_translation]

private lemma three_le_cardinal_iff {α : Type*} {S : Set α} :
    (3 : Cardinal) ≤ Cardinal.mk S ↔
      ∃ P₁ ∈ S, ∃ P₂ ∈ S, ∃ P₃ ∈ S, P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₂ ≠ P₃ := by
  refine ⟨fun h ↦ ?_, fun ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, h12, h13, h23⟩ ↦ ?_⟩
  · have hne : S.Nonempty := by
      by_contra h0; rw [Set.not_nonempty_iff_eq_empty] at h0; subst h0; simp at h
    rcases hne with ⟨P₁, hP₁⟩
    obtain ⟨⟨P₂, hP₂⟩, h12, _⟩ := Cardinal.exists_ne_ne_of_three_le h ⟨P₁, hP₁⟩ ⟨P₁, hP₁⟩
    obtain ⟨⟨P₃, hP₃⟩, h13, h23⟩ := Cardinal.exists_ne_ne_of_three_le h ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩
    exact ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, fun e ↦ h12 (Subtype.ext e.symm),
      fun e ↦ h13 (Subtype.ext e.symm), fun e ↦ h23 (Subtype.ext e.symm)⟩
  · have hsub : ({P₁, P₂, P₃} : Set α) ⊆ S := by rintro x (rfl | rfl | rfl) <;> assumption
    have hcard : Cardinal.mk ({P₁, P₂, P₃} : Set α) = 3 := by
      rw [Cardinal.mk_insert (by simp [h12, h13]),
        Cardinal.mk_insert (by simp [h23]), Cardinal.mk_singleton]; norm_num
    rw [← hcard]; exact Cardinal.mk_le_mk_of_subset hsub

private lemma isRationalPointSet_triple_iff {P₁ P₂ P₃ : F × F} :
    IsRationalPointSet ({P₁, P₂, P₃} : Set (F × F)) ↔
      HasRationalSqDist P₁ P₂ ∧ HasRationalSqDist P₁ P₃ ∧ HasRationalSqDist P₂ P₃ := by
  rw [isRationalPointSet_insert_iff, isRationalPointSet_insert_iff, isRationalPointSet_def]
  refine ⟨fun ⟨⟨_, h23⟩, h123⟩ ↦
    ⟨h123 P₂ (Set.mem_insert _ _), h123 P₃ (Set.mem_insert_of_mem _ rfl), h23 P₃ rfl⟩,
    fun ⟨h12, h13, h23⟩ ↦ ⟨⟨fun A hA B hB ↦ ?_, fun Q hQ ↦ ?_⟩, fun Q hQ ↦ ?_⟩⟩
  · rw [Set.mem_singleton_iff] at hA hB; rw [hA, hB]; exact hasRationalSqDist_self P₃
  · rw [Set.mem_singleton_iff] at hQ; rwa [hQ]
  · rcases Set.mem_insert_iff.mp hQ with rfl | hQ'
    · exact h12
    · rw [Set.mem_singleton_iff] at hQ'; rwa [hQ']

/-- A squared distance `q : F` is perfect with respect to `circle M r` if there exist three
distinct points `P₁, P₂, P₃ ∈ circle M r` forming a rational point set with `sqDist P₁ P₂ = q`. -/
def IsPerfectDistance (M : F × F) (r q : F) : Prop :=
  ∃ P₁ ∈ circle M r, ∃ P₂ ∈ circle M r, ∃ P₃ ∈ circle M r,
    P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₂ ≠ P₃ ∧ sqDist P₁ P₂ = q ∧
      IsRationalPointSet ({P₁, P₂, P₃} : Set (F × F))

theorem isPerfectDistance_def (M : F × F) (r q : F) :
    IsPerfectDistance M r q ↔
      ∃ P₁ ∈ circle M r, ∃ P₂ ∈ circle M r, ∃ P₃ ∈ circle M r,
        P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₂ ≠ P₃ ∧ sqDist P₁ P₂ = q ∧
          IsRationalPointSet ({P₁, P₂, P₃} : Set (F × F)) := Iff.rfl

theorem isPerfectDistance_iff (M : F × F) (r q : F) :
    IsPerfectDistance M r q ↔
      ∃ P₁ ∈ circle M r, ∃ P₂ ∈ circle M r, ∃ P₃ ∈ circle M r,
        P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₂ ≠ P₃ ∧ sqDist P₁ P₂ = q ∧
          HasRationalSqDist P₁ P₂ ∧ HasRationalSqDist P₁ P₃ ∧ HasRationalSqDist P₂ P₃ := by
  simp only [isPerfectDistance_def, isRationalPointSet_triple_iff]

@[simp] theorem isPerfectDistance_neg_radius (M : F × F) (r q : F) :
    IsPerfectDistance M (-r) q ↔ IsPerfectDistance M r q := by
  simp only [isPerfectDistance_def, circle_neg_radius]

private lemma isPerfectDistance_of_equiv {M M' : F × F} {r q : F} (σ : Equiv.Perm (F × F))
    (hcir : ∀ P : F × F, σ P ∈ circle M' r ↔ P ∈ circle M r)
    (hsq : ∀ P Q : F × F, sqDist (σ P) (σ Q) = sqDist P Q)
    (hrat : ∀ P Q : F × F, HasRationalSqDist (σ P) (σ Q) ↔ HasRationalSqDist P Q)
    (h : IsPerfectDistance M r q) : IsPerfectDistance M' r q := by
  rw [isPerfectDistance_iff] at h ⊢
  rcases h with ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, h12, h13, h23, hd, r12, r13, r23⟩
  exact ⟨σ P₁, (hcir P₁).mpr hP₁, σ P₂, (hcir P₂).mpr hP₂, σ P₃, (hcir P₃).mpr hP₃,
    fun e ↦ h12 (σ.injective e), fun e ↦ h13 (σ.injective e), fun e ↦ h23 (σ.injective e),
    by rw [hsq, hd], (hrat P₁ P₂).mpr r12, (hrat P₁ P₃).mpr r13, (hrat P₂ P₃).mpr r23⟩

theorem isPerfectDistance_translation (R M : F × F) (r q : F) :
    IsPerfectDistance (translation R M) r q ↔ IsPerfectDistance M r q :=
  ⟨isPerfectDistance_of_equiv (translation R).symm (translation_symm_mem_circle_iff R M r)
      (fun P Q ↦ by rw [translation_symm, sqDist_translation])
      (fun P Q ↦ by rw [translation_symm, hasRationalSqDist_translation]),
    isPerfectDistance_of_equiv (translation R) (translation_mem_circle_iff R M r)
      (sqDist_translation R) (hasRationalSqDist_translation R)⟩

theorem isPerfectDistance_zero_origin (M : F × F) (r q : F) :
    IsPerfectDistance M r q ↔ IsPerfectDistance (0, 0) r q := by
  have h := isPerfectDistance_translation (-M) M r q; rw [translation_neg_self] at h; exact h.symm

theorem isPerfectDistance_smul_iff {c : F} (hc : c ∈ (⊥ : Subfield F)) (hc₀ : c ≠ 0)
    (M : F × F) (r q : F) :
    IsPerfectDistance (c • M) (c * r) (c ^ 2 * q) ↔ IsPerfectDistance M r q := by
  have hfwd : ∀ (d : F), d ∈ (⊥ : Subfield F) → ∀ (hd₀ : d ≠ 0) (M₀ : F × F) (r₀ q₀ : F),
      IsPerfectDistance M₀ r₀ q₀ → IsPerfectDistance (d • M₀) (d * r₀) (d ^ 2 * q₀) := by
    intro d hd hd₀ M₀ r₀ q₀ h; rw [isPerfectDistance_iff] at h ⊢
    rcases h with ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, h12, h13, h23, hq, r12, r13, r23⟩
    have hinj : Function.Injective (fun P : F × F ↦ d • P) := fun A B he ↦ Prod.ext
      (mul_left_cancel₀ hd₀ (congrArg Prod.fst he)) (mul_left_cancel₀ hd₀ (congrArg Prod.snd he))
    exact ⟨d • P₁, (smul_mem_circle_iff hd₀ M₀ r₀ P₁).mpr hP₁,
      d • P₂, (smul_mem_circle_iff hd₀ M₀ r₀ P₂).mpr hP₂,
      d • P₃, (smul_mem_circle_iff hd₀ M₀ r₀ P₃).mpr hP₃,
      fun e ↦ h12 (hinj e), fun e ↦ h13 (hinj e), fun e ↦ h23 (hinj e),
      by rw [sqDist_scale, hq], (hasRationalSqDist_smul_iff hd hd₀ P₁ P₂).mpr r12,
      (hasRationalSqDist_smul_iff hd hd₀ P₁ P₃).mpr r13,
      (hasRationalSqDist_smul_iff hd hd₀ P₂ P₃).mpr r23⟩
  refine ⟨fun h ↦ ?_, hfwd c hc hc₀ M r q⟩
  simpa [smul_smul, inv_mul_cancel₀ hc₀, ← mul_assoc, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero 2 hc₀)] using
    hfwd c⁻¹ (inv_mem hc) (inv_ne_zero hc₀) (c • M) (c * r) (c ^ 2 * q) h

/-- Rotation invariance of `IsPerfectDistance`: when `r ≠ 0`, any witness triangle on
`circle M r` can be rotated so its first vertex is a prescribed point `P₀ ∈ circle M r`. -/
theorem isPerfectDistance_iff_exists_with_mem {M : F × F} {r : F} (hr : r ≠ 0)
    {P₀ : F × F} (hP₀ : P₀ ∈ circle M r) (q : F) :
    IsPerfectDistance M r q ↔
      ∃ P₂ ∈ circle M r, ∃ P₃ ∈ circle M r,
        P₀ ≠ P₂ ∧ P₀ ≠ P₃ ∧ P₂ ≠ P₃ ∧ sqDist P₀ P₂ = q ∧
          IsRationalPointSet ({P₀, P₂, P₃} : Set (F × F)) := by
  constructor
  · rw [isPerfectDistance_iff]
    rintro ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, h12, h13, h23, hd, r12, r13, r23⟩
    obtain ⟨a, b, hab, hrot⟩ := exists_rotationAround_apply_eq hr hP₁ hP₀
    let σ := rotationAround M a b hab
    refine ⟨σ P₂, (rotationAround_mem_circle_iff M hab r P₂).mpr hP₂,
      σ P₃, (rotationAround_mem_circle_iff M hab r P₃).mpr hP₃,
      fun h ↦ h12 (σ.injective (hrot.symm ▸ h)), fun h ↦ h13 (σ.injective (hrot.symm ▸ h)),
      fun h ↦ h23 (σ.injective h), by rw [← hrot, sqDist_rotationAround, hd], ?_⟩
    rw [isRationalPointSet_triple_iff, ← hrot]
    exact ⟨(hasRationalSqDist_rotationAround M hab P₁ P₂).mpr r12,
      (hasRationalSqDist_rotationAround M hab P₁ P₃).mpr r13,
      (hasRationalSqDist_rotationAround M hab P₂ P₃).mpr r23⟩
  · rintro ⟨P₂, hP₂, P₃, hP₃, h12, h13, h23, hd, hrat⟩
    exact ⟨P₀, hP₀, P₂, hP₂, P₃, hP₃, h12, h13, h23, hd, hrat⟩

/-- Every perfect distance is a square in the prime subfield. -/
theorem IsPerfectDistance.isPrimeSquare {M : F × F} {r q : F} (hq : IsPerfectDistance M r q) :
    IsPrimeSquare q := by
  rw [isPerfectDistance_iff] at hq
  rcases hq with ⟨_, _, _, _, _, _, _, _, _, rfl, r12, _⟩; exact (hasRationalSqDist_def _ _).mp r12

/-- In characteristic `≠ 2`, every perfect distance on a circle of nonzero radius is nonzero. -/
theorem IsPerfectDistance.ne_zero (hchar : ringChar F ≠ 2) {M : F × F} {r q : F} (hr : r ≠ 0)
    (hq : IsPerfectDistance M r q) : q ≠ 0 := by
  rw [isPerfectDistance_def] at hq
  rcases hq with ⟨P₁, hP₁, P₂, hP₂, _, _, h12, _, _, rfl, _⟩
  exact sqDist_ne_zero_of_mem_circle hchar hr hP₁ hP₂ h12

/-- Every perfect distance witnesses a circular point set on `circle M r` of cardinality at least
`3`. -/
theorem IsPerfectDistance.exists_isCircularPointSet {M : F × F} {r q : F}
    (hq : IsPerfectDistance M r q) :
    ∃ S : Set (F × F), IsCircularPointSet M r S ∧ (3 : Cardinal) ≤ Cardinal.mk S := by
  rw [isPerfectDistance_def] at hq
  rcases hq with ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, h12, h13, h23, _, hrat⟩
  refine ⟨{P₁, P₂, P₃}, ⟨hrat, fun P hP ↦ ?_⟩, three_le_cardinal_iff.mpr
    ⟨P₁, Set.mem_insert _ _, P₂, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
      P₃, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl), h12, h13, h23⟩⟩
  rcases hP with rfl | rfl | rfl <;> assumption

/-- A squared distance `q` has the extension property with respect to `circle M r` if `circle M r`
admits a circular point set of size at least `3`, `q` occurs as a rational squared distance between
two distinct points on `circle M r`, and any point on `circle M r` at squared distance `q` from one
point of any circular point set of size at least `3` has rational squared distance to all of its
points. -/
def HasExtensionProperty (M : F × F) (r q : F) : Prop :=
  (∃ S : Set (F × F), IsCircularPointSet M r S ∧ (3 : Cardinal) ≤ Cardinal.mk S) ∧
    (∃ P₁ ∈ circle M r, ∃ P₂ ∈ circle M r, P₁ ≠ P₂ ∧ sqDist P₁ P₂ = q ∧ HasRationalSqDist P₁ P₂) ∧
    (∀ S : Set (F × F), IsCircularPointSet M r S → (3 : Cardinal) ≤ Cardinal.mk S →
      ∀ P ∈ S, ∀ Q ∈ circle M r, sqDist P Q = q → ∀ R ∈ S, HasRationalSqDist Q R)

theorem hasExtensionProperty_def (M : F × F) (r q : F) :
    HasExtensionProperty M r q ↔
      (∃ S : Set (F × F), IsCircularPointSet M r S ∧ (3 : Cardinal) ≤ Cardinal.mk S) ∧
      (∃ P₁ ∈ circle M r, ∃ P₂ ∈ circle M r,
        P₁ ≠ P₂ ∧ sqDist P₁ P₂ = q ∧ HasRationalSqDist P₁ P₂) ∧
      (∀ S : Set (F × F), IsCircularPointSet M r S → (3 : Cardinal) ≤ Cardinal.mk S →
        ∀ P ∈ S, ∀ Q ∈ circle M r, sqDist P Q = q → ∀ R ∈ S, HasRationalSqDist Q R) := Iff.rfl

theorem hasExtensionProperty_iff (M : F × F) (r q : F) :
    HasExtensionProperty M r q ↔
      (∃ S : Set (F × F), IsCircularPointSet M r S ∧ (3 : Cardinal) ≤ Cardinal.mk S) ∧
      (∃ P₁ ∈ circle M r, ∃ P₂ ∈ circle M r,
        P₁ ≠ P₂ ∧ sqDist P₁ P₂ = q ∧ IsPrimeSquare q) ∧
      (∀ S : Set (F × F), IsCircularPointSet M r S → (3 : Cardinal) ≤ Cardinal.mk S →
        ∀ P ∈ S, ∀ Q ∈ circle M r, sqDist P Q = q → IsCircularPointSet M r (insert Q S)) := by
  rw [hasExtensionProperty_def]; refine and_congr Iff.rfl (and_congr ?_ ?_)
  · refine exists_congr fun P₁ ↦ and_congr Iff.rfl <| exists_congr fun P₂ ↦
      and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr_right fun hd ↦ ?_
    rw [hasRationalSqDist_def, hd]
  · refine forall₂_congr fun S hScir ↦ forall_congr' fun _ ↦
      forall₂_congr fun P _ ↦ forall₂_congr fun Q hQc ↦ forall_congr' fun _ ↦ ?_
    rw [isCircularPointSet_insert_iff]; exact ⟨fun h ↦ ⟨hQc, hScir, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

@[simp] theorem hasExtensionProperty_neg_radius (M : F × F) (r q : F) :
    HasExtensionProperty M (-r) q ↔ HasExtensionProperty M r q := by
  simp only [hasExtensionProperty_def, isCircularPointSet_def, circle_neg_radius]

private lemma hasExtensionProperty_of_equiv {M M' : F × F} {r q : F} (σ : Equiv.Perm (F × F))
    (hcir : ∀ P : F × F, σ P ∈ circle M' r ↔ P ∈ circle M r)
    (hsq : ∀ P Q : F × F, sqDist (σ P) (σ Q) = sqDist P Q)
    (hrat : ∀ P Q : F × F, HasRationalSqDist (σ P) (σ Q) ↔ HasRationalSqDist P Q)
    (h : HasExtensionProperty M r q) : HasExtensionProperty M' r q := by
  have hcirSet : ∀ S : Set (F × F),
      IsCircularPointSet M' r (σ '' S) ↔ IsCircularPointSet M r S := fun S ↦ by
    rw [isCircularPointSet_def, isCircularPointSet_def]
    exact and_congr
      ⟨fun hS P hP Q hQ ↦
          (hrat P Q).mp (hS (Set.mem_image_of_mem σ hP) (Set.mem_image_of_mem σ hQ)),
        by rintro hS _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩; exact (hrat P Q).mpr (hS hP hQ)⟩
      ⟨fun hS P hP ↦ (hcir P).mp (hS (Set.mem_image_of_mem σ hP)),
        by rintro hS _ ⟨P, hP, rfl⟩; exact (hcir P).mpr (hS hP)⟩
  have hmk : ∀ S : Set (F × F), Cardinal.mk (σ '' S) = Cardinal.mk S := fun S ↦
    Cardinal.mk_congr (Equiv.Set.imageOfInjOn σ S σ.injective.injOn).symm
  have hsymm_img : ∀ S : Set (F × F), σ '' (σ.symm '' S) = S := fun S ↦ by
    ext x; exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
      fun hx ↦ ⟨σ.symm x, ⟨x, hx, rfl⟩, σ.apply_symm_apply x⟩⟩
  rcases h with ⟨⟨S, hScir, hScard⟩, ⟨P₁, hP₁, P₂, hP₂, hne, hd, hr⟩, hext⟩
  refine ⟨⟨σ '' S, (hcirSet S).mpr hScir, by rwa [hmk]⟩,
    ⟨σ P₁, (hcir P₁).mpr hP₁, σ P₂, (hcir P₂).mpr hP₂,
      fun e ↦ hne (σ.injective e), by rw [hsq, hd], (hrat P₁ P₂).mpr hr⟩, ?_⟩
  intro T hTcir hTcard P hP Q hQ hPQ R hR
  have hTcard' : (3 : Cardinal) ≤ Cardinal.mk (σ.symm '' T) := by
    have h1 := hmk (σ.symm '' T); rw [hsymm_img] at h1; rwa [h1] at hTcard
  have hext' := hext (σ.symm '' T) ((hcirSet (σ.symm '' T)).mp (by rwa [hsymm_img])) hTcard'
    (σ.symm P) (Set.mem_image_of_mem σ.symm hP) (σ.symm Q) ((hcir _).mp (by simpa using hQ))
    (by rw [← hsq (σ.symm P) (σ.symm Q), σ.apply_symm_apply, σ.apply_symm_apply, hPQ])
    (σ.symm R) (Set.mem_image_of_mem σ.symm hR)
  rwa [← hrat (σ.symm Q) (σ.symm R), σ.apply_symm_apply, σ.apply_symm_apply] at hext'

theorem hasExtensionProperty_translation (R M : F × F) (r q : F) :
    HasExtensionProperty (translation R M) r q ↔ HasExtensionProperty M r q :=
  ⟨hasExtensionProperty_of_equiv (translation R).symm (translation_symm_mem_circle_iff R M r)
      (fun P Q ↦ by rw [translation_symm, sqDist_translation])
      (fun P Q ↦ by rw [translation_symm, hasRationalSqDist_translation]),
    hasExtensionProperty_of_equiv (translation R) (translation_mem_circle_iff R M r)
      (sqDist_translation R) (hasRationalSqDist_translation R)⟩

theorem hasExtensionProperty_zero_origin (M : F × F) (r q : F) :
    HasExtensionProperty M r q ↔ HasExtensionProperty (0, 0) r q := by
  have h := hasExtensionProperty_translation (-M) M r q
  rw [translation_neg_self] at h; exact h.symm

/-- Rotation invariance for the pair witness of `HasExtensionProperty`: when `r ≠ 0`, any
`P₀ ∈ circle M r` admits a distinct point `Q ∈ circle M r` at rational squared distance `q`. -/
theorem HasExtensionProperty.exists_mem_circle_sqDist_eq_of_mem {M : F × F} {r q : F}
    (hr : r ≠ 0) (hq : HasExtensionProperty M r q) {P₀ : F × F} (hP₀ : P₀ ∈ circle M r) :
    ∃ Q ∈ circle M r, P₀ ≠ Q ∧ sqDist P₀ Q = q ∧ HasRationalSqDist P₀ Q := by
  rcases hq.2.1 with ⟨P₁, hP₁, P₂, hP₂, hne, hd, hrat⟩
  obtain ⟨a, b, hab, hrot⟩ := exists_rotationAround_apply_eq hr hP₁ hP₀
  let σ := rotationAround M a b hab
  exact ⟨σ P₂, (rotationAround_mem_circle_iff M hab r P₂).mpr hP₂,
    fun h ↦ hne (σ.injective (hrot.symm ▸ h)), by rw [← hrot, sqDist_rotationAround, hd],
    by rw [← hrot]; exact (hasRationalSqDist_rotationAround M hab P₁ P₂).mpr hrat⟩

/-- A squared distance `q` satisfies the algebraic circle property (a.c.p.) with respect to a
circle of radius `r` if both `q` and `1 - q / (4 * r ^ 2)` are squares in the prime subfield. -/
def HasAlgCircleProp (r q : F) : Prop :=
  IsPrimeSquare q ∧ IsPrimeSquare (1 - q / (4 * r ^ 2))

theorem hasAlgCircleProp_def (r q : F) :
    HasAlgCircleProp r q ↔ IsPrimeSquare q ∧ IsPrimeSquare (1 - q / (4 * r ^ 2)) := Iff.rfl

theorem hasAlgCircleProp_iff (r q : F) :
    HasAlgCircleProp r q ↔
      (∃ x ∈ (⊥ : Subfield F), x ^ 2 = q) ∧
        (∃ y ∈ (⊥ : Subfield F), y ^ 2 = 1 - q / (4 * r ^ 2)) := by
  simp only [hasAlgCircleProp_def, isPrimeSquare_iff_exists_mem_bot]

@[simp] theorem hasAlgCircleProp_neg_radius (r q : F) :
    HasAlgCircleProp (-r) q ↔ HasAlgCircleProp r q := by
  simp only [hasAlgCircleProp_def, neg_sq]

theorem hasAlgCircleProp_smul_iff {c : F} (hc : c ∈ (⊥ : Subfield F)) (hc₀ : c ≠ 0) (r q : F) :
    HasAlgCircleProp (c * r) (c ^ 2 * q) ↔ HasAlgCircleProp r q := by
  rw [hasAlgCircleProp_def, hasAlgCircleProp_def, isPrimeSquare_sq_mul_iff hc hc₀]
  rw [show c ^ 2 * q / (4 * (c * r) ^ 2) = q / (4 * r ^ 2) by
    rw [mul_pow, show 4 * (c ^ 2 * r ^ 2) = c ^ 2 * (4 * r ^ 2) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hc₀)]]

end PerfectDistanceDefs

/-! ### 2. Algebraic Circle Property, Radius Criterion, and Extension Equivalence -/

section AlgebraicCircleAndExtension

variable {F : Type*} [Field F]

/-- In characteristic `≠ 2`, every perfect distance with respect to a circle of nonzero radius
satisfies the algebraic circle property. -/
theorem hasAlgCircleProp_of_isPerfectDistance (hchar : ringChar F ≠ 2) {M : F × F} {r q : F}
    (hr : r ≠ 0) (hq : IsPerfectDistance M r q) : HasAlgCircleProp r q := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ne_two hchar
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_ne_two hchar
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  rw [isPerfectDistance_zero_origin] at hq
  have hnorth : ((0 : F), 0 + r) ∈ circle (0, 0) r := add_radius_snd_mem_circle (0, 0) r
  rw [isPerfectDistance_iff_exists_with_mem hr hnorth q] at hq
  simp_rw [isRationalPointSet_triple_iff] at hq
  rcases hq with ⟨P₂, hP₂, P₃, hP₃, h12, h13, h23, hq12, hrat12, hrat13, hrat23⟩
  have hqsq : IsPrimeSquare q := hq12 ▸ (hasRationalSqDist_def _ _).mp hrat12
  have hq0 : q ≠ 0 := hq12 ▸ sqDist_ne_zero_of_mem_circle hchar hr hnorth hP₂ h12
  let q₂ := sqDist (0, 0 + r) P₃
  have hq₂sq : IsPrimeSquare q₂ := (hasRationalSqDist_def _ _).mp hrat13
  have hq₂0 : q₂ ≠ 0 := sqDist_ne_zero_of_mem_circle hchar hr hnorth hP₃ h13
  obtain ⟨t₂, ⟨ht₂, hparam₂⟩, _⟩ := existsUnique_paramNeTwo_of_mem_circle hchar hr hP₂ h12.symm
  obtain ⟨t₃, ⟨ht₃, hparam₃⟩, _⟩ := existsUnique_paramNeTwo_of_mem_circle hchar hr hP₃ h13.symm
  have ht23 : t₂ ≠ t₃ := fun ht ↦ h23 (by rw [← hparam₂, ← hparam₃, ht])
  have hq_eq : q = 4 * r ^ 2 / (t₂ ^ 2 + 1) := by
    rw [← hq12, sqDist_comm, ← hparam₂]; exact sqDist_paramNeTwo_north (0 : F) 0 r ht₂
  have hq₂_eq : q₂ = 4 * r ^ 2 / (t₃ ^ 2 + 1) := by
    change sqDist (0, 0 + r) P₃ = _; rw [sqDist_comm, ← hparam₃]
    exact sqDist_paramNeTwo_north (0 : F) 0 r ht₃
  have hq₂₃_eq : sqDist P₂ P₃ = q * q₂ * ((t₂ - t₃) / (2 * r)) ^ 2 := by
    rw [← hparam₂, ← hparam₃, sqDist_paramNeTwo (0 : F) 0 r ht₂ ht₃, hq_eq, hq₂_eq]
    field_simp; ring
  have hdiff_mem : (t₂ - t₃) / (2 * r) ∈ (⊥ : Subfield F) :=
    (isPrimeSquare_sq_iff_mem_bot _).mp <|
      (isPrimeSquare_mul_left_iff (hqsq.mul hq₂sq) (mul_ne_zero hq0 hq₂0)).mp
        (hq₂₃_eq ▸ (hasRationalSqDist_def _ _).mp hrat23)
  have hdiff_ne : (t₂ - t₃) / (2 * r) ≠ 0 := div_ne_zero (sub_ne_zero.mpr ht23) (mul_ne_zero h2 hr)
  have hsum_mem : (t₂ + t₃) / (2 * r) ∈ (⊥ : Subfield F) := by
    have hprod : (t₂ + t₃) / (2 * r) * ((t₂ - t₃) / (2 * r)) = 1 / q - 1 / q₂ := by
      rw [hq_eq, hq₂_eq]; field_simp; ring
    rw [show (t₂ + t₃) / (2 * r) = (1 / q - 1 / q₂) / ((t₂ - t₃) / (2 * r)) by
      rw [← hprod, mul_div_cancel_right₀ _ hdiff_ne]]
    exact div_mem (sub_mem (div_mem (one_mem _) hqsq.mem_bot) (div_mem (one_mem _) hq₂sq.mem_bot))
      hdiff_mem
  have ht₂_mem : t₂ / (2 * r) ∈ (⊥ : Subfield F) := by
    rw [show t₂ / (2 * r) = ((t₂ + t₃) / (2 * r) + (t₂ - t₃) / (2 * r)) / 2 by field_simp; ring]
    exact div_mem (add_mem hsum_mem hdiff_mem) (ofNat_mem (⊥ : Subfield F) 2)
  rw [hasAlgCircleProp_def, show 1 - q / (4 * r ^ 2) = q * (t₂ / (2 * r)) ^ 2 by
    rw [hq_eq]; field_simp; ring]
  exact ⟨hqsq, hqsq.mul (isPrimeSquare_sq_of_mem_bot ht₂_mem)⟩

/-- If `q` is a perfect distance with respect to `circle M r` (`ringChar F ≠ 2`, `r ≠ 0`), then
`r ^ 2` belongs to the prime subfield of `F`. -/
theorem r_sq_mem_primeField_of_isPerfectDistance (hchar : ringChar F ≠ 2) {M : F × F} {r q : F}
    (hr : r ≠ 0) (hq : IsPerfectDistance M r q) : r ^ 2 ∈ (⊥ : Subfield F) := by
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_ne_two hchar
  have hq0 : q ≠ 0 := hq.ne_zero hchar hr
  have hacp := hasAlgCircleProp_of_isPerfectDistance hchar hr hq
  rw [hasAlgCircleProp_def] at hacp
  have hdiv_mem : q / (4 * r ^ 2) ∈ (⊥ : Subfield F) := by
    rw [show q / (4 * r ^ 2) = 1 - (1 - q / (4 * r ^ 2)) by ring]
    exact sub_mem (one_mem _) hacp.2.mem_bot
  have hdiv_ne : q / (4 * r ^ 2) ≠ 0 := div_ne_zero hq0 (mul_ne_zero h4 (pow_ne_zero 2 hr))
  rw [show r ^ 2 = q / (4 * (q / (4 * r ^ 2))) by field_simp]
  exact div_mem hacp.1.mem_bot (mul_mem (ofNat_mem (⊥ : Subfield F) 4) hdiv_mem)

/-- In characteristic `≠ 2`, if a circle of nonzero radius `r` contains a circular point set of
cardinality at least `3`, then `r ^ 2` lies in the prime subfield of `F`. -/
theorem r_sq_mem_primeField_of_card_ge_three (hchar : ringChar F ≠ 2) {M : F × F} {r : F}
    (hr : r ≠ 0) {S : Set (F × F)} (hS : IsCircularPointSet M r S)
    (hcard : (3 : Cardinal) ≤ Cardinal.mk S) : r ^ 2 ∈ (⊥ : Subfield F) := by
  obtain ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, h12, h13, h23⟩ := three_le_cardinal_iff.mp hcard
  exact r_sq_mem_primeField_of_isPerfectDistance hchar hr
    ⟨P₁, hS.2 hP₁, P₂, hS.2 hP₂, P₃, hS.2 hP₃, h12, h13, h23, rfl,
      hS.1.mono fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> assumption⟩

private lemma exists_pair_mem_circle_sqDist_eq_of_hasAlgCircleProp (hchar : ringChar F ≠ 2)
    {M : F × F} {r q : F} (hr : r ≠ 0) (hq0 : q ≠ 0) (hacp : HasAlgCircleProp r q)
    {P : F × F} (hP : P ∈ circle M r) :
    ∃ Q ∈ circle M r, P ≠ Q ∧ sqDist P Q = q ∧ HasRationalSqDist P Q := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ne_two hchar
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_ne_two hchar
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  rw [hasAlgCircleProp_iff] at hacp
  rcases hacp with ⟨⟨α, hαmem, hα⟩, ⟨β, _, hβ⟩⟩
  have hsouth : ((0 : F), -r) ∈ circle (0, 0) r := by simp
  obtain ⟨σ, hcir, hsq, _, hσP⟩ := exists_perm_circle_origin hr hP hsouth
  let Q₀ : F × F := (α * β, q / (2 * r) - r)
  have hQ₀ : Q₀ ∈ circle (0, 0) r := by
    rw [mem_circle_zero_origin_iff]; dsimp [Q₀]; rw [mul_pow, hα, hβ]; field_simp; ring
  have hdist₀ : sqDist (0, -r) Q₀ = q := by
    rw [sqDist_apply]; dsimp [Q₀]; rw [zero_sub, neg_sq, mul_pow, hα, hβ]; field_simp; ring
  refine ⟨σ.symm Q₀, (hcir _).mp (by simpa using hQ₀),
    fun he ↦ hq0 (by rw [← hdist₀, ← hσP, he, σ.apply_symm_apply, sqDist_self]),
    by rw [← hsq P (σ.symm Q₀), hσP, σ.apply_symm_apply, hdist₀], ?_⟩
  rw [hasRationalSqDist_def, ← hsq P (σ.symm Q₀), hσP, σ.apply_symm_apply, hdist₀]
  exact ⟨⟨α, hαmem⟩, hα⟩

private lemma param_div_two_mul_mem_bot_of_hasAlgCircleProp (hchar : ringChar F ≠ 2)
    {r q t : F} (hr : r ≠ 0) (ht : t ^ 2 + 1 ≠ 0) (hq0 : q ≠ 0)
    (hq : q = 4 * r ^ 2 / (t ^ 2 + 1)) (hacp : HasAlgCircleProp r q) :
    t / (2 * r) ∈ (⊥ : Subfield F) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ne_two hchar
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_ne_two hchar
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hid : q * (t / (2 * r)) ^ 2 = 1 - q / (4 * r ^ 2) := by rw [hq]; field_simp; ring
  rw [hasAlgCircleProp_def] at hacp
  exact (isPrimeSquare_sq_iff_mem_bot _).mp <|
    (isPrimeSquare_mul_left_iff hacp.1 hq0).mp (hid.symm ▸ hacp.2)

/-- In characteristic `≠ 2`, on a circle of nonzero radius admitting a circular point set of
cardinality at least `3`, any nonzero squared distance satisfying the algebraic circle property has
the extension property. -/
theorem hasExtensionProperty_of_hasAlgCircleProp (hchar : ringChar F ≠ 2) {M : F × F} {r q : F}
    (hr : r ≠ 0)
    (hS : ∃ S : Set (F × F), IsCircularPointSet M r S ∧ (3 : Cardinal) ≤ Cardinal.mk S)
    (hq0 : q ≠ 0) (hacp : HasAlgCircleProp r q) : HasExtensionProperty M r q := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ne_two hchar
  refine ⟨hS, ?_, ?_⟩
  · have hP₁ := add_radius_fst_mem_circle M r
    obtain ⟨P₂, hP₂, hne, hd, hrat⟩ :=
      exists_pair_mem_circle_sqDist_eq_of_hasAlgCircleProp hchar hr hq0 hacp hP₁
    exact ⟨(M.1 + r, M.2), hP₁, P₂, hP₂, hne, hd, hrat⟩
  · intro T hTcir hTcard P hPT Q hQc hPQ R hRT
    rcases eq_or_ne R P with rfl | hRP
    · rw [hasRationalSqDist_def, sqDist_comm, hPQ]; exact hacp.1
    · obtain ⟨⟨U, hUT⟩, hU1, hU2⟩ :=
        Cardinal.exists_ne_ne_of_three_le hTcard ⟨P, hPT⟩ ⟨R, hRT⟩
      have hPRperf : IsPerfectDistance M r (sqDist P R) :=
        ⟨P, hTcir.2 hPT, R, hTcir.2 hRT, U, hTcir.2 hUT, hRP.symm,
          fun h ↦ hU1 (Subtype.ext h.symm), fun h ↦ hU2 (Subtype.ext h.symm), rfl,
          hTcir.1.mono fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> assumption⟩
      have hacp' := hasAlgCircleProp_of_isPerfectDistance hchar hr hPRperf
      have hPR0 : sqDist P R ≠ 0 :=
        sqDist_ne_zero_of_mem_circle hchar hr (hTcir.2 hPT) (hTcir.2 hRT) hRP.symm
      have hnorth : ((0 : F), 0 + r) ∈ circle (0, 0) r := add_radius_snd_mem_circle (0, 0) r
      obtain ⟨σ, hcir, hsq, _, hσP⟩ := exists_perm_circle_origin hr (hTcir.2 hPT) hnorth
      have hσQ_dist : sqDist (0, 0 + r) (σ Q) = q := by rw [← hσP, hsq, hPQ]
      have hσR_dist : sqDist (0, 0 + r) (σ R) = sqDist P R := by rw [← hσP, hsq]
      obtain ⟨tQ, ⟨htQ, hpQ⟩, _⟩ := existsUnique_paramNeTwo_of_mem_circle hchar hr
        ((hcir Q).mpr hQc) (fun h ↦ hq0 (by rw [← hσQ_dist, h, sqDist_self]))
      obtain ⟨tR, ⟨htR, hpR⟩, _⟩ := existsUnique_paramNeTwo_of_mem_circle hchar hr
        ((hcir R).mpr (hTcir.2 hRT)) (fun h ↦ hPR0 (by rw [← hσR_dist, h, sqDist_self]))
      have hq_param : q = 4 * r ^ 2 / (tQ ^ 2 + 1) := by
        rw [← hσQ_dist, sqDist_comm, ← hpQ]; exact sqDist_paramNeTwo_north (0 : F) 0 r htQ
      have hPR_param : sqDist P R = 4 * r ^ 2 / (tR ^ 2 + 1) := by
        rw [← hσR_dist, sqDist_comm, ← hpR]; exact sqDist_paramNeTwo_north (0 : F) 0 r htR
      have htQ_mem := param_div_two_mul_mem_bot_of_hasAlgCircleProp hchar hr htQ hq0 hq_param hacp
      have htR_mem :=
        param_div_two_mul_mem_bot_of_hasAlgCircleProp hchar hr htR hPR0 hPR_param hacp'
      have hQR_eq : sqDist Q R = q * sqDist P R * (tQ / (2 * r) - tR / (2 * r)) ^ 2 := by
        rw [← hsq Q R, ← hpQ, ← hpR, sqDist_paramNeTwo (0 : F) 0 r htQ htR, hq_param, hPR_param]
        field_simp; ring
      rw [hasRationalSqDist_def, hQR_eq]
      exact (hacp.1.mul hacp'.1).mul (isPrimeSquare_sq_of_mem_bot (sub_mem htQ_mem htR_mem))

/-- In characteristic `≠ 2` with `r ≠ 0`, a squared distance has the extension property with
respect to `circle M r` if and only if it is perfect with respect to `circle M r`. -/
theorem hasExtensionProperty_iff_isPerfectDistance (hchar : ringChar F ≠ 2) (M : F × F)
    {r : F} (hr : r ≠ 0) (q : F) :
    HasExtensionProperty M r q ↔ IsPerfectDistance M r q := by
  constructor
  · intro hext; rcases hext.1 with ⟨S, hScir, hScard⟩
    obtain ⟨P, hPS, R₁, hR₁S, R₂, hR₂S, hPR₁, hPR₂, hR₁₂⟩ := three_le_cardinal_iff.mp hScard
    obtain ⟨Q, hQc, hPQne, hPQ, hPQrat⟩ :=
      hext.exists_mem_circle_sqDist_eq_of_mem hr (hScir.2 hPS)
    have hR : ∃ R ∈ S, R ≠ P ∧ R ≠ Q := by
      by_cases h1 : R₁ = Q
      · exact ⟨R₂, hR₂S, hPR₂.symm, h1 ▸ hR₁₂.symm⟩
      · exact ⟨R₁, hR₁S, hPR₁.symm, h1⟩
    rcases hR with ⟨R, hRS, hRP, hRQ⟩; rw [isPerfectDistance_iff]
    exact ⟨P, hScir.2 hPS, Q, hQc, R, hScir.2 hRS, hPQne, hRP.symm, hRQ.symm, hPQ,
      hPQrat, hScir.1 hPS hRS, hext.2.2 S hScir hScard P hPS Q hQc hPQ R hRS⟩
  · intro hperf
    exact hasExtensionProperty_of_hasAlgCircleProp hchar hr hperf.exists_isCircularPointSet
      (hperf.ne_zero hchar hr) (hasAlgCircleProp_of_isPerfectDistance hchar hr hperf)

end AlgebraicCircleAndExtension

/-! ### 3. Prime-Field Occurrence and Triangle Side Rationality -/

section PrimeFieldPerfectDistances

variable {F : Type*} [Field F]

/-- Over a prime field of characteristic `≠ 2`, any nonzero prime-field square `q ≠ 4 * r ^ 2`
occurring as the squared distance between two points on `circle M r` (`r ≠ 0`) is perfect with
respect to `circle M r`. -/
theorem isPerfectDistance_of_mem_circle_primeField (hF : IsPrimeField F)
    (hchar : ringChar F ≠ 2) {M : F × F} {r q : F} (hr : r ≠ 0) (hqsq : IsPrimeSquare q)
    (hq0 : q ≠ 0) (hq4 : q ≠ 4 * r ^ 2) {P₁ P₂ : F × F} (hP₁ : P₁ ∈ circle M r)
    (hP₂ : P₂ ∈ circle M r) (hdist : sqDist P₁ P₂ = q) : IsPerfectDistance M r q := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ne_two hchar
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_ne_two hchar
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  rw [isPerfectDistance_zero_origin]
  have heast : (r, (0 : F)) ∈ circle (0, 0) r := by simp
  obtain ⟨σ, hcir, hsq, _, hσP₁⟩ := exists_perm_circle_origin hr hP₁ heast
  have hσP₂ : σ P₂ ∈ circle (0, 0) r := (hcir P₂).mpr hP₂
  have hdistQ₂_raw : sqDist (r, 0) (σ P₂) = q := by rw [← hσP₁, hsq, hdist]
  rcases hσP₂' : σ P₂ with ⟨x, y⟩; rw [hσP₂'] at hσP₂ hdistQ₂_raw
  have hσP₂_c := hσP₂; rw [mem_circle_zero_origin_iff] at hσP₂_c
  have hdistQ₂ := hdistQ₂_raw; rw [sqDist_apply] at hdistQ₂; dsimp only at hσP₂_c hdistQ₂
  have hx : x = r - q / (2 * r) := by
    have hsub : 2 * r * x = 2 * r ^ 2 - q := by linear_combination hσP₂_c - hdistQ₂
    field_simp; linear_combination hsub
  have hy2 : y ^ 2 = q * (1 - q / (4 * r ^ 2)) := by
    have hsub : x ^ 2 + y ^ 2 = r ^ 2 := hσP₂_c
    rw [hx] at hsub; field_simp at hsub ⊢; linear_combination hsub
  have hy0 : y ≠ 0 := by
    intro hy; rw [hy, zero_pow two_ne_zero] at hy2
    rcases mul_eq_zero.mp hy2.symm with h0 | h1
    · exact hq0 h0
    · apply hq4; field_simp at h1; linear_combination -h1
  have hQ₃ : (x, -y) ∈ circle (0, 0) r := by
    rw [mem_circle_zero_origin_iff]; simpa [neg_sq] using hσP₂_c
  have hdistQ₃ : sqDist (r, 0) (x, -y) = q := by
    rw [sqDist_apply]; simpa [neg_sq] using hdistQ₂
  have hne23 : (x, y) ≠ (x, -y) := fun h ↦
    (mul_eq_zero.mp (by linear_combination congrArg Prod.snd h : 2 * y = 0)).elim h2 hy0
  have hrat23 : HasRationalSqDist (x, y) (x, -y) := by
    rw [hasRationalSqDist_def, sqDist_apply, show (x - x) ^ 2 + (y - -y) ^ 2 = (2 * y) ^ 2 by ring]
    exact isPrimeSquare_sq_of_mem_bot ((isPrimeField_iff_forall_mem_bot F).mp hF _)
  rw [isPerfectDistance_iff]
  exact ⟨(r, 0), heast, (x, y), hσP₂, (x, -y), hQ₃,
    fun h ↦ hq0 (by rw [← hdistQ₂_raw, h, sqDist_self]),
    fun h ↦ hq0 (by rw [← hdistQ₃, h, sqDist_self]), hne23, hdistQ₂_raw,
    (hasRationalSqDist_def _ _).mpr (hdistQ₂_raw.symm ▸ hqsq),
    (hasRationalSqDist_def _ _).mpr (hdistQ₃.symm ▸ hqsq), hrat23⟩

/-- Over a prime field of characteristic `≠ 2`, if three points `A, B, C` on a circle of nonzero
radius satisfy `HasRationalSqDist B C` and `HasRationalSqDist A C`, then `HasRationalSqDist A B`
holds as well. -/
theorem hasRationalSqDist_third_side_of_primeField (hF : IsPrimeField F)
    (hchar : ringChar F ≠ 2) {M : F × F} {r : F} (hr : r ≠ 0) {A B C : F × F}
    (hA : A ∈ circle M r) (hB : B ∈ circle M r) (hC : C ∈ circle M r)
    (hBCrat : HasRationalSqDist B C) (hACrat : HasRationalSqDist A C) :
    HasRationalSqDist A B := by
  rcases eq_or_ne A C with rfl | hAC
  · exact (hasRationalSqDist_comm B A).mp hBCrat
  rcases eq_or_ne B C with rfl | hBC
  · exact hACrat
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ne_two hchar
  have hnorth : ((0 : F), 0 + r) ∈ circle (0, 0) r := add_radius_snd_mem_circle (0, 0) r
  obtain ⟨σ, hcir, hsq, _, hσC⟩ := exists_perm_circle_origin hr hC hnorth
  obtain ⟨tA, ⟨htA, hpA⟩, _⟩ := existsUnique_paramNeTwo_of_mem_circle hchar hr
    ((hcir A).mpr hA) (fun h ↦ hAC (σ.injective (h.trans hσC.symm)))
  obtain ⟨tB, ⟨htB, hpB⟩, _⟩ := existsUnique_paramNeTwo_of_mem_circle hchar hr
    ((hcir B).mpr hB) (fun h ↦ hBC (σ.injective (h.trans hσC.symm)))
  have hAC_eq : sqDist A C = 4 * r ^ 2 / (tA ^ 2 + 1) := by
    rw [← hsq A C, hσC, ← hpA]; exact sqDist_paramNeTwo_north (0 : F) 0 r htA
  have hBC_eq : sqDist B C = 4 * r ^ 2 / (tB ^ 2 + 1) := by
    rw [← hsq B C, hσC, ← hpB]; exact sqDist_paramNeTwo_north (0 : F) 0 r htB
  have hAB_eq : sqDist A B = sqDist A C * sqDist B C * ((tA - tB) / (2 * r)) ^ 2 := by
    rw [← hsq A B, ← hpA, ← hpB, sqDist_paramNeTwo (0 : F) 0 r htA htB, hAC_eq, hBC_eq]
    field_simp; ring
  rw [hasRationalSqDist_def, hAB_eq]
  exact (((hasRationalSqDist_def A C).mp hACrat).mul ((hasRationalSqDist_def B C).mp hBCrat)).mul
    (isPrimeSquare_sq_of_mem_bot ((isPrimeField_iff_forall_mem_bot F).mp hF _))

end PrimeFieldPerfectDistances

/-! ### 4. Parametric Criterion and Erratum Counterexample (Proposition 3.21) -/

section ParametrizationOfPerfectDistances

/-- Over `ℝ`, taking `r = 1 + Real.sqrt 2` and `t = 1 ∈ (⊥ : Subfield ℝ)` satisfies `r ≠ 0`,
`t ≠ 0`, `t ^ 2 + r ^ 2 ≠ 0`, and `q := (4 * t * r ^ 2 / (t ^ 2 + r ^ 2)) ^ 2 ≠ 4 * r ^ 2`, while
`q` is not perfect with respect to `circle (0, 0) r`. -/
theorem not_prop_alg_crit_as_stated :
    let r : ℝ := 1 + Real.sqrt 2
    let t : ℝ := 1
    let q : ℝ := (4 * t * r ^ 2 / (t ^ 2 + r ^ 2)) ^ 2
    r ≠ 0 ∧ t ∈ (⊥ : Subfield ℝ) ∧ t ≠ 0 ∧ t ^ 2 + r ^ 2 ≠ 0 ∧
      q ≠ 4 * r ^ 2 ∧ ¬ IsPerfectDistance (0, 0) r q := by
  intro r t q
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr0 : r ≠ 0 := by dsimp [r]; linarith
  have htr0 : t ^ 2 + r ^ 2 ≠ 0 := by dsimp [t]; positivity
  have hinner : 4 * t * r ^ 2 / (t ^ 2 + r ^ 2) = 2 + Real.sqrt 2 := by
    dsimp [r, t]; rw [div_eq_iff htr0]; linear_combination -Real.sqrt 2 * hsq2
  have hq_eq : q = 6 + 4 * Real.sqrt 2 := by dsimp [q]; rw [hinner]; linear_combination hsq2
  have h4r2_eq : 4 * r ^ 2 = 12 + 8 * Real.sqrt 2 := by dsimp [r]; linear_combination 4 * hsq2
  have hq4 : q ≠ 4 * r ^ 2 := by rw [hq_eq, h4r2_eq]; linarith
  refine ⟨hr0, one_mem _, one_ne_zero, htr0, hq4, fun hperf ↦ ?_⟩
  have hq_mem : q ∈ (⊥ : Subfield ℝ) := hperf.isPrimeSquare.mem_bot
  rw [Subfield.bot_eq_of_charZero] at hq_mem; rcases hq_mem with ⟨a, ha⟩
  apply irrational_sqrt_two; refine ⟨(a - 6) / 4, ?_⟩; push_cast
  have ha' : (a : ℝ) = 6 + 4 * Real.sqrt 2 := ha.trans hq_eq; linarith

/-- In characteristic `≠ 2`, for `r ≠ 0` and `q ≠ 4 * r ^ 2`, `q` is perfect with respect to
`circle M r` if and only if `r ^ 2 ∈ (⊥ : Subfield F)` and there exists `t : (⊥ : Subfield F)` with
`(t : F) ≠ 0`, `(t : F) ^ 2 + r ^ 2 ≠ 0`, and
`q = (4 * (t : F) * r ^ 2 / ((t : F) ^ 2 + r ^ 2)) ^ 2`. -/
theorem isPerfectDistance_iff_exists_param {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    (M : F × F) {r : F} (hr : r ≠ 0) {q : F} (hq4 : q ≠ 4 * r ^ 2) :
    IsPerfectDistance M r q ↔
      r ^ 2 ∈ (⊥ : Subfield F) ∧
        ∃ t : (⊥ : Subfield F), (t : F) ≠ 0 ∧ (t : F) ^ 2 + r ^ 2 ≠ 0 ∧
          q = (4 * (t : F) * r ^ 2 / ((t : F) ^ 2 + r ^ 2)) ^ 2 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ne_two hchar
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_ne_two hchar
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  constructor
  · intro hperf; have hr2_mem := r_sq_mem_primeField_of_isPerfectDistance hchar hr hperf
    have hq0 := hperf.ne_zero hchar hr
    have hacp := hasAlgCircleProp_of_isPerfectDistance hchar hr hperf
    rw [hasAlgCircleProp_def, isPrimeSquare_def, isPrimeSquare_def] at hacp
    rcases hacp with ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩
    have hx₀_ne : (x₀ : F) ≠ 0 := fun h0 ↦ hq0 (by rw [← hx₀, h0, zero_pow two_ne_zero])
    have hy₀_add : (y₀ : F) + 1 ≠ 0 := by
      intro h0; have hy_neg : (y₀ : F) = -1 := eq_neg_of_add_eq_zero_left h0
      rw [hy_neg, neg_one_sq] at hy₀; apply hq0; field_simp at hy₀; linear_combination hy₀
    let t : (⊥ : Subfield F) := x₀ / (2 * (y₀ + 1))
    have ht_coe : (t : F) = (x₀ : F) / (2 * ((y₀ : F) + 1)) := rfl
    have hxy_rel : (x₀ : F) ^ 2 = 4 * r ^ 2 * (1 - (y₀ : F) ^ 2) := by
      rw [hx₀, hy₀]; field_simp; ring
    have hden_eq : (t : F) ^ 2 + r ^ 2 = 2 * r ^ 2 / ((y₀ : F) + 1) := by
      rw [ht_coe, div_pow, mul_pow, hxy_rel]; field_simp; ring
    have hparam : 4 * (t : F) * r ^ 2 / ((t : F) ^ 2 + r ^ 2) = (x₀ : F) := by
      rw [hden_eq, ht_coe]; field_simp; ring
    refine ⟨hr2_mem, t, by rw [ht_coe]; exact div_ne_zero hx₀_ne (mul_ne_zero h2 hy₀_add),
      by rw [hden_eq]; exact div_ne_zero (mul_ne_zero h2 hr2) hy₀_add, ?_⟩
    rw [hparam, hx₀]
  · rintro ⟨hr2_mem, t, ht0, htr0, rfl⟩
    let x₀ : F := 4 * (t : F) * r ^ 2 / ((t : F) ^ 2 + r ^ 2)
    let y₀ : F := ((t : F) ^ 2 - r ^ 2) / ((t : F) ^ 2 + r ^ 2)
    have hx₀_mem : x₀ ∈ (⊥ : Subfield F) :=
      div_mem (mul_mem (mul_mem (ofNat_mem (⊥ : Subfield F) 4) t.prop) hr2_mem)
        (add_mem (pow_mem t.prop 2) hr2_mem)
    have hy₀_mem : y₀ ∈ (⊥ : Subfield F) :=
      div_mem (sub_mem (pow_mem t.prop 2) hr2_mem) (add_mem (pow_mem t.prop 2) hr2_mem)
    have hx₀_ne : x₀ ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero h4 ht0) hr2) htr0
    have hy₀_sq : y₀ ^ 2 = 1 - x₀ ^ 2 / (4 * r ^ 2) := by dsimp [x₀, y₀]; field_simp; ring
    have hy₀_ne : y₀ ≠ 0 := by
      intro hy; have hx₀2 : x₀ ^ 2 = (4 * (t : F) * r ^ 2 / ((t : F) ^ 2 + r ^ 2)) ^ 2 := rfl
      apply hq4; rw [← hx₀2]; rw [hy, zero_pow two_ne_zero] at hy₀_sq
      field_simp at hy₀_sq; linear_combination hy₀_sq
    rw [isPerfectDistance_zero_origin]
    let y : F := x₀ * y₀; let x : F := r - x₀ ^ 2 / (2 * r)
    have heast : (r, (0 : F)) ∈ circle (0, 0) r := by simp
    have hP₂ : (x, y) ∈ circle (0, 0) r := by
      rw [mem_circle_zero_origin_iff]; dsimp [x, y]; rw [mul_pow, hy₀_sq]; field_simp; ring
    have hP₃ : (x, -y) ∈ circle (0, 0) r := by
      rw [mem_circle_zero_origin_iff]; simpa [neg_sq] using hP₂
    have hdist2 : sqDist (r, 0) (x, y) = x₀ ^ 2 := by
      rw [sqDist_apply]; dsimp [x, y]; rw [zero_sub, neg_sq, mul_pow, hy₀_sq]; field_simp; ring
    have hdist3 : sqDist (r, 0) (x, -y) = x₀ ^ 2 := by
      rw [sqDist_apply]; simpa [neg_sq] using hdist2
    have hq_ne : x₀ ^ 2 ≠ 0 := pow_ne_zero 2 hx₀_ne
    have hne23 : (x, y) ≠ (x, -y) := fun h ↦
      (mul_eq_zero.mp (by linear_combination congrArg Prod.snd h : 2 * y = 0)).elim h2
        (mul_ne_zero hx₀_ne hy₀_ne)
    have hrat23 : HasRationalSqDist (x, y) (x, -y) := by
      rw [hasRationalSqDist_def, sqDist_apply,
        show (x - x) ^ 2 + (y - -y) ^ 2 = (2 * y) ^ 2 by ring]
      exact isPrimeSquare_sq_of_mem_bot
        (mul_mem (ofNat_mem (⊥ : Subfield F) 2) (mul_mem hx₀_mem hy₀_mem))
    rw [isPerfectDistance_iff]
    exact ⟨(r, 0), heast, (x, y), hP₂, (x, -y), hP₃,
      fun h ↦ hq_ne (by rw [← hdist2, h, sqDist_self]),
      fun h ↦ hq_ne (by rw [← hdist3, h, sqDist_self]), hne23, hdist2,
      (hasRationalSqDist_def _ _).mpr (hdist2.symm ▸ isPrimeSquare_sq_of_mem_bot hx₀_mem),
      (hasRationalSqDist_def _ _).mpr (hdist3.symm ▸ isPrimeSquare_sq_of_mem_bot hx₀_mem), hrat23⟩

end ParametrizationOfPerfectDistances

/-! ### 5. Multiplicity of Points at Fixed Squared Distance (Lemma 3.22) -/

section CircleDistanceMultiplicity

variable {F : Type*} [Field F]

private lemma mem_circle_south_sqDist_iff (hchar : ringChar F ≠ 2) {r : F} (hr : r ≠ 0)
    (q : F) (Q : F × F) :
    Q ∈ circle (0, 0) r ∧ sqDist (0, -r) Q = q ↔
      Q.2 = q / (2 * r) - r ∧ Q.1 ^ 2 = q * (1 - q / (4 * r ^ 2)) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ne_two hchar
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_ne_two hchar
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  rw [mem_circle_zero_origin_iff, sqDist_apply]; dsimp only; constructor
  · rintro ⟨hc, hd⟩
    have hy : Q.2 = q / (2 * r) - r := by
      have hsub : 2 * r * Q.2 = q - 2 * r ^ 2 := by linear_combination hd - hc
      field_simp; linear_combination hsub
    refine ⟨hy, ?_⟩; rw [hy] at hc; field_simp at hc ⊢; linear_combination hc
  · rintro ⟨hy, hx⟩
    exact ⟨by rw [hy]; field_simp at hx ⊢; linear_combination hx,
      by rw [hy]; field_simp at hx ⊢; linear_combination hx⟩

private lemma circle_sqDist_eq_set_equiv_south {r : F} (hr : r ≠ 0) {M P : F × F}
    (hP : P ∈ circle M r) (q : F) :
    ∃ σ : Equiv.Perm (F × F),
      σ '' {Q ∈ circle M r | sqDist P Q = q} =
        {Q ∈ circle (0, 0) r | sqDist (0, -r) Q = q} := by
  have hsouth : ((0 : F), -r) ∈ circle (0, 0) r := by simp
  obtain ⟨σ, hcir, hsq, _, hσP⟩ := exists_perm_circle_origin hr hP hsouth
  refine ⟨σ, ?_⟩; ext R; constructor
  · rintro ⟨Q, ⟨hQc, hPQ⟩, rfl⟩; exact ⟨(hcir Q).mpr hQc, by rw [← hσP, hsq, hPQ]⟩
  · rintro ⟨hRc, hPR⟩
    refine ⟨σ.symm R, ⟨(hcir _).mp (by simpa using hRc), ?_⟩, σ.apply_symm_apply R⟩
    rw [← hsq P (σ.symm R), hσP, σ.apply_symm_apply R, hPR]

/-- General finiteness and multiplicity upper bound for points on `circle M r` at squared distance
`q` from any `P ∈ circle M r` (valid in characteristic `≠ 2` with `r ≠ 0`, without assuming `q` is
perfect). -/
theorem circle_sqDist_eq_set_finite_and_ncard_le (hchar : ringChar F ≠ 2) (M : F × F) {r : F}
    (hr : r ≠ 0) :
    ∀ P ∈ circle M r, ∀ q : F,
      Set.Finite {Q ∈ circle M r | sqDist P Q = q} ∧
        {Q ∈ circle M r | sqDist P Q = q}.ncard ≤
          @ite ℕ (q = 4 * r ^ 2) (Classical.propDecidable _) 1 2 := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ne_two hchar
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_ne_two hchar
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  intro P hP q
  obtain ⟨σ, himg⟩ := circle_sqDist_eq_set_equiv_south hr hP q
  let S₀ : Set (F × F) := {Q ∈ circle (0, 0) r | sqDist (0, -r) Q = q}
  have hfin_and_le :
      S₀.Finite ∧ S₀.ncard ≤ @ite ℕ (q = 4 * r ^ 2) (Classical.propDecidable _) 1 2 := by
    let y₀ : F := q / (2 * r) - r
    by_cases hne : ∃ Q₀ : F × F, Q₀ ∈ S₀
    · rcases hne with ⟨⟨x₀, y'⟩, hQ₀⟩
      have hQ₀' := (mem_circle_south_sqDist_iff hchar hr q (x₀, y')).mp hQ₀; dsimp only at hQ₀'
      have hsub : S₀ ⊆ {(x₀, y₀), (-x₀, y₀)} := by
        intro ⟨x, y⟩ hxy
        have hxy' := (mem_circle_south_sqDist_iff hchar hr q (x, y)).mp hxy; dsimp only at hxy'
        have hy : y = y₀ := hxy'.1
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hxy'.2.trans hQ₀'.2.symm) with hx | hx
        · rw [hy, hx]; exact Set.mem_insert _ _
        · rw [hy, hx]; exact Set.mem_insert_of_mem _ rfl
      have hfin_pair : ({(x₀, y₀), (-x₀, y₀)} : Set (F × F)).Finite :=
        Set.Finite.insert _ (Set.finite_singleton _)
      refine ⟨hfin_pair.subset hsub, ?_⟩
      by_cases hq4 : q = 4 * r ^ 2
      · rw [ite_eq_left hq4]
        have hx₀0 : x₀ = 0 := sq_eq_zero_iff.mp (by rw [hQ₀'.2, hq4]; field_simp; ring)
        have hsub1 : S₀ ⊆ {(0, y₀)} := fun Q hQ ↦ by
          rcases hsub hQ with rfl | rfl <;> simp [hx₀0]
        exact (Set.ncard_le_ncard hsub1 (Set.finite_singleton _)).trans (by simp)
      · rw [ite_eq_right hq4]
        exact (Set.ncard_le_ncard hsub hfin_pair).trans ((Set.ncard_insert_le _ _).trans (by simp))
    · have hS₀_empty : S₀ = ∅ := Set.not_nonempty_iff_eq_empty.mp fun ⟨Q, hQ⟩ ↦ hne ⟨Q, hQ⟩
      rw [hS₀_empty]; refine ⟨Set.finite_empty, by split_ifs <;> simp⟩
  refine ⟨(Set.finite_image_iff σ.injective.injOn).mp (himg ▸ hfin_and_le.1), ?_⟩
  rw [← Set.ncard_image_of_injective _ σ.injective, himg]; exact hfin_and_le.2

/-- In characteristic `≠ 2` with `r ≠ 0`, if `q` is perfect with respect to `circle M r`, then
every point `P ∈ circle M r` admits a point `Q ∈ circle M r` with `sqDist P Q = q`. -/
theorem exists_mem_circle_sqDist_eq_of_isPerfectDistance (hchar : ringChar F ≠ 2) {M : F × F}
    {r q : F} (hr : r ≠ 0) (hq : IsPerfectDistance M r q) :
    ∀ P ∈ circle M r, ∃ Q ∈ circle M r, sqDist P Q = q := by
  intro P hP
  obtain ⟨Q, hQ, _, hPQ, _⟩ := exists_pair_mem_circle_sqDist_eq_of_hasAlgCircleProp hchar hr
    (hq.ne_zero hchar hr) (hasAlgCircleProp_of_isPerfectDistance hchar hr hq) hP
  exact ⟨Q, hQ, hPQ⟩

/-- When `q` is perfect with respect to `circle M r` (`ringChar F ≠ 2`, `r ≠ 0`), every
`P ∈ circle M r` has `1` point on `circle M r` at squared distance `q` if `q = 4 * r ^ 2`, and `2`
points otherwise. -/
theorem circle_sqDist_eq_set_ncard (hchar : ringChar F ≠ 2) {M : F × F} {r q : F}
    (hr : r ≠ 0) (hq : IsPerfectDistance M r q) {P : F × F} (hP : P ∈ circle M r) :
    {Q ∈ circle M r | sqDist P Q = q}.ncard =
      @ite ℕ (q = 4 * r ^ 2) (Classical.propDecidable _) 1 2 := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ne_two hchar
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_ne_two hchar
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hq0 : q ≠ 0 := hq.ne_zero hchar hr
  have hacp := hasAlgCircleProp_of_isPerfectDistance hchar hr hq
  rw [hasAlgCircleProp_iff] at hacp; rcases hacp with ⟨⟨α, _, hα⟩, ⟨β, _, hβ⟩⟩
  obtain ⟨σ, himg⟩ := circle_sqDist_eq_set_equiv_south hr hP q
  let x₀ : F := α * β; let y₀ : F := q / (2 * r) - r
  have hS₀_eq : {Q ∈ circle (0, 0) r | sqDist (0, -r) Q = q} = {(x₀, y₀), (-x₀, y₀)} := by
    ext ⟨x, y⟩
    rw [Set.mem_ofPred_eq, mem_circle_south_sqDist_iff hchar hr q (x, y)]; dsimp only
    have hx₀2 : x₀ ^ 2 = q * (1 - q / (4 * r ^ 2)) := by dsimp [x₀]; rw [mul_pow, hα, hβ]
    rw [← hx₀2, sq_eq_sq_iff_eq_or_eq_neg]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; tauto
  rw [← Set.ncard_image_of_injective _ σ.injective, himg, hS₀_eq]
  by_cases hq4 : q = 4 * r ^ 2
  · have hx₀0 : x₀ = 0 :=
      sq_eq_zero_iff.mp (by dsimp [x₀]; rw [mul_pow, hα, hβ, hq4]; field_simp; ring)
    rw [ite_eq_left hq4]; simp [hx₀0]
  · have hne : (x₀, y₀) ≠ (-x₀, y₀) := by
      intro h; have hx0 : x₀ = 0 :=
        (mul_eq_zero.mp (by linear_combination congrArg Prod.fst h : 2 * x₀ = 0)).resolve_left h2
      have hprod : q * (1 - q / (4 * r ^ 2)) = 0 := by
        calc q * (1 - q / (4 * r ^ 2)) = x₀ ^ 2 := by dsimp [x₀]; rw [mul_pow, hα, hβ]
        _ = 0 := by rw [hx0, zero_pow two_ne_zero]
      rcases mul_eq_zero.mp hprod with hq0' | h1
      · exact hq0 hq0'
      · apply hq4; field_simp at h1; linear_combination -h1
    rw [ite_eq_right hq4, Set.ncard_pair hne]

/-- In characteristic `≠ 2` with `r ≠ 0`, for a perfect distance `q` with respect to `circle M r`
and any `P ∈ circle M r`, there exist two distinct points `Q₁, Q₂ ∈ circle M r` at squared distance
`q` from `P` if and only if `q ≠ 4 * r ^ 2`. -/
theorem exists_two_mem_circle_sqDist_eq_iff (hchar : ringChar F ≠ 2) {M : F × F} {r q : F}
    (hr : r ≠ 0) (hq : IsPerfectDistance M r q) :
    ∀ P ∈ circle M r,
      ((∃ Q₁ ∈ circle M r, ∃ Q₂ ∈ circle M r,
        Q₁ ≠ Q₂ ∧ sqDist P Q₁ = q ∧ sqDist P Q₂ = q) ↔ q ≠ 4 * r ^ 2) := by
  classical
  intro P hP
  have hbound := circle_sqDist_eq_set_finite_and_ncard_le hchar M hr P hP q
  have hcard := circle_sqDist_eq_set_ncard hchar hr hq hP
  constructor
  · rintro ⟨Q₁, hQ₁, Q₂, hQ₂, hne, h1, h2⟩ hq4
    have hsub : {Q₁, Q₂} ⊆ {Q ∈ circle M r | sqDist P Q = q} := fun Q hQ ↦ by
      rcases hQ with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
    have hle : 2 ≤ {Q ∈ circle M r | sqDist P Q = q}.ncard := by
      rw [← Set.ncard_pair hne]; exact Set.ncard_le_ncard hsub hbound.1
    rw [hcard, ite_eq_left hq4] at hle; omega
  · intro hq4; rw [ite_eq_right hq4] at hcard
    obtain ⟨Q₁, hQ₁, Q₂, hQ₂, hne⟩ := (Set.one_lt_ncard hbound.1).mp (by omega)
    exact ⟨Q₁, hQ₁.1, Q₂, hQ₂.1, hne, hQ₁.2, hQ₂.2⟩

end CircleDistanceMultiplicity

/-! ### 6. Concrete Examples over `ZMod 5`, `ZMod 7`, and `F₄₉` -/

section ZModFivePerfExamples

local instance instFactPrimeFivePerf : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The unit circle `circle (0, 0) (1 : ZMod 5)` consists of `(1, 0)`, `(4, 0)`, `(0, 1)`, and
`(0, 4)`. -/
theorem circle_zero_one_zmod_five_eq :
    circle (0, 0) (1 : ZMod 5) = {(1, 0), (4, 0), (0, 1), (0, 4)} := by
  ext ⟨x, y⟩
  simp only [mem_circle_zero_origin_iff, one_pow, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases x <;> fin_cases y <;> decide

/-- `(4, 1)` does not lie on `circle (0, 0) (1 : ZMod 5)`. -/
theorem not_mem_circle_zero_one_zmod_five : ((4 : ZMod 5), 1) ∉ circle (0, 0) (1 : ZMod 5) := by
  rw [mem_circle_zero_origin_iff]; decide

/-- The squares in `ZMod 5` are precisely `0, 1, 4`. -/
theorem isSquare_zmod_five_iff (x : ZMod 5) : IsSquare x ↔ x ∈ ({0, 1, 4} : Set (ZMod 5)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, ?_⟩
  · subst hy; fin_cases y <;> decide
  · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, by decide⟩]

/-- The prime-field squares in `ZMod 5` are precisely `0, 1, 4`. -/
theorem isPrimeSquare_zmod_five_iff (x : ZMod 5) :
    IsPrimeSquare x ↔ x ∈ ({0, 1, 4} : Set (ZMod 5)) := by
  rw [isPrimeSquare_zmod_iff, isSquare_zmod_five_iff]

/-- Every circular point set on `circle (0, 0) (1 : ZMod 5)` has cardinality at most `2`. -/
theorem cardinal_le_two_of_isCircularPointSet_zmod_five {S : Set (ZMod 5 × ZMod 5)}
    (hS : IsCircularPointSet (0, 0) (1 : ZMod 5) S) : Cardinal.mk S ≤ 2 := by
  let g₁ : Finset (ZMod 5 × ZMod 5) := {(1, 0), (4, 0)}
  let g₂ : Finset (ZMod 5 × ZMod 5) := {(0, 1), (0, 4)}
  have hsub : S ⊆ (g₁ : Set _) ∨ S ⊆ (g₂ : Set _) := by
    by_contra h; push Not at h; rw [Set.not_subset, Set.not_subset] at h
    rcases h with ⟨⟨P, hPS, hPg₁⟩, ⟨Q, hQS, hQg₂⟩⟩
    have hPc := hS.2 hPS; have hQc := hS.2 hQS; rw [circle_zero_one_zmod_five_eq] at hPc hQc
    have hPQ := hS.1 hPS hQS
    rw [hasRationalSqDist_def, isPrimeSquare_zmod_five_iff, sqDist_apply] at hPQ
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, g₁, g₂] at hPg₁ hQg₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hPc hQc
    rcases hPc with rfl | rfl | rfl | rfl <;> rcases hQc with rfl | rfl | rfl | rfl <;>
      revert hPg₁ hQg₂ hPQ <;> decide
  have hle : ∀ g : Finset (ZMod 5 × ZMod 5), g.card = 2 → S ⊆ (g : Set _) →
      Cardinal.mk S ≤ (2 : Cardinal) := fun g hg hSg ↦ (Cardinal.mk_le_mk_of_subset hSg).trans
    (by rw [Cardinal.mk_fintype]; exact Nat.cast_le.mpr (by simpa [Fintype.card_coe] using hg.le))
  rcases hsub with h1 | h2; exacts [hle g₁ (by decide) h1, hle g₂ (by decide) h2]

/-- Over `ZMod 5`, `4` satisfies `HasAlgCircleProp (1 : ZMod 5) 4`. -/
theorem hasAlgCircleProp_zmod_five_four : HasAlgCircleProp (1 : ZMod 5) 4 := by
  rw [hasAlgCircleProp_def, isPrimeSquare_zmod_five_iff, isPrimeSquare_zmod_five_iff]
  rw [show (4 : ZMod 5) / (4 * 1 ^ 2) = 1 by
    rw [div_eq_iff (by decide : (4 : ZMod 5) * 1 ^ 2 ≠ 0)]; decide]; decide

/-- Over `ZMod 5`, `4` is not a perfect distance on `circle (0, 0) (1 : ZMod 5)`. -/
theorem not_isPerfectDistance_zmod_five_four : ¬ IsPerfectDistance (0, 0) (1 : ZMod 5) 4 := by
  intro h; have h32 : (3 : Cardinal) ≤ 2 := h.exists_isCircularPointSet.choose_spec.2.trans
    (cardinal_le_two_of_isCircularPointSet_zmod_five h.exists_isCircularPointSet.choose_spec.1)
  norm_num at h32

/-- Over `ZMod 5`, `4` does not have the extension property on `circle (0, 0) (1 : ZMod 5)`. -/
theorem not_hasExtensionProperty_zmod_five_four :
    ¬ HasExtensionProperty (0, 0) (1 : ZMod 5) 4 := by
  rintro ⟨⟨S, hScir, hScard⟩, _⟩
  have h32 : (3 : Cardinal) ≤ 2 :=
    hScard.trans (cardinal_le_two_of_isCircularPointSet_zmod_five hScir)
  norm_num at h32

end ZModFivePerfExamples

section ZModSevenPerfExamples

local instance instFactPrimeSevenPerf : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Over `ZMod 7`, `2` satisfies the algebraic circle property for radius `1`. -/
theorem hasAlgCircleProp_zmod_seven_two : HasAlgCircleProp (1 : ZMod 7) 2 := by
  rw [hasAlgCircleProp_def, isPrimeSquare_zmod_seven_iff, isPrimeSquare_zmod_seven_iff]
  rw [show (2 : ZMod 7) / (4 * 1 ^ 2) = 4 by
    rw [div_eq_iff (by decide : (4 : ZMod 7) * 1 ^ 2 ≠ 0)]; decide]; decide

/-- Over `ZMod 7`, `4` satisfies the algebraic circle property for radius `1`. -/
theorem hasAlgCircleProp_zmod_seven_four : HasAlgCircleProp (1 : ZMod 7) 4 := by
  rw [hasAlgCircleProp_def, isPrimeSquare_zmod_seven_iff, isPrimeSquare_zmod_seven_iff]
  rw [show (4 : ZMod 7) / (4 * 1 ^ 2) = 1 by
    rw [div_eq_iff (by decide : (4 : ZMod 7) * 1 ^ 2 ≠ 0)]; decide]; decide

/-- Over `ZMod 7`, `1` fails the algebraic circle property for radius `1`. -/
theorem not_hasAlgCircleProp_zmod_seven_one : ¬ HasAlgCircleProp (1 : ZMod 7) 1 := by
  rw [hasAlgCircleProp_def, isPrimeSquare_zmod_seven_iff, isPrimeSquare_zmod_seven_iff]
  rw [show (1 : ZMod 7) / (4 * 1 ^ 2) = 2 by
    rw [div_eq_iff (by decide : (4 : ZMod 7) * 1 ^ 2 ≠ 0)]; decide]; decide

/-- Over `ZMod 7`, `2` is a perfect distance for `circle (0, 0) 1`. -/
theorem isPerfectDistance_zmod_seven_two : IsPerfectDistance (0, 0) (1 : ZMod 7) 2 := by
  rw [isPerfectDistance_iff]
  refine ⟨(0, 1), ?_, (1, 0), ?_, (0, 6), ?_, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  all_goals try (rw [circle_zero_one_zmod_seven_eq]; decide)
  all_goals try (rw [sqDist_apply]; decide)
  all_goals (rw [hasRationalSqDist_def, isPrimeSquare_zmod_seven_iff, sqDist_apply]; decide)

/-- Over `ZMod 7`, `4` is a perfect distance for `circle (0, 0) 1`. -/
theorem isPerfectDistance_zmod_seven_four : IsPerfectDistance (0, 0) (1 : ZMod 7) 4 := by
  rw [isPerfectDistance_iff]
  refine ⟨(0, 1), ?_, (0, 6), ?_, (1, 0), ?_, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  all_goals try (rw [circle_zero_one_zmod_seven_eq]; decide)
  all_goals try (rw [sqDist_apply]; decide)
  all_goals (rw [hasRationalSqDist_def, isPrimeSquare_zmod_seven_iff, sqDist_apply]; decide)

/-- Over `ZMod 7`, `1` is not a perfect distance for `circle (0, 0) 1`. -/
theorem not_isPerfectDistance_zmod_seven_one : ¬ IsPerfectDistance (0, 0) (1 : ZMod 7) 1 := by
  intro h; have hchar : ringChar (ZMod 7) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  exact not_hasAlgCircleProp_zmod_seven_one
    (hasAlgCircleProp_of_isPerfectDistance hchar one_ne_zero h)

end ZModSevenPerfExamples

section F49Examples

open scoped Polynomial

local instance instFactPrimeSevenF49 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Irreducibility of `X ^ 2 + 1` over `ZMod 7`. -/
theorem irreducible_X_sq_add_one_zmod_seven :
    Irreducible (Polynomial.X ^ 2 + 1 : (ZMod 7)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · have hdeg : (Polynomial.X ^ 2 + 1 : (ZMod 7)[X]).natDegree = 2 := by
      simpa only [Polynomial.C_1] using
        Polynomial.natDegree_X_pow_add_C (n := 2) (r := (1 : ZMod 7))
    rw [hdeg]; decide
  · intro x hx
    rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hx
    fin_cases x <;> revert hx <;> decide

local instance instFactIrredF49 :
    Fact (Irreducible (Polynomial.X ^ 2 + 1 : (ZMod 7)[X])) :=
  ⟨irreducible_X_sq_add_one_zmod_seven⟩

/-- The finite field `𝔽₄₉ = 𝔽₇[a]` obtained by adjoining a root `a` of `X ^ 2 + 1` to `ZMod 7`. -/
abbrev F₄₉ : Type := AdjoinRoot (Polynomial.X ^ 2 + 1 : (ZMod 7)[X])

/-- The adjoined root `a` of `X ^ 2 + 1` in `F₄₉`. -/
noncomputable def rootF₄₉ : F₄₉ := AdjoinRoot.root (Polynomial.X ^ 2 + 1 : (ZMod 7)[X])

private lemma rootF₄₉_sq : rootF₄₉ ^ 2 = -1 := by
  have hroot : (Polynomial.X ^ 2 + 1 : (ZMod 7)[X]).eval₂
      (AdjoinRoot.of (Polynomial.X ^ 2 + 1 : (ZMod 7)[X])) rootF₄₉ = 0 := AdjoinRoot.eval₂_root _
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_one] at hroot; linear_combination hroot

private lemma charP_F₄₉ : CharP F₄₉ 7 := (Algebra.charP_iff (ZMod 7) F₄₉ 7).mp inferInstance

private lemma ringChar_F₄₉_ne_two : ringChar F₄₉ ≠ 2 := by
  have _ : CharP F₄₉ 7 := charP_F₄₉; rw [ringChar.eq F₄₉ 7]; decide

private noncomputable def linF₄₉ (u v : ZMod 7) : F₄₉ :=
  AdjoinRoot.of (Polynomial.X ^ 2 + 1 : (ZMod 7)[X]) u +
    AdjoinRoot.of (Polynomial.X ^ 2 + 1 : (ZMod 7)[X]) v * rootF₄₉

private lemma linF₄₉_ofNat (n : ℕ) [n.AtLeastTwo] :
    linF₄₉ (OfNat.ofNat n) 0 = OfNat.ofNat n := by
  dsimp [linF₄₉]; rw [map_zero, zero_mul, add_zero, map_ofNat]

private lemma linF₄₉_one : linF₄₉ 1 0 = 1 := by
  dsimp [linF₄₉]; rw [map_zero, zero_mul, add_zero, map_one]

private lemma linF₄₉_eq_iff {u₁ v₁ u₂ v₂ : ZMod 7} :
    linF₄₉ u₁ v₁ = linF₄₉ u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ :=
  AdjoinRoot.linear_rep_eq_iff
    (by simpa only [Polynomial.C_1] using Polynomial.monic_X_pow_add_C (1 : ZMod 7) two_ne_zero)
    (by simpa only [Polynomial.C_1] using
      Polynomial.natDegree_X_pow_add_C (n := 2) (r := (1 : ZMod 7)))

private lemma linF₄₉_sub (u₁ v₁ u₂ v₂ : ZMod 7) :
    linF₄₉ u₁ v₁ - linF₄₉ u₂ v₂ = linF₄₉ (u₁ - u₂) (v₁ - v₂) := by
  dsimp [linF₄₉]; rw [map_sub, map_sub]; ring

private lemma linF₄₉_add (u₁ v₁ u₂ v₂ : ZMod 7) :
    linF₄₉ u₁ v₁ + linF₄₉ u₂ v₂ = linF₄₉ (u₁ + u₂) (v₁ + v₂) := by
  dsimp [linF₄₉]; rw [map_add, map_add]; ring

private lemma linF₄₉_sq (u v : ZMod 7) :
    linF₄₉ u v ^ 2 = linF₄₉ (u ^ 2 - v ^ 2) (2 * u * v) := by
  dsimp [linF₄₉]; rw [map_sub, map_pow, map_pow, map_mul, map_mul, map_ofNat]
  linear_combination (AdjoinRoot.of (Polynomial.X ^ 2 + 1 : (ZMod 7)[X]) v ^ 2) * rootF₄₉_sq

private lemma isPrimeSquare_linF₄₉_iff {u v : ZMod 7} :
    IsPrimeSquare (linF₄₉ u v) ↔ v = 0 ∧ u ∈ ({0, 1, 2, 4} : Set (ZMod 7)) := by
  have _ : CharP F₄₉ 7 := charP_F₄₉
  have hbot : (⊥ : Subfield F₄₉) = (algebraMap (ZMod 7) F₄₉).fieldRange :=
    Subfield.bot_eq_of_zmod_algebra 7
  rw [isPrimeSquare_iff_exists_mem_bot]; constructor
  · rintro ⟨y, hybot, hy⟩; rw [hbot] at hybot; rcases hybot with ⟨z, rfl⟩
    have hlin : linF₄₉ (z ^ 2) 0 = linF₄₉ u v := by
      dsimp [linF₄₉]; change AdjoinRoot.of _ (z ^ 2) + AdjoinRoot.of _ 0 * rootF₄₉ = linF₄₉ u v
      rw [map_pow, map_zero, zero_mul, add_zero]; exact hy
    obtain ⟨hz, hv⟩ := linF₄₉_eq_iff.mp hlin
    exact ⟨hv.symm, (isSquare_zmod_seven_iff u).mp ⟨z, by rw [← hz, sq]⟩⟩
  · rintro ⟨rfl, hu⟩; obtain ⟨z, hz⟩ := (isSquare_zmod_seven_iff u).mpr hu
    refine ⟨algebraMap (ZMod 7) F₄₉ z, hbot ▸ ⟨z, rfl⟩, ?_⟩
    rw [← sq] at hz; dsimp [linF₄₉]
    change (AdjoinRoot.of _ z) ^ 2 = AdjoinRoot.of _ u + AdjoinRoot.of _ 0 * rootF₄₉
    rw [map_zero, zero_mul, add_zero, ← map_pow, ← hz]

private lemma P0F₄₉_eq : (rootF₄₉ + 4, 5 * rootF₄₉ + 2) = (linF₄₉ 4 1, linF₄₉ 2 5) := by
  ext <;> dsimp [linF₄₉] <;> simp only [map_ofNat, map_one] <;> ring

private lemma linF₄₉_sqDist (u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : ZMod 7) :
    sqDist (linF₄₉ u₁ v₁, linF₄₉ u₂ v₂) (linF₄₉ u₃ v₃, linF₄₉ u₄ v₄) =
      linF₄₉ (((u₁ - u₃) ^ 2 - (v₁ - v₃) ^ 2) + ((u₂ - u₄) ^ 2 - (v₂ - v₄) ^ 2))
        (2 * (u₁ - u₃) * (v₁ - v₃) + 2 * (u₂ - u₄) * (v₂ - v₄)) := by
  rw [sqDist_apply, linF₄₉_sub, linF₄₉_sub, linF₄₉_sq, linF₄₉_sq, linF₄₉_add]

private lemma linF₄₉_mem_circle_iff (u₁ v₁ u₂ v₂ : ZMod 7) :
    (linF₄₉ u₁ v₁, linF₄₉ u₂ v₂) ∈ circle (0, 0) (1 : F₄₉) ↔
      (u₁ ^ 2 - v₁ ^ 2) + (u₂ ^ 2 - v₂ ^ 2) = 1 ∧ 2 * u₁ * v₁ + 2 * u₂ * v₂ = 0 := by
  rw [mem_circle_zero_origin_iff, one_pow, linF₄₉_sq, linF₄₉_sq, linF₄₉_add, ← linF₄₉_one]
  exact linF₄₉_eq_iff

private lemma linF₄₉_hasRationalSqDist_iff (u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : ZMod 7) :
    HasRationalSqDist (linF₄₉ u₁ v₁, linF₄₉ u₂ v₂) (linF₄₉ u₃ v₃, linF₄₉ u₄ v₄) ↔
      2 * (u₁ - u₃) * (v₁ - v₃) + 2 * (u₂ - u₄) * (v₂ - v₄) = 0 ∧
        (((u₁ - u₃) ^ 2 - (v₁ - v₃) ^ 2) + ((u₂ - u₄) ^ 2 - (v₂ - v₄) ^ 2)) ∈
          ({0, 1, 2, 4} : Set (ZMod 7)) := by
  rw [hasRationalSqDist_def, linF₄₉_sqDist]; exact isPrimeSquare_linF₄₉_iff

private lemma linF₄₉_pair_eq_iff (u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : ZMod 7) :
    (linF₄₉ u₁ v₁, linF₄₉ u₂ v₂) = (linF₄₉ u₃ v₃, linF₄₉ u₄ v₄) ↔
      (u₁ = u₃ ∧ v₁ = v₃) ∧ (u₂ = u₄ ∧ v₂ = v₄) := by
  rw [Prod.mk.injEq, linF₄₉_eq_iff, linF₄₉_eq_iff]

/-- Over `F₄₉`, the point `(rootF₄₉ + 4, 5 * rootF₄₉ + 2)` lies on `circle (0, 0) (1 : F₄₉)`. -/
theorem mem_circle_F₄₉_example :
    (rootF₄₉ + 4, 5 * rootF₄₉ + 2) ∈ circle (0, 0) (1 : F₄₉) := by
  rw [P0F₄₉_eq, linF₄₉_mem_circle_iff]; decide

private lemma F₄₉_witnesses_mem_circle :
    (linF₄₉ 2 5, linF₄₉ 3 6) ∈ circle (0, 0) (1 : F₄₉) ∧
    (linF₄₉ 3 6, linF₄₉ 5 2) ∈ circle (0, 0) (1 : F₄₉) ∧
    (linF₄₉ 5 2, linF₄₉ 4 1) ∈ circle (0, 0) (1 : F₄₉) ∧
    (linF₄₉ 4 6, linF₄₉ 2 2) ∈ circle (0, 0) (1 : F₄₉) ∧
    (linF₄₉ 0 2, linF₄₉ 0 3) ∈ circle (0, 0) (1 : F₄₉) := by
  simp only [linF₄₉_mem_circle_iff]; decide

/-- Over `F₄₉`, `2` is a perfect distance with respect to `circle (0, 0) (1 : F₄₉)`. -/
theorem isPerfectDistance_F₄₉_two : IsPerfectDistance (0, 0) (1 : F₄₉) 2 := by
  have hw := F₄₉_witnesses_mem_circle; rw [isPerfectDistance_iff]
  refine ⟨(linF₄₉ 4 1, linF₄₉ 2 5), P0F₄₉_eq ▸ mem_circle_F₄₉_example,
    (linF₄₉ 2 5, linF₄₉ 3 6), hw.1, (linF₄₉ 3 6, linF₄₉ 5 2), hw.2.1,
    by rw [Ne, linF₄₉_pair_eq_iff]; decide, by rw [Ne, linF₄₉_pair_eq_iff]; decide,
    by rw [Ne, linF₄₉_pair_eq_iff]; decide, ?_, ?_, ?_, ?_⟩
  · rw [linF₄₉_sqDist, ← linF₄₉_ofNat 2, linF₄₉_eq_iff]; decide
  all_goals (rw [linF₄₉_hasRationalSqDist_iff]; decide)

/-- Over `F₄₉`, `4` is a perfect distance with respect to `circle (0, 0) (1 : F₄₉)`. -/
theorem isPerfectDistance_F₄₉_four : IsPerfectDistance (0, 0) (1 : F₄₉) 4 := by
  have hw := F₄₉_witnesses_mem_circle; rw [isPerfectDistance_iff]
  refine ⟨(linF₄₉ 4 1, linF₄₉ 2 5), P0F₄₉_eq ▸ mem_circle_F₄₉_example,
    (linF₄₉ 3 6, linF₄₉ 5 2), hw.2.1, (linF₄₉ 2 5, linF₄₉ 3 6), hw.1,
    by rw [Ne, linF₄₉_pair_eq_iff]; decide, by rw [Ne, linF₄₉_pair_eq_iff]; decide,
    by rw [Ne, linF₄₉_pair_eq_iff]; decide, ?_, ?_, ?_, ?_⟩
  · rw [linF₄₉_sqDist, ← linF₄₉_ofNat 4, linF₄₉_eq_iff]; decide
  all_goals (rw [linF₄₉_hasRationalSqDist_iff]; decide)

/-- Over `F₄₉`, `1` is not a perfect distance with respect to `circle (0, 0) (1 : F₄₉)`. -/
theorem not_isPerfectDistance_F₄₉_one : ¬ IsPerfectDistance (0, 0) (1 : F₄₉) 1 := by
  intro h; have hacp := hasAlgCircleProp_of_isPerfectDistance ringChar_F₄₉_ne_two one_ne_zero h
  rw [hasAlgCircleProp_def] at hacp
  have heq : (1 - (1 : F₄₉) / (4 * 1 ^ 2)) = linF₄₉ 6 0 := by
    have _ : CharP F₄₉ 7 := charP_F₄₉
    have h7 : (7 : F₄₉) = 0 := CharP.cast_eq_zero F₄₉ 7
    have h4 : (4 : F₄₉) ≠ 0 := four_ne_zero_of_ne_two ringChar_F₄₉_ne_two
    rw [linF₄₉_ofNat 6]; field_simp; linear_combination -3 * h7
  rw [heq, isPrimeSquare_linF₄₉_iff] at hacp; exact absurd hacp.2.2 (by decide)

private lemma eq_of_subset_of_ncard_le_F₄₉ {s t : Set (F₄₉ × F₄₉)} (hs : s.Finite)
    (ht : t.Finite) (hst : s ⊆ t) (hts : t.ncard ≤ s.ncard) : s = t := by
  apply hs.eq_of_subset_of_encard_le hst
  rw [← ht.cast_ncard_eq, ← hs.cast_ncard_eq]; exact Nat.cast_le.mpr hts

private lemma mem_pair_of_circle_sqDist_F₄₉ {P₀ A B Q : F₄₉ × F₄₉} {d : F₄₉}
    (hP₀ : P₀ ∈ circle (0, 0) (1 : F₄₉)) (hQ : Q ∈ circle (0, 0) (1 : F₄₉))
    (hd : sqDist P₀ Q = d) (hd4 : d ≠ 4 * 1 ^ 2)
    (hA : A ∈ circle (0, 0) (1 : F₄₉) ∧ sqDist P₀ A = d)
    (hB : B ∈ circle (0, 0) (1 : F₄₉) ∧ sqDist P₀ B = d) (hAB : A ≠ B) : Q = A ∨ Q = B := by
  have hbound :=
    circle_sqDist_eq_set_finite_and_ncard_le ringChar_F₄₉_ne_two (0, 0) one_ne_zero P₀ hP₀ d
  rw [ite_eq_right hd4] at hbound
  have hsub : {A, B} ⊆ {R ∈ circle (0, 0) (1 : F₄₉) | sqDist P₀ R = d} := by
    rintro R (rfl | rfl) <;> assumption
  have heq := eq_of_subset_of_ncard_le_F₄₉ (Set.Finite.insert _ (Set.finite_singleton _))
    hbound.1 hsub (by rw [Set.ncard_pair hAB]; exact hbound.2)
  have hmem : Q ∈ ({A, B} : Set (F₄₉ × F₄₉)) := by rw [heq]; exact ⟨hQ, hd⟩
  simpa using hmem

private lemma mem_F₄₉_six_points_of_hasRationalSqDist {Q : F₄₉ × F₄₉}
    (hQ : Q ∈ circle (0, 0) (1 : F₄₉))
    (hrat : HasRationalSqDist (linF₄₉ 4 1, linF₄₉ 2 5) Q) :
    Q ∈ ({(linF₄₉ 4 1, linF₄₉ 2 5), (linF₄₉ 2 5, linF₄₉ 3 6),
      (linF₄₉ 3 6, linF₄₉ 5 2), (linF₄₉ 5 2, linF₄₉ 4 1),
      (linF₄₉ 4 6, linF₄₉ 2 2), (linF₄₉ 0 2, linF₄₉ 0 3)} : Set (F₄₉ × F₄₉)) := by
  have _ : CharP F₄₉ 7 := charP_F₄₉
  have hP₀ : (linF₄₉ 4 1, linF₄₉ 2 5) ∈ circle (0, 0) (1 : F₄₉) :=
    P0F₄₉_eq ▸ mem_circle_F₄₉_example
  have hw := F₄₉_witnesses_mem_circle
  have hmem := ((hasRationalSqDist_def _ _).mp hrat).mem_bot
  rw [Subfield.bot_eq_of_zmod_algebra 7] at hmem; rcases hmem with ⟨d, hd⟩
  have hdsq : d ∈ ({0, 1, 2, 4} : Set (ZMod 7)) := by
    refine (isPrimeSquare_linF₄₉_iff (u := d) (v := 0)).mp ?_ |>.2
    have hd_eq : linF₄₉ d 0 = sqDist (linF₄₉ 4 1, linF₄₉ 2 5) Q := by
      dsimp [linF₄₉]; rw [map_zero, zero_mul, add_zero]; exact hd
    rw [hd_eq]; exact (hasRationalSqDist_def _ _).mp hrat
  have h7_ne : ∀ (a b : ℕ), a % 7 ≠ b % 7 → (a : F₄₉) ≠ (b : F₄₉) := fun a b hab h ↦ hab <| by
    have hmod : (a : ZMod 7) = (b : ZMod 7) :=
      (algebraMap (ZMod 7) F₄₉).injective (by simpa using h)
    simpa [ZMod.natCast_eq_natCast_iff'] using hmod
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdsq ⊢
  rcases hdsq with rfl | rfl | rfl | rfl
  · left
    exact ((sqDist_eq_zero_iff_of_mem_circle ringChar_F₄₉_ne_two one_ne_zero hP₀ hQ).mp
      (by simpa using hd.symm)).symm
  · have h1 := mem_pair_of_circle_sqDist_F₄₉ hP₀ hQ
      (by rw [← hd, AdjoinRoot.algebraMap_eq, map_one] : sqDist (linF₄₉ 4 1, linF₄₉ 2 5) Q = 1)
      (by simpa using h7_ne 1 4 (by decide))
      ⟨hw.2.2.2.1, by rw [linF₄₉_sqDist, ← linF₄₉_one, linF₄₉_eq_iff]; decide⟩
      ⟨hw.2.2.2.2, by rw [linF₄₉_sqDist, ← linF₄₉_one, linF₄₉_eq_iff]; decide⟩
      (by rw [Ne, linF₄₉_pair_eq_iff]; decide)
    rcases h1 with rfl | rfl <;> tauto
  · have h2 := mem_pair_of_circle_sqDist_F₄₉ hP₀ hQ
      (by rw [← hd, AdjoinRoot.algebraMap_eq, map_ofNat] : sqDist (linF₄₉ 4 1, linF₄₉ 2 5) Q = 2)
      (by simpa using h7_ne 2 4 (by decide))
      ⟨hw.1, by rw [linF₄₉_sqDist, ← linF₄₉_ofNat 2, linF₄₉_eq_iff]; decide⟩
      ⟨hw.2.2.1, by rw [linF₄₉_sqDist, ← linF₄₉_ofNat 2, linF₄₉_eq_iff]; decide⟩
      (by rw [Ne, linF₄₉_pair_eq_iff]; decide)
    rcases h2 with rfl | rfl <;> tauto
  · have hbound := circle_sqDist_eq_set_finite_and_ncard_le ringChar_F₄₉_ne_two (0, 0)
      one_ne_zero (linF₄₉ 4 1, linF₄₉ 2 5) hP₀ 4
    rw [ite_eq_left (by ring : (4 : F₄₉) = 4 * 1 ^ 2)] at hbound
    have hsub : {(linF₄₉ 3 6, linF₄₉ 5 2)} ⊆
        {R ∈ circle (0, 0) (1 : F₄₉) | sqDist (linF₄₉ 4 1, linF₄₉ 2 5) R = 4} := by
      rintro R rfl
      exact ⟨hw.2.1, by rw [linF₄₉_sqDist, ← linF₄₉_ofNat 4, linF₄₉_eq_iff]; decide⟩
    have heq := eq_of_subset_of_ncard_le_F₄₉ (Set.finite_singleton _) hbound.1 hsub
      (by simpa using hbound.2)
    have hmem4 : Q ∈ ({(linF₄₉ 3 6, linF₄₉ 5 2)} : Set (F₄₉ × F₄₉)) := by
      rw [heq]; exact ⟨hQ, by rw [← hd, AdjoinRoot.algebraMap_eq, map_ofNat]⟩
    rw [Set.mem_singleton_iff] at hmem4; tauto

private lemma F₄₉_subset_cases {T : Set (F₄₉ × F₄₉)}
    (hT : IsCircularPointSet (0, 0) (1 : F₄₉) T) (hP₀ : (linF₄₉ 4 1, linF₄₉ 2 5) ∈ T) :
    T ⊆ {(linF₄₉ 4 1, linF₄₉ 2 5), (linF₄₉ 2 5, linF₄₉ 3 6),
        (linF₄₉ 3 6, linF₄₉ 5 2), (linF₄₉ 5 2, linF₄₉ 4 1)} ∨
      T ⊆ {(linF₄₉ 4 1, linF₄₉ 2 5), (linF₄₉ 4 6, linF₄₉ 2 2)} ∨
      T ⊆ {(linF₄₉ 4 1, linF₄₉ 2 5), (linF₄₉ 0 2, linF₄₉ 0 3)} := by
  have hT6 : ∀ Q ∈ T, Q ∈ ({(linF₄₉ 4 1, linF₄₉ 2 5), (linF₄₉ 2 5, linF₄₉ 3 6),
      (linF₄₉ 3 6, linF₄₉ 5 2), (linF₄₉ 5 2, linF₄₉ 4 1),
      (linF₄₉ 4 6, linF₄₉ 2 2), (linF₄₉ 0 2, linF₄₉ 0 3)} : Set (F₄₉ × F₄₉)) :=
    fun Q hQT ↦ mem_F₄₉_six_points_of_hasRationalSqDist (hT.2 hQT) (hT.1 hP₀ hQT)
  by_cases hq1 : (linF₄₉ 4 6, linF₄₉ 2 2) ∈ T
  · right; left; intro Q hQT; have hbad := hT.1 hq1 hQT
    rcases hT6 Q hQT with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Set.mem_insert _ _
    all_goals try (rw [linF₄₉_hasRationalSqDist_iff] at hbad; exact absurd hbad (by decide))
    exact Set.mem_insert_of_mem _ rfl
  · by_cases hq2 : (linF₄₉ 0 2, linF₄₉ 0 3) ∈ T
    · right; right; intro Q hQT; have hbad := hT.1 hq2 hQT
      rcases hT6 Q hQT with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Set.mem_insert _ _
      all_goals try (rw [linF₄₉_hasRationalSqDist_iff] at hbad; exact absurd hbad (by decide))
      exact Set.mem_insert_of_mem _ rfl
    · left; intro Q hQT
      rcases hT6 Q hQT with h | h | h | h | h | h
      · rw [h]; exact Set.mem_insert _ _
      · rw [h]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · rw [h]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · rw [h]; exact Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
      · exact absurd (h ▸ hQT) hq1
      · exact absurd (h ▸ hQT) hq2

private lemma isEMaximal_F₄₉_S0 :
    IsEMaximalCircularPointSet (0, 0) (1 : F₄₉)
      {(linF₄₉ 4 1, linF₄₉ 2 5), (linF₄₉ 2 5, linF₄₉ 3 6),
        (linF₄₉ 3 6, linF₄₉ 5 2), (linF₄₉ 5 2, linF₄₉ 4 1)} := by
  have hw := F₄₉_witnesses_mem_circle
  have hcir : IsCircularPointSet (0, 0) (1 : F₄₉)
      {(linF₄₉ 4 1, linF₄₉ 2 5), (linF₄₉ 2 5, linF₄₉ 3 6),
        (linF₄₉ 3 6, linF₄₉ 5 2), (linF₄₉ 5 2, linF₄₉ 4 1)} := by
    rw [isCircularPointSet_def]; refine ⟨fun A hA B hB ↦ ?_, fun A hA ↦ ?_⟩
    · rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl <;>
        rw [linF₄₉_hasRationalSqDist_iff] <;> decide
    · rcases hA with rfl | rfl | rfl | rfl
      exacts [P0F₄₉_eq ▸ mem_circle_F₄₉_example, hw.1, hw.2.1, hw.2.2.1]
  rw [isEMaximalCircularPointSet_iff_forall_mem]; refine ⟨hcir, fun Q hQ hQall ↦ ?_⟩
  have hins := isCircularPointSet_insert_iff.mpr ⟨hQ, hcir, hQall⟩
  rcases F₄₉_subset_cases hins (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) with
    hsub | hsub | hsub
  · exact hsub (Set.mem_insert _ _)
  · exfalso
    have hm := hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, linF₄₉_pair_eq_iff] at hm
    revert hm; decide
  · exfalso
    have hm := hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, linF₄₉_pair_eq_iff] at hm
    revert hm; decide

private lemma F₄₉_S0_card :
    Cardinal.mk ({(linF₄₉ 4 1, linF₄₉ 2 5), (linF₄₉ 2 5, linF₄₉ 3 6),
      (linF₄₉ 3 6, linF₄₉ 5 2), (linF₄₉ 5 2, linF₄₉ 4 1)} : Set (F₄₉ × F₄₉)) = 4 := by
  rw [Cardinal.mk_insert (by
      intro h; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h | h <;> rw [linF₄₉_pair_eq_iff] at h <;> revert h <;> decide),
    Cardinal.mk_insert (by
      intro h; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h <;> rw [linF₄₉_pair_eq_iff] at h <;> revert h <;> decide),
    Cardinal.mk_insert (by
      intro h; rw [Set.mem_singleton_iff, linF₄₉_pair_eq_iff] at h; revert h; decide),
    Cardinal.mk_singleton]; norm_num

private lemma isEMaximal_F₄₉_pair {u₁ v₁ u₂ v₂ : ZMod 7}
    (hcir_Q : (linF₄₉ u₁ v₁, linF₄₉ u₂ v₂) ∈ circle (0, 0) (1 : F₄₉))
    (hrat_Q : HasRationalSqDist (linF₄₉ 4 1, linF₄₉ 2 5) (linF₄₉ u₁ v₁, linF₄₉ u₂ v₂))
    (hcases : (u₁ = 4 ∧ v₁ = 6 ∧ u₂ = 2 ∧ v₂ = 2) ∨ (u₁ = 0 ∧ v₁ = 2 ∧ u₂ = 0 ∧ v₂ = 3)) :
    IsEMaximalCircularPointSet (0, 0) (1 : F₄₉)
      {(linF₄₉ 4 1, linF₄₉ 2 5), (linF₄₉ u₁ v₁, linF₄₉ u₂ v₂)} := by
  have hcir : IsCircularPointSet (0, 0) (1 : F₄₉)
      {(linF₄₉ 4 1, linF₄₉ 2 5), (linF₄₉ u₁ v₁, linF₄₉ u₂ v₂)} := by
    rw [isCircularPointSet_def]; refine ⟨fun A hA B hB ↦ ?_, fun A hA ↦ ?_⟩
    · rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact hasRationalSqDist_self _
      · exact hrat_Q
      · exact (hasRationalSqDist_comm _ _).mp hrat_Q
      · exact hasRationalSqDist_self _
    · rcases hA with rfl | rfl
      · exact P0F₄₉_eq ▸ mem_circle_F₄₉_example
      · exact hcir_Q
  rw [isEMaximalCircularPointSet_iff_forall_mem]; refine ⟨hcir, fun Q hQ hQall ↦ ?_⟩
  have hins := isCircularPointSet_insert_iff.mpr ⟨hQ, hcir, hQall⟩
  rcases F₄₉_subset_cases hins (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) with
    hsub | hsub | hsub
  · exfalso; have hm := hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, linF₄₉_pair_eq_iff] at hm
    rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> revert hm <;> decide
  · rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact hsub (Set.mem_insert _ _)
    · exfalso; have hm := hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, linF₄₉_pair_eq_iff] at hm
      revert hm; decide
  · rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exfalso; have hm := hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, linF₄₉_pair_eq_iff] at hm
      revert hm; decide
    · exact hsub (Set.mem_insert _ _)

/-- Over `F₄₉`, there exist exactly three e-maximal circular point sets on `circle (0, 0) 1`
containing `(rootF₄₉ + 4, 5 * rootF₄₉ + 2)`, of respective cardinalities `4`, `2`, and `2`. -/
theorem exists_three_isEMaximalCircularPointSet_F₄₉ :
    ∃ S₁ S₂ S₃ : Set (F₄₉ × F₄₉),
      S₁ ≠ S₂ ∧ S₁ ≠ S₃ ∧ S₂ ≠ S₃ ∧
      (rootF₄₉ + 4, 5 * rootF₄₉ + 2) ∈ S₁ ∧
      (rootF₄₉ + 4, 5 * rootF₄₉ + 2) ∈ S₂ ∧
      (rootF₄₉ + 4, 5 * rootF₄₉ + 2) ∈ S₃ ∧
      IsEMaximalCircularPointSet (0, 0) (1 : F₄₉) S₁ ∧
      IsEMaximalCircularPointSet (0, 0) (1 : F₄₉) S₂ ∧
      IsEMaximalCircularPointSet (0, 0) (1 : F₄₉) S₃ ∧
      Cardinal.mk S₁ = 4 ∧ Cardinal.mk S₂ = 2 ∧ Cardinal.mk S₃ = 2 ∧
      (∀ S : Set (F₄₉ × F₄₉), (rootF₄₉ + 4, 5 * rootF₄₉ + 2) ∈ S →
        IsEMaximalCircularPointSet (0, 0) (1 : F₄₉) S → S = S₁ ∨ S = S₂ ∨ S = S₃) := by
  have hw := F₄₉_witnesses_mem_circle
  let P₀ := (linF₄₉ 4 1, linF₄₉ 2 5); let P₁ := (linF₄₉ 2 5, linF₄₉ 3 6)
  let P₂ := (linF₄₉ 3 6, linF₄₉ 5 2); let P₃ := (linF₄₉ 5 2, linF₄₉ 4 1)
  let Q₁ := (linF₄₉ 4 6, linF₄₉ 2 2); let Q₂ := (linF₄₉ 0 2, linF₄₉ 0 3)
  let S₁ : Set (F₄₉ × F₄₉) := {P₀, P₁, P₂, P₃}
  let S₂ : Set (F₄₉ × F₄₉) := {P₀, Q₁}
  let S₃ : Set (F₄₉ × F₄₉) := {P₀, Q₂}
  have hP0Q1 : P₀ ≠ Q₁ := by rw [Ne, linF₄₉_pair_eq_iff]; decide
  have hP0Q2 : P₀ ≠ Q₂ := by rw [Ne, linF₄₉_pair_eq_iff]; decide
  have hS₂ := isEMaximal_F₄₉_pair hw.2.2.2.1 (by rw [linF₄₉_hasRationalSqDist_iff]; decide)
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  have hS₃ := isEMaximal_F₄₉_pair hw.2.2.2.2 (by rw [linF₄₉_hasRationalSqDist_iff]; decide)
    (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  refine ⟨S₁, S₂, S₃, ?_, ?_, ?_,
    by dsimp [S₁, P₀]; rw [P0F₄₉_eq]; exact Set.mem_insert _ _,
    by dsimp [S₂, P₀]; rw [P0F₄₉_eq]; exact Set.mem_insert _ _,
    by dsimp [S₃, P₀]; rw [P0F₄₉_eq]; exact Set.mem_insert _ _,
    isEMaximal_F₄₉_S0, hS₂, hS₃, F₄₉_S0_card, ?_, ?_, ?_⟩
  · intro h; have hm : P₁ ∈ S₂ := by rw [← h]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    simp only [S₂, P₀, P₁, Q₁, Set.mem_insert_iff, Set.mem_singleton_iff,
      linF₄₉_pair_eq_iff] at hm; revert hm; decide
  · intro h; have hm : P₁ ∈ S₃ := by rw [← h]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    simp only [S₃, P₀, P₁, Q₂, Set.mem_insert_iff, Set.mem_singleton_iff,
      linF₄₉_pair_eq_iff] at hm; revert hm; decide
  · intro h; have hm : Q₁ ∈ S₃ := by rw [← h]; exact Set.mem_insert_of_mem _ rfl
    simp only [S₃, P₀, Q₁, Q₂, Set.mem_insert_iff, Set.mem_singleton_iff,
      linF₄₉_pair_eq_iff] at hm; revert hm; decide
  · rw [Cardinal.mk_insert (by simp [hP0Q1]), Cardinal.mk_singleton]; norm_num
  · rw [Cardinal.mk_insert (by simp [hP0Q2]), Cardinal.mk_singleton]; norm_num
  · intro S hP₀S hS; rw [P0F₄₉_eq] at hP₀S
    have hmax := (isEMaximalCircularPointSet_iff_maximal (0, 0) (1 : F₄₉) S).mp hS
    rcases F₄₉_subset_cases hS.1 hP₀S with hsub | hsub | hsub
    · exact Or.inl (Set.Subset.antisymm hsub (hmax.2 isEMaximal_F₄₉_S0.1 hsub))
    · exact Or.inr (Or.inl (Set.Subset.antisymm hsub (hmax.2 hS₂.1 hsub)))
    · exact Or.inr (Or.inr (Set.Subset.antisymm hsub (hmax.2 hS₃.1 hsub)))

/-- Over `F₄₉`, the four-point circular orbit containing `(rootF₄₉ + 4, 5 * rootF₄₉ + 2)` is
c-maximal on `circle (0, 0) (1 : F₄₉)`. -/
theorem isCMaximalCircularPointSet_F₄₉_example :
    IsCMaximalCircularPointSet (0, 0) (1 : F₄₉)
      {(rootF₄₉ + 4, 5 * rootF₄₉ + 2), (5 * rootF₄₉ + 2, 6 * rootF₄₉ + 3),
        (6 * rootF₄₉ + 3, 2 * rootF₄₉ + 5), (2 * rootF₄₉ + 5, rootF₄₉ + 4)} := by
  have heq1 : (5 * rootF₄₉ + 2, 6 * rootF₄₉ + 3) = (linF₄₉ 2 5, linF₄₉ 3 6) := by
    ext <;> dsimp [linF₄₉] <;> rw [map_ofNat, map_ofNat] <;> ring
  have heq2 : (6 * rootF₄₉ + 3, 2 * rootF₄₉ + 5) = (linF₄₉ 3 6, linF₄₉ 5 2) := by
    ext <;> dsimp [linF₄₉] <;> rw [map_ofNat, map_ofNat] <;> ring
  have heq3 : (2 * rootF₄₉ + 5, rootF₄₉ + 4) = (linF₄₉ 5 2, linF₄₉ 4 1) := by
    ext <;> dsimp [linF₄₉] <;> simp only [map_ofNat, map_one] <;> ring
  rw [P0F₄₉_eq, heq1, heq2, heq3, isCMaximalCircularPointSet_iff_isCircularPointSet]
  refine ⟨isEMaximal_F₄₉_S0, fun T hT ↦ ?_⟩
  by_cases hTne : T.Nonempty
  · rcases hTne with ⟨R, hRT⟩
    have hP₀ : (linF₄₉ 4 1, linF₄₉ 2 5) ∈ circle (0, 0) (1 : F₄₉) :=
      P0F₄₉_eq ▸ mem_circle_F₄₉_example
    obtain ⟨a, b, hab, hrot⟩ := exists_rotationAround_apply_eq one_ne_zero (hT.2 hRT) hP₀
    let T' := rotationAround (0, 0) a b hab '' T
    have hT'cir : IsCircularPointSet (0, 0) (1 : F₄₉) T' :=
      (isCircularPointSet_image_rotationAround (0, 0) hab 1 T).mpr hT
    have hmk : Cardinal.mk T = Cardinal.mk T' := (Cardinal.mk_congr (Equiv.Set.imageOfInjOn
      (rotationAround (0, 0) a b hab) T (rotationAround (0, 0) a b hab).injective.injOn).symm).symm
    rw [hmk, F₄₉_S0_card]
    rcases F₄₉_subset_cases hT'cir ⟨R, hRT, hrot⟩ with hsub | hsub | hsub
    · rw [← F₄₉_S0_card]; exact Cardinal.mk_le_mk_of_subset hsub
    · exact (Cardinal.mk_le_mk_of_subset hsub).trans
        (Cardinal.mk_insert_le.trans (by simp; norm_num))
    · exact (Cardinal.mk_le_mk_of_subset hsub).trans
        (Cardinal.mk_insert_le.trans (by simp; norm_num))
  · rw [Set.not_nonempty_iff_eq_empty] at hTne; subst hTne; simp

end F49Examples

end FieldPlane
