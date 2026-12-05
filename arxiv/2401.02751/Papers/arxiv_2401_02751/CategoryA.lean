module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tony J. Puthenpurakal, "A convenient
   category to study asymptotic primes and related questions", arXiv:2401.02751,
   https://arxiv.org/abs/2401.02751, DOI: https://doi.org/10.1016/j.jpaa.2025.108071. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02751.Defs
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Noetherian.Basic

import Mathlib.RingTheory.FiniteType

/-!
# Basic Structure and Closure Properties of `𝔄(ℛ)`

This module establishes foundational results on standard graded `A`-algebras `ℛ`, `gmod(ℛ)`,
`InCatA1`, and `InCatA`, together with Lemma 2.1 and Proposition 2.2 of Tony J. Puthenpurakal's
*A convenient category to study asymptotic primes and related questions* (`arXiv:2401.02751`).
All declarations are proved under standard Lean axioms.

## Main declarations

- `IsStandardGraded.isNoetherianRing`, `IsStandardGraded.grade_succ_eq_mul`,
  `IsStandardGraded.irrelevant_eq_span_grade_one`, `IsStandardGraded.gradeZeroRingEquiv`,
  `IsStandardGraded.moduleFinite_grade`: structural properties of standard graded algebras.
- `IsGradedEquiv.toGradedHom`, `IsGradedEquiv.symm`, `IsGradedEquiv.trans`,
  `IsGradedHom.id`, `IsGradedHom.zero`, `IsGradedHom.comp`, `IsGradedHom.neg`,
  `decompose_apply_of_isGradedHom`, `IsGradedEquiv.of_linearEquiv`: graded map/equivalence API.
- `IsHomogeneousSubmodule.{bot,ker,range,comap,map}`, `isGradedHom_*`,
  `isGradedMod_submoduleGrade`, `isGradedMod_quotientGrade`, `isGradedMod_prodGrade`:
  induced gradings on submodules, quotients, and direct products.
- `InGMod.moduleFinite_grade`, `InGMod.eventually_bot_neg`, `InGMod.inLModF`,
  `InGMod.of_submodule`, `InGMod.quotient`, `InGMod.of_shortExact`,
  `InGMod.inCatA1`, `InCatA1.inCatA`, `InCatA1.of_gradedEquiv`, `InCatA.of_gradedEquiv`.
- `inCatA_of_shortExact_gmod`: Lemma 2.1 (`\label{closed}`).
- `inCatA1_quotient_gmod`, `inCatA_quotient_gmod`: Proposition 2.2 (`\label{q-fg}`).

## Source correspondence

- `main.tex`:
  - Section 1 (`\label{cat}`, lines 146–158): `InGMod.inCatA1`, `InCatA1.inCatA`.
  - Section 2, Lemma 2.1 (`\label{closed}`, lines 175–212): `inCatA_of_shortExact_gmod`.
  - Section 2, Proposition 2.2 (`\label{q-fg}`, lines 214–281): `inCatA1_quotient_gmod`,
    `inCatA_quotient_gmod`.
-/

public section

namespace Papers.arxiv_2401_02751

open DirectSum Pointwise

universe u

section StandardGraded

/-- If `A` is Noetherian and `ℛ` is a standard graded `A`-algebra, then `R` is Noetherian. -/
theorem IsStandardGraded.isNoetherianRing {A : Type u} {R : Type u} [CommRing A] [CommRing R]
    [Algebra A R] [IsNoetherianRing A] (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [h : IsStandardGraded A ℛ] : IsNoetherianRing R := by
  classical
  have := h.finite_grade_one
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := ℛ 1)
  let s' : Finset R := s.image Subtype.val
  have hfin : Algebra.FiniteType A R := by
    refine ⟨⟨s', ?_⟩⟩
    rw [eq_top_iff, ← h.adjoin_grade_one, Algebra.adjoin_le_iff]
    intro x hx
    have hx' : (⟨x, hx⟩ : ℛ 1) ∈ Submodule.span A (s : Set (ℛ 1)) := hs ▸ Submodule.mem_top
    have hmem : ∀ w : ℛ 1, w ∈ Submodule.span A (s : Set (ℛ 1)) →
        (w : R) ∈ Algebra.adjoin A (s' : Set R) := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem z hz =>
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, hz, rfl⟩))
      | zero => exact zero_mem _
      | add u v _ _ hu hv => exact add_mem hu hv
      | smul a u _ hu => exact Subalgebra.smul_mem _ hu a
    exact hmem ⟨x, hx⟩ hx'
  exact Algebra.FiniteType.isNoetherianRing A R

/-- In a standard graded `A`-algebra `ℛ`, `ℛ (n + 1) = ℛ 1 * ℛ n` for every `n : ℕ`. -/
theorem IsStandardGraded.grade_succ_eq_mul {A : Type u} {R : Type u} [CommRing A] [CommRing R]
    [Algebra A R] (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] [h : IsStandardGraded A ℛ]
    (n : ℕ) : ℛ (n + 1) = ℛ 1 * ℛ n := by
  apply le_antisymm
  · suffices hgen : ∀ r ∈ Algebra.adjoin A (ℛ 1 : Set R),
        ∀ m : ℕ, (DirectSum.decompose ℛ r (m + 1) : R) ∈ ℛ 1 * ℛ m by
      intro x hx
      have hcomp := hgen x (h.adjoin_grade_one ▸ Algebra.mem_top) n
      rwa [DirectSum.decompose_of_mem_same ℛ hx] at hcomp
    intro r hr
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hr
    · intro x hx m
      by_cases hm : m = 0
      · subst hm
        rw [DirectSum.decompose_of_mem_same ℛ hx, ← mul_one x]
        exact Submodule.mul_mem_mul hx SetLike.GradedOne.one_mem
      · have h0 : (DirectSum.decompose ℛ x (m + 1) : R) = 0 :=
          DirectSum.decompose_of_mem_ne ℛ hx (by omega)
        exact h0.symm ▸ Submodule.zero_mem _
    · intro a m
      have ha0 : algebraMap A R a ∈ ℛ 0 := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ a SetLike.GradedOne.one_mem
      have h0 : (DirectSum.decompose ℛ (algebraMap A R a) (m + 1) : R) = 0 :=
        DirectSum.decompose_of_mem_ne ℛ ha0 (Nat.zero_ne_add_one m : (0 : ℕ) ≠ m + 1)
      exact h0.symm ▸ Submodule.zero_mem _
    · intro x y _ _ ihx ihy m
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
      exact Submodule.add_mem _ (ihx m) (ihy m)
    · intro x y _ _ ihx ihy m
      classical
      have hxy : x * y =
          ∑ i ∈ (DirectSum.decompose ℛ x).support,
            ∑ j ∈ (DirectSum.decompose ℛ y).support,
              (DirectSum.decompose ℛ x i : R) * (DirectSum.decompose ℛ y j : R) := by
        calc x * y
            = (∑ i ∈ (DirectSum.decompose ℛ x).support, (DirectSum.decompose ℛ x i : R)) *
                (∑ j ∈ (DirectSum.decompose ℛ y).support, (DirectSum.decompose ℛ y j : R)) := by
              rw [DirectSum.sum_support_decompose, DirectSum.sum_support_decompose]
          _ = ∑ i ∈ (DirectSum.decompose ℛ x).support,
                (DirectSum.decompose ℛ x i : R) *
                  ∑ j ∈ (DirectSum.decompose ℛ y).support, (DirectSum.decompose ℛ y j : R) :=
              Finset.sum_mul _ _ _
          _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      rw [hxy, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      have hmul : (DirectSum.decompose ℛ x i : R) * (DirectSum.decompose ℛ y j : R) ∈ ℛ (i + j) :=
        SetLike.GradedMul.mul_mem (SetLike.coe_mem _) (SetLike.coe_mem _)
      by_cases hij : i + j = m + 1
      · rw [DirectSum.decompose_of_mem_same ℛ (hij ▸ hmul)]
        rcases i with _ | k
        · simp only [Nat.zero_add] at hij; subst hij
          obtain ⟨a, ha⟩ := Algebra.mem_bot.mp
            (h.grade_zero_le _ (SetLike.coe_mem (DirectSum.decompose ℛ x 0)))
          rw [← ha, ← Algebra.smul_def]
          exact Submodule.smul_mem _ a (ihy m)
        · have hkj : k + j = m := by omega
          have hsub : (ℛ 1 * ℛ k) * ℛ j ≤ ℛ 1 * ℛ m := by
            rw [mul_assoc, ← hkj]
            refine Submodule.mul_le.mpr fun a ha b hb ↦ Submodule.mul_mem_mul ha ?_
            exact Submodule.mul_le.mpr (fun _ hu _ hv ↦ SetLike.GradedMul.mul_mem hu hv) hb
          exact hsub (Submodule.mul_mem_mul (ihx k) (SetLike.coe_mem _))
      · rw [DirectSum.decompose_of_mem_ne ℛ hmul hij]
        exact Submodule.zero_mem _
  · exact Submodule.mul_le.mpr fun _ hx _ hy ↦
      (Nat.add_comm 1 n) ▸ SetLike.GradedMul.mul_mem hx hy

/-- In a standard graded `A`-algebra `ℛ`, the irrelevant ideal `ℛ₊` is generated by `ℛ 1`. -/
theorem IsStandardGraded.irrelevant_eq_span_grade_one {A : Type u} {R : Type u} [CommRing A]
    [CommRing R] [Algebra A R] (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [h : IsStandardGraded A ℛ] :
    (HomogeneousIdeal.irrelevant ℛ).toIdeal = Ideal.span (ℛ 1 : Set R) := by
  apply le_antisymm
  · rw [HomogeneousIdeal.irrelevant_eq_span ℛ, Ideal.span_le]
    rintro x hx
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨i, hi, hxi⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    rw [IsStandardGraded.grade_succ_eq_mul ℛ n] at hxi
    have hle : ℛ 1 * ℛ n ≤ (Ideal.span (ℛ 1 : Set R)).restrictScalars A :=
      Submodule.mul_le.mpr fun u hu v _ ↦ by
        rw [mul_comm]; exact Ideal.mul_mem_left _ v (Ideal.subset_span hu)
    exact hle hxi
  · exact Ideal.span_le.mpr fun _ hx ↦ HomogeneousIdeal.mem_irrelevant_of_mem ℛ Nat.one_pos hx

/-- In a standard graded `A`-algebra `ℛ`, `algebraMap A R` induces `A ≃+* ℛ 0`. -/
noncomputable def IsStandardGraded.gradeZeroRingEquiv {A : Type u} {R : Type u} [CommRing A]
    [CommRing R] [Algebra A R] (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [h : IsStandardGraded A ℛ] : A ≃+* ℛ 0 := by
  let f : A →+* ℛ 0 :=
    { toFun := fun a ↦ ⟨algebraMap A R a, by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ a SetLike.GradedOne.one_mem⟩
      map_one' := Subtype.ext (map_one (algebraMap A R))
      map_mul' := fun a b ↦ Subtype.ext (map_mul (algebraMap A R) a b)
      map_zero' := Subtype.ext (map_zero (algebraMap A R))
      map_add' := fun a b ↦ Subtype.ext (map_add (algebraMap A R) a b) }
  refine RingEquiv.ofBijective f ⟨fun a b hab ↦
    h.injective_algebraMap (congrArg Subtype.val hab), ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨a, ha⟩ := Algebra.mem_bot.mp (h.grade_zero_le x hx)
  exact ⟨a, Subtype.ext ha⟩

/-- Every homogeneous component `ℛ n` of a standard graded `A`-algebra is finitely generated
over `A`. -/
theorem IsStandardGraded.moduleFinite_grade {A : Type u} {R : Type u} [CommRing A] [CommRing R]
    [Algebra A R] (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] [h : IsStandardGraded A ℛ] :
    ∀ n : ℕ, Module.Finite A (ℛ n)
  | 0 => by
    let one₀ : ℛ 0 := ⟨1, SetLike.GradedOne.one_mem⟩
    have htop : Submodule.span A ({one₀} : Set (ℛ 0)) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨x, hx⟩ _
      obtain ⟨a, ha⟩ := Algebra.mem_bot.mp (h.grade_zero_le x hx)
      have hEq : (⟨x, hx⟩ : ℛ 0) = a • one₀ := by
        ext
        change x = a • (1 : R)
        rw [Algebra.algebraMap_eq_smul_one] at ha
        exact ha.symm
      rw [hEq]
      exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton one₀))
    have : Module.Finite A (⊤ : Submodule A (ℛ 0)) :=
      Module.Finite.iff_fg.mpr ⟨{one₀}, by simpa using htop⟩
    exact Module.Finite.of_surjective (Submodule.topEquiv (R := A) (M := ℛ 0)).toLinearMap
      Submodule.topEquiv.surjective
  | n + 1 => by
    have := h.finite_grade_one
    have := IsStandardGraded.moduleFinite_grade ℛ n
    obtain ⟨s₁, hs₁⟩ := Module.Finite.fg_top (R := A) (M := ℛ 1)
    obtain ⟨sₙ, hsₙ⟩ := Module.Finite.fg_top (R := A) (M := ℛ n)
    classical
    let sProd : Finset (ℛ (n + 1)) :=
      (s₁ ×ˢ sₙ).image fun p ↦
        ⟨(p.1 : R) * (p.2 : R), (Nat.add_comm 1 n) ▸ SetLike.GradedMul.mul_mem p.1.2 p.2.2⟩
    have htop : Submodule.span A (sProd : Set (ℛ (n + 1))) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨x, hx⟩ _
      have hx' : x ∈ ℛ 1 * ℛ n := (IsStandardGraded.grade_succ_eq_mul ℛ n) ▸ hx
      suffices hmem : ∀ y, y ∈ ℛ 1 * ℛ n →
          ∃ hy : y ∈ ℛ (n + 1),
            (⟨y, hy⟩ : ℛ (n + 1)) ∈ Submodule.span A (sProd : Set (ℛ (n + 1))) by
        obtain ⟨hx_mem, hx_span⟩ := hmem x hx'
        exact hx_span
      intro y hy
      refine Submodule.mul_induction_on hy ?_ ?_
      · intro u hu v hv
        have hmem_uv : (u : R) * (v : R) ∈ ℛ (n + 1) :=
          (Nat.add_comm 1 n) ▸ SetLike.GradedMul.mul_mem hu hv
        refine ⟨hmem_uv, ?_⟩
        have hu' : (⟨u, hu⟩ : ℛ 1) ∈ Submodule.span A (s₁ : Set (ℛ 1)) := hs₁ ▸ Submodule.mem_top
        have hv' : (⟨v, hv⟩ : ℛ n) ∈ Submodule.span A (sₙ : Set (ℛ n)) := hsₙ ▸ Submodule.mem_top
        suffices hmul : ∀ u₀ : ℛ 1, u₀ ∈ Submodule.span A (s₁ : Set (ℛ 1)) →
            ∀ v₀ : ℛ n, v₀ ∈ Submodule.span A (sₙ : Set (ℛ n)) →
            (⟨(u₀ : R) * (v₀ : R), (Nat.add_comm 1 n) ▸ SetLike.GradedMul.mul_mem u₀.2 v₀.2⟩ :
              ℛ (n + 1)) ∈ Submodule.span A (sProd : Set (ℛ (n + 1))) from
          hmul ⟨u, hu⟩ hu' ⟨v, hv⟩ hv'
        intro u₀ hu₀ v₀ hv₀
        induction hu₀ using Submodule.span_induction generalizing v₀ with
        | mem u₁ hu₁ =>
          induction hv₀ using Submodule.span_induction with
          | mem v₁ hv₁ =>
            refine Submodule.subset_span ?_
            rw [Finset.coe_image]
            exact ⟨(u₁, v₁), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hu₁, hv₁⟩), rfl⟩
          | zero =>
            convert Submodule.zero_mem (Submodule.span A (sProd : Set (ℛ (n + 1)))) using 1
            ext; simp
          | add v₁ v₂ _ _ ih1 ih2 =>
            convert Submodule.add_mem _ ih1 ih2 using 1
            ext; simp [mul_add]
          | smul a v₁ _ ih1 =>
            convert Submodule.smul_mem _ a ih1 using 1
            ext; simp
        | zero =>
          convert Submodule.zero_mem (Submodule.span A (sProd : Set (ℛ (n + 1)))) using 1
          ext; simp
        | add u₁ u₂ _ _ ih1 ih2 =>
          convert Submodule.add_mem _ (ih1 v₀ hv₀) (ih2 v₀ hv₀) using 1
          ext; simp [add_mul]
        | smul a u₁ _ ih1 =>
          convert Submodule.smul_mem _ a (ih1 v₀ hv₀) using 1
          ext; simp
      · rintro x₁ x₂ ⟨hx₁, ih1⟩ ⟨hx₂, ih2⟩
        refine ⟨Submodule.add_mem _ hx₁ hx₂, ?_⟩
        convert Submodule.add_mem _ ih1 ih2 using 1
    have : Module.Finite A (⊤ : Submodule A (ℛ (n + 1))) :=
      Module.Finite.iff_fg.mpr ⟨sProd, htop⟩
    exact Module.Finite.of_surjective (Submodule.topEquiv (R := A) (M := ℛ (n + 1))).toLinearMap
      Submodule.topEquiv.surjective

end StandardGraded

section GradedModules

/-- View an `IsGradedEquiv` as an `IsGradedHom`. -/
theorem IsGradedEquiv.toGradedHom {A R X Y : Type u} [CommRing A] [CommRing R]
    [AddCommGroup X] [Module R X] [Module A X]
    [AddCommGroup Y] [Module R Y] [Module A Y]
    {𝒳 : ℤ → Submodule A X} {𝒴 : ℤ → Submodule A Y} {e : X ≃ₗ[R] Y}
    (he : IsGradedEquiv 𝒳 𝒴 e) : IsGradedHom 𝒳 𝒴 e.toLinearMap :=
  (isGradedHom_iff _ _ _).mpr fun n x hx ↦ ((isGradedEquiv_iff _ _ _).mp he n x).mp hx

/-- Symmetry of `IsGradedEquiv`. -/
theorem IsGradedEquiv.symm {A R X Y : Type u} [CommRing A] [CommRing R]
    [AddCommGroup X] [Module R X] [Module A X]
    [AddCommGroup Y] [Module R Y] [Module A Y]
    {𝒳 : ℤ → Submodule A X} {𝒴 : ℤ → Submodule A Y} {e : X ≃ₗ[R] Y}
    (he : IsGradedEquiv 𝒳 𝒴 e) : IsGradedEquiv 𝒴 𝒳 e.symm :=
  (isGradedEquiv_iff _ _ _).mpr fun n y ↦ by
    rw [isGradedEquiv_iff] at he
    rw [he n (e.symm y), LinearEquiv.apply_symm_apply]

/-- Transitivity of `IsGradedEquiv`. -/
theorem IsGradedEquiv.trans {A R X Y Z : Type u} [CommRing A] [CommRing R]
    [AddCommGroup X] [Module R X] [Module A X]
    [AddCommGroup Y] [Module R Y] [Module A Y]
    [AddCommGroup Z] [Module R Z] [Module A Z]
    {𝒳 : ℤ → Submodule A X} {𝒴 : ℤ → Submodule A Y} {𝒵 : ℤ → Submodule A Z}
    {e₁ : X ≃ₗ[R] Y} {e₂ : Y ≃ₗ[R] Z}
    (he₁ : IsGradedEquiv 𝒳 𝒴 e₁) (he₂ : IsGradedEquiv 𝒴 𝒵 e₂) :
    IsGradedEquiv 𝒳 𝒵 (e₁.trans e₂) :=
  (isGradedEquiv_iff _ _ _).mpr fun n x ↦
    ((isGradedEquiv_iff _ _ _).mp he₁ n x).trans ((isGradedEquiv_iff _ _ _).mp he₂ n (e₁ x))

/-- The identity linear map is graded. -/
theorem IsGradedHom.id {A R X : Type u} [CommRing A] [CommRing R]
    [AddCommGroup X] [Module R X] [Module A X]
    (𝒳 : ℤ → Submodule A X) : IsGradedHom 𝒳 𝒳 (LinearMap.id : X →ₗ[R] X) :=
  (isGradedHom_iff _ _ _).mpr fun _ _ hx ↦ hx

/-- The zero linear map is graded. -/
theorem IsGradedHom.zero {A R X Y : Type u} [CommRing A] [CommRing R]
    [AddCommGroup X] [Module R X] [Module A X]
    [AddCommGroup Y] [Module R Y] [Module A Y]
    (𝒳 : ℤ → Submodule A X) (𝒴 : ℤ → Submodule A Y) :
    IsGradedHom 𝒳 𝒴 (0 : X →ₗ[R] Y) :=
  (isGradedHom_iff _ _ _).mpr fun _ _ _ ↦ Submodule.zero_mem _

/-- Composition of graded linear maps is graded. -/
theorem IsGradedHom.comp {A R X Y Z : Type u} [CommRing A] [CommRing R]
    [AddCommGroup X] [Module R X] [Module A X]
    [AddCommGroup Y] [Module R Y] [Module A Y]
    [AddCommGroup Z] [Module R Z] [Module A Z]
    {𝒳 : ℤ → Submodule A X} {𝒴 : ℤ → Submodule A Y} {𝒵 : ℤ → Submodule A Z}
    {g : Y →ₗ[R] Z} {f : X →ₗ[R] Y}
    (hg : IsGradedHom 𝒴 𝒵 g) (hf : IsGradedHom 𝒳 𝒴 f) :
    IsGradedHom 𝒳 𝒵 (g ∘ₗ f) :=
  (isGradedHom_iff _ _ _).mpr fun n x hx ↦
    (isGradedHom_iff _ _ _).mp hg n (f x) ((isGradedHom_iff _ _ _).mp hf n x hx)

/-- Negation of a graded linear map is graded. -/
theorem IsGradedHom.neg {A R X Y : Type u} [CommRing A] [CommRing R]
    [AddCommGroup X] [Module R X] [Module A X]
    [AddCommGroup Y] [Module R Y] [Module A Y]
    {𝒳 : ℤ → Submodule A X} {𝒴 : ℤ → Submodule A Y} {f : X →ₗ[R] Y}
    (hf : IsGradedHom 𝒳 𝒴 f) : IsGradedHom 𝒳 𝒴 (-f) :=
  (isGradedHom_iff _ _ _).mpr fun n x hx ↦
    Submodule.neg_mem _ ((isGradedHom_iff _ _ _).mp hf n x hx)

/-- A graded linear map commutes with projection onto each homogeneous component. -/
theorem decompose_apply_of_isGradedHom {A R X Y : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    {𝒳 : ℤ → Submodule A X} {𝒴 : ℤ → Submodule A Y}
    [hX : IsGradedMod ℛ 𝒳] [hY : IsGradedMod ℛ 𝒴]
    {f : X →ₗ[R] Y} (hf : IsGradedHom 𝒳 𝒴 f) (x : X) (n : ℤ) :
    let _ := hX.decomposition
    let _ := hY.decomposition
    (DirectSum.decompose 𝒴 (f x) n : Y) = f (DirectSum.decompose 𝒳 x n : X) := by
  let _ := hX.decomposition
  let _ := hY.decomposition
  classical
  have hf' := (isGradedHom_iff _ _ _).mp hf
  have hxsum : (DirectSum.decompose 𝒴 (f x) n : Y) =
      ((∑ m ∈ (DirectSum.decompose 𝒳 x).support,
        DirectSum.decompose 𝒴 (f (DirectSum.decompose 𝒳 x m : X)) n : 𝒴 n) : Y) := by
    congr 1
    calc DirectSum.decompose 𝒴 (f x) n
        = DirectSum.decompose 𝒴
            (f (∑ m ∈ (DirectSum.decompose 𝒳 x).support, (DirectSum.decompose 𝒳 x m : X))) n := by
          rw [DirectSum.sum_support_decompose 𝒳 x]
      _ = _ := by rw [map_sum, DirectSum.decompose_sum, DFinsupp.finsetSum_apply]
  dsimp only
  rw [hxsum, Submodule.coe_sum]
  rw [Finset.sum_eq_single n]
  · exact DirectSum.decompose_of_mem_same 𝒴 (hf' n _ (SetLike.coe_mem _))
  · intro m _ hmn
    exact DirectSum.decompose_of_mem_ne 𝒴 (hf' m _ (SetLike.coe_mem _)) hmn
  · intro hn
    have h0 : (DirectSum.decompose 𝒳 x n : X) = 0 := by
      rw [DFinsupp.notMem_support_iff.mp hn, Submodule.coe_zero]
    rw [h0, map_zero, DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero]

/-- Any graded `R`-linear isomorphism between `ℤ`-graded modules is a graded equivalence. -/
theorem IsGradedEquiv.of_linearEquiv {A R X Y : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    {𝒳 : ℤ → Submodule A X} {𝒴 : ℤ → Submodule A Y}
    [hX : IsGradedMod ℛ 𝒳] [hY : IsGradedMod ℛ 𝒴]
    (e : X ≃ₗ[R] Y) (he : IsGradedHom 𝒳 𝒴 e.toLinearMap) :
    IsGradedEquiv 𝒳 𝒴 e := by
  let _ := hX.decomposition
  let _ := hY.decomposition
  rw [isGradedEquiv_iff]
  have he' := (isGradedHom_iff _ _ _).mp he
  intro n x
  refine ⟨fun hx ↦ he' n x hx, fun hex ↦ ?_⟩
  classical
  have hcomp : ∀ m ≠ n, (DirectSum.decompose 𝒳 x m : X) = 0 := by
    intro m hmn
    apply e.injective
    calc e (DirectSum.decompose 𝒳 x m : X)
        = (DirectSum.decompose 𝒴 (e x) m : Y) :=
          (decompose_apply_of_isGradedHom he x m).symm
      _ = 0 := DirectSum.decompose_of_mem_ne 𝒴 hex hmn.symm
      _ = e 0 := (map_zero e).symm
  have hsum : (∑ m ∈ (DirectSum.decompose 𝒳 x).support, (DirectSum.decompose 𝒳 x m : X)) =
      (DirectSum.decompose 𝒳 x n : X) := by
    by_cases hn : n ∈ (DirectSum.decompose 𝒳 x).support
    · exact Finset.sum_eq_single n (fun m _ hmn ↦ hcomp m hmn) (fun h ↦ (h hn).elim)
    · rw [Finset.sum_eq_zero (fun m hm ↦ by
        by_cases hmn : m = n
        · exact (hn (hmn ▸ hm)).elim
        · exact hcomp m hmn)]
      rw [DFinsupp.notMem_support_iff.mp hn, Submodule.coe_zero]
  rw [← DirectSum.sum_support_decompose 𝒳 x, hsum]
  exact SetLike.coe_mem _

/-- The zero submodule `⊥` is homogeneous. -/
theorem IsHomogeneousSubmodule.bot {A R X : Type u} [CommRing A] [CommRing R]
    [AddCommGroup X] [Module R X] [Module A X]
    (𝒳 : ℤ → Submodule A X) [DirectSum.Decomposition 𝒳] :
    IsHomogeneousSubmodule 𝒳 (⊥ : Submodule R X) := by
  rw [isHomogeneousSubmodule_iff]
  rintro x hx n; rw [Submodule.mem_bot] at hx; subst hx; simp

/-- The kernel of a graded linear map is homogeneous. -/
theorem IsHomogeneousSubmodule.ker {A R X Y : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    {𝒳 : ℤ → Submodule A X} {𝒴 : ℤ → Submodule A Y}
    [hX : IsGradedMod ℛ 𝒳] [hY : IsGradedMod ℛ 𝒴]
    {f : X →ₗ[R] Y} (hf : IsGradedHom 𝒳 𝒴 f) :
    let _ := hX.decomposition
    IsHomogeneousSubmodule 𝒳 (LinearMap.ker f) := by
  let _ := hX.decomposition
  let _ := hY.decomposition
  rw [isHomogeneousSubmodule_iff]
  intro x hx n
  rw [LinearMap.mem_ker, ← decompose_apply_of_isGradedHom hf x n, LinearMap.mem_ker.mp hx]
  simp

/-- The range of a graded linear map is homogeneous. -/
theorem IsHomogeneousSubmodule.range {A R X Y : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    {𝒳 : ℤ → Submodule A X} {𝒴 : ℤ → Submodule A Y}
    [hX : IsGradedMod ℛ 𝒳] [hY : IsGradedMod ℛ 𝒴]
    {f : X →ₗ[R] Y} (hf : IsGradedHom 𝒳 𝒴 f) :
    let _ := hY.decomposition
    IsHomogeneousSubmodule 𝒴 (LinearMap.range f) := by
  let _ := hX.decomposition
  let _ := hY.decomposition
  rw [isHomogeneousSubmodule_iff]
  rintro _ ⟨x, rfl⟩ n
  rw [decompose_apply_of_isGradedHom hf x n]
  exact ⟨_, rfl⟩

/-- The preimage of a homogeneous submodule under a graded linear map is homogeneous. -/
theorem IsHomogeneousSubmodule.comap {A R X Y : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    {𝒳 : ℤ → Submodule A X} {𝒴 : ℤ → Submodule A Y}
    [hX : IsGradedMod ℛ 𝒳] [hY : IsGradedMod ℛ 𝒴]
    {f : X →ₗ[R] Y} (hf : IsGradedHom 𝒳 𝒴 f)
    {K : Submodule R Y} (hK : let _ := hY.decomposition; IsHomogeneousSubmodule 𝒴 K) :
    let _ := hX.decomposition
    IsHomogeneousSubmodule 𝒳 (K.comap f) := by
  let _ := hX.decomposition
  let _ := hY.decomposition
  rw [isHomogeneousSubmodule_iff] at hK ⊢
  intro x hx n
  rw [Submodule.mem_comap, ← decompose_apply_of_isGradedHom hf x n]
  exact hK (f x) hx n

/-- The image of a homogeneous submodule under a graded linear map is homogeneous. -/
theorem IsHomogeneousSubmodule.map {A R X Y : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    {𝒳 : ℤ → Submodule A X} {𝒴 : ℤ → Submodule A Y}
    [hX : IsGradedMod ℛ 𝒳] [hY : IsGradedMod ℛ 𝒴]
    {f : X →ₗ[R] Y} (hf : IsGradedHom 𝒳 𝒴 f)
    {K : Submodule R X} (hK : let _ := hX.decomposition; IsHomogeneousSubmodule 𝒳 K) :
    let _ := hY.decomposition
    IsHomogeneousSubmodule 𝒴 (K.map f) := by
  let _ := hX.decomposition
  let _ := hY.decomposition
  rw [isHomogeneousSubmodule_iff] at hK ⊢
  rintro _ ⟨x, hx, rfl⟩ n
  rw [decompose_apply_of_isGradedHom hf x n]
  exact ⟨_, hK x hx n, rfl⟩

/-- Submodule inclusion is a graded linear map. -/
theorem isGradedHom_subtype {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) (K : Submodule R X) :
    IsGradedHom (submoduleGrade 𝒳 K) 𝒳 K.subtype :=
  (isGradedHom_iff _ _ _).mpr fun _ _ hx ↦ mem_submoduleGrade.mp hx

/-- Quotient projection is a graded linear map. -/
theorem isGradedHom_mkQ {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) (K : Submodule R X) :
    IsGradedHom 𝒳 (quotientGrade 𝒳 K) K.mkQ :=
  (isGradedHom_iff _ _ _).mpr fun _ x hx ↦ mem_quotientGrade.mpr ⟨x, hx, rfl⟩

/-- Left inclusion into a direct product is graded. -/
theorem isGradedHom_inl {A R X Y : Type u} [CommRing A] [CommRing R]
    [AddCommGroup X] [Module R X] [Module A X]
    [AddCommGroup Y] [Module R Y] [Module A Y]
    (𝒳 : ℤ → Submodule A X) (𝒴 : ℤ → Submodule A Y) :
    IsGradedHom 𝒳 (prodGrade 𝒳 𝒴) (LinearMap.inl R X Y) :=
  (isGradedHom_iff _ _ _).mpr fun _ _ hx ↦ mem_prodGrade.mpr ⟨hx, Submodule.zero_mem _⟩

/-- Right inclusion into a direct product is graded. -/
theorem isGradedHom_inr {A R X Y : Type u} [CommRing A] [CommRing R]
    [AddCommGroup X] [Module R X] [Module A X]
    [AddCommGroup Y] [Module R Y] [Module A Y]
    (𝒳 : ℤ → Submodule A X) (𝒴 : ℤ → Submodule A Y) :
    IsGradedHom 𝒴 (prodGrade 𝒳 𝒴) (LinearMap.inr R X Y) :=
  (isGradedHom_iff _ _ _).mpr fun _ _ hy ↦ mem_prodGrade.mpr ⟨Submodule.zero_mem _, hy⟩

/-- First projection from a direct product is graded. -/
theorem isGradedHom_fst {A R X Y : Type u} [CommRing A] [CommRing R]
    [AddCommGroup X] [Module R X] [Module A X]
    [AddCommGroup Y] [Module R Y] [Module A Y]
    (𝒳 : ℤ → Submodule A X) (𝒴 : ℤ → Submodule A Y) :
    IsGradedHom (prodGrade 𝒳 𝒴) 𝒳 (LinearMap.fst R X Y) :=
  (isGradedHom_iff _ _ _).mpr fun _ _ hxy ↦ (mem_prodGrade.mp hxy).1

/-- Second projection from a direct product is graded. -/
theorem isGradedHom_snd {A R X Y : Type u} [CommRing A] [CommRing R]
    [AddCommGroup X] [Module R X] [Module A X]
    [AddCommGroup Y] [Module R Y] [Module A Y]
    (𝒳 : ℤ → Submodule A X) (𝒴 : ℤ → Submodule A Y) :
    IsGradedHom (prodGrade 𝒳 𝒴) 𝒴 (LinearMap.snd R X Y) :=
  (isGradedHom_iff _ _ _).mpr fun _ _ hxy ↦ (mem_prodGrade.mp hxy).2

/-- Product pairing of two graded linear maps is graded. -/
theorem isGradedHom_prod {A R X Y Z : Type u} [CommRing A] [CommRing R]
    [AddCommGroup X] [Module R X] [Module A X]
    [AddCommGroup Y] [Module R Y] [Module A Y]
    [AddCommGroup Z] [Module R Z] [Module A Z]
    {𝒳 : ℤ → Submodule A X} {𝒴 : ℤ → Submodule A Y} {𝒵 : ℤ → Submodule A Z}
    {f : X →ₗ[R] Y} {g : X →ₗ[R] Z}
    (hf : IsGradedHom 𝒳 𝒴 f) (hg : IsGradedHom 𝒳 𝒵 g) :
    IsGradedHom 𝒳 (prodGrade 𝒴 𝒵) (f.prod g) :=
  (isGradedHom_iff _ _ _).mpr fun n x hx ↦
    mem_prodGrade.mpr ⟨(isGradedHom_iff _ _ _).mp hf n x hx, (isGradedHom_iff _ _ _).mp hg n x hx⟩

/-- Lifting a graded linear map to a quotient is graded. -/
theorem isGradedHom_liftQ {A R X Y : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module R Y] [Module A Y]
    {𝒳 : ℤ → Submodule A X} {𝒴 : ℤ → Submodule A Y}
    {K : Submodule R X} {f : X →ₗ[R] Y} (hK : K ≤ LinearMap.ker f)
    (hf : IsGradedHom 𝒳 𝒴 f) :
    IsGradedHom (quotientGrade 𝒳 K) 𝒴 (K.liftQ f hK) := by
  rw [isGradedHom_iff]
  rintro n q hq
  rcases mem_quotientGrade.mp hq with ⟨x, hx, rfl⟩
  exact (isGradedHom_iff _ _ _).mp hf n x hx

/-- A homogeneous submodule `K ≤ X` inherits a `ℤ`-graded `R`-module structure. -/
theorem isGradedMod_submoduleGrade {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} [hX : IsGradedMod ℛ 𝒳]
    {K : Submodule R X} (hK : let _ := hX.decomposition; IsHomogeneousSubmodule 𝒳 K) :
    IsGradedMod ℛ (submoduleGrade 𝒳 K) where
  isInternal := by
    let _ := hX.decomposition
    have hK' := (isHomogeneousSubmodule_iff _ _).mp hK
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · rw [iSupIndep_def]
      intro n
      rw [disjoint_iff]
      ext ⟨x, hxK⟩
      simp only [Submodule.mem_inf, Submodule.mem_bot]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h0 ↦ ?_⟩
      · have hdisj := disjoint_iff.mp ((iSupIndep_def.mp hX.isInternal.submodule_iSupIndep) n)
        have hx2 : x ∈ ⨆ m ≠ n, 𝒳 m := by
          have hmap := Submodule.mem_map_of_mem (f := K.subtype.restrictScalars A) h2
          rw [Submodule.map_iSup] at hmap
          simp_rw [Submodule.map_iSup] at hmap
          have hle : (⨆ m, ⨆ (_ : m ≠ n),
              Submodule.map (K.subtype.restrictScalars A) (submoduleGrade 𝒳 K m)) ≤
              ⨆ m ≠ n, 𝒳 m :=
            iSup₂_le fun m hmn ↦ by
              rw [submoduleGrade_def]
              exact le_trans
                (Submodule.map_comap_le (f := K.subtype.restrictScalars A) (q := 𝒳 m))
                (le_trans (le_iSup (fun _ : m ≠ n ↦ 𝒳 m) hmn)
                  (le_iSup (fun m ↦ ⨆ (_ : m ≠ n), 𝒳 m) m))
          exact hle hmap
        exact Subtype.ext ((Submodule.mem_bot A).mp (hdisj.le ⟨mem_submoduleGrade.mp h1, hx2⟩))
      · rw [h0]; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · rw [eq_top_iff]
      rintro ⟨x, hxK⟩ _
      classical
      have hsum : (∑ n ∈ (DirectSum.decompose 𝒳 x).support,
          (⟨(DirectSum.decompose 𝒳 x n : X), hK' x hxK n⟩ : K)) = ⟨x, hxK⟩ := by
        ext; simp [DirectSum.sum_support_decompose]
      rw [← hsum]
      exact Submodule.sum_mem _ fun n _ ↦ Submodule.mem_iSup_of_mem n
        (mem_submoduleGrade.mpr (SetLike.coe_mem _))
  graded_smul :=
    { smul_mem := fun _ _ r x hr hx ↦ mem_submoduleGrade.mpr
        (@SetLike.GradedSMul.smul_mem ℕ ℤ _ R _ X _ _ _ _ ℛ 𝒳 hX.graded_smul _ _ r (x : X)
          hr (mem_submoduleGrade.mp hx)) }

/-- A quotient `X ⧸ K` by a homogeneous submodule `K ≤ X` inherits a `ℤ`-graded `R`-module
structure. -/
theorem isGradedMod_quotientGrade {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} [hX : IsGradedMod ℛ 𝒳]
    {K : Submodule R X} (hK : let _ := hX.decomposition; IsHomogeneousSubmodule 𝒳 K) :
    IsGradedMod ℛ (quotientGrade 𝒳 K) where
  isInternal := by
    let _ := hX.decomposition
    have hK' := (isHomogeneousSubmodule_iff _ _).mp hK
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · rw [iSupIndep_def]
      intro n
      rw [disjoint_iff]
      ext q
      simp only [Submodule.mem_inf, Submodule.mem_bot]
      refine ⟨fun ⟨hq1, hq2⟩ ↦ ?_, fun h0 ↦ ?_⟩
      · rcases mem_quotientGrade.mp hq1 with ⟨x, hxn, rfl⟩
        have hsup : ⨆ m ≠ n, quotientGrade 𝒳 K m =
            (⨆ m ≠ n, 𝒳 m).map (K.mkQ.restrictScalars A) := by
          simp only [quotientGrade_def, Submodule.map_iSup]
        rw [hsup] at hq2
        rcases hq2 with ⟨y, hy, hyq⟩
        have hcomp : (DirectSum.decompose 𝒳 (x - y) n : X) ∈ K :=
          hK' (x - y) ((Submodule.Quotient.eq (p := K)).mp hyq.symm) n
        let projN : X →ₗ[A] 𝒳 n :=
          (DFinsupp.lapply n).comp (DirectSum.decomposeLinearEquiv 𝒳).toLinearMap
        have hker_le : (⨆ m ≠ n, 𝒳 m) ≤ LinearMap.ker projN :=
          iSup₂_le fun m hmn z hzm ↦
            LinearMap.mem_ker.mpr (Subtype.ext (DirectSum.decompose_of_mem_ne 𝒳 hzm hmn))
        have hyn0 : (DirectSum.decompose 𝒳 y n : X) = 0 :=
          congrArg Subtype.val (LinearMap.mem_ker.mp (hker_le hy))
        rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
          DirectSum.decompose_of_mem_same 𝒳 hxn, hyn0, sub_zero] at hcomp
        exact (Submodule.Quotient.mk_eq_zero K).mpr hcomp
      · subst h0; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · rw [eq_top_iff]
      rintro q _
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective K q
      have hx : x ∈ ⨆ n, 𝒳 n := hX.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
      have hmap := Submodule.mem_map_of_mem (f := K.mkQ.restrictScalars A) hx
      rw [Submodule.map_iSup] at hmap
      have hsup : (⨆ n, Submodule.map (K.mkQ.restrictScalars A) (𝒳 n)) =
          ⨆ n, quotientGrade 𝒳 K n := by
        congr 1; funext n; exact (quotientGrade_def 𝒳 K n).symm
      rwa [← hsup]
  graded_smul :=
    { smul_mem := fun _ _ r _ hr hq ↦ by
        rcases mem_quotientGrade.mp hq with ⟨x, hx, rfl⟩
        exact mem_quotientGrade.mpr ⟨r • x,
          @SetLike.GradedSMul.smul_mem ℕ ℤ _ R _ X _ _ _ _ ℛ 𝒳 hX.graded_smul _ _ _ _ hr hx,
          rfl⟩ }

/-- The direct product `X × Y` of two `ℤ`-graded `R`-modules is `ℤ`-graded via
`(𝒳 n) × (𝒴 n)`. -/
theorem isGradedMod_prodGrade {A R X Y : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    {𝒳 : ℤ → Submodule A X} {𝒴 : ℤ → Submodule A Y}
    [hX : IsGradedMod ℛ 𝒳] [hY : IsGradedMod ℛ 𝒴] :
    IsGradedMod ℛ (prodGrade 𝒳 𝒴) where
  isInternal := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · rw [iSupIndep_def]
      intro n
      rw [disjoint_iff]
      ext ⟨x, y⟩
      simp only [Submodule.mem_inf, Submodule.mem_bot, Prod.mk_eq_zero]
      refine ⟨fun ⟨hxy1, hxy2⟩ ↦ ?_, fun ⟨hx0, hy0⟩ ↦ ?_⟩
      · obtain ⟨hxn, hyn⟩ := mem_prodGrade.mp hxy1
        have hx2 : x ∈ ⨆ m ≠ n, 𝒳 m := by
          have hmap := Submodule.mem_map_of_mem (f := (LinearMap.fst R X Y).restrictScalars A) hxy2
          rw [Submodule.map_iSup] at hmap
          simp_rw [Submodule.map_iSup] at hmap
          have hle : (⨆ m, ⨆ (_ : m ≠ n),
              Submodule.map ((LinearMap.fst R X Y).restrictScalars A) (prodGrade 𝒳 𝒴 m)) ≤
              ⨆ m ≠ n, 𝒳 m :=
            iSup₂_le fun m hmn ↦ by
              rintro _ ⟨⟨u, v⟩, huv, rfl⟩
              exact Submodule.mem_iSup_of_mem m
                (Submodule.mem_iSup_of_mem hmn (mem_prodGrade.mp huv).1)
          exact hle hmap
        have hy2 : y ∈ ⨆ m ≠ n, 𝒴 m := by
          have hmap := Submodule.mem_map_of_mem (f := (LinearMap.snd R X Y).restrictScalars A) hxy2
          rw [Submodule.map_iSup] at hmap
          simp_rw [Submodule.map_iSup] at hmap
          have hle : (⨆ m, ⨆ (_ : m ≠ n),
              Submodule.map ((LinearMap.snd R X Y).restrictScalars A) (prodGrade 𝒳 𝒴 m)) ≤
              ⨆ m ≠ n, 𝒴 m :=
            iSup₂_le fun m hmn ↦ by
              rintro _ ⟨⟨u, v⟩, huv, rfl⟩
              exact Submodule.mem_iSup_of_mem m
                (Submodule.mem_iSup_of_mem hmn (mem_prodGrade.mp huv).2)
          exact hle hmap
        have hdisjX := disjoint_iff.mp ((iSupIndep_def.mp hX.isInternal.submodule_iSupIndep) n)
        have hdisjY := disjoint_iff.mp ((iSupIndep_def.mp hY.isInternal.submodule_iSupIndep) n)
        exact ⟨(Submodule.mem_bot A).mp (hdisjX.le ⟨hxn, hx2⟩),
          (Submodule.mem_bot A).mp (hdisjY.le ⟨hyn, hy2⟩)⟩
      · subst hx0; subst hy0; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · rw [eq_top_iff]
      rintro ⟨x, y⟩ _
      have hx : x ∈ ⨆ n, 𝒳 n := hX.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
      have hy : y ∈ ⨆ n, 𝒴 n := hY.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
      have hx' : (x, (0 : Y)) ∈ ⨆ n, prodGrade 𝒳 𝒴 n := by
        have hmap := Submodule.mem_map_of_mem (f := (LinearMap.inl R X Y).restrictScalars A) hx
        rw [Submodule.map_iSup] at hmap
        have hle : (⨆ n, Submodule.map ((LinearMap.inl R X Y).restrictScalars A) (𝒳 n)) ≤
            ⨆ n, prodGrade 𝒳 𝒴 n :=
          iSup_le fun n ↦ by
            rintro _ ⟨u, hu, rfl⟩
            exact Submodule.mem_iSup_of_mem n (mem_prodGrade.mpr ⟨hu, Submodule.zero_mem _⟩)
        exact hle hmap
      have hy' : ((0 : X), y) ∈ ⨆ n, prodGrade 𝒳 𝒴 n := by
        have hmap := Submodule.mem_map_of_mem (f := (LinearMap.inr R X Y).restrictScalars A) hy
        rw [Submodule.map_iSup] at hmap
        have hle : (⨆ n, Submodule.map ((LinearMap.inr R X Y).restrictScalars A) (𝒴 n)) ≤
            ⨆ n, prodGrade 𝒳 𝒴 n :=
          iSup_le fun n ↦ by
            rintro _ ⟨v, hv, rfl⟩
            exact Submodule.mem_iSup_of_mem n (mem_prodGrade.mpr ⟨Submodule.zero_mem _, hv⟩)
        exact hle hmap
      have hsum : ((x, (0 : Y)) : X × Y) + ((0 : X), y) = (x, y) := by ext <;> simp
      rw [← hsum]; exact Submodule.add_mem _ hx' hy'
  graded_smul :=
    { smul_mem := fun _ _ _ _ hr hxy ↦
        mem_prodGrade.mpr
          ⟨@SetLike.GradedSMul.smul_mem ℕ ℤ _ R _ X _ _ _ _ ℛ 𝒳 hX.graded_smul _ _ _ _ hr
            (mem_prodGrade.mp hxy).1,
          @SetLike.GradedSMul.smul_mem ℕ ℤ _ R _ Y _ _ _ _ ℛ 𝒴 hY.graded_smul _ _ _ _ hr
            (mem_prodGrade.mp hxy).2⟩ }

end GradedModules

section CategoryA

/-- Each homogeneous component `𝒳 n` of a module in `gmod(ℛ)` is finitely generated over `A`. -/
theorem InGMod.moduleFinite_grade {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InGMod ℛ 𝒳) (n : ℤ) : Module.Finite A (𝒳 n) := by
  let _ := hX.isGradedMod.decomposition
  have := hX.finite
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := X)
  classical
  let degs : Finset (Σ _ : s, ℤ) :=
    Finset.univ.sigma fun g ↦ (DirectSum.decompose 𝒳 g.1).support
  let genDeg (p : Σ _ : s, ℤ) : Finset R :=
    if h0 : 0 ≤ n - p.2 then
      have := IsStandardGraded.moduleFinite_grade ℛ (n - p.2).toNat
      (Module.Finite.fg_top (R := A) (M := ℛ (n - p.2).toNat)).choose.image Subtype.val
    else ∅
  let allGens : Finset (𝒳 n) :=
    degs.biUnion fun p ↦
      (genDeg p).attach.image fun ⟨r, hr⟩ ↦
        ⟨r • (DirectSum.decompose 𝒳 p.1.1 p.2 : X), by
          dsimp only [genDeg] at hr
          split_ifs at hr with h0
          · simp only [Finset.mem_image] at hr
            rcases hr with ⟨u, _, rfl⟩
            have hsmul := @SetLike.GradedSMul.smul_mem ℕ ℤ _ R _ X _ _ _ _ ℛ 𝒳
              hX.isGradedMod.graded_smul _ _ _ _ u.2
              (SetLike.coe_mem (DirectSum.decompose 𝒳 p.1.1 p.2))
            have hdeg : (n - p.2).toNat +ᵥ p.2 = n := by
              rw [nat_vadd_int, Int.toNat_of_nonneg h0, sub_add_cancel]
            rwa [hdeg] at hsmul
          · exact (Finset.notMem_empty r hr).elim⟩
  have htop : Submodule.span A (allGens : Set (𝒳 n)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    obtain ⟨coeff, _, hcoeff⟩ := Submodule.mem_span_finset.mp (hs ▸ Submodule.mem_top : x ∈ _)
    have hx_proj : (⟨(DirectSum.decompose 𝒳 x n : X), SetLike.coe_mem _⟩ : 𝒳 n) = ⟨x, hx⟩ := by
      ext; exact DirectSum.decompose_of_mem_same 𝒳 hx
    rw [← hx_proj]
    have hdec_eq : (DirectSum.decompose 𝒳 x n : X) =
        ∑ g ∈ s, (DirectSum.decompose 𝒳 (coeff g • g) n : X) := by
      conv_lhs => rw [← hcoeff, DirectSum.decompose_sum, DFinsupp.finsetSum_apply]
      simp
    have hsum1 : (⟨(DirectSum.decompose 𝒳 x n : X), SetLike.coe_mem _⟩ : 𝒳 n) =
        ∑ g ∈ s, (⟨(DirectSum.decompose 𝒳 (coeff g • g) n : X), SetLike.coe_mem _⟩ : 𝒳 n) := by
      ext; simpa [Submodule.coe_sum] using hdec_eq
    rw [hsum1]
    refine Submodule.sum_mem _ fun g hg ↦ ?_
    have hdec_g : (DirectSum.decompose 𝒳 (coeff g • g) n : X) =
        ∑ k ∈ (DirectSum.decompose ℛ (coeff g)).support,
          ∑ d ∈ (DirectSum.decompose 𝒳 g).support,
            (DirectSum.decompose 𝒳
              ((DirectSum.decompose ℛ (coeff g) k : R) •
                (DirectSum.decompose 𝒳 g d : X)) n : X) := by
      have hsm : coeff g • g =
          ∑ k ∈ (DirectSum.decompose ℛ (coeff g)).support,
            ∑ d ∈ (DirectSum.decompose 𝒳 g).support,
              (DirectSum.decompose ℛ (coeff g) k : R) • (DirectSum.decompose 𝒳 g d : X) := by
        calc coeff g • g
            = (∑ k ∈ (DirectSum.decompose ℛ (coeff g)).support,
                  (DirectSum.decompose ℛ (coeff g) k : R)) •
                (∑ d ∈ (DirectSum.decompose 𝒳 g).support, (DirectSum.decompose 𝒳 g d : X)) := by
              rw [DirectSum.sum_support_decompose, DirectSum.sum_support_decompose]
          _ = ∑ k ∈ (DirectSum.decompose ℛ (coeff g)).support,
                (DirectSum.decompose ℛ (coeff g) k : R) •
                  ∑ d ∈ (DirectSum.decompose 𝒳 g).support, (DirectSum.decompose 𝒳 g d : X) := by
              rw [Finset.sum_smul]
          _ = _ := Finset.sum_congr rfl fun k _ ↦ by rw [Finset.smul_sum]
      rw [hsm, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
    have hsum2 : (⟨(DirectSum.decompose 𝒳 (coeff g • g) n : X), SetLike.coe_mem _⟩ : 𝒳 n) =
        ∑ k ∈ (DirectSum.decompose ℛ (coeff g)).support,
          ∑ d ∈ (DirectSum.decompose 𝒳 g).support,
            (⟨(DirectSum.decompose 𝒳
              ((DirectSum.decompose ℛ (coeff g) k : R) • (DirectSum.decompose 𝒳 g d : X)) n : X),
              SetLike.coe_mem _⟩ : 𝒳 n) := by
      ext; simpa [Submodule.coe_sum] using hdec_g
    rw [hsum2]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun d hd ↦ ?_
    have hmem_kd : (DirectSum.decompose ℛ (coeff g) k : R) • (DirectSum.decompose 𝒳 g d : X) ∈
        𝒳 (k +ᵥ d) :=
      @SetLike.GradedSMul.smul_mem ℕ ℤ _ R _ X _ _ _ _ ℛ 𝒳 hX.isGradedMod.graded_smul _ _ _ _
        (SetLike.coe_mem _) (SetLike.coe_mem _)
    by_cases hkd : k +ᵥ d = n
    · have h0 : 0 ≤ n - d := by rw [← hkd, nat_vadd_int]; omega
      have hk_eq : (n - d).toNat = k := by rw [← hkd, nat_vadd_int]; omega
      have hcomp : (⟨(DirectSum.decompose 𝒳
          ((DirectSum.decompose ℛ (coeff g) k : R) • (DirectSum.decompose 𝒳 g d : X)) n : X),
          SetLike.coe_mem _⟩ : 𝒳 n) =
          ⟨(DirectSum.decompose ℛ (coeff g) k : R) • (DirectSum.decompose 𝒳 g d : X),
            hkd ▸ hmem_kd⟩ := by
        ext; exact DirectSum.decompose_of_mem_same 𝒳 (hkd ▸ hmem_kd)
      rw [hcomp]
      have := IsStandardGraded.moduleFinite_grade ℛ (n - d).toNat
      let ck : ℛ (n - d).toNat :=
        ⟨(DirectSum.decompose ℛ (coeff g) k : R), hk_eq ▸ SetLike.coe_mem _⟩
      have hck_mem : ck ∈ Submodule.span A
          ((Module.Finite.fg_top (R := A) (M := ℛ (n - d).toNat)).choose :
            Set (ℛ (n - d).toNat)) := by
        rw [(Module.Finite.fg_top (R := A) (M := ℛ (n - d).toNat)).choose_spec]
        exact Submodule.mem_top
      have hp : (⟨⟨g, hg⟩, d⟩ : Σ _ : s, ℤ) ∈ degs :=
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hd⟩
      suffices hspan : ∀ w : ℛ (n - d).toNat,
          w ∈ Submodule.span A
            ((Module.Finite.fg_top (R := A) (M := ℛ (n - d).toNat)).choose :
              Set (ℛ (n - d).toNat)) →
          ∀ hmem : (w : R) • (DirectSum.decompose 𝒳 g d : X) ∈ 𝒳 n,
            (⟨(w : R) • (DirectSum.decompose 𝒳 g d : X), hmem⟩ : 𝒳 n) ∈
              Submodule.span A (allGens : Set (𝒳 n)) from
        hspan ck hck_mem (hkd ▸ hmem_kd)
      intro w hw _
      induction hw using Submodule.span_induction with
      | mem u hu =>
        refine Submodule.subset_span ?_
        rw [Finset.coe_biUnion]
        refine Set.mem_iUnion₂.mpr ⟨⟨⟨g, hg⟩, d⟩, hp, ?_⟩
        rw [Finset.coe_image]
        have hr_mem : (u : R) ∈ genDeg ⟨⟨g, hg⟩, d⟩ := by
          change (u : R) ∈ if h0' : 0 ≤ n - d then
              have := IsStandardGraded.moduleFinite_grade ℛ (n - d).toNat
              (Module.Finite.fg_top (R := A) (M := ℛ (n - d).toNat)).choose.image Subtype.val
            else ∅
          rw [dite_eq_left h0, Finset.mem_image]
          exact ⟨u, hu, rfl⟩
        exact ⟨⟨(u : R), hr_mem⟩, Finset.mem_coe.mpr (Finset.mem_attach _ _), rfl⟩
      | zero =>
        convert Submodule.zero_mem (Submodule.span A (allGens : Set (𝒳 n))) using 2
        simp
      | add u₁ u₂ _ _ ih1 ih2 =>
        have h1 : ((u₁ : R) • (DirectSum.decompose 𝒳 g d : X)) ∈ 𝒳 n := by
          have := @SetLike.GradedSMul.smul_mem ℕ ℤ _ R _ X _ _ _ _ ℛ 𝒳
            hX.isGradedMod.graded_smul _ _ _ _ u₁.2
            (SetLike.coe_mem (DirectSum.decompose 𝒳 g d))
          rwa [show (n - d).toNat +ᵥ d = n by
            rw [nat_vadd_int, Int.toNat_of_nonneg h0, sub_add_cancel]] at this
        have h2 : ((u₂ : R) • (DirectSum.decompose 𝒳 g d : X)) ∈ 𝒳 n := by
          have := @SetLike.GradedSMul.smul_mem ℕ ℤ _ R _ X _ _ _ _ ℛ 𝒳
            hX.isGradedMod.graded_smul _ _ _ _ u₂.2
            (SetLike.coe_mem (DirectSum.decompose 𝒳 g d))
          rwa [show (n - d).toNat +ᵥ d = n by
            rw [nat_vadd_int, Int.toNat_of_nonneg h0, sub_add_cancel]] at this
        convert Submodule.add_mem _ (ih1 h1) (ih2 h2) using 1
        ext; simp [add_smul]
      | smul a u₁ _ ih1 =>
        have h1 : ((u₁ : R) • (DirectSum.decompose 𝒳 g d : X)) ∈ 𝒳 n := by
          have := @SetLike.GradedSMul.smul_mem ℕ ℤ _ R _ X _ _ _ _ ℛ 𝒳
            hX.isGradedMod.graded_smul _ _ _ _ u₁.2
            (SetLike.coe_mem (DirectSum.decompose 𝒳 g d))
          rwa [show (n - d).toNat +ᵥ d = n by
            rw [nat_vadd_int, Int.toNat_of_nonneg h0, sub_add_cancel]] at this
        convert Submodule.smul_mem _ a (ih1 h1) using 1
        ext; simp [smul_assoc]
    · have hzero : (⟨(DirectSum.decompose 𝒳
          ((DirectSum.decompose ℛ (coeff g) k : R) • (DirectSum.decompose 𝒳 g d : X)) n : X),
          SetLike.coe_mem _⟩ : 𝒳 n) = 0 := by
        ext; exact DirectSum.decompose_of_mem_ne 𝒳 hmem_kd hkd
      rw [hzero]; exact Submodule.zero_mem _
  have : Module.Finite A (⊤ : Submodule A (𝒳 n)) :=
    Module.Finite.iff_fg.mpr ⟨allGens, htop⟩
  exact Module.Finite.of_surjective (Submodule.topEquiv (R := A) (M := 𝒳 n)).toLinearMap
    Submodule.topEquiv.surjective

/-- Every module `X ∈ gmod(ℛ)` vanishes in sufficiently negative degrees (`𝒳 n = ⊥` for `n ≪ 0`). -/
theorem InGMod.eventually_bot_neg {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InGMod ℛ 𝒳) :
    ∃ n₀ : ℤ, ∀ n < n₀, 𝒳 n = ⊥ := by
  let _ := hX.isGradedMod.decomposition
  have := hX.finite
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := X)
  classical
  let degs : Finset ℤ := s.biUnion fun g ↦ (DirectSum.decompose 𝒳 g).support
  let n₀ : ℤ := degs.fold min 0 id
  refine ⟨n₀, fun n hn ↦ eq_bot_iff.mpr fun x hx ↦ ?_⟩
  have hn₀_le : ∀ g ∈ s, ∀ d ∈ (DirectSum.decompose 𝒳 g).support, n₀ ≤ d := fun g hg d hd ↦
    (Finset.fold_min_le (c := d)).mpr (Or.inr ⟨d, Finset.mem_biUnion.mpr ⟨g, hg, hd⟩, le_refl d⟩)
  obtain ⟨coeff, _, hcoeff⟩ := Submodule.mem_span_finset.mp (hs ▸ Submodule.mem_top : x ∈ _)
  rw [Submodule.mem_bot, ← DirectSum.decompose_of_mem_same 𝒳 hx, ← hcoeff,
    DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
  refine Finset.sum_eq_zero fun g hg ↦ ?_
  have hsm : coeff g • g =
      ∑ k ∈ (DirectSum.decompose ℛ (coeff g)).support,
        ∑ d ∈ (DirectSum.decompose 𝒳 g).support,
          (DirectSum.decompose ℛ (coeff g) k : R) • (DirectSum.decompose 𝒳 g d : X) := by
    calc coeff g • g
        = (∑ k ∈ (DirectSum.decompose ℛ (coeff g)).support,
              (DirectSum.decompose ℛ (coeff g) k : R)) •
            (∑ d ∈ (DirectSum.decompose 𝒳 g).support, (DirectSum.decompose 𝒳 g d : X)) := by
          rw [DirectSum.sum_support_decompose, DirectSum.sum_support_decompose]
      _ = ∑ k ∈ (DirectSum.decompose ℛ (coeff g)).support,
            (DirectSum.decompose ℛ (coeff g) k : R) •
              ∑ d ∈ (DirectSum.decompose 𝒳 g).support, (DirectSum.decompose 𝒳 g d : X) := by
          rw [Finset.sum_smul]
      _ = _ := Finset.sum_congr rfl fun k _ ↦ by rw [Finset.smul_sum]
  rw [hsm, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hmem_kd : (DirectSum.decompose ℛ (coeff g) k : R) • (DirectSum.decompose 𝒳 g d : X) ∈
      𝒳 (k +ᵥ d) :=
    @SetLike.GradedSMul.smul_mem ℕ ℤ _ R _ X _ _ _ _ ℛ 𝒳 hX.isGradedMod.graded_smul _ _ _ _
      (SetLike.coe_mem _) (SetLike.coe_mem _)
  have hd_le := hn₀_le g hg d hd
  exact DirectSum.decompose_of_mem_ne 𝒳 hmem_kd (by rw [nat_vadd_int]; omega)

/-- Every module in `gmod(ℛ)` lies in `^*Mod_f(ℛ)`. -/
theorem InGMod.inLModF {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InGMod ℛ 𝒳) : InLModF ℛ 𝒳 :=
  (inLModF_iff).mpr ⟨hX.isGradedMod, hX.moduleFinite_grade, hX.eventually_bot_neg⟩

/-- A homogeneous submodule of a module in `gmod(ℛ)` lies in `gmod(ℛ)` when `A` is Noetherian
and `ℛ` is standard graded. -/
theorem InGMod.of_submodule {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [IsNoetherianRing A] {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InGMod ℛ 𝒳) {K : Submodule R X}
    (hK : let _ := hX.isGradedMod.decomposition; IsHomogeneousSubmodule 𝒳 K) :
    InGMod ℛ (submoduleGrade 𝒳 K) := by
  have := hX.isGradedMod
  have := hX.finite
  have : IsNoetherianRing R := IsStandardGraded.isNoetherianRing ℛ
  exact InGMod.mk (isGradedMod_submoduleGrade hK)
    (Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K))

/-- A quotient of a module in `gmod(ℛ)` by a homogeneous submodule lies in `gmod(ℛ)`. -/
theorem InGMod.quotient {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InGMod ℛ 𝒳) {K : Submodule R X}
    (hK : let _ := hX.isGradedMod.decomposition; IsHomogeneousSubmodule 𝒳 K) :
    InGMod ℛ (quotientGrade 𝒳 K) := by
  have := hX.isGradedMod
  have := hX.finite
  exact InGMod.mk (isGradedMod_quotientGrade hK) (Module.Finite.quotient R K)

/-- If `0 → Y →[f] Z →[g] D → 0` is short exact and `Y, D ∈ gmod(ℛ)`, then `Z ∈ gmod(ℛ)`. -/
theorem InGMod.of_shortExact {A R Y Z D : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    [AddCommGroup Z] [Module R Z] [Module A Z] [IsScalarTower A R Z]
    [AddCommGroup D] [Module R D] [Module A D] [IsScalarTower A R D]
    {𝒴 : ℤ → Submodule A Y} {𝒵 : ℤ → Submodule A Z} {𝒟 : ℤ → Submodule A D}
    [hZ : IsGradedMod ℛ 𝒵] (hY : InGMod ℛ 𝒴) (hD : InGMod ℛ 𝒟)
    {f : Y →ₗ[R] Z} {g : Z →ₗ[R] D}
    (hg_surj : Function.Surjective g) (hExact : Function.Exact f g) :
    InGMod ℛ 𝒵 := by
  have := hY.finite
  have := hD.finite
  have hker : LinearMap.ker g = LinearMap.range f := LinearMap.exact_iff.mp hExact
  have hfg_ker : (LinearMap.ker g).FG := by
    rw [hker, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := R) (M := Y)).map f
  have hmap_top : (⊤ : Submodule R Z).map g = ⊤ :=
    (Submodule.map_top g).trans (LinearMap.range_eq_top.mpr hg_surj)
  have hfg_map : ((⊤ : Submodule R Z).map g).FG :=
    hmap_top ▸ Module.Finite.fg_top (R := R) (M := D)
  have hfg_inf : ((⊤ : Submodule R Z) ⊓ LinearMap.ker g).FG :=
    (top_inf_eq (LinearMap.ker g)).symm ▸ hfg_ker
  have : Module.Finite R (⊤ : Submodule R Z) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_of_fg_map_of_fg_inf_ker g hfg_map hfg_inf)
  exact InGMod.mk hZ (Module.Finite.of_surjective (Submodule.topEquiv (R := R) (M := Z)).toLinearMap
    Submodule.topEquiv.surjective)

private theorem isGradedMod_bot {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] :
    IsGradedMod (X := PUnit.{u + 1}) ℛ (fun _ : ℤ ↦ (⊥ : Submodule A PUnit.{u + 1})) where
  isInternal := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · rw [iSupIndep_def]; intro n; rw [disjoint_iff]; ext ⟨⟩; simp
    · rw [eq_top_iff]; rintro ⟨⟩ _; exact Submodule.zero_mem _
  graded_smul :=
    { smul_mem := fun _ _ _ _ _ _ ↦ Submodule.zero_mem _ }

private theorem inGMod_bot {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] :
    InGMod (X := PUnit.{u + 1}) ℛ (fun _ : ℤ ↦ (⊥ : Submodule A PUnit.{u + 1})) :=
  InGMod.mk (isGradedMod_bot ℛ) inferInstance

/-- Every module in `gmod(ℛ) = 𝔄(ℛ)(0)` belongs to `𝔄(ℛ)(1)`. -/
theorem InGMod.inCatA1 {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InGMod ℛ 𝒳) : InCatA1 ℛ 𝒳 := by
  rw [inCatA1_iff]
  refine ⟨hX.isGradedMod, R, inferInstance, inferInstance, ℛ, inferInstance, inferInstance,
    AlgHom.id A R, Function.injective_id, fun _ _ hr ↦ hr,
    PUnit.{u + 1}, inferInstance, inferInstance, inferInstance, inferInstance, fun _ ↦ ⊥,
    X, inferInstance, inferInstance, inferInstance, inferInstance, 𝒳, ?_⟩
  let _ : Module R X := Module.compHom X (AlgHom.id A R).toRingHom
  let _ : IsScalarTower A R X := scalarTower_of_algHom (AlgHom.id A R)
  refine ⟨inGMod_bot ℛ, hX, 0, fun (x y : PUnit.{u + 1}) _ ↦ Subsingleton.elim x y,
    IsGradedHom.zero (R := R) _ _, ?_⟩
  have hrange : LinearMap.range (0 : PUnit.{u + 1} →ₗ[R] X) = ⊥ := LinearMap.range_zero
  let e : (X ⧸ LinearMap.range (0 : PUnit.{u + 1} →ₗ[R] X)) ≃ₗ[R] X :=
    Submodule.quotEquivOfEqBot _ hrange
  refine ⟨e, (isGradedEquiv_iff _ _ _).mpr fun n q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
  change (Submodule.mkQ _ x) ∈ quotientGrade 𝒳 _ n ↔ x ∈ 𝒳 n
  rw [mem_quotientGrade]
  refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, hyx⟩
  have hdiff : x - y ∈ LinearMap.range (0 : PUnit.{u + 1} →ₗ[R] X) :=
    (Submodule.Quotient.eq (p := LinearMap.range (0 : PUnit.{u + 1} →ₗ[R] X))).mp hyx.symm
  rw [hrange, Submodule.mem_bot, sub_eq_zero] at hdiff
  subst hdiff
  exact hy

/-- Every module in `𝔄(ℛ)(1)` belongs to `𝔄(ℛ)(2) = 𝔄(ℛ)`. -/
theorem InCatA1.inCatA {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InCatA1 ℛ 𝒳) : InCatA ℛ 𝒳 := by
  rw [inCatA_iff, inCatA2_iff]
  refine ⟨hX.isGradedMod, X, inferInstance, inferInstance, inferInstance, inferInstance, 𝒳,
    PUnit.{u + 1}, inferInstance, inferInstance, inferInstance, inferInstance, fun _ ↦ ⊥,
    hX, inGMod_bot ℛ, LinearMap.id, 0, IsGradedHom.id (R := R) 𝒳,
    IsGradedHom.zero (R := R) _ _, LinearMap.ker_eq_bot.mp rfl, fun ⟨⟩ ↦ ⟨0, rfl⟩, ?_⟩
  rw [LinearMap.exact_iff, LinearMap.range_id]
  ext x; simp

/-- `𝔄(ℛ)(1)` is closed under graded `R`-linear isomorphisms. -/
theorem InCatA1.of_gradedEquiv {A R X Y : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    {𝒳 : ℤ → Submodule A X} {𝒴 : ℤ → Submodule A Y}
    [hY : IsGradedMod ℛ 𝒴] (hX : InCatA1 ℛ 𝒳) (e : X ≃ₗ[R] Y) (he : IsGradedEquiv 𝒳 𝒴 e) :
    InCatA1 ℛ 𝒴 := by
  rcases inCatA1_iff.mp hX with ⟨_, S, hCR, hAlg, 𝒮, hGA, hStd, φ, hφ_inj, hφ_gr,
    M, hACG_M, hMod_M, hModA_M, hST_M, ℳ,
    N, hACG_N, hMod_N, hModA_N, hST_N, 𝒩, hM, hN, ι, hι_inj, hι_gr, e₀, he₀⟩
  rw [inCatA1_iff]
  refine ⟨hY, S, hCR, hAlg, 𝒮, hGA, hStd, φ, hφ_inj, hφ_gr,
    M, hACG_M, hMod_M, hModA_M, hST_M, ℳ, N, hACG_N, hMod_N, hModA_N, hST_N, 𝒩, ?_⟩
  let _ : Module R N := Module.compHom N φ.toRingHom
  let _ : IsScalarTower A R N := scalarTower_of_algHom φ
  exact ⟨hM, hN, ι, hι_inj, hι_gr, e₀.trans e, he₀.trans he⟩

/-- `𝔄(ℛ)` is closed under graded `R`-linear isomorphisms. -/
theorem InCatA.of_gradedEquiv {A R X Z : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Z] [Module R Z] [Module A Z] [IsScalarTower A R Z]
    {𝒳 : ℤ → Submodule A X} {𝒵 : ℤ → Submodule A Z}
    [hZ : IsGradedMod ℛ 𝒵] (hX : InCatA ℛ 𝒳) (e : X ≃ₗ[R] Z) (he : IsGradedEquiv 𝒳 𝒵 e) :
    InCatA ℛ 𝒵 := by
  rcases inCatA2_iff.mp (inCatA_iff.mp hX) with
    ⟨_, Y, hACG_Y, hMod_Y, hModA_Y, hST_Y, 𝒴,
    D, hACG_D, hMod_D, hModA_D, hST_D, 𝒟,
    hY, hD, f, g, hf_gr, hg_gr, hf_inj, hg_surj, hfg_ex⟩
  rw [inCatA_iff, inCatA2_iff]
  refine ⟨hZ, Y, hACG_Y, hMod_Y, hModA_Y, hST_Y, 𝒴, D, hACG_D, hMod_D, hModA_D, hST_D, 𝒟,
    hY, hD, e.toLinearMap ∘ₗ f, g ∘ₗ e.symm.toLinearMap,
    he.toGradedHom.comp hf_gr, hg_gr.comp he.symm.toGradedHom,
    e.injective.comp hf_inj, hg_surj.comp e.symm.surjective, ?_⟩
  rw [LinearMap.exact_iff] at hfg_ex ⊢
  ext z
  simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.mem_range]
  rw [← LinearMap.mem_ker, hfg_ex, LinearMap.mem_range]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, by rw [hy, LinearEquiv.apply_symm_apply]⟩,
    fun ⟨y, hy⟩ ↦ ⟨y, by rw [← hy, LinearEquiv.symm_apply_apply]⟩⟩

end CategoryA

section Section2

/-- **Lemma 2.1 (`\label{closed}`)**: Let `0 → Y →[i] Z →[p] D → 0` be an exact sequence of
graded `R`-modules with `Y ∈ 𝔄(ℛ)` and `D ∈ gmod(ℛ)`. Then `Z ∈ 𝔄(ℛ)`. -/
theorem inCatA_of_shortExact_gmod {A R Y Z D : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    [AddCommGroup Z] [Module R Z] [Module A Z] [IsScalarTower A R Z]
    [AddCommGroup D] [Module R D] [Module A D] [IsScalarTower A R D]
    {𝒴 : ℤ → Submodule A Y} {𝒵 : ℤ → Submodule A Z} {𝒟 : ℤ → Submodule A D}
    [hZ : IsGradedMod ℛ 𝒵] (hY : InCatA ℛ 𝒴) (hD : InGMod ℛ 𝒟)
    {i : Y →ₗ[R] Z} {p : Z →ₗ[R] D}
    (hi_gr : IsGradedHom 𝒴 𝒵 i) (_hp_gr : IsGradedHom 𝒵 𝒟 p)
    (hi_inj : Function.Injective i) (hp_surj : Function.Surjective p)
    (hip_ex : Function.Exact i p) :
    InCatA ℛ 𝒵 := by
  have := hY.isGradedMod
  have := hD.isGradedMod
  rcases inCatA2_iff.mp (inCatA_iff.mp hY) with
    ⟨_, X, hACG_X, hMod_X, hModA_X, hST_X, 𝒳,
    V, hACG_V, hMod_V, hModA_V, hST_V, 𝒱,
    hX, hV, α, π, hα_gr, hπ_gr, hα_inj, hπ_surj, hαπ_ex⟩
  have := hX.isGradedMod
  have := hV.isGradedMod
  have : IsGradedMod ℛ (prodGrade 𝒵 𝒱) := isGradedMod_prodGrade
  let Δ : Y →ₗ[R] Z × V := i.prod (-π)
  let K : Submodule R (Z × V) := LinearMap.range Δ
  have hK_hom : let _ := (isGradedMod_prodGrade (ℛ := ℛ) (𝒳 := 𝒵) (𝒴 := 𝒱)).decomposition
      IsHomogeneousSubmodule (prodGrade 𝒵 𝒱) K :=
    IsHomogeneousSubmodule.range (isGradedHom_prod hi_gr hπ_gr.neg)
  have : IsGradedMod ℛ (quotientGrade (prodGrade 𝒵 𝒱) K) :=
    isGradedMod_quotientGrade hK_hom
  let C := (Z × V) ⧸ K
  let 𝒞 := quotientGrade (prodGrade 𝒵 𝒱) K
  let g : Z →ₗ[R] C := K.mkQ ∘ₗ LinearMap.inl R Z V
  let i' : V →ₗ[R] C := K.mkQ ∘ₗ LinearMap.inr R Z V
  have hK_ker : K ≤ LinearMap.ker (p ∘ₗ LinearMap.fst R Z V) := by
    rintro _ ⟨y, rfl⟩; exact hip_ex.apply_apply_eq_zero y
  let p' : C →ₗ[R] D := K.liftQ (p ∘ₗ LinearMap.fst R Z V) hK_ker
  have hp'_surj : Function.Surjective p' := by
    intro d
    obtain ⟨z, rfl⟩ := hp_surj d
    exact ⟨K.mkQ (z, 0), rfl⟩
  have hi'p'_ex : Function.Exact i' p' := by
    rw [LinearMap.exact_iff]; ext c
    obtain ⟨⟨z, v⟩, rfl⟩ := Submodule.mkQ_surjective K c
    simp only [LinearMap.mem_ker, p', LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mem_range, i', LinearMap.inr_apply]
    refine ⟨fun hpz ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · have hz_ker : z ∈ LinearMap.ker p := hpz
      rw [LinearMap.exact_iff.mp hip_ex] at hz_ker
      rcases hz_ker with ⟨y, rfl⟩
      refine ⟨v + π y, Eq.symm ((Submodule.Quotient.eq (p := K)).mpr ⟨y, ?_⟩)⟩
      ext <;> simp [Δ]
    · rcases (Submodule.Quotient.eq (p := K)).mp hw with ⟨y, hy⟩
      have hiy : i y = -z := by simpa [Δ] using congrArg Prod.fst hy
      have hpiy := congrArg p hiy
      rw [hip_ex.apply_apply_eq_zero y, map_neg, zero_eq_neg] at hpiy
      exact hpiy
  have hC_gmod : InGMod ℛ 𝒞 := InGMod.of_shortExact hV hD hp'_surj hi'p'_ex
  let β : X →ₗ[R] Z := i ∘ₗ α
  have hg_surj : Function.Surjective g := by
    intro c
    obtain ⟨⟨z, v⟩, rfl⟩ := Submodule.mkQ_surjective K c
    obtain ⟨y, rfl⟩ := hπ_surj v
    refine ⟨z + i y, (Submodule.Quotient.eq (p := K)).mpr ⟨y, ?_⟩⟩
    ext <;> simp [Δ]
  have hβg_ex : Function.Exact β g := by
    rw [LinearMap.exact_iff]; ext z
    simp only [LinearMap.mem_ker, g, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.inl_apply, LinearMap.mem_range, β]
    change K.mkQ (z, 0) = 0 ↔ ∃ x, i (α x) = z
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    simp only [K, LinearMap.mem_range, Δ, LinearMap.prod_apply, Prod.ext_iff]
    refine ⟨fun ⟨y, hy1, hy2⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨α x, ?_⟩⟩
    · have hπy : y ∈ LinearMap.ker π := neg_eq_zero.mp hy2
      rw [LinearMap.exact_iff.mp hαπ_ex] at hπy
      rcases hπy with ⟨x, rfl⟩
      exact ⟨x, hy1⟩
    · exact ⟨hx, by simp [hαπ_ex.apply_apply_eq_zero x]⟩
  rw [inCatA_iff, inCatA2_iff]
  exact ⟨hZ, X, hACG_X, hMod_X, hModA_X, hST_X, 𝒳,
    C, inferInstance, inferInstance, inferInstance, inferInstance, 𝒞,
    hX, hC_gmod, β, g, hi_gr.comp hα_gr, (isGradedHom_mkQ _ K).comp (isGradedHom_inl 𝒵 𝒱),
    hi_inj.comp hα_inj, hg_surj, hβg_ex⟩

/-- **Proposition 2.2 (step 1, `\label{q-fg}`)**: If `X ∈ 𝔄(ℛ)(1)` and `K ≤ X` is a
homogeneous submodule in `gmod(ℛ)`, then `X ⧸ K ∈ 𝔄(ℛ)(1)`. -/
theorem inCatA1_quotient_gmod {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InCatA1 ℛ 𝒳) {K : Submodule R X}
    (hK_hom : let _ := hX.isGradedMod.decomposition; IsHomogeneousSubmodule 𝒳 K)
    (hK_gmod : InGMod ℛ (submoduleGrade 𝒳 K)) :
    InCatA1 ℛ (quotientGrade 𝒳 K) := by
  have := hX.isGradedMod
  have : IsGradedMod ℛ (quotientGrade 𝒳 K) := isGradedMod_quotientGrade hK_hom
  rcases inCatA1_iff.mp hX with ⟨_, S, hCR, hAlg, 𝒮, hGA, hStd, φ, hφ_inj, hφ_gr,
    M, hACG_M, hMod_M, hModA_M, hST_M, ℳ,
    N, hACG_N, hMod_N, hModA_N, hST_N, 𝒩, hM, hN, ι, hι_inj, hι_gr, e, he⟩
  rw [inCatA1_iff]
  refine ⟨inferInstance, S, hCR, hAlg, 𝒮, hGA, hStd, φ, hφ_inj, hφ_gr, ?_⟩
  let _ : Module R N := Module.compHom N φ.toRingHom
  let _ : IsScalarTower A R N := scalarTower_of_algHom φ
  have := hM.isGradedMod
  have := hN.isGradedMod
  have hModN_R : IsGradedMod ℛ 𝒩 :=
    ⟨hN.isGradedMod.isInternal, ⟨fun m n r x hr hx ↦
      @SetLike.GradedSMul.smul_mem ℕ ℤ _ S _ N _ _ _ _ 𝒮 𝒩 hN.isGradedMod.graded_smul m n
        (φ r) x (hφ_gr m r hr) hx⟩⟩
  have : IsGradedMod ℛ (quotientGrade 𝒩 (LinearMap.range ι)) :=
    isGradedMod_quotientGrade (IsHomogeneousSubmodule.range hι_gr)
  let q : N →ₗ[R] X := e.toLinearMap ∘ₗ (LinearMap.range ι).mkQ
  have hq_gr : IsGradedHom 𝒩 𝒳 q :=
    he.toGradedHom.comp (isGradedHom_mkQ 𝒩 (LinearMap.range ι))
  have hq_surj : Function.Surjective q := e.surjective.comp (Submodule.mkQ_surjective _)
  have hq_ker : LinearMap.ker q = LinearMap.range ι := by
    ext n; simp [q]
  let L : Submodule R N := K.comap q
  have : IsGradedMod ℛ (submoduleGrade 𝒩 L) :=
    isGradedMod_submoduleGrade (IsHomogeneousSubmodule.comap hq_gr hK_hom)
  have := hK_gmod.isGradedMod
  let ι' : M →ₗ[R] L := ι.codRestrict L fun m ↦ by
    change q (ι m) ∈ K
    rw [LinearMap.mem_ker.mp (hq_ker.symm ▸ ⟨m, rfl⟩)]
    exact K.zero_mem
  let qL : L →ₗ[R] K := q.restrict fun _ hn ↦ hn
  have hqL_surj : Function.Surjective qL := by
    rintro ⟨k, hk⟩
    obtain ⟨n, hn⟩ := hq_surj k
    exact ⟨⟨n, show q n ∈ K by rw [hn]; exact hk⟩, Subtype.ext hn⟩
  have hι'qL_ex : Function.Exact ι' qL := by
    rw [LinearMap.exact_iff]; ext ⟨n, hn⟩
    simp only [LinearMap.mem_ker, qL, LinearMap.restrict_apply, LinearMap.mem_range, ι',
      Subtype.ext_iff, LinearMap.codRestrict_apply]
    change q n = 0 ↔ ∃ y, ι y = n
    rw [← LinearMap.mem_ker, hq_ker, LinearMap.mem_range]
  have hL_gmod : InGMod ℛ (submoduleGrade 𝒩 L) :=
    InGMod.of_shortExact hM hK_gmod hqL_surj hι'qL_ex
  let πQX : N →ₗ[R] X ⧸ K := K.mkQ ∘ₗ q
  have hπQX_surj : Function.Surjective πQX := (Submodule.mkQ_surjective K).comp hq_surj
  have hπQX_ker : LinearMap.ker πQX = LinearMap.range L.subtype := by
    rw [Submodule.range_subtype]; ext n; simp [πQX, L]
  have : IsGradedMod ℛ (quotientGrade 𝒩 (LinearMap.range L.subtype)) :=
    isGradedMod_quotientGrade (IsHomogeneousSubmodule.range (isGradedHom_subtype 𝒩 L))
  let e' : (N ⧸ LinearMap.range L.subtype) ≃ₗ[R] (X ⧸ K) :=
    (Submodule.quotEquivOfEq _ _ hπQX_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective πQX hπQX_surj)
  have he'_gr : IsGradedHom (quotientGrade 𝒩 (LinearMap.range L.subtype))
      (quotientGrade 𝒳 K) e'.toLinearMap := by
    rw [isGradedHom_iff]
    rintro n q' hq'
    rcases mem_quotientGrade.mp hq' with ⟨v, hv, rfl⟩
    exact mem_quotientGrade.mpr ⟨q v, (isGradedHom_iff _ _ _).mp hq_gr n v hv, rfl⟩
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, submoduleGrade 𝒩 L,
    N, hACG_N, hMod_N, hModA_N, hST_N, 𝒩, hL_gmod, hN, L.subtype, Submodule.injective_subtype L,
    isGradedHom_subtype 𝒩 L, e', IsGradedEquiv.of_linearEquiv (ℛ := ℛ) e' he'_gr⟩

/-- **Proposition 2.2 (`\label{q-fg}`)**: If `X ∈ 𝔄(ℛ)` and `K ≤ X` is a homogeneous submodule in
`gmod(ℛ)`, then `X ⧸ K ∈ 𝔄(ℛ)`. -/
theorem inCatA_quotient_gmod {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [IsNoetherianRing A] {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InCatA ℛ 𝒳) {K : Submodule R X}
    (hK_hom : let _ := hX.isGradedMod.decomposition; IsHomogeneousSubmodule 𝒳 K)
    (hK_gmod : InGMod ℛ (submoduleGrade 𝒳 K)) :
    InCatA ℛ (quotientGrade 𝒳 K) := by
  have := hX.isGradedMod
  have : IsGradedMod ℛ (quotientGrade 𝒳 K) := isGradedMod_quotientGrade hK_hom
  rcases inCatA2_iff.mp (inCatA_iff.mp hX) with
    ⟨_, Y, hACG_Y, hMod_Y, hModA_Y, hST_Y, 𝒴,
    V, hACG_V, hMod_V, hModA_V, hST_V, 𝒱,
    hY, hV, φ, f, hφ_gr, hf_gr, hφ_inj, hf_surj, hφf_ex⟩
  have := hY.isGradedMod
  have := hV.isGradedMod
  let V' : Submodule R V := K.map f
  have hV'_hom : let _ := hV.isGradedMod.decomposition; IsHomogeneousSubmodule 𝒱 V' :=
    IsHomogeneousSubmodule.map hf_gr hK_hom
  have : IsGradedMod ℛ (quotientGrade 𝒱 V') := isGradedMod_quotientGrade hV'_hom
  have hVV'_gmod : InGMod ℛ (quotientGrade 𝒱 V') := InGMod.quotient hV hV'_hom
  have hK_ker : K ≤ LinearMap.ker (V'.mkQ ∘ₗ f) := fun _ hk ↦
    (Submodule.Quotient.mk_eq_zero V').mpr (Submodule.mem_map_of_mem hk)
  let fbar : (X ⧸ K) →ₗ[R] (V ⧸ V') := K.liftQ (V'.mkQ ∘ₗ f) hK_ker
  have hfbar_gr : IsGradedHom (quotientGrade 𝒳 K) (quotientGrade 𝒱 V') fbar :=
    isGradedHom_liftQ hK_ker ((isGradedHom_mkQ 𝒱 V').comp hf_gr)
  have hfbar_surj : Function.Surjective fbar := by
    intro q; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective V' q
    obtain ⟨x, rfl⟩ := hf_surj v; exact ⟨K.mkQ x, rfl⟩
  let L : Submodule R (X ⧸ K) := LinearMap.ker fbar
  have : IsGradedMod ℛ (submoduleGrade (quotientGrade 𝒳 K) L) :=
    isGradedMod_submoduleGrade (IsHomogeneousSubmodule.ker hfbar_gr)
  let ξ : Y →ₗ[R] L := (K.mkQ ∘ₗ φ).codRestrict L fun y ↦ by
    change V'.mkQ (f (φ y)) = 0
    rw [hφf_ex.apply_apply_eq_zero y, map_zero]
  have hξ_gr : IsGradedHom 𝒴 (submoduleGrade (quotientGrade 𝒳 K) L) ξ :=
    (isGradedHom_iff _ _ _).mpr fun n y hy ↦
      mem_submoduleGrade.mpr ((isGradedHom_iff _ _ _).mp ((isGradedHom_mkQ 𝒳 K).comp hφ_gr) n y hy)
  have hξ_surj : Function.Surjective ξ := by
    rintro ⟨q, hqL⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective K q
    rcases (Submodule.Quotient.mk_eq_zero V').mp hqL with ⟨k, hk, hfk⟩
    have hsub_ker : x - k ∈ LinearMap.ker f := by rw [LinearMap.mem_ker, map_sub, hfk, sub_self]
    rw [LinearMap.exact_iff.mp hφf_ex] at hsub_ker
    rcases hsub_ker with ⟨y, hy⟩
    refine ⟨y, Subtype.ext ?_⟩
    change K.mkQ (φ y) = K.mkQ x
    rw [hy]
    exact (Submodule.Quotient.eq (p := K)).mpr (by simpa using K.neg_mem hk)
  let Nker : Submodule R Y := LinearMap.ker ξ
  have hNker_hom : let _ := hY.isGradedMod.decomposition; IsHomogeneousSubmodule 𝒴 Nker :=
    IsHomogeneousSubmodule.ker hξ_gr
  have : IsGradedMod ℛ (submoduleGrade 𝒴 Nker) := isGradedMod_submoduleGrade hNker_hom
  have : IsGradedMod ℛ (quotientGrade 𝒴 Nker) := isGradedMod_quotientGrade hNker_hom
  have := hK_gmod.isGradedMod
  have := hK_gmod.finite
  have : IsNoetherianRing R := IsStandardGraded.isNoetherianRing ℛ
  let ψ : Nker →ₗ[R] K := φ.restrict fun _ hy ↦
    (Submodule.Quotient.mk_eq_zero K).mp (congrArg Subtype.val hy)
  have hNker_gmod : InGMod ℛ (submoduleGrade 𝒴 Nker) :=
    InGMod.mk inferInstance (Module.Finite.of_injective ψ fun _ _ hab ↦
      Subtype.ext (hφ_inj (congrArg Subtype.val hab)))
  let eL : (Y ⧸ Nker) ≃ₗ[R] L := LinearMap.quotKerEquivOfSurjective ξ hξ_surj
  have heL_gr : IsGradedHom (quotientGrade 𝒴 Nker)
      (submoduleGrade (quotientGrade 𝒳 K) L) eL.toLinearMap := by
    rw [isGradedHom_iff]
    rintro n q hq
    rcases mem_quotientGrade.mp hq with ⟨y, hy, rfl⟩
    exact (isGradedHom_iff _ _ _).mp hξ_gr n y hy
  have hL_A1 : InCatA1 ℛ (submoduleGrade (quotientGrade 𝒳 K) L) :=
    InCatA1.of_gradedEquiv (inCatA1_quotient_gmod hY hNker_hom hNker_gmod) eL
      (IsGradedEquiv.of_linearEquiv (ℛ := ℛ) eL heL_gr)
  rw [inCatA_iff, inCatA2_iff]
  exact ⟨inferInstance, L, inferInstance, inferInstance, inferInstance, inferInstance,
    submoduleGrade (quotientGrade 𝒳 K) L,
    V ⧸ V', inferInstance, inferInstance, inferInstance, inferInstance, quotientGrade 𝒱 V',
    hL_A1, hVV'_gmod, L.subtype, fbar,
    isGradedHom_subtype (quotientGrade 𝒳 K) L, hfbar_gr,
    Submodule.injective_subtype L, hfbar_surj,
    LinearMap.exact_iff.mpr (Submodule.range_subtype L).symm⟩

end Section2

end Papers.arxiv_2401_02751
