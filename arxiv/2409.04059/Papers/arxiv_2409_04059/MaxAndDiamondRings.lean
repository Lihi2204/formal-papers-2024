module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafail Alizade, Engin Büyükaşık,
   Yılmaz Durğun, "Co-Kasch Modules", arXiv:2409.04059, https://arxiv.org/abs/2409.04059.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_04059/README.md.
-/

public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import PaperLib.Algebra.Module.LeftPerfect
public import Papers.arxiv_2409_04059.Defs

import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import TauCeti.Algebra.Module.Submodule.Essential
import TauCeti.RingTheory.Jacobson.MulOpposite
import TauCeti.RingTheory.Jacobson.Semiprimary
import TauCeti.RingTheory.LocalRing.Residue

/-!
# Co-Kasch Modules: Max-Rings, $(\diamond)$-Rings, $V$-Rings, and Perfect Rings

Formalizes Section 3 (Proposition 3.1 through Corollary 3.6) of *Co-Kasch Modules*
(`arXiv:2409.04059`, `main.tex`) under standard Lean axioms:

* Proposition 3.1 (`IsCoKasch.jacobson_ne_top`, `isCoKasch_iff_jacobson_ne_top_of_isLocalRing`,
  `isRightMaxRing_of_forall_isCoKasch`) and universe-polymorphic `IsMaxRing` / `IsHRing` bridges.
* Theorem 3.2 (`forall_isCoKasch_of_isRightHRing_of_isRightMaxRing`, `all_modules_isCoKasch_tfae`).
* Theorem 3.3 (`isRightHRing_of_forall_cyclic_subfactor_isCoKasch`, `satisfiesRightDiamond_tfae`).
* Corollary 3.4 (`IsRightVRing.isRightHRing`, `IsRightVRing.jacobson_eq_bot`,
  `forall_isCoKasch_of_isRightVRing`).
* Bass's lemma (`isLeftPerfect_of_isSemilocalRing_of_isMaxRing`, `isMaxRing_of_isLeftPerfect`),
  repaired Corollary 3.5 for semilocal right Noetherian rings and commutative Noetherian rings, and
  Corollary 3.6 (`forall_isCoKasch_iff_isLeftPerfect_of_isLocalRing_op`).

## Source correspondence

* Proposition 3.1 (`main.tex:340-346`): `IsCoKasch.jacobson_ne_top`,
  `isCoKasch_iff_jacobson_ne_top_of_isLocalRing`, `isRightMaxRing_of_forall_isCoKasch`.
* Theorem 3.2 (`main.tex:371-383`):
  `forall_isCoKasch_of_isRightHRing_of_isRightMaxRing`, `all_modules_isCoKasch_tfae`.
* Theorem 3.3 (`main.tex:418-425`):
  `isRightHRing_of_forall_cyclic_subfactor_isCoKasch`, `satisfiesRightDiamond_tfae`.
* Corollary 3.4 (`main.tex:469-470`): `IsRightVRing.isRightHRing`,
  `IsRightVRing.jacobson_eq_bot`, `forall_isCoKasch_of_isRightVRing`.
* Corollary 3.5 (`main.tex:478-484`, repaired):
  `forall_isCoKasch_iff_isArtinianRing_and_isRightHRing_of_isSemilocalRing`,
  `forall_isCoKasch_iff_isArtinianRing_and_isHRing_of_commRing`.
* Corollary 3.6 (`main.tex:496`): `forall_isCoKasch_iff_isLeftPerfect_of_isLocalRing_op`.

## Formalization Notes

* Corollary 3.5 (`main.tex:478-484`) asserts that every right Noetherian right max-ring is right
  Artinian, which fails for simple Noetherian $V$-domains (see
  `Papers/arxiv_2409_04059/NoetherianCounterexample.lean` and `README.md#formalization-notes`). We
  prove both
  repaired equivalences: under an additional semilocality hypothesis and in the commutative case.
-/

public section

universe u v w t₁ t₂

namespace Papers.arxiv_2409_04059

section Prop3_1

private lemma exists_nonzero_hom_simple_of_ne_zero {A : Type u} {M : Type v} [Ring A]
    [AddCommGroup M] [Module A M] {x : M} (hx : x ≠ 0) :
    ∃ (𝔪 : Ideal A) (_ : 𝔪.IsMaximal) (f : Submodule.span A {x} →ₗ[A] (A ⧸ 𝔪)),
      f ⟨x, Submodule.mem_span_singleton_self x⟩ ≠ 0 := by
  let φ : A →ₗ[A] M := LinearMap.toSpanSingleton A M x
  have hker_ne : LinearMap.ker φ ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ LinearMap.ker φ := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at h1
    exact hx h1
  obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal (LinearMap.ker φ) hker_ne
  let rφ : (A ⧸ LinearMap.ker φ) ≃ₗ[A] LinearMap.range φ := φ.quotKerEquivRange
  have hrange : LinearMap.range φ = Submodule.span A {x} := by
    ext y
    simp [φ, LinearMap.mem_range, Submodule.mem_span_singleton, LinearMap.toSpanSingleton_apply]
  let e : Submodule.span A {x} ≃ₗ[A] (A ⧸ LinearMap.ker φ) :=
    (LinearEquiv.ofEq _ _ hrange.symm).trans rφ.symm
  let q : (A ⧸ LinearMap.ker φ) →ₗ[A] (A ⧸ 𝔪) := Submodule.mapQ _ _ LinearMap.id hle
  refine ⟨𝔪, hmax, q ∘ₗ e.toLinearMap, fun h0 ↦ ?_⟩
  have hx_mem : x ∈ LinearMap.range φ := ⟨1, by simp [φ]⟩
  have he1 : e ⟨x, Submodule.mem_span_singleton_self x⟩ = (LinearMap.ker φ).mkQ 1 := by
    apply rφ.injective
    apply Subtype.ext
    simp [e, rφ, φ]
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, he1] at h0
  change 𝔪.mkQ 1 = 0 at h0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  exact hmax.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 h0 isUnit_one)

/-- Every nontrivial co-Kasch module has a maximal submodule. -/
theorem IsCoKasch.exists_coatom {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module R M] [Nontrivial M] (hM : IsCoKasch R M) :
    ∃ K : Submodule R M, IsCoatom K := by
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  obtain ⟨𝔪, hmax, f, hf⟩ := exists_nonzero_hom_simple_of_ne_zero (A := R) hx
  have : IsSimpleModule R (R ⧸ 𝔪) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hmax)
  have hf_ne : Nontrivial (Submodule.span R {x} →ₗ[R] (R ⧸ 𝔪)) :=
    ⟨⟨f, 0, fun h ↦ hf (by
      simpa using LinearMap.congr_fun h ⟨x, Submodule.mem_span_singleton_self x⟩)⟩⟩
  have h13 : IsCoKasch R M ↔ ∀ (m : M) (S : Type u) [AddCommGroup S] [Module R S],
      IsSimpleModule R S → Nontrivial (Submodule.span R {m} →ₗ[R] S) → Nontrivial (M →ₗ[R] S) :=
    (isCoKasch_tfae (R := R) (M := M)).out 1 3
  have hhom : Nontrivial (M →ₗ[R] (R ⧸ 𝔪)) :=
    h13.mp hM x (R ⧸ 𝔪) inferInstance hf_ne
  obtain ⟨g, hg⟩ := exists_ne (0 : M →ₗ[R] (R ⧸ 𝔪))
  exact ⟨LinearMap.ker g, LinearMap.isCoatom_ker_of_surjective (LinearMap.surjective_of_ne_zero hg)⟩

/-- **Proposition 3.1(1)**: Every nonzero co-Kasch module `M` satisfies `Module.jacobson R M ≠ ⊤`
(in particular, for right `R`-modules via `Rᵐᵒᵖ`). -/
theorem IsCoKasch.jacobson_ne_top {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module R M] [Nontrivial M] (hM : IsCoKasch R M) :
    Module.jacobson R M ≠ ⊤ := by
  obtain ⟨K, hK⟩ := hM.exists_coatom
  exact ne_of_lt (lt_of_le_of_lt (sInf_le hK) hK.lt_top)

/-- Over any (not necessarily commutative) local ring `R`, `Ring.jacobson R` is maximal as a left
ideal. -/
theorem isMaximal_ringJacobson_of_isLocalRing {R : Type u} [Ring R] [IsLocalRing R] :
    (Ring.jacobson R).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ ?_, fun I x hJI hxJ hxI ↦ ?_⟩
  · exact (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mp h1) isUnit_one
  · have hu : IsUnit x := not_not.mp fun hnu ↦
      hxJ (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hnu)
    exact (Ideal.eq_top_iff_one I).mp (Ideal.eq_top_of_isUnit_mem I hxI hu)

private lemma exists_linearEquiv_quot_jacobson_of_isLocalRing {R : Type u} [Ring R] [IsLocalRing R]
    (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    Nonempty (S ≃ₗ[R] (R ⧸ Ring.jacobson R)) := by
  obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule R S)
  have hle : Ring.jacobson R ≤ 𝔪 := Ring.jacobson_le_of_isMaximal 𝔪
  have heq : Ring.jacobson R = 𝔪 :=
    isMaximal_ringJacobson_of_isLocalRing.eq_of_le h𝔪.ne_top hle
  exact ⟨e.trans (Submodule.quotEquivOfEq (𝔪 : Submodule R R) (Ring.jacobson R : Submodule R R)
    (congrArg (fun I : Ideal R ↦ (I : Submodule R R)) heq.symm))⟩

/-- Over any (not necessarily commutative) local ring `R`, any two simple left `R`-modules are
linearly equivalent. -/
theorem IsLocalRing.nonempty_linearEquiv_of_isSimpleModule {R : Type u} [Ring R] [IsLocalRing R]
    (S₁ : Type v) (S₂ : Type w) [AddCommGroup S₁] [Module R S₁] [IsSimpleModule R S₁]
    [AddCommGroup S₂] [Module R S₂] [IsSimpleModule R S₂] :
    Nonempty (S₁ ≃ₗ[R] S₂) := by
  obtain ⟨e₁⟩ := exists_linearEquiv_quot_jacobson_of_isLocalRing (R := R) S₁
  obtain ⟨e₂⟩ := exists_linearEquiv_quot_jacobson_of_isLocalRing (R := R) S₂
  exact ⟨e₁.trans e₂.symm⟩

/-- **Proposition 3.1(2)** (general local ring): over a (not necessarily commutative) local ring
`R`, a nonzero left `R`-module `M` is co-Kasch if and only if `Module.jacobson R M ≠ ⊤`. -/
theorem isCoKasch_iff_jacobson_ne_top_of_isLocalRing {R : Type u} {M : Type v} [Ring R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [Nontrivial M] :
    IsCoKasch R M ↔ Module.jacobson R M ≠ ⊤ := by
  refine ⟨fun hM ↦ hM.jacobson_ne_top, fun hne ↦ isCoKasch_iff.mpr fun K S _ ↦ ?_⟩
  have hne_set : ({m : Submodule R M | IsCoatom m}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    apply hne
    change sInf {m : Submodule R M | IsCoatom m} = ⊤
    rw [hempty, sInf_empty]
  obtain ⟨L, hL⟩ := hne_set
  have : IsSimpleModule R (M ⧸ L) := isSimpleModule_iff_isCoatom.mpr hL
  obtain ⟨e⟩ := IsLocalRing.nonempty_linearEquiv_of_isSimpleModule (R := R) (M ⧸ L) S
  exact ⟨e.toLinearMap ∘ₗ L.mkQ, e.surjective.comp L.mkQ_surjective⟩

/-- **Proposition 3.1(2)** for right `R`-modules over a local ring `R`. -/
theorem isCoKasch_op_iff_jacobson_ne_top_of_isLocalRing {R : Type u} {M : Type v} [Ring R]
    [IsLocalRing R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [Nontrivial M] :
    IsCoKasch Rᵐᵒᵖ M ↔ Module.jacobson Rᵐᵒᵖ M ≠ ⊤ :=
  isCoKasch_iff_jacobson_ne_top_of_isLocalRing

/-- Every local ring is a left $H$-ring. -/
theorem IsLocalRing.isHRing {R : Type u} [Ring R] [IsLocalRing R] : IsHRing R := by
  rw [isHRing_def]
  intro S₁ S₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne
  exact False.elim (hne.false (IsLocalRing.nonempty_linearEquiv_of_isSimpleModule S₁ S₂).some)

/-- Every local ring is a right $H$-ring. -/
theorem IsLocalRing.isRightHRing {R : Type u} [Ring R] [IsLocalRing R] : IsRightHRing R := by
  rw [isRightHRing_iff]
  exact IsLocalRing.isHRing

/-- **Proposition 3.1(3)** (left): if every left `A`-module in `Type u` is co-Kasch, then `A` is a
left max-ring. -/
theorem isMaxRing_of_forall_isCoKasch {A : Type u} [Ring A]
    (h : ∀ (M : Type u) [AddCommGroup M] [Module A M], IsCoKasch A M) :
    IsMaxRing A := by
  rw [isMaxRing_def]
  intro M _ _ _
  exact (h M).exists_coatom

/-- **Proposition 3.1(3)**: if every right `R`-module in `Type u` is co-Kasch, then `R` is a right
max-ring. -/
theorem isRightMaxRing_of_forall_isCoKasch {R : Type u} [Ring R]
    (h : ∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M], IsCoKasch Rᵐᵒᵖ M) :
    IsRightMaxRing R := by
  rw [isRightMaxRing_iff]
  exact isMaxRing_of_forall_isCoKasch h

/-- **Universe-polymorphic max-ring maximal submodule**: if `A : Type u` is a left max-ring, then
every nontrivial left `A`-module `M : Type v` in an arbitrary universe has a maximal submodule. -/
theorem IsMaxRing.exists_coatom {A : Type u} [Ring A] (hA : IsMaxRing A) (M : Type v)
    [AddCommGroup M] [Module A M] [Nontrivial M] :
    ∃ K : Submodule A M, IsCoatom K := by
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  obtain ⟨𝔪, hmax, f, hf⟩ := exists_nonzero_hom_simple_of_ne_zero (A := A) hx
  have : IsSimpleModule A (A ⧸ 𝔪) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hmax)
  obtain ⟨E, _, _, i, hi⟩ := TauCeti.exists_isInjectiveEnvelope (R := A) (M := A ⧸ 𝔪)
  have : Module.Injective A E := hi.moduleInjective
  obtain ⟨g, hg⟩ := Module.Injective.extension_property A E (Submodule.span A {x}) M
    (Submodule.span A {x}).subtype Subtype.val_injective (i ∘ₗ f)
  have hgx : g x ≠ 0 := by
    have h1 : g x = i (f ⟨x, Submodule.mem_span_singleton_self x⟩) :=
      LinearMap.congr_fun hg ⟨x, Submodule.mem_span_singleton_self x⟩
    rw [h1]
    exact fun h0 ↦ hf (hi.injective (h0.trans (map_zero i).symm))
  have hnt : Nontrivial (LinearMap.range g) :=
    ⟨⟨g x, LinearMap.mem_range_self g x⟩, 0, fun h ↦ hgx (congrArg Subtype.val h)⟩
  rw [isMaxRing_def] at hA
  obtain ⟨K, hK⟩ := hA (LinearMap.range g)
  exact ⟨K.comap g.rangeRestrict, (Submodule.isCoatom_comap_iff g.surjective_rangeRestrict).mpr hK⟩

/-- Universe-polymorphic right-module version of `IsMaxRing.exists_coatom`. -/
theorem IsRightMaxRing.exists_coatom {R : Type u} [Ring R] (hR : IsRightMaxRing R) (M : Type v)
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [Nontrivial M] :
    ∃ K : Submodule Rᵐᵒᵖ M, IsCoatom K := by
  rw [isRightMaxRing_iff] at hR
  exact IsMaxRing.exists_coatom hR M

/-- Every nontrivial module `M : Type v` over a left max-ring `A : Type u` satisfies
`Module.jacobson A M ≠ ⊤`. -/
theorem IsMaxRing.jacobson_ne_top {A : Type u} [Ring A] (hA : IsMaxRing A) (M : Type v)
    [AddCommGroup M] [Module A M] [Nontrivial M] :
    Module.jacobson A M ≠ ⊤ := by
  obtain ⟨K, hK⟩ := hA.exists_coatom M
  exact ne_of_lt (lt_of_le_of_lt (sInf_le hK) hK.lt_top)

/-- Every nontrivial right `R`-module `M : Type v` over a right max-ring `R : Type u` satisfies
`Module.jacobson Rᵐᵒᵖ M ≠ ⊤`. -/
theorem IsRightMaxRing.jacobson_ne_top {R : Type u} [Ring R] (hR : IsRightMaxRing R) (M : Type v)
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [Nontrivial M] :
    Module.jacobson Rᵐᵒᵖ M ≠ ⊤ := by
  rw [isRightMaxRing_iff] at hR
  exact IsMaxRing.jacobson_ne_top hR M

/-- **Universe-polymorphic $H$-ring property**: if `A : Type u` is a left $H$-ring, then
injective envelopes of nonisomorphic simple `A`-modules in arbitrary universes `v, w, t₁, t₂` admit
only the zero homomorphism between them. -/
theorem IsHRing.subsingleton_linearMap {A : Type u} [Ring A] (hA : IsHRing A)
    {S₁ : Type v} {S₂ : Type w} {E₁ : Type t₁} {E₂ : Type t₂}
    [AddCommGroup S₁] [Module A S₁] [IsSimpleModule A S₁]
    [AddCommGroup S₂] [Module A S₂] [IsSimpleModule A S₂]
    [AddCommGroup E₁] [Module A E₁] [AddCommGroup E₂] [Module A E₂]
    {i₁ : S₁ →ₗ[A] E₁} {i₂ : S₂ →ₗ[A] E₂}
    (hi₁ : TauCeti.IsInjectiveEnvelope i₁) (hi₂ : TauCeti.IsInjectiveEnvelope i₂)
    (hne : IsEmpty (S₁ ≃ₗ[A] S₂)) :
    Subsingleton (E₁ →ₗ[A] E₂) := by
  refine subsingleton_iff.mpr fun f₁ f₂ ↦ ?_
  suffices hzero : ∀ f : E₁ →ₗ[A] E₂, f = 0 by exact (hzero f₁).trans (hzero f₂).symm
  intro f
  obtain ⟨𝔪₁, h𝔪₁, ⟨e₁⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule A S₁)
  obtain ⟨𝔪₂, h𝔪₂, ⟨e₂⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule A S₂)
  have : IsSimpleModule A (A ⧸ 𝔪₁) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp h𝔪₁)
  have : IsSimpleModule A (A ⧸ 𝔪₂) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp h𝔪₂)
  obtain ⟨E₁', _, _, j₁, hj₁⟩ := TauCeti.exists_isInjectiveEnvelope (R := A) (M := A ⧸ 𝔪₁)
  obtain ⟨E₂', _, _, j₂, hj₂⟩ := TauCeti.exists_isInjectiveEnvelope (R := A) (M := A ⧸ 𝔪₂)
  have : Module.Injective A E₁' := hj₁.moduleInjective
  have : Module.Injective A E₂' := hj₂.moduleInjective
  obtain ⟨p₁, hp₁⟩ := Module.Injective.extension_property A E₁' S₁ E₁
    i₁ hi₁.injective (j₁ ∘ₗ e₁.toLinearMap)
  obtain ⟨p₂, hp₂⟩ := Module.Injective.extension_property A E₂' S₂ E₂
    i₂ hi₂.injective (j₂ ∘ₗ e₂.toLinearMap)
  have hp₁_inj : Function.Injective p₁ :=
    hi₁.isEssential_range.injective_of_injective_comp
      (by rw [hp₁]; exact hj₁.injective.comp e₁.injective)
  have hp₂_inj : Function.Injective p₂ :=
    hi₂.isEssential_range.injective_of_injective_comp
      (by rw [hp₂]; exact hj₂.injective.comp e₂.injective)
  obtain ⟨g, hg⟩ := Module.Injective.extension_property A E₂' E₁ E₁'
    p₁ hp₁_inj (p₂ ∘ₗ f)
  have hne' : IsEmpty ((A ⧸ 𝔪₁) ≃ₗ[A] (A ⧸ 𝔪₂)) :=
    ⟨fun e ↦ hne.false (e₁.trans (e.trans e₂.symm))⟩
  rw [isHRing_def] at hA
  have : Subsingleton (E₁' →ₗ[A] E₂') := hA hj₁ hj₂ hne'
  have hg0 : g = 0 := Subsingleton.elim g 0
  have hcomp : p₂ ∘ₗ f = 0 := by rw [← hg, hg0, LinearMap.zero_comp]
  exact LinearMap.ext fun x ↦ hp₂_inj (by simpa using LinearMap.congr_fun hcomp x)

/-- Universe-polymorphic right-$H$-ring property. -/
theorem IsRightHRing.subsingleton_linearMap {R : Type u} [Ring R] (hR : IsRightHRing R)
    {S₁ : Type v} {S₂ : Type w} {E₁ : Type t₁} {E₂ : Type t₂}
    [AddCommGroup S₁] [Module Rᵐᵒᵖ S₁] [IsSimpleModule Rᵐᵒᵖ S₁]
    [AddCommGroup S₂] [Module Rᵐᵒᵖ S₂] [IsSimpleModule Rᵐᵒᵖ S₂]
    [AddCommGroup E₁] [Module Rᵐᵒᵖ E₁] [AddCommGroup E₂] [Module Rᵐᵒᵖ E₂]
    {i₁ : S₁ →ₗ[Rᵐᵒᵖ] E₁} {i₂ : S₂ →ₗ[Rᵐᵒᵖ] E₂}
    (hi₁ : TauCeti.IsInjectiveEnvelope i₁) (hi₂ : TauCeti.IsInjectiveEnvelope i₂)
    (hne : IsEmpty (S₁ ≃ₗ[Rᵐᵒᵖ] S₂)) :
    Subsingleton (E₁ →ₗ[Rᵐᵒᵖ] E₂) := by
  rw [isRightHRing_iff] at hR
  exact IsHRing.subsingleton_linearMap hR hi₁ hi₂ hne

end Prop3_1

section Thm3_2

/-- **Theorem 3.2 `(1) ⇒ (2)`** (left): over a left $H$-ring and left max-ring `A`, every left
`A`-module in any universe `v` is co-Kasch. -/
theorem forall_isCoKasch_of_isHRing_of_isMaxRing {A : Type u} [Ring A]
    (hH : IsHRing A) (hmax : IsMaxRing A) :
    ∀ (M : Type v) [AddCommGroup M] [Module A M], IsCoKasch A M := by
  intro M _ _
  refine isCoKasch_iff.mpr fun K S _ ↦ ?_
  obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule A S)
  have : IsSimpleModule A (A ⧸ 𝔪) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp h𝔪)
  obtain ⟨E, _, _, i, hi⟩ := TauCeti.exists_isInjectiveEnvelope (R := A) (M := A ⧸ 𝔪)
  have : Module.Injective A E := hi.moduleInjective
  obtain ⟨g, hg⟩ := Module.Injective.extension_property A E S (M ⧸ K)
    S.subtype Subtype.val_injective (i ∘ₗ e.toLinearMap)
  let gpi : M →ₗ[A] E := g ∘ₗ K.mkQ
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  obtain ⟨m, hm⟩ := K.mkQ_surjective s.1
  have hm_ne : gpi m ≠ 0 := by
    have h1 : gpi m = i (e s) := by
      change g (K.mkQ m) = i (e s)
      rw [hm]
      exact LinearMap.congr_fun hg s
    rw [h1]
    exact fun h0 ↦ hs (e.injective ((hi.injective (h0.trans (map_zero i).symm)).trans
      (map_zero e).symm))
  have hnt : Nontrivial (LinearMap.range gpi) :=
    ⟨⟨gpi m, LinearMap.mem_range_self gpi m⟩, 0, fun h ↦ hm_ne (congrArg Subtype.val h)⟩
  rw [isMaxRing_def] at hmax
  obtain ⟨L, hL⟩ := hmax (LinearMap.range gpi)
  let X := LinearMap.range gpi ⧸ L
  have : IsSimpleModule A X := isSimpleModule_iff_isCoatom.mpr hL
  obtain ⟨E', _, _, j, hj⟩ := TauCeti.exists_isInjectiveEnvelope (R := A) (M := X)
  have : Module.Injective A E' := hj.moduleInjective
  obtain ⟨h, hh⟩ := Module.Injective.extension_property A E' (LinearMap.range gpi) E
    (LinearMap.range gpi).subtype Subtype.val_injective (j ∘ₗ L.mkQ)
  have hh_ne : h ≠ 0 := by
    intro h0
    have hcomp : j ∘ₗ L.mkQ = 0 := by rw [← hh, h0, LinearMap.zero_comp]
    have hj0 : j = 0 := LinearMap.ext fun x ↦ by
      obtain ⟨y, rfl⟩ := L.mkQ_surjective x
      exact LinearMap.congr_fun hcomp y
    have : Nontrivial X := IsSimpleModule.nontrivial A X
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    exact hx (hj.injective (by simp [hj0]))
  have hnonempty : Nonempty ((A ⧸ 𝔪) ≃ₗ[A] X) := by
    by_contra hempty
    have hne : IsEmpty ((A ⧸ 𝔪) ≃ₗ[A] X) := ⟨fun iso ↦ hempty ⟨iso⟩⟩
    rw [isHRing_def] at hH
    have : Subsingleton (E →ₗ[A] E') := hH hi hj hne
    exact hh_ne (Subsingleton.elim h 0)
  obtain ⟨eX⟩ := hnonempty
  refine ⟨e.symm.toLinearMap ∘ₗ eX.symm.toLinearMap ∘ₗ L.mkQ ∘ₗ gpi.rangeRestrict, ?_⟩
  exact e.symm.surjective.comp
    (eX.symm.surjective.comp (L.mkQ_surjective.comp gpi.surjective_rangeRestrict))

/-- **Theorem 3.2 `(1) ⇒ (2)`**: over a right $H$-ring and right max-ring `R`, every right
`R`-module in any universe `v` is co-Kasch. -/
theorem forall_isCoKasch_of_isRightHRing_of_isRightMaxRing {R : Type u} [Ring R]
    (hH : IsRightHRing R) (hmax : IsRightMaxRing R) :
    ∀ (M : Type v) [AddCommGroup M] [Module Rᵐᵒᵖ M], IsCoKasch Rᵐᵒᵖ M := by
  rw [isRightHRing_iff] at hH
  rw [isRightMaxRing_iff] at hmax
  exact forall_isCoKasch_of_isHRing_of_isMaxRing hH hmax

/-- **Theorem 3.2 `(2) ⇔ (3) ⇔ (4) ⇔ (5)`** (left `A`-modules). -/
theorem all_left_modules_isCoKasch_tfae (A : Type u) [Ring A] :
    List.TFAE [
      ∀ (M : Type u) [AddCommGroup M] [Module A M], IsCoKasch A M,
      ∀ {M : Type u} [AddCommGroup M] [Module A M] [IsCoKasch A M] (K : Submodule A M),
        IsCoKasch A (M ⧸ K),
      ∀ {M : Type u} [AddCommGroup M] [Module A M] [IsCoKasch A M] (N : Submodule A M),
        IsCoKasch A N,
      ∀ {M₁ M₂ : Type u} [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂],
        IsCoKasch A (M₁ × M₂) → IsCoKasch A M₁
    ] := by
  tfae_have 1 → 2 := fun h M _ _ _ K ↦ h (M ⧸ K)
  tfae_have 1 → 3 := fun h M _ _ _ N ↦ h N
  tfae_have 2 → 4 := fun h M₁ M₂ _ _ _ _ _ ↦ by
    have hq : IsCoKasch A ((M₁ × M₂) ⧸ LinearMap.ker (LinearMap.fst A M₁ M₂)) :=
      h (LinearMap.ker (LinearMap.fst A M₁ M₂))
    let e := (LinearMap.fst A M₁ M₂).quotKerEquivOfSurjective LinearMap.fst_surjective
    exact (isCoKasch_congr e).mp hq
  tfae_have 3 → 4 := fun h M₁ M₂ _ _ _ _ _ ↦ by
    have hs : IsCoKasch A (LinearMap.range (LinearMap.inl A M₁ M₂)) :=
      h (LinearMap.range (LinearMap.inl A M₁ M₂))
    let e := LinearEquiv.ofInjective (LinearMap.inl A M₁ M₂) LinearMap.inl_injective
    exact (isCoKasch_congr e.symm).mp hs
  tfae_have 4 → 1 := fun h M _ _ ↦ h (M₂ := A) (IsCoKasch.prod_ring M)
  tfae_finish

/-- **Theorem 3.2 `(2) ⇔ (3) ⇔ (4) ⇔ (5)`** (right `R`-modules): for any ring `R : Type u`,
every right `R`-module in `Type u` is co-Kasch iff right co-Kasch modules are closed under factor
modules iff under submodules iff under direct summands. -/
theorem all_modules_isCoKasch_tfae (R : Type u) [Ring R] :
    List.TFAE [
      ∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M], IsCoKasch Rᵐᵒᵖ M,
      ∀ {M : Type u} [AddCommGroup M] [Module Rᵐᵒᵖ M] [IsCoKasch Rᵐᵒᵖ M]
        (K : Submodule Rᵐᵒᵖ M), IsCoKasch Rᵐᵒᵖ (M ⧸ K),
      ∀ {M : Type u} [AddCommGroup M] [Module Rᵐᵒᵖ M] [IsCoKasch Rᵐᵒᵖ M]
        (N : Submodule Rᵐᵒᵖ M), IsCoKasch Rᵐᵒᵖ N,
      ∀ {M₁ M₂ : Type u} [AddCommGroup M₁] [Module Rᵐᵒᵖ M₁]
        [AddCommGroup M₂] [Module Rᵐᵒᵖ M₂], IsCoKasch Rᵐᵒᵖ (M₁ × M₂) → IsCoKasch Rᵐᵒᵖ M₁
    ] :=
  all_left_modules_isCoKasch_tfae Rᵐᵒᵖ

end Thm3_2

section Thm3_3

private lemma descending_chain_step {A : Type u} [Ring A]
    {S₁ S₂ C : Type u} [AddCommGroup S₁] [Module A S₁] [IsSimpleModule A S₁]
    [AddCommGroup S₂] [Module A S₂] [IsSimpleModule A S₂]
    [AddCommGroup C] [Module A C]
    (hCck : ∀ (T : Type u) [AddCommGroup T] [Module A T], IsSubfactor A C T → IsCoKasch A T)
    (hne : IsEmpty (S₁ ≃ₗ[A] S₂))
    {S₁' : Submodule A C} (hS₁'_iso : Nonempty (S₁ ≃ₗ[A] S₁'))
    (hS₁'_ess : TauCeti.IsEssential S₁')
    {An Kn : Submodule A C} (hSK : S₁' ≤ Kn) (hKA : Kn ≤ An)
    (φ : An →ₗ[A] S₂) (hφ_surj : Function.Surjective φ)
    (hφ_ker : LinearMap.ker φ = Kn.comap An.subtype) :
    ∃ (An1 Kn1 : Submodule A C) (_ : Kn1 < Kn) (_ : S₁' ≤ Kn1) (_ : Kn1 ≤ An1)
      (φ1 : An1 →ₗ[A] S₂),
      Function.Surjective φ1 ∧ LinearMap.ker φ1 = Kn1.comap An1.subtype := by
  have hKn : IsCoKasch A Kn := hCck Kn (isSubfactor_submodule Kn)
  obtain ⟨e₁⟩ := hS₁'_iso
  let S₁K : Submodule A Kn := S₁'.comap Kn.subtype
  have hS₁K_iso : Nonempty (S₁K ≃ₗ[A] S₁) := by
    let eK : S₁' ≃ₗ[A] S₁K :=
      { toFun := fun x ↦ ⟨⟨x.1, hSK x.2⟩, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact ⟨eK.symm.trans e₁.symm⟩
  have hS₁_sub_K : IsSubfactor A Kn S₁ :=
    (isSubfactor_submodule S₁K).congr_right hS₁K_iso.some
  obtain ⟨g, hg_surj⟩ := hKn.exists_surjective_of_isSubfactor hS₁_sub_K
  let Kn1 : Submodule A C := (LinearMap.ker g).map Kn.subtype
  have hKn1_le : Kn1 ≤ Kn := Submodule.map_subtype_le Kn (LinearMap.ker g)
  have hKn1_ne : Kn1 ≠ Kn := by
    intro heq
    have hker_top : LinearMap.ker g = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      have hx : x.1 ∈ Kn1 := by rw [heq]; exact x.2
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx
      exact (Subtype.ext hyx : y = x) ▸ hy
    have : Nontrivial S₁ := IsSimpleModule.nontrivial A S₁
    obtain ⟨s, hs⟩ := exists_ne (0 : S₁)
    obtain ⟨y, hy⟩ := hg_surj s
    have hy_ker : y ∈ LinearMap.ker g := hker_top ▸ Submodule.mem_top
    exact hs (hy.symm.trans (LinearMap.mem_ker.mp hy_ker))
  have hKn1_lt : Kn1 < Kn := lt_of_le_of_ne hKn1_le hKn1_ne
  let Kn1_A : Submodule A An := Kn1.comap An.subtype
  let Kn_A : Submodule A An := Kn.comap An.subtype
  let B := An ⧸ Kn1_A
  have hB : IsCoKasch A B := hCck B ((isSubfactor_submodule An).quotient Kn1_A)
  let Q : Submodule A B := Kn_A.map Kn1_A.mkQ
  let π : Kn →ₗ[A] Q :=
    { toFun := fun x ↦ ⟨Kn1_A.mkQ ⟨x.1, hKA x.2⟩, ⟨⟨x.1, hKA x.2⟩, x.2, rfl⟩⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add Kn1_A.mkQ ⟨x₁.1, hKA x₁.2⟩ ⟨x₂.1, hKA x₂.2⟩)
      map_smul' := fun r x ↦ Subtype.ext (map_smul Kn1_A.mkQ r ⟨x.1, hKA x.2⟩) }
  have hπ_surj : Function.Surjective π := by
    rintro ⟨b, ⟨y, hy, rfl⟩⟩
    exact ⟨⟨y.1, hy⟩, rfl⟩
  have hπ_ker : LinearMap.ker π = LinearMap.ker g := by
    ext x
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change Kn1_A.mkQ ⟨x.1, hKA x.2⟩ = 0 ↔ x ∈ LinearMap.ker g
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change x.1 ∈ Kn1 ↔ x ∈ LinearMap.ker g
    simp only [Kn1, Submodule.mem_map, Submodule.coe_subtype]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  let eQ : Q ≃ₗ[A] S₁ :=
    (π.quotKerEquivOfSurjective hπ_surj).symm.trans
      ((Submodule.quotEquivOfEq (LinearMap.ker π) (LinearMap.ker g) hπ_ker).trans
        (g.quotKerEquivOfSurjective hg_surj))
  have : IsSimpleModule A Q := IsSimpleModule.congr eQ
  have hS₁_sub_B : IsSubfactor A B S₁ := (isSubfactor_submodule Q).congr_right eQ
  obtain ⟨s, hs_surj⟩ := hB.exists_surjective_of_isSubfactor hS₁_sub_B
  have hsQ_ne : s ∘ₗ Q.subtype ≠ 0 := by
    intro hsQ0
    have hKn_ker : Kn_A ≤ LinearMap.ker (s ∘ₗ Kn1_A.mkQ) := fun x hx ↦ by
      have hq : Kn1_A.mkQ x ∈ Q := ⟨x, hx, rfl⟩
      exact congrArg (fun f : Q →ₗ[A] S₁ ↦ f ⟨Kn1_A.mkQ x, hq⟩) hsQ0
    let eS₂ : (An ⧸ Kn_A) ≃ₗ[A] S₂ :=
      (Submodule.quotEquivOfEq Kn_A (LinearMap.ker φ) hφ_ker.symm).trans
        (φ.quotKerEquivOfSurjective hφ_surj)
    let u : S₂ →ₗ[A] S₁ :=
      (Kn_A.liftQ (s ∘ₗ Kn1_A.mkQ) hKn_ker) ∘ₗ eS₂.symm.toLinearMap
    have hu_ne : u ≠ 0 := by
      intro hu0
      have : Nontrivial S₁ := IsSimpleModule.nontrivial A S₁
      obtain ⟨z, hz⟩ := exists_ne (0 : S₁)
      obtain ⟨b, hb⟩ := hs_surj z
      obtain ⟨x, rfl⟩ := Kn1_A.mkQ_surjective b
      have hux : u (eS₂ (Kn_A.mkQ x)) = s (Kn1_A.mkQ x) := by
        simp only [u, LinearMap.comp_apply, LinearEquiv.coe_coe, eS₂.symm_apply_apply]
        rfl
      rw [hu0, LinearMap.zero_apply] at hux
      exact hz (hb.symm.trans hux.symm)
    have hbij := LinearMap.bijective_of_ne_zero (f := u) hu_ne
    exact hne.false (LinearEquiv.ofBijective u hbij).symm
  have hsQ_bij : Function.Bijective (s ∘ₗ Q.subtype) :=
    LinearMap.bijective_of_ne_zero (f := s ∘ₗ Q.subtype) hsQ_ne
  have hdisj : Q ⊓ LinearMap.ker s = ⊥ := eq_bot_iff.mpr fun b ⟨hbQ, hbs⟩ ↦ by
    have h0 : (s ∘ₗ Q.subtype) ⟨b, hbQ⟩ = 0 := hbs
    exact congrArg Subtype.val (hsQ_bij.1 (h0.trans (map_zero _).symm))
  have hcodisj : Q ⊔ LinearMap.ker s = ⊤ := eq_top_iff.mpr fun b _ ↦ by
    obtain ⟨⟨q, hq⟩, hsq⟩ := hsQ_bij.2 (s b)
    have hbq : b - q ∈ LinearMap.ker s := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact hsq.symm
    have hadd : q + (b - q) = b := add_sub_cancel q b
    rw [← hadd]
    exact Submodule.add_mem_sup hq hbq
  let An1 : Submodule A C := ((LinearMap.ker s).comap Kn1_A.mkQ).map An.subtype
  have hAn1_le : An1 ≤ An := Submodule.map_subtype_le An _
  have hKn1_An1 : Kn1 ≤ An1 := fun x hx ↦ by
    have hxA : x ∈ An := hKA (hKn1_le hx)
    refine ⟨⟨x, hxA⟩, ?_, rfl⟩
    change s (Kn1_A.mkQ ⟨x, hxA⟩) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Kn1_A).mpr hx, map_zero]
  have hinf : An1 ⊓ Kn = Kn1 := by
    refine le_antisymm (fun x ⟨⟨a, ha, hax⟩, hxK⟩ ↦ ?_) (le_inf hKn1_An1 hKn1_le)
    subst hax
    have ha_s : Kn1_A.mkQ a ∈ LinearMap.ker s := ha
    have ha_Q : Kn1_A.mkQ a ∈ Q := ⟨a, hxK, rfl⟩
    have h0 : Kn1_A.mkQ a = 0 :=
      (Submodule.mem_bot A).mp (hdisj ▸ ⟨ha_Q, ha_s⟩)
    exact (Submodule.Quotient.mk_eq_zero Kn1_A).mp h0
  have hsup : An1 ⊔ Kn = An := by
    refine le_antisymm (sup_le hAn1_le hKA) fun x hxA ↦ ?_
    have hmk : Kn1_A.mkQ ⟨x, hxA⟩ ∈ Q ⊔ LinearMap.ker s := hcodisj ▸ Submodule.mem_top
    obtain ⟨q, hqQ, k, hk_s, hqk⟩ := Submodule.mem_sup.mp hmk
    obtain ⟨y, hyK, rfl⟩ := hqQ
    have hsub_s : Kn1_A.mkQ (⟨x, hxA⟩ - y) ∈ LinearMap.ker s := by
      rw [map_sub, ← hqk, add_sub_cancel_left]
      exact hk_s
    have hx_sub : x - y.1 ∈ An1 := ⟨⟨x, hxA⟩ - y, hsub_s, rfl⟩
    have hy_K : y.1 ∈ Kn := hyK
    have hadd : (x - y.1) + y.1 = x := sub_add_cancel x y.1
    rw [← hadd]
    exact Submodule.add_mem_sup hx_sub hy_K
  have hS₁'_le : S₁' ≤ Kn1 := by
    by_contra hnot
    have hS₁'_atom : IsAtom S₁' := isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr e₁.symm)
    have hinf_lt : S₁' ⊓ Kn1 < S₁' := lt_of_le_of_ne inf_le_left fun heq ↦
      hnot (heq ▸ inf_le_right)
    have hKn1_bot : Kn1 = ⊥ :=
      TauCeti.isEssential_iff.mp hS₁'_ess _ (hS₁'_atom.2 _ hinf_lt)
    have hAn1_disj : S₁' ⊓ An1 = ⊥ := by
      rw [inf_comm]
      have h1 : An1 ⊓ S₁' ≤ An1 ⊓ Kn := inf_le_inf_left An1 hSK
      rw [hinf, hKn1_bot] at h1
      exact le_bot_iff.mp h1
    have hAn1_bot : An1 = ⊥ := TauCeti.isEssential_iff.mp hS₁'_ess _ hAn1_disj
    have hAn_eq_Kn : An = Kn := by rw [← hsup, hAn1_bot, bot_sup_eq]
    have hker_top : LinearMap.ker φ = ⊤ := by
      rw [hφ_ker]
      exact eq_top_iff.mpr fun x _ ↦ hAn_eq_Kn ▸ x.2
    have : Nontrivial S₂ := IsSimpleModule.nontrivial A S₂
    obtain ⟨z, hz⟩ := exists_ne (0 : S₂)
    obtain ⟨x, hx⟩ := hφ_surj z
    have hx_ker : x ∈ LinearMap.ker φ := hker_top ▸ Submodule.mem_top
    exact hz (hx.symm.trans (LinearMap.mem_ker.mp hx_ker))
  let φ1 : An1 →ₗ[A] S₂ := φ ∘ₗ Submodule.inclusion hAn1_le
  have hφ1_surj : Function.Surjective φ1 := fun z ↦ by
    obtain ⟨⟨x, hxA⟩, hxz⟩ := hφ_surj z
    have hx_sup : x ∈ An1 ⊔ Kn := hsup ▸ hxA
    obtain ⟨a, ha, k, hk, rfl⟩ := Submodule.mem_sup.mp hx_sup
    have hk_ker : ⟨k, hKA hk⟩ ∈ LinearMap.ker φ := hφ_ker ▸ hk
    refine ⟨⟨a, ha⟩, ?_⟩
    change φ ⟨a, hAn1_le ha⟩ = z
    have hadd : (⟨a + k, hxA⟩ : An) = ⟨a, hAn1_le ha⟩ + ⟨k, hKA hk⟩ := rfl
    rw [← hxz, hadd, map_add, LinearMap.mem_ker.mp hk_ker, add_zero]
  have hφ1_ker : LinearMap.ker φ1 = Kn1.comap An1.subtype := by
    ext ⟨a, ha⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mem_comap, Submodule.coe_subtype]
    change φ ⟨a, hAn1_le ha⟩ = 0 ↔ a ∈ Kn1
    rw [← LinearMap.mem_ker, hφ_ker, Submodule.mem_comap, Submodule.coe_subtype]
    exact ⟨fun haK ↦ hinf ▸ (⟨ha, haK⟩ : a ∈ An1 ⊓ Kn), fun haK1 ↦ hKn1_le haK1⟩
  exact ⟨An1, Kn1, hKn1_lt, hS₁'_le, hKn1_An1, φ1, hφ1_surj, hφ1_ker⟩

/-- **Core Artinian descending-chain engine for Theorem 3.3 and Proposition 3.7** (left
`A`-modules): if for every injective envelope `i : S →ₗ[A] E` of a simple `A`-module and every
`a : E`, `Submodule.span A {a}` is Artinian and every subfactor of `Submodule.span A {a}` in
`Type u` is co-Kasch, then `A` is a left $H$-ring. -/
theorem isHRing_of_forall_cyclic_subfactor_isCoKasch {A : Type u} [Ring A]
    (h : ∀ ⦃S E : Type u⦄ [AddCommGroup S] [Module A S] [IsSimpleModule A S]
      [AddCommGroup E] [Module A E] {i : S →ₗ[A] E}, TauCeti.IsInjectiveEnvelope i →
      ∀ (a : E), IsArtinian A (Submodule.span A {a}) ∧
        ∀ (T : Type u) [AddCommGroup T] [Module A T],
          IsSubfactor A (Submodule.span A {a}) T → IsCoKasch A T) :
    IsHRing A := by
  classical
  rw [isHRing_def]
  intro S₁ S₂ E₁ E₂ _ _ _ _ _ _ _ _ _ _ i₁ i₂ hi₁ hi₂ hne
  by_contra hnot_sub
  rw [not_subsingleton_iff_nontrivial] at hnot_sub
  obtain ⟨f₁, f₂, hf_ne⟩ := hnot_sub
  let f : E₁ →ₗ[A] E₂ := f₁ - f₂
  have hf0 : f ≠ 0 := sub_ne_zero.mpr hf_ne
  obtain ⟨x, hx⟩ : ∃ x : E₁, f x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf0 (LinearMap.ext hall)
  obtain ⟨r, hrf_mem, hrf_ne⟩ :=
    TauCeti.isEssential_iff_forall_exists_smul.mp hi₂.isEssential_range (f x) hx
  let a₁ : E₁ := r • x
  have hfa₁_mem : f a₁ ∈ LinearMap.range i₂ := by simpa [a₁] using hrf_mem
  have hfa₁_ne : f a₁ ≠ 0 := by simpa [a₁] using hrf_ne
  let C : Submodule A E₁ := Submodule.span A {a₁}
  obtain ⟨hC_art, hC_ck⟩ := h hi₁ a₁
  have hC_ne : C ≠ ⊥ := fun hbot ↦ by
    have ha₁0 : a₁ = 0 := (Submodule.mem_bot A).mp (hbot ▸ Submodule.mem_span_singleton_self a₁)
    exact hfa₁_ne (ha₁0 ▸ map_zero f)
  let R₁ : Submodule A E₁ := LinearMap.range i₁
  have hR₁_ess : TauCeti.IsEssential R₁ := hi₁.isEssential_range
  have hR₁C_ne : R₁ ⊓ C ≠ ⊥ := fun hdisj ↦ hC_ne (TauCeti.isEssential_iff.mp hR₁_ess C hdisj)
  let eR₁ : S₁ ≃ₗ[A] R₁ := LinearEquiv.ofInjective i₁ hi₁.injective
  have hR₁_simple : IsSimpleModule A R₁ := IsSimpleModule.congr eR₁.symm
  have hR₁_atom : IsAtom R₁ := isSimpleModule_iff_isAtom.mp hR₁_simple
  have hR₁_le_C : R₁ ≤ C := by
    by_contra hnot
    have hlt : R₁ ⊓ C < R₁ := lt_of_le_of_ne inf_le_left fun heq ↦ hnot (heq ▸ inf_le_right)
    exact hR₁C_ne (hR₁_atom.2 _ hlt)
  let S₁' : Submodule A C := R₁.comap C.subtype
  let e₁ : S₁ ≃ₗ[A] S₁' :=
    { toFun := fun s ↦ ⟨⟨i₁ s, hR₁_le_C ⟨s, rfl⟩⟩, ⟨s, rfl⟩⟩
      invFun := fun y ↦ eR₁.symm ⟨y.1.1, y.2⟩
      left_inv := fun s ↦ eR₁.symm_apply_apply s
      right_inv := fun y ↦ Subtype.ext (Subtype.ext
        (congrArg (Subtype.val : R₁ → E₁) (eR₁.apply_symm_apply ⟨y.1.1, y.2⟩)))
      map_add' := fun s t ↦ Subtype.ext (Subtype.ext (map_add i₁ s t))
      map_smul' := fun r s ↦ Subtype.ext (Subtype.ext (map_smul i₁ r s)) }
  have hS₁'_ess : TauCeti.IsEssential S₁' := hR₁_ess.comap C.subtype
  have hS₁'_simple : IsSimpleModule A S₁' := IsSimpleModule.congr e₁.symm
  have hfC : ∀ y : C, f y.1 ∈ LinearMap.range i₂ := fun ⟨y, hy⟩ ↦ by
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul]
    exact (LinearMap.range i₂).smul_mem s hfa₁_mem
  let eR₂ : S₂ ≃ₗ[A] LinearMap.range i₂ := LinearEquiv.ofInjective i₂ hi₂.injective
  let f₀ : C →ₗ[A] S₂ := eR₂.symm.toLinearMap ∘ₗ (f.comp C.subtype).codRestrict _ hfC
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ hfa₁_ne <| by
    have h1 := LinearMap.congr_fun h0 ⟨a₁, Submodule.mem_span_singleton_self a₁⟩
    have h2 := congrArg (fun z : S₂ ↦ ((eR₂ z : LinearMap.range i₂) : E₂)) h1
    have h3 : ((eR₂ (f₀ ⟨a₁, Submodule.mem_span_singleton_self a₁⟩) : LinearMap.range i₂) : E₂) =
        f a₁ := by
      change ((eR₂ (eR₂.symm ⟨f a₁, _⟩) : LinearMap.range i₂) : E₂) = f a₁
      rw [eR₂.apply_symm_apply]
    rw [h3, LinearMap.zero_apply, map_zero, Submodule.coe_zero] at h2
    exact h2
  have hf₀_surj : Function.Surjective f₀ := LinearMap.surjective_of_ne_zero hf₀_ne
  have hS₁'_ker : S₁' ≤ LinearMap.ker f₀ := by
    have hcomp : f₀ ∘ₗ S₁'.subtype = 0 := by
      rcases LinearMap.bijective_or_eq_zero (f₀ ∘ₗ S₁'.subtype) with hbij | h0
      · exact False.elim (hne.false (e₁.trans (LinearEquiv.ofBijective _ hbij)))
      · exact h0
    intro y hy
    exact congrArg (fun g : S₁' →ₗ[A] S₂ ↦ g ⟨y, hy⟩) hcomp
  let State := Σ' (An Kn : Submodule A C) (_ : S₁' ≤ Kn) (_ : Kn ≤ An) (φ : An →ₗ[A] S₂),
    Function.Surjective φ ∧ LinearMap.ker φ = Kn.comap An.subtype
  let init : State :=
    ⟨⊤, LinearMap.ker f₀, hS₁'_ker, le_top,
      f₀ ∘ₗ (⊤ : Submodule A C).subtype,
      hf₀_surj.comp (fun y ↦ ⟨⟨y, Submodule.mem_top⟩, rfl⟩),
      by ext ⟨y, hy⟩; simp⟩
  let stepFn : ∀ s : State, Σ' s' : State, s'.2.1 < s.2.1 := fun s ↦
    let hstep := descending_chain_step hC_ck hne ⟨e₁⟩ hS₁'_ess s.2.2.1 s.2.2.2.1
      s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2
    let An1 := hstep.choose
    let Kn1 := hstep.choose_spec.choose
    let hspec := hstep.choose_spec.choose_spec
    ⟨⟨An1, Kn1, hspec.2.choose, hspec.2.choose_spec.choose,
      hspec.2.choose_spec.choose_spec.choose,
      hspec.2.choose_spec.choose_spec.choose_spec.1,
      hspec.2.choose_spec.choose_spec.choose_spec.2⟩, hspec.1⟩
  let seq : ℕ → State := Nat.rec init fun _ s ↦ (stepFn s).1
  let k : ℕ → Submodule A C := fun n ↦ (seq n).2.1
  have hlt : ∀ n : ℕ, k (n + 1) < k n := fun n ↦ (stepFn (seq n)).2
  have hanti : Antitone k := antitone_nat_of_succ_le fun n ↦ (hlt n).le
  let f_chain : ℕ →o (Submodule A C)ᵒᵈ := ⟨fun n ↦ OrderDual.toDual (k n), fun _ _ hmn ↦ hanti hmn⟩
  obtain ⟨N, hN⟩ := @IsArtinian.monotone_stabilizes A C _ _ _ hC_art f_chain
  have heq : k N = k (N + 1) := hN (N + 1) (Nat.le_succ N)
  exact (hlt N).ne heq.symm

/-- **Core Artinian descending-chain engine** (right `R`-modules): reused by `ArtinianAndCartan`. -/
theorem isRightHRing_of_forall_cyclic_subfactor_isCoKasch {R : Type u} [Ring R]
    (h : ∀ ⦃S E : Type u⦄ [AddCommGroup S] [Module Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S]
      [AddCommGroup E] [Module Rᵐᵒᵖ E] {i : S →ₗ[Rᵐᵒᵖ] E}, TauCeti.IsInjectiveEnvelope i →
      ∀ (a : E), IsArtinian Rᵐᵒᵖ (Submodule.span Rᵐᵒᵖ {a}) ∧
        ∀ (T : Type u) [AddCommGroup T] [Module Rᵐᵒᵖ T],
          IsSubfactor Rᵐᵒᵖ (Submodule.span Rᵐᵒᵖ {a}) T → IsCoKasch Rᵐᵒᵖ T) :
    IsRightHRing R := by
  rw [isRightHRing_iff]
  exact isHRing_of_forall_cyclic_subfactor_isCoKasch h

/-- If every subfactor of the injective envelope of every simple `A`-module is co-Kasch, then `A`
is a left max-ring (`(3) ⇒ IsMaxRing A` in Theorem 3.3). -/
theorem isMaxRing_of_forall_subfactor_isInjectiveEnvelope_isCoKasch {A : Type u} [Ring A]
    (h : ∀ ⦃S E : Type u⦄ [AddCommGroup S] [Module A S] [IsSimpleModule A S]
      [AddCommGroup E] [Module A E] {i : S →ₗ[A] E}, TauCeti.IsInjectiveEnvelope i →
      ∀ (T : Type u) [AddCommGroup T] [Module A T], IsSubfactor A E T → IsCoKasch A T) :
    IsMaxRing A := by
  rw [isMaxRing_def]
  intro M _ _ _
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  obtain ⟨𝔪, hmax, f, hf⟩ := exists_nonzero_hom_simple_of_ne_zero (A := A) hx
  have : IsSimpleModule A (A ⧸ 𝔪) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hmax)
  obtain ⟨E, _, _, i, hi⟩ := TauCeti.exists_isInjectiveEnvelope (R := A) (M := A ⧸ 𝔪)
  have : Module.Injective A E := hi.moduleInjective
  obtain ⟨g, hg⟩ := Module.Injective.extension_property A E (Submodule.span A {x}) M
    (Submodule.span A {x}).subtype Subtype.val_injective (i ∘ₗ f)
  have hgx : g x ≠ 0 := by
    have h1 : g x = i (f ⟨x, Submodule.mem_span_singleton_self x⟩) :=
      LinearMap.congr_fun hg ⟨x, Submodule.mem_span_singleton_self x⟩
    rw [h1]
    exact fun h0 ↦ hf (hi.injective (h0.trans (map_zero i).symm))
  have hnt : Nontrivial (LinearMap.range g) :=
    ⟨⟨g x, LinearMap.mem_range_self g x⟩, 0, fun h0 ↦ hgx (congrArg Subtype.val h0)⟩
  have hck : IsCoKasch A (LinearMap.range g) :=
    h hi (LinearMap.range g) (isSubfactor_submodule (LinearMap.range g))
  obtain ⟨K, hK⟩ := hck.exists_coatom
  exact ⟨K.comap g.rangeRestrict, (Submodule.isCoatom_comap_iff g.surjective_rangeRestrict).mpr hK⟩

/-- **Theorem 3.3** (left-module $(\diamond)$ characterization). -/
theorem satisfiesDiamond_tfae (A : Type u) [Ring A] (hD : SatisfiesDiamond A) :
    List.TFAE [
      IsHRing A ∧ IsMaxRing A,
      ∀ (M : Type u) [AddCommGroup M] [Module A M], IsCoKasch A M,
      ∀ ⦃S E : Type u⦄ [AddCommGroup S] [Module A S] [IsSimpleModule A S]
        [AddCommGroup E] [Module A E] {i : S →ₗ[A] E}, TauCeti.IsInjectiveEnvelope i →
        ∀ (T : Type u) [AddCommGroup T] [Module A T], IsSubfactor A E T → IsCoKasch A T
    ] := by
  tfae_have 1 → 2 := fun ⟨hH, hmax⟩ M _ _ ↦ forall_isCoKasch_of_isHRing_of_isMaxRing hH hmax M
  tfae_have 2 → 3 := fun h _ _ _ _ _ _ _ _ _ T _ _ _ ↦ h T
  tfae_have 3 → 1 := fun h ↦ by
    refine ⟨isHRing_of_forall_cyclic_subfactor_isCoKasch fun S E _ _ _ _ _ i hi a ↦ ?_,
      isMaxRing_of_forall_subfactor_isInjectiveEnvelope_isCoKasch h⟩
    rw [satisfiesDiamond_def] at hD
    have hArt := hD hi
    rw [isLocallyArtinian_def] at hArt
    exact ⟨hArt (Submodule.span A {a}) (Submodule.fg_span_singleton a),
      fun T _ _ hT ↦ h hi T (hT.of_submodule)⟩
  tfae_finish

/-- **Theorem 3.3**: for any ring `R : Type u` satisfying the right
$(\diamond)$ property, `IsRightHRing R ∧ IsRightMaxRing R`, every right `R`-module being co-Kasch,
and every subfactor of `E(S)` being co-Kasch for every simple right `R`-module `S` are
equivalent. -/
theorem satisfiesRightDiamond_tfae (R : Type u) [Ring R] (hD : SatisfiesRightDiamond R) :
    List.TFAE [
      IsRightHRing R ∧ IsRightMaxRing R,
      ∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M], IsCoKasch Rᵐᵒᵖ M,
      ∀ ⦃S E : Type u⦄ [AddCommGroup S] [Module Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S]
        [AddCommGroup E] [Module Rᵐᵒᵖ E] {i : S →ₗ[Rᵐᵒᵖ] E}, TauCeti.IsInjectiveEnvelope i →
        ∀ (T : Type u) [AddCommGroup T] [Module Rᵐᵒᵖ T], IsSubfactor Rᵐᵒᵖ E T → IsCoKasch Rᵐᵒᵖ T
    ] := by
  have hD' : SatisfiesDiamond Rᵐᵒᵖ := by rwa [← satisfiesRightDiamond_iff]
  have htfae := satisfiesDiamond_tfae Rᵐᵒᵖ hD'
  simpa only [isRightHRing_iff, isRightMaxRing_iff] using htfae

end Thm3_3

section Cor3_4

/-- Every left $V$-ring is a left $H$-ring. -/
theorem IsLeftVRing.isHRing {A : Type u} [Ring A] (hA : Ring.IsLeftVRing A) : IsHRing A := by
  rw [isHRing_def]
  intro S₁ S₂ E₁ E₂ _ _ _ _ _ _ _ _ _ _ i₁ i₂ hi₁ hi₂ hne
  have : Module.Injective A S₁ := hA.injective_of_isSimpleModule S₁
  have : Module.Injective A S₂ := hA.injective_of_isSimpleModule S₂
  obtain ⟨r₁, hr₁⟩ := Module.Injective.extension_property A S₁ S₁ E₁
    i₁ hi₁.injective LinearMap.id
  have hr₁_inj : Function.Injective r₁ :=
    hi₁.isEssential_range.injective_of_injective_comp (by rw [hr₁]; exact Function.injective_id)
  have hr₁_surj : Function.Surjective r₁ := fun s ↦ ⟨i₁ s, LinearMap.congr_fun hr₁ s⟩
  let e₁ : E₁ ≃ₗ[A] S₁ := LinearEquiv.ofBijective r₁ ⟨hr₁_inj, hr₁_surj⟩
  obtain ⟨r₂, hr₂⟩ := Module.Injective.extension_property A S₂ S₂ E₂
    i₂ hi₂.injective LinearMap.id
  have hr₂_inj : Function.Injective r₂ :=
    hi₂.isEssential_range.injective_of_injective_comp (by rw [hr₂]; exact Function.injective_id)
  have hr₂_surj : Function.Surjective r₂ := fun s ↦ ⟨i₂ s, LinearMap.congr_fun hr₂ s⟩
  let e₂ : E₂ ≃ₗ[A] S₂ := LinearEquiv.ofBijective r₂ ⟨hr₂_inj, hr₂_surj⟩
  refine subsingleton_iff.mpr fun f₁ f₂ ↦ ?_
  suffices hzero : ∀ f : E₁ →ₗ[A] E₂, f = 0 by exact (hzero f₁).trans (hzero f₂).symm
  intro f
  let g : S₁ →ₗ[A] S₂ := e₂.toLinearMap ∘ₗ f ∘ₗ e₁.symm.toLinearMap
  have hg0 : g = 0 := by
    rcases LinearMap.bijective_or_eq_zero g with hbij | h0
    · exact False.elim (hne.false (LinearEquiv.ofBijective g hbij))
    · exact h0
  exact LinearMap.ext fun x ↦ e₂.injective <| by
    have := LinearMap.congr_fun hg0 (e₁ x)
    simpa [g] using this

/-- Every right $V$-ring (`Ring.IsLeftVRing Rᵐᵒᵖ`) is a right $H$-ring. -/
theorem IsRightVRing.isRightHRing {R : Type u} [Ring R] (hR : Ring.IsLeftVRing Rᵐᵒᵖ) :
    IsRightHRing R := by
  rw [isRightHRing_iff]
  exact IsLeftVRing.isHRing hR

/-- Over a left $V$-ring `A`, every module `M : Type v` has `Module.jacobson A M = ⊥`. -/
theorem IsLeftVRing.moduleJacobson_eq_bot {A : Type u} [Ring A] (hA : Ring.IsLeftVRing A) :
    ∀ (M : Type v) [AddCommGroup M] [Module A M], Module.jacobson A M = ⊥ := by
  intro M _ _
  refine eq_bot_iff.mpr fun m hm ↦ ?_
  by_contra hm0
  obtain ⟨K₀, -, hK₀⟩ := zorn_le_nonempty₀ {K : Submodule A M | m ∉ K}
    (fun c hc hdir y₀ hy₀ ↦ ⟨sSup c, fun hmem ↦ by
      rcases (Submodule.mem_sSup_of_directed ⟨y₀, hy₀⟩ hdir.directedOn).mp hmem with ⟨K, hKc, h⟩
      exact hc hKc h, fun _ hKc ↦ le_sSup hKc⟩)
    ⊥ (by simpa [Submodule.mem_bot] using hm0)
  have hmK₀ : m ∉ K₀ := hK₀.prop
  let Q := M ⧸ K₀
  let y : Q := K₀.mkQ m
  have hy0 : y ≠ 0 := (Submodule.Quotient.mk_eq_zero K₀).not.mpr hmK₀
  let S : Submodule A Q := Submodule.span A {y}
  have hyS : y ∈ S := Submodule.mem_span_singleton_self y
  have : Nontrivial S := ⟨⟨y, hyS⟩, 0, Subtype.coe_ne_coe.mp hy0⟩
  have hS_simple : IsSimpleModule A S := by
    refine (isSimpleModule_iff A S).mpr ⟨fun T ↦ ?_⟩
    by_cases hT : ⟨y, hyS⟩ ∈ T
    · refine Or.inr (eq_top_iff.mpr fun z _ ↦ ?_)
      have hspan : S ≤ T.map S.subtype :=
        (Submodule.span_singleton_le_iff_mem y _).mpr ⟨⟨y, hyS⟩, hT, rfl⟩
      rcases hspan z.2 with ⟨w, hwT, hwz⟩
      exact Subtype.ext hwz ▸ hwT
    · refine Or.inl (eq_bot_iff.mpr fun z hzT ↦ ?_)
      let K' : Submodule A M := (T.map S.subtype).comap K₀.mkQ
      have hK₀_le : K₀ ≤ K' := fun u hu ↦ by
        simp [K', (Submodule.Quotient.mk_eq_zero K₀).mpr hu]
      have hmK' : m ∉ K' := fun ⟨w, hwT, hwy⟩ ↦ hT ((Subtype.ext hwy : w = ⟨y, hyS⟩) ▸ hwT)
      have hK'_eq : K' = K₀ := le_antisymm (hK₀.le_of_ge hmK' hK₀_le) hK₀_le
      obtain ⟨u, hu⟩ := K₀.mkQ_surjective z.1
      have hz0 : z.1 = 0 := by
        rw [← hu, Submodule.mkQ_apply]
        exact (Submodule.Quotient.mk_eq_zero K₀).mpr (hK'_eq ▸ ⟨z, hzT, hu.symm⟩)
      exact (Submodule.mem_bot A).mpr (Subtype.ext hz0)
  obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hS_simple
  have : IsSimpleModule A (A ⧸ 𝔪) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp h𝔪)
  have : Module.Injective A (A ⧸ 𝔪) := hA.injective_of_isSimpleModule (A ⧸ 𝔪)
  obtain ⟨ρ, hρ⟩ := Module.Injective.extension_property A (A ⧸ 𝔪) S Q
    S.subtype Subtype.val_injective e.toLinearMap
  let f : M →ₗ[A] (A ⧸ 𝔪) := ρ ∘ₗ K₀.mkQ
  have hfm : f m ≠ 0 := by
    have h1 : f m = e ⟨y, hyS⟩ := LinearMap.congr_fun hρ ⟨y, hyS⟩
    rw [h1]
    exact fun h0 ↦ hy0 (congrArg Subtype.val (e.injective (h0.trans (map_zero e).symm)))
  have hfsurj : Function.Surjective f :=
    LinearMap.surjective_of_ne_zero fun h0 ↦ hfm (LinearMap.congr_fun h0 m)
  have hcoatom : IsCoatom (LinearMap.ker f) := LinearMap.isCoatom_ker_of_surjective hfsurj
  have hle : Module.jacobson A M ≤ LinearMap.ker f := sInf_le hcoatom
  exact hfm (LinearMap.mem_ker.mp (hle hm))

/-- Over a right $V$-ring (`Ring.IsLeftVRing Rᵐᵒᵖ`), every right `R`-module has zero Jacobson
radical (`Module.jacobson Rᵐᵒᵖ M = ⊥`). -/
theorem IsRightVRing.jacobson_eq_bot {R : Type u} [Ring R] (hR : Ring.IsLeftVRing Rᵐᵒᵖ) :
    ∀ (M : Type v) [AddCommGroup M] [Module Rᵐᵒᵖ M], Module.jacobson Rᵐᵒᵖ M = ⊥ :=
  IsLeftVRing.moduleJacobson_eq_bot hR

/-- Every left $V$-ring is a left max-ring. -/
theorem IsLeftVRing.isMaxRing {A : Type u} [Ring A] (hA : Ring.IsLeftVRing A) : IsMaxRing A := by
  rw [isMaxRing_def]
  intro M _ _ _
  have hbot : Module.jacobson A M = ⊥ := IsLeftVRing.moduleJacobson_eq_bot hA M
  have hne : ({K : Submodule A M | IsCoatom K}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have htop : Module.jacobson A M = ⊤ := by
      change sInf {K : Submodule A M | IsCoatom K} = ⊤
      rw [hempty, sInf_empty]
    exact bot_ne_top (hbot.symm.trans htop)
  exact hne

/-- Every right $V$-ring is a right max-ring. -/
theorem IsRightVRing.isRightMaxRing {R : Type u} [Ring R] (hR : Ring.IsLeftVRing Rᵐᵒᵖ) :
    IsRightMaxRing R := by
  rw [isRightMaxRing_iff]
  exact IsLeftVRing.isMaxRing hR

/-- **Corollary 3.4** (left): over a left $V$-ring `A`, every left `A`-module is co-Kasch. -/
theorem forall_isCoKasch_of_isLeftVRing {A : Type u} [Ring A] [hA : Ring.IsLeftVRing A] :
    ∀ (M : Type v) [AddCommGroup M] [Module A M], IsCoKasch A M :=
  forall_isCoKasch_of_isHRing_of_isMaxRing (IsLeftVRing.isHRing hA) (IsLeftVRing.isMaxRing hA)

/-- **Corollary 3.4**: over a right $V$-ring (`Ring.IsLeftVRing Rᵐᵒᵖ`), every right `R`-module
is co-Kasch. -/
theorem forall_isCoKasch_of_isRightVRing {R : Type u} [Ring R] [hR : Ring.IsLeftVRing Rᵐᵒᵖ] :
    ∀ (M : Type v) [AddCommGroup M] [Module Rᵐᵒᵖ M], IsCoKasch Rᵐᵒᵖ M :=
  forall_isCoKasch_of_isLeftVRing

end Cor3_4

section Cor3_5_And_3_6

private def segProd {A : Type u} [Ring A] (a : ℕ → A) (k : ℕ) : ℕ → A
  | 0 => 1
  | d + 1 => a k * segProd a (k + 1) d

private lemma segProd_succ_right {A : Type u} [Ring A] (a : ℕ → A) (k d : ℕ) :
    segProd a k (d + 1) = segProd a k d * a (k + d) := by
  induction d generalizing k with
  | zero => simp [segProd]
  | succ d ih =>
    calc segProd a k (d + 2)
        = a k * segProd a (k + 1) (d + 1) := rfl
      _ = a k * (segProd a (k + 1) d * a (k + 1 + d)) := by rw [ih (k + 1)]
      _ = (a k * segProd a (k + 1) d) * a (k + (d + 1)) := by
          rw [mul_assoc, show k + 1 + d = k + (d + 1) by omega]

private lemma segProd_zero_eq_leftSeqProd {A : Type u} [Ring A] (a : ℕ → A) (n : ℕ) :
    segProd a 0 n = Ideal.leftSeqProd a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [segProd_succ_right, zero_add, Ideal.leftSeqProd_succ, ih]

/-- **Bass's lemma**: over any left max-ring `A`, the Jacobson radical `Ring.jacobson A` is left
T-nilpotent. -/
theorem IsMaxRing.isLeftTNilpotent_jacobson {A : Type u} [Ring A] (hmax : IsMaxRing A) :
    (Ring.jacobson A).IsLeftTNilpotent := by
  classical
  rw [Ideal.isLeftTNilpotent_iff]
  intro a ha
  by_contra hne
  push Not at hne
  let F := ℕ →₀ A
  let z : ℕ → F := fun n ↦ Finsupp.single n (1 : A) - a n • Finsupp.single (n + 1) (1 : A)
  let G : Submodule A F := Submodule.span A (Set.range z)
  let M := F ⧸ G
  have he0 : Finsupp.single 0 (1 : A) ∉ G := by
    intro hmem
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hmem
    let N : ℕ := c.support.sup id + 1
    let coeff : ℕ → A := fun k ↦ if k ≤ N then segProd a k (N - k) else 0
    let Φ : F →ₗ[A] A := Finsupp.linearCombination A coeff
    have hΦ_single : ∀ k : ℕ, Φ (Finsupp.single k (1 : A)) = coeff k := fun k ↦ by
      dsimp only [Φ, F]
      rw [Finsupp.linearCombination_single, one_smul]
    have hΦ_z : ∀ i < N, Φ (z i) = 0 := fun i hi ↦ by
      have hiN : i ≤ N := hi.le
      have hi1N : i + 1 ≤ N := hi
      have hdiff : N - i = (N - (i + 1)) + 1 := by omega
      have hc_i : coeff i = segProd a i (N - i) := ite_eq_left_iff.mpr fun h ↦ absurd hiN h
      have hc_i1 : coeff (i + 1) = segProd a (i + 1) (N - (i + 1)) :=
        ite_eq_left_iff.mpr fun h ↦ absurd hi1N h
      have hstep : coeff i = a i * coeff (i + 1) := by
        rw [hc_i, hc_i1, hdiff, segProd]
      rw [map_sub, map_smul, hΦ_single i, hΦ_single (i + 1), smul_eq_mul, hstep, sub_self]
    have hΦ_sum : Φ (c.sum fun i r ↦ r • z i) = 0 := by
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      rw [map_smul, smul_eq_mul, hΦ_z i hiN, mul_zero]
    have hΦ_e0 : Φ (Finsupp.single 0 (1 : A)) = Ideal.leftSeqProd a N := by
      rw [hΦ_single 0]
      simp [coeff, segProd_zero_eq_leftSeqProd]
    rw [hc, hΦ_e0] at hΦ_sum
    exact hne N hΦ_sum
  have hnt : Nontrivial M :=
    ⟨⟨G.mkQ (Finsupp.single 0 (1 : A)), 0, fun h0 ↦
      he0 ((Submodule.Quotient.mk_eq_zero G).mp h0)⟩⟩
  rw [isMaxRing_def] at hmax
  obtain ⟨K, hK⟩ := hmax M
  let S := M ⧸ K
  have : IsSimpleModule A S := isSimpleModule_iff_isCoatom.mpr hK
  have hJ_ann : Ring.jacobson A ≤ Module.annihilator A S :=
    IsSemisimpleModule.jacobson_le_annihilator A S
  have hsingle : ∀ n : ℕ, K.mkQ (G.mkQ (Finsupp.single n (1 : A))) = 0 := fun n ↦ by
    have hzG : G.mkQ (z n) = 0 := (Submodule.Quotient.mk_eq_zero G).mpr
      (Submodule.subset_span ⟨n, rfl⟩)
    have hsub : G.mkQ (Finsupp.single n (1 : A)) - a n • G.mkQ (Finsupp.single (n + 1) (1 : A)) =
        0 := by
      rw [← map_smul, ← map_sub]
      exact hzG
    have hmk : G.mkQ (Finsupp.single n (1 : A)) = a n • G.mkQ (Finsupp.single (n + 1) (1 : A)) :=
      sub_eq_zero.mp hsub
    rw [hmk, map_smul]
    exact Module.mem_annihilator.mp (hJ_ann (ha n)) _
  have hall_zero : ∀ x : F, K.mkQ (G.mkQ x) = 0 := fun x ↦ by
    induction x using Finsupp.induction with
    | zero => simp
    | single_add n r y _ _ ih =>
      rw [map_add, map_add, show Finsupp.single n r = r • Finsupp.single n (1 : A) by simp,
        map_smul, map_smul, hsingle n, smul_zero, zero_add, ih]
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  obtain ⟨m, rfl⟩ := K.mkQ_surjective s
  obtain ⟨x, rfl⟩ := G.mkQ_surjective m
  exact hs (hall_zero x)

/-- **Bass's lemma** (semilocal max-ring characterization): every semilocal left max-ring is left
perfect. -/
theorem isLeftPerfect_of_isSemilocalRing_of_isMaxRing {A : Type u} [Ring A]
    [IsSemilocalRing A] (hmax : IsMaxRing A) :
    Ring.IsLeftPerfect A := by
  have h41 :
      (IsSemisimpleRing (A ⧸ Ring.jacobson A) ∧ (Ring.jacobson A).IsLeftTNilpotent) ↔
        Ring.IsLeftPerfect A :=
    (Ring.isLeftPerfect_ring_tfae A).out 4 1
  exact h41.mp ⟨inferInstance, hmax.isLeftTNilpotent_jacobson⟩

/-- Every left perfect ring is a left max-ring. -/
theorem isMaxRing_of_isLeftPerfect {A : Type u} [Ring A] (hp : Ring.IsLeftPerfect A) :
    IsMaxRing A := by
  rw [isMaxRing_def]
  intro M _ _ _
  let J := Ring.jacobson A
  let N : Submodule A M := J • (⊤ : Submodule A M)
  have hss : IsSemisimpleRing (A ⧸ J) := Ring.IsLeftPerfect.isSemisimpleRing_quotient_jacobson
  have htnil : J.IsLeftTNilpotent := Ring.IsLeftPerfect.isLeftTNilpotent_jacobson
  have hN_ne_top : N ≠ ⊤ := fun htop ↦ not_subsingleton M (htnil.nakayama htop)
  have hQ_nt : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hN_ne_top
  have hQ_ss : IsSemisimpleModule A (M ⧸ N) := TauCeti.isSemisimpleModule_quotient_smul_top A J M
  obtain ⟨K, hK, -⟩ :=
    (eq_top_or_exists_le_coatom (⊥ : Submodule A (M ⧸ N))).resolve_left bot_ne_top
  exact ⟨K.comap N.mkQ, (Submodule.isCoatom_comap_iff N.mkQ_surjective).mpr hK⟩

/-- Over a semilocal ring `A`, `IsMaxRing A ↔ Ring.IsLeftPerfect A`. -/
theorem isMaxRing_iff_isLeftPerfect_of_isSemilocalRing {A : Type u} [Ring A] [IsSemilocalRing A] :
    IsMaxRing A ↔ Ring.IsLeftPerfect A :=
  ⟨isLeftPerfect_of_isSemilocalRing_of_isMaxRing, isMaxRing_of_isLeftPerfect⟩

/-- Every left Artinian ring is a left max-ring. -/
theorem isMaxRing_of_isArtinianRing {A : Type u} [Ring A] [IsArtinianRing A] :
    IsMaxRing A :=
  isMaxRing_of_isLeftPerfect Ring.IsLeftPerfect.of_isSemiprimaryRing

/-- Every right Artinian ring is a right max-ring. -/
theorem isRightMaxRing_of_isArtinianRing {R : Type u} [Ring R] [IsArtinianRing Rᵐᵒᵖ] :
    IsRightMaxRing R := by
  rw [isRightMaxRing_iff]
  exact isMaxRing_of_isArtinianRing

/-- Over a left Noetherian ring `A`, any left T-nilpotent Jacobson radical is nilpotent. -/
theorem isNilpotent_jacobson_of_isNoetherianRing_of_isLeftTNilpotent {A : Type u} [Ring A]
    [IsNoetherianRing A] (htnil : (Ring.jacobson A).IsLeftTNilpotent) :
    IsNilpotent (Ring.jacobson A) := by
  let J := Ring.jacobson A
  let L : ℕ → Ideal A := fun k ↦
    { carrier := {x : A | ∀ y ∈ J ^ k, x * y = 0}
      zero_mem' := fun y _ ↦ zero_mul y
      add_mem' := fun hx₁ hx₂ y hy ↦ by rw [add_mul, hx₁ y hy, hx₂ y hy, add_zero]
      smul_mem' := fun r x hx y hy ↦ by rw [smul_eq_mul, mul_assoc, hx y hy, mul_zero] }
  have hmono : Monotone L := fun m n hmn x hx y hy ↦ hx y (Ideal.pow_le_pow_right hmn hy)
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian A A) ⟨L, hmono⟩
  refine ⟨n, ?_⟩
  by_contra hne
  have h1_not_mem : (1 : A) ∉ L n := fun h1 ↦ hne <| eq_bot_iff.mpr fun y hy ↦ by
    simpa using h1 y hy
  have hstep : ∀ x : A, x ∉ L n → ∃ a ∈ J, x * a ∉ L n := fun x hx ↦ by
    have hLn : L n = L (n + 1) := hn (n + 1) (Nat.le_succ n)
    have hx_n1 : x ∉ L (n + 1) := by rwa [← hLn]
    change ¬ ∀ z ∈ J ^ (n + 1), x * z = 0 at hx_n1
    push Not at hx_n1
    obtain ⟨z, hz, hxz⟩ := hx_n1
    by_contra hall
    push Not at hall
    have hmul : ∀ a ∈ J, ∀ y ∈ J ^ n, x * (a * y) = 0 := fun a ha y hy ↦ by
      rw [← mul_assoc]
      exact hall a ha y hy
    have hz_smul : z ∈ J • (J ^ n : Submodule A A) := by
      rwa [Ideal.smul_eq_mul, ← Ideal.IsTwoSided.pow_succ]
    have hxz0 : x * z = 0 := Submodule.smul_induction_on hz_smul
      (fun a ha y hy ↦ hmul a ha y hy)
      (fun z₁ z₂ hz₁ hz₂ ↦ by rw [mul_add, hz₁, hz₂, add_zero])
    exact hxz hxz0
  let State := {x : A // x ∉ L n}
  let next : State → Σ' (a : A) (_ : a ∈ J), State := fun s ↦
    let h := hstep s.1 s.2
    ⟨h.choose, h.choose_spec.1, ⟨s.1 * h.choose, h.choose_spec.2⟩⟩
  let seq : ℕ → State := Nat.rec ⟨1, h1_not_mem⟩ fun _ s ↦ (next s).2.2
  let a : ℕ → A := fun k ↦ (next (seq k)).1
  have hprod : ∀ k : ℕ, (seq k).1 = Ideal.leftSeqProd a k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Ideal.leftSeqProd_succ, ← ih]
  obtain ⟨N, hN⟩ := (Ideal.isLeftTNilpotent_iff.mp htnil) a fun k ↦ (next (seq k)).2.1
  have hmem0 : (0 : A) ∈ L n := (L n).zero_mem
  have hN_not_mem := (seq N).2
  rw [hprod N, hN] at hN_not_mem
  exact hN_not_mem hmem0

/-- A semilocal left Noetherian left max-ring is left Artinian. -/
theorem isArtinianRing_of_isNoetherianRing_of_isSemilocalRing_of_isMaxRing {A : Type u} [Ring A]
    [IsNoetherianRing A] [IsSemilocalRing A] (hmax : IsMaxRing A) :
    IsArtinianRing A := by
  have hnil : IsNilpotent (Ring.jacobson A) :=
    isNilpotent_jacobson_of_isNoetherianRing_of_isLeftTNilpotent hmax.isLeftTNilpotent_jacobson
  have : IsSemiprimaryRing A := ⟨inferInstance, hnil⟩
  have hnoeth : IsNoetherian A A := inferInstance
  exact IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp hnoeth

/-- Every right Artinian right $H$-ring has all right `R`-modules (in any universe `v`) co-Kasch. -/
theorem forall_isCoKasch_of_isArtinianRing_of_isRightHRing {R : Type u} [Ring R]
    [IsArtinianRing Rᵐᵒᵖ] (hH : IsRightHRing R) :
    ∀ (M : Type v) [AddCommGroup M] [Module Rᵐᵒᵖ M], IsCoKasch Rᵐᵒᵖ M :=
  forall_isCoKasch_of_isRightHRing_of_isRightMaxRing hH isRightMaxRing_of_isArtinianRing

/-- **Corollary 3.5 (Semilocal repair, left)**: for a left Noetherian semilocal ring `A`, every
left `A`-module in `Type u` is co-Kasch iff `A` is left Artinian and a left $H$-ring. -/
theorem forall_isCoKasch_iff_isArtinianRing_and_isHRing_of_isSemilocalRing {A : Type u} [Ring A]
    [IsNoetherianRing A] [IsSemilocalRing A] :
    (∀ (M : Type u) [AddCommGroup M] [Module A M], IsCoKasch A M) ↔
      IsArtinianRing A ∧ IsHRing A := by
  constructor
  · intro h
    have hmax : IsMaxRing A := isMaxRing_of_forall_isCoKasch h
    have hart : IsArtinianRing A :=
      isArtinianRing_of_isNoetherianRing_of_isSemilocalRing_of_isMaxRing hmax
    have hD : SatisfiesDiamond A := by
      rw [satisfiesDiamond_def]
      intro S E _ _ _ _ _ i _
      rw [isLocallyArtinian_def]
      intro N hN
      exact isArtinian_of_fg_of_artinian N hN
    have h12 : (IsHRing A ∧ IsMaxRing A) ↔
        (∀ (M : Type u) [AddCommGroup M] [Module A M], IsCoKasch A M) :=
      (satisfiesDiamond_tfae A hD).out 1 2
    exact ⟨hart, (h12.mpr h).1⟩
  · rintro ⟨hart, hH⟩ M _ _
    exact forall_isCoKasch_of_isHRing_of_isMaxRing hH (@isMaxRing_of_isArtinianRing A _ hart) M

/-- **Corollary 3.5 (Semilocal repair)**: for a right Noetherian semilocal ring `R`, every right
`R`-module in `Type u` is co-Kasch iff `R` is right Artinian and a right $H$-ring. -/
theorem forall_isCoKasch_iff_isArtinianRing_and_isRightHRing_of_isSemilocalRing {R : Type u}
    [Ring R] [IsNoetherianRing Rᵐᵒᵖ] [IsSemilocalRing R] :
    (∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M], IsCoKasch Rᵐᵒᵖ M) ↔
      IsArtinianRing Rᵐᵒᵖ ∧ IsRightHRing R := by
  rw [isRightHRing_iff]
  exact forall_isCoKasch_iff_isArtinianRing_and_isHRing_of_isSemilocalRing

private structure QuotFrac {R : Type u} [CommRing R] (P : Ideal R) : Type u where
  val : FractionRing (R ⧸ P)

private instance {R : Type u} [CommRing R] (P : Ideal R) : AddCommGroup (QuotFrac P) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := congrArg QuotFrac.mk (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := congrArg QuotFrac.mk (zero_add x.val)
  add_zero x := congrArg QuotFrac.mk (add_zero x.val)
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  sub_eq_add_neg x y := congrArg QuotFrac.mk (sub_eq_add_neg x.val y.val)
  neg_add_cancel x := congrArg QuotFrac.mk (neg_add_cancel x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg QuotFrac.mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg QuotFrac.mk (succ_nsmul x.val n)
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := congrArg QuotFrac.mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg QuotFrac.mk (by
    change (n.succ : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n x := congrArg QuotFrac.mk (by
    change Int.negSucc n • x.val = -((n.succ : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])
  add_comm x y := congrArg QuotFrac.mk (add_comm x.val y.val)

private instance {R : Type u} [CommRing R] (P : Ideal R) : SMul R (QuotFrac P) where
  smul r x := ⟨algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P r) * x.val⟩

private instance {R : Type u} [CommRing R] (P : Ideal R) : Module R (QuotFrac P) where
  one_smul x := congrArg QuotFrac.mk (by
    change algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P 1) * x.val = x.val
    simp)
  mul_smul r s x := congrArg QuotFrac.mk (by
    change algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P (r * s)) * x.val =
      algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P r) *
        (algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P s) * x.val)
    simp [map_mul, mul_assoc])
  smul_zero r := congrArg QuotFrac.mk (mul_zero _)
  smul_add r x y := congrArg QuotFrac.mk (mul_add _ x.val y.val)
  add_smul r s x := congrArg QuotFrac.mk (by
    change algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P (r + s)) * x.val =
      algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P r) * x.val +
        algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P s) * x.val
    simp [map_add, add_mul])
  zero_smul x := congrArg QuotFrac.mk (by simp)

/-- Over a commutative ring `R`, every max-ring has Krull dimension `≤ 0`. -/
theorem IsMaxRing.krullDimLE_zero {R : Type u} [CommRing R] (hmax : IsMaxRing R) :
    Ring.KrullDimLE 0 R := by
  refine Ring.KrullDimLE.mk₀ fun P hP ↦ ?_
  have hntK : Nontrivial (QuotFrac P) :=
    ⟨⟨⟨1⟩, ⟨0⟩, fun h ↦ one_ne_zero (congrArg QuotFrac.val h)⟩⟩
  rw [isMaxRing_def] at hmax
  obtain ⟨M₀, hM₀⟩ := hmax (QuotFrac P)
  have : IsSimpleModule R (QuotFrac P ⧸ M₀) := isSimpleModule_iff_isCoatom.mpr hM₀
  obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ :=
    isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule R (QuotFrac P ⧸ M₀))
  have hle : 𝔪 ≤ P := fun r hr ↦ by
    by_contra hrP
    have hd : Ideal.Quotient.mk P r ≠ 0 := (Ideal.Quotient.eq_zero_iff_mem).not.mpr hrP
    let fr : FractionRing (R ⧸ P) :=
      algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P r)
    have hfr : fr ≠ 0 := by
      simpa only [fr, map_zero] using
        (FaithfulSMul.algebraMap_injective (R ⧸ P) (FractionRing (R ⧸ P))).ne hd
    have hsmul : ∀ z : QuotFrac P ⧸ M₀, r • z = 0 := fun z ↦ e.injective <| by
      rw [map_smul, map_zero]
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (e z)
      rw [← hs, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]
    have hm0_top : M₀ = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      have hx : x = r • (⟨fr⁻¹ * x.val⟩ : QuotFrac P) := by
        apply congrArg QuotFrac.mk
        change x.val = fr * (fr⁻¹ * x.val)
        rw [← mul_assoc, mul_inv_cancel₀ hfr, one_mul]
      have hmk : M₀.mkQ x = 0 := by
        rw [hx, map_smul]
        exact hsmul _
      exact (Submodule.Quotient.mk_eq_zero M₀).mp hmk
    exact hM₀.ne_top hm0_top
  exact (h𝔪.eq_of_le hP.ne_top hle) ▸ h𝔪

/-- Every commutative Noetherian max-ring is Artinian. -/
theorem isArtinianRing_of_isNoetherianRing_of_isMaxRing_of_commRing {R : Type u} [CommRing R]
    [IsNoetherianRing R] (hmax : IsMaxRing R) :
    IsArtinianRing R := by
  have : Ring.KrullDimLE 0 R := hmax.krullDimLE_zero
  exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero

/-- **Corollary 3.5 (Commutative repair)**: for a commutative Noetherian ring `R`, every
`R`-module in `Type u` is co-Kasch iff `R` is Artinian and an $H$-ring. -/
theorem forall_isCoKasch_iff_isArtinianRing_and_isHRing_of_commRing {R : Type u} [CommRing R]
    [IsNoetherianRing R] :
    (∀ (M : Type u) [AddCommGroup M] [Module R M], IsCoKasch R M) ↔
      IsArtinianRing R ∧ IsHRing R := by
  constructor
  · intro h
    have hmax : IsMaxRing R := isMaxRing_of_forall_isCoKasch h
    have hart : IsArtinianRing R := isArtinianRing_of_isNoetherianRing_of_isMaxRing_of_commRing hmax
    have hD : SatisfiesDiamond R := by
      rw [satisfiesDiamond_def]
      intro S E _ _ _ _ _ i _
      rw [isLocallyArtinian_def]
      intro N hN
      exact isArtinian_of_fg_of_artinian N hN
    have h12 : (IsHRing R ∧ IsMaxRing R) ↔
        (∀ (M : Type u) [AddCommGroup M] [Module R M], IsCoKasch R M) :=
      (satisfiesDiamond_tfae R hD).out 1 2
    exact ⟨hart, (h12.mpr h).1⟩
  · rintro ⟨hart, hH⟩ M _ _
    exact forall_isCoKasch_of_isHRing_of_isMaxRing hH (@isMaxRing_of_isArtinianRing R _ hart) M

/-- **Corollary 3.6** (right modules, arbitrary target universe): over a (not necessarily
commutative) local ring `R`, if `Rᵐᵒᵖ` is left perfect, then every right `R`-module in any
universe `v` is co-Kasch. -/
theorem forall_isCoKasch_of_isLocalRing_of_isLeftPerfect_op {R : Type u} [Ring R] [IsLocalRing R]
    (hp : Ring.IsLeftPerfect Rᵐᵒᵖ) :
    ∀ (M : Type v) [AddCommGroup M] [Module Rᵐᵒᵖ M], IsCoKasch Rᵐᵒᵖ M :=
  forall_isCoKasch_of_isRightHRing_of_isRightMaxRing IsLocalRing.isRightHRing
    (by rw [isRightMaxRing_iff]; exact isMaxRing_of_isLeftPerfect hp)

/-- **Corollary 3.6**: over a (not necessarily commutative) local ring `R : Type u`, every right
`R`-module in `Type u` is co-Kasch if and only if `Rᵐᵒᵖ` is left perfect (i.e., `R` is right
perfect). -/
theorem forall_isCoKasch_iff_isLeftPerfect_of_isLocalRing_op {R : Type u} [Ring R] [IsLocalRing R] :
    (∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M], IsCoKasch Rᵐᵒᵖ M) ↔
      Ring.IsLeftPerfect Rᵐᵒᵖ := by
  refine ⟨fun h ↦ ?_, fun hp M _ _ ↦ forall_isCoKasch_of_isLocalRing_of_isLeftPerfect_op hp M⟩
  have hmax : IsMaxRing Rᵐᵒᵖ := isMaxRing_of_forall_isCoKasch h
  exact isLeftPerfect_of_isSemilocalRing_of_isMaxRing hmax

/-- **Corollary 3.6** (universe-polymorphic `Type (max u v)` version). -/
theorem forall_isCoKasch_univ_iff_isLeftPerfect_of_isLocalRing_op {R : Type u} [Ring R]
    [IsLocalRing R] :
    (∀ (M : Type max u v) [AddCommGroup M] [Module Rᵐᵒᵖ M], IsCoKasch Rᵐᵒᵖ M) ↔
      Ring.IsLeftPerfect Rᵐᵒᵖ := by
  refine ⟨fun h ↦ forall_isCoKasch_iff_isLeftPerfect_of_isLocalRing_op.mp fun M _ _ ↦ ?_,
    fun hp M _ _ ↦ forall_isCoKasch_of_isLocalRing_of_isLeftPerfect_op hp M⟩
  exact (isCoKasch_congr (ULift.moduleEquiv (R := Rᵐᵒᵖ) (M := M))).mp (h (ULift.{v} M))

end Cor3_5_And_3_6

end Papers.arxiv_2409_04059
