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

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.RingTheory.Artinian.Ring
public import Papers.arxiv_2409_04059.MaxAndDiamondRings
public import TauCeti.RepresentationTheory.GrothendieckGroup.CartanMatrix

import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.HopkinsLevitzki
import Papers.arxiv_2409_04059.KaschModulesAndHRings
import TauCeti.Algebra.Category.ModuleCat.Ext.Extension
import TauCeti.Algebra.Module.Projective.Top
import TauCeti.RingTheory.CompositionSeries.Additivity
import TauCeti.RingTheory.Idempotents.Primitive.Decomposition

/-!
# Co-Kasch Modules: Right Artinian Rings, Ext-Vanishing, and Cartan Matrices

Formalizes Section 3 (Propositions 3.7 and 3.8) of *Co-Kasch Modules* (`arXiv:2409.04059`,
`main.tex`) under standard Lean axioms:

* **Proposition 3.7** (`prop_3_7_tfae`, `prop_3_7_left_tfae`,
  `forall_isCoKasch_univ_of_ext_eq_zero`): over a right (resp. left) Artinian ring `R`, the
  following are equivalent:
  1. every right `R`-module is co-Kasch;
  2. every finitely generated right `R`-module is co-Kasch;
  3. `Ext¹(S₁, S₂) = 0` for all nonisomorphic simple right `R`-modules `S₁` and `S₂`;
  4. `R` is a right (resp. left) $H$-ring.
* **Proposition 3.8** (`prop_3_8_tfae`, `prop_3_8_left_tfae`, `exists_cartanMatrix_isDiag_iff`):
  over a right (resp. left) Artinian ring `R`, the following are equivalent:
  1. every finitely generated projective right `R`-module is co-Kasch;
  2. every principal indecomposable right `R`-module `eR` is co-Kasch;
  3. the Cartan matrix of `R` is diagonal.
  Note that `TauCeti.cartanMatrix` indexes rows by simple classes `S i` and columns by
  indecomposable projective classes `P j`, which is the transpose of the matrix `(cᵢⱼ)` in the
  paper; both conventions have the same diagonal-matrix property.
* **Non-vacuity witnesses**: `ℚ` and `ZMod 2` satisfy all four conditions of Proposition 3.7 and
  admit an explicit diagonal Cartan matrix witnessing Proposition 3.8.

## Source correspondence

* Proposition 3.7 (`main.tex:501-521`): `prop_3_7_tfae`, `prop_3_7_left_tfae`,
  `forall_isCoKasch_univ_of_ext_eq_zero`, `forall_isCoKasch_univ_of_ext_eq_zero_left`.
* Proposition 3.8 (`main.tex:523-545`): `prop_3_8_tfae`, `prop_3_8_left_tfae`,
  `forall_isPrimitiveIdempotent_isCoKasch_iff_forall_family`,
  `forall_isPrimitiveIdempotent_op_isCoKasch_iff`,
  `forall_fg_projective_isCoKasch_univ_of_isPrimitiveIdempotent`,
  `forall_fg_projective_isCoKasch_univ_iff_isPrimitiveIdempotent`,
  `exists_matching_cartan_families`, `exists_cartanMatrix_isDiag_iff`.

## Formalization Notes

None.
-/

public section

universe u v w

open CategoryTheory CategoryTheory.Abelian

namespace Papers.arxiv_2409_04059

section Prop3_7

private lemma isFiniteLength_of_moduleFinite {A : Type u} {M : Type v}
    [Ring A] [IsArtinianRing A] [AddCommGroup M] [Module A M] [hfin : Module.Finite A M] :
    IsFiniteLength A M :=
  ((IsArtinianRing.tfae A M).out 1 4).mp hfin

private lemma moduleFinite_of_isArtinianRing_of_isSubfactor {A : Type u} {M T : Type u}
    [Ring A] [IsArtinianRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup T] [Module A T] (hT : IsSubfactor A M T) :
    Module.Finite A T := by
  obtain ⟨K, L, ⟨e⟩⟩ := (isSubfactor_def A M T).mp hT
  have : Module.Finite A (M ⧸ K) := Module.Finite.quotient A K
  have : IsNoetherian A (M ⧸ K) := inferInstance
  have : Module.Finite A L := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian L)
  exact Module.Finite.equiv e.symm

private lemma ext_one_subsingleton_of_isHRing {A : Type u} [Ring A] (hA : IsHRing A)
    {S₁ S₂ : Type u} [AddCommGroup S₁] [Module A S₁] [IsSimpleModule A S₁]
    [AddCommGroup S₂] [Module A S₂] [IsSimpleModule A S₂]
    (hne : IsEmpty (S₁ ≃ₗ[A] S₂)) :
    Subsingleton (Ext.{u} (ModuleCat.of A S₁) (ModuleCat.of A S₂) 1) := by
  obtain ⟨E₂, _, _, i₂, hi₂⟩ := TauCeti.exists_isInjectiveEnvelope (R := A) (M := S₂)
  let R₂ := LinearMap.range i₂
  let Q := E₂ ⧸ R₂
  let q : E₂ →ₗ[A] Q := R₂.mkQ
  have hex : Function.Exact i₂ q := LinearMap.exact_iff.mpr (Submodule.ker_mkQ R₂)
  let sc : ShortComplex (ModuleCat.{u} A) :=
    ModuleCat.shortComplexOfCompEqZero i₂ q hex.linearMap_comp_eq_zero
  have hsc : sc.ShortExact :=
    ModuleCat.shortComplex_shortExact sc hex hi₂.injective (Submodule.mkQ_surjective R₂)
  have : Module.Injective A E₂ := hi₂.moduleInjective
  have : CategoryTheory.Injective sc.X₂ := Module.injective_object_of_injective_module A E₂
  refine TauCeti.subsingleton_ext_succ_of_comp_extClass_eq_zero hsc (ModuleCat.of A S₁) 0
    fun x₃ ↦ ?_
  have hx₃ : x₃ = 0 := by
    apply (Ext.addEquiv₀ (X := ModuleCat.of A S₁) (Y := sc.X₃)).injective
    rw [map_zero]
    let g : S₁ →ₗ[A] Q := (Ext.addEquiv₀ x₃).hom
    by_contra hg
    have hg0 : g ≠ 0 := fun h0 ↦ hg (ModuleCat.hom_ext h0)
    have hker : LinearMap.ker g = ⊥ :=
      (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.ker g)).resolve_right
        (LinearMap.ker_eq_top.not.mpr hg0)
    have hg_inj : Function.Injective g := LinearMap.ker_eq_bot.mp hker
    have hsub : IsSubfactor A E₂ S₁ :=
      isSubfactor_iff_exists_injective.mpr ⟨R₂, g, hg_inj⟩
    obtain ⟨e⟩ := IsHRing.nonempty_linearEquiv_of_isSubfactor_injectiveEnvelope hA hi₂ hsub
    exact hne.false e.symm
  rw [hx₃, Ext.zero_comp]

private lemma ext_one_subsingleton_of_jordanHolderMultiplicity_eq_zero
    {A : Type u} [Ring A] [IsArtinianRing A]
    (h3 : ∀ (S₁ S₂ : Type u) [AddCommGroup S₁] [Module A S₁] [IsSimpleModule A S₁]
      [AddCommGroup S₂] [Module A S₂] [IsSimpleModule A S₂],
      IsEmpty (S₁ ≃ₗ[A] S₂) → Subsingleton (Ext.{u} (ModuleCat.of A S₁) (ModuleCat.of A S₂) 1))
    {U : Type u} [AddCommGroup U] [Module A U] [IsSimpleModule A U] :
    ∀ (n : ℕ) (N : Type u) [AddCommGroup N] [Module A N] [Module.Finite A N],
      (Module.length A N).toNat = n →
      TauCeti.jordanHolderMultiplicity A N U = 0 →
      Subsingleton (Ext.{u} (ModuleCat.of A N) (ModuleCat.of A U) 1) := by
  intro n
  induction n with
  | zero =>
    intro N _ _ _ hlen _
    have hfin : IsFiniteLength A N := isFiniteLength_of_moduleFinite
    have hne_top : Module.length A N ≠ ⊤ := Module.length_ne_top_iff.mpr hfin
    have h0 : Module.length A N = 0 := by
      have hcast : ((Module.length A N).toNat : ℕ∞) = Module.length A N :=
        ENat.natCast_toNat hne_top
      rw [← hcast, hlen, Nat.cast_zero]
    have hsub : Subsingleton N := Module.length_eq_zero_iff.mp h0
    exact TauCeti.subsingleton_ext_of_isZero_left
      (ModuleCat.isZero_of_subsingleton (ModuleCat.of A N)) (ModuleCat.of A U) 1
  | succ n ih =>
    intro N _ _ _ hlen hmult
    have hfin : IsFiniteLength A N := isFiniteLength_of_moduleFinite
    have hnoeth : IsNoetherian A N := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).1
    have hart : IsArtinian A N := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).2
    have hnt : Nontrivial N := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      rw [Module.length_eq_zero, ENat.toNat_zero] at hlen
      omega
    obtain ⟨K, hK, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule A N)).resolve_left bot_ne_top
    have : IsSimpleModule A (N ⧸ K) := isSimpleModule_iff_isCoatom.mpr hK
    have : Module.Finite A K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    have hfinK : IsFiniteLength A K := isFiniteLength_of_moduleFinite
    have hlen_add : Module.length A N = Module.length A K + Module.length A (N ⧸ K) :=
      Module.length_eq_add_of_exact K.subtype K.mkQ K.injective_subtype
        (Submodule.mkQ_surjective K) (LinearMap.exact_subtype_mkQ K)
    have hlenQ : Module.length A (N ⧸ K) = 1 := Module.length_eq_one A (N ⧸ K)
    have hlenK : (Module.length A K).toNat = n := by
      have hneN : Module.length A N ≠ ⊤ := Module.length_ne_top_iff.mpr hfin
      have hneK : Module.length A K ≠ ⊤ := Module.length_ne_top_iff.mpr hfinK
      rw [hlenQ, ← ENat.natCast_toNat hneN, ← ENat.natCast_toNat hneK, hlen] at hlen_add
      norm_cast at hlen_add
      omega
    have hadd :
        TauCeti.jordanHolderMultiplicity A N U =
          TauCeti.jordanHolderMultiplicity A K U +
            TauCeti.jordanHolderMultiplicity A (N ⧸ K) U :=
      TauCeti.jordanHolderMultiplicity_eq_submodule_add_quotient K
    rw [hmult] at hadd
    have hK0 : TauCeti.jordanHolderMultiplicity A K U = 0 := by omega
    have hQ0 : TauCeti.jordanHolderMultiplicity A (N ⧸ K) U = 0 := by omega
    have ihK : Subsingleton (Ext.{u} (ModuleCat.of A K) (ModuleCat.of A U) 1) :=
      ih K hlenK hK0
    have hne : IsEmpty ((N ⧸ K) ≃ₗ[A] U) := ⟨fun e ↦ by
      have h1 : TauCeti.jordanHolderMultiplicity A (N ⧸ K) U = 1 :=
        TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv U e
      omega⟩
    have hQsub : Subsingleton (Ext.{u} (ModuleCat.of A (N ⧸ K)) (ModuleCat.of A U) 1) :=
      h3 (N ⧸ K) U hne
    have hex : Function.Exact K.subtype K.mkQ := LinearMap.exact_subtype_mkQ K
    let sc : ShortComplex (ModuleCat.{u} A) :=
      ModuleCat.shortComplexOfCompEqZero K.subtype K.mkQ hex.linearMap_comp_eq_zero
    have hsc : sc.ShortExact :=
      ModuleCat.shortComplex_shortExact sc hex K.injective_subtype (Submodule.mkQ_surjective K)
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have hfx : Ext.precomp (Ext.mk₀ sc.f) (ModuleCat.of A U) (zero_add 1) x = 0 :=
      Subsingleton.elim _ _
    obtain ⟨y, rfl⟩ := (TauCeti.exact_precomp hsc (ModuleCat.of A U) 1 x).mp hfx
    have hy : y = 0 := Subsingleton.elim y 0
    change (Ext.mk₀ sc.g).comp y (zero_add 1) = 0
    rw [hy, Ext.comp_zero]

private lemma nontrivial_linearMap_of_jordanHolderMultiplicity_ne_zero
    {A : Type u} [Ring A] [IsArtinianRing A]
    (h3 : ∀ (S₁ S₂ : Type u) [AddCommGroup S₁] [Module A S₁] [IsSimpleModule A S₁]
      [AddCommGroup S₂] [Module A S₂] [IsSimpleModule A S₂],
      IsEmpty (S₁ ≃ₗ[A] S₂) → Subsingleton (Ext.{u} (ModuleCat.of A S₁) (ModuleCat.of A S₂) 1))
    {S : Type u} [AddCommGroup S] [Module A S] :
    ∀ (n : ℕ) (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M],
      (Module.length A M).toNat = n →
      TauCeti.jordanHolderMultiplicity A M S ≠ 0 →
      Nontrivial (M →ₗ[A] S) := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ hlen hne
    have hfin : IsFiniteLength A M := isFiniteLength_of_moduleFinite
    have hne_top : Module.length A M ≠ ⊤ := Module.length_ne_top_iff.mpr hfin
    have h0 : Module.length A M = 0 := by
      have hcast : ((Module.length A M).toNat : ℕ∞) = Module.length A M :=
        ENat.natCast_toNat hne_top
      rw [← hcast, hlen, Nat.cast_zero]
    have : Subsingleton M := Module.length_eq_zero_iff.mp h0
    exact False.elim (hne (TauCeti.jordanHolderMultiplicity_eq_zero_of_subsingleton S))
  | succ n ih =>
    intro M _ _ _ hlen hne
    have hfin : IsFiniteLength A M := isFiniteLength_of_moduleFinite
    have hnoeth : IsNoetherian A M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).1
    have hart : IsArtinian A M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).2
    have hnt : Nontrivial M := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      rw [Module.length_eq_zero, ENat.toNat_zero] at hlen
      omega
    obtain ⟨cs, hbot, htop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian A M
    have hcs_pos : 0 < cs.length := by
      by_contra h0
      have hlen0 : cs.length = 0 := Nat.eq_zero_of_not_pos h0
      have htop_bot : (⊤ : Submodule A M) = ⊥ := by
        calc (⊤ : Submodule A M) = cs.last := htop.symm
          _ = cs (Fin.last cs.length) := cs.apply_last.symm
          _ = cs (0 : Fin (cs.length + 1)) := congrArg cs (Fin.ext (by simp [hlen0]))
          _ = cs.head := cs.apply_zero
          _ = ⊥ := hbot
      exact top_ne_bot htop_bot
    let i₀ : Fin cs.length := ⟨0, hcs_pos⟩
    let U : Submodule A M := cs i₀.succ
    have hbotU : (⊥ : Submodule A M) ⋖ U := by
      have hstep := cs.step i₀
      have h0 : cs i₀.castSucc = ⊥ :=
        (congrArg cs (Fin.ext rfl)).trans (cs.apply_zero.trans hbot)
      rwa [h0] at hstep
    have hU_atom : IsAtom U := bot_covBy_iff.mp hbotU
    have : IsSimpleModule A U := isSimpleModule_iff_isAtom.mpr hU_atom
    have : Module.Finite A U := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian U)
    have : Module.Finite A (M ⧸ U) := Module.Finite.quotient A U
    have hfinQ : IsFiniteLength A (M ⧸ U) := isFiniteLength_of_moduleFinite
    have hlen_add : Module.length A M = Module.length A U + Module.length A (M ⧸ U) :=
      Module.length_eq_add_of_exact U.subtype U.mkQ U.injective_subtype
        (Submodule.mkQ_surjective U) (LinearMap.exact_subtype_mkQ U)
    have hlenU : Module.length A U = 1 := Module.length_eq_one A U
    have hlenQ : (Module.length A (M ⧸ U)).toNat = n := by
      have hneM : Module.length A M ≠ ⊤ := Module.length_ne_top_iff.mpr hfin
      have hneQ : Module.length A (M ⧸ U) ≠ ⊤ := Module.length_ne_top_iff.mpr hfinQ
      rw [hlenU, ← ENat.natCast_toNat hneM, ← ENat.natCast_toNat hneQ, hlen] at hlen_add
      norm_cast at hlen_add
      omega
    have hadd :
        TauCeti.jordanHolderMultiplicity A M S =
          TauCeti.jordanHolderMultiplicity A U S +
            TauCeti.jordanHolderMultiplicity A (M ⧸ U) S :=
      TauCeti.jordanHolderMultiplicity_eq_submodule_add_quotient U
    by_cases hQ : TauCeti.jordanHolderMultiplicity A (M ⧸ U) S = 0
    · have hU_ne : TauCeti.jordanHolderMultiplicity A U S ≠ 0 := by omega
      have hnonempty : Nonempty (U ≃ₗ[A] S) := by
        by_contra hempty
        rw [not_nonempty_iff] at hempty
        exact hU_ne
          (TauCeti.jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule
            S hempty)
      obtain ⟨e⟩ := hnonempty
      have hQU : TauCeti.jordanHolderMultiplicity A (M ⧸ U) U = 0 := by
        rw [TauCeti.jordanHolderMultiplicity_congr e]
        exact hQ
      have hExt : Subsingleton (Ext.{u} (ModuleCat.of A (M ⧸ U)) (ModuleCat.of A U) 1) :=
        ext_one_subsingleton_of_jordanHolderMultiplicity_eq_zero h3
          (Module.length A (M ⧸ U)).toNat (M ⧸ U) rfl hQU
      have hex : Function.Exact U.subtype U.mkQ := LinearMap.exact_subtype_mkQ U
      let sc : ShortComplex (ModuleCat.{u} A) :=
        ModuleCat.shortComplexOfCompEqZero U.subtype U.mkQ hex.linearMap_comp_eq_zero
      have hsc : sc.ShortExact :=
        ModuleCat.shortComplex_shortExact sc hex U.injective_subtype (Submodule.mkQ_surjective U)
      obtain ⟨ψ, hψ⟩ := hsc.moduleCat_exists_comp_eq_of_ext_eq_zero
        (Y := ModuleCat.of A U) (fun x ↦ Subsingleton.elim x 0) LinearMap.id
      let f : M →ₗ[A] S := e.toLinearMap ∘ₗ ψ
      have : Nontrivial U := IsSimpleModule.nontrivial A U
      obtain ⟨u, hu⟩ := exists_ne (0 : U)
      refine ⟨⟨f, 0, fun h0 ↦ hu (e.injective ?_)⟩⟩
      have hfu : f u.1 = 0 := LinearMap.congr_fun h0 u.1
      have hψu : ψ u.1 = u := LinearMap.congr_fun hψ u
      simpa [f, hψu] using hfu
    · obtain ⟨g, g', hgg'⟩ := ih (M ⧸ U) hlenQ hQ
      refine ⟨⟨g ∘ₗ U.mkQ, g' ∘ₗ U.mkQ, fun heq ↦ hgg' (LinearMap.ext fun y ↦ ?_)⟩⟩
      obtain ⟨m, rfl⟩ := U.mkQ_surjective y
      exact LinearMap.congr_fun heq m

private lemma isCoKasch_of_ext_one_subsingleton {A : Type u} [Ring A] [IsArtinianRing A]
    (h3 : ∀ (S₁ S₂ : Type u) [AddCommGroup S₁] [Module A S₁] [IsSimpleModule A S₁]
      [AddCommGroup S₂] [Module A S₂] [IsSimpleModule A S₂],
      IsEmpty (S₁ ≃ₗ[A] S₂) → Subsingleton (Ext.{u} (ModuleCat.of A S₁) (ModuleCat.of A S₂) 1)) :
    ∀ (M : Type u) [AddCommGroup M] [Module A M], Module.Finite A M → IsCoKasch A M := by
  intro M _ _ _
  have h21 :
      (∀ (S : Type u) [AddCommGroup S] [Module A S],
        IsSimpleModule A S → IsSubfactor A M S → Nontrivial (M →ₗ[A] S)) →
        IsCoKasch A M :=
    ((isCoKasch_tfae (R := A) (M := M)).out 2 1).mp
  refine h21 fun S _ _ _ hS ↦ ?_
  obtain ⟨K, T, ⟨e⟩⟩ := (isSubfactor_def A M S).mp hS
  have hfinM : IsFiniteLength A M := isFiniteLength_of_moduleFinite
  have : IsNoetherian A M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinM).1
  have : IsArtinian A M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinM).2
  have : Module.Finite A (M ⧸ K) := Module.Finite.quotient A K
  have hfinQ : IsFiniteLength A (M ⧸ K) := isFiniteLength_of_moduleFinite
  have : IsNoetherian A (M ⧸ K) := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinQ).1
  have : IsArtinian A (M ⧸ K) := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinQ).2
  have : IsSimpleModule A T := IsSimpleModule.congr e.symm
  have : Module.Finite A T := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian T)
  have hfinT : IsFiniteLength A T := isFiniteLength_of_moduleFinite
  have : IsNoetherian A T := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinT).1
  have : IsArtinian A T := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinT).2
  have hle1 : TauCeti.jordanHolderMultiplicity A T S ≤
      TauCeti.jordanHolderMultiplicity A (M ⧸ K) S :=
    TauCeti.jordanHolderMultiplicity_le_of_injective T.subtype T.injective_subtype
  have hle2 : TauCeti.jordanHolderMultiplicity A (M ⧸ K) S ≤
      TauCeti.jordanHolderMultiplicity A M S :=
    TauCeti.jordanHolderMultiplicity_le_of_surjective K.mkQ (Submodule.mkQ_surjective K)
  have hT1 : TauCeti.jordanHolderMultiplicity A T S = 1 :=
    TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv S e.symm
  have hne0 : TauCeti.jordanHolderMultiplicity A M S ≠ 0 := by omega
  exact nontrivial_linearMap_of_jordanHolderMultiplicity_ne_zero h3
    (Module.length A M).toNat M rfl hne0

/-- **Proposition 3.7** (left Artinian form): over a left Artinian ring `A`, all modules being
co-Kasch, all finitely generated modules being co-Kasch, vanishing of `Ext¹(S₁, S₂)` for
nonisomorphic simple modules, and `A` being a left $H$-ring are equivalent. -/
theorem prop_3_7_left_tfae (A : Type u) [Ring A] [IsArtinianRing A] :
    List.TFAE [
      ∀ (M : Type u) [AddCommGroup M] [Module A M], IsCoKasch A M,
      ∀ (M : Type u) [AddCommGroup M] [Module A M], Module.Finite A M → IsCoKasch A M,
      ∀ (S₁ S₂ : Type u) [AddCommGroup S₁] [Module A S₁] [IsSimpleModule A S₁]
        [AddCommGroup S₂] [Module A S₂] [IsSimpleModule A S₂],
        IsEmpty (S₁ ≃ₗ[A] S₂) →
          Subsingleton (Ext.{u} (ModuleCat.of A S₁) (ModuleCat.of A S₂) 1),
      IsHRing A
    ] := by
  tfae_have 1 → 2 := fun h M _ _ _ ↦ h M
  tfae_have 2 → 4 := fun h2 ↦
    isHRing_of_forall_cyclic_subfactor_isCoKasch fun S E _ _ _ _ _ i _ a ↦ by
      have : Module.Finite A (Submodule.span A {a}) :=
        Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton a)
      exact ⟨isArtinian_of_fg_of_artinian _ (Submodule.fg_span_singleton a),
        fun T _ _ hT ↦ h2 T (moduleFinite_of_isArtinianRing_of_isSubfactor hT)⟩
  tfae_have 4 → 1 := fun hH M _ _ ↦
    forall_isCoKasch_of_isHRing_of_isMaxRing hH isMaxRing_of_isArtinianRing M
  tfae_have 4 → 3 := fun hH S₁ S₂ _ _ _ _ _ _ hne ↦ ext_one_subsingleton_of_isHRing hH hne
  tfae_have 3 → 2 := isCoKasch_of_ext_one_subsingleton
  tfae_finish

/-- **Proposition 3.7** (`main.tex:501-521`): over a right Artinian ring `R`, the following are
equivalent:
1. every right `R`-module in `Type u` is co-Kasch;
2. every finitely generated right `R`-module in `Type u` is co-Kasch;
3. `Ext¹(S₁, S₂) = 0` for all nonisomorphic simple right `R`-modules `S₁` and `S₂`;
4. `R` is a right $H$-ring. -/
theorem prop_3_7_tfae (R : Type u) [Ring R] [IsArtinianRing Rᵐᵒᵖ] :
    List.TFAE [
      ∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M], IsCoKasch Rᵐᵒᵖ M,
      ∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M], Module.Finite Rᵐᵒᵖ M → IsCoKasch Rᵐᵒᵖ M,
      ∀ (S₁ S₂ : Type u) [AddCommGroup S₁] [Module Rᵐᵒᵖ S₁] [IsSimpleModule Rᵐᵒᵖ S₁]
        [AddCommGroup S₂] [Module Rᵐᵒᵖ S₂] [IsSimpleModule Rᵐᵒᵖ S₂],
        IsEmpty (S₁ ≃ₗ[Rᵐᵒᵖ] S₂) →
          Subsingleton (Ext.{u} (ModuleCat.of Rᵐᵒᵖ S₁) (ModuleCat.of Rᵐᵒᵖ S₂) 1),
      IsRightHRing R
    ] := by
  simpa only [isRightHRing_iff] using prop_3_7_left_tfae Rᵐᵒᵖ

/-- **Universe-polymorphic Proposition 3.7 `(3) ⇒ (1)`** (left Artinian): if `Ext¹(S₁, S₂) = 0`
for all nonisomorphic simple `A`-modules in `Type u`, then every left `A`-module in an arbitrary
universe `v` is co-Kasch. -/
theorem forall_isCoKasch_univ_of_ext_eq_zero_left {A : Type u} [Ring A] [IsArtinianRing A]
    (h3 : ∀ (S₁ S₂ : Type u) [AddCommGroup S₁] [Module A S₁] [IsSimpleModule A S₁]
      [AddCommGroup S₂] [Module A S₂] [IsSimpleModule A S₂],
      IsEmpty (S₁ ≃ₗ[A] S₂) → Subsingleton (Ext.{u} (ModuleCat.of A S₁) (ModuleCat.of A S₂) 1)) :
    ∀ (M : Type v) [AddCommGroup M] [Module A M], IsCoKasch A M := by
  have hH : IsHRing A := ((prop_3_7_left_tfae A).out 3 4).mp h3
  exact forall_isCoKasch_of_isHRing_of_isMaxRing hH isMaxRing_of_isArtinianRing

/-- **Universe-polymorphic Proposition 3.7 `(3) ⇒ (1)`**: over a right Artinian ring `R`, if
`Ext¹(S₁, S₂) = 0` for all nonisomorphic simple right `R`-modules in `Type u`, then every right
`R`-module in an arbitrary universe `v` is co-Kasch. -/
theorem forall_isCoKasch_univ_of_ext_eq_zero {R : Type u} [Ring R] [IsArtinianRing Rᵐᵒᵖ]
    (h3 : ∀ (S₁ S₂ : Type u) [AddCommGroup S₁] [Module Rᵐᵒᵖ S₁] [IsSimpleModule Rᵐᵒᵖ S₁]
      [AddCommGroup S₂] [Module Rᵐᵒᵖ S₂] [IsSimpleModule Rᵐᵒᵖ S₂],
      IsEmpty (S₁ ≃ₗ[Rᵐᵒᵖ] S₂) →
        Subsingleton (Ext.{u} (ModuleCat.of Rᵐᵒᵖ S₁) (ModuleCat.of Rᵐᵒᵖ S₂) 1)) :
    ∀ (M : Type v) [AddCommGroup M] [Module Rᵐᵒᵖ M], IsCoKasch Rᵐᵒᵖ M := by
  have hR : IsRightHRing R := ((prop_3_7_tfae R).out 3 4).mp h3
  exact forall_isCoKasch_of_isArtinianRing_of_isRightHRing hR

end Prop3_7

section Prop3_8

private lemma isCoKasch_prod {A : Type u} {M₁ : Type v} {M₂ : Type w} [Ring A]
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    (h₁ : IsCoKasch A M₁) (h₂ : IsCoKasch A M₂) :
    IsCoKasch A (M₁ × M₂) := by
  refine isCoKasch_iff.mpr fun K S _ ↦ ?_
  let N := (M₁ × M₂) ⧸ K
  let f : M₁ × M₂ →ₗ[A] N := K.mkQ
  let f₁ : M₁ →ₗ[A] N := f ∘ₗ LinearMap.inl A M₁ M₂
  let R₁ : Submodule A N := LinearMap.range f₁
  by_cases hdisj : R₁ ⊓ S = ⊥
  · let q : N →ₗ[A] N ⧸ R₁ := R₁.mkQ
    let iS : S →ₗ[A] N ⧸ R₁ := q ∘ₗ S.subtype
    have hiS_inj : Function.Injective iS := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, Submodule.ker_mkQ]
      exact eq_bot_iff.mpr fun s hs ↦
        (Submodule.mem_bot A).mpr (Subtype.ext ((Submodule.mem_bot A).mp
          (hdisj ▸ (⟨hs, s.2⟩ : s.1 ∈ R₁ ⊓ S))))
    let g₂ : M₂ →ₗ[A] N ⧸ R₁ := q ∘ₗ f ∘ₗ LinearMap.inr A M₁ M₂
    have hg₂_surj : Function.Surjective g₂ := fun z ↦ by
      obtain ⟨y, rfl⟩ := R₁.mkQ_surjective z
      obtain ⟨⟨m₁, m₂⟩, rfl⟩ := K.mkQ_surjective y
      refine ⟨m₂, ?_⟩
      change q (f (0, m₂)) = q (f (m₁, m₂))
      have hsub : f (m₁, m₂) - f (0, m₂) = f₁ m₁ := by
        rw [← map_sub]
        simp [f₁]
      rw [← sub_eq_zero, ← map_sub, ← neg_sub, map_neg, neg_eq_zero, hsub]
      exact (Submodule.Quotient.mk_eq_zero R₁).mpr ⟨m₁, rfl⟩
    have hS_sub : IsSubfactor A M₂ S :=
      isSubfactor_iff_exists_injective.mpr
        ⟨LinearMap.ker g₂, (g₂.quotKerEquivOfSurjective hg₂_surj).symm.toLinearMap ∘ₗ iS,
          (g₂.quotKerEquivOfSurjective hg₂_surj).symm.injective.comp hiS_inj⟩
    obtain ⟨φ, hφ⟩ := h₂.exists_surjective_of_isSubfactor hS_sub
    exact ⟨φ ∘ₗ LinearMap.snd A M₁ M₂, hφ.comp LinearMap.snd_surjective⟩
  · have hS_atom : IsAtom S := isSimpleModule_iff_isAtom.mp inferInstance
    have hR₁_le : S ≤ R₁ := by
      by_contra hnot
      have hlt : R₁ ⊓ S < S := lt_of_le_of_ne inf_le_right fun heq ↦ hnot (heq ▸ inf_le_left)
      exact hdisj (hS_atom.2 _ hlt)
    let j : S →ₗ[A] M₁ ⧸ LinearMap.ker f₁ :=
      f₁.quotKerEquivRange.symm.toLinearMap ∘ₗ Submodule.inclusion hR₁_le
    have hj_inj : Function.Injective j :=
      f₁.quotKerEquivRange.symm.injective.comp (Submodule.inclusion_injective hR₁_le)
    have hS_sub : IsSubfactor A M₁ S :=
      isSubfactor_iff_exists_injective.mpr ⟨LinearMap.ker f₁, j, hj_inj⟩
    obtain ⟨φ, hφ⟩ := h₁.exists_surjective_of_isSubfactor hS_sub
    exact ⟨φ ∘ₗ LinearMap.fst A M₁ M₂, hφ.comp LinearMap.fst_surjective⟩

private lemma nontrivial_linearMap_iff_nonempty_equiv_top {A : Type u} {P : Type v} {S : Type w}
    [Ring A] [IsArtinianRing A]
    [AddCommGroup P] [Module A P] [Module.Projective A P]
    (hP : TauCeti.IsIndecomposableModule A P)
    [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    Nontrivial (P →ₗ[A] S) ↔
      Nonempty ((P ⧸ Ring.jacobson A • (⊤ : Submodule A P)) ≃ₗ[A] S) := by
  have : IsSimpleModule A (P ⧸ Ring.jacobson A • (⊤ : Submodule A P)) :=
    TauCeti.isIndecomposableModule_iff_isSimpleModule_quotient_jacobson_smul_top.mp hP
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  constructor
  · intro hnt
    obtain ⟨f, hf⟩ := exists_ne (0 : P →ₗ[A] S)
    have hsurj : Function.Surjective f := LinearMap.surjective_of_ne_zero hf
    exact ⟨hP.quotientJacobsonEquivOfSurjective S f hsurj⟩
  · rintro ⟨e⟩
    have hsurj : Function.Surjective
        (e.toLinearMap ∘ₗ (Ring.jacobson A • (⊤ : Submodule A P)).mkQ) :=
      e.surjective.comp (Submodule.mkQ_surjective _)
    exact exists_surjective_iff_nontrivial_linearMap_of_isSimpleModule.mp ⟨_, hsurj⟩

private lemma isSubfactor_iff_jordanHolderMultiplicity_ne_zero {A : Type u} {M : Type v}
    {S : Type w} [Ring A] [IsArtinianRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    IsSubfactor A M S ↔ TauCeti.jordanHolderMultiplicity A M S ≠ 0 := by
  have hfinM : IsFiniteLength A M := isFiniteLength_of_moduleFinite
  have : IsNoetherian A M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinM).1
  have : IsArtinian A M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinM).2
  constructor
  · intro hS
    obtain ⟨K, T, ⟨e⟩⟩ := (isSubfactor_def A M S).mp hS
    have : Module.Finite A (M ⧸ K) := Module.Finite.quotient A K
    have hfinQ : IsFiniteLength A (M ⧸ K) := isFiniteLength_of_moduleFinite
    have : IsNoetherian A (M ⧸ K) := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinQ).1
    have : IsArtinian A (M ⧸ K) := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinQ).2
    have : IsSimpleModule A T := IsSimpleModule.congr e.symm
    have : Module.Finite A T := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian T)
    have hfinT : IsFiniteLength A T := isFiniteLength_of_moduleFinite
    have : IsNoetherian A T := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinT).1
    have : IsArtinian A T := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinT).2
    have h1 : TauCeti.jordanHolderMultiplicity A T S = 1 :=
      TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv S e.symm
    have h2 : TauCeti.jordanHolderMultiplicity A T S ≤
        TauCeti.jordanHolderMultiplicity A (M ⧸ K) S :=
      TauCeti.jordanHolderMultiplicity_le_of_injective T.subtype T.injective_subtype
    have h3 : TauCeti.jordanHolderMultiplicity A (M ⧸ K) S ≤
        TauCeti.jordanHolderMultiplicity A M S :=
      TauCeti.jordanHolderMultiplicity_le_of_surjective K.mkQ (Submodule.mkQ_surjective K)
    omega
  · intro hne
    obtain ⟨cs, hbot, htop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian A M
    obtain ⟨i, hi⟩ := (TauCeti.jordanHolderMultiplicity_ne_zero_iff cs hbot htop S).mp hne
    obtain ⟨hi_iso⟩ := (TauCeti.isCompositionFactorAt_iff.mp hi)
    let K := cs i.castSucc
    let B := cs i.succ
    let f : B →ₗ[A] M ⧸ K := K.mkQ ∘ₗ B.subtype
    have hker : LinearMap.ker f = Submodule.comap B.subtype K := by
      ext x
      simp [f, LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    let eQ : (B ⧸ Submodule.comap B.subtype K) ≃ₗ[A] LinearMap.range f :=
      (Submodule.quotEquivOfEq _ _ hker.symm).trans f.quotKerEquivRange
    have hinj : Function.Injective
        ((LinearMap.range f).subtype ∘ₗ eQ.toLinearMap ∘ₗ hi_iso.symm.toLinearMap) :=
      (LinearMap.range f).injective_subtype.comp (eQ.injective.comp hi_iso.symm.injective)
    exact isSubfactor_iff_exists_injective.mpr ⟨K, _, hinj⟩

private lemma isCoKasch_indecomposable_projective_iff {A : Type u} {P : Type v}
    [Ring A] [IsArtinianRing A]
    [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
    (hP : TauCeti.IsIndecomposableModule A P) :
    IsCoKasch A P ↔
      ∀ (S : Type u) [AddCommGroup S] [Module A S], IsSimpleModule A S →
        IsEmpty ((P ⧸ Ring.jacobson A • (⊤ : Submodule A P)) ≃ₗ[A] S) →
        TauCeti.jordanHolderMultiplicity A P S = 0 := by
  have h12 : IsCoKasch A P ↔ ∀ (S : Type u) [AddCommGroup S] [Module A S],
      IsSimpleModule A S → IsSubfactor A P S → Nontrivial (P →ₗ[A] S) :=
    (isCoKasch_tfae (R := A) (M := P)).out 1 2
  rw [h12]
  constructor
  · intro h S _ _ _ hne
    by_contra hmult
    have hsub : IsSubfactor A P S :=
      (isSubfactor_iff_jordanHolderMultiplicity_ne_zero (M := P)).mpr hmult
    have hnt : Nontrivial (P →ₗ[A] S) := h S inferInstance hsub
    obtain ⟨e⟩ := (nontrivial_linearMap_iff_nonempty_equiv_top hP).mp hnt
    exact hne.false e
  · intro h S _ _ _ hsub
    have hmult : TauCeti.jordanHolderMultiplicity A P S ≠ 0 :=
      (isSubfactor_iff_jordanHolderMultiplicity_ne_zero (M := P)).mp hsub
    have hnonempty : Nonempty ((P ⧸ Ring.jacobson A • (⊤ : Submodule A P)) ≃ₗ[A] S) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact hmult (h S inferInstance hempty)
    exact (nontrivial_linearMap_iff_nonempty_equiv_top hP).mpr hnonempty

/-- **Universe-polymorphic Proposition 3.8 `(2) ⇒ (1)`** (left Artinian): if every principal
indecomposable left ideal `Ae` is co-Kasch, then every finitely generated projective left
`A`-module in an arbitrary universe `v` is co-Kasch. -/
theorem forall_fg_projective_isCoKasch_univ_of_isPrimitiveIdempotent_left {A : Type u}
    [Ring A] [IsArtinianRing A]
    (h : ∀ e : A, TauCeti.IsPrimitiveIdempotent e → IsCoKasch A (Ideal.span {e} : Ideal A)) :
    ∀ (M : Type v) [AddCommGroup M] [Module A M],
      Module.Finite A M → Module.Projective A M → IsCoKasch A M := by
  suffices hlen : ∀ (n : ℕ) (M : Type v) [AddCommGroup M] [Module A M],
      Module.Finite A M → Module.Projective A M → (Module.length A M).toNat = n →
      IsCoKasch A M from fun M _ _ _ _ ↦ hlen (Module.length A M).toNat M ‹_› ‹_› rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M _ _ _ _ hlen
    rcases subsingleton_or_nontrivial M with hsub | hnt
    · exact isCoKasch_of_subsingleton
    · have hfin : IsFiniteLength A M := isFiniteLength_of_moduleFinite
      have hnoeth : IsNoetherian A M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).1
      have hart : IsArtinian A M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).2
      obtain ⟨N, Q, hcompl, hNind⟩ :=
        TauCeti.exists_isCompl_isIndecomposableModule (A := A) (M := M)
      have : Module.Finite A N := Module.Finite.of_isCompl hcompl
      have : Module.Projective A N := Module.Projective.of_isCompl hcompl
      have : Module.Finite A Q := Module.Finite.of_isCompl hcompl.symm
      have : Module.Projective A Q := Module.Projective.of_isCompl hcompl.symm
      obtain ⟨k, e, he, hprim⟩ :=
        TauCeti.exists_completeOrthogonalIdempotents_isPrimitiveIdempotent A
      obtain ⟨i, ⟨eN⟩⟩ := he.exists_nonempty_linearEquiv_span_singleton hprim N hNind
      have hNck : IsCoKasch A N := (isCoKasch_congr eN).mpr (h (e i) (hprim i))
      have hN_ne : N ≠ ⊥ := (Submodule.nontrivial_iff_ne_bot).mp hNind.nontrivial
      have hQ_ne : Q ≠ ⊤ := fun htop ↦ hN_ne (disjoint_top.mp (htop ▸ hcompl.disjoint))
      have hlen_lt : Module.length A Q < Module.length A M := Submodule.length_lt hQ_ne
      have hne_top : Module.length A M ≠ ⊤ := Module.length_ne_top_iff.mpr hfin
      have hfinQ : IsFiniteLength A Q := isFiniteLength_of_moduleFinite
      have hne_topQ : Module.length A Q ≠ ⊤ := Module.length_ne_top_iff.mpr hfinQ
      have hQ_lt : (Module.length A Q).toNat < n := by
        rw [← hlen]
        have h1 : ((Module.length A Q).toNat : ℕ∞) = Module.length A Q :=
          ENat.natCast_toNat hne_topQ
        have h2 : ((Module.length A M).toNat : ℕ∞) = Module.length A M :=
          ENat.natCast_toNat hne_top
        rw [← h1, ← h2, Nat.cast_lt] at hlen_lt
        exact hlen_lt
      have hQck : IsCoKasch A Q := ih (Module.length A Q).toNat hQ_lt Q ‹_› ‹_› rfl
      have hNQ : IsCoKasch A (N × Q) := isCoKasch_prod hNck hQck
      exact (isCoKasch_congr (Submodule.prodEquivOfIsCompl N Q hcompl)).mp hNQ

/-- **Universe-polymorphic Proposition 3.8 `(2) ⇒ (1)`**: over a right Artinian ring `R`, if every
principal indecomposable right `R`-module is co-Kasch, then every finitely generated projective
right `R`-module in an arbitrary universe `v` is co-Kasch. -/
theorem forall_fg_projective_isCoKasch_univ_of_isPrimitiveIdempotent {R : Type u}
    [Ring R] [IsArtinianRing Rᵐᵒᵖ]
    (h : ∀ e : Rᵐᵒᵖ, TauCeti.IsPrimitiveIdempotent e →
      IsCoKasch Rᵐᵒᵖ (Ideal.span {e} : Ideal Rᵐᵒᵖ)) :
    ∀ (M : Type v) [AddCommGroup M] [Module Rᵐᵒᵖ M],
      Module.Finite Rᵐᵒᵖ M → Module.Projective Rᵐᵒᵖ M → IsCoKasch Rᵐᵒᵖ M :=
  forall_fg_projective_isCoKasch_univ_of_isPrimitiveIdempotent_left h

/-- Equivalence between co-Kaschness of all principal indecomposable left ideals `Ae` and of all
members of an exhaustive family `P` of indecomposable finitely generated projective left
modules. -/
theorem forall_isPrimitiveIdempotent_isCoKasch_iff_forall_family_left {A : Type u}
    [Ring A] [IsArtinianRing A] {I : Type v}
    (P : I → (TauCeti.finiteProjectiveModules A).FullSubcategory)
    (hind : ∀ i, TauCeti.IsIndecomposableModule A (P i).obj)
    (hPexhaustive : TauCeti.IsExhaustiveIndecomposableProjectiveFamily P) :
    (∀ e : A, TauCeti.IsPrimitiveIdempotent e → IsCoKasch A (Ideal.span {e} : Ideal A)) ↔
      (∀ i : I, IsCoKasch A (P i).obj) := by
  constructor
  · intro h i
    obtain ⟨k, e, he, hprim⟩ :=
      TauCeti.exists_completeOrthogonalIdempotents_isPrimitiveIdempotent A
    obtain ⟨j, ⟨eqv⟩⟩ := he.exists_nonempty_linearEquiv_span_singleton hprim (P i).obj (hind i)
    exact (isCoKasch_congr eqv).mpr (h (e j) (hprim j))
  · intro h e he
    have : Module.Finite A (Ideal.span {e} : Ideal A) :=
      Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton e)
    have : Module.Projective A (Ideal.span {e} : Ideal A) :=
      he.isIdempotentElem.projective_span_singleton
    let X : (TauCeti.finiteProjectiveModules A).FullSubcategory :=
      ⟨ModuleCat.of A (Ideal.span {e} : Ideal A),
        TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩
    obtain ⟨i, ⟨eqv⟩⟩ :=
      (TauCeti.isExhaustiveIndecomposableProjectiveFamily_iff P).mp hPexhaustive X
        he.isIndecomposableModule
    exact (isCoKasch_congr eqv).mpr (h i)

/-- Equivalence between co-Kaschness of all principal indecomposable right ideals `eR`
(`Ideal.span {e}` over `Rᵐᵒᵖ`) and of all members of an exhaustive family `P` of indecomposable
finitely generated projective right `R`-modules. -/
theorem forall_isPrimitiveIdempotent_isCoKasch_iff_forall_family {R : Type u}
    [Ring R] [IsArtinianRing Rᵐᵒᵖ] {I : Type v}
    (P : I → (TauCeti.finiteProjectiveModules Rᵐᵒᵖ).FullSubcategory)
    (hind : ∀ i, TauCeti.IsIndecomposableModule Rᵐᵒᵖ (P i).obj)
    (hPexhaustive : TauCeti.IsExhaustiveIndecomposableProjectiveFamily P) :
    (∀ e : Rᵐᵒᵖ, TauCeti.IsPrimitiveIdempotent e →
        IsCoKasch Rᵐᵒᵖ (Ideal.span {e} : Ideal Rᵐᵒᵖ)) ↔
      (∀ i : I, IsCoKasch Rᵐᵒᵖ (P i).obj) :=
  forall_isPrimitiveIdempotent_isCoKasch_iff_forall_family_left P hind hPexhaustive

/-- Equivalence between `∀ e : Rᵐᵒᵖ, IsPrimitiveIdempotent e → IsCoKasch Rᵐᵒᵖ (Ideal.span {e})`
and the explicit right-ideal formulation `∀ e : R, IsPrimitiveIdempotent (op e) →
IsCoKasch Rᵐᵒᵖ (Submodule.span Rᵐᵒᵖ {e})`. -/
theorem forall_isPrimitiveIdempotent_op_isCoKasch_iff {R : Type u} [Ring R] :
    (∀ e : Rᵐᵒᵖ, TauCeti.IsPrimitiveIdempotent e →
        IsCoKasch Rᵐᵒᵖ (Ideal.span {e} : Ideal Rᵐᵒᵖ)) ↔
      (∀ e : R, TauCeti.IsPrimitiveIdempotent (MulOpposite.op e) →
        IsCoKasch Rᵐᵒᵖ (Submodule.span Rᵐᵒᵖ {e} : Submodule Rᵐᵒᵖ R)) := by
  let φ := opLinearEquiv R
  let spanEquiv (e : R) :
      (Submodule.span Rᵐᵒᵖ {e} : Submodule Rᵐᵒᵖ R) ≃ₗ[Rᵐᵒᵖ]
        (Ideal.span {MulOpposite.op e} : Ideal Rᵐᵒᵖ) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨φ x, by
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx
        refine Ideal.mem_span_singleton'.mpr ⟨r, ?_⟩
        rw [← hr, map_smul, opLinearEquiv_apply, smul_eq_mul]⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨φ.symm y, by
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hy
        refine Submodule.mem_span_singleton.mpr ⟨r, ?_⟩
        rw [← hr, ← smul_eq_mul, ← opLinearEquiv_apply (R := R) e, ← map_smul,
          φ.symm_apply_apply]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (φ.left_inv x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (φ.right_inv y)
      map_add' := fun _ _ ↦ Subtype.ext (φ.map_add _ _)
      map_smul' := fun r x ↦ Subtype.ext (φ.map_smul r x.1) }
  constructor
  · intro h e he
    exact (isCoKasch_congr (spanEquiv e)).mpr (h (MulOpposite.op e) he)
  · intro h e he
    have hop : MulOpposite.op (MulOpposite.unop e) = e := MulOpposite.op_unop e
    exact (isCoKasch_congr (hop ▸ spanEquiv (MulOpposite.unop e))).mp
      (h (MulOpposite.unop e) (hop.symm ▸ he))

/-- **Universe-polymorphic Proposition 3.8 `(1) ⇔ (2)`** (left Artinian): every principal
indecomposable left ideal `Ae` is co-Kasch iff every finitely generated projective left `A`-module
in `Type (max u v)` is co-Kasch. -/
theorem forall_fg_projective_isCoKasch_univ_iff_isPrimitiveIdempotent_left {A : Type u}
    [Ring A] [IsArtinianRing A] :
    (∀ (M : Type max u v) [AddCommGroup M] [Module A M],
        Module.Finite A M → Module.Projective A M → IsCoKasch A M) ↔
      (∀ e : A, TauCeti.IsPrimitiveIdempotent e → IsCoKasch A (Ideal.span {e} : Ideal A)) := by
  constructor
  · intro h e he
    let I : Ideal A := Ideal.span {e}
    have hfin : Module.Finite A I := Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton e)
    have hproj : Module.Projective A I := he.isIdempotentElem.projective_span_singleton
    let φ : I ≃ₗ[A] ULift.{v} I := ULift.moduleEquiv.symm
    have : Module.Finite A (ULift.{v} I) := Module.Finite.equiv φ
    have : Module.Projective A (ULift.{v} I) := Module.Projective.of_equiv φ
    exact (isCoKasch_congr φ).mpr (h (ULift.{v} I) inferInstance inferInstance)
  · exact forall_fg_projective_isCoKasch_univ_of_isPrimitiveIdempotent_left

/-- **Universe-polymorphic Proposition 3.8 `(1) ⇔ (2)`**: every principal indecomposable right
ideal `eR` is co-Kasch iff every finitely generated projective right `R`-module in
`Type (max u v)` is co-Kasch. -/
theorem forall_fg_projective_isCoKasch_univ_iff_isPrimitiveIdempotent {R : Type u}
    [Ring R] [IsArtinianRing Rᵐᵒᵖ] :
    (∀ (M : Type max u v) [AddCommGroup M] [Module Rᵐᵒᵖ M],
        Module.Finite Rᵐᵒᵖ M → Module.Projective Rᵐᵒᵖ M → IsCoKasch Rᵐᵒᵖ M) ↔
      (∀ e : Rᵐᵒᵖ, TauCeti.IsPrimitiveIdempotent e →
        IsCoKasch Rᵐᵒᵖ (Ideal.span {e} : Ideal Rᵐᵒᵖ)) :=
  forall_fg_projective_isCoKasch_univ_iff_isPrimitiveIdempotent_left

/-- **Proposition 3.8** (left Artinian form): for any matching exhaustive families `P` of
indecomposable finitely generated projective left `A`-modules and `S` of simple left `A`-modules
satisfying `hcover`, the following are equivalent:
1. every finitely generated projective left `A`-module is co-Kasch;
2. every principal indecomposable left ideal `Ae` is co-Kasch;
3. the Cartan matrix of `(P, S)` is diagonal. -/
theorem prop_3_8_left_tfae {A : Type u} [Ring A] [IsArtinianRing A]
    {I : Type v} [Fintype I]
    (P : I → (TauCeti.finiteProjectiveModules A).FullSubcategory)
    (S : I → FGModuleCat.{u} A) [∀ i, IsSimpleModule A (S i)]
    (hind : ∀ i, TauCeti.IsIndecomposableModule A (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj))
    (hPexhaustive : TauCeti.IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j))
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S)
    (hcover : ∀ i, Nontrivial ((P i).obj →ₗ[A] S i)) :
    List.TFAE [
      ∀ (M : Type u) [AddCommGroup M] [Module A M],
        Module.Finite A M → Module.Projective A M → IsCoKasch A M,
      ∀ e : A, TauCeti.IsPrimitiveIdempotent e → IsCoKasch A (Ideal.span {e} : Ideal A),
      (TauCeti.cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).IsDiag
    ] := by
  have h12 :
      (∀ (M : Type u) [AddCommGroup M] [Module A M],
          Module.Finite A M → Module.Projective A M → IsCoKasch A M) ↔
        (∀ e : A, TauCeti.IsPrimitiveIdempotent e → IsCoKasch A (Ideal.span {e} : Ideal A)) := by
    simpa using
      forall_fg_projective_isCoKasch_univ_iff_isPrimitiveIdempotent_left.{u, u} (A := A)
  have h2fam :
      (∀ e : A, TauCeti.IsPrimitiveIdempotent e → IsCoKasch A (Ideal.span {e} : Ideal A)) ↔
        (∀ i : I, IsCoKasch A (P i).obj) :=
    forall_isPrimitiveIdempotent_isCoKasch_iff_forall_family_left P hind hPexhaustive
  have hfam3 :
      (∀ j : I, IsCoKasch A (P j).obj) ↔
        (TauCeti.cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).IsDiag := by
    constructor
    · intro h i j hij
      rw [TauCeti.cartanMatrix_apply]
      obtain ⟨ej⟩ := (nontrivial_linearMap_iff_nonempty_equiv_top (hind j)).mp (hcover j)
      have hne : IsEmpty (((P j).obj ⧸ Ring.jacobson A • (⊤ : Submodule A (P j).obj)) ≃ₗ[A]
          S i) :=
        ⟨fun eji ↦ (hSnoniso hij).false (eji.symm.trans ej)⟩
      have h0 := ((isCoKasch_indecomposable_projective_iff (hind j)).mp (h j))
        (S i) inferInstance hne
      exact Nat.cast_eq_zero.mpr h0
    · intro hdiag j
      refine (isCoKasch_indecomposable_projective_iff (hind j)).mpr fun U _ _ _ hne ↦ ?_
      have : Module.Finite A U := by
        obtain ⟨𝔪, _, ⟨e⟩⟩ :=
          isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule A U)
        have : Module.Finite A (A ⧸ 𝔪) := Module.Finite.quotient A 𝔪
        exact Module.Finite.equiv e.symm
      obtain ⟨i, ⟨eU⟩⟩ :=
        (TauCeti.isExhaustiveSimpleFamily_iff S).mp hSexhaustive
          (FGModuleCat.of A U) inferInstance
      obtain ⟨ej⟩ := (nontrivial_linearMap_iff_nonempty_equiv_top (hind j)).mp (hcover j)
      have hij : i ≠ j := fun hEq ↦ hne.false (ej.trans ((hEq ▸ eU.symm)))
      have hC0 := hdiag hij
      dsimp only at hC0
      rw [TauCeti.cartanMatrix_apply, Nat.cast_eq_zero] at hC0
      have hfinPj : IsFiniteLength A (P j).obj := isFiniteLength_of_moduleFinite
      have : IsNoetherian A (P j).obj :=
        (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinPj).1
      have : IsArtinian A (P j).obj :=
        (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinPj).2
      change TauCeti.jordanHolderMultiplicity A (P j).obj (S i) = 0 at hC0
      rw [TauCeti.jordanHolderMultiplicity_congr eU]
      exact hC0
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h2fam.trans hfam3
  tfae_finish

/-- **Proposition 3.8** (`main.tex:529-545`): over a right Artinian ring `R`, for any matching
exhaustive families `P` of principal indecomposable right `R`-modules and `S` of simple right
`R`-modules satisfying `hcover`, the following are equivalent:
1. every finitely generated projective right `R`-module is co-Kasch;
2. every principal indecomposable right `R`-module `eR` is co-Kasch;
3. the Cartan matrix of `R` is a diagonal matrix. -/
theorem prop_3_8_tfae {R : Type u} [Ring R] [IsArtinianRing Rᵐᵒᵖ]
    {I : Type v} [Fintype I]
    (P : I → (TauCeti.finiteProjectiveModules Rᵐᵒᵖ).FullSubcategory)
    (S : I → FGModuleCat.{u} Rᵐᵒᵖ) [∀ i, IsSimpleModule Rᵐᵒᵖ (S i)]
    (hind : ∀ i, TauCeti.IsIndecomposableModule Rᵐᵒᵖ (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[Rᵐᵒᵖ] ↥(P j).obj))
    (hPexhaustive : TauCeti.IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[Rᵐᵒᵖ] S j))
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S)
    (hcover : ∀ i, Nontrivial ((P i).obj →ₗ[Rᵐᵒᵖ] S i)) :
    List.TFAE [
      ∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M],
        Module.Finite Rᵐᵒᵖ M → Module.Projective Rᵐᵒᵖ M → IsCoKasch Rᵐᵒᵖ M,
      ∀ e : Rᵐᵒᵖ, TauCeti.IsPrimitiveIdempotent e →
        IsCoKasch Rᵐᵒᵖ (Ideal.span {e} : Ideal Rᵐᵒᵖ),
      (TauCeti.cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).IsDiag
    ] :=
  prop_3_8_left_tfae P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive hcover

private lemma isProjectiveCover_comp_equiv {A : Type u} {P M N : Type*} [Semiring A]
    [AddCommGroup P] [Module A P] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {f : P →ₗ[A] M} (hf : TauCeti.IsProjectiveCover f) (e : M ≃ₗ[A] N) :
    TauCeti.IsProjectiveCover (e.toLinearMap ∘ₗ f) where
  projective := hf.projective
  surjective := e.surjective.comp hf.surjective
  isSuperfluous_ker := by
    have hker : LinearMap.ker (e.toLinearMap ∘ₗ f) = LinearMap.ker f := by
      ext x
      simp [LinearMap.mem_ker]
    rw [hker]
    exact hf.isSuperfluous_ker

/-- **Existence of matching Cartan families** (left Artinian): every left Artinian ring `A`
admits finite families `P : Fin r → ...` and `S : Fin r → ...` of pairwise nonisomorphic
indecomposable finitely generated projectives and simple modules with `P i` covering `S i`. -/
theorem exists_matching_cartan_families_left (A : Type u) [Ring A] [IsArtinianRing A] :
    ∃ (r : ℕ)
      (P : Fin r → (TauCeti.finiteProjectiveModules A).FullSubcategory)
      (S : Fin r → FGModuleCat.{u} A)
      (_ : ∀ i, IsSimpleModule A (S i))
      (_ : ∀ i, TauCeti.IsIndecomposableModule A (P i).obj)
      (_ : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj))
      (_ : TauCeti.IsExhaustiveIndecomposableProjectiveFamily P)
      (_ : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j))
      (_ : TauCeti.IsExhaustiveSimpleFamily S),
      ∀ i, Nontrivial ((P i).obj →ₗ[A] S i) := by
  classical
  obtain ⟨n, e, he, hprim⟩ := TauCeti.exists_completeOrthogonalIdempotents_isPrimitiveIdempotent A
  let Ide (k : Fin n) : Type u := (Ideal.span {e k} : Ideal A)
  let I := { k : Fin n // ∀ j : Fin n, j < k → IsEmpty (Ide j ≃ₗ[A] Ide k) }
  let r : ℕ := Fintype.card I
  let σ : Fin r ≃ I := (Fintype.equivFin I).symm
  let P0 : I → (TauCeti.finiteProjectiveModules A).FullSubcategory := fun x ↦
    ⟨ModuleCat.of A (Ide x.1), TauCeti.finiteProjectiveModules_iff.mpr
      ⟨Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton (e x.1)),
        (he.idem x.1).projective_span_singleton⟩⟩
  let S0 : I → FGModuleCat.{u} A := fun x ↦
    let _ : IsSimpleModule A (Ide x.1 ⧸ Ring.jacobson A • (⊤ : Submodule A (Ide x.1))) :=
      (hprim x.1).isSimpleModule_quotient_jacobson_smul_top
    FGModuleCat.of A (Ide x.1 ⧸ Ring.jacobson A • (⊤ : Submodule A (Ide x.1)))
  have hS0 : ∀ x : I, IsSimpleModule A (S0 x) := fun x ↦
    (hprim x.1).isSimpleModule_quotient_jacobson_smul_top
  have hind0 : ∀ x : I, TauCeti.IsIndecomposableModule A (P0 x).obj := fun x ↦
    (hprim x.1).isIndecomposableModule
  have hP0noniso : Pairwise fun x y : I ↦ IsEmpty (↥(P0 x).obj ≃ₗ[A] ↥(P0 y).obj) := by
    intro x y hxy
    rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
    · exact y.2 x.1 hlt
    · exact False.elim (hxy (Subtype.ext heq))
    · exact ⟨fun eqv ↦ (x.2 y.1 hgt).false eqv.symm⟩
  have hmin_of_exists : ∀ (X : Type u) [AddCommGroup X] [Module A X],
      (∃ k : Fin n, Nonempty (X ≃ₗ[A] Ide k)) →
      ∃ x : I, Nonempty (X ≃ₗ[A] (P0 x).obj) := by
    intro X _ _ hex
    let s : Finset ℕ := (Finset.univ : Finset (Fin n)).image Fin.val |>.filter
      fun m ↦ ∃ (hm : m < n), Nonempty (X ≃ₗ[A] Ide ⟨m, hm⟩)
    have hs_ne : s.Nonempty := by
      obtain ⟨k, hk⟩ := hex
      exact ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩,
        k.2, hk⟩⟩
    let m₀ := s.min' hs_ne
    have hm₀_mem := Finset.mem_filter.mp (s.min'_mem hs_ne)
    obtain ⟨hm₀, ⟨eqv⟩⟩ := hm₀_mem.2
    let k₀ : Fin n := ⟨m₀, hm₀⟩
    have hk₀ : ∀ j : Fin n, j < k₀ → IsEmpty (Ide j ≃ₗ[A] Ide k₀) := fun j hj ↦ ⟨fun ej ↦ by
      have hj_mem : j.1 ∈ s := Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, j.2, ⟨eqv.trans ej.symm⟩⟩
      have hle : m₀ ≤ j.1 := Finset.min'_le s j.1 hj_mem
      exact absurd hle (not_le_of_gt hj)⟩
    exact ⟨⟨k₀, hk₀⟩, ⟨eqv⟩⟩
  have hP0exh : TauCeti.IsExhaustiveIndecomposableProjectiveFamily P0 := by
    rw [TauCeti.isExhaustiveIndecomposableProjectiveFamily_iff]
    intro X hX
    exact hmin_of_exists X.obj (he.exists_nonempty_linearEquiv_span_singleton hprim X.obj hX)
  have hS0noniso : Pairwise fun x y : I ↦ IsEmpty ((S0 x : Type u) ≃ₗ[A] S0 y) := by
    intro x y hxy
    refine ⟨fun iso ↦ ?_⟩
    have hcov_x : TauCeti.IsProjectiveCover
        (Ring.jacobson A • (⊤ : Submodule A (Ide x.1))).mkQ :=
      have : Nontrivial (S0 x) := IsSimpleModule.nontrivial A (S0 x)
      (hprim x.1).isProjectiveCover_of_surjective (Submodule.mkQ_surjective _)
    have hcov_y : TauCeti.IsProjectiveCover
        (Ring.jacobson A • (⊤ : Submodule A (Ide y.1))).mkQ :=
      have : Nontrivial (S0 y) := IsSimpleModule.nontrivial A (S0 y)
      (hprim y.1).isProjectiveCover_of_surjective (Submodule.mkQ_surjective _)
    obtain ⟨eqv, -⟩ := (isProjectiveCover_comp_equiv hcov_x iso).exists_linearEquiv hcov_y
    exact (hP0noniso hxy).false eqv
  have hS0exh : TauCeti.IsExhaustiveSimpleFamily S0 := by
    rw [TauCeti.isExhaustiveSimpleFamily_iff]
    intro U _
    obtain ⟨k, f, hf⟩ := he.exists_surjective_of_isSimpleModule U
    obtain ⟨x, ⟨eqv⟩⟩ := hmin_of_exists (Ide k) ⟨k, ⟨LinearEquiv.refl A (Ide k)⟩⟩
    have hf' : Function.Surjective (f ∘ₗ eqv.symm.toLinearMap) := hf.comp eqv.symm.surjective
    have : Nontrivial (U : Type u) := IsSimpleModule.nontrivial A U
    have : Module.Projective A (P0 x).obj :=
      (TauCeti.finiteProjectiveModules_iff.mp (P0 x).property).2
    let eQ := (hind0 x).quotientJacobsonEquivOfSurjective (U : Type u)
      (f ∘ₗ eqv.symm.toLinearMap) hf'
    exact ⟨x, ⟨eQ.symm⟩⟩
  have hcover0 : ∀ x : I, Nontrivial ((P0 x).obj →ₗ[A] S0 x) := fun x ↦ by
    have : Nontrivial (S0 x) := IsSimpleModule.nontrivial A (S0 x)
    exact exists_surjective_iff_nontrivial_linearMap_of_isSimpleModule.mp
      ⟨(Ring.jacobson A • (⊤ : Submodule A (Ide x.1))).mkQ, Submodule.mkQ_surjective _⟩
  let P : Fin r → (TauCeti.finiteProjectiveModules A).FullSubcategory := P0 ∘ σ
  let S : Fin r → FGModuleCat.{u} A := S0 ∘ σ
  have hS : ∀ i, IsSimpleModule A (S i) := fun i ↦ hS0 (σ i)
  have hind : ∀ i, TauCeti.IsIndecomposableModule A (P i).obj := fun i ↦ hind0 (σ i)
  have hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj) := fun i j hij ↦
    hP0noniso (σ.injective.ne hij)
  have hPexh : TauCeti.IsExhaustiveIndecomposableProjectiveFamily P := by
    rw [TauCeti.isExhaustiveIndecomposableProjectiveFamily_iff]
    intro X hX
    obtain ⟨x, ⟨eX⟩⟩ :=
      (TauCeti.isExhaustiveIndecomposableProjectiveFamily_iff P0).mp hP0exh X hX
    let iso : (P0 x).obj ≃ₗ[A] (P0 (σ (σ.symm x))).obj :=
      (σ.apply_symm_apply x).symm.rec
        (motive := fun z _ ↦ (P0 x).obj ≃ₗ[A] (P0 z).obj)
        (LinearEquiv.refl A (P0 x).obj)
    exact ⟨σ.symm x, ⟨eX.trans iso⟩⟩
  have hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j) := fun i j hij ↦
    hS0noniso (σ.injective.ne hij)
  have hSexh : TauCeti.IsExhaustiveSimpleFamily S := by
    rw [TauCeti.isExhaustiveSimpleFamily_iff]
    intro U hU
    obtain ⟨x, ⟨eU⟩⟩ := (TauCeti.isExhaustiveSimpleFamily_iff S0).mp hS0exh U hU
    let iso : (S0 x : Type u) ≃ₗ[A] S0 (σ (σ.symm x)) :=
      (σ.apply_symm_apply x).symm.rec
        (motive := fun z _ ↦ (S0 x : Type u) ≃ₗ[A] S0 z)
        (LinearEquiv.refl A (S0 x))
    exact ⟨σ.symm x, ⟨eU.trans iso⟩⟩
  exact ⟨r, P, S, hS, hind, hPnoniso, hPexh, hSnoniso, hSexh, fun i ↦ hcover0 (σ i)⟩

/-- **Existence of matching Cartan families** (right Artinian): every right Artinian ring `R`
admits finite families `P` and `S` of pairwise nonisomorphic principal indecomposable and simple
right `R`-modules with `P i` covering `S i`. -/
theorem exists_matching_cartan_families (R : Type u) [Ring R] [IsArtinianRing Rᵐᵒᵖ] :
    ∃ (r : ℕ)
      (P : Fin r → (TauCeti.finiteProjectiveModules Rᵐᵒᵖ).FullSubcategory)
      (S : Fin r → FGModuleCat.{u} Rᵐᵒᵖ)
      (_ : ∀ i, IsSimpleModule Rᵐᵒᵖ (S i))
      (_ : ∀ i, TauCeti.IsIndecomposableModule Rᵐᵒᵖ (P i).obj)
      (_ : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[Rᵐᵒᵖ] ↥(P j).obj))
      (_ : TauCeti.IsExhaustiveIndecomposableProjectiveFamily P)
      (_ : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[Rᵐᵒᵖ] S j))
      (_ : TauCeti.IsExhaustiveSimpleFamily S),
      ∀ i, Nontrivial ((P i).obj →ₗ[Rᵐᵒᵖ] S i) :=
  exists_matching_cartan_families_left Rᵐᵒᵖ

/-- **Proposition 3.8 (Existential Cartan-matrix equivalence)**: over any right Artinian ring `R`,
every finitely generated projective right `R`-module is co-Kasch iff `R` admits matching exhaustive
projective and simple families whose Cartan matrix is diagonal. -/
theorem exists_cartanMatrix_isDiag_iff (R : Type u) [Ring R] [IsArtinianRing Rᵐᵒᵖ] :
    (∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M],
        Module.Finite Rᵐᵒᵖ M → Module.Projective Rᵐᵒᵖ M → IsCoKasch Rᵐᵒᵖ M) ↔
      ∃ (r : ℕ)
        (P : Fin r → (TauCeti.finiteProjectiveModules Rᵐᵒᵖ).FullSubcategory)
        (S : Fin r → FGModuleCat.{u} Rᵐᵒᵖ)
        (_ : ∀ i, IsSimpleModule Rᵐᵒᵖ (S i))
        (hind : ∀ i, TauCeti.IsIndecomposableModule Rᵐᵒᵖ (P i).obj)
        (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[Rᵐᵒᵖ] ↥(P j).obj))
        (hPexhaustive : TauCeti.IsExhaustiveIndecomposableProjectiveFamily P)
        (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[Rᵐᵒᵖ] S j))
        (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S),
        (∀ i, Nontrivial ((P i).obj →ₗ[Rᵐᵒᵖ] S i)) ∧
          (TauCeti.cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).IsDiag := by
  constructor
  · intro h1
    obtain ⟨r, P, S, hS, hind, hPnoniso, hPexh, hSnoniso, hSexh, hcover⟩ :=
      exists_matching_cartan_families R
    have h13 := (prop_3_8_tfae P S hind hPnoniso hPexh hSnoniso hSexh hcover).out 1 3
    exact ⟨r, P, S, hS, hind, hPnoniso, hPexh, hSnoniso, hSexh, hcover, h13.mp h1⟩
  · rintro ⟨r, P, S, hS, hind, hPnoniso, hPexh, hSnoniso, hSexh, hcover, hdiag⟩
    have h13 := (prop_3_8_tfae P S hind hPnoniso hPexh hSnoniso hSexh hcover).out 1 3
    exact h13.mpr hdiag

end Prop3_8

section Witnesses

/-- Non-vacuity witness for Propositions 3.7 and 3.8: over `ℚ`, every right `ℚ`-module is
co-Kasch, `ℚ` is a right $H$-ring, `Ext¹(S₁, S₂)` vanishes for nonisomorphic simple right
`ℚ`-modules, every principal indecomposable module is co-Kasch, and the `Unit × Unit` Cartan
matrix of `ℚ` is diagonal. -/
theorem witness_rat_artinian_hRing_and_diag_cartan :
    let P : Unit → (TauCeti.finiteProjectiveModules ℚᵐᵒᵖ).FullSubcategory := fun _ ↦
      ⟨ModuleCat.of ℚᵐᵒᵖ ℚᵐᵒᵖ, TauCeti.finiteProjectiveModules_iff.mpr
        ⟨inferInstance, inferInstance⟩⟩
    let S : Unit → FGModuleCat.{0} ℚᵐᵒᵖ := fun _ ↦ FGModuleCat.of ℚᵐᵒᵖ ℚᵐᵒᵖ
    let hind : ∀ i : Unit, TauCeti.IsIndecomposableModule ℚᵐᵒᵖ (P i).obj := fun _ ↦
      TauCeti.IsSimpleModule.isIndecomposableModule
    let hPnoniso : Pairwise fun i j : Unit ↦ IsEmpty (↥(P i).obj ≃ₗ[ℚᵐᵒᵖ] ↥(P j).obj) :=
      fun _ _ h ↦ (h rfl).elim
    let hPexh : TauCeti.IsExhaustiveIndecomposableProjectiveFamily P :=
      TauCeti.isExhaustiveIndecomposableProjectiveFamily_of_isLocalRing (P ())
        (LinearEquiv.refl ℚᵐᵒᵖ ℚᵐᵒᵖ)
    let hSnoniso : Pairwise fun i j : Unit ↦ IsEmpty ((S i : Type 0) ≃ₗ[ℚᵐᵒᵖ] S j) :=
      fun _ _ h ↦ (h rfl).elim
    let hSexh : TauCeti.IsExhaustiveSimpleFamily S :=
      TauCeti.isExhaustiveSimpleFamily_of_isLocalRing (S ())
    (∀ (M : Type v) [AddCommGroup M] [Module ℚᵐᵒᵖ M], IsCoKasch ℚᵐᵒᵖ M) ∧
      IsRightHRing ℚ ∧
      (∀ (S₁ S₂ : Type 0) [AddCommGroup S₁] [Module ℚᵐᵒᵖ S₁] [IsSimpleModule ℚᵐᵒᵖ S₁]
        [AddCommGroup S₂] [Module ℚᵐᵒᵖ S₂] [IsSimpleModule ℚᵐᵒᵖ S₂],
        IsEmpty (S₁ ≃ₗ[ℚᵐᵒᵖ] S₂) →
          Subsingleton (Ext.{0} (ModuleCat.of ℚᵐᵒᵖ S₁) (ModuleCat.of ℚᵐᵒᵖ S₂) 1)) ∧
      (∀ e : ℚᵐᵒᵖ, TauCeti.IsPrimitiveIdempotent e →
        IsCoKasch ℚᵐᵒᵖ (Ideal.span {e} : Ideal ℚᵐᵒᵖ)) ∧
      (TauCeti.cartanMatrix P S hind hPnoniso hPexh hSnoniso hSexh).IsDiag := by
  intro P S hind hPnoniso hPexh hSnoniso hSexh
  have hRightH : IsRightHRing ℚ := isHRing_rat_and_isSemiartinian_rat.2.1
  have hAll0 : ∀ (M : Type 0) [AddCommGroup M] [Module ℚᵐᵒᵖ M], IsCoKasch ℚᵐᵒᵖ M :=
    forall_isCoKasch_of_isArtinianRing_of_isRightHRing hRightH
  have hAll : ∀ (M : Type v) [AddCommGroup M] [Module ℚᵐᵒᵖ M], IsCoKasch ℚᵐᵒᵖ M :=
    forall_isCoKasch_of_isArtinianRing_of_isRightHRing hRightH
  have hExt : ∀ (S₁ S₂ : Type 0) [AddCommGroup S₁] [Module ℚᵐᵒᵖ S₁] [IsSimpleModule ℚᵐᵒᵖ S₁]
      [AddCommGroup S₂] [Module ℚᵐᵒᵖ S₂] [IsSimpleModule ℚᵐᵒᵖ S₂],
      IsEmpty (S₁ ≃ₗ[ℚᵐᵒᵖ] S₂) →
        Subsingleton (Ext.{0} (ModuleCat.of ℚᵐᵒᵖ S₁) (ModuleCat.of ℚᵐᵒᵖ S₂) 1) :=
    ((prop_3_7_tfae ℚ).out 4 3).mp hRightH
  have hPrim : ∀ e : ℚᵐᵒᵖ, TauCeti.IsPrimitiveIdempotent e →
      IsCoKasch ℚᵐᵒᵖ (Ideal.span {e} : Ideal ℚᵐᵒᵖ) :=
    fun e _ ↦ hAll0 _
  have hDiag : (TauCeti.cartanMatrix P S hind hPnoniso hPexh hSnoniso hSexh).IsDiag :=
    Matrix.isDiag_of_subsingleton _
  exact ⟨hAll, hRightH, hExt, hPrim, hDiag⟩

/-- Non-vacuity witness over `ZMod 2`: `ZMod 2` is a right Artinian right $H$-ring whose modules
are all co-Kasch and whose Cartan matrix is diagonal. -/
theorem witness_zmod2_artinian_hRing_and_diag_cartan :
    (∀ (M : Type v) [AddCommGroup M] [Module (ZMod 2)ᵐᵒᵖ M], IsCoKasch (ZMod 2)ᵐᵒᵖ M) ∧
      IsRightHRing (ZMod 2) ∧
      (∃ (r : ℕ)
        (P : Fin r → (TauCeti.finiteProjectiveModules (ZMod 2)ᵐᵒᵖ).FullSubcategory)
        (S : Fin r → FGModuleCat.{0} (ZMod 2)ᵐᵒᵖ)
        (_ : ∀ i, IsSimpleModule (ZMod 2)ᵐᵒᵖ (S i))
        (hind : ∀ i, TauCeti.IsIndecomposableModule (ZMod 2)ᵐᵒᵖ (P i).obj)
        (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[(ZMod 2)ᵐᵒᵖ] ↥(P j).obj))
        (hPexhaustive : TauCeti.IsExhaustiveIndecomposableProjectiveFamily P)
        (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type 0) ≃ₗ[(ZMod 2)ᵐᵒᵖ] S j))
        (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S),
        (∀ i, Nontrivial ((P i).obj →ₗ[(ZMod 2)ᵐᵒᵖ] S i)) ∧
          (TauCeti.cartanMatrix P S hind hPnoniso hPexhaustive
            hSnoniso hSexhaustive).IsDiag) := by
  have hRightH : IsRightHRing (ZMod 2) := IsLocalRing.isRightHRing
  have hAll0 : ∀ (M : Type 0) [AddCommGroup M] [Module (ZMod 2)ᵐᵒᵖ M],
      IsCoKasch (ZMod 2)ᵐᵒᵖ M :=
    forall_isCoKasch_of_isArtinianRing_of_isRightHRing hRightH
  have hAll : ∀ (M : Type v) [AddCommGroup M] [Module (ZMod 2)ᵐᵒᵖ M],
      IsCoKasch (ZMod 2)ᵐᵒᵖ M :=
    forall_isCoKasch_of_isArtinianRing_of_isRightHRing hRightH
  have hProj : ∀ (M : Type 0) [AddCommGroup M] [Module (ZMod 2)ᵐᵒᵖ M],
      Module.Finite (ZMod 2)ᵐᵒᵖ M → Module.Projective (ZMod 2)ᵐᵒᵖ M → IsCoKasch (ZMod 2)ᵐᵒᵖ M :=
    fun M _ _ _ _ ↦ hAll0 M
  exact ⟨hAll, hRightH, (exists_cartanMatrix_isDiag_iff (ZMod 2)).mp hProj⟩

end Witnesses

end Papers.arxiv_2409_04059
