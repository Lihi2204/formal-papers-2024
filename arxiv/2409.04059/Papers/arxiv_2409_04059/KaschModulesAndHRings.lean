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

public import Papers.arxiv_2409_04059.Defs

import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Order.Atoms
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.Algebra.Module.Submodule.Essential
import TauCeti.RingTheory.SimpleModule.Socle

/-!
# Co-Kasch Modules: Cyclic Modules, $H$-Rings, and Kasch Modules

Formalizes Propositions 3.9, 3.10, 3.17, and 3.18 of *Co-Kasch Modules* (`arXiv:2409.04059`,
`main.tex`) under standard Lean axioms:

* **Proposition 3.9**: Every quotient `R ⧸ I` of a commutative ring `R` is co-Kasch
  (`IsCoKasch.of_quot_commRing`), and hence every cyclic module over a commutative ring is
  co-Kasch (`IsCoKasch.of_cyclic_commRing`).
* **Proposition 3.17**: Universe-polymorphic invariance of simple subfactors of injective
  envelopes over $H$-rings (`IsHRing.nonempty_linearEquiv_of_isSubfactor_injectiveEnvelope`,
  `IsRightHRing.nonempty_linearEquiv_of_isSubfactor_injectiveEnvelope`), together with the
  four-way TFAE characterization of left and right $H$-rings in terms of simple subfactors of
  injective envelopes and Kasch modules (`isHRing_iff_kasch_tfae`,
  `isRightHRing_iff_kasch_tfae`).
* **Proposition 3.10**: Over a left (resp. right) $H$-ring, every finitely generated left (resp.
  right) module in any universe is co-Kasch (`IsHRing.forall_fg_isCoKasch`,
  `IsRightHRing.forall_fg_isCoKasch`).
* **Proposition 3.18**: If every left (resp. right) module is a Kasch module, then the ring is a
  left (resp. right) $H$-ring and left (resp. right) semiartinian
  (`isHRing_and_isSemiartinian_of_forall_isKaschModule`,
  `forall_isSemiartinian_of_forall_isKaschModule`,
  `isRightHRing_and_isSemiartinian_of_forall_isKaschModule`,
  `forall_right_isSemiartinian_of_forall_isKaschModule`).

## Main declarations

* `Papers.arxiv_2409_04059.IsCoKasch.of_quot_commRing`
* `Papers.arxiv_2409_04059.IsCoKasch.of_cyclic_commRing`
* `Papers.arxiv_2409_04059.IsHRing.nonempty_linearEquiv_of_isSubfactor_injectiveEnvelope`
* `Papers.arxiv_2409_04059.IsRightHRing.nonempty_linearEquiv_of_isSubfactor_injectiveEnvelope`
* `Papers.arxiv_2409_04059.isHRing_iff_kasch_tfae`
* `Papers.arxiv_2409_04059.isRightHRing_iff_kasch_tfae`
* `Papers.arxiv_2409_04059.IsHRing.forall_fg_isCoKasch`
* `Papers.arxiv_2409_04059.IsRightHRing.forall_fg_isCoKasch`
* `Papers.arxiv_2409_04059.isHRing_and_isSemiartinian_of_forall_isKaschModule`
* `Papers.arxiv_2409_04059.forall_isSemiartinian_of_forall_isKaschModule`
* `Papers.arxiv_2409_04059.isRightHRing_and_isSemiartinian_of_forall_isKaschModule`
* `Papers.arxiv_2409_04059.forall_right_isSemiartinian_of_forall_isKaschModule`

## Source correspondence

* Proposition 3.9 (`main.tex:582-586`): `IsCoKasch.of_quot_commRing`,
  `IsCoKasch.of_cyclic_commRing`.
* Proposition 3.10 (`main.tex:593-598`): `IsHRing.forall_fg_isCoKasch`,
  `IsRightHRing.forall_fg_isCoKasch`.
* Proposition 3.17 (`main.tex:706-724`):
  `IsHRing.nonempty_linearEquiv_of_isSubfactor_injectiveEnvelope`,
  `IsRightHRing.nonempty_linearEquiv_of_isSubfactor_injectiveEnvelope`,
  `isHRing_iff_kasch_tfae`, `isRightHRing_iff_kasch_tfae`.
* Proposition 3.18 (`main.tex:730-735`):
  `isHRing_and_isSemiartinian_of_forall_isKaschModule`,
  `forall_isSemiartinian_of_forall_isKaschModule`,
  `isRightHRing_and_isSemiartinian_of_forall_isKaschModule`,
  `forall_right_isSemiartinian_of_forall_isKaschModule`.

## Formalization Notes

None.
-/

public section

universe u v w t

namespace Papers.arxiv_2409_04059

section Helpers

private lemma isAtom_range_of_injective_of_isSimple {A : Type u} {S : Type v} {M : Type w}
    [Ring A] [AddCommGroup S] [Module A S] [IsSimpleModule A S]
    [AddCommGroup M] [Module A M] {f : S →ₗ[A] M} (hf : Function.Injective f) :
    IsAtom (LinearMap.range f) := by
  have hsimp : IsSimpleModule A (LinearMap.range f) :=
    IsSimpleModule.congr (LinearEquiv.ofInjective f hf).symm
  exact isSimpleModule_iff_isAtom.mp hsimp

private lemma range_le_of_isEssential_of_ne_bot {A : Type u} {S : Type v} {E : Type w}
    [Ring A] [AddCommGroup S] [Module A S] [IsSimpleModule A S]
    [AddCommGroup E] [Module A E] {i : S →ₗ[A] E}
    (hi : TauCeti.IsInjectiveEnvelope i) {K : Submodule A E} (hK : K ≠ ⊥) :
    LinearMap.range i ≤ K := by
  have hatom : IsAtom (LinearMap.range i) :=
    isAtom_range_of_injective_of_isSimple hi.injective
  have hinf_ne : LinearMap.range i ⊓ K ≠ ⊥ := fun hbot ↦
    hK (TauCeti.isEssential_iff.mp hi.isEssential_range K hbot)
  have hinf_eq : LinearMap.range i ⊓ K = LinearMap.range i := by
    by_contra hne
    have hlt : LinearMap.range i ⊓ K < LinearMap.range i :=
      lt_of_le_of_ne inf_le_left hne
    exact hinf_ne (hatom.2 _ hlt)
  exact hinf_eq ▸ inf_le_right

private lemma exists_coatom_of_module_finite_of_nontrivial {A : Type u} {N : Type v}
    [Ring A] [AddCommGroup N] [Module A N] [Module.Finite A N] [Nontrivial N] :
    ∃ K : Submodule A N, IsCoatom K := by
  obtain ⟨K, hK, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule A N)).resolve_left bot_ne_top
  exact ⟨K, hK⟩

end Helpers

section Prop3_9

/-- **Proposition 3.9** (quotient form): every quotient `R ⧸ I` of a commutative ring `R` is a
co-Kasch `R`-module. -/
theorem IsCoKasch.of_quot_commRing {R : Type u} [CommRing R] (I : Ideal R) :
    IsCoKasch R (R ⧸ I) := by
  refine isCoKasch_iff.mpr fun K S _ ↦ ?_
  obtain ⟨𝔪, _, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule R S)
  have hI𝔪 : I ≤ 𝔪 := by
    intro a ha
    obtain ⟨s, hs⟩ := e.surjective (𝔪.mkQ 1)
    obtain ⟨x, hx⟩ := K.mkQ_surjective s.1
    obtain ⟨r, hr⟩ := I.mkQ_surjective x
    have hax : a • x = 0 := by
      rw [← hr, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_comm,
        Submodule.Quotient.mk_eq_zero]
      exact I.mul_mem_left r ha
    have has : a • s = 0 := by
      apply Subtype.ext
      change a • s.1 = 0
      rw [← hx, ← map_smul, hax, map_zero]
    have ha1 : a • 𝔪.mkQ (1 : R) = 0 := by
      rw [← hs, ← map_smul, has, map_zero]
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Submodule.Quotient.mk_eq_zero] at ha1
    exact ha1
  let q : (R ⧸ I) →ₗ[R] (R ⧸ 𝔪) := Submodule.mapQ I 𝔪 LinearMap.id hI𝔪
  refine ⟨e.symm.toLinearMap ∘ₗ q, e.symm.surjective.comp fun y ↦ ?_⟩
  obtain ⟨r, rfl⟩ := 𝔪.mkQ_surjective y
  exact ⟨I.mkQ r, rfl⟩

/-- **Proposition 3.9** (cyclic form): every cyclic module over a commutative ring `R` is a
co-Kasch `R`-module. -/
theorem IsCoKasch.of_cyclic_commRing {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] (hcyc : ∃ x : M, Submodule.span R {x} = ⊤) :
    IsCoKasch R M := by
  obtain ⟨x, hx⟩ := hcyc
  let e : (R ⧸ Ideal.torsionOf R M x) ≃ₗ[R] M :=
    (Ideal.quotTorsionOfEquivSpanSingleton R M x).trans (LinearEquiv.ofTop _ hx)
  exact (isCoKasch_congr e).mp (IsCoKasch.of_quot_commRing (Ideal.torsionOf R M x))

end Prop3_9

section Prop3_17

/-- **Universe-polymorphic $H$-ring subfactor lemma**: if `A` is a left $H$-ring and
`i : S →ₗ[A] E` is an injective envelope of a simple `A`-module `S` in arbitrary universes, then
every simple subfactor `U` of `E` (in any universe) is linearly equivalent to `S`. -/
theorem IsHRing.nonempty_linearEquiv_of_isSubfactor_injectiveEnvelope {A : Type u} [Ring A]
    (hA : IsHRing A) {S : Type v} {E : Type w} {U : Type t}
    [AddCommGroup S] [Module A S] [IsSimpleModule A S]
    [AddCommGroup E] [Module A E] {i : S →ₗ[A] E}
    (hi : TauCeti.IsInjectiveEnvelope i)
    [AddCommGroup U] [Module A U] [IsSimpleModule A U]
    (hU : IsSubfactor A E U) :
    Nonempty (S ≃ₗ[A] U) := by
  obtain ⟨𝔪₁, h𝔪₁, ⟨e₁⟩⟩ :=
    isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule A S)
  obtain ⟨𝔪₂, h𝔪₂, ⟨e₂⟩⟩ :=
    isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule A U)
  have : IsSimpleModule A (A ⧸ 𝔪₁) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp h𝔪₁)
  have : IsSimpleModule A (A ⧸ 𝔪₂) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp h𝔪₂)
  obtain ⟨E₁, _, _, i₁, hi₁⟩ := TauCeti.exists_isInjectiveEnvelope (R := A) (M := A ⧸ 𝔪₁)
  obtain ⟨E₂, _, _, i₂, hi₂⟩ := TauCeti.exists_isInjectiveEnvelope (R := A) (M := A ⧸ 𝔪₂)
  have : Module.Injective A E₁ := hi₁.moduleInjective
  have : Module.Injective A E₂ := hi₂.moduleInjective
  obtain ⟨φ, hφ⟩ := Module.Injective.extension_property A E₁ S E
    i hi.injective (i₁ ∘ₗ e₁.toLinearMap)
  have hφ_inj : Function.Injective φ :=
    hi.isEssential_range.injective_of_injective_comp
      (by rw [hφ]; exact hi₁.injective.comp e₁.injective)
  have hUE₁ : IsSubfactor A E₁ U :=
    (hU.congr_left (LinearEquiv.ofInjective φ hφ_inj)).of_submodule
  rw [isSubfactor_def] at hUE₁
  obtain ⟨Y, T, ⟨eT⟩⟩ := hUE₁
  obtain ⟨h, hh⟩ := Module.Injective.extension_property A E₂ T (E₁ ⧸ Y)
    T.subtype Subtype.val_injective (i₂ ∘ₗ e₂.toLinearMap ∘ₗ eT.symm.toLinearMap)
  let g : E₁ →ₗ[A] E₂ := h ∘ₗ Y.mkQ
  have hg_ne : g ≠ 0 := by
    have : Nontrivial U := IsSimpleModule.nontrivial A U
    obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
    obtain ⟨x, hx⟩ := Y.mkQ_surjective (eT u₀).1
    intro h0
    have hzero : g x = 0 := by rw [h0]; rfl
    have hval : g x = i₂ (e₂ u₀) := by
      change h (Y.mkQ x) = i₂ (e₂ u₀)
      rw [hx]
      have hsub : h (T.subtype (eT u₀)) = i₂ (e₂ (eT.symm (eT u₀))) :=
        LinearMap.congr_fun hh (eT u₀)
      simpa using hsub
    rw [hval] at hzero
    exact hu₀ (e₂.injective ((hi₂.injective (hzero.trans (map_zero i₂).symm)).trans
      (map_zero e₂).symm))
  have hnonempty : Nonempty ((A ⧸ 𝔪₁) ≃ₗ[A] (A ⧸ 𝔪₂)) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    rw [isHRing_def] at hA
    have : Subsingleton (E₁ →ₗ[A] E₂) := hA hi₁ hi₂ hempty
    exact hg_ne (Subsingleton.elim g 0)
  obtain ⟨e⟩ := hnonempty
  exact ⟨e₁.trans (e.trans e₂.symm)⟩

/-- Right-module specialization of
`IsHRing.nonempty_linearEquiv_of_isSubfactor_injectiveEnvelope`. -/
theorem IsRightHRing.nonempty_linearEquiv_of_isSubfactor_injectiveEnvelope {R : Type u} [Ring R]
    (hR : IsRightHRing R) {S : Type v} {E : Type w} {U : Type t}
    [AddCommGroup S] [Module Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S]
    [AddCommGroup E] [Module Rᵐᵒᵖ E] {i : S →ₗ[Rᵐᵒᵖ] E}
    (hi : TauCeti.IsInjectiveEnvelope i)
    [AddCommGroup U] [Module Rᵐᵒᵖ U] [IsSimpleModule Rᵐᵒᵖ U]
    (hU : IsSubfactor Rᵐᵒᵖ E U) :
    Nonempty (S ≃ₗ[Rᵐᵒᵖ] U) :=
  IsHRing.nonempty_linearEquiv_of_isSubfactor_injectiveEnvelope (isRightHRing_iff.mp hR) hi hU

/-- **Proposition 3.17** (left $H$-ring characterization): for any ring `A : Type u`, the following
are equivalent:
1. `A` is a left $H$-ring;
2. every simple subfactor of `E(S)` is isomorphic to `S` for every simple `A`-module `S`;
3. every submodule of `E(S)` is a Kasch module for every simple `A`-module `S`;
4. `E(S)` is a Kasch module for every simple `A`-module `S`. -/
theorem isHRing_iff_kasch_tfae (A : Type u) [Ring A] :
    List.TFAE [
      IsHRing A,
      ∀ ⦃S E : Type u⦄ [AddCommGroup S] [Module A S] [IsSimpleModule A S]
        [AddCommGroup E] [Module A E] {i : S →ₗ[A] E},
        TauCeti.IsInjectiveEnvelope i →
        ∀ (U : Type u) [AddCommGroup U] [Module A U],
          IsSimpleModule A U → IsSubfactor A E U → Nonempty (S ≃ₗ[A] U),
      ∀ ⦃S E : Type u⦄ [AddCommGroup S] [Module A S] [IsSimpleModule A S]
        [AddCommGroup E] [Module A E] {i : S →ₗ[A] E},
        TauCeti.IsInjectiveEnvelope i → ∀ K : Submodule A E, IsKaschModule A K,
      ∀ ⦃S E : Type u⦄ [AddCommGroup S] [Module A S] [IsSimpleModule A S]
        [AddCommGroup E] [Module A E] {i : S →ₗ[A] E},
        TauCeti.IsInjectiveEnvelope i → IsKaschModule A E
    ] := by
  tfae_have 1 → 2 := fun hA S E _ _ _ _ _ i hi U _ _ _ hU ↦
    IsHRing.nonempty_linearEquiv_of_isSubfactor_injectiveEnvelope hA hi hU
  tfae_have 2 → 3 := fun h2 S E _ _ _ _ _ i hi K ↦ isKaschModule_iff.mpr fun L U hU ↦ by
    have hUsub : IsSubfactor A E U := ((isSubfactor_submodule U).of_quotient).of_submodule
    obtain ⟨e⟩ := h2 hi (↥U) hU hUsub
    have hK_ne : K ≠ ⊥ := by
      have : Nontrivial U := IsSimpleModule.nontrivial A U
      obtain ⟨⟨u, hu⟩, hune⟩ := exists_ne (0 : U)
      obtain ⟨k, hk⟩ := L.mkQ_surjective u
      intro hbot
      have hk0 : (k : E) = 0 := (Submodule.mem_bot A).mp (hbot ▸ k.2)
      have hk' : k = 0 := Subtype.ext hk0
      apply hune
      apply Subtype.ext
      change u = 0
      rw [← hk, hk', map_zero]
    have hrange_le : LinearMap.range i ≤ K := range_le_of_isEssential_of_ne_bot hi hK_ne
    let j : S →ₗ[A] K := i.codRestrict K fun s ↦ hrange_le ⟨s, rfl⟩
    have hj_inj : Function.Injective j := fun s₁ s₂ h12 ↦
      hi.injective (congrArg Subtype.val h12)
    exact ⟨j ∘ₗ e.symm.toLinearMap, hj_inj.comp e.symm.injective⟩
  tfae_have 3 → 4 := fun h3 S E _ _ _ _ _ i hi ↦
    (isKaschModule_congr Submodule.topEquiv).mp (h3 hi ⊤)
  tfae_have 4 → 2 := fun h4 S E _ _ _ _ _ i hi U _ _ _ hU ↦ by
    obtain ⟨f, hf⟩ := (h4 hi).exists_injective_of_isSubfactor hU
    have hatom_f : IsAtom (LinearMap.range f) := isAtom_range_of_injective_of_isSimple hf
    have hatom_i : IsAtom (LinearMap.range i) :=
      isAtom_range_of_injective_of_isSimple hi.injective
    have hle : LinearMap.range f ≤ LinearMap.range i :=
      TauCeti.IsEssential.atom_le hi.isEssential_range hatom_f
    have heq : LinearMap.range f = LinearMap.range i := by
      by_contra hne
      have hlt : LinearMap.range f < LinearMap.range i := lt_of_le_of_ne hle hne
      exact hatom_f.1 (hatom_i.2 _ hlt)
    let eS : S ≃ₗ[A] LinearMap.range i := LinearEquiv.ofInjective i hi.injective
    let eU : U ≃ₗ[A] LinearMap.range f := LinearEquiv.ofInjective f hf
    exact ⟨eS.trans ((LinearEquiv.ofEq _ _ heq.symm).trans eU.symm)⟩
  tfae_have 2 → 1 := fun h2 ↦ (isHRing_def A).mpr fun
      S₁ S₂ E₁ E₂ _ _ _ _ _ _ _ _ _ _ i₁ i₂ hi₁ hi₂ hne ↦
    subsingleton_iff.mpr fun f₁ f₂ ↦ by
      suffices hzero : ∀ f : E₁ →ₗ[A] E₂, f = 0 from (hzero f₁).trans (hzero f₂).symm
      intro f
      by_contra hf_ne
      have hrange_ne : LinearMap.range f ≠ ⊥ := fun hbot ↦ hf_ne <|
        LinearMap.ext fun x ↦ (Submodule.mem_bot A).mp (hbot ▸ LinearMap.mem_range_self f x)
      have hle : LinearMap.range i₂ ≤ LinearMap.range f :=
        range_le_of_isEssential_of_ne_bot hi₂ hrange_ne
      let j : S₂ →ₗ[A] LinearMap.range f :=
        i₂.codRestrict (LinearMap.range f) fun s ↦ hle ⟨s, rfl⟩
      have hj_inj : Function.Injective j := fun s₁ s₂ h12 ↦
        hi₂.injective (congrArg Subtype.val h12)
      let g : S₂ →ₗ[A] (E₁ ⧸ LinearMap.ker f) := f.quotKerEquivRange.symm.toLinearMap ∘ₗ j
      have hg_inj : Function.Injective g := f.quotKerEquivRange.symm.injective.comp hj_inj
      have hsub : IsSubfactor A E₁ S₂ :=
        isSubfactor_iff_exists_injective.mpr ⟨LinearMap.ker f, g, hg_inj⟩
      exact hne.false (h2 hi₁ S₂ inferInstance hsub).some
  tfae_finish

/-- **Proposition 3.17** (right $H$-ring characterization): for any ring `R : Type u`, `R` is a
right $H$-ring iff every simple subfactor of `E(S)` is isomorphic to `S`, iff every submodule of
`E(S)` is Kasch, iff `E(S)` is Kasch for every simple right `R`-module `S`. -/
theorem isRightHRing_iff_kasch_tfae (R : Type u) [Ring R] :
    List.TFAE [
      IsRightHRing R,
      ∀ ⦃S E : Type u⦄ [AddCommGroup S] [Module Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S]
        [AddCommGroup E] [Module Rᵐᵒᵖ E] {i : S →ₗ[Rᵐᵒᵖ] E},
        TauCeti.IsInjectiveEnvelope i →
        ∀ (U : Type u) [AddCommGroup U] [Module Rᵐᵒᵖ U],
          IsSimpleModule Rᵐᵒᵖ U → IsSubfactor Rᵐᵒᵖ E U → Nonempty (S ≃ₗ[Rᵐᵒᵖ] U),
      ∀ ⦃S E : Type u⦄ [AddCommGroup S] [Module Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S]
        [AddCommGroup E] [Module Rᵐᵒᵖ E] {i : S →ₗ[Rᵐᵒᵖ] E},
        TauCeti.IsInjectiveEnvelope i → ∀ K : Submodule Rᵐᵒᵖ E, IsKaschModule Rᵐᵒᵖ K,
      ∀ ⦃S E : Type u⦄ [AddCommGroup S] [Module Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S]
        [AddCommGroup E] [Module Rᵐᵒᵖ E] {i : S →ₗ[Rᵐᵒᵖ] E},
        TauCeti.IsInjectiveEnvelope i → IsKaschModule Rᵐᵒᵖ E
    ] := by
  simpa only [isRightHRing_iff] using isHRing_iff_kasch_tfae Rᵐᵒᵖ

end Prop3_17

section Prop3_10

/-- **Proposition 3.10** (left): over a left $H$-ring `A`, every finitely generated left
`A`-module in any universe is a co-Kasch module. -/
theorem IsHRing.forall_fg_isCoKasch {A : Type u} [Ring A] (hA : IsHRing A) :
    ∀ (M : Type v) [AddCommGroup M] [Module A M], Module.Finite A M → IsCoKasch A M := by
  intro M _ _ hfg
  refine isCoKasch_iff.mpr fun K S _ ↦ ?_
  obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule A S)
  have : IsSimpleModule A (A ⧸ 𝔪) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp h𝔪)
  obtain ⟨E, _, _, i, hi⟩ := TauCeti.exists_isInjectiveEnvelope (R := A) (M := A ⧸ 𝔪)
  have : Module.Injective A E := hi.moduleInjective
  obtain ⟨g, hg⟩ := Module.Injective.extension_property A E S (M ⧸ K)
    S.subtype Subtype.val_injective (i ∘ₗ e.toLinearMap)
  let f : M →ₗ[A] E := g ∘ₗ K.mkQ
  have hnt : Nontrivial (LinearMap.range f) := by
    have : Nontrivial S := IsSimpleModule.nontrivial A S
    obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
    obtain ⟨m₀, hm₀⟩ := K.mkQ_surjective s₀.1
    have hfm : f m₀ ≠ 0 := by
      have h1 : f m₀ = i (e s₀) := by
        change g (K.mkQ m₀) = i (e s₀)
        rw [hm₀]
        exact LinearMap.congr_fun hg s₀
      rw [h1]
      exact fun h0 ↦
        hs₀ (e.injective ((hi.injective (h0.trans (map_zero i).symm)).trans (map_zero e).symm))
    exact ⟨⟨f m₀, LinearMap.mem_range_self f m₀⟩, 0, fun h0 ↦ hfm (congrArg Subtype.val h0)⟩
  have : Module.Finite A (LinearMap.range f) := Module.Finite.range f
  obtain ⟨L, hL⟩ := exists_coatom_of_module_finite_of_nontrivial (A := A) (N := LinearMap.range f)
  let U := (LinearMap.range f) ⧸ L
  have : IsSimpleModule A U := isSimpleModule_iff_isCoatom.mpr hL
  have hUsub : IsSubfactor A E U := (isSubfactor_submodule (LinearMap.range f)).quotient L
  obtain ⟨eU⟩ := IsHRing.nonempty_linearEquiv_of_isSubfactor_injectiveEnvelope hA hi hUsub
  refine ⟨e.symm.toLinearMap ∘ₗ eU.symm.toLinearMap ∘ₗ L.mkQ ∘ₗ f.rangeRestrict, ?_⟩
  exact e.symm.surjective.comp (eU.symm.surjective.comp (L.mkQ_surjective.comp
    f.surjective_rangeRestrict))

/-- **Proposition 3.10** (right): over a right $H$-ring `R`, every finitely generated right
`R`-module in any universe is a co-Kasch module. -/
theorem IsRightHRing.forall_fg_isCoKasch {R : Type u} [Ring R] (hR : IsRightHRing R) :
    ∀ (M : Type v) [AddCommGroup M] [Module Rᵐᵒᵖ M],
      Module.Finite Rᵐᵒᵖ M → IsCoKasch Rᵐᵒᵖ M :=
  IsHRing.forall_fg_isCoKasch (isRightHRing_iff.mp hR)

end Prop3_10

section Prop3_18

/-- **Proposition 3.18** (left): if every left `A`-module in `Type u` is a Kasch module, then `A`
is a left $H$-ring and left semiartinian. -/
theorem isHRing_and_isSemiartinian_of_forall_isKaschModule {A : Type u} [Ring A]
    (h : ∀ (M : Type u) [AddCommGroup M] [Module A M], IsKaschModule A M) :
    IsHRing A ∧ Module.IsSemiartinian A A := by
  have hH : IsHRing A :=
    ((isHRing_iff_kasch_tfae A).out 1 4).mpr (by intro _ E _ _ _ _ _ _ _; exact h E)
  refine ⟨hH, Module.isSemiartinian_iff.mpr fun N hN ↦ ?_⟩
  have : Nontrivial (A ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hN
  have : Module.Finite A (A ⧸ N) := Module.Finite.quotient A N
  obtain ⟨K, hK⟩ := exists_coatom_of_module_finite_of_nontrivial (A := A) (N := A ⧸ N)
  let U := (A ⧸ N) ⧸ K
  have : IsSimpleModule A U := isSimpleModule_iff_isCoatom.mpr hK
  obtain ⟨f, hf⟩ := (h (A ⧸ N)).exists_injective_of_isSubfactor (isSubfactor_quotient K)
  have hsimp : IsSimpleModule A (LinearMap.range f) :=
    IsSimpleModule.congr (LinearEquiv.ofInjective f hf).symm
  have hle : LinearMap.range f ≤ TauCeti.socle A (A ⧸ N) := TauCeti.le_socle hsimp
  have hne : LinearMap.range f ≠ ⊥ := (LinearMap.range f).nontrivial_iff_ne_bot.mp hsimp.nontrivial
  exact fun hbot ↦ hne (le_bot_iff.mp (hbot ▸ hle))

/-- Consequence of Proposition 3.18 (left): if every left `A`-module in `Type u` is a Kasch
module, then every left `A`-module in any universe `v` is semiartinian. -/
theorem forall_isSemiartinian_of_forall_isKaschModule {A : Type u} [Ring A]
    (h : ∀ (M : Type u) [AddCommGroup M] [Module A M], IsKaschModule A M) :
    ∀ (M : Type v) [AddCommGroup M] [Module A M], Module.IsSemiartinian A M := by
  have : Module.IsSemiartinian A A := (isHRing_and_isSemiartinian_of_forall_isKaschModule h).2
  intro M _ _
  exact Module.isSemiartinian_of_isSemiartinian_ring

/-- **Proposition 3.18** (right): if every right `R`-module in `Type u` is a Kasch module, then
`R` is a right $H$-ring and right semiartinian. -/
theorem isRightHRing_and_isSemiartinian_of_forall_isKaschModule {R : Type u} [Ring R]
    (h : ∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M], IsKaschModule Rᵐᵒᵖ M) :
    IsRightHRing R ∧ Module.IsSemiartinian Rᵐᵒᵖ Rᵐᵒᵖ := by
  obtain ⟨hH, hS⟩ := isHRing_and_isSemiartinian_of_forall_isKaschModule h
  exact ⟨isRightHRing_iff.mpr hH, hS⟩

/-- Consequence of Proposition 3.18 (right): if every right `R`-module in `Type u` is a Kasch
module, then every right `R`-module in any universe `v` is semiartinian. -/
theorem forall_right_isSemiartinian_of_forall_isKaschModule {R : Type u} [Ring R]
    (h : ∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M], IsKaschModule Rᵐᵒᵖ M) :
    ∀ (M : Type v) [AddCommGroup M] [Module Rᵐᵒᵖ M], Module.IsSemiartinian Rᵐᵒᵖ M :=
  forall_isSemiartinian_of_forall_isKaschModule h

end Prop3_18

section Witnesses

/-- Over any division ring `D`, every `D`-module is a Kasch module (showing joint satisfiability
of the hypothesis of Proposition 3.18 and the Kasch characterizations of Proposition 3.17). -/
theorem isKaschModule_of_divisionRing (D : Type u) [DivisionRing D] (M : Type v)
    [AddCommGroup M] [Module D M] : IsKaschModule D M := by
  refine isKaschModule_iff.mpr fun K S _ ↦ ?_
  have : Nontrivial S := IsSimpleModule.nontrivial D S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  obtain ⟨m, hm⟩ := K.mkQ_surjective s.1
  have hm0 : m ≠ 0 := fun h0 ↦ hs (Subtype.ext (by rw [← hm, h0, map_zero]; rfl))
  obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule D S)
  have h𝔪_bot : 𝔪 = ⊥ := (Ideal.eq_bot_or_top 𝔪).resolve_right h𝔪.ne_top
  let eD : S ≃ₗ[D] D := e.trans ((Submodule.quotEquivOfEq _ _ (by rw [h𝔪_bot])).trans
    (Submodule.quotEquivOfEqBot ⊥ rfl))
  let φ : D →ₗ[D] M := LinearMap.toSpanSingleton D M m
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    have hsub : (a - b) • m = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact hab
    by_contra hne
    have h0 : m = 0 := by
      calc m = (1 : D) • m := (one_smul D m).symm
        _ = ((a - b)⁻¹ * (a - b)) • m := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
        _ = (a - b)⁻¹ • ((a - b) • m) := mul_smul _ _ _
        _ = 0 := by rw [hsub, smul_zero]
    exact hm0 h0
  exact ⟨φ ∘ₗ eD.toLinearMap, hφ_inj.comp eD.injective⟩

/-- Non-vacuity witness for Propositions 3.10, 3.17, and 3.18: `ℚ` is an $H$-ring and
semiartinian, and every `ℚ`-module is Kasch. -/
theorem isHRing_rat_and_isSemiartinian_rat :
    IsHRing ℚ ∧ IsRightHRing ℚ ∧ Module.IsSemiartinian ℚ ℚ := by
  obtain ⟨hH, hS⟩ :=
    isHRing_and_isSemiartinian_of_forall_isKaschModule
      (fun M _ _ ↦ isKaschModule_of_divisionRing ℚ M)
  have hRight : IsRightHRing ℚ :=
    (isRightHRing_and_isSemiartinian_of_forall_isKaschModule
      (fun M _ _ ↦ isKaschModule_of_divisionRing ℚᵐᵒᵖ M)).1
  exact ⟨hH, hRight, hS⟩

/-- Non-vacuity witness for Proposition 3.9: `ℤ` and every cyclic quotient `ℤ ⧸ I` are co-Kasch
`ℤ`-modules. -/
theorem isCoKasch_int_and_quot (I : Ideal ℤ) : IsCoKasch ℤ ℤ ∧ IsCoKasch ℤ (ℤ ⧸ I) :=
  ⟨IsCoKasch.of_cyclic_commRing ⟨1, top_unique fun n _ ↦
      Submodule.mem_span_singleton.mpr ⟨n, (smul_eq_mul n 1).trans (mul_one n)⟩⟩,
    IsCoKasch.of_quot_commRing I⟩

end Witnesses

end Papers.arxiv_2409_04059
