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

public import PaperLib.RingTheory.QuasiFrobenius.Defs
public import Mathlib.Algebra.Module.Projective
public import Papers.arxiv_2409_04059.MaxAndDiamondRings

import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Papers.arxiv_2409_04059.SigmaCategory
import TauCeti.Algebra.Module.Submodule.Essential
import TauCeti.RingTheory.SimpleModule.Socle

/-!
# Co-Kasch Modules: Injective Envelopes, Dual Kasch Rings, and Retractability

Formalizes Propositions 3.11–3.16 of *Co-Kasch Modules* (`arXiv:2409.04059`,
`main.tex`) under standard Lean axioms:

* **Proposition 3.11**: An injective envelope `E(A)` of a ring `A` is co-Kasch if and only if `A`
  is a dual Kasch ring (`isCoKasch_injectiveEnvelope_iff_isDualKaschRing`,
  `isCoKasch_injectiveEnvelope_iff_isRightDualKaschRing`), in arbitrary target universes.
* **Corollary 3.12**: Every left (resp. right) max-ring and $H$-ring is left (resp. right) dual
  Kasch (`isDualKaschRing_of_isMaxRing_of_isHRing`,
  `isRightDualKaschRing_of_isRightMaxRing_of_isRightHRing`).
* **Corollary 3.13**: Over a commutative Noetherian ring `R`, `IsCoKasch R E(R)`,
  `IsClassicalRing R`, `IsDualKaschRing R`, and `IsKaschRing R` are equivalent (`cor_3_13_tfae`).
* **Proposition 3.14**: If an injective envelope `E(A)` is projective, then `E(A)` is co-Kasch if
  and only if `A` is self-injective (`isCoKasch_iff_isLeftSelfInjective_of_projective`,
  `isCoKasch_iff_isRightSelfInjective_of_projective`).
* **Lemma 3.15**: Every max-projective co-Kasch module is retractable
  (`IsMaxProjective.isRetractable_of_isCoKasch`, `IsMaxProjective.isRetractable_of_isCoKasch_op`).
* **Proposition 3.16**: Every semiartinian co-Kasch module maps nontrivially to every nonzero
  subquotient `N ⧸ K` and is therefore retractable
  (`IsCoKasch.nontrivial_linearMap_subquotient_of_isSemiartinian`,
  `IsCoKasch.nontrivial_linearMap_subquotient_of_isSemiartinian_lt_top`,
  `IsCoKasch.isRetractable_of_isSemiartinian`, and right-module `op` variants).

## Main declarations

* `Papers.arxiv_2409_04059.isCoKasch_injectiveEnvelope_iff_isDualKaschRing`
* `Papers.arxiv_2409_04059.isCoKasch_injectiveEnvelope_iff_isRightDualKaschRing`
* `Papers.arxiv_2409_04059.isDualKaschRing_of_isMaxRing_of_isHRing`
* `Papers.arxiv_2409_04059.isRightDualKaschRing_of_isRightMaxRing_of_isRightHRing`
* `Papers.arxiv_2409_04059.cor_3_13_tfae`
* `Papers.arxiv_2409_04059.isCoKasch_iff_isLeftSelfInjective_of_projective`
* `Papers.arxiv_2409_04059.isCoKasch_iff_isRightSelfInjective_of_projective`
* `Papers.arxiv_2409_04059.IsMaxProjective.isRetractable_of_isCoKasch`
* `Papers.arxiv_2409_04059.IsMaxProjective.isRetractable_of_isCoKasch_op`
* `Papers.arxiv_2409_04059.IsCoKasch.nontrivial_linearMap_subquotient_of_isSemiartinian`
* `Papers.arxiv_2409_04059.IsCoKasch.nontrivial_linearMap_subquotient_of_isSemiartinian_lt_top`
* `Papers.arxiv_2409_04059.IsCoKasch.isRetractable_of_isSemiartinian`

## Source correspondence

* Proposition 3.11 (`main.tex:612-617`):
  `isCoKasch_injectiveEnvelope_iff_isDualKaschRing`,
  `isCoKasch_injectiveEnvelope_iff_isRightDualKaschRing`.
* Corollary 3.12 (`main.tex:619-620`):
  `isDualKaschRing_of_isMaxRing_of_isHRing`,
  `isRightDualKaschRing_of_isRightMaxRing_of_isRightHRing`.
* Corollary 3.13 (`main.tex:624-634`): `cor_3_13_tfae`.
* Proposition 3.14 (`main.tex:636-640`):
  `isCoKasch_iff_isLeftSelfInjective_of_projective`,
  `isCoKasch_iff_isRightSelfInjective_of_projective`.
* Lemma 3.15 (`main.tex:647-651`):
  `IsMaxProjective.isRetractable_of_isCoKasch`,
  `IsMaxProjective.isRetractable_of_isCoKasch_op`.
* Proposition 3.16 (`main.tex:654-655`):
  `IsCoKasch.nontrivial_linearMap_subquotient_of_isSemiartinian`,
  `IsCoKasch.nontrivial_linearMap_subquotient_of_isSemiartinian_lt_top`,
  `IsCoKasch.isRetractable_of_isSemiartinian`, and `_op` specializations.

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2409_04059

section Helpers

/-- Transfer an injective envelope of `R` (as a right `R`-module) to an injective envelope of
`Rᵐᵒᵖ` via `opLinearEquiv R`. -/
private lemma isInjectiveEnvelope_comp_opLinearEquiv_symm {R : Type u} [Ring R] {E : Type v}
    [AddCommGroup E] [Module Rᵐᵒᵖ E] {i : R →ₗ[Rᵐᵒᵖ] E}
    (hi : TauCeti.IsInjectiveEnvelope i) :
    TauCeti.IsInjectiveEnvelope (i ∘ₗ (opLinearEquiv R).symm.toLinearMap) := by
  refine hi.comp (opLinearEquiv R).symm.injective ?_
  rw [LinearMap.range_eq_top.mpr (opLinearEquiv R).symm.surjective]
  exact TauCeti.isEssential_top

end Helpers

section Prop3_11

private lemma isCoKasch_injectiveEnvelope_iff_isDualKaschRing_sameUniv {A : Type u} [Ring A]
    {E : Type u} [AddCommGroup E] [Module A E] {i : A →ₗ[A] E}
    (hi : TauCeti.IsInjectiveEnvelope i) :
    IsCoKasch A E ↔ IsDualKaschRing A := by
  constructor
  · rw [isDualKaschRing_def]
    intro hE S _ _ _
    obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule A S)
    have hSA : IsSubfactor A A S := (isSubfactor_quotient 𝔪).congr_right e.symm
    have hAE : IsSubfactor A E A :=
      (isSubfactor_submodule (LinearMap.range i)).congr_right
        (LinearEquiv.ofInjective i hi.injective).symm
    have hSE : IsSubfactor A E S := hSA.trans hAE
    obtain ⟨f, hf⟩ := hE.exists_surjective_of_isSubfactor hSE
    exact ⟨E, inferInstance, inferInstance, hi.moduleInjective, f, hf⟩
  · intro hDK
    rw [isDualKaschRing_def] at hDK
    refine isCoKasch_iff_forall_isSubfactor.mpr fun S _ _ _ _ ↦ ?_
    obtain ⟨Q, _, _, hQinj, f, hf⟩ := hDK S
    have : Nontrivial S := IsSimpleModule.nontrivial A S
    obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
    obtain ⟨q, hq⟩ := hf s₀
    have hQ : Module.Injective A Q := hQinj
    obtain ⟨g, hg⟩ := Module.Injective.extension_property A Q A E i hi.injective
      (LinearMap.toSpanSingleton A Q q)
    have hne : f ∘ₗ g ≠ 0 := fun h0 ↦ by
      have h1 : (f ∘ₗ g) (i 1) = 0 := LinearMap.congr_fun h0 (i 1)
      have hgi : g (i 1) = q := by
        simpa using LinearMap.congr_fun hg 1
      rw [LinearMap.comp_apply, hgi, hq] at h1
      exact hs₀ h1
    exact ⟨f ∘ₗ g, LinearMap.surjective_of_ne_zero hne⟩

/-- **Proposition 3.11** (left): for any ring `A` and any injective envelope `i : A →ₗ[A] E` in
an arbitrary universe `v`, `E` is a co-Kasch `A`-module if and only if `A` is a left dual Kasch
ring. -/
theorem isCoKasch_injectiveEnvelope_iff_isDualKaschRing {A : Type u} [Ring A] {E : Type v}
    [AddCommGroup E] [Module A E] {i : A →ₗ[A] E} (hi : TauCeti.IsInjectiveEnvelope i) :
    IsCoKasch A E ↔ IsDualKaschRing A := by
  have : Small.{v} A := small_of_injective hi.injective
  obtain ⟨E₀, _, _, i₀, hi₀⟩ := TauCeti.exists_isInjectiveEnvelope (R := A) (M := A)
  obtain ⟨e, -⟩ := hi₀.exists_linearEquiv hi
  exact (isCoKasch_congr e).symm.trans
    (isCoKasch_injectiveEnvelope_iff_isDualKaschRing_sameUniv hi₀)

/-- **Proposition 3.11** (right): for any ring `R` and any
injective envelope `i : R →ₗ[Rᵐᵒᵖ] E` of the regular right `R`-module in an arbitrary
universe `v`, `E` is a right co-Kasch `R`-module if and only if `R` is a right dual Kasch
ring. -/
theorem isCoKasch_injectiveEnvelope_iff_isRightDualKaschRing {R : Type u} [Ring R] {E : Type v}
    [AddCommGroup E] [Module Rᵐᵒᵖ E] {i : R →ₗ[Rᵐᵒᵖ] E}
    (hi : TauCeti.IsInjectiveEnvelope i) :
    IsCoKasch Rᵐᵒᵖ E ↔ IsRightDualKaschRing R := by
  rw [isRightDualKaschRing_iff]
  exact isCoKasch_injectiveEnvelope_iff_isDualKaschRing
    (isInjectiveEnvelope_comp_opLinearEquiv_symm hi)

end Prop3_11

section Cor3_12

/-- **Corollary 3.12** (left): every left max-ring and left $H$-ring is a left dual Kasch
ring. -/
theorem isDualKaschRing_of_isMaxRing_of_isHRing {A : Type u} [Ring A] (hmax : IsMaxRing A)
    (hH : IsHRing A) : IsDualKaschRing A := by
  obtain ⟨E, _, _, i, hi⟩ := TauCeti.exists_isInjectiveEnvelope (R := A) (M := A)
  have hck : IsCoKasch A E := forall_isCoKasch_of_isHRing_of_isMaxRing hH hmax E
  exact (isCoKasch_injectiveEnvelope_iff_isDualKaschRing hi).mp hck

/-- **Corollary 3.12** (right): every right max-ring and right $H$-ring is a right dual Kasch
ring. -/
theorem isRightDualKaschRing_of_isRightMaxRing_of_isRightHRing {R : Type u} [Ring R]
    (hmax : IsRightMaxRing R) (hH : IsRightHRing R) : IsRightDualKaschRing R := by
  rw [isRightDualKaschRing_iff]
  exact isDualKaschRing_of_isMaxRing_of_isHRing
    (isRightMaxRing_iff.mp hmax) (isRightHRing_iff.mp hH)

end Cor3_12

section Cor3_13

/-- **Corollary 3.13**: for a commutative Noetherian ring `R` and any injective envelope
`i : R →ₗ[R] E`, the following are equivalent:
1. `E` is a co-Kasch `R`-module;
2. `R` is a classical ring (every non-zero-divisor is a unit);
3. `R` is a dual Kasch ring;
4. `R` is a Kasch ring. -/
theorem cor_3_13_tfae {R : Type u} [CommRing R] [IsNoetherianRing R] {E : Type v}
    [AddCommGroup E] [Module R E] {i : R →ₗ[R] E} (hi : TauCeti.IsInjectiveEnvelope i) :
    List.TFAE [
      IsCoKasch R E,
      IsClassicalRing R,
      IsDualKaschRing R,
      IsKaschRing R
    ] := by
  tfae_have 1 ↔ 3 := isCoKasch_injectiveEnvelope_iff_isDualKaschRing hi
  tfae_have 3 → 2 := fun hDK ↦
    isClassicalRing_iff_forall_mem_nonZeroDivisors_isUnit.mpr fun x hx ↦ by
    by_contra hnu
    have hspan : Ideal.span {x} ≠ ⊤ := fun htop ↦ by
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp
        (htop ▸ Submodule.mem_top : (1 : R) ∈ Ideal.span {x})
      exact hnu (isUnit_iff_exists_inv.mpr ⟨r, hr.symm⟩)
    obtain ⟨𝔪, h𝔪, hx𝔪⟩ := Ideal.exists_le_maximal (Ideal.span {x}) hspan
    have hx_mem : x ∈ 𝔪 := hx𝔪 (Ideal.mem_span_singleton_self x)
    have : IsSimpleModule R (R ⧸ 𝔪) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp h𝔪)
    rw [isDualKaschRing_def] at hDK
    obtain ⟨Q, _, _, hQinj, f, hf⟩ := hDK (R ⧸ 𝔪)
    have : Nontrivial (R ⧸ 𝔪) := IsSimpleModule.nontrivial R (R ⧸ 𝔪)
    obtain ⟨s₀, hs₀⟩ := exists_ne (0 : R ⧸ 𝔪)
    obtain ⟨q, hq⟩ := hf s₀
    have hQ : Module.Injective R Q := hQinj
    let mulX : R →ₗ[R] R := LinearMap.mulLeft R x
    have hmul_inj : Function.Injective mulX := fun a b hab ↦ by
      have h0 : x * (a - b) = 0 := by
        rw [mul_sub, sub_eq_zero]
        exact hab
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hx).1 (a - b) h0)
    obtain ⟨g, hg⟩ := Module.Injective.extension_property R Q R R mulX hmul_inj
      (LinearMap.toSpanSingleton R Q q)
    have hgx : g x = q := by
      have h1 := LinearMap.congr_fun hg 1
      simpa [mulX] using h1
    have hgx' : g x = x • g 1 := by
      calc g x = g (x • (1 : R)) := by rw [smul_eq_mul, mul_one]
        _ = x • g 1 := map_smul g x 1
    have hfq0 : f q = 0 := by
      rw [← hgx, hgx', map_smul]
      obtain ⟨r, hr⟩ := 𝔪.mkQ_surjective (f (g 1))
      rw [← hr, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul,
        Submodule.Quotient.mk_eq_zero]
      exact 𝔪.mul_mem_right r hx_mem
    exact hs₀ (hq ▸ hfq0)
  tfae_have 2 → 4 := fun hC ↦ by
    have hfrac : IsFractionRing R R := IsFractionRing.self_iff_nonZeroDivisors_le_isUnit.mpr
      (isClassicalRing_iff_forall_mem_nonZeroDivisors_isUnit.mp hC)
    rw [isKaschRing_def]
    intro S _ _ _
    obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule R S)
    have : 𝔪.IsMaximal := h𝔪
    have hass : 𝔪 ∈ associatedPrimes R R :=
      Ideal.IsMaximal.mem_associatedPrimes_of_isFractionRing R 𝔪
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hass
    obtain ⟨_, z, hz⟩ := hass
    let φ : R →ₗ[R] R := LinearMap.toSpanSingleton R R z
    have hker : LinearMap.ker φ = 𝔪 := by
      rw [hz]
      ext r
      simp [φ, LinearMap.mem_ker, Submodule.mem_colon_singleton]
    let ι : (R ⧸ 𝔪) →ₗ[R] R :=
      (LinearMap.range φ).subtype ∘ₗ φ.quotKerEquivRange.toLinearMap ∘ₗ
        (Submodule.quotEquivOfEq 𝔪 (LinearMap.ker φ) hker.symm).toLinearMap
    have hι : Function.Injective ι :=
      (LinearMap.range φ).injective_subtype.comp
        (φ.quotKerEquivRange.injective.comp (Submodule.quotEquivOfEq _ _ hker.symm).injective)
    exact ⟨ι ∘ₗ e.toLinearMap, hι.comp e.injective⟩
  tfae_have 4 → 1 := fun hK ↦ isCoKasch_iff_forall_isSubfactor.mpr fun S _ _ _ _ ↦ by
    obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule R S)
    have : IsSimpleModule R (R ⧸ 𝔪) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp h𝔪)
    rw [isKaschRing_def] at hK
    obtain ⟨φ, hφ⟩ := hK (R ⧸ 𝔪)
    let z : R := φ (𝔪.mkQ 1)
    have hz0 : z ≠ 0 := fun h0 ↦ by
      have h1 : 𝔪.mkQ 1 = 0 := hφ (h0.trans (map_zero φ).symm)
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      exact h𝔪.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 h1 isUnit_one)
    have hz_ann : ∀ a ∈ 𝔪, a * z = 0 := fun a ha ↦ by
      calc a * z = a • φ (𝔪.mkQ 1) := (smul_eq_mul a z).symm
        _ = φ (a • 𝔪.mkQ (1 : R)) := (map_smul φ a _).symm
        _ = φ (𝔪.mkQ (a • (1 : R))) := by rw [← map_smul]
        _ = φ 0 := by
          rw [smul_eq_mul, mul_one, Submodule.mkQ_apply,
            (Submodule.Quotient.mk_eq_zero 𝔪).mpr ha]
        _ = 0 := map_zero φ
    let N : Submodule R E := 𝔪 • (⊤ : Submodule R E)
    have hN_ne : N ≠ ⊤ := fun htop ↦ by
      have hi1 : i 1 ∈ N := htop ▸ Submodule.mem_top
      have hkill : ∀ y ∈ N, z • y = 0 := fun y hy ↦ by
        refine Submodule.smul_induction_on hy (fun a ha e' _ ↦ ?_) fun y₁ y₂ h₁ h₂ ↦ ?_
        · rw [smul_smul, mul_comm z a, hz_ann a ha, zero_smul]
        · rw [smul_add, h₁, h₂, add_zero]
      have hiz0 : i z = 0 := by
        calc i z = i (z • (1 : R)) := by rw [smul_eq_mul, mul_one]
          _ = z • i 1 := map_smul i z 1
          _ = 0 := hkill (i 1) hi1
      exact hz0 (hi.injective (hiz0.trans (map_zero i).symm))
    let Q := E ⧸ N
    have : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr hN_ne
    let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    let b := Module.Free.chooseBasis (R ⧸ 𝔪) Q
    have : Nonempty (Module.Free.ChooseBasisIndex (R ⧸ 𝔪) Q) := b.index_nonempty
    let idx := Classical.arbitrary (Module.Free.ChooseBasisIndex (R ⧸ 𝔪) Q)
    let c : Q →ₗ[R ⧸ 𝔪] (R ⧸ 𝔪) := b.coord idx
    let ψ : Q →ₗ[R] (R ⧸ 𝔪) :=
      { toFun := c
        map_add' := c.map_add
        map_smul' := fun r q ↦ by
          obtain ⟨y, rfl⟩ := N.mkQ_surjective q
          have h1 : r • N.mkQ y = (Ideal.Quotient.mk 𝔪 r) • N.mkQ y :=
            (Module.Quotient.mk_smul_mk E 𝔪 r y).symm
          have h2 : c (r • N.mkQ y) = (Ideal.Quotient.mk 𝔪 r) * c (N.mkQ y) := by
            rw [h1]
            exact c.map_smul (Ideal.Quotient.mk 𝔪 r) (N.mkQ y)
          change c (r • N.mkQ y) = r • c (N.mkQ y)
          rw [h2]
          rfl }
    have hψ_ne : ψ ∘ₗ N.mkQ ≠ 0 := fun h0 ↦ by
      obtain ⟨y, hy⟩ := N.mkQ_surjective (b idx)
      have h1 : ψ (N.mkQ y) = 0 := LinearMap.congr_fun h0 y
      rw [hy] at h1
      change c (b idx) = 0 at h1
      rw [b.coord_apply, b.repr_self, Finsupp.single_eq_same] at h1
      exact one_ne_zero h1
    let g : E →ₗ[R] S := e.symm.toLinearMap ∘ₗ ψ ∘ₗ N.mkQ
    have hg_ne : g ≠ 0 := fun h0 ↦ hψ_ne <| LinearMap.ext fun y ↦ e.symm.injective <| by
      simpa [g] using LinearMap.congr_fun h0 y
    exact ⟨g, LinearMap.surjective_of_ne_zero hg_ne⟩
  tfae_finish

end Cor3_13

section Prop3_14

/-- **Proposition 3.14** (left): if an injective envelope `i : A →ₗ[A] E` of a ring `A` is
projective, then `E` is a co-Kasch `A`-module if and only if `A` is left self-injective. -/
theorem isCoKasch_iff_isLeftSelfInjective_of_projective {A : Type u} [Ring A] {E : Type v}
    [AddCommGroup E] [Module A E] {i : A →ₗ[A] E} (hi : TauCeti.IsInjectiveEnvelope i)
    [Module.Projective A E] :
    IsCoKasch A E ↔ Ring.IsLeftSelfInjective A := by
  classical
  constructor
  · intro hE
    have hAE : InSigma A E A := inSigma_self.of_injective i hi.injective
    have hgen : IsGeneratedBy A E A :=
      IsCoKasch.isGeneratedBy_of_isRelativeProjective_self (IsRelativeProjective.of_projective E)
        hE hAE
    rw [isGeneratedBy_def] at hgen
    obtain ⟨I, φ, hφ⟩ := hgen
    obtain ⟨x₀, hx₀⟩ := hφ (1 : A)
    let F : Finset I := x₀.support
    let eF := F.equivFin
    let incl : (Fin F.card → E) →ₗ[A] (I →₀ E) :=
      { toFun := fun g ↦ ∑ j : Fin F.card, Finsupp.single (eF.symm j).1 (g j)
        map_add' := fun g₁ g₂ ↦ by simp [Finsupp.single_add, Finset.sum_add_distrib]
        map_smul' := fun r g ↦ by simp [Finset.smul_sum] }
    let g₀ : Fin F.card → E := fun j ↦ x₀ (eF.symm j).1
    have hincl : incl g₀ = x₀ := by
      change ∑ j : Fin F.card, Finsupp.single (eF.symm j).1 (x₀ (eF.symm j).1) = x₀
      calc ∑ j : Fin F.card, Finsupp.single (eF.symm j).1 (x₀ (eF.symm j).1)
          = ∑ k : {k : I // k ∈ F}, Finsupp.single k.1 (x₀ k.1) :=
            Equiv.sum_comp eF.symm (fun k : {k : I // k ∈ F} ↦ Finsupp.single k.1 (x₀ k.1))
        _ = ∑ k ∈ F, Finsupp.single k (x₀ k) :=
            Finset.sum_coe_sort F (fun k ↦ Finsupp.single k (x₀ k))
        _ = x₀ := x₀.sum_single
    let ψ : (Fin F.card → E) →ₗ[A] A := φ ∘ₗ incl
    have hψ1 : ψ g₀ = 1 := by
      change φ (incl g₀) = 1
      rw [hincl, hx₀]
    let s : A →ₗ[A] (Fin F.card → E) := LinearMap.toSpanSingleton A (Fin F.card → E) g₀
    have hψs : ψ ∘ₗ s = LinearMap.id := LinearMap.ext fun a ↦ by
      change ψ (a • g₀) = a
      rw [map_smul, hψ1, smul_eq_mul, mul_one]
    have : Small.{v} A := small_of_injective hi.injective
    have : Module.Injective A E := hi.moduleInjective
    have : Module.Injective A (Fin F.card → E) := inferInstance
    refine Ring.IsLeftSelfInjective.of_baer fun J f ↦ ?_
    obtain ⟨h, hh⟩ := Module.Injective.extension_property A (Fin F.card → E) J A
      J.subtype Subtype.val_injective (s ∘ₗ f)
    refine ⟨ψ ∘ₗ h, fun a ha ↦ ?_⟩
    have h1 := congrArg ψ (LinearMap.congr_fun hh ⟨a, ha⟩)
    have h2 := LinearMap.congr_fun hψs (f ⟨a, ha⟩)
    change ψ (h a) = ψ (s (f ⟨a, ha⟩)) at h1
    exact h1.trans h2
  · intro hself
    have : Module.Injective A A := hself.moduleInjective_self
    obtain ⟨ρ, hρ⟩ := Module.Injective.extension_property A A A E i hi.injective LinearMap.id
    have hρ_inj : Function.Injective ρ :=
      hi.isEssential_range.injective_of_injective_comp (by rw [hρ]; exact Function.injective_id)
    have hρ_surj : Function.Surjective ρ := fun a ↦ ⟨i a, LinearMap.congr_fun hρ a⟩
    let e : E ≃ₗ[A] A := LinearEquiv.ofBijective ρ ⟨hρ_inj, hρ_surj⟩
    exact (isCoKasch_congr e).mpr (IsCoKasch.of_free A)

/-- **Proposition 3.14** (right): if an injective envelope `i : R →ₗ[Rᵐᵒᵖ] E` of the regular
right `R`-module is projective, then `E` is a right co-Kasch `R`-module if and only if `R` is
right self-injective. -/
theorem isCoKasch_iff_isRightSelfInjective_of_projective {R : Type u} [Ring R] {E : Type v}
    [AddCommGroup E] [Module Rᵐᵒᵖ E] {i : R →ₗ[Rᵐᵒᵖ] E}
    (hi : TauCeti.IsInjectiveEnvelope i) [Module.Projective Rᵐᵒᵖ E] :
    IsCoKasch Rᵐᵒᵖ E ↔ Ring.IsRightSelfInjective R := by
  rw [← Ring.isLeftSelfInjective_mulOpposite_iff]
  exact isCoKasch_iff_isLeftSelfInjective_of_projective
    (isInjectiveEnvelope_comp_opLinearEquiv_symm hi)

end Prop3_14

section Lemma3_15

/-- **Lemma 3.15** (left): every max-projective co-Kasch module is retractable. -/
theorem IsMaxProjective.isRetractable_of_isCoKasch {A : Type u} {M : Type v} [Ring A]
    [AddCommGroup M] [Module A M] (hmp : IsMaxProjective A M) (hck : IsCoKasch A M) :
    Module.IsRetractable A M := by
  refine (isRetractable_iff_forall_nontrivial_linearMap A M).mpr fun N hN ↦ ?_
  obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  let φ : A →ₗ[A] M := LinearMap.toSpanSingleton A M x
  have hker_ne : LinearMap.ker φ ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : A) ∈ LinearMap.ker φ := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at h1
    exact hx0 h1
  obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal (LinearMap.ker φ) hker_ne
  have : IsSimpleModule A (A ⧸ I) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hI)
  let q : (LinearMap.range φ) →ₗ[A] (A ⧸ I) :=
    (Submodule.mapQ (LinearMap.ker φ) I LinearMap.id hle) ∘ₗ φ.quotKerEquivRange.symm.toLinearMap
  have hq_surj : Function.Surjective q := fun z ↦ by
    obtain ⟨a, rfl⟩ := I.mkQ_surjective z
    refine ⟨⟨φ a, ⟨a, rfl⟩⟩, ?_⟩
    have hinv : φ.quotKerEquivRange.symm ⟨φ a, ⟨a, rfl⟩⟩ = (LinearMap.ker φ).mkQ a := by
      apply φ.quotKerEquivRange.injective
      rw [φ.quotKerEquivRange.apply_symm_apply]
      rfl
    change Submodule.mapQ (LinearMap.ker φ) I LinearMap.id hle
      (φ.quotKerEquivRange.symm ⟨φ a, ⟨a, rfl⟩⟩) = I.mkQ a
    rw [hinv]
    rfl
  have hsub : IsSubfactor A M (A ⧸ I) :=
    ((isSubfactor_submodule (LinearMap.range φ)).quotient (LinearMap.ker q)).congr_right
      (q.quotKerEquivOfSurjective hq_surj)
  obtain ⟨f, hf⟩ := hck.exists_surjective_of_isSubfactor hsub
  rw [isMaxProjective_def] at hmp
  obtain ⟨g, hg⟩ := hmp I hI f
  have : Nontrivial (A ⧸ I) := IsSimpleModule.nontrivial A (A ⧸ I)
  obtain ⟨s, hs⟩ := exists_ne (0 : A ⧸ I)
  obtain ⟨m₀, hm₀⟩ := hf s
  have hg_not_mem : g m₀ ∉ I := fun hmem ↦ hs <| by
    have h1 : (I.mkQ ∘ₗ g) m₀ = 0 := by
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero I).mpr hmem]
    rw [hg, hm₀] at h1
    exact h1
  have hφ_ne : φ (g m₀) ≠ 0 := fun h0 ↦ hg_not_mem (hle (LinearMap.mem_ker.mpr h0))
  have hrange_le : LinearMap.range φ ≤ N := by
    rintro _ ⟨a, rfl⟩
    exact N.smul_mem a hxN
  let h : M →ₗ[A] N := (φ.codRestrict N fun a ↦ hrange_le ⟨a, rfl⟩) ∘ₗ g
  refine ⟨⟨h, 0, fun h0 ↦ hφ_ne ?_⟩⟩
  have := congrArg Subtype.val (LinearMap.congr_fun h0 m₀)
  simpa [h] using this

/-- **Lemma 3.15** (right): every right max-projective right co-Kasch module is retractable. -/
theorem IsMaxProjective.isRetractable_of_isCoKasch_op {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] (hmp : IsMaxProjective Rᵐᵒᵖ M)
    (hck : IsCoKasch Rᵐᵒᵖ M) :
    Module.IsRetractable Rᵐᵒᵖ M :=
  hmp.isRetractable_of_isCoKasch hck

end Lemma3_15

section Prop3_16

/-- **Proposition 3.16** (left, general subquotient form): if `M` is semiartinian and co-Kasch,
then `Nontrivial (M →ₗ[A] (↥N ⧸ K.comap N.subtype))` for every strict inclusion `K < N` of
submodules of `M`. -/
theorem IsCoKasch.nontrivial_linearMap_subquotient_of_isSemiartinian {A : Type u} {M : Type v}
    [Ring A] [AddCommGroup M] [Module A M] [Module.IsSemiartinian A M] (hM : IsCoKasch A M)
    {K N : Submodule A M} (hKN : K < N) :
    Nontrivial (M →ₗ[A] (↥N ⧸ K.comap N.subtype)) := by
  have hcomap_ne : K.comap N.subtype ≠ ⊤ := fun htop ↦ by
    obtain ⟨x, hxN, hxK⟩ := IsConcreteLE.exists_of_lt hKN
    have hmem : (⟨x, hxN⟩ : N) ∈ K.comap N.subtype := htop ▸ Submodule.mem_top
    exact hxK hmem
  let Q := ↥N ⧸ K.comap N.subtype
  have : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr hcomap_ne
  have hsoc : TauCeti.socle A Q ≠ ⊥ := Module.IsSemiartinian.socle_ne_bot_of_nontrivial
  have hex : ∃ S : Submodule A Q, IsSimpleModule A S := by
    by_contra hno
    push Not at hno
    exact hsoc (eq_bot_iff.mpr (TauCeti.socle_le fun m hm ↦ False.elim (hno m hm)))
  obtain ⟨S, hS⟩ := hex
  have hsub : IsSubfactor A M S := ((isSubfactor_submodule S).of_quotient).of_submodule
  obtain ⟨f, hf⟩ := hM.exists_surjective_of_isSubfactor hsub
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
  obtain ⟨m₀, hm₀⟩ := hf s₀
  refine ⟨⟨S.subtype ∘ₗ f, 0, fun h0 ↦ hs₀ (Subtype.ext ?_)⟩⟩
  have h1 := LinearMap.congr_fun h0 m₀
  simpa [hm₀] using h1

/-- **Proposition 3.16** (left, strict chain `K < N < ⊤`): matching the statement
`K ⊊ N ⊊ M` in `main.tex:654`. -/
theorem IsCoKasch.nontrivial_linearMap_subquotient_of_isSemiartinian_lt_top {A : Type u}
    {M : Type v} [Ring A] [AddCommGroup M] [Module A M] [Module.IsSemiartinian A M]
    (hM : IsCoKasch A M) {K N : Submodule A M} (hKN : K < N) (_ : N < ⊤) :
    Nontrivial (M →ₗ[A] (↥N ⧸ K.comap N.subtype)) :=
  hM.nontrivial_linearMap_subquotient_of_isSemiartinian hKN

/-- **Proposition 3.16** (left, retractability): every semiartinian co-Kasch module is
retractable. -/
theorem IsCoKasch.isRetractable_of_isSemiartinian {A : Type u} {M : Type v} [Ring A]
    [AddCommGroup M] [Module A M] [Module.IsSemiartinian A M] (hM : IsCoKasch A M) :
    Module.IsRetractable A M := by
  refine (isRetractable_iff_forall_nontrivial_linearMap A M).mpr fun N hN ↦ ?_
  have hbot_lt : (⊥ : Submodule A M) < N := bot_lt_iff_ne_bot.mpr hN
  have hnt := hM.nontrivial_linearMap_subquotient_of_isSemiartinian hbot_lt
  have hbot : (⊥ : Submodule A M).comap N.subtype = ⊥ := by
    rw [Submodule.comap_bot, LinearMap.ker_eq_bot.mpr N.injective_subtype]
  let e : (↥N ⧸ (⊥ : Submodule A M).comap N.subtype) ≃ₗ[A] N := Submodule.quotEquivOfEqBot _ hbot
  obtain ⟨f, hf⟩ := exists_ne (0 : M →ₗ[A] (↥N ⧸ (⊥ : Submodule A M).comap N.subtype))
  refine ⟨⟨e.toLinearMap ∘ₗ f, 0, fun h0 ↦ hf (LinearMap.ext fun m ↦ e.injective ?_)⟩⟩
  exact (LinearMap.congr_fun h0 m).trans (map_zero e).symm

/-- **Proposition 3.16** (right, general subquotient form). -/
theorem IsCoKasch.nontrivial_linearMap_subquotient_of_isSemiartinian_op {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.IsSemiartinian Rᵐᵒᵖ M]
    (hM : IsCoKasch Rᵐᵒᵖ M) {K N : Submodule Rᵐᵒᵖ M} (hKN : K < N) :
    Nontrivial (M →ₗ[Rᵐᵒᵖ] (↥N ⧸ K.comap N.subtype)) :=
  hM.nontrivial_linearMap_subquotient_of_isSemiartinian hKN

/-- **Proposition 3.16** (right, strict chain `K < N < ⊤`). -/
theorem IsCoKasch.nontrivial_linearMap_subquotient_of_isSemiartinian_lt_top_op {R : Type u}
    {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.IsSemiartinian Rᵐᵒᵖ M]
    (hM : IsCoKasch Rᵐᵒᵖ M) {K N : Submodule Rᵐᵒᵖ M} (hKN : K < N) (hN : N < ⊤) :
    Nontrivial (M →ₗ[Rᵐᵒᵖ] (↥N ⧸ K.comap N.subtype)) :=
  hM.nontrivial_linearMap_subquotient_of_isSemiartinian_lt_top hKN hN

/-- **Proposition 3.16** (right, retractability): every right semiartinian right co-Kasch module
is retractable. -/
theorem IsCoKasch.isRetractable_of_isSemiartinian_op {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.IsSemiartinian Rᵐᵒᵖ M] (hM : IsCoKasch Rᵐᵒᵖ M) :
    Module.IsRetractable Rᵐᵒᵖ M :=
  hM.isRetractable_of_isSemiartinian

end Prop3_16

section Witnesses

/-- Non-vacuity witness for Propositions 3.11, 3.13, 3.14, and 3.16 (and Lemma 3.15): `ZMod 4` is
a commutative Artinian (hence Noetherian and semiartinian) self-injective ring that is not
semisimple, satisfying `IsCoKasch`, `IsClassicalRing`, `IsDualKaschRing`, `IsKaschRing`,
`Ring.IsLeftSelfInjective`, `Ring.IsRightSelfInjective`, `Module.IsRetractable`, and mapping
nontrivially onto the subquotient `(2) ⧸ ⊥` of its strict submodule chain `⊥ < (2) < ⊤`. -/
theorem witness_zmod_four_injective_and_kasch :
    TauCeti.IsInjectiveEnvelope (LinearMap.id : ZMod 4 →ₗ[ZMod 4] ZMod 4) ∧
      Module.Projective (ZMod 4) (ZMod 4) ∧
      IsCoKasch (ZMod 4) (ZMod 4) ∧
      IsClassicalRing (ZMod 4) ∧
      IsDualKaschRing (ZMod 4) ∧
      IsKaschRing (ZMod 4) ∧
      Ring.IsLeftSelfInjective (ZMod 4) ∧
      Ring.IsRightSelfInjective (ZMod 4) ∧
      Module.IsRetractable (ZMod 4) (ZMod 4) ∧
      Nontrivial ((ZMod 4) →ₗ[ZMod 4]
        (↥(Ideal.span {(2 : ZMod 4)} : Submodule (ZMod 4) (ZMod 4)) ⧸
          (⊥ : Submodule (ZMod 4) (ZMod 4)).comap
            (Ideal.span {(2 : ZMod 4)} : Submodule (ZMod 4) (ZMod 4)).subtype)) := by
  have hself : Ring.IsLeftSelfInjective (ZMod 4) := inferInstance
  have hselfR : Ring.IsRightSelfInjective (ZMod 4) := inferInstance
  have hproj : Module.Projective (ZMod 4) (ZMod 4) := inferInstance
  have hinj : Module.Injective (ZMod 4) (ZMod 4) := hself.moduleInjective_self
  have hi : TauCeti.IsInjectiveEnvelope (LinearMap.id : ZMod 4 →ₗ[ZMod 4] ZMod 4) :=
    TauCeti.isInjectiveEnvelope_id
  have hck : IsCoKasch (ZMod 4) (ZMod 4) := IsCoKasch.of_free (ZMod 4)
  have htfae := cor_3_13_tfae hi
  have hcl : IsClassicalRing (ZMod 4) := (htfae.out 1 2).mp hck
  have hdk : IsDualKaschRing (ZMod 4) := (htfae.out 1 3).mp hck
  have hk : IsKaschRing (ZMod 4) := (htfae.out 1 4).mp hck
  have hsemi : Module.IsSemiartinian (ZMod 4) (ZMod 4) := Module.IsSemiartinian.of_isArtinian
  have hret : Module.IsRetractable (ZMod 4) (ZMod 4) := hck.isRetractable_of_isSemiartinian
  let N2 : Submodule (ZMod 4) (ZMod 4) := Ideal.span {(2 : ZMod 4)}
  have hbot_lt : (⊥ : Submodule (ZMod 4) (ZMod 4)) < N2 := by
    refine bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_
    have h2 : (2 : ZMod 4) ∈ (⊥ : Submodule (ZMod 4) (ZMod 4)) :=
      hbot ▸ Ideal.mem_span_singleton_self 2
    exact absurd ((Submodule.mem_bot (ZMod 4)).mp h2) (by decide)
  have hlt_top : N2 < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    have h1 : (1 : ZMod 4) ∈ N2 := htop ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h1
    have hcontra : ∃ c : ZMod 4, 2 * c = 1 := ⟨c, hc.symm⟩
    exact absurd hcontra (by decide)
  have hsubq := hck.nontrivial_linearMap_subquotient_of_isSemiartinian_lt_top hbot_lt hlt_top
  exact ⟨hi, hproj, hck, hcl, hdk, hk, hself, hselfR, hret, hsubq⟩

/-- Non-vacuity witness for Corollary 3.12, Lemma 3.15, and Proposition 3.16: `ℚ` is a max-ring,
an $H$-ring, dual Kasch on both sides, semiartinian, max-projective, co-Kasch, and retractable. -/
theorem witness_rat_dual_kasch_and_retractable :
    IsDualKaschRing ℚ ∧
      IsRightDualKaschRing ℚ ∧
      Module.IsSemiartinian ℚ ℚ ∧
      IsMaxProjective ℚ ℚ ∧
      IsCoKasch ℚ ℚ ∧
      Module.IsRetractable ℚ ℚ := by
  have hmax : IsMaxRing ℚ := isMaxRing_of_isArtinianRing
  have hH : IsHRing ℚ := IsLocalRing.isHRing
  have hmaxR : IsRightMaxRing ℚ := isRightMaxRing_of_isArtinianRing
  have hHR : IsRightHRing ℚ := IsLocalRing.isRightHRing
  have hDK : IsDualKaschRing ℚ := isDualKaschRing_of_isMaxRing_of_isHRing hmax hH
  have hDKR : IsRightDualKaschRing ℚ :=
    isRightDualKaschRing_of_isRightMaxRing_of_isRightHRing hmaxR hHR
  have hsemi : Module.IsSemiartinian ℚ ℚ := Module.IsSemiartinian.of_isArtinian
  have hmp : IsMaxProjective ℚ ℚ :=
    (isMaxProjective_def ℚ ℚ).mpr fun I _ f ↦
      Module.projective_lifting_property I.mkQ f I.mkQ_surjective
  have hck : IsCoKasch ℚ ℚ := IsCoKasch.of_free ℚ
  have hret : Module.IsRetractable ℚ ℚ := hmp.isRetractable_of_isCoKasch hck
  exact ⟨hDK, hDKR, hsemi, hmp, hck, hret⟩

end Witnesses

end Papers.arxiv_2409_04059
