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

public import PaperLib.RingTheory.DedekindDomain.AlmostDedekind
public import PaperLib.RingTheory.DedekindDomain.FiniteCharacter
public import PaperLib.RingTheory.MultiplicativeIdeal.Prufer
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Papers.arxiv_2409_04059.AlmostDedekindCounterexample
public import Papers.arxiv_2409_04059.MaxAndDiamondRings
public import TauCeti.Algebra.Module.Torsion.PrimaryComponent

import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Module

/-!
# Co-Kasch Modules over Commutative Rings, Prüfer Domains, and Integers

Formalizes Section 4 (Proposition 4.1 through Proposition 4.4) of *Co-Kasch Modules*
(`arXiv:2409.04059`, `main.tex`) under standard Lean axioms:

* Proposition 4.1 (`isCoKasch_iff_forall_isMaximal_nontrivial_of_torsion_ne_top`): for a
  non-torsion module `M` over an integral domain `R`, `M` is co-Kasch iff `M →ₗ[R] (R ⧸ P)` is
  nontrivial for every maximal ideal `P` of `R`.
* Lemma 4.2 (`forall_ideal_isCoKasch_of_isField`,
  `forall_ideal_isCoKasch_of_isDiscreteValuationRing`,
  `isDiscreteValuationRing_of_forall_ideal_isCoKasch`,
  `forall_ideal_isCoKasch_iff_isDiscreteValuationRing_of_not_isField`): a non-field valuation domain
  has every ideal co-Kasch iff it is a discrete valuation ring (together with a field witness
  showing why `¬ IsField R` is needed under Mathlib's `IsDiscreteValuationRing`).
* Proposition 4.3 (repaired) (`forall_ideal_isCoKasch_of_isAlmostDedekindDomain`,
  `forall_ideal_isCoKasch_of_isDedekindDomain`,
  `forall_ideal_isCoKasch_iff_forall_localization_ideal_isCoKasch`,
  `prop_4_3_almostDedekind_tfae`, `prop_4_3_dedekind_tfae_of_hasFiniteMaxCharacter`,
  `prop_4_3_dedekind_tfae_of_isNoetherian`): equivalences for non-field Prüfer domains between
  co-Kasch ideals, co-Kasch localization ideals, DVR localizations, almost Dedekind domains, and
  (under finite maximal character or Noetherianity) Dedekind domains.
* Proposition 4.4 (`isCoKasch_int_iff_of_torsion`, `isCoKasch_int_iff_of_not_torsion`):
  characterization of co-Kasch `ℤ`-modules in both the torsion and non-torsion regimes, with
  concrete witnesses (`ZMod 6`, `ℚ ⧸ ℤ`, `ℤ`, and `ℚ`).

## Source correspondence

* Proposition 4.1 (`main.tex:751-756`):
  `isCoKasch_of_forall_isMaximal_nontrivial`,
  `isCoKasch_iff_forall_isMaximal_nontrivial_of_torsion_ne_top`.
* Lemma 4.2 (`main.tex:758-762`):
  `forall_ideal_isCoKasch_of_isPrincipalIdealRing`, `forall_ideal_isCoKasch_of_isField`,
  `forall_ideal_isCoKasch_of_isDiscreteValuationRing`,
  `isDiscreteValuationRing_of_forall_ideal_isCoKasch`,
  `forall_ideal_isCoKasch_iff_isDiscreteValuationRing_of_not_isField`.
* Proposition 4.3 (`main.tex:768-788`, repaired):
  `forall_ideal_isCoKasch_of_isAlmostDedekindDomain`,
  `forall_ideal_isCoKasch_of_isDedekindDomain`,
  `forall_ideal_isCoKasch_iff_forall_localization_ideal_isCoKasch`,
  `prop_4_3_almostDedekind_tfae`, `prop_4_3_dedekind_tfae_of_hasFiniteMaxCharacter`,
  `prop_4_3_dedekind_tfae_of_isNoetherian`.
* Proposition 4.4 (`main.tex:798-809`):
  `isCoKasch_int_iff_of_torsion`, `isCoKasch_int_iff_of_not_torsion`.

## Formalization Notes

* Lemma 4.2 (`main.tex:758-762`) states without excluding fields
  that every ideal of a valuation domain $R$ is co-Kasch iff $R$ is a DVR. Over any field $K$
  (e.g. `ℚ`, `exists_valuationRing_isField_forall_ideal_isCoKasch_not_dvr`), $K$ is a valuation
  domain and its ideals (`⊥` and `⊤`) are all co-Kasch, whereas `IsDiscreteValuationRing K`
  requires `IsLocalRing.maximalIdeal K ≠ ⊥` (`¬ IsField K`). We prove the exact equivalence under
  `¬ IsField R` (`forall_ideal_isCoKasch_iff_isDiscreteValuationRing_of_not_isField`) alongside
  the field theorem `forall_ideal_isCoKasch_of_isField`.
* Proposition 4.3 (`main.tex:768-788`) asserts `(1) ⇔ (2) ⇔ (3) ⇔ (4)` for any Prüfer domain,
  with `(4)` being "$R$ is Dedekind". As shown in
  `Papers/arxiv_2409_04059/AlmostDedekindCounterexample.lean` (`exists_counterexample_prop_4_3`),
  `DyadicLaurent` is a non-field Prüfer domain satisfying `(1)–(3)` that is almost Dedekind but
  not Dedekind (failing finite maximal character and Noetherianity); moreover `(3)` also excludes
  fields because `Localization.AtPrime ⊥` of a field is a field rather than a DVR. We prove the
  unrestricted `(1) ⇔ (2)`, the 4-way TFAE with `IsAlmostDedekindDomain R` for non-field Prüfer
  domains, and the Dedekind TFAE under either `HasFiniteMaxCharacter R` or `IsNoetherianRing R`.
-/

public section

universe u v

namespace Papers.arxiv_2409_04059

open scoped nonZeroDivisors

section Prop4_1

/-- If `M` admits a nonzero `R`-linear map to `R ⧸ P` for every maximal ideal `P` of `R`, then
`M` is co-Kasch. -/
theorem isCoKasch_of_forall_isMaximal_nontrivial {R : Type u} [Ring R] (M : Type v)
    [AddCommGroup M] [Module R M]
    (hHom : ∀ P : Ideal R, P.IsMaximal → Nontrivial (M →ₗ[R] (R ⧸ P))) :
    IsCoKasch R M := by
  refine isCoKasch_iff.mpr fun K S hS ↦ ?_
  obtain ⟨P, hP, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hS
  have : IsSimpleModule R (R ⧸ P) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hP)
  obtain ⟨f, hf⟩ :=
    exists_surjective_iff_nontrivial_linearMap_of_isSimpleModule.mpr (hHom P hP)
  exact ⟨e.symm.toLinearMap ∘ₗ f, e.symm.surjective.comp hf⟩

/-- **Proposition 4.1**: Let `R` be an integral domain and `M` an `R`-module such that
`Submodule.torsion R M ≠ ⊤` (`M ≠ T(M)`). Then `M` is co-Kasch if and only if
`Nontrivial (M →ₗ[R] (R ⧸ P))` for every maximal ideal `P` of `R`. -/
theorem isCoKasch_iff_forall_isMaximal_nontrivial_of_torsion_ne_top {R : Type u}
    [CommRing R] [IsDomain R] (M : Type v) [AddCommGroup M] [Module R M]
    (hT : Submodule.torsion R M ≠ ⊤) :
    IsCoKasch R M ↔ ∀ P : Ideal R, P.IsMaximal → Nontrivial (M →ₗ[R] (R ⧸ P)) := by
  refine ⟨fun hM P hP ↦ ?_, isCoKasch_of_forall_isMaximal_nontrivial M⟩
  have hne : ∃ m : M, m ∉ Submodule.torsion R M := by
    by_contra! hall
    exact hT (eq_top_iff.mpr fun m _ ↦ hall m)
  obtain ⟨m, hm⟩ := hne
  let φ : R →ₗ[R] M := LinearMap.toSpanSingleton R M m
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra hr0
    apply hm
    exact (Submodule.mem_torsion_iff m).mpr ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr0⟩, hr⟩
  have : IsSimpleModule R (R ⧸ P) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hP)
  have hsub : IsSubfactor R M (R ⧸ P) := by
    have h1 : IsSubfactor R (LinearMap.range φ) (R ⧸ P) :=
      (isSubfactor_quotient P).congr_left (LinearEquiv.ofInjective φ hφ_inj)
    exact h1.of_submodule
  exact hM.nontrivial_linearMap_of_isSubfactor hsub

end Prop4_1

section Lemma4_2

private lemma exists_linearEquiv_of_ideal_isPrincipal {R : Type u} [CommRing R] [IsDomain R]
    {I : Ideal R} (hI : I ≠ ⊥) (hP : I.IsPrincipal) : Nonempty (R ≃ₗ[R] I) := by
  obtain ⟨a, ha⟩ := hP.principal
  have ha0 : a ≠ 0 := by
    intro h0
    apply hI
    rw [ha, h0, Ideal.span_singleton_eq_bot]
  let f : R →ₗ[R] I :=
    { toFun := fun r ↦ ⟨r * a, by rw [ha, Ideal.mem_span_singleton]; exact dvd_mul_left a r⟩
      map_add' := fun r₁ r₂ ↦ Subtype.ext (add_mul r₁ r₂ a)
      map_smul' := fun r₁ r₂ ↦ Subtype.ext (mul_assoc r₁ r₂ a) }
  refine ⟨LinearEquiv.ofBijective f ⟨fun r₁ r₂ h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩⟩
  · exact mul_right_cancel₀ ha0 (congrArg Subtype.val h)
  · rw [ha, Ideal.mem_span_singleton] at hy
    obtain ⟨r, rfl⟩ := hy
    exact ⟨r, Subtype.ext (mul_comm r a)⟩

/-- Every ideal of a principal ideal domain `R` is a co-Kasch `R`-module. -/
theorem forall_ideal_isCoKasch_of_isPrincipalIdealRing {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] : ∀ I : Ideal R, IsCoKasch R I := by
  intro I
  by_cases hI : I = ⊥
  · subst hI
    exact isCoKasch_of_subsingleton
  · obtain ⟨e⟩ := exists_linearEquiv_of_ideal_isPrincipal hI (IsPrincipalIdealRing.principal I)
    exact (isCoKasch_congr e).mp (IsCoKasch.of_free R)

/-- Every ideal of a field `R` (viewed as an integral domain satisfying `IsField R`) is co-Kasch.
This witnesses why `¬ IsField R` is needed in Mathlib's formulation of Lemma 4.2. -/
theorem forall_ideal_isCoKasch_of_isField {R : Type u} [CommRing R] [IsDomain R]
    (hR : IsField R) : ∀ I : Ideal R, IsCoKasch R I := by
  let _ : Field R := hR.toField
  exact forall_ideal_isCoKasch_of_isPrincipalIdealRing

/-- **Lemma 4.2** (sufficiency): every ideal of a discrete valuation ring `R` is co-Kasch. -/
theorem forall_ideal_isCoKasch_of_isDiscreteValuationRing {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] : ∀ I : Ideal R, IsCoKasch R I :=
  forall_ideal_isCoKasch_of_isPrincipalIdealRing

private lemma smul_mem_coatom_of_isLocalRing {R : Type u} {M : Type v} [CommRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] {K : Submodule R M} (hK : IsCoatom K)
    {r : R} (hr : r ∈ IsLocalRing.maximalIdeal R) (x : M) : r • x ∈ K := by
  have : IsSimpleModule R (M ⧸ K) := isSimpleModule_iff_isCoatom.mpr hK
  obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ :=
    isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule R (M ⧸ K))
  have h𝔪_eq : 𝔪 = IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal h𝔪
  have h0 : e (K.mkQ (r • x)) = 0 := by
    rw [map_smul, map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr (h𝔪_eq ▸ hr), zero_mul]
  have hmk : K.mkQ (r • x) = 0 := e.injective (h0.trans (map_zero e).symm)
  exact (Submodule.Quotient.mk_eq_zero K).mp hmk

/-- **Lemma 4.2** (necessity, with `¬ IsField R` precision): if `R` is a non-field valuation
domain and every ideal of `R` is co-Kasch, then `R` is a discrete valuation ring. -/
theorem isDiscreteValuationRing_of_forall_ideal_isCoKasch {R : Type u} [CommRing R] [IsDomain R]
    [ValuationRing R] (hR : ¬ IsField R) (hck : ∀ I : Ideal R, IsCoKasch R I) :
    IsDiscreteValuationRing R := by
  let P : Ideal R := IsLocalRing.maximalIdeal R
  have hP_max : P.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
  have hP_ne : P ≠ ⊥ := Ideal.ne_bot_of_isMaximal_of_not_isField hR P
  have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hP_ne
  obtain ⟨K, hK⟩ := (hck P).exists_coatom
  have hex : ∃ x : P, x ∉ K := by
    by_contra! hall
    exact hK.ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨p_elem, hp_notK⟩ := hex
  let p : R := p_elem.1
  let L : Ideal R := K.map P.subtype
  have hP2_le : P ^ 2 ≤ L := by
    rw [pow_two]
    refine Ideal.mul_le.mpr fun r hr x hx ↦ ?_
    refine ⟨r • ⟨x, hx⟩, smul_mem_coatom_of_isLocalRing hK hr ⟨x, hx⟩, ?_⟩
    rfl
  have hp_not_mem_P2 : p ∉ P ^ 2 := by
    intro hp2
    obtain ⟨y, hyK, hyp⟩ := hP2_le hp2
    exact hp_notK (Subtype.ext hyp.symm ▸ hyK)
  have hp0 : p ≠ 0 := fun h0 ↦ hp_not_mem_P2 (h0 ▸ (P ^ 2).zero_mem)
  have hP_eq : P = Ideal.span {p} := by
    refine le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr p_elem.2))
    rcases ValuationRing.dvd_total p x with hpx | ⟨c, hpc⟩
    · exact Ideal.mem_span_singleton.mpr hpx
    · by_cases hc : IsUnit c
      · obtain ⟨u, rfl⟩ := hc
        refine Ideal.mem_span_singleton.mpr ⟨↑u⁻¹, ?_⟩
        rw [hpc, mul_assoc, Units.mul_inv, mul_one]
      · have hcP : c ∈ P := (IsLocalRing.mem_maximalIdeal c).mpr hc
        have hp2 : p ∈ P ^ 2 := by
          rw [pow_two, hpc]
          exact Ideal.mul_mem_mul hx hcP
        exact False.elim (hp_not_mem_P2 hp2)
  let I : Ideal R := ⨅ n : ℕ, Ideal.span ({p ^ n} : Set R)
  have hiInf : I = ⊥ := by
    by_contra hI_ne
    have : Nontrivial I := Submodule.nontrivial_iff_ne_bot.mpr hI_ne
    obtain ⟨M, hM⟩ := (hck I).exists_coatom
    have hexI : ∃ x : I, x ∉ M := by
      by_contra! hall
      exact hM.ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
    obtain ⟨x, hx_notM⟩ := hexI
    have hxP : x.1 ∈ Ideal.span {p} := by
      simpa [pow_one] using Ideal.mem_iInf.mp x.2 1
    obtain ⟨y, hy_eq⟩ := Ideal.mem_span_singleton.mp hxP
    have hyI : y ∈ I := by
      rw [Ideal.mem_iInf]
      intro n
      have hx_succ : x.1 ∈ Ideal.span ({p ^ (n + 1)} : Set R) := Ideal.mem_iInf.mp x.2 (n + 1)
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hx_succ
      have hmul : p * y = p * (p ^ n * z) := by
        calc
          p * y = x.1 := hy_eq.symm
          _ = p ^ (n + 1) * z := hz
          _ = p * (p ^ n * z) := by rw [pow_succ', mul_assoc]
      have hy_eq_pow : y = p ^ n * z := mul_left_cancel₀ hp0 hmul
      exact Ideal.mem_span_singleton.mpr ⟨z, hy_eq_pow⟩
    have hx_smul : x = p • (⟨y, hyI⟩ : I) := Subtype.ext hy_eq
    have hx_memM : x ∈ M := by
      rw [hx_smul]
      exact smul_mem_coatom_of_isLocalRing hM p_elem.2 ⟨y, hyI⟩
    exact hx_notM hx_memM
  exact isDiscreteValuationRing_of_maximalIdeal_eq_span_of_iInf_eq_bot hP_eq hp0 hiInf

/-- **Lemma 4.2** (biconditional for non-field valuation domains): a non-field valuation domain
`R` has every ideal co-Kasch if and only if `R` is a discrete valuation ring. -/
theorem forall_ideal_isCoKasch_iff_isDiscreteValuationRing_of_not_isField {R : Type u}
    [CommRing R] [IsDomain R] [ValuationRing R] (hR : ¬ IsField R) :
    (∀ I : Ideal R, IsCoKasch R I) ↔ IsDiscreteValuationRing R :=
  ⟨isDiscreteValuationRing_of_forall_ideal_isCoKasch hR,
    fun _ ↦ forall_ideal_isCoKasch_of_isDiscreteValuationRing⟩

/-- Field witness showing why `¬ IsField R` is required in Mathlib's formulation of Lemma 4.2:
`ℚ` is a valuation domain whose ideals are all co-Kasch, yet `ℚ` is not a DVR. -/
theorem exists_valuationRing_isField_forall_ideal_isCoKasch_not_dvr :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : ValuationRing R),
      IsField R ∧ (∀ I : Ideal R, IsCoKasch R I) ∧ ¬ IsDiscreteValuationRing R :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance, Field.toIsField ℚ,
    forall_ideal_isCoKasch_of_isField (Field.toIsField ℚ),
    fun _ ↦ IsDiscreteValuationRing.not_isField ℚ (Field.toIsField ℚ)⟩

end Lemma4_2

section Prop4_3

/-- Every ideal of an almost Dedekind domain `R` is a co-Kasch `R`-module. -/
theorem forall_ideal_isCoKasch_of_isAlmostDedekindDomain {R : Type u} [CommRing R] [IsDomain R]
    (hD : IsAlmostDedekindDomain R) : ∀ I : Ideal R, IsCoKasch R I := by
  intro I
  by_cases hF : IsField R
  · exact forall_ideal_isCoKasch_of_isField hF I
  by_cases hI : I = ⊥
  · subst hI
    exact isCoKasch_of_subsingleton
  have hT : Submodule.torsion R I ≠ ⊤ := by
    obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff I).mp hI
    intro htop
    have ha_mem : (⟨a, haI⟩ : I) ∈ Submodule.torsion R I := htop ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp ha_mem
    have hmul : (r : R) * a = 0 := congrArg Subtype.val hr
    have hr0 : (r : R) ≠ 0 := nonZeroDivisors.coe_ne_zero r
    exact ha0 ((mul_eq_zero.mp hmul).resolve_left hr0)
  refine (isCoKasch_iff_forall_isMaximal_nontrivial_of_torsion_ne_top I hT).mpr fun J hJ ↦ ?_
  let RJ := Localization.AtPrime J
  have hJ0 : J ≠ ⊥ := Ideal.ne_bot_of_isMaximal_of_not_isField hF J
  have : IsDiscreteValuationRing RJ := hD J hJ0
  let IJ : Ideal RJ := I.map (algebraMap R RJ)
  have hIJ_ne : IJ ≠ ⊥ := by
    obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff I).mp hI
    have hinj : Function.Injective (algebraMap R RJ) :=
      IsLocalization.injective RJ J.primeCompl_le_nonZeroDivisors
    exact (Submodule.ne_bot_iff IJ).mpr
      ⟨algebraMap R RJ a, Ideal.mem_map_of_mem _ haI,
        fun h0 ↦ ha0 (hinj (h0.trans (map_zero _).symm))⟩
  obtain ⟨c, hc⟩ := (IsPrincipalIdealRing.principal IJ).principal
  have hc0 : c ≠ 0 := by
    intro h0
    apply hIJ_ne
    rw [hc, h0, Ideal.span_singleton_eq_bot]
  let g_loc : I →ₗ[R] IJ :=
    { toFun := fun x ↦ ⟨algebraMap R RJ x.1, Ideal.mem_map_of_mem _ x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (by
        change algebraMap R RJ (r * x.1) = r • algebraMap R RJ x.1
        rw [map_mul, Algebra.smul_def]) }
  let mult_c : RJ →ₗ[RJ] IJ :=
    { toFun := fun r ↦ ⟨r * c, by rw [hc, Ideal.mem_span_singleton]; exact dvd_mul_left c r⟩
      map_add' := fun r₁ r₂ ↦ Subtype.ext (add_mul r₁ r₂ c)
      map_smul' := fun r₁ r₂ ↦ Subtype.ext (mul_assoc r₁ r₂ c) }
  have hmc_bij : Function.Bijective mult_c := by
    refine ⟨fun r₁ r₂ h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · exact mul_right_cancel₀ hc0 (congrArg Subtype.val h)
    · rw [hc, Ideal.mem_span_singleton] at hy
      obtain ⟨r, rfl⟩ := hy
      exact ⟨r, Subtype.ext (mul_comm r c)⟩
  let ec : RJ ≃ₗ[RJ] IJ := LinearEquiv.ofBijective mult_c hmc_bij
  let qEquiv : (R ⧸ J) ≃ₗ[R] (RJ ⧸ IsLocalRing.maximalIdeal RJ) :=
    (IsLocalization.AtPrime.equivQuotMaximalIdeal J RJ).toLinearEquiv
  let Φ : I →ₗ[R] (R ⧸ J) :=
    qEquiv.symm.toLinearMap ∘ₗ
      (IsLocalRing.maximalIdeal RJ).mkQ.restrictScalars R ∘ₗ
      ec.symm.toLinearMap.restrictScalars R ∘ₗ
      g_loc
  refine ⟨⟨Φ, 0, fun h0 ↦ ?_⟩⟩
  have hsub : IJ ≤ IsLocalRing.maximalIdeal RJ * Ideal.span {c} := by
    dsimp only [IJ]
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have hfx := congrArg qEquiv (LinearMap.congr_fun h0 ⟨x, hx⟩)
    change qEquiv (qEquiv.symm
      ((IsLocalRing.maximalIdeal RJ).mkQ (ec.symm (g_loc ⟨x, hx⟩)))) = qEquiv 0 at hfx
    rw [qEquiv.apply_symm_apply, map_zero, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hfx
    have heq_mul : (ec.symm (g_loc ⟨x, hx⟩) : RJ) * c = algebraMap R RJ x :=
      congrArg Subtype.val (ec.apply_symm_apply (g_loc ⟨x, hx⟩))
    rw [Ideal.mem_comap, ← heq_mul]
    exact Ideal.mul_mem_mul hfx (Ideal.subset_span rfl)
  have hc_mem : c ∈ IsLocalRing.maximalIdeal RJ * Ideal.span {c} :=
    hsub (by rw [hc]; exact Ideal.subset_span rfl)
  obtain ⟨m, hm, hmc⟩ := (Ideal.mem_mul_span_singleton).mp hc_mem
  have hm1 : m = 1 := mul_right_cancel₀ hc0 (hmc.trans (one_mul c).symm)
  exact (IsLocalRing.maximalIdeal.isMaximal RJ).ne_top
    ((Ideal.eq_top_iff_one _).mpr (hm1 ▸ hm))

/-- Every ideal of a Dedekind domain `R` is a co-Kasch `R`-module. -/
theorem forall_ideal_isCoKasch_of_isDedekindDomain {R : Type u} [CommRing R] [IsDedekindDomain R] :
    ∀ I : Ideal R, IsCoKasch R I :=
  forall_ideal_isCoKasch_of_isAlmostDedekindDomain (IsAlmostDedekindDomain.of_isDedekindDomain R)

private lemma localization_coKasch_of_ideal_coKasch {R : Type u} [CommRing R] [IsDomain R]
    (hck : ∀ I : Ideal R, IsCoKasch R I) (p : Ideal R) [hp : p.IsMaximal]
    (B : Ideal (Localization.AtPrime p)) : IsCoKasch (Localization.AtPrime p) B := by
  let Rp := Localization.AtPrime p
  by_cases hB : B = ⊥
  · subst hB
    exact isCoKasch_of_subsingleton
  let A : Ideal R := B.comap (algebraMap R Rp)
  have hmemA_of_mk' : ∀ {b : Rp} {a : R} {s : p.primeCompl},
      b ∈ B → IsLocalization.mk' Rp a s = b → a ∈ A := by
    intro b a s hbB hmk
    change algebraMap R Rp a ∈ B
    have hmul : algebraMap R Rp (s : R) * b = algebraMap R Rp a := by
      rw [← hmk]
      exact IsLocalization.mk'_spec' Rp a s
    rw [← hmul]
    exact B.mul_mem_left _ hbB
  have hA_ne : A ≠ ⊥ := by
    obtain ⟨b, hbB, hb0⟩ := (Submodule.ne_bot_iff B).mp hB
    obtain ⟨a, s, hmk⟩ := IsLocalization.exists_mk'_eq p.primeCompl b
    have ha0 : a ≠ 0 := by
      intro h0
      apply hb0
      rw [← hmk, h0, IsLocalization.mk'_zero]
    exact (Submodule.ne_bot_iff A).mpr ⟨a, hmemA_of_mk' hbB hmk, ha0⟩
  have hT : Submodule.torsion R A ≠ ⊤ := by
    obtain ⟨a, haA, ha0⟩ := (Submodule.ne_bot_iff A).mp hA_ne
    intro htop
    have ha_mem : (⟨a, haA⟩ : A) ∈ Submodule.torsion R A := htop ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp ha_mem
    have hmul : (r : R) * a = 0 := congrArg Subtype.val hr
    exact ha0 ((mul_eq_zero.mp hmul).resolve_left (nonZeroDivisors.coe_ne_zero r))
  have : IsCoKasch R A := hck A
  have hnt : Nontrivial (A →ₗ[R] (R ⧸ p)) :=
    (isCoKasch_iff_forall_isMaximal_nontrivial_of_torsion_ne_top A hT).mp ‹_› p hp
  obtain ⟨f, hf_ne⟩ := exists_ne (0 : A →ₗ[R] (R ⧸ p))
  let qEquiv : (R ⧸ p) ≃ₐ[R] (Rp ⧸ IsLocalRing.maximalIdeal Rp) :=
    IsLocalization.AtPrime.equivQuotMaximalIdeal p Rp
  have hinj : Function.Injective (algebraMap R Rp) :=
    IsLocalization.injective Rp p.primeCompl_le_nonZeroDivisors
  let g_loc : A →ₗ[R] B :=
    { toFun := fun x ↦ ⟨algebraMap R Rp x.1, x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (by
        change algebraMap R Rp (r * x.1) = r • algebraMap R Rp x.1
        rw [map_mul, Algebra.smul_def]) }
  have : IsLocalizedModule p.primeCompl g_loc :=
    { map_units := fun s ↦ by
        obtain ⟨u, hu⟩ := IsLocalization.map_units Rp s
        refine (Module.End.isUnit_iff _).mpr ⟨fun b₁ b₂ h ↦ ?_, fun b ↦ ?_⟩
        · have hu1 : (u : Rp) • b₁ = (u : Rp) • b₂ := by
            rw [hu, IsScalarTower.algebraMap_smul Rp (s : R) b₁,
              IsScalarTower.algebraMap_smul Rp (s : R) b₂]
            rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply] at h
            exact h
          have hinv := congrArg ((↑u⁻¹ : Rp) • ·) hu1
          rwa [smul_smul, smul_smul, Units.inv_mul, one_smul, one_smul] at hinv
        · refine ⟨(↑u⁻¹ : Rp) • b, ?_⟩
          apply Subtype.ext
          change (s : R) • ((↑u⁻¹ : Rp) * b.1) = b.1
          rw [Algebra.smul_def, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
      surj := fun b ↦ by
        obtain ⟨a, s, hmk⟩ := IsLocalization.exists_mk'_eq p.primeCompl b.1
        refine ⟨⟨⟨a, hmemA_of_mk' b.2 hmk⟩, s⟩, Subtype.ext ?_⟩
        change (s : R) • b.1 = algebraMap R Rp a
        rw [Algebra.smul_def, ← hmk]
        exact IsLocalization.mk'_spec' Rp a s
      exists_of_eq := fun {x₁ x₂} h ↦ by
        refine ⟨1, ?_⟩
        simpa using Subtype.ext (hinj (congrArg Subtype.val h)) }
  have hUnits : ∀ s : p.primeCompl,
      IsUnit (algebraMap R (Module.End R (Rp ⧸ IsLocalRing.maximalIdeal Rp)) s) := by
    intro s
    obtain ⟨u, hu⟩ := IsLocalization.map_units Rp s
    refine (Module.End.isUnit_iff _).mpr ⟨fun z₁ z₂ h ↦ ?_, fun z ↦ ?_⟩
    · have hu1 : (u : Rp) • z₁ = (u : Rp) • z₂ := by
        rw [hu, IsScalarTower.algebraMap_smul Rp (s : R) z₁,
          IsScalarTower.algebraMap_smul Rp (s : R) z₂]
        rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply] at h
        exact h
      have hinv := congrArg ((↑u⁻¹ : Rp) • ·) hu1
      rwa [smul_smul, smul_smul, Units.inv_mul, one_smul, one_smul] at hinv
    · refine ⟨(↑u⁻¹ : Rp) • z, ?_⟩
      change (s : R) • ((↑u⁻¹ : Rp) • z) = z
      rw [← IsScalarTower.algebraMap_smul Rp (s : R), ← hu, smul_smul, Units.mul_inv, one_smul]
  let F_R : B →ₗ[R] (Rp ⧸ IsLocalRing.maximalIdeal Rp) :=
    IsLocalizedModule.lift p.primeCompl g_loc (qEquiv.toLinearMap ∘ₗ f) hUnits
  let F : B →ₗ[Rp] (Rp ⧸ IsLocalRing.maximalIdeal Rp) :=
    F_R.extendScalarsOfIsLocalization p.primeCompl Rp
  have hF_ne : F ≠ 0 := by
    have hex_a : ∃ a₀ : A, f a₀ ≠ 0 := by
      by_contra! hall
      exact hf_ne (LinearMap.ext hall)
    obtain ⟨a₀, ha₀⟩ := hex_a
    intro hF0
    have hval := LinearMap.congr_fun hF0 (g_loc a₀)
    have heq : F (g_loc a₀) = qEquiv (f a₀) := by
      change F_R (g_loc a₀) = qEquiv (f a₀)
      exact IsLocalizedModule.lift_apply p.primeCompl g_loc (qEquiv.toLinearMap ∘ₗ f) hUnits a₀
    rw [heq] at hval
    exact ha₀ (qEquiv.injective (hval.trans (map_zero qEquiv).symm))
  have : Nontrivial B := Submodule.nontrivial_iff_ne_bot.mpr hB
  have : IsSimpleModule Rp (Rp ⧸ IsLocalRing.maximalIdeal Rp) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal Rp))
  have hnt_Rp : Nontrivial (B →ₗ[Rp] (Rp ⧸ IsLocalRing.maximalIdeal Rp)) := ⟨⟨F, 0, hF_ne⟩⟩
  obtain ⟨G, hG⟩ := exists_surjective_iff_nontrivial_linearMap_of_isSimpleModule.mpr hnt_Rp
  have hcoatom : IsCoatom (LinearMap.ker G) := LinearMap.isCoatom_ker_of_surjective hG
  have hjac : Module.jacobson Rp B ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (sInf_le hcoatom) hcoatom.lt_top)
  exact (isCoKasch_iff_jacobson_ne_top_of_isLocalRing (R := Rp) (M := B)).mpr hjac

private lemma dvr_atPrime_of_forall_loc_ideal_isCoKasch {R : Type u} [CommRing R] [IsDomain R]
    [IsPruferDomain R] (hR : ¬ IsField R)
    (h : ∀ (p : Ideal R) [p.IsMaximal],
      ∀ B : Ideal (Localization.AtPrime p), IsCoKasch (Localization.AtPrime p) B)
    (p : Ideal R) [p.IsMaximal] : IsDiscreteValuationRing (Localization.AtPrime p) := by
  have : ValuationRing (Localization.AtPrime p) := IsPruferDomain.valuationRing_atPrime p
  have hp0 : p ≠ ⊥ := Ideal.ne_bot_of_isMaximal_of_not_isField hR p
  have hnotF : ¬ IsField (Localization.AtPrime p) :=
    IsLocalization.AtPrime.not_isField R hp0 (Localization.AtPrime p)
  exact isDiscreteValuationRing_of_forall_ideal_isCoKasch hnotF (h p)

/-- **Proposition 4.3 `(1) ⇔ (2)`**: For any Prüfer domain `R`, every ideal of `R` is co-Kasch
if and only if every ideal of `Localization.AtPrime p` is co-Kasch for every maximal ideal `p` of
`R`. -/
theorem forall_ideal_isCoKasch_iff_forall_localization_ideal_isCoKasch {R : Type u} [CommRing R]
    [IsDomain R] [IsPruferDomain R] :
    (∀ I : Ideal R, IsCoKasch R I) ↔
      ∀ (p : Ideal R) [p.IsMaximal],
        ∀ B : Ideal (Localization.AtPrime p), IsCoKasch (Localization.AtPrime p) B := by
  refine ⟨fun hck p _ B ↦ localization_coKasch_of_ideal_coKasch hck p B, fun hloc ↦ ?_⟩
  by_cases hF : IsField R
  · exact forall_ideal_isCoKasch_of_isField hF
  have hD : IsAlmostDedekindDomain R :=
    fun p _ _ ↦ dvr_atPrime_of_forall_loc_ideal_isCoKasch hF hloc p
  exact forall_ideal_isCoKasch_of_isAlmostDedekindDomain hD

/-- **Proposition 4.3 (repaired, general non-field Prüfer domains)**: for any Prüfer domain `R`
that is not a field, the following are equivalent:
1. every ideal of `R` is co-Kasch;
2. every ideal of `Localization.AtPrime p` is co-Kasch for every maximal ideal `p`;
3. `Localization.AtPrime p` is a DVR for every maximal ideal `p`;
4. `R` is an almost Dedekind domain. -/
theorem prop_4_3_almostDedekind_tfae {R : Type u} [CommRing R] [IsDomain R] [IsPruferDomain R]
    (hR : ¬ IsField R) :
    List.TFAE [
      ∀ I : Ideal R, IsCoKasch R I,
      ∀ (p : Ideal R) [p.IsMaximal],
        ∀ B : Ideal (Localization.AtPrime p), IsCoKasch (Localization.AtPrime p) B,
      ∀ (p : Ideal R) [p.IsMaximal], IsDiscreteValuationRing (Localization.AtPrime p),
      IsAlmostDedekindDomain R
    ] := by
  tfae_have 1 → 2 := forall_ideal_isCoKasch_iff_forall_localization_ideal_isCoKasch.mp
  tfae_have 2 → 3 := fun h p _ ↦ dvr_atPrime_of_forall_loc_ideal_isCoKasch hR h p
  tfae_have 3 → 4 := fun h p _ _ ↦ h p
  tfae_have 4 → 1 := forall_ideal_isCoKasch_of_isAlmostDedekindDomain
  tfae_finish

/-- **Proposition 4.3 (finite maximal character repair)**: for a non-field Prüfer domain `R` of
finite maximal character, `(1)–(3)` are equivalent to `R` being a Dedekind domain. -/
theorem prop_4_3_dedekind_tfae_of_hasFiniteMaxCharacter {R : Type u} [CommRing R] [IsDomain R]
    [IsPruferDomain R] (hR : ¬ IsField R) (hFC : HasFiniteMaxCharacter R) :
    List.TFAE [
      ∀ I : Ideal R, IsCoKasch R I,
      ∀ (p : Ideal R) [p.IsMaximal],
        ∀ B : Ideal (Localization.AtPrime p), IsCoKasch (Localization.AtPrime p) B,
      ∀ (p : Ideal R) [p.IsMaximal], IsDiscreteValuationRing (Localization.AtPrime p),
      IsDedekindDomain R
    ] := by
  tfae_have 1 → 2 := forall_ideal_isCoKasch_iff_forall_localization_ideal_isCoKasch.mp
  tfae_have 2 → 3 := fun h p _ ↦ dvr_atPrime_of_forall_loc_ideal_isCoKasch hR h p
  tfae_have 3 → 4 := fun h ↦
    isDedekindDomain_of_isAlmostDedekindDomain_and_hasFiniteMaxCharacter (fun p _ _ ↦ h p) hFC
  tfae_have 4 → 1 := fun _ ↦ forall_ideal_isCoKasch_of_isDedekindDomain
  tfae_finish

/-- **Proposition 4.3 (Noetherian repair)**: for a non-field Noetherian Prüfer domain `R`,
`(1)–(3)` are equivalent to `R` being a Dedekind domain. -/
theorem prop_4_3_dedekind_tfae_of_isNoetherian {R : Type u} [CommRing R] [IsDomain R]
    [IsPruferDomain R] (hR : ¬ IsField R) [IsNoetherianRing R] :
    List.TFAE [
      ∀ I : Ideal R, IsCoKasch R I,
      ∀ (p : Ideal R) [p.IsMaximal],
        ∀ B : Ideal (Localization.AtPrime p), IsCoKasch (Localization.AtPrime p) B,
      ∀ (p : Ideal R) [p.IsMaximal], IsDiscreteValuationRing (Localization.AtPrime p),
      IsDedekindDomain R
    ] := by
  tfae_have 1 → 2 := forall_ideal_isCoKasch_iff_forall_localization_ideal_isCoKasch.mp
  tfae_have 2 → 3 := fun h p _ ↦ dvr_atPrime_of_forall_loc_ideal_isCoKasch hR h p
  tfae_have 3 → 4 := fun _ ↦
    isDedekindDomain_iff_isPruferDomain_and_isNoetherianRing.mpr ⟨‹_›, ‹_›⟩
  tfae_have 4 → 1 := fun _ ↦ forall_ideal_isCoKasch_of_isDedekindDomain
  tfae_finish

/-- Positive non-vacuity witness for `prop_4_3_dedekind_tfae_of_hasFiniteMaxCharacter` and
`prop_4_3_dedekind_tfae_of_isNoetherian`: `ℤ` is a non-field Noetherian Prüfer domain of finite
maximal character, hence Dedekind, with every ideal co-Kasch. -/
theorem int_prop_4_3_dedekind_witness :
    ¬ IsField ℤ ∧ IsPruferDomain ℤ ∧ HasFiniteMaxCharacter ℤ ∧ IsNoetherianRing ℤ ∧
      IsDedekindDomain ℤ ∧ (∀ I : Ideal ℤ, IsCoKasch ℤ I) :=
  ⟨Int.isPruferDomain_and_not_isField.2, Int.isPruferDomain_and_not_isField.1,
    Int.hasFiniteMaxCharacter, inferInstance, inferInstance,
    forall_ideal_isCoKasch_of_isDedekindDomain⟩

/-- Witness connecting `prop_4_3_almostDedekind_tfae` to `exists_counterexample_prop_4_3`:
`DyadicLaurent` satisfies all four equivalent properties of `prop_4_3_almostDedekind_tfae`
while failing finite maximal character and Dedekindness. -/
theorem dyadicLaurent_prop_4_3_almostDedekind_witness :
    ¬ IsField DyadicLaurent ∧ IsPruferDomain DyadicLaurent ∧
      IsAlmostDedekindDomain DyadicLaurent ∧
      (∀ I : Ideal DyadicLaurent, IsCoKasch DyadicLaurent I) ∧
      ¬ HasFiniteMaxCharacter DyadicLaurent ∧ ¬ IsDedekindDomain DyadicLaurent :=
  ⟨not_isField_dyadicLaurent, isPruferDomain_dyadicLaurent,
    isAlmostDedekindDomain_dyadicLaurent, isCoKasch_ideal_dyadicLaurent,
    not_hasFiniteMaxCharacter_dyadicLaurent, not_isDedekindDomain_dyadicLaurent⟩

end Prop4_3

section Prop4_4

private lemma exists_prime_span_eq_of_isMaximal_int {P : Ideal ℤ} (hP : P.IsMaximal) :
    ∃ p : ℕ, Nat.Prime p ∧ P = Ideal.span {(p : ℤ)} := by
  obtain ⟨n, hn⟩ := (IsPrincipalIdealRing.principal P).principal
  have hP_ne : P ≠ ⊥ :=
    Ideal.ne_bot_of_isMaximal_of_not_isField Int.isPruferDomain_and_not_isField.2 P
  have hn0 : n ≠ 0 := by
    intro h0
    apply hP_ne
    rw [hn, h0, Ideal.span_singleton_eq_bot]
  have hP_prime : (Ideal.span {n}).IsPrime := (hn ▸ hP).isPrime
  have hprime_int : Prime n := (Ideal.span_singleton_prime hn0).mp hP_prime
  have hprime_nat : Nat.Prime n.natAbs := Int.prime_iff_natAbs_prime.mp hprime_int
  refine ⟨n.natAbs, hprime_nat, ?_⟩
  rw [hn, Ideal.span_singleton_eq_span_singleton]
  exact Int.associated_natAbs n

private lemma nontrivial_linearMap_quot_span_prime_iff {M : Type v} [AddCommGroup M]
    [instM : Module ℤ M] {p : ℕ} (hp : Nat.Prime p) :
    Nontrivial (M →ₗ[ℤ] (ℤ ⧸ Ideal.span {(p : ℤ)})) ↔
      (Ideal.span {(p : ℤ)} • (⊤ : Submodule ℤ M)) ≠ ⊤ := by
  rcases Subsingleton.elim instM (AddCommGroup.toIntModule M) with rfl
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : Fact p.Prime := ⟨hp⟩
  have : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let _ : Field (ℤ ⧸ P) := Ideal.Quotient.field P
  constructor
  · intro ⟨f, g, hfg⟩ htop
    apply hfg
    ext m
    have hm : m ∈ P • (⊤ : Submodule ℤ M) := (eq_top_iff.mp htop) Submodule.mem_top
    have hkill : ∀ h : M →ₗ[ℤ] (ℤ ⧸ P), h m = 0 := fun h ↦ by
      refine Submodule.smul_induction_on hm (fun r hr n _ ↦ ?_) (fun x y hx hy ↦ ?_)
      · rw [map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]
      · rw [map_add, hx, hy, add_zero]
    exact (hkill f).trans (hkill g).symm
  · intro hne
    let Q := M ⧸ (P • (⊤ : Submodule ℤ M))
    have : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr hne
    let b := Module.Basis.ofVectorSpace (ℤ ⧸ P) Q
    have : Nonempty (Module.Basis.ofVectorSpaceIndex (ℤ ⧸ P) Q) := b.index_nonempty
    let i₀ := Classical.arbitrary (Module.Basis.ofVectorSpaceIndex (ℤ ⧸ P) Q)
    let gAdd : M →+ (ℤ ⧸ P) :=
      (b.coord i₀).toAddMonoidHom.comp ((P • (⊤ : Submodule ℤ M)).mkQ.toAddMonoidHom)
    let ψ : M →ₗ[ℤ] (ℤ ⧸ P) := gAdd.toIntLinearMap
    refine ⟨⟨ψ, 0, fun h0 ↦ ?_⟩⟩
    obtain ⟨m, hm⟩ := Submodule.mkQ_surjective _ (b i₀)
    have hval := LinearMap.congr_fun h0 m
    simp only [LinearMap.zero_apply] at hval
    change (b.coord i₀) ((P • (⊤ : Submodule ℤ M)).mkQ m) = 0 at hval
    rw [hm, b.coord_apply, b.repr_self, Finsupp.single_eq_same] at hval
    exact one_ne_zero hval

private lemma exists_pow_mul_not_dvd_int {p : ℕ} (hp : Nat.Prime p) :
    ∀ {n : ℤ}, n ≠ 0 → ∃ (k : ℕ) (m : ℤ), ¬ ((p : ℤ) ∣ m) ∧ n = (p : ℤ) ^ k * m
  | n, hn => by
    by_cases hdvd : (p : ℤ) ∣ n
    · obtain ⟨n', rfl⟩ := hdvd
      have hn' : n' ≠ 0 := right_ne_zero_of_mul hn
      have hlt : n'.natAbs < ((p : ℤ) * n').natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hn') hp.one_lt
      obtain ⟨k, m, hndvd, hnk⟩ := exists_pow_mul_not_dvd_int hp hn'
      exact ⟨k + 1, m, hndvd, by rw [hnk, pow_succ', mul_assoc]⟩
    · exact ⟨0, n, hdvd, by rw [pow_zero, one_mul]⟩
termination_by n _ => n.natAbs

/-- **Proposition 4.4(a)**: A torsion `ℤ`-module `M` (in particular, any nonzero torsion
`ℤ`-module) is co-Kasch if and only if `Ideal.span {(p : ℤ)} • (⊤ : Submodule ℤ M) ≠ ⊤`
(`pM ≠ M`) for every prime `p` with `TauCeti.pPowerTorsion p ℤ M ≠ ⊥`. -/
theorem isCoKasch_int_iff_of_torsion {M : Type v} [AddCommGroup M] [instM : Module ℤ M]
    (hT : Submodule.torsion ℤ M = ⊤) :
    IsCoKasch ℤ M ↔
      ∀ p : ℕ, Nat.Prime p → TauCeti.pPowerTorsion p ℤ M ≠ ⊥ →
        (Ideal.span {(p : ℤ)} • (⊤ : Submodule ℤ M)) ≠ ⊤ := by
  classical
  rcases Subsingleton.elim instM (AddCommGroup.toIntModule M) with rfl
  constructor
  · intro hck p hp hpT
    obtain ⟨x, hxT, hx0⟩ := (Submodule.ne_bot_iff (TauCeti.pPowerTorsion p ℤ M)).mp hpT
    have hex : ∃ k : ℕ, p ^ k • x = 0 := TauCeti.mem_pPowerTorsion_iff.mp hxT
    let k := Nat.find hex
    have hk_spec : p ^ k • x = 0 := Nat.find_spec hex
    have hk_pos : 0 < k := by
      refine Nat.pos_of_ne_zero fun hk0 ↦ hx0 ?_
      simpa [hk0] using hk_spec
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    have hk_add : k = k' + 1 := hk'.trans (Nat.succ_eq_add_one k')
    let y : M := p ^ k' • x
    have hy0 : y ≠ 0 := by
      have hk_min : k' < k := hk_add ▸ Nat.lt_succ_self k'
      exact Nat.find_min hex hk_min
    have hpy : (p : ℤ) • y = 0 := by
      rw [natCast_zsmul]
      change p • (p ^ k' • x) = 0
      rw [← mul_nsmul', ← pow_succ', ← hk_add]
      exact hk_spec
    let P : Ideal ℤ := Ideal.span {(p : ℤ)}
    have : Fact p.Prime := ⟨hp⟩
    have hP_max : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
    let φ : ℤ →ₗ[ℤ] M := LinearMap.toSpanSingleton ℤ M y
    have hker : LinearMap.ker φ = P := by
      refine (hP_max.eq_of_le (fun htop ↦ hy0 ?_) (Ideal.span_le.mpr ?_)).symm
      · have h1 : (1 : ℤ) ∈ LinearMap.ker φ := htop ▸ Submodule.mem_top
        simpa [φ] using h1
      · rintro r hr
        rw [Set.mem_singleton_iff] at hr
        subst hr
        change (p : ℤ) • y = 0
        exact hpy
    have : IsSimpleModule ℤ (ℤ ⧸ P) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hP_max)
    have hsub : IsSubfactor ℤ M (ℤ ⧸ P) := by
      refine isSubfactor_iff_exists_injective.mpr ⟨⊥,
        (⊥ : Submodule ℤ M).mkQ ∘ₗ Submodule.liftQ P φ hker.ge, ?_⟩
      have hbot_inj : Function.Injective (⊥ : Submodule ℤ M).mkQ :=
        LinearMap.ker_eq_bot.mp (Submodule.ker_mkQ ⊥)
      have hq_inj : Function.Injective (Submodule.liftQ P φ hker.ge) :=
        LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' P φ hker.symm)
      exact hbot_inj.comp hq_inj
    have hnt : Nontrivial (M →ₗ[ℤ] (ℤ ⧸ P)) := hck.nontrivial_linearMap_of_isSubfactor hsub
    exact (nontrivial_linearMap_quot_span_prime_iff hp).mp hnt
  · intro h
    refine isCoKasch_iff_forall_isSubfactor.mpr fun S _ instS hS hsub ↦ ?_
    rcases Subsingleton.elim instS (AddCommGroup.toIntModule S) with rfl
    obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hS
    obtain ⟨p, hp, rfl⟩ := exists_prime_span_eq_of_isMaximal_int h𝔪
    let P : Ideal ℤ := Ideal.span {(p : ℤ)}
    have : Fact p.Prime := ⟨hp⟩
    have hP_max : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
    have : IsSimpleModule ℤ (ℤ ⧸ P) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hP_max)
    obtain ⟨K, ι, hι_inj⟩ := isSubfactor_iff_exists_injective.mp hsub
    let s : S := e.symm (Ideal.Quotient.mk P 1)
    have hs0 : s ≠ 0 := by
      intro hs
      have h1 : Ideal.Quotient.mk P 1 = 0 := by
        simpa [s] using congrArg e hs
      exact hP_max.ne_top ((Ideal.eq_top_iff_one P).mpr ((Ideal.Quotient.eq_zero_iff_mem).mp h1))
    have hιs0 : ι s ≠ 0 := fun h0 ↦ hs0 (hι_inj (h0.trans (map_zero ι).symm))
    obtain ⟨a, ha⟩ := K.mkQ_surjective (ι s)
    have haK : a ∉ K := by
      intro haK
      apply hιs0
      rw [← ha, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr haK]
    have hpaK : (p : ℤ) • a ∈ K := by
      have hps : (p : ℤ) • s = 0 := by
        apply e.injective
        rw [map_smul, map_zero, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), zero_mul]
      have hmk : K.mkQ ((p : ℤ) • a) = 0 := by
        rw [map_smul, ha, ← map_smul, hps, map_zero]
      exact (Submodule.Quotient.mk_eq_zero K).mp hmk
    have ha_tor : a ∈ Submodule.torsion ℤ M := hT ▸ Submodule.mem_top
    obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff a).mp ha_tor
    have hn0 : (n : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero n
    obtain ⟨k, m, hndvd, hnm⟩ := exists_pow_mul_not_dvd_int hp hn0
    let b : M := m • a
    have hb_tor : b ∈ TauCeti.pPowerTorsion p ℤ M := by
      refine TauCeti.mem_pPowerTorsion_iff.mpr ⟨k, ?_⟩
      change p ^ k • (m • a) = 0
      rw [← natCast_zsmul, Nat.cast_pow, smul_smul, ← hnm]
      exact hn
    have hb0 : b ≠ 0 := by
      intro hb0
      apply haK
      have hcop_nat : Nat.Coprime m.natAbs p :=
        (hp.coprime_iff_not_dvd.mpr fun h ↦ hndvd (Int.natCast_dvd.mpr h)).symm
      have hcop : IsCoprime m (p : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop_nat
      obtain ⟨u, v, huv⟩ := hcop
      have ha_eq : a = v • ((p : ℤ) • a) := by
        calc
          a = (1 : ℤ) • a := (one_smul ℤ a).symm
          _ = (u * m + v * (p : ℤ)) • a := by rw [huv]
          _ = u • (m • a) + v • ((p : ℤ) • a) := by rw [add_smul, mul_smul, mul_smul]
          _ = v • ((p : ℤ) • a) := by change u • b + _ = _; rw [hb0, smul_zero, zero_add]
      rw [ha_eq]
      exact K.smul_mem v hpaK
    have hpT : TauCeti.pPowerTorsion p ℤ M ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨b, hb_tor, hb0⟩
    have hsmul_ne : (P • (⊤ : Submodule ℤ M)) ≠ ⊤ := h p hp hpT
    have hnt : Nontrivial (M →ₗ[ℤ] (ℤ ⧸ P)) :=
      (nontrivial_linearMap_quot_span_prime_iff hp).mpr hsmul_ne
    obtain ⟨f, hf⟩ := exists_surjective_iff_nontrivial_linearMap_of_isSimpleModule.mpr hnt
    exact ⟨e.symm.toLinearMap ∘ₗ f, e.symm.surjective.comp hf⟩

/-- **Proposition 4.4(b)**: If `M` is a non-torsion `ℤ`-module (`Submodule.torsion ℤ M ≠ ⊤`),
then `M` is co-Kasch if and only if `Ideal.span {(p : ℤ)} • (⊤ : Submodule ℤ M) ≠ ⊤` (`pM ≠ M`)
for every prime `p`. -/
theorem isCoKasch_int_iff_of_not_torsion {M : Type v} [AddCommGroup M] [Module ℤ M]
    (hT : Submodule.torsion ℤ M ≠ ⊤) :
    IsCoKasch ℤ M ↔
      ∀ p : ℕ, Nat.Prime p → (Ideal.span {(p : ℤ)} • (⊤ : Submodule ℤ M)) ≠ ⊤ := by
  rw [isCoKasch_iff_forall_isMaximal_nontrivial_of_torsion_ne_top M hT]
  constructor
  · intro h p hp
    have : Fact p.Prime := ⟨hp⟩
    exact (nontrivial_linearMap_quot_span_prime_iff hp).mp
      (h _ (Int.ideal_span_isMaximal_of_prime p))
  · intro h P hP
    obtain ⟨p, hp, rfl⟩ := exists_prime_span_eq_of_isMaximal_int hP
    exact (nontrivial_linearMap_quot_span_prime_iff hp).mpr (h p hp)

/-- Torsion co-Kasch witness for Proposition 4.4(a): `ZMod 6` is a nontrivial torsion `ℤ`-module
that is co-Kasch. -/
theorem isCoKasch_int_zmod_six :
    Nontrivial (ZMod 6) ∧ Submodule.torsion ℤ (ZMod 6) = ⊤ ∧ IsCoKasch ℤ (ZMod 6) := by
  have : Fact (1 < 6) := ⟨by decide⟩
  have h6_zmod : ((6 : ℤ) : ZMod 6) = 0 := by decide
  have ht : Submodule.torsion ℤ (ZMod 6) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦
      (Submodule.mem_torsion_iff x).mpr ⟨⟨6, mem_nonZeroDivisors_of_ne_zero (by decide)⟩, ?_⟩
    change (6 : ℤ) • x = 0
    rw [zsmul_eq_mul, h6_zmod, zero_mul]
  refine ⟨ZMod.nontrivial 6, ht, ?_⟩
  refine (isCoKasch_int_iff_of_torsion ht).mpr fun p hp hpT htop ↦ ?_
  have h1 : (1 : ZMod 6) ∈ Ideal.span {(p : ℤ)} • (⊤ : Submodule ℤ (ZMod 6)) :=
    (eq_top_iff.mp htop) Submodule.mem_top
  have hcop : Nat.Coprime p 6 := by
    refine hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    obtain ⟨c, hc⟩ := hdvd
    have hc_kill : (c : ℤ) • (1 : ZMod 6) = 0 := by
      refine Submodule.smul_induction_on h1 (fun r hr m _ ↦ ?_) (fun x y hx hy ↦ ?_)
      · obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hr
        have hpc : (c : ℤ) * ((p : ℤ) * k) = (6 : ℤ) * k := by
          rw [← mul_assoc, mul_comm (c : ℤ) (p : ℤ), ← Int.natCast_mul, ← hc]
          norm_num
        rw [smul_smul, hpc, zsmul_eq_mul, Int.cast_mul, h6_zmod, zero_mul, zero_mul]
      · rw [smul_add, hx, hy, add_zero]
    rw [zsmul_eq_mul, mul_one, Int.cast_natCast] at hc_kill
    have h6c : 6 ∣ c := (ZMod.natCast_eq_zero_iff c 6).mp hc_kill
    have hc_pos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | hc_pos
      · simp at hc
      · exact hc_pos
    have h6_le : 6 ≤ c := Nat.le_of_dvd hc_pos h6c
    have hp_ge : 2 ≤ p := hp.two_le
    nlinarith
  obtain ⟨x, hxT, hx0⟩ := (Submodule.ne_bot_iff (TauCeti.pPowerTorsion p ℤ (ZMod 6))).mp hpT
  obtain ⟨k, hk⟩ := TauCeti.mem_pPowerTorsion_iff.mp hxT
  have hcop_pow : Nat.Coprime (p ^ k) 6 := hcop.pow_left k
  have hunit : IsUnit ((p ^ k : ℕ) : ZMod 6) := (ZMod.isUnit_iff_coprime (p ^ k) 6).mpr hcop_pow
  obtain ⟨u, hu⟩ := hunit
  have hux : (u : ZMod 6) * x = 0 := by
    rw [hu]
    simpa [nsmul_eq_mul] using hk
  exact hx0 (by simpa using congrArg ((↑u⁻¹ : ZMod 6) * ·) hux)

/-- Torsion non-co-Kasch witness for Proposition 4.4(a): `ℚ ⧸ ℤ` is a nontrivial divisible
torsion `ℤ`-module that is not co-Kasch. -/
theorem not_isCoKasch_int_rat_quot_int :
    let ZSub : Submodule ℤ ℚ := LinearMap.range (Algebra.linearMap ℤ ℚ)
    Nontrivial (ℚ ⧸ ZSub) ∧ Submodule.torsion ℤ (ℚ ⧸ ZSub) = ⊤ ∧ ¬ IsCoKasch ℤ (ℚ ⧸ ZSub) := by
  intro ZSub
  have hhalf_not : (1 / 2 : ℚ) ∉ ZSub := by
    rintro ⟨n, hn⟩
    change (n : ℚ) = 1 / 2 at hn
    have h2 : (2 * n : ℚ) = 1 := by linarith
    have h2z : (2 * n : ℤ) = 1 := by exact_mod_cast h2
    omega
  have hnt : Nontrivial (ℚ ⧸ ZSub) :=
    ⟨⟨ZSub.mkQ (1 / 2), 0, fun h ↦ hhalf_not ((Submodule.Quotient.mk_eq_zero ZSub).mp h)⟩⟩
  have ht : Submodule.torsion ℤ (ℚ ⧸ ZSub) = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    obtain ⟨q, rfl⟩ := ZSub.mkQ_surjective z
    refine (Submodule.mem_torsion_iff _).mpr ⟨⟨(q.den : ℤ), mem_nonZeroDivisors_of_ne_zero
      (Int.natCast_ne_zero.mpr q.den_nz)⟩, ?_⟩
    change (q.den : ℤ) • ZSub.mkQ q = 0
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨q.num, ?_⟩
    change (q.num : ℚ) = (q.den : ℤ) • q
    rw [zsmul_eq_mul, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num]
  refine ⟨hnt, ht, fun hck ↦ ?_⟩
  have hp2T : TauCeti.pPowerTorsion 2 ℤ (ℚ ⧸ ZSub) ≠ ⊥ := by
    refine (Submodule.ne_bot_iff _).mpr ⟨ZSub.mkQ (1 / 2), ?_, fun h ↦ hhalf_not
      ((Submodule.Quotient.mk_eq_zero ZSub).mp h)⟩
    refine TauCeti.mem_pPowerTorsion_iff.mpr ⟨1, ?_⟩
    rw [pow_one, ← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨1, ?_⟩
    norm_num
  have hne := (isCoKasch_int_iff_of_torsion ht).mp hck 2 Nat.prime_two hp2T
  apply hne
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨q, rfl⟩ := ZSub.mkQ_surjective z
  have hmem : (2 : ℤ) • ZSub.mkQ (q / 2) ∈
      Ideal.span {(2 : ℤ)} • (⊤ : Submodule ℤ (ℚ ⧸ ZSub)) :=
    Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
  have heq : (2 : ℤ) • ZSub.mkQ (q / 2) = ZSub.mkQ q := by
    rw [← map_smul]
    congr 1
    rw [zsmul_eq_mul]
    ring
  exact heq ▸ hmem

/-- Non-torsion co-Kasch witness for Proposition 4.4(b): `ℤ` is non-torsion and co-Kasch. -/
theorem isCoKasch_int_int :
    Submodule.torsion ℤ ℤ ≠ ⊤ ∧ IsCoKasch ℤ ℤ := by
  refine ⟨fun htop ↦ ?_, IsCoKasch.of_free ℤ⟩
  have h1 : (1 : ℤ) ∈ Submodule.torsion ℤ ℤ := htop ▸ Submodule.mem_top
  obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff (1 : ℤ)).mp h1
  have hr0 : (r : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero r
  have hrz : (r : ℤ) = 0 := by
    change (r : ℤ) • (1 : ℤ) = 0 at hr
    rw [smul_eq_mul, mul_one] at hr
    exact hr
  exact hr0 hrz

/-- Non-torsion non-co-Kasch witness for Proposition 4.4(b): `ℚ` as a `ℤ`-module is non-torsion
and not co-Kasch. -/
theorem not_isCoKasch_int_rat :
    Submodule.torsion ℤ ℚ ≠ ⊤ ∧ ¬ IsCoKasch ℤ ℚ := by
  have ht : Submodule.torsion ℤ ℚ ≠ ⊤ := by
    intro htop
    have h1 : (1 : ℚ) ∈ Submodule.torsion ℤ ℚ := htop ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff (1 : ℚ)).mp h1
    have hr0 : (r : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero r
    have hrz : (r : ℤ) = 0 := by
      change (r : ℤ) • (1 : ℚ) = 0 at hr
      rw [zsmul_eq_mul, mul_one] at hr
      exact Int.cast_eq_zero.mp hr
    exact hr0 hrz
  refine ⟨ht, fun hck ↦ ?_⟩
  have hne := (isCoKasch_int_iff_of_not_torsion ht).mp hck 2 Nat.prime_two
  apply hne
  refine eq_top_iff.mpr fun q _ ↦ ?_
  have hmem : (2 : ℤ) • (q / 2) ∈ Ideal.span {(2 : ℤ)} • (⊤ : Submodule ℤ ℚ) :=
    Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
  have heq : (2 : ℤ) • (q / 2) = q := by
    rw [zsmul_eq_mul]
    ring
  exact heq ▸ hmem

end Prop4_4

end Papers.arxiv_2409_04059
