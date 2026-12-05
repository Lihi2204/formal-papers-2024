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

public import PaperLib.RingTheory.Idempotents.EndomorphismBaer
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.Module.Injective.Envelope.Basic
public import TauCeti.Algebra.Module.Injective.Envelope.Existence
public import TauCeti.RingTheory.SimpleModule.Socle

import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Order.Minimal
import Mathlib.Order.Zorn
import TauCeti.RingTheory.Jacobson.MulOpposite
import TauCeti.RingTheory.LocalRing.Residue

/-!
# Co-Kasch Modules: Core Definitions, Characterizations, and Examples

Formalizes the foundational definitions and first half of Section 2 of *Co-Kasch Modules*
(`arXiv:2409.04059`, `main.tex`), together with the module- and
ring-theoretic predicates studied across Sections 2–4:

* Subfactors (`IsSubfactor`) and co-Kasch modules (`IsCoKasch`), both for general `R`-modules and
  explicitly specialized to right `R`-modules via `Rᵐᵒᵖ`.
* Hom-space and cyclic-submodule characterizations of co-Kasch modules (`isCoKasch_tfae`,
  `isCoKasch_op_tfae`).
* Standard families of co-Kasch modules (`IsCoKasch.prod_ring`, `IsCoKasch.prod_ring_op`,
  `IsCoKasch.of_isSemisimpleModule`, `IsCoKasch.of_free`,
  `IsCoKasch.prod_directSum_quot_isMaximal`, `IsCoKasch.prod_pi_quot_isMaximal`).
* Kasch modules (`IsKaschModule`), $H$-rings (`IsHRing`, `IsRightHRing`), max-rings (`IsMaxRing`,
  `IsRightMaxRing`), locally artinian modules (`IsLocallyArtinian`), the $(\diamond)$ property
  (`SatisfiesDiamond`, `SatisfiesRightDiamond`), co-noetherian rings (`IsCoNoetherianRing`,
  `IsRightCoNoetherianRing`), Kasch and dual Kasch rings (`IsKaschRing`, `IsDualKaschRing`),
  classical commutative rings (`IsClassicalRing`), retractable-module bridge
  (`isRetractable_iff_forall_nontrivial_linearMap`), and max-projective modules (`IsMaxProjective`),
  proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_04059.IsSubfactor`
* `Papers.arxiv_2409_04059.IsCoKasch`
* `Papers.arxiv_2409_04059.isCoKasch_tfae`
* `Papers.arxiv_2409_04059.IsCoKasch.prod_ring_op`
* `Papers.arxiv_2409_04059.IsCoKasch.of_isSemisimpleModule`
* `Papers.arxiv_2409_04059.IsCoKasch.of_free`
* `Papers.arxiv_2409_04059.IsCoKasch.prod_directSum_quot_isMaximal`
* `Papers.arxiv_2409_04059.IsCoKasch.prod_pi_quot_isMaximal`
* `Papers.arxiv_2409_04059.IsKaschModule`
* `Papers.arxiv_2409_04059.IsHRing`, `Papers.arxiv_2409_04059.IsRightHRing`
* `Papers.arxiv_2409_04059.IsMaxRing`, `Papers.arxiv_2409_04059.IsRightMaxRing`
* `Papers.arxiv_2409_04059.SatisfiesDiamond`, `Papers.arxiv_2409_04059.SatisfiesRightDiamond`
* `Papers.arxiv_2409_04059.IsDualKaschRing`, `Papers.arxiv_2409_04059.IsRightDualKaschRing`
* `Papers.arxiv_2409_04059.IsClassicalRing`
* `Papers.arxiv_2409_04059.isRetractable_iff_forall_nontrivial_linearMap`
* `Papers.arxiv_2409_04059.IsMaxProjective`

## Source correspondence

* Definition 2.1 (`main.tex:201-208`): `IsSubfactor`, `IsCoKasch`.
* Proposition 2.2 (`main.tex:212-223`): `isCoKasch_tfae`, `isCoKasch_op_tfae`.
* Proposition 2.3 (`main.tex:242-249`):
  `IsCoKasch.prod_ring`, `IsCoKasch.prod_ring_op`, `IsCoKasch.of_isSemisimpleModule`,
  `IsCoKasch.of_free`, `IsCoKasch.prod_directSum_quot_isMaximal`,
  `IsCoKasch.prod_pi_quot_isMaximal`, `IsCoKasch.prod_directSum_quot_isMaximal_op`,
  `IsCoKasch.prod_pi_quot_isMaximal_op`.
* Standing definitions (`main.tex:157-160, 184, 414, 610, 622, 645`): `IsKaschRing`,
  `IsKaschModule`, `IsHRing`, `IsMaxRing`, `IsLocallyArtinian`, `IsCoNoetherianRing`,
  `SatisfiesDiamond`, `IsDualKaschRing`, `IsClassicalRing`, `IsMaxProjective` (and their `Right*`
  counterparts over `Rᵐᵒᵖ`; $V$-rings use `Ring.IsLeftVRing` from
  `PaperLib.RingTheory.VRing.Basic`, and retractable modules use `Module.IsRetractable` from
  `PaperLib.RingTheory.Idempotents.EndomorphismBaer`).

## Formalization Notes

None.
-/

public section

universe u v w t

namespace Papers.arxiv_2409_04059

section Subfactor

variable (R : Type u) [Ring R] (M : Type v) (N : Type w)
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A module `N` is a **subfactor** of `M` if `N` is linearly equivalent to a submodule of `M ⧸ K`
for some submodule `K` of `M`. -/
def IsSubfactor : Prop :=
  ∃ (K : Submodule R M) (T : Submodule R (M ⧸ K)), Nonempty (N ≃ₗ[R] T)

theorem isSubfactor_def :
    IsSubfactor R M N ↔
      ∃ (K : Submodule R M) (T : Submodule R (M ⧸ K)), Nonempty (N ≃ₗ[R] T) :=
  by rfl

variable {R M N}

/-- `N` is a subfactor of `M` iff `N` embeds linearly into some quotient `M ⧸ K`. -/
theorem isSubfactor_iff_exists_injective :
    IsSubfactor R M N ↔ ∃ (K : Submodule R M) (f : N →ₗ[R] M ⧸ K), Function.Injective f := by
  refine ⟨fun ⟨K, T, ⟨e⟩⟩ ↦ ⟨K, T.subtype ∘ₗ e.toLinearMap, T.injective_subtype.comp e.injective⟩,
    fun ⟨K, f, hf⟩ ↦ ⟨K, LinearMap.range f, ⟨LinearEquiv.ofInjective f hf⟩⟩⟩

/-- Being a subfactor is invariant under linear equivalence in the target. -/
theorem IsSubfactor.congr_right {N' : Type t} [AddCommGroup N'] [Module R N']
    (h : IsSubfactor R M N) (e : N ≃ₗ[R] N') : IsSubfactor R M N' :=
  let ⟨K, T, ⟨eT⟩⟩ := h
  ⟨K, T, ⟨e.symm.trans eT⟩⟩

/-- Being a subfactor is invariant under linear equivalence in the ambient module. -/
theorem IsSubfactor.congr_left {M' : Type t} [AddCommGroup M'] [Module R M']
    (h : IsSubfactor R M N) (e : M ≃ₗ[R] M') : IsSubfactor R M' N := by
  obtain ⟨K, T, ⟨eT⟩⟩ := h
  let K' : Submodule R M' := K.map e.toLinearMap
  let eqv : (M ⧸ K) ≃ₗ[R] (M' ⧸ K') := Submodule.Quotient.equiv K K' e rfl
  refine ⟨K', T.map eqv.toLinearMap, ⟨eT.trans (eqv.submoduleMap T)⟩⟩

/-- Every module is a subfactor of itself. -/
theorem isSubfactor_self : IsSubfactor R M M :=
  ⟨⊥, ⊤, ⟨(Submodule.quotEquivOfEqBot ⊥ rfl).symm.trans Submodule.topEquiv.symm⟩⟩

/-- Every submodule of `M` is a subfactor of `M`. -/
theorem isSubfactor_submodule (T : Submodule R M) : IsSubfactor R M T :=
  ⟨⊥, T.map (⊥ : Submodule R M).mkQ,
    ⟨(T.equivMapOfInjective (⊥ : Submodule R M).mkQ
      (LinearMap.ker_eq_bot.mp (Submodule.ker_mkQ ⊥)))⟩⟩

/-- Every quotient of `M` is a subfactor of `M`. -/
theorem isSubfactor_quotient (K : Submodule R M) : IsSubfactor R M (M ⧸ K) :=
  ⟨K, ⊤, ⟨Submodule.topEquiv.symm⟩⟩

/-- If `N` embeds into a subfactor of `M`, then `N` is a subfactor of `M`. -/
theorem IsSubfactor.of_injective {L : Type t} [AddCommGroup L] [Module R L]
    (h : IsSubfactor R M L) (f : N →ₗ[R] L) (hf : Function.Injective f) :
    IsSubfactor R M N := by
  rw [isSubfactor_iff_exists_injective] at h ⊢
  obtain ⟨K, g, hg⟩ := h
  exact ⟨K, g ∘ₗ f, hg.comp hf⟩

/-- Every quotient of a subfactor of `M` is a subfactor of `M` (transitivity onto quotients). -/
theorem IsSubfactor.quotient {L : Type t} [AddCommGroup L] [Module R L]
    (h : IsSubfactor R M L) (Q : Submodule R L) : IsSubfactor R M (L ⧸ Q) := by
  obtain ⟨K, T, ⟨e⟩⟩ := h
  let Q' : Submodule R T := Q.map e.toLinearMap
  let K' : Submodule R M := (Q'.map T.subtype).comap K.mkQ
  have hKK' : K ≤ K' := fun x hx ↦ by
    rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hx]
    exact zero_mem _
  let φ : (M ⧸ K) →ₗ[R] (M ⧸ K') := Submodule.liftQ K K'.mkQ fun x hx ↦ by
    rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hKK' hx
  let ψ : L →ₗ[R] (M ⧸ K') := φ ∘ₗ T.subtype ∘ₗ e.toLinearMap
  have hker : LinearMap.ker ψ = Q := by
    ext x
    have hφ_eq : φ (T.subtype (e x)) = 0 ↔ (e x : M ⧸ K) ∈ Q'.map T.subtype := by
      obtain ⟨m, hm⟩ := K.mkQ_surjective (e x : M ⧸ K)
      have hsub : T.subtype (e x) = K.mkQ m := hm.symm
      rw [hsub, ← hm]
      change K'.mkQ m = 0 ↔ K.mkQ m ∈ Q'.map T.subtype
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rfl
    change φ (T.subtype (e x)) = 0 ↔ x ∈ Q
    rw [hφ_eq]
    simp only [Submodule.mem_map, Submodule.coe_subtype, Q']
    constructor
    · rintro ⟨_, ⟨z, hzQ, rfl⟩, hzy⟩
      exact e.injective (Subtype.ext hzy) ▸ hzQ
    · intro hxQ
      exact ⟨e x, ⟨x, hxQ, rfl⟩, rfl⟩
  exact (isSubfactor_iff_exists_injective).mpr ⟨K', Submodule.liftQ Q ψ hker.ge,
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' Q ψ hker.symm)⟩

/-- Subfactors are transitive: a subfactor of a subfactor of `M` is a subfactor of `M`. -/
theorem IsSubfactor.trans {L : Type t} [AddCommGroup L] [Module R L]
    (hNL : IsSubfactor R L N) (hLM : IsSubfactor R M L) : IsSubfactor R M N := by
  obtain ⟨Q, T, ⟨e⟩⟩ := hNL
  exact (hLM.quotient Q).of_injective (T.subtype ∘ₗ e.toLinearMap)
    (T.injective_subtype.comp e.injective)

/-- A subfactor of a submodule of `M` is a subfactor of `M`. -/
theorem IsSubfactor.of_submodule {L : Submodule R M} (h : IsSubfactor R L N) :
    IsSubfactor R M N :=
  h.trans (isSubfactor_submodule L)

/-- A subfactor of a quotient of `M` is a subfactor of `M`. -/
theorem IsSubfactor.of_quotient {K : Submodule R M} (h : IsSubfactor R (M ⧸ K) N) :
    IsSubfactor R M N :=
  h.trans (isSubfactor_self.quotient K)

end Subfactor

section CoKaschDefs

variable (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M]

/-- A module `M` is **co-Kasch** if every simple subfactor of `M` is a homomorphic image of `M`. -/
class IsCoKasch : Prop where
  /-- Every simple submodule `S` of a quotient `M ⧸ K` admits a linear surjection from `M`. -/
  exists_surjective : ∀ (K : Submodule R M) (S : Submodule R (M ⧸ K)),
    IsSimpleModule R S → ∃ f : M →ₗ[R] S, Function.Surjective f

variable {R M}

theorem isCoKasch_iff :
    IsCoKasch R M ↔ ∀ (K : Submodule R M) (S : Submodule R (M ⧸ K)),
      IsSimpleModule R S → ∃ f : M →ₗ[R] S, Function.Surjective f :=
  ⟨fun h ↦ h.exists_surjective, fun h ↦ ⟨h⟩⟩

/-- For a simple `R`-module `S`, existence of a surjection `M →ₗ[R] S` is equivalent to
nontriviality of `M →ₗ[R] S`. -/
theorem exists_surjective_iff_nontrivial_linearMap_of_isSimpleModule {S : Type w}
    [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    (∃ f : M →ₗ[R] S, Function.Surjective f) ↔ Nontrivial (M →ₗ[R] S) := by
  constructor
  · rintro ⟨f, hf⟩
    have := IsSimpleModule.nontrivial R S
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    obtain ⟨m, rfl⟩ := hf s
    exact ⟨⟨f, 0, fun h ↦ hs (by simpa using LinearMap.congr_fun h m)⟩⟩
  · intro h
    obtain ⟨f, hf⟩ := exists_ne (0 : M →ₗ[R] S)
    refine ⟨f, LinearMap.range_eq_top.mp ?_⟩
    exact (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range f)).resolve_left fun hbot ↦
      hf (LinearMap.ext fun m ↦ (Submodule.mem_bot R).mp (hbot ▸ LinearMap.mem_range_self f m))

/-- Every simple subfactor `S` (in any universe) of a co-Kasch module `M` is a homomorphic image
of `M`. -/
theorem IsCoKasch.exists_surjective_of_isSubfactor (hM : IsCoKasch R M) {S : Type w}
    [AddCommGroup S] [Module R S] [IsSimpleModule R S] (hS : IsSubfactor R M S) :
    ∃ f : M →ₗ[R] S, Function.Surjective f := by
  obtain ⟨K, T, ⟨e⟩⟩ := hS
  have : IsSimpleModule R T := IsSimpleModule.congr e.symm
  obtain ⟨f, hf⟩ := hM.exists_surjective K T ‹_›
  exact ⟨e.symm.toLinearMap ∘ₗ f, e.symm.surjective.comp hf⟩

/-- Every simple subfactor `S` (in any universe) of a co-Kasch module `M` has a nonzero linear map
`M →ₗ[R] S`. -/
theorem IsCoKasch.nontrivial_linearMap_of_isSubfactor (hM : IsCoKasch R M) {S : Type w}
    [AddCommGroup S] [Module R S] [IsSimpleModule R S] (hS : IsSubfactor R M S) :
    Nontrivial (M →ₗ[R] S) :=
  exists_surjective_iff_nontrivial_linearMap_of_isSimpleModule.mp
    (hM.exists_surjective_of_isSubfactor hS)

/-- Co-Kasch is preserved under linear equivalence. -/
theorem IsCoKasch.congr {N : Type w} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    [hM : IsCoKasch R M] : IsCoKasch R N where
  exists_surjective K S _ := by
    have hS : IsSubfactor R M S := (isSubfactor_submodule S).of_quotient.congr_left e.symm
    obtain ⟨f, hf⟩ := hM.exists_surjective_of_isSubfactor hS
    exact ⟨f ∘ₗ e.symm.toLinearMap, hf.comp e.symm.surjective⟩

/-- Co-Kasch is invariant under linear equivalence. -/
theorem isCoKasch_congr {N : Type w} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : IsCoKasch R M ↔ IsCoKasch R N :=
  ⟨fun _ ↦ IsCoKasch.congr e, fun _ ↦ IsCoKasch.congr e.symm⟩

/-- Every subsingleton module is vacuously co-Kasch. -/
theorem isCoKasch_of_subsingleton [Subsingleton M] : IsCoKasch R M where
  exists_surjective _ S _ := by
    have : Subsingleton S := ⟨fun x y ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    exact absurd (IsSimpleModule.nontrivial R S) (not_nontrivial S)

/-- Characterization of co-Kasch modules by simple subfactors in the universe of `R`. -/
theorem isCoKasch_iff_forall_isSubfactor :
    IsCoKasch R M ↔ ∀ (S : Type u) [AddCommGroup S] [Module R S],
      IsSimpleModule R S → IsSubfactor R M S → ∃ f : M →ₗ[R] S, Function.Surjective f := by
  refine ⟨fun hM S _ _ _ hS ↦ hM.exists_surjective_of_isSubfactor hS, fun h ↦ ⟨?_⟩⟩
  intro K T _
  obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule R T)
  have : IsSimpleModule R (R ⧸ 𝔪) := isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp h𝔪)
  have hS : IsSubfactor R M (R ⧸ 𝔪) := (isSubfactor_submodule T).of_quotient.congr_right e
  obtain ⟨f, hf⟩ := h (R ⧸ 𝔪) inferInstance hS
  exact ⟨e.symm.toLinearMap ∘ₗ f, e.symm.surjective.comp hf⟩

/-- Equivalence of conditions characterizing co-Kasch modules:
1. `M` is co-Kasch;
2. `Nontrivial (M →ₗ[R] S)` for every simple subfactor `S` of `M`;
3. if `Nontrivial (Submodule.span R {m} →ₗ[R] S)` for some `m : M` and simple module `S`, then
   `Nontrivial (M →ₗ[R] S)`. -/
theorem isCoKasch_tfae :
    List.TFAE [
      IsCoKasch R M,
      ∀ (S : Type u) [AddCommGroup S] [Module R S],
        IsSimpleModule R S → IsSubfactor R M S → Nontrivial (M →ₗ[R] S),
      ∀ (m : M) (S : Type u) [AddCommGroup S] [Module R S], IsSimpleModule R S →
        Nontrivial (Submodule.span R {m} →ₗ[R] S) → Nontrivial (M →ₗ[R] S)
    ] := by
  tfae_have 1 → 2 := fun hM S _ _ _ hS ↦ hM.nontrivial_linearMap_of_isSubfactor hS
  tfae_have 2 → 3 := fun h m S _ _ _ hhom ↦ by
    obtain ⟨f, hf⟩ := exists_surjective_iff_nontrivial_linearMap_of_isSimpleModule.mpr hhom
    let q : (Submodule.span R {m} ⧸ LinearMap.ker f) ≃ₗ[R] S := f.quotKerEquivOfSurjective hf
    have hS : IsSubfactor R M S := by
      have : IsSubfactor R (Submodule.span R {m}) S :=
        ⟨LinearMap.ker f, ⊤, ⟨q.symm.trans Submodule.topEquiv.symm⟩⟩
      exact this.of_submodule
    exact h S inferInstance hS
  tfae_have 3 → 1 := fun h ↦ isCoKasch_iff.mpr fun K S hS ↦ by
    have := IsSimpleModule.nontrivial R S
    obtain ⟨⟨z, hz⟩, hzne⟩ := exists_ne (0 : S)
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective K z
    have hmk : K.mkQ m = z := hm
    have hm_ne : K.mkQ m ≠ 0 := fun h0 ↦ hzne (Subtype.ext (hmk.symm.trans h0))
    let g : Submodule.span R {m} →ₗ[R] S :=
      { toFun := fun x ↦
          ⟨K.mkQ x.1, by
            obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.2
            rw [← hr, map_smul, hmk]
            exact S.smul_mem r hz⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun r x ↦ Subtype.ext (map_smul _ r _) }
    have hg_ne : g ≠ 0 := fun h0 ↦ hm_ne <| by
      have := congrArg Subtype.val
        (LinearMap.congr_fun h0 ⟨m, Submodule.mem_span_singleton_self m⟩)
      simpa [g] using this
    obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hS
    have : IsSimpleModule R (R ⧸ 𝔪) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp h𝔪)
    have hhom_m : Nontrivial (Submodule.span R {m} →ₗ[R] (R ⧸ 𝔪)) :=
      ⟨⟨e.toLinearMap ∘ₗ g, 0, fun h0 ↦ hg_ne <| LinearMap.ext fun x ↦
        e.injective (by simpa using LinearMap.congr_fun h0 x)⟩⟩
    obtain ⟨f₀, hf₀⟩ :=
      exists_surjective_iff_nontrivial_linearMap_of_isSimpleModule.mpr
        (h m (R ⧸ 𝔪) inferInstance hhom_m)
    exact ⟨e.symm.toLinearMap ∘ₗ f₀, e.symm.surjective.comp hf₀⟩
  tfae_finish

end CoKaschDefs

/-- Right-`R`-module specialization of `isCoKasch_tfae` (via `Rᵐᵒᵖ`). -/
theorem isCoKasch_op_tfae {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    List.TFAE [
      IsCoKasch Rᵐᵒᵖ M,
      ∀ (S : Type u) [AddCommGroup S] [Module Rᵐᵒᵖ S],
        IsSimpleModule Rᵐᵒᵖ S → IsSubfactor Rᵐᵒᵖ M S → Nontrivial (M →ₗ[Rᵐᵒᵖ] S),
      ∀ (m : M) (S : Type u) [AddCommGroup S] [Module Rᵐᵒᵖ S], IsSimpleModule Rᵐᵒᵖ S →
        Nontrivial (Submodule.span Rᵐᵒᵖ {m} →ₗ[Rᵐᵒᵖ] S) → Nontrivial (M →ₗ[Rᵐᵒᵖ] S)
    ] :=
  isCoKasch_tfae

section Examples

/-- Canonical right-`R`-linear equivalence between `R` (viewed as a right `R`-module) and the
regular left `Rᵐᵒᵖ`-module `Rᵐᵒᵖ`. -/
def opLinearEquiv (R : Type u) [Ring R] : R ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ where
  toFun := MulOpposite.op
  invFun := MulOpposite.unop
  left_inv := MulOpposite.unop_op
  right_inv := MulOpposite.op_unop
  map_add' := MulOpposite.op_add
  map_smul' _ _ := rfl

@[simp]
theorem opLinearEquiv_apply {R : Type u} [Ring R] (r : R) :
    opLinearEquiv R r = MulOpposite.op r := by rfl

@[simp]
theorem opLinearEquiv_symm_apply {R : Type u} [Ring R] (r : Rᵐᵒᵖ) :
    (opLinearEquiv R).symm r = MulOpposite.unop r := by
  rfl

variable {R : Type u} [Ring R]

/-- Every module of the form `N × R` is co-Kasch as a left `R`-module. -/
theorem IsCoKasch.prod_ring (N : Type v) [AddCommGroup N] [Module R N] :
    IsCoKasch R (N × R) where
  exists_surjective _ S _ := by
    obtain ⟨𝔪, _, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule R S)
    exact ⟨e.symm.toLinearMap ∘ₗ 𝔪.mkQ ∘ₗ LinearMap.snd R N R,
      e.symm.surjective.comp (𝔪.mkQ_surjective.comp LinearMap.snd_surjective)⟩

/-- Every module of the form `R × N` is co-Kasch as a left `R`-module. -/
theorem IsCoKasch.ring_prod (N : Type v) [AddCommGroup N] [Module R N] :
    IsCoKasch R (R × N) :=
  (isCoKasch_congr (LinearEquiv.prodComm R N R)).mp (IsCoKasch.prod_ring N)

/-- Every module of the form `N × R` is co-Kasch as a right `R`-module (i.e., over `Rᵐᵒᵖ`). -/
theorem IsCoKasch.prod_ring_op (N : Type v) [AddCommGroup N] [Module Rᵐᵒᵖ N] :
    IsCoKasch Rᵐᵒᵖ (N × R) :=
  (isCoKasch_congr (LinearEquiv.prodCongr (LinearEquiv.refl Rᵐᵒᵖ N) (opLinearEquiv R))).mpr
    (IsCoKasch.prod_ring N)

/-- Every semisimple module is co-Kasch. -/
theorem IsCoKasch.of_isSemisimpleModule (M : Type v) [AddCommGroup M] [Module R M]
    [IsSemisimpleModule R M] : IsCoKasch R M where
  exists_surjective K S _ := by
    obtain ⟨T, hT⟩ := exists_isCompl (S.comap K.mkQ)
    let p : M →ₗ[R] S.comap K.mkQ := Submodule.projectionOnto (S.comap K.mkQ) T hT
    let q : S.comap K.mkQ →ₗ[R] S :=
      (K.mkQ ∘ₗ (S.comap K.mkQ).subtype).codRestrict S fun x ↦ x.2
    refine ⟨q ∘ₗ p, fun s ↦ ?_⟩
    obtain ⟨m, hm⟩ := K.mkQ_surjective s.1
    have hm_mem : m ∈ S.comap K.mkQ := by
      change K.mkQ m ∈ S
      rw [hm]
      exact s.2
    refine ⟨m, Subtype.ext ?_⟩
    change K.mkQ (p m).1 = s.1
    rw [Submodule.projectionOnto_apply_left hT ⟨m, hm_mem⟩]
    exact hm

/-- Every free module is co-Kasch. -/
theorem IsCoKasch.of_free (M : Type v) [AddCommGroup M] [Module R M] [Module.Free R M] :
    IsCoKasch R M := by
  rcases subsingleton_or_nontrivial M with _ | _
  · exact isCoKasch_of_subsingleton
  · let b := Module.Free.chooseBasis R M
    have : Nonempty (Module.Free.ChooseBasisIndex R M) := b.index_nonempty
    let i₀ := Classical.arbitrary (Module.Free.ChooseBasisIndex R M)
    refine isCoKasch_iff.mpr fun _ S _ ↦ ?_
    obtain ⟨𝔪, _, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule R S)
    refine ⟨e.symm.toLinearMap ∘ₗ 𝔪.mkQ ∘ₗ b.coord i₀, fun s ↦ ?_⟩
    obtain ⟨r, hr⟩ := 𝔪.mkQ_surjective (e s)
    refine ⟨r • b i₀, ?_⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, b.coord_apply,
      map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same, hr, e.symm_apply_apply]

/-- For every `R`-module `M`, `M × (⨁ P : Ω, R ⧸ P)` is co-Kasch, where `Ω` is the set of maximal
ideals of `R`. -/
theorem IsCoKasch.prod_directSum_quot_isMaximal (M : Type v) [AddCommGroup M] [Module R M] :
    IsCoKasch R (M × DirectSum {P : Ideal R // P.IsMaximal} (fun P ↦ R ⧸ P.1)) where
  exists_surjective _ S _ := by
    classical
    obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule R S)
    let P₀ : {P : Ideal R // P.IsMaximal} := ⟨𝔪, h𝔪⟩
    let proj := DirectSum.component R {P : Ideal R // P.IsMaximal} (fun P ↦ R ⧸ P.1) P₀
    refine ⟨e.symm.toLinearMap ∘ₗ proj ∘ₗ LinearMap.snd R M _, fun s ↦ ?_⟩
    refine ⟨(0, DirectSum.lof R _ (fun P ↦ R ⧸ P.1) P₀ (e s)), ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.snd_apply, LinearEquiv.coe_coe, proj]
    rw [DirectSum.component.lof_self]
    exact e.symm_apply_apply s

/-- For every `R`-module `M`, `M × (∀ P : Ω, R ⧸ P)` is co-Kasch, where `Ω` is the set of maximal
ideals of `R`. -/
theorem IsCoKasch.prod_pi_quot_isMaximal (M : Type v) [AddCommGroup M] [Module R M] :
    IsCoKasch R (M × (∀ P : {P : Ideal R // P.IsMaximal}, R ⧸ P.1)) where
  exists_surjective _ S _ := by
    classical
    obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule R S)
    let P₀ : {P : Ideal R // P.IsMaximal} := ⟨𝔪, h𝔪⟩
    refine ⟨e.symm.toLinearMap ∘ₗ LinearMap.proj P₀ ∘ₗ LinearMap.snd R M _, fun s ↦ ?_⟩
    refine ⟨(0, fun P ↦ if h : P = P₀ then h ▸ e s else 0), ?_⟩
    simp [P₀]

/-- Helper transferring maximal ideals of `Rᵐᵒᵖ` to maximal right ideals of `R` together with a
quotient equivalence. -/
private def quotMaximalRightIdealEquiv (𝔪 : Ideal Rᵐᵒᵖ) (h𝔪 : 𝔪.IsMaximal) :
    Σ' (P : {P : Submodule Rᵐᵒᵖ R // IsCoatom P}), (R ⧸ P.1) ≃ₗ[Rᵐᵒᵖ] (Rᵐᵒᵖ ⧸ 𝔪) := by
  let φ := opLinearEquiv R
  let 𝔪_sub : Submodule Rᵐᵒᵖ Rᵐᵒᵖ := 𝔪
  let oiso := Submodule.orderIsoMapComap φ
  let P_sub : Submodule Rᵐᵒᵖ R := oiso.symm 𝔪_sub
  have hP : IsCoatom P_sub :=
    (OrderIso.isCoatom_iff oiso.symm 𝔪_sub).mpr (Ideal.isMaximal_def.mp h𝔪)
  let toQ : (R ⧸ P_sub) →ₗ[Rᵐᵒᵖ] (Rᵐᵒᵖ ⧸ 𝔪) :=
    Submodule.liftQ P_sub (𝔪.mkQ ∘ₗ φ.toLinearMap) fun r hr ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hr
  let invQ : (Rᵐᵒᵖ ⧸ 𝔪) →ₗ[Rᵐᵒᵖ] (R ⧸ P_sub) :=
    Submodule.liftQ 𝔪 (P_sub.mkQ ∘ₗ φ.symm.toLinearMap) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      change φ (φ.symm x) ∈ 𝔪_sub
      simpa [𝔪_sub] using hx
  refine ⟨⟨P_sub, hP⟩,
    { toFun := toQ
      invFun := invQ
      left_inv := fun z ↦ by
        obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective P_sub z
        change invQ (toQ (P_sub.mkQ r)) = P_sub.mkQ r
        simp [toQ, invQ]
      right_inv := fun z ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective 𝔪 z
        change toQ (invQ (𝔪.mkQ x)) = 𝔪.mkQ x
        simp [toQ, invQ]
      map_add' := toQ.map_add
      map_smul' := toQ.map_smul }⟩

/-- Right-`R`-module form of `IsCoKasch.prod_directSum_quot_isMaximal` over maximal right ideals
`P : Submodule Rᵐᵒᵖ R`. -/
theorem IsCoKasch.prod_directSum_quot_isMaximal_op (M : Type v) [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    IsCoKasch Rᵐᵒᵖ (M × DirectSum {P : Submodule Rᵐᵒᵖ R // IsCoatom P} (fun P ↦ R ⧸ P.1)) where
  exists_surjective _ S _ := by
    classical
    obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ :=
      isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule Rᵐᵒᵖ S)
    obtain ⟨P₀, eqQ⟩ := quotMaximalRightIdealEquiv (R := R) 𝔪 h𝔪
    let proj := DirectSum.component Rᵐᵒᵖ {P : Submodule Rᵐᵒᵖ R // IsCoatom P} (fun P ↦ R ⧸ P.1) P₀
    refine ⟨e.symm.toLinearMap ∘ₗ eqQ.toLinearMap ∘ₗ proj ∘ₗ LinearMap.snd Rᵐᵒᵖ M _, fun s ↦ ?_⟩
    refine ⟨(0, DirectSum.lof Rᵐᵒᵖ _ (fun P ↦ R ⧸ P.1) P₀ (eqQ.symm (e s))), ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.snd_apply, LinearEquiv.coe_coe, proj]
    rw [DirectSum.component.lof_self, eqQ.apply_symm_apply, e.symm_apply_apply]

/-- Right-`R`-module form of `IsCoKasch.prod_pi_quot_isMaximal` over maximal right ideals
`P : Submodule Rᵐᵒᵖ R`. -/
theorem IsCoKasch.prod_pi_quot_isMaximal_op (M : Type v) [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    IsCoKasch Rᵐᵒᵖ (M × (∀ P : {P : Submodule Rᵐᵒᵖ R // IsCoatom P}, R ⧸ P.1)) where
  exists_surjective _ S _ := by
    classical
    obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ :=
      isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule Rᵐᵒᵖ S)
    obtain ⟨P₀, eqQ⟩ := quotMaximalRightIdealEquiv (R := R) 𝔪 h𝔪
    refine ⟨e.symm.toLinearMap ∘ₗ eqQ.toLinearMap ∘ₗ LinearMap.proj P₀ ∘ₗ LinearMap.snd Rᵐᵒᵖ M _,
      fun s ↦ ?_⟩
    refine ⟨(0, fun P ↦ if h : P = P₀ then h ▸ eqQ.symm (e s) else 0), ?_⟩
    simp

end Examples

section StandingRingAndModuleClasses

/-- A module `M` is a **Kasch module** if every simple subfactor of `M` embeds linearly into `M`. -/
class IsKaschModule (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] : Prop where
  /-- Every simple submodule `S` of a quotient `M ⧸ K` embeds linearly into `M`. -/
  exists_injective : ∀ (K : Submodule R M) (S : Submodule R (M ⧸ K)),
    IsSimpleModule R S → ∃ f : S →ₗ[R] M, Function.Injective f

theorem isKaschModule_iff {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M] :
    IsKaschModule R M ↔ ∀ (K : Submodule R M) (S : Submodule R (M ⧸ K)),
      IsSimpleModule R S → ∃ f : S →ₗ[R] M, Function.Injective f := by
  exact ⟨fun h ↦ h.exists_injective, fun h ↦ ⟨h⟩⟩

/-- Every simple subfactor `S` (in any universe) of a Kasch module `M` embeds linearly into `M`. -/
theorem IsKaschModule.exists_injective_of_isSubfactor {R : Type u} {M : Type v} {S : Type w}
    [Ring R] [AddCommGroup M] [Module R M] (hM : IsKaschModule R M)
    [AddCommGroup S] [Module R S] [IsSimpleModule R S] (hS : IsSubfactor R M S) :
    ∃ f : S →ₗ[R] M, Function.Injective f := by
  obtain ⟨K, T, ⟨e⟩⟩ := hS
  have : IsSimpleModule R T := IsSimpleModule.congr e.symm
  obtain ⟨f, hf⟩ := hM.exists_injective K T ‹_›
  exact ⟨f ∘ₗ e.toLinearMap, hf.comp e.injective⟩

/-- Kasch module property is invariant under linear equivalence. -/
theorem isKaschModule_congr {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    IsKaschModule R M ↔ IsKaschModule R N := by
  refine ⟨fun hM ↦ ⟨fun K S _ ↦ ?_⟩, fun hN ↦ ⟨fun K S _ ↦ ?_⟩⟩
  · have hS : IsSubfactor R M S := (isSubfactor_submodule S).of_quotient.congr_left e.symm
    obtain ⟨f, hf⟩ := hM.exists_injective_of_isSubfactor hS
    exact ⟨e.toLinearMap ∘ₗ f, e.injective.comp hf⟩
  · have hS : IsSubfactor R N S := (isSubfactor_submodule S).of_quotient.congr_left e
    obtain ⟨f, hf⟩ := hN.exists_injective_of_isSubfactor hS
    exact ⟨e.symm.toLinearMap ∘ₗ f, e.symm.injective.comp hf⟩

/-- A ring `A` is a (left) **$H$-ring** if injective envelopes of nonisomorphic simple `A`-modules
have only the zero homomorphism between them. -/
def IsHRing (A : Type u) [Ring A] : Prop :=
  ∀ ⦃S₁ S₂ E₁ E₂ : Type u⦄ [AddCommGroup S₁] [Module A S₁] [IsSimpleModule A S₁]
    [AddCommGroup S₂] [Module A S₂] [IsSimpleModule A S₂]
    [AddCommGroup E₁] [Module A E₁] [AddCommGroup E₂] [Module A E₂]
    {i₁ : S₁ →ₗ[A] E₁} {i₂ : S₂ →ₗ[A] E₂},
    TauCeti.IsInjectiveEnvelope i₁ → TauCeti.IsInjectiveEnvelope i₂ →
    IsEmpty (S₁ ≃ₗ[A] S₂) → Subsingleton (E₁ →ₗ[A] E₂)

theorem isHRing_def (A : Type u) [Ring A] :
    IsHRing A ↔
      ∀ ⦃S₁ S₂ E₁ E₂ : Type u⦄ [AddCommGroup S₁] [Module A S₁] [IsSimpleModule A S₁]
        [AddCommGroup S₂] [Module A S₂] [IsSimpleModule A S₂]
        [AddCommGroup E₁] [Module A E₁] [AddCommGroup E₂] [Module A E₂]
        {i₁ : S₁ →ₗ[A] E₁} {i₂ : S₂ →ₗ[A] E₂},
        TauCeti.IsInjectiveEnvelope i₁ → TauCeti.IsInjectiveEnvelope i₂ →
        IsEmpty (S₁ ≃ₗ[A] S₂) → Subsingleton (E₁ →ₗ[A] E₂) :=
  by rfl

/-- A ring `R` is a **right $H$-ring** if injective envelopes of nonisomorphic simple right
`R`-modules have only the zero homomorphism between them. -/
def IsRightHRing (R : Type u) [Ring R] : Prop := IsHRing Rᵐᵒᵖ

@[simp]
theorem isRightHRing_iff {R : Type u} [Ring R] : IsRightHRing R ↔ IsHRing Rᵐᵒᵖ := by rfl

/-- A ring `A` is a (left) **max-ring** if every nontrivial `A`-module has a maximal submodule. -/
def IsMaxRing (A : Type u) [Ring A] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module A M] [Nontrivial M],
    ∃ K : Submodule A M, IsCoatom K

theorem isMaxRing_def (A : Type u) [Ring A] :
    IsMaxRing A ↔ ∀ (M : Type u) [AddCommGroup M] [Module A M] [Nontrivial M],
      ∃ K : Submodule A M, IsCoatom K :=
  by rfl

/-- A ring `R` is a **right max-ring** if every nontrivial right `R`-module has a maximal
submodule. -/
def IsRightMaxRing (R : Type u) [Ring R] : Prop := IsMaxRing Rᵐᵒᵖ

@[simp]
theorem isRightMaxRing_iff {R : Type u} [Ring R] : IsRightMaxRing R ↔ IsMaxRing Rᵐᵒᵖ := by rfl

/-- An `R`-module `M` is **locally artinian** if every finitely generated submodule of `M` is
artinian. -/
def IsLocallyArtinian (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ (N : Submodule R M), N.FG → IsArtinian R N

theorem isLocallyArtinian_def (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] :
    IsLocallyArtinian R M ↔ ∀ (N : Submodule R M), N.FG → IsArtinian R N :=
  by rfl

/-- A ring `A` is (left) **co-noetherian** if the injective envelope of every simple `A`-module is
artinian. -/
def IsCoNoetherianRing (A : Type u) [Ring A] : Prop :=
  ∀ ⦃S E : Type u⦄ [AddCommGroup S] [Module A S] [IsSimpleModule A S]
    [AddCommGroup E] [Module A E] {i : S →ₗ[A] E},
    TauCeti.IsInjectiveEnvelope i → IsArtinian A E

theorem isCoNoetherianRing_def (A : Type u) [Ring A] :
    IsCoNoetherianRing A ↔
      ∀ ⦃S E : Type u⦄ [AddCommGroup S] [Module A S] [IsSimpleModule A S]
        [AddCommGroup E] [Module A E] {i : S →ₗ[A] E},
        TauCeti.IsInjectiveEnvelope i → IsArtinian A E :=
  by rfl

/-- A ring `R` is **right co-noetherian** if the injective envelope of every simple right
`R`-module is artinian. -/
def IsRightCoNoetherianRing (R : Type u) [Ring R] : Prop := IsCoNoetherianRing Rᵐᵒᵖ

@[simp]
theorem isRightCoNoetherianRing_iff {R : Type u} [Ring R] :
    IsRightCoNoetherianRing R ↔ IsCoNoetherianRing Rᵐᵒᵖ := by rfl

/-- A ring `A` satisfies the **$(\diamond)$ property** (on left `A`-modules) if the injective
envelope of every simple `A`-module is locally artinian. -/
def SatisfiesDiamond (A : Type u) [Ring A] : Prop :=
  ∀ ⦃S E : Type u⦄ [AddCommGroup S] [Module A S] [IsSimpleModule A S]
    [AddCommGroup E] [Module A E] {i : S →ₗ[A] E},
    TauCeti.IsInjectiveEnvelope i → IsLocallyArtinian A E

theorem satisfiesDiamond_def (A : Type u) [Ring A] :
    SatisfiesDiamond A ↔
      ∀ ⦃S E : Type u⦄ [AddCommGroup S] [Module A S] [IsSimpleModule A S]
        [AddCommGroup E] [Module A E] {i : S →ₗ[A] E},
        TauCeti.IsInjectiveEnvelope i → IsLocallyArtinian A E :=
  by rfl

/-- A ring `R` satisfies the right **$(\diamond)$ property** if the injective envelope of every
simple right `R`-module is locally artinian. -/
def SatisfiesRightDiamond (R : Type u) [Ring R] : Prop := SatisfiesDiamond Rᵐᵒᵖ

@[simp]
theorem satisfiesRightDiamond_iff {R : Type u} [Ring R] :
    SatisfiesRightDiamond R ↔ SatisfiesDiamond Rᵐᵒᵖ := by rfl

/-- A ring `A` is a (left) **Kasch ring** if every simple `A`-module embeds linearly into `A`. -/
def IsKaschRing (A : Type u) [Ring A] : Prop :=
  ∀ (S : Type u) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
    ∃ f : S →ₗ[A] A, Function.Injective f

theorem isKaschRing_def (A : Type u) [Ring A] :
    IsKaschRing A ↔
      ∀ (S : Type u) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
        ∃ f : S →ₗ[A] A, Function.Injective f :=
  by rfl

/-- A ring `R` is a **right Kasch ring** if every simple right `R`-module embeds into `R`. -/
def IsRightKaschRing (R : Type u) [Ring R] : Prop := IsKaschRing Rᵐᵒᵖ

@[simp]
theorem isRightKaschRing_iff {R : Type u} [Ring R] : IsRightKaschRing R ↔ IsKaschRing Rᵐᵒᵖ := by
  rfl

/-- A ring `A` is (left) **dual Kasch** if every simple `A`-module is a homomorphic image of some
injective `A`-module. -/
def IsDualKaschRing (A : Type u) [Ring A] : Prop :=
  ∀ (S : Type u) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
    ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module A Q) (_ : Module.Injective A Q)
      (f : Q →ₗ[A] S), Function.Surjective f

theorem isDualKaschRing_def (A : Type u) [Ring A] :
    IsDualKaschRing A ↔
      ∀ (S : Type u) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
        ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module A Q) (_ : Module.Injective A Q)
          (f : Q →ₗ[A] S), Function.Surjective f :=
  by rfl

/-- A ring `R` is **right dual Kasch** if every simple right `R`-module is a homomorphic image of
some injective right `R`-module. -/
def IsRightDualKaschRing (R : Type u) [Ring R] : Prop := IsDualKaschRing Rᵐᵒᵖ

@[simp]
theorem isRightDualKaschRing_iff {R : Type u} [Ring R] :
    IsRightDualKaschRing R ↔ IsDualKaschRing Rᵐᵒᵖ := by rfl

/-- A commutative ring `R` is a **classical ring** if every element is either a zero-divisor or a
unit (equivalently, every non-zero-divisor is a unit). -/
def IsClassicalRing (R : Type u) [CommRing R] : Prop :=
  ∀ x : R, (∃ y : R, y ≠ 0 ∧ x * y = 0) ∨ IsUnit x

theorem isClassicalRing_def (R : Type u) [CommRing R] :
    IsClassicalRing R ↔ ∀ x : R, (∃ y : R, y ≠ 0 ∧ x * y = 0) ∨ IsUnit x :=
  by rfl

/-- `R` is a classical commutative ring iff every element of `nonZeroDivisors R` is a unit. -/
theorem isClassicalRing_iff_forall_mem_nonZeroDivisors_isUnit {R : Type u} [CommRing R] :
    IsClassicalRing R ↔ ∀ x ∈ nonZeroDivisors R, IsUnit x := by
  constructor
  · intro h x hx
    rcases h x with ⟨y, hy, hxy⟩ | hu
    · exact absurd ((mem_nonZeroDivisors_iff.mp hx).1 y hxy) hy
    · exact hu
  · intro h x
    by_cases hx : x ∈ nonZeroDivisors R
    · exact Or.inr (h x hx)
    · refine Or.inl ?_
      rw [mem_nonZeroDivisors_iff_right] at hx
      push Not at hx
      obtain ⟨y, hyx, hy⟩ := hx
      exact ⟨y, hy, mul_comm x y ▸ hyx⟩

/-- `Module.IsRetractable R M` holds iff `Nontrivial (M →ₗ[R] N)` for every nonzero submodule `N`
of `M`. -/
theorem isRetractable_iff_forall_nontrivial_linearMap (R : Type u) (M : Type v)
    [Ring R] [AddCommGroup M] [Module R M] :
    Module.IsRetractable R M ↔ ∀ (N : Submodule R M), N ≠ ⊥ → Nontrivial (M →ₗ[R] N) := by
  rw [Module.isRetractable_iff]
  constructor
  · intro h N hN
    obtain ⟨ψ, hψ_ne, hψ_range⟩ := h N hN
    let f : M →ₗ[R] N := ψ.codRestrict N fun m ↦ hψ_range ⟨m, rfl⟩
    refine ⟨⟨f, 0, fun hf0 ↦ hψ_ne (LinearMap.ext fun m ↦ ?_)⟩⟩
    exact congrArg Subtype.val (LinearMap.congr_fun hf0 m)
  · intro h N hN
    obtain ⟨f, g, hne⟩ := h N hN
    let hdiff := f - g
    have hdiff_ne : hdiff ≠ 0 := sub_ne_zero.mpr hne
    refine ⟨N.subtype ∘ₗ hdiff, ?_, ?_⟩
    · intro h0
      exact hdiff_ne (LinearMap.ext fun m ↦ Subtype.ext (LinearMap.congr_fun h0 m))
    · rintro y ⟨m, rfl⟩
      exact (hdiff m).2

/-- An `R`-module `M` is **max-projective** if every homomorphism `M →ₗ[R] R ⧸ I` into the quotient
by a maximal ideal `I` of `R` lifts to a homomorphism `M →ₗ[R] R`. -/
def IsMaxProjective (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ (I : Ideal R), I.IsMaximal → ∀ f : M →ₗ[R] R ⧸ I, ∃ g : M →ₗ[R] R, I.mkQ ∘ₗ g = f

theorem isMaxProjective_def (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] :
    IsMaxProjective R M ↔
      ∀ (I : Ideal R), I.IsMaximal → ∀ f : M →ₗ[R] R ⧸ I, ∃ g : M →ₗ[R] R, I.mkQ ∘ₗ g = f :=
  by rfl

/-- Right-`R`-module characterization of max-projectivity: `M` is right max-projective iff every
homomorphism `M →ₗ[Rᵐᵒᵖ] R ⧸ P` into the quotient by a maximal right ideal `P` of `R` lifts to
`M →ₗ[Rᵐᵒᵖ] R`. -/
theorem isMaxProjective_op_iff {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    IsMaxProjective Rᵐᵒᵖ M ↔
      ∀ (P : Submodule Rᵐᵒᵖ R), IsCoatom P →
        ∀ f : M →ₗ[Rᵐᵒᵖ] R ⧸ P, ∃ g : M →ₗ[Rᵐᵒᵖ] R, P.mkQ ∘ₗ g = f := by
  let φ := opLinearEquiv R
  let oiso := Submodule.orderIsoMapComap φ
  constructor
  · intro h P hP f
    let I : Ideal Rᵐᵒᵖ := oiso P
    have hI : I.IsMaximal := Ideal.isMaximal_def.mpr ((OrderIso.isCoatom_iff oiso P).mpr hP)
    let toQ : (R ⧸ P) →ₗ[Rᵐᵒᵖ] (Rᵐᵒᵖ ⧸ I) :=
      Submodule.liftQ P (I.mkQ ∘ₗ φ.toLinearMap) fun r hr ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact ⟨r, hr, rfl⟩
    let invQ : (Rᵐᵒᵖ ⧸ I) →ₗ[Rᵐᵒᵖ] (R ⧸ P) :=
      Submodule.liftQ I (P.mkQ ∘ₗ φ.symm.toLinearMap) fun x hx ↦ by
        obtain ⟨r, hr, rfl⟩ := hx
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        simpa using hr
    obtain ⟨g₀, hg₀⟩ := h I hI (toQ ∘ₗ f)
    refine ⟨φ.symm.toLinearMap ∘ₗ g₀, LinearMap.ext fun m ↦ ?_⟩
    have h1 := congrArg invQ (LinearMap.congr_fun hg₀ m)
    have hleft : invQ ((I.mkQ ∘ₗ g₀) m) = P.mkQ (φ.symm (g₀ m)) := rfl
    have hright : invQ (toQ (f m)) = f m := by
      obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective P (f m)
      rw [← hr]
      change invQ (toQ (P.mkQ r)) = P.mkQ r
      simp [toQ, invQ]
    exact hleft.symm.trans (h1.trans hright)
  · intro h I hI f
    let P : Submodule Rᵐᵒᵖ R := oiso.symm I
    have hP : IsCoatom P :=
      (OrderIso.isCoatom_iff oiso.symm I).mpr (Ideal.isMaximal_def.mp hI)
    let invQ : (Rᵐᵒᵖ ⧸ I) →ₗ[Rᵐᵒᵖ] (R ⧸ P) :=
      Submodule.liftQ I (P.mkQ ∘ₗ φ.symm.toLinearMap) fun x hx ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        change φ (φ.symm x) ∈ (I : Submodule Rᵐᵒᵖ Rᵐᵒᵖ)
        simpa using hx
    let toQ : (R ⧸ P) →ₗ[Rᵐᵒᵖ] (Rᵐᵒᵖ ⧸ I) :=
      Submodule.liftQ P (I.mkQ ∘ₗ φ.toLinearMap) fun r hr ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact hr
    obtain ⟨g₀, hg₀⟩ := h P hP (invQ ∘ₗ f)
    refine ⟨φ.toLinearMap ∘ₗ g₀, LinearMap.ext fun m ↦ ?_⟩
    have h1 := congrArg toQ (LinearMap.congr_fun hg₀ m)
    have hleft : toQ ((P.mkQ ∘ₗ g₀) m) = I.mkQ (φ (g₀ m)) := rfl
    have hright : toQ (invQ (f m)) = f m := by
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective I (f m)
      rw [← hx]
      change toQ (invQ (I.mkQ x)) = I.mkQ x
      simp [toQ, invQ]
    exact hleft.symm.trans (h1.trans hright)

end StandingRingAndModuleClasses

end Papers.arxiv_2409_04059

/-! ### Compatibility Definitions (`IsLeftVRing`, `IsSemilocalRing`, `IsSemiartinian`) -/

section CompatDefs

namespace Ring

/-- A ring `R` is a **left $V$-ring** if every simple left `R`-module in `Type u` is injective. -/
class IsLeftVRing (R : Type u) [Ring R] : Prop where
  /-- Every simple left `R`-module in `Type u` is injective. -/
  injective_of_isSimpleModule :
    ∀ (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S], Module.Injective R S

end Ring

private structure RingEquivRestrict {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S)
    (M : Type u) : Type u where
  val : M

private instance {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S) (M : Type u) [AddCommGroup M] :
    AddCommGroup (RingEquivRestrict e M) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := congrArg RingEquivRestrict.mk (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := congrArg RingEquivRestrict.mk (zero_add x.val)
  add_zero x := congrArg RingEquivRestrict.mk (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg RingEquivRestrict.mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg RingEquivRestrict.mk (succ_nsmul x.val n)
  neg x := ⟨-x.val⟩
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := congrArg RingEquivRestrict.mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg RingEquivRestrict.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg RingEquivRestrict.mk (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := congrArg RingEquivRestrict.mk (neg_add_cancel x.val)
  add_comm x y := congrArg RingEquivRestrict.mk (add_comm x.val y.val)

private instance {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S) (M : Type u)
    [AddCommGroup M] [Module S M] : Module R (RingEquivRestrict e M) where
  smul r x := ⟨e r • x.val⟩
  one_smul x := by
    change (⟨e 1 • x.val⟩ : RingEquivRestrict e M) = x
    rw [map_one, one_smul]
  mul_smul r₁ r₂ x := by
    change (⟨e (r₁ * r₂) • x.val⟩ : RingEquivRestrict e M) = ⟨e r₁ • (e r₂ • x.val)⟩
    rw [map_mul, mul_smul]
  smul_zero r := congrArg RingEquivRestrict.mk (smul_zero _)
  smul_add r x y := congrArg RingEquivRestrict.mk (smul_add _ x.val y.val)
  add_smul r₁ r₂ x := by
    change (⟨e (r₁ + r₂) • x.val⟩ : RingEquivRestrict e M) = ⟨e r₁ • x.val + e r₂ • x.val⟩
    rw [map_add, add_smul]
  zero_smul x := by
    change (⟨e 0 • x.val⟩ : RingEquivRestrict e M) = ⟨0⟩
    rw [map_zero, zero_smul]

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- Transport `Ring.IsLeftVRing` along a ring equivalence. -/
theorem RingEquiv.isLeftVRing {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S)
    (hR : Ring.IsLeftVRing R) : Ring.IsLeftVRing S := by
  refine ⟨fun M _ _ hM ↦ ?_⟩
  let φ : RingEquivRestrict e M ≃ₛₗ[RingHomClass.toRingHom e] M :=
    { toFun := RingEquivRestrict.val
      invFun := RingEquivRestrict.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hnt : Nontrivial (RingEquivRestrict e M) := by
    have := hM.nontrivial
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    exact ⟨⟨⟨m⟩, ⟨0⟩, fun h ↦ hm (congrArg RingEquivRestrict.val h)⟩⟩
  have hsimple : IsSimpleModule R (RingEquivRestrict e M) := by
    refine (isSimpleModule_iff R (RingEquivRestrict e M)).mpr ⟨fun N ↦ ?_⟩
    let N' : Submodule S M :=
      { carrier := {x : M | (⟨x⟩ : RingEquivRestrict e M) ∈ N}
        zero_mem' := N.zero_mem
        add_mem' := fun hx hy ↦ N.add_mem hx hy
        smul_mem' := fun s x hx ↦ by
          have h := N.smul_mem (e.symm s) hx
          change (⟨e (e.symm s) • x⟩ : RingEquivRestrict e M) ∈ N at h
          rwa [e.apply_symm_apply] at h }
    rcases IsSimpleOrder.eq_bot_or_eq_top N' with hbot | htop
    · left
      exact eq_bot_iff.mpr fun x hx ↦ by
        have hx' : x.val ∈ N' := hx
        rw [hbot] at hx'
        exact (Submodule.mem_bot R).mpr (congrArg RingEquivRestrict.mk hx')
    · right
      exact eq_top_iff.mpr fun x _ ↦ by
        have hx' : x.val ∈ N' := htop ▸ Submodule.mem_top
        exact hx'
  have : Module.Injective R (RingEquivRestrict e M) :=
    hR.injective_of_isSimpleModule (RingEquivRestrict e M)
  exact Module.Injective.of_ringEquiv e φ

/-- A ring `R` is **semilocal** if `R ⧸ Ring.jacobson R` is semisimple. -/
class IsSemilocalRing (R : Type u) [Ring R] : Prop where
  /-- The quotient by the Jacobson radical is a semisimple ring. -/
  isSemisimpleRing_quotient_jacobson : IsSemisimpleRing (R ⧸ Ring.jacobson R)

attribute [instance] IsSemilocalRing.isSemisimpleRing_quotient_jacobson

instance IsSemilocalRing.mulOpposite {R : Type u} [Ring R] [IsSemilocalRing R] :
    IsSemilocalRing Rᵐᵒᵖ :=
  ⟨(TauCeti.Ring.isSemisimpleRing_quotient_jacobson_mulOpposite_iff R).mpr inferInstance⟩

instance IsSemilocalRing.of_isLocalRing {R : Type u} [Ring R] [IsLocalRing R] :
    IsSemilocalRing R :=
  ⟨inferInstance⟩

namespace Module

/-- A module `M` over `R` is **semiartinian** if every nonzero quotient of `M` has nonzero socle. -/
class IsSemiartinian (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] :
    Prop where
  /-- Every proper submodule `N ≠ ⊤` gives a quotient with nonzero socle. -/
  socle_quotient_ne_bot : ∀ (N : Submodule R M), N ≠ ⊤ → TauCeti.socle R (M ⧸ N) ≠ ⊥

theorem isSemiartinian_iff {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M] :
    IsSemiartinian R M ↔ ∀ N : Submodule R M, N ≠ ⊤ → TauCeti.socle R (M ⧸ N) ≠ ⊥ :=
  ⟨fun h ↦ h.socle_quotient_ne_bot, fun h ↦ ⟨h⟩⟩

private lemma socle_ne_bot_of_linearEquiv {R : Type u} {M₁ M₂ : Type*} [Ring R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) (h : TauCeti.socle R M₁ ≠ ⊥) : TauCeti.socle R M₂ ≠ ⊥ := by
  intro hbot
  apply h
  refine eq_bot_iff.mpr (TauCeti.socle_le fun S hS ↦ ?_)
  have hS' : IsSimpleModule R (S.map e.toLinearMap) :=
    IsSimpleModule.congr (S.equivMapOfInjective e.toLinearMap e.injective).symm
  have hle : S.map e.toLinearMap ≤ ⊥ := hbot ▸ TauCeti.le_socle hS'
  intro x hx
  have hx0 : e x = 0 := (Submodule.mem_bot R).mp (hle ⟨x, hx, rfl⟩)
  exact (Submodule.mem_bot R).mpr (e.injective (hx0.trans (map_zero e).symm))

/-- A nontrivial semiartinian module has nonzero socle. -/
theorem IsSemiartinian.socle_ne_bot_of_nontrivial {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] [IsSemiartinian R M] [Nontrivial M] :
    TauCeti.socle R M ≠ ⊥ := by
  have hne : (⊥ : Submodule R M) ≠ ⊤ := bot_ne_top
  exact socle_ne_bot_of_linearEquiv (Submodule.quotEquivOfEqBot ⊥ rfl)
    (IsSemiartinian.socle_quotient_ne_bot ⊥ hne)

/-- Quotients of semiartinian modules are semiartinian. -/
instance IsSemiartinian.quotient {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    [IsSemiartinian R M] (K : Submodule R M) : IsSemiartinian R (M ⧸ K) := by
  refine ⟨fun N hN ↦ ?_⟩
  let L : Submodule R M := N.comap K.mkQ
  have hKL : K ≤ L := fun x hx ↦ by
    rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hx]
    exact N.zero_mem
  have hL_ne : L ≠ ⊤ := fun htop ↦ hN <| eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨x, rfl⟩ := K.mkQ_surjective y
    have hx : x ∈ L := htop ▸ Submodule.mem_top
    exact hx
  have hmap : L.map K.mkQ = N := Submodule.map_comap_eq_of_surjective K.mkQ_surjective N
  let e : (M ⧸ L) ≃ₗ[R] ((M ⧸ K) ⧸ N) :=
    (Submodule.quotientQuotientEquivQuotient K L hKL).symm.trans
      (Submodule.quotEquivOfEq _ N hmap)
  exact socle_ne_bot_of_linearEquiv e (IsSemiartinian.socle_quotient_ne_bot L hL_ne)

/-- Submodules of semiartinian modules are semiartinian. -/
instance IsSemiartinian.submodule {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    [IsSemiartinian R M] (N : Submodule R M) : IsSemiartinian R N := by
  refine ⟨fun K hK ↦ ?_⟩
  let K' : Submodule R M := K.map N.subtype
  have hK'le : K' ≤ N := Submodule.map_subtype_le N K
  have hK'lt : K' < N := lt_of_le_of_ne hK'le fun heq ↦ hK <| eq_top_iff.mpr fun x _ ↦ by
    have hx : (x : M) ∈ K' := by rw [heq]; exact x.2
    rcases hx with ⟨y, hy, hyx⟩
    exact Subtype.ext hyx ▸ hy
  have hK'inf : K' ⊓ N = K' := inf_eq_left.mpr hK'le
  have hchain : ∀ c ⊆ {L : Submodule R M | L ⊓ N = K'}, IsChain (· ≤ ·) c →
      ∀ y₀ ∈ c, ∃ ub ∈ {L : Submodule R M | L ⊓ N = K'}, ∀ z ∈ c, z ≤ ub := by
    intro c hc hdir y₀ hy₀
    refine ⟨sSup c, ?_, fun _ h ↦ le_sSup h⟩
    refine le_antisymm ?_ (le_inf (le_trans (le_of_eq (hc hy₀).symm)
      (le_trans inf_le_left (le_sSup hy₀))) hK'le)
    rintro x ⟨hxS, hxN⟩
    rcases (Submodule.mem_sSup_of_directed ⟨y₀, hy₀⟩ hdir.directedOn).mp hxS with ⟨T, hTc, hxT⟩
    have hT : T ⊓ N = K' := hc hTc
    exact hT ▸ ⟨hxT, hxN⟩
  obtain ⟨L, hKL, hLmax⟩ := zorn_le_nonempty₀ {L : Submodule R M | L ⊓ N = K'} hchain K' hK'inf
  have hLinf : L ⊓ N = K' := hLmax.prop
  have hL_ne : L ≠ ⊤ := fun htop ↦ hK'lt.ne <| by rw [← hLinf, htop, top_inf_eq]
  have hsoc : TauCeti.socle R (M ⧸ L) ≠ ⊥ := IsSemiartinian.socle_quotient_ne_bot L hL_ne
  have hex : ∃ U : Submodule R (M ⧸ L), IsSimpleModule R U := by
    by_contra hno
    push Not at hno
    exact hsoc (eq_bot_iff.mpr (TauCeti.socle_le fun U hU ↦ False.elim (hno U hU)))
  obtain ⟨U, hU⟩ := hex
  let U' : Submodule R M := U.comap L.mkQ
  have hLU' : L < U' := by
    refine lt_of_le_of_ne (fun x hx ↦ by
      rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr hx]
      exact U.zero_mem) fun heq ↦ ?_
    have : Nontrivial U := hU.nontrivial
    obtain ⟨⟨u, hu⟩, hne⟩ := exists_ne (0 : U)
    obtain ⟨m, rfl⟩ := L.mkQ_surjective u
    have hmL : m ∈ L := heq.symm ▸ hu
    exact hne (Subtype.ext ((Submodule.Quotient.mk_eq_zero L).mpr hmL))
  have hU'inf_ne : U' ⊓ N ≠ K' := fun heq ↦ hLU'.not_ge (hLmax.le_of_ge heq hLU'.le)
  have hK'le_U'inf : K' ≤ U' ⊓ N := le_inf (le_trans hKL hLU'.le) hK'le
  let φ : N →ₗ[R] (M ⧸ L) := L.mkQ ∘ₗ N.subtype
  have hker : LinearMap.ker φ = K := by
    ext ⟨x, hxN⟩
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, φ]
    constructor
    · intro hxL
      have hxK' : x ∈ K' := hLinf ▸ ⟨hxL, hxN⟩
      rcases hxK' with ⟨y, hyK, hyx⟩
      exact (show y = ⟨x, hxN⟩ from Subtype.ext hyx) ▸ hyK
    · intro hxK
      exact hKL ⟨⟨x, hxN⟩, hxK, rfl⟩
  let ψ : (N ⧸ K) →ₗ[R] (M ⧸ L) := Submodule.liftQ K φ hker.ge
  have hψ_inj : Function.Injective ψ :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' K φ hker.symm)
  let S : Submodule R (N ⧸ K) := U.comap ψ
  have hS_ne_bot : S ≠ ⊥ := by
    obtain ⟨x, ⟨hxU', hxN⟩, hxK'⟩ :=
      IsConcreteLE.exists_of_lt (lt_of_le_of_ne hK'le_U'inf hU'inf_ne.symm)
    intro hbot
    have hmem : K.mkQ ⟨x, hxN⟩ ∈ S := hxU'
    rw [hbot, Submodule.mem_bot] at hmem
    have hxK : (⟨x, hxN⟩ : N) ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hmem
    exact hxK' ⟨⟨x, hxN⟩, hxK, rfl⟩
  have hmap_eq : S.map ψ = U := by
    have hle : S.map ψ ≤ U := Submodule.map_comap_le ψ U
    have hne : S.map ψ ≠ ⊥ := fun hbot ↦ hS_ne_bot <| eq_bot_iff.mpr fun z hz ↦ by
      have hz0 : ψ z = 0 := (Submodule.mem_bot R).mp (hbot ▸ ⟨z, hz, rfl⟩)
      exact (Submodule.mem_bot R).mpr (hψ_inj (hz0.trans (map_zero ψ).symm))
    have hU_atom : IsAtom U := isSimpleModule_iff_isAtom.mp hU
    exact (hU_atom.le_iff.mp hle).resolve_left hne
  have hS_simple : IsSimpleModule R S :=
    IsSimpleModule.congr ((S.equivMapOfInjective ψ hψ_inj).trans (LinearEquiv.ofEq _ _ hmap_eq))
  exact fun hbot ↦ hS_ne_bot (le_bot_iff.mp (hbot ▸ TauCeti.le_socle hS_simple))

/-- Every Artinian module is semiartinian. -/
theorem IsSemiartinian.of_isArtinian {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module R M] [IsArtinian R M] : IsSemiartinian R M := by
  refine ⟨fun N hN ↦ ?_⟩
  have : IsArtinian R (M ⧸ N) := isArtinian_of_surjective M N.mkQ N.mkQ_surjective
  have : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hN
  have hne : ({S : Submodule R (M ⧸ N) | S ≠ ⊥}).Nonempty := ⟨⊤, top_ne_bot⟩
  obtain ⟨S, hS_ne, hS_min⟩ := WellFounded.has_min wellFounded_lt _ hne
  have hS_atom : IsAtom S := by
    refine ⟨hS_ne, fun T hTS ↦ ?_⟩
    by_contra hT
    exact hS_min T hT hTS
  have hS_simple : IsSimpleModule R S := isSimpleModule_iff_isAtom.mpr hS_atom
  exact fun hbot ↦ hS_atom.1 (le_bot_iff.mp (hbot ▸ TauCeti.le_socle hS_simple))

/-- Over a left semiartinian ring `R`, every left `R`-module in any universe `v` is
semiartinian. -/
theorem isSemiartinian_of_isSemiartinian_ring {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] [IsSemiartinian R R] : IsSemiartinian R M := by
  refine ⟨fun N hN ↦ ?_⟩
  have : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hN
  obtain ⟨x, hx⟩ := exists_ne (0 : M ⧸ N)
  let φ : R →ₗ[R] (M ⧸ N) := LinearMap.toSpanSingleton R (M ⧸ N) x
  let I : Ideal R := LinearMap.ker φ
  have hI_ne : I ≠ ⊤ := fun htop ↦ hx <| by
    have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
    simpa [I, φ] using h1
  have hsoc : TauCeti.socle R (R ⧸ I) ≠ ⊥ := IsSemiartinian.socle_quotient_ne_bot I hI_ne
  have hex : ∃ S : Submodule R (R ⧸ I), IsSimpleModule R S := by
    by_contra hno
    push Not at hno
    exact hsoc (eq_bot_iff.mpr (TauCeti.socle_le fun S hS ↦ False.elim (hno S hS)))
  obtain ⟨S, hS⟩ := hex
  let ψ : (R ⧸ I) →ₗ[R] (M ⧸ N) := Submodule.liftQ I φ le_rfl
  have hψ_inj : Function.Injective ψ :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' I φ rfl)
  have hS'_simple : IsSimpleModule R (S.map ψ) :=
    IsSimpleModule.congr (S.equivMapOfInjective ψ hψ_inj).symm
  have hS'_ne : S.map ψ ≠ ⊥ := (S.map ψ).nontrivial_iff_ne_bot.mp hS'_simple.nontrivial
  exact fun hbot ↦ hS'_ne (le_bot_iff.mp (hbot ▸ TauCeti.le_socle hS'_simple))

end Module

end CompatDefs
