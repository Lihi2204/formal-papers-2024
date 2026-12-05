module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Nola, Giacomo Lenzi, Brunella
   Gerla, "Tropicalization through the lens of {\L}ukasiewicz logic, with a topos theoretic
   perspective", arXiv:2409.08682 (v1), https://arxiv.org/abs/2409.08682. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Tropical.RumpSemifield
public import PaperLib.Algebra.MVAlgebra.DeltaEquivalence

/-!
# Categorical Equivalences Among Idempotent Semifields, Abelian $\ell$-Groups, and MV-Algebras

This module formalizes Section 2 of Di Nola, Lenzi, and Gerla (`arXiv:2409.08682v1`):
order-theoretic preliminaries for additively idempotent semirings and semifields, Rump's
equivalence between idempotent semifields and abelian $\ell$-groups, the unital refinement to
MV-algebras via strong units and Mundici's $\Gamma$-functor, and the composite equivalence with
perfect MV-algebras via Di Nola–Lettieri's $\Delta$-functor, with witnesses on `ℤ`,
`MVAlgebra.ChangChain`, `PUnit`, and `Bool`. All results are proved under standard Lean axioms.

## Source correspondence

- `main.tex:178-184`: `addIdempotentSemiring_add_idem`, `addIdempotentSemiring_le_iff_add_eq`,
  `addIdempotentSemiring_sup_eq_add`, `addIdempotentSemiring_zero_le`,
  `addIdempotentSemiring_hom_monotone`, `addIdempotentSemiring_hom_map_sup`,
  `idempotentSemifield_mul_inv_cancel`, `idempotentSemifield_inf_eq_inv_add_inv`,
  `idempotentSemifield_hom_map_inf`.
- `main.tex:187-190` (`\label{th:idemsemifields,thm:rump}`): `rumpSemifieldEquivAbelianLGroup`,
  `detropFunctor_obj_eq`, `rumpFunctor_obj_eq`, `detropFunctor_obj_val`, `detropRumpOrderAddIso`,
  `rumpDetropRingEquiv`, `rumpEquivalence_unitIso`, `rumpEquivalence_counitIso`.
- `main.tex:192-195` (`\label{thm:rumpmv}`): `idempotentSemifield_isStrongUnit_iff`,
  `idempotentSemifield_isStrongUnit_iff_detropGroup`, `unitalIdempotentSemifieldEquivMVAlgebra`,
  `unitalIdempotentSemifieldEquivMVAlgebra_eq_trans`.
- `main.tex:198-201` (`\label{thm:perf}`): `idempotentSemifieldEquivPerfectMV`,
  `rumpSemifield_lexInt_unit_equiv_delta`, `rumpSemifieldIntIsoChangChain`,
  `rumpSemifieldPUnitIsoBool`.

## Formalization notes

In `main.tex:192`, the informal strong-unit definition omits `1 ≤ u` and reverses the inequality
as `x^n ≤ u`. Under detropicalization to `Order.IsStrongOrderUnit`, the intended condition is
`1 ≤ u ∧ ∀ x ≠ 0, ∃ n, x ≤ u ^ n`, captured by `Tropical.IdempotentSemifield.IsStrongUnit`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2409_08682

open CategoryTheory Order
open Tropical (AddIdempotentSemiring IdempotentSemifield IdempotentSemifieldCat
  IdempotentSemifieldWithUnitCat RumpSemifield DetropGroup)
open MVAlgebra (Delta PerfectCat IsPerfect IsSimple ChangChain)

/-! ### Additively Idempotent Semirings and Semifields -/

section Preliminaries

/-- Addition in a `Tropical.AddIdempotentSemiring` is idempotent. -/
theorem addIdempotentSemiring_add_idem {S : Type*} [AddIdempotentSemiring S] (s : S) :
    s + s = s := AddIdempotentSemiring.add_idem s
/-- Partial order characterization `s ≤ t ↔ s + t = t` in `Tropical.AddIdempotentSemiring`. -/
theorem addIdempotentSemiring_le_iff_add_eq {S : Type*} [AddIdempotentSemiring S] {s t : S} :
    s ≤ t ↔ s + t = t := AddIdempotentSemiring.le_iff_add_eq_right
/-- Binary join in a `Tropical.AddIdempotentSemiring` coincides with addition. -/
theorem addIdempotentSemiring_sup_eq_add {S : Type*} [AddIdempotentSemiring S] (s t : S) :
    s ⊔ t = s + t := AddIdempotentSemiring.sup_eq_add s t
/-- Zero is the least element in any `Tropical.AddIdempotentSemiring`. -/
theorem addIdempotentSemiring_zero_le {S : Type*} [AddIdempotentSemiring S] (s : S) :
    (0 : S) ≤ s := AddIdempotentSemiring.zero_le s
/-- Every semiring homomorphism between additively idempotent semirings is monotone. -/
theorem addIdempotentSemiring_hom_monotone {S T : Type*} [AddIdempotentSemiring S]
    [AddIdempotentSemiring T] (f : S →+* T) : Monotone f := AddIdempotentSemiring.ringHom_mono f
/-- Every semiring homomorphism between additively idempotent semirings preserves binary joins. -/
theorem addIdempotentSemiring_hom_map_sup {S T : Type*} [AddIdempotentSemiring S]
    [AddIdempotentSemiring T] (f : S →+* T) (s t : S) : f (s ⊔ t) = f s ⊔ f t :=
  AddIdempotentSemiring.ringHom_map_sup f s t
/-- Every nonzero element in a `Tropical.IdempotentSemifield` has a multiplicative inverse. -/
theorem idempotentSemifield_mul_inv_cancel {F : Type*} [IdempotentSemifield F] {x : F}
    (hx : x ≠ 0) : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
/-- Binary meet of nonzero elements in a `Tropical.IdempotentSemifield` is `(x⁻¹ + y⁻¹)⁻¹`. -/
theorem idempotentSemifield_inf_eq_inv_add_inv {F : Type*} [IdempotentSemifield F] {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) : x ⊓ y = (x⁻¹ + y⁻¹)⁻¹ :=
  IdempotentSemifield.inf_eq_inv_add_inv hx hy
/-- Semiring homomorphisms between additively idempotent semifields preserve binary meets. -/
theorem idempotentSemifield_hom_map_inf {F K : Type*} [IdempotentSemifield F]
    [IdempotentSemifield K] (f : F →+* K) (x y : F) : f (x ⊓ y) = f x ⊓ f y :=
  IdempotentSemifield.ringHom_map_inf f x y

end Preliminaries

/-! ### Rump's Equivalence Between Idempotent Semifields and Abelian $\ell$-Groups -/

section RumpEquivalence

/-- **Rump's Categorical Equivalence**: the category of `max`-convention additively idempotent
semifields is equivalent to the category of abelian lattice-ordered groups. -/
noncomputable def rumpSemifieldEquivAbelianLGroup :
    IdempotentSemifieldCat.{u} ≌ AbelianLGroupCat.{u} := Tropical.rumpEquivalence
/-- Identification of `rumpSemifieldEquivAbelianLGroup` with `Tropical.rumpEquivalence`. -/
theorem rumpSemifieldEquivAbelianLGroup_def :
    rumpSemifieldEquivAbelianLGroup.{u} = Tropical.rumpEquivalence.{u} := rfl
/-- The forward functor of `rumpSemifieldEquivAbelianLGroup` is `Tropical.detropFunctor`. -/
theorem rumpSemifieldEquivAbelianLGroup_functor :
    rumpSemifieldEquivAbelianLGroup.{u}.functor = Tropical.detropFunctor.{u} := rfl
/-- The inverse functor of `rumpSemifieldEquivAbelianLGroup` is `Tropical.rumpFunctor`. -/
theorem rumpSemifieldEquivAbelianLGroup_inverse :
    rumpSemifieldEquivAbelianLGroup.{u}.inverse = Tropical.rumpFunctor.{u} := rfl
/-- `Tropical.detropFunctor` sends `F` to `Order.AbelianLGroupCat.of (Tropical.DetropGroup F)`. -/
theorem detropFunctor_obj_eq (F : IdempotentSemifieldCat.{u}) :
    Tropical.detropFunctor.obj F = AbelianLGroupCat.of (DetropGroup F) := rfl
/-- `Tropical.rumpFunctor` sends `G` to `Tropical.IdempotentSemifieldCat.of (RumpSemifield G)`. -/
theorem rumpFunctor_obj_eq (G : AbelianLGroupCat.{u}) :
    Tropical.rumpFunctor.obj G = IdempotentSemifieldCat.of (RumpSemifield G) := rfl

/-- Explicit bijection between `Tropical.DetropGroup F` and `{a : F // a ≠ 0}`. -/
def detropGroupEquivNonzero (F : Type*) [IdempotentSemifield F] :
    DetropGroup F ≃ {a : F // a ≠ 0} where
  toFun x := ⟨x.val, x.val_ne_zero⟩
  invFun a := DetropGroup.ofNonzero a.2
  left_inv := DetropGroup.ofNonzero_val
  right_inv a := Subtype.ext (DetropGroup.val_ofNonzero a.2)
/-- Forward evaluation of `detropGroupEquivNonzero`. -/
@[simp, grind =] theorem detropGroupEquivNonzero_apply {F : Type*} [IdempotentSemifield F]
    (x : DetropGroup F) : (detropGroupEquivNonzero F x : F) = x.val := rfl
/-- Inverse evaluation of `detropGroupEquivNonzero`. -/
@[simp, grind =] theorem detropGroupEquivNonzero_symm_apply {F : Type*} [IdempotentSemifield F]
    (a : {a : F // a ≠ 0}) : ((detropGroupEquivNonzero F).symm a).val = a.1 := rfl

/-- `Tropical.DetropGroup F` realizes `F \ {0}` with multiplication as `+`, `1` as `0`,
multiplicative inverse as `-`, and the semifield order as its $\ell$-group order. -/
theorem detropFunctor_obj_val (F : IdempotentSemifieldCat.{u})
    (x y : Tropical.detropFunctor.obj F) :
    (0 : Tropical.detropFunctor.obj F).val = (1 : F) ∧ (x + y).val = x.val * y.val ∧
    (-x).val = (x.val)⁻¹ ∧ (x ≤ y ↔ x.val ≤ y.val) ∧ (x ⊔ y).val = x.val + y.val :=
  ⟨DetropGroup.val_zero, DetropGroup.val_add x y, DetropGroup.val_neg x, DetropGroup.le_iff,
    DetropGroup.val_sup x y⟩

/-- Canonical order-preserving additive group isomorphism
`Tropical.DetropGroup (Tropical.RumpSemifield G) ≃+o G`. -/
abbrev detropRumpOrderAddIso (G : Type*) [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] :
    DetropGroup (RumpSemifield G) ≃+o G := Tropical.detropRumpOrderAddIso G
/-- Canonical ring isomorphism `Tropical.RumpSemifield (Tropical.DetropGroup F) ≃+* F`. -/
noncomputable abbrev rumpDetropRingEquiv (F : Type*) [IdempotentSemifield F] :
    RumpSemifield (DetropGroup F) ≃+* F := Tropical.rumpDetropRingEquiv F

/-- Explicit characterization of the unit isomorphism of `rumpSemifieldEquivAbelianLGroup`. -/
theorem rumpEquivalence_unitIso (F : IdempotentSemifieldCat.{u}) :
    (rumpSemifieldEquivAbelianLGroup.unitIso.app F).hom =
      IdempotentSemifieldCat.ofHom (rumpDetropRingEquiv F).symm.toRingHom ∧
    (rumpSemifieldEquivAbelianLGroup.unitIso.app F).inv =
      IdempotentSemifieldCat.ofHom (rumpDetropRingEquiv F).toRingHom := ⟨rfl, rfl⟩
/-- Explicit characterization of the counit isomorphism of `rumpSemifieldEquivAbelianLGroup`. -/
theorem rumpEquivalence_counitIso (G : AbelianLGroupCat.{u}) :
    (rumpSemifieldEquivAbelianLGroup.counitIso.app G).hom =
      AbelianLGroupCat.ofHom (detropRumpOrderAddIso G).toLatticeAddMonoidHom ∧
    (rumpSemifieldEquivAbelianLGroup.counitIso.app G).inv =
      AbelianLGroupCat.ofHom (detropRumpOrderAddIso G).symm.toLatticeAddMonoidHom := ⟨rfl, rfl⟩

end RumpEquivalence

/-! ### Strong Units and Unital Tropicalization Equivalence with MV-Algebras -/

section UnitalEquivalence

/-- Strong unit characterization in `F`: `1 ≤ u` and every `x ≠ 0` satisfies `x ≤ u ^ n`. -/
theorem idempotentSemifield_isStrongUnit_iff {F : Type*} [IdempotentSemifield F] {u : F} :
    IdempotentSemifield.IsStrongUnit u ↔ 1 ≤ u ∧ ∀ x : F, x ≠ 0 → ∃ n : ℕ, x ≤ u ^ n :=
  IdempotentSemifield.isStrongUnit_iff
/-- `u ≠ 0` is a strong unit of `F` iff it is a strong order unit in `DetropGroup F`. -/
theorem idempotentSemifield_isStrongUnit_iff_detropGroup {F : Type*} [IdempotentSemifield F]
    {u : F} (hu : u ≠ 0) :
    IdempotentSemifield.IsStrongUnit u ↔ IsStrongOrderUnit (DetropGroup.ofNonzero hu) :=
  IdempotentSemifield.isStrongUnit_iff_detropGroup hu

/-- Categorical equivalence between idempotent semifields with a strong unit and MV-algebras. -/
noncomputable def unitalIdempotentSemifieldEquivMVAlgebra :
    IdempotentSemifieldWithUnitCat.{u} ≌ MVAlgebra.Cat.{u} :=
  Tropical.idemSemifieldWithUnitCatEquivMVAlgebraCat
/-- Factorization of `unitalIdempotentSemifieldEquivMVAlgebra` through Rump and Mundici. -/
theorem unitalIdempotentSemifieldEquivMVAlgebra_eq_trans :
    unitalIdempotentSemifieldEquivMVAlgebra.{u} =
      Tropical.unitalRumpEquivalence.{u}.trans MVAlgebra.mundiciEquivalence.{u} := rfl
/-- The forward functor sends `(F, u)` to $\Gamma(\mathrm{DetropGroup}\, F, u)$. -/
theorem unitalIdempotentSemifieldEquivMVAlgebra_functor :
    unitalIdempotentSemifieldEquivMVAlgebra.{u}.functor =
      Tropical.unitalDetropFunctor.{u} ⋙ MVAlgebra.gammaFunctor.{u} := rfl
/-- The inverse functor applies Mundici's universal group functor followed by `unitalRumpFunctor`.
-/
theorem unitalIdempotentSemifieldEquivMVAlgebra_inverse :
    unitalIdempotentSemifieldEquivMVAlgebra.{u}.inverse =
      MVAlgebra.universalGroupFunctor.{u} ⋙ Tropical.unitalRumpFunctor.{u} := rfl
/-- Object action of `unitalIdempotentSemifieldEquivMVAlgebra.functor` on `(X, X.unit)`. -/
theorem unitalIdempotentSemifieldEquivMVAlgebra_functor_obj
    (X : IdempotentSemifieldWithUnitCat.{u}) :
    ((unitalIdempotentSemifieldEquivMVAlgebra.functor.obj X : MVAlgebra.Cat.{u}) : Type u) =
      UnitIntervalPseudoMV (DetropGroup X) (DetropGroup.ofNonzero X.isStrongUnit.ne_zero) := rfl
/-- Carrier and strong unit of `unitalIdempotentSemifieldEquivMVAlgebra.inverse.obj A`. -/
theorem unitalIdempotentSemifieldEquivMVAlgebra_inverse_obj (A : MVAlgebra.Cat.{u}) :
    ((unitalIdempotentSemifieldEquivMVAlgebra.inverse.obj A :
        IdempotentSemifieldWithUnitCat.{u}) : Type u) =
      RumpSemifield (MVAlgebra.mvUniversalGroup A) ∧
    (unitalIdempotentSemifieldEquivMVAlgebra.inverse.obj A).unit =
      RumpSemifield.of (MVAlgebra.mvUniversalUnit A) := ⟨rfl, rfl⟩

end UnitalEquivalence

/-! ### Equivalence Between Idempotent Semifields and Perfect MV-Algebras -/

section PerfectEquivalence

/-- Categorical equivalence between `max`-convention additively idempotent semifields and
perfect MV-algebras, composing Rump's equivalence with Di Nola–Lettieri's $\Delta$-equivalence. -/
noncomputable def idempotentSemifieldEquivPerfectMV :
    IdempotentSemifieldCat.{u} ≌ PerfectCat.{u} :=
  Tropical.rumpEquivalence.trans MVAlgebra.abelianLGroupEquivPerfectCat
/-- Explicit forward functor equality for `idempotentSemifieldEquivPerfectMV`. -/
theorem idempotentSemifieldEquivPerfectMV_functor :
    idempotentSemifieldEquivPerfectMV.{u}.functor =
      Tropical.detropFunctor.{u} ⋙ MVAlgebra.deltaFunctor.{u} := rfl
/-- Explicit inverse functor equality for `idempotentSemifieldEquivPerfectMV`. -/
theorem idempotentSemifieldEquivPerfectMV_inverse :
    idempotentSemifieldEquivPerfectMV.{u}.inverse =
      MVAlgebra.deltaInvFunctor.{u} ⋙ Tropical.rumpFunctor.{u} := rfl
/-- Object action of `idempotentSemifieldEquivPerfectMV.functor` on `F`. -/
theorem idempotentSemifieldEquivPerfectMV_functor_obj (F : IdempotentSemifieldCat.{u}) :
    idempotentSemifieldEquivPerfectMV.functor.obj F =
      PerfectCat.of (Delta (DetropGroup F)) Delta.isPerfect := rfl
/-- Object action of `idempotentSemifieldEquivPerfectMV.inverse` on `P`. -/
theorem idempotentSemifieldEquivPerfectMV_inverse_obj (P : PerfectCat.{u}) :
    idempotentSemifieldEquivPerfectMV.inverse.obj P =
      IdempotentSemifieldCat.of (RumpSemifield (MVAlgebra.deltaInvCarrier P P.isPerfect)) := rfl

/-- Explicit characterization of the unit isomorphism of `idempotentSemifieldEquivPerfectMV`. -/
theorem idempotentSemifieldEquivPerfectMV_unitIso (F : IdempotentSemifieldCat.{u}) :
    (idempotentSemifieldEquivPerfectMV.unitIso.app F).hom =
      IdempotentSemifieldCat.ofHom ((RumpSemifield.map (MVAlgebra.deltaUnitOrderIso
          (Tropical.detropFunctor.obj F)).toLatticeAddMonoidHom).comp
          (rumpDetropRingEquiv F).symm.toRingHom) ∧
    (idempotentSemifieldEquivPerfectMV.unitIso.app F).inv =
      IdempotentSemifieldCat.ofHom ((rumpDetropRingEquiv F).toRingHom.comp
        (RumpSemifield.map (MVAlgebra.deltaUnitOrderIso
          (Tropical.detropFunctor.obj F)).symm.toLatticeAddMonoidHom)) := by
  constructor <;> · apply IdempotentSemifieldCat.ext; intro _; rfl

/-- Explicit characterization of the counit isomorphism of `idempotentSemifieldEquivPerfectMV`. -/
theorem idempotentSemifieldEquivPerfectMV_counitIso (P : PerfectCat.{u}) :
    (idempotentSemifieldEquivPerfectMV.counitIso.app P).hom =
      PerfectCat.ofHom (P.isPerfect.deltaEquiv.toMVHom.comp (Delta.map
        (detropRumpOrderAddIso (MVAlgebra.deltaInvCarrier P P.isPerfect)).toLatticeAddMonoidHom))
      ∧
    (idempotentSemifieldEquivPerfectMV.counitIso.app P).inv =
      PerfectCat.ofHom ((Delta.map (detropRumpOrderAddIso
        (MVAlgebra.deltaInvCarrier P P.isPerfect)).symm.toLatticeAddMonoidHom).comp
        P.isPerfect.deltaEquiv.symm.toMVHom) := by
  constructor <;> · apply PerfectCat.ext; intro _; rfl

local instance instIsOrderedAddMonoidLexLatticeProdBridge {H K : Type*}
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
    [AddCommGroup K] [Lattice K] [IsOrderedAddMonoid K] :
    IsOrderedAddMonoid (LexLatticeProd H K) :=
  { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }

/-- In `Tropical.RumpSemifield (LexLatticeProd ℤ G)`, the element `of ⟨1, 0⟩` is a strong unit. -/
theorem isStrongUnit_of_one_zero_lexInt (G : Type u) [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] :
    IdempotentSemifield.IsStrongUnit (RumpSemifield.of (⟨1, 0⟩ : LexLatticeProd ℤ G)) :=
  (IdempotentSemifield.isStrongUnit_iff_detropGroup (RumpSemifield.of_ne_zero _)).mpr
    ((Tropical.detropRumpOrderAddIso_symm_apply _).subst
      ((LexLatticeProd.isStrongOrderUnit_mk_of_pos isStrongOrderUnit_one_int
        zero_lt_one (0 : G)).map_surjective
        (detropRumpOrderAddIso (LexLatticeProd ℤ G)).symm.toLatticeAddMonoidHom
        (detropRumpOrderAddIso (LexLatticeProd ℤ G)).symm.surjective))

/-- Bridge between the unital and non-unital equivalences: equipping
`Tropical.RumpSemifield (LexLatticeProd ℤ G)` with strong unit `of ⟨1, 0⟩` maps under
`unitalIdempotentSemifieldEquivMVAlgebra` to an MV-algebra isomorphic to `MVAlgebra.Delta G`. -/
noncomputable def rumpSemifield_lexInt_unit_equiv_delta (G : Type u)
    [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] :
    MVEquiv (unitalIdempotentSemifieldEquivMVAlgebra.functor.obj
        (IdempotentSemifieldWithUnitCat.of (RumpSemifield (LexLatticeProd ℤ G))
          (RumpSemifield.of (⟨1, 0⟩ : LexLatticeProd ℤ G)) (isStrongUnit_of_one_zero_lexInt G)))
      (Delta G) :=
  let hu₀ := isStrongUnit_of_one_zero_lexInt G
  let _ : Fact (0 ≤ DetropGroup.ofNonzero hu₀.ne_zero) := ⟨hu₀.one_le⟩
  let e := detropRumpOrderAddIso (LexLatticeProd ℤ G)
  let φ := MVAlgebra.unitIntervalToMVHom
    (⟨e.toLatticeAddMonoidHom, Tropical.detropRumpOrderAddIso_ofNonzero _⟩ :
      UnitalLatticeAddMonoidHom (DetropGroup (RumpSemifield (LexLatticeProd ℤ G)))
        (LexLatticeProd ℤ G) (DetropGroup.ofNonzero hu₀.ne_zero) ⟨1, 0⟩)
  let ψ := MVAlgebra.unitIntervalToMVHom
    (⟨e.symm.toLatticeAddMonoidHom, rfl⟩ : UnitalLatticeAddMonoidHom (LexLatticeProd ℤ G)
      (DetropGroup (RumpSemifield (LexLatticeProd ℤ G))) ⟨1, 0⟩
      (DetropGroup.ofNonzero hu₀.ne_zero))
  MVEquiv.trans
    { toFun := φ, invFun := ψ,
      left_inv := fun _ ↦ UnitIntervalPseudoMV.ext (e.symm_apply_apply _),
      right_inv := fun _ ↦ UnitIntervalPseudoMV.ext (e.apply_symm_apply _),
      map_mvZero' := φ.map_mvZero, map_mvNeg' := φ.map_mvNeg, map_mvAdd' := φ.map_mvAdd }
    (Delta.equivUnitInterval G).symm

end PerfectEquivalence

/-! ### Concrete Witnesses: $\mathbb{Z}$ / Chang's MV-Chain and $PUnit$ / $\mathrm{Bool}$ -/

section ConcreteWitnesses

/-- Chang's MV-chain `MVAlgebra.ChangChain` is a perfect MV-algebra. -/
theorem isPerfect_changChain : IsPerfect ChangChain := by
  let e := Delta.changChainEquiv
  have hrad : ∀ z ∈ MVAlgebra.radical (Delta ℤ), e z ∈ MVAlgebra.radical ChangChain :=
    fun z hz ↦ by
      rw [MVAlgebra.mem_radical_iff_isInfinitesimal,
        MVAlgebra.isInfinitesimal_iff_forall_mvNSMul_le_mvNeg] at hz ⊢
      intro n; have hle := e.toMVHom.map_mvLe (hz n)
      rwa [e.toMVHom.map_mvNSMul, e.toMVHom.map_mvNeg] at hle
  refine ⟨ChangChain.instNontrivial, fun x ↦ ?_⟩
  rcases Delta.isPerfect_int.mem_radical_or_mvNeg (e.symm x) with hz | hnz
  · exact Or.inl (by simpa using hrad _ hz)
  · exact Or.inr (by simpa using hrad _ hnz)

/-- Witness in `Order.AbelianLGroupCat`: `Tropical.detropFunctor.obj (of (RumpSemifield ℤ))` is
isomorphic to `Order.AbelianLGroupCat.of ℤ`. -/
noncomputable def detropRumpSemifieldIntIsoInt :
    Tropical.detropFunctor.obj (IdempotentSemifieldCat.of (RumpSemifield ℤ)) ≅
      AbelianLGroupCat.of ℤ where
  hom := AbelianLGroupCat.ofHom (detropRumpOrderAddIso ℤ).toLatticeAddMonoidHom
  inv := AbelianLGroupCat.ofHom (detropRumpOrderAddIso ℤ).symm.toLatticeAddMonoidHom
  hom_inv_id := AbelianLGroupCat.ext (detropRumpOrderAddIso ℤ).symm_apply_apply
  inv_hom_id := AbelianLGroupCat.ext (detropRumpOrderAddIso ℤ).apply_symm_apply

/-- Explicit MV-algebra isomorphism identifying the `idempotentSemifieldEquivPerfectMV` image of
`Tropical.RumpSemifield ℤ` with `MVAlgebra.Delta ℤ`. -/
noncomputable def rumpSemifieldIntEquivDeltaInt :
    MVEquiv (idempotentSemifieldEquivPerfectMV.functor.obj
        (IdempotentSemifieldCat.of (RumpSemifield ℤ)))
      (Delta ℤ) where
  toFun := Delta.map (detropRumpOrderAddIso ℤ).toLatticeAddMonoidHom
  invFun := Delta.map (detropRumpOrderAddIso ℤ).symm.toLatticeAddMonoidHom
  left_inv x := Delta.ext_coords rfl ((detropRumpOrderAddIso ℤ).symm_apply_apply x.snd)
  right_inv y := Delta.ext_coords rfl ((detropRumpOrderAddIso ℤ).apply_symm_apply y.snd)
  map_mvZero' := (Delta.map _).map_mvZero
  map_mvNeg' := (Delta.map _).map_mvNeg
  map_mvAdd' := (Delta.map _).map_mvAdd

/-- Explicit MV-algebra isomorphism connecting `Tropical.RumpSemifield ℤ` to Chang's MV-chain
`MVAlgebra.ChangChain`. -/
noncomputable def rumpSemifieldIntEquivChangChain :
    MVEquiv (idempotentSemifieldEquivPerfectMV.functor.obj
        (IdempotentSemifieldCat.of (RumpSemifield ℤ)))
      ChangChain := rumpSemifieldIntEquivDeltaInt.trans Delta.changChainEquiv

/-- Categorical isomorphism in `MVAlgebra.PerfectCat` between
`idempotentSemifieldEquivPerfectMV.functor.obj (of (RumpSemifield ℤ))` and
`MVAlgebra.ChangChain`. -/
noncomputable def rumpSemifieldIntIsoChangChain :
    idempotentSemifieldEquivPerfectMV.functor.obj (IdempotentSemifieldCat.of (RumpSemifield ℤ)) ≅
      PerfectCat.of ChangChain isPerfect_changChain where
  hom := PerfectCat.ofHom rumpSemifieldIntEquivChangChain.toMVHom
  inv := PerfectCat.ofHom rumpSemifieldIntEquivChangChain.symm.toMVHom
  hom_inv_id := PerfectCat.ext fun x ↦ rumpSemifieldIntEquivChangChain.symm_apply_apply x
  inv_hom_id := PerfectCat.ext fun y ↦ rumpSemifieldIntEquivChangChain.apply_symm_apply y

/-- Categorical isomorphism in `Tropical.IdempotentSemifieldCat` recovering
`Tropical.RumpSemifield ℤ` from `MVAlgebra.ChangChain` under the inverse functor. -/
noncomputable def changChainInverseIsoRumpSemifieldInt :
    idempotentSemifieldEquivPerfectMV.inverse.obj
        (PerfectCat.of ChangChain isPerfect_changChain) ≅
      IdempotentSemifieldCat.of (RumpSemifield ℤ) :=
  idempotentSemifieldEquivPerfectMV.inverse.mapIso rumpSemifieldIntIsoChangChain.symm ≪≫
    (idempotentSemifieldEquivPerfectMV.unitIso.app
      (IdempotentSemifieldCat.of (RumpSemifield ℤ))).symm

/-- Contrast witness on `ℤ`: `MVAlgebra.ChangChain` is non-simple (non-Archimedean), while in
`Tropical.RumpSemifield ℤ` the element `of 1` is a strong unit and `1 = of 0` is not. -/
theorem changChain_and_rumpSemifieldInt_witness :
    ¬ IsSimple ChangChain ∧ IdempotentSemifield.IsStrongUnit (RumpSemifield.of (1 : ℤ)) ∧
    ¬ IdempotentSemifield.IsStrongUnit (1 : RumpSemifield ℤ) :=
  ⟨ChangChain.not_isSimple, Tropical.isStrongUnit_of_one_int, Tropical.not_isStrongUnit_one_int⟩

/-- Witness on `Bool`: equipped with `MVAlgebra.ofBooleanAlgebra Bool`, `Bool` is perfect. -/
theorem isPerfect_bool : @IsPerfect Bool (MVAlgebra.ofBooleanAlgebra Bool) := by
  let _ : MVAlgebra Bool := MVAlgebra.ofBooleanAlgebra Bool
  refine ⟨inferInstance, ?_⟩
  rintro (_ | _)
  · exact Or.inl (MVAlgebra.radical Bool).mvZero_mem
  · exact Or.inr (by change (false : Bool) ∈ MVAlgebra.radical Bool
                     exact (MVAlgebra.radical Bool).mvZero_mem)

/-- Every element of `Tropical.RumpSemifield PUnit.{u + 1}` is either `0` or `1`, and `0 ≠ 1`. -/
theorem rumpSemifield_punit_dichotomy (x : RumpSemifield PUnit.{u + 1}) :
    (x = 0 ∨ x = 1) ∧ (0 : RumpSemifield PUnit.{u + 1}) ≠ 1 :=
  ⟨RumpSemifield.recZeroCoe (Or.inl rfl) (fun a ↦ Or.inr (congrArg RumpSemifield.coe
    (Multiplicative.toAdd.injective (Subsingleton.elim (Multiplicative.toAdd a) 0)))) x,
   zero_ne_one⟩

/-- Explicit MV-algebra isomorphism between
`idempotentSemifieldEquivPerfectMV.functor.obj (of (RumpSemifield PUnit.{u + 1}))` and
`MVAlgebra.Delta PUnit.{u + 1}`. -/
noncomputable def rumpSemifieldPUnitEquivDeltaPUnit :
    MVEquiv (idempotentSemifieldEquivPerfectMV.functor.obj
        (IdempotentSemifieldCat.of (RumpSemifield PUnit.{u + 1})))
      (Delta PUnit.{u + 1}) where
  toFun := Delta.map (detropRumpOrderAddIso PUnit.{u + 1}).toLatticeAddMonoidHom
  invFun := Delta.map (detropRumpOrderAddIso PUnit.{u + 1}).symm.toLatticeAddMonoidHom
  left_inv _ := Delta.ext_coords rfl
    ((detropRumpOrderAddIso PUnit.{u + 1}).injective (Subsingleton.elim _ _))
  right_inv _ := Delta.ext_coords rfl (Subsingleton.elim _ _)
  map_mvZero' := (Delta.map _).map_mvZero
  map_mvNeg' := (Delta.map _).map_mvNeg
  map_mvAdd' := (Delta.map _).map_mvAdd

/-- Explicit MV-algebra isomorphism identifying the `idempotentSemifieldEquivPerfectMV` image of
`Tropical.RumpSemifield PUnit.{u + 1}` with `Bool`. -/
noncomputable def rumpSemifieldPUnitEquivBool :
    @MVEquiv (idempotentSemifieldEquivPerfectMV.functor.obj
        (IdempotentSemifieldCat.of (RumpSemifield PUnit.{u + 1})))
      Bool _ (MVAlgebra.ofBooleanAlgebra Bool) :=
  let _ : MVAlgebra Bool := MVAlgebra.ofBooleanAlgebra Bool
  rumpSemifieldPUnitEquivDeltaPUnit.trans Delta.punitEquivBool

/-- Categorical isomorphism in `MVAlgebra.PerfectCat.{0}` between
`idempotentSemifieldEquivPerfectMV.functor.obj (of (RumpSemifield PUnit.{1}))` and `Bool`. -/
noncomputable def rumpSemifieldPUnitIsoBool :
    idempotentSemifieldEquivPerfectMV.functor.obj
        (IdempotentSemifieldCat.of (RumpSemifield PUnit.{1})) ≅
      @PerfectCat.of Bool (MVAlgebra.ofBooleanAlgebra Bool) isPerfect_bool :=
  let _ : MVAlgebra Bool := MVAlgebra.ofBooleanAlgebra Bool
  let PBool := @PerfectCat.of Bool (MVAlgebra.ofBooleanAlgebra Bool) isPerfect_bool
  { hom := PerfectCat.ofHom (Y := PBool) rumpSemifieldPUnitEquivBool.toMVHom
    inv := PerfectCat.ofHom (X := PBool) rumpSemifieldPUnitEquivBool.symm.toMVHom
    hom_inv_id := PerfectCat.ext fun x ↦ rumpSemifieldPUnitEquivBool.symm_apply_apply x
    inv_hom_id := PerfectCat.ext fun y ↦ rumpSemifieldPUnitEquivBool.apply_symm_apply y }

/-- Categorical isomorphism in `Tropical.IdempotentSemifieldCat.{0}` recovering
`Tropical.RumpSemifield PUnit.{1}` from the two-element perfect MV-algebra `Bool`. -/
noncomputable def boolInverseIsoRumpSemifieldPUnit :
    idempotentSemifieldEquivPerfectMV.inverse.obj
        (@PerfectCat.of Bool (MVAlgebra.ofBooleanAlgebra Bool) isPerfect_bool) ≅
      IdempotentSemifieldCat.of (RumpSemifield PUnit.{1}) :=
  idempotentSemifieldEquivPerfectMV.inverse.mapIso rumpSemifieldPUnitIsoBool.symm ≪≫
    (idempotentSemifieldEquivPerfectMV.unitIso.app
      (IdempotentSemifieldCat.of (RumpSemifield PUnit.{1}))).symm

end ConcreteWitnesses

end Papers.arxiv_2409_08682
