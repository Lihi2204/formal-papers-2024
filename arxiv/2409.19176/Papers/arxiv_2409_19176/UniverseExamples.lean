module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. B. Aberlé, David I. Spivak, "Polynomial
   Universes in Homotopy Type Theory", arXiv:2409.19176, https://arxiv.org/abs/2409.19176, DOI:
   https://doi.org/10.46298/entics.16885. Original paper copyright © C. Aberlé, D. Spivak (2025),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Finite.Perm
public import Papers.arxiv_2409_19176.CompositeMonad
public import Papers.arxiv_2409_19176.JumpStructure
public import Papers.arxiv_2409_19176.Rezk
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Representable Natural Models, Universe `Π`-Closure, and Composite Finite-Set Monads

This module constructs the canonical representable Awodey–Voevodsky presheaf `NaturalModel`
associated to any type family `B : A → Type u` over the category `Type u` together with concrete
witnesses for `CartPoly` and `RetractLens`, establishes closure of the ambient type universe
`setUniverse`, the proposition universe `propUniverse`, and the Bishop finite-set universe
`bishopFinUniverse` under dependent function (`Π`) types together with their resulting
self-distributive laws and composite polynomial monads, and proves that neither the
self-distributive law nor the composite monad multiplication on `bishopFinUniverse` is Cartesian,
all formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_19176.typeFamilyNaturalModel`,
  `Papers.arxiv_2409_19176.isRepresentable_typeFamilyNaturalModel`,
  `Papers.arxiv_2409_19176.boolFinNaturalModel`,
  `Papers.arxiv_2409_19176.isRepresentable_boolFinNaturalModel`: the Yoneda-represented presheaf
  natural model on `Type u` associated to any family `B : A → Type u`, proof of its context
  extension representability via presheaf pullbacks, and a non-degenerate `Bool`-indexed instance.
* `Papers.arxiv_2409_19176.bishopFinSigmaCartHom`,
  `Papers.arxiv_2409_19176.compUnitLeftRetract`: concrete morphisms in `CartPoly` and
  `\mathbf{Poly}_R` (`RetractLens`).
* `Papers.arxiv_2409_19176.setUniverseUnit`, `Papers.arxiv_2409_19176.setUniverseSigma`,
  `Papers.arxiv_2409_19176.setUniversePolyMonad`, `Papers.arxiv_2409_19176.setUniversePi`,
  `Papers.arxiv_2409_19176.setUniverseDistrLaw`,
  `Papers.arxiv_2409_19176.setUniverseDoublePolyMonad`: closure of `setUniverse` under `⊤`, `Σ`,
  and `Π` types, its self-distributive law, and its induced composite polynomial monad.
* `Papers.arxiv_2409_19176.propPi`, `Papers.arxiv_2409_19176.isCartesian_propPi`,
  `Papers.arxiv_2409_19176.propUniverseDistrLaw`,
  `Papers.arxiv_2409_19176.propUniverseDoublePolyMonad`: closure of `propUniverse` under
  universal quantification (`Π`-types), its self-distributive law, and its composite monad.
* `Papers.arxiv_2409_19176.bishopFinPi`, `Papers.arxiv_2409_19176.isCartesian_bishopFinPi`,
  `Papers.arxiv_2409_19176.bishopFinDistrLaw`,
  `Papers.arxiv_2409_19176.exists_cartesian_jumpStructure_bishopFin`,
  `Papers.arxiv_2409_19176.bishopFinDoublePolyMonad`,
  `Papers.arxiv_2409_19176.not_isCartesian_putativeDistrLaw_bishopFin`,
  `Papers.arxiv_2409_19176.not_isCartesian_bishopFinDoubleMul`: closure of Bishop finite sets
  under `Π`-types, the self-distributive law and Cartesian jump structure on `bishopFinUniverse`,
  the induced polynomial monad on `bishopFinUniverse ◃ bishopFinUniverse`, and proofs that neither
  the distributive law nor the composite monad multiplication is Cartesian.

## Source correspondence

* Section 2.1 (`main.tex`, lines 260–293) of `arXiv:2409.19176`: representable presheaf natural
  models (`typeFamilyNaturalModel`, `isRepresentable_typeFamilyNaturalModel`).
* Section 5.1 (`main.tex`, lines 966–975) of `arXiv:2409.19176`: `Π`-closure and self-distributive
  laws on `setUniverse` and `propUniverse`.
* Section 5.2, Example 5.1 (`main.tex`, lines 994–1001) of `arXiv:2409.19176`: `bishopFinPi`,
  `bishopFinDistrLaw`, `bishopFinDoublePolyMonad`, and non-Cartesianness of
  `bishopFinUniverse ◃ bishopFinUniverse`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_19176

open CategoryTheory CategoryTheory.Limits ConcreteCategory Opposite

/-! ### Canonical Representable Presheaf Natural Models over `Type u` -/

/-- The canonical presheaf `NaturalModel` over `Type u` associated to a display family
`B : A → Type u`, with type presheaf `yoneda.obj A`, term presheaf `yoneda.obj (Σ a : A, B a)`,
and typing transformation `yoneda.map (TypeCat.ofHom Sigma.fst)`. -/
def typeFamilyNaturalModel.{u} {A : Type u} (B : A → Type u) :
    NaturalModel.{u, u, u + 1} (Type u) where
  ty := yoneda.obj A
  tm := yoneda.obj (Σ a : A, B a)
  tp := yoneda.map (TypeCat.ofHom (Sigma.fst : (Σ a : A, B a) → A))

/-- Type presheaf of `typeFamilyNaturalModel B`. -/
@[simp, grind =]
theorem typeFamilyNaturalModel_ty.{u} {A : Type u} (B : A → Type u) :
    (typeFamilyNaturalModel B).ty = yoneda.obj A := rfl

/-- Term presheaf of `typeFamilyNaturalModel B`. -/
@[simp, grind =]
theorem typeFamilyNaturalModel_tm.{u} {A : Type u} (B : A → Type u) :
    (typeFamilyNaturalModel B).tm = yoneda.obj (Σ a : A, B a) := rfl

/-- Typing natural transformation of `typeFamilyNaturalModel B`. -/
@[simp, grind =]
theorem typeFamilyNaturalModel_tp.{u} {A : Type u} (B : A → Type u) :
    (typeFamilyNaturalModel B).tp =
      yoneda.map (TypeCat.ofHom (Sigma.fst : (Σ a : A, B a) → A)) := rfl

/-- Every type-family natural model `typeFamilyNaturalModel B` over `Type u` is representable:
for any context `Γ : Type u` and type `α : yoneda.obj Γ ⟶ yoneda.obj A`, the dependent sum
`ext := Σ γ : Γ, B (yonedaEquiv α γ)` with projection `Sigma.fst : ext → Γ` forms a pullback
square in `Type u`, which the Yoneda embedding carries to a presheaf pullback square classifying
context extension. -/
theorem isRepresentable_typeFamilyNaturalModel.{u} {A : Type u} (B : A → Type u) :
    (typeFamilyNaturalModel B).IsRepresentable := by
  intro Γ α
  let a₀ : Γ ⟶ A := yonedaEquiv α
  have hα : α = yoneda.map a₀ := yonedaEquiv.injective (yonedaEquiv_yoneda_map a₀).symm
  let ext : Type u := Σ γ : Γ, B (a₀ γ)
  let disp : ext ⟶ Γ := TypeCat.ofHom Sigma.fst
  let vmap : ext ⟶ Σ a : A, B a := TypeCat.ofHom fun p ↦ ⟨a₀ p.1, p.2⟩
  let projB : (Σ a : A, B a) ⟶ A := TypeCat.ofHom Sigma.fst
  have hpb : IsPullback vmap disp projB a₀ := by
    rw [Types.isPullback_iff]
    refine ⟨rfl, ?_, ?_⟩
    · rintro ⟨γ₁, b₁⟩ ⟨γ₂, b₂⟩ ⟨h₁, h₂⟩
      dsimp [disp] at h₂
      subst h₂
      exact Sigma.ext rfl (Sigma.mk.inj h₁).2
    · rintro ⟨a, b⟩ γ h
      dsimp [projB] at h
      subst h
      exact ⟨⟨γ, b⟩, rfl, rfl⟩
  refine ⟨ext, disp, yoneda.map vmap, ?_⟩
  change IsPullback (yoneda.map vmap) (yoneda.map disp) (yoneda.map projB) α
  rw [hα]
  exact ⟨⟨by rw [← yoneda.map_comp, ← yoneda.map_comp, hpb.w]⟩,
    ⟨isLimitPullbackConeMapOfIsLimit yoneda hpb.w hpb.isLimit⟩⟩

/-- Concrete non-degenerate `Bool`-indexed display family over `Type` with fibers `Fin 2` and
`Fin 3`. -/
def boolFinFamily : Bool → Type
  | true => Fin 2
  | false => Fin 3

/-- Concrete presheaf `NaturalModel` over `Type` classifying `boolFinFamily`. -/
def boolFinNaturalModel : NaturalModel.{0, 0, 1} Type :=
  typeFamilyNaturalModel boolFinFamily

/-- `boolFinNaturalModel` is a representable presheaf natural model over `Type`. -/
theorem isRepresentable_boolFinNaturalModel : boolFinNaturalModel.IsRepresentable :=
  isRepresentable_typeFamilyNaturalModel boolFinFamily

/-! ### Concrete Morphisms in `CartPoly` and `\mathbf{Poly}_R` (`RetractLens`) -/

/-- The dependent-sum lens `bishopFinSigma` packaged as a morphism in the wide subcategory
`CartPoly.{1, 0, 0}` from `⟨bishopFinUniverse ◃ bishopFinUniverse⟩` to `⟨bishopFinUniverse⟩`. -/
def bishopFinSigmaCartHom :
    (⟨bishopFinUniverse ◃ bishopFinUniverse⟩ : CartPoly.{1, 0, 0}) ⟶ ⟨bishopFinUniverse⟩ :=
  ⟨bishopFinSigma, isCartesian_bishopFinSigma⟩

/-- Canonical non-identity retract lens `RetractLens p (unitPoly ◃ p)` in `\mathbf{Poly}_R`
embedding any polynomial functor `p` into `unitPoly ◃ p` via `compUnitLeftInv p` with left inverse
`compUnitLeft p`. -/
def compUnitLeftRetract.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) : RetractLens p (unitPoly ◃ p) where
  f := compUnitLeftInv p
  retract := compUnitLeft p
  retract_comp := LensHomotopy.ofEq (compUnitLeftInv_comp_compUnitLeft p).symm

/-- Concrete retract lens `RetractLens bishopFinUniverse (unitPoly ◃ bishopFinUniverse)` in
`\mathbf{Poly}_R`. -/
def bishopFinUnitLeftRetract : RetractLens bishopFinUniverse (unitPoly ◃ bishopFinUniverse) :=
  compUnitLeftRetract bishopFinUniverse

/-! ### Closure of `setUniverse` and `propUniverse` under `Π`-Types & Self-Distributive Laws -/

/-- Unit lens `unitPoly ⇆ setUniverse.{κ}` classifying `PUnit.{κ + 1}`. -/
def setUniverseUnit.{κ} : unitPoly ⇆ setUniverse.{κ} where
  onPos :=
    { obj _ := ⟨PUnit.{κ + 1}⟩
      map _ := Equiv.refl PUnit.{κ + 1}
      map_id _ := rfl
      map_comp _ _ := rfl }
  onDir _ _ := PUnit.unit
  onDir_natural _ _ := rfl

/-- Forward position of `setUniverseUnit.{κ}`. -/
@[simp, grind =]
theorem setUniverseUnit_onPos_obj.{κ} (a : UnitPos) :
    (setUniverseUnit.{κ}).onPos.obj a = ⟨PUnit.{κ + 1}⟩ := rfl

/-- Backward direction map of `setUniverseUnit.{κ}`. -/
@[simp, grind =]
theorem setUniverseUnit_onDir.{κ} (a : UnitPos) (x : PUnit.{κ + 1}) :
    (setUniverseUnit.{κ}).onDir a x = PUnit.unit := rfl

/-- `setUniverseUnit.{κ}` is a Cartesian lens. -/
theorem isCartesian_setUniverseUnit.{κ} : (setUniverseUnit.{κ}).IsCartesian :=
  fun _ ↦ ⟨fun ⟨⟩ ⟨⟩ _ ↦ rfl, fun ⟨⟩ ↦ ⟨PUnit.unit, rfl⟩⟩

/-- Dependent sum (`Σ`) lens `(setUniverse.{κ} ◃ setUniverse.{κ}) ⇆ setUniverse.{κ}` sending
`⟨A, B⟩` to `Σ a : A.code, (B a).code`. -/
def setUniverseSigma.{κ} : (setUniverse.{κ} ◃ setUniverse.{κ}) ⇆ setUniverse.{κ} where
  onPos :=
    { obj := fun (x : CompPos setUniverse.{κ} setUniverse.{κ}) ↦ ⟨Σ a : x.fst.code, (x.snd a).code⟩
      map := fun u ↦ (setUniverse.{κ} ◃ setUniverse.{κ}).fiberEquiv u
      map_id := fun x ↦ (setUniverse.{κ} ◃ setUniverse.{κ}).fiberEquiv_id x
      map_comp := fun u v ↦ (setUniverse.{κ} ◃ setUniverse.{κ}).fiberEquiv_comp u v }
  onDir _ bd := bd
  onDir_natural _ _ := rfl

/-- Forward position of `setUniverseSigma.{κ}`. -/
@[simp, grind =]
theorem setUniverseSigma_onPos_obj.{κ} (x : CompPos setUniverse.{κ} setUniverse.{κ}) :
    (setUniverseSigma.{κ}).onPos.obj x = ⟨Σ a : x.fst.code, (x.snd a).code⟩ := rfl

/-- Backward direction map of `setUniverseSigma.{κ}`. -/
@[simp, grind =]
theorem setUniverseSigma_onDir.{κ} (x : CompPos setUniverse.{κ} setUniverse.{κ})
    (bd : (setUniverse.{κ}).B.obj ((setUniverseSigma.{κ}).onPos.obj x)) :
    (setUniverseSigma.{κ}).onDir x bd = bd := rfl

/-- `setUniverseSigma.{κ}` is a Cartesian lens. -/
theorem isCartesian_setUniverseSigma.{κ} : (setUniverseSigma.{κ}).IsCartesian :=
  fun _ ↦ Function.bijective_id

/-- Unique polynomial monad structure on `setUniverse.{κ}` with unit `setUniverseUnit.{κ}` and
multiplication `setUniverseSigma.{κ}`. -/
@[implicit_reducible]
noncomputable def setUniversePolyMonad.{κ} :
    Unique (IsPolyMonad setUniverse.{κ} setUniverseUnit.{κ} setUniverseSigma.{κ}) :=
  isPolyMonad_of_isUnivalent isUnivalent_setUniverse
    setUniverseUnit isCartesian_setUniverseUnit
    setUniverseSigma isCartesian_setUniverseSigma

/-- Dependent function (`Π`) lens `(setUniverse.{κ} ⇈ setUniverse.{κ}) ⇆ setUniverse.{κ}` sending
`⟨A, B⟩` to `∀ a : A.code, (B a).code`. -/
def setUniversePi.{κ} : (setUniverse.{κ} ⇈ setUniverse.{κ}) ⇆ setUniverse.{κ} where
  onPos :=
    { obj := fun (x : CompPos setUniverse.{κ} setUniverse.{κ}) ↦ ⟨∀ a : x.fst.code, (x.snd a).code⟩
      map := fun u ↦ (setUniverse.{κ} ⇈ setUniverse.{κ}).fiberEquiv u
      map_id := fun x ↦ (setUniverse.{κ} ⇈ setUniverse.{κ}).fiberEquiv_id x
      map_comp := fun u v ↦ (setUniverse.{κ} ⇈ setUniverse.{κ}).fiberEquiv_comp u v }
  onDir _ f := f
  onDir_natural _ _ := rfl

/-- Forward position of `setUniversePi.{κ}`. -/
@[simp, grind =]
theorem setUniversePi_onPos_obj.{κ} (x : CompPos setUniverse.{κ} setUniverse.{κ}) :
    (setUniversePi.{κ}).onPos.obj x = ⟨∀ a : x.fst.code, (x.snd a).code⟩ := rfl

/-- Morphism action of `setUniversePi.{κ}` on base positions. -/
@[simp, grind =]
theorem setUniversePi_onPos_map.{κ} {x y : CompPos setUniverse.{κ} setUniverse.{κ}} (u : x ⟶ y) :
    (setUniversePi.{κ}).onPos.map u = (setUniverse.{κ} ⇈ setUniverse.{κ}).fiberEquiv u := rfl

/-- Backward direction map of `setUniversePi.{κ}`. -/
@[simp, grind =]
theorem setUniversePi_onDir.{κ} (x : CompPos setUniverse.{κ} setUniverse.{κ})
    (f : (setUniverse.{κ}).B.obj ((setUniversePi.{κ}).onPos.obj x)) :
    (setUniversePi.{κ}).onDir x f = f := rfl

/-- `setUniversePi.{κ}` is a Cartesian lens. -/
theorem isCartesian_setUniversePi.{κ} : (setUniversePi.{κ}).IsCartesian :=
  fun _ ↦ Function.bijective_id

/-- Self-distributive law of `(setUniverse.{κ}, setUniverseUnit.{κ}, setUniverseSigma.{κ})` over
itself induced by `setUniversePi.{κ}`. -/
noncomputable def setUniverseDistrLaw.{κ} :
    IsDistributiveLaw setUniverse.{κ} setUniverseUnit.{κ} setUniverseSigma.{κ}
      setUniverse.{κ} setUniverseUnit.{κ} setUniverseSigma.{κ}
      (putativeDistrLaw setUniverse.{κ} setUniversePi.{κ}) :=
  isDistributiveLaw_putativeDistrLaw isUnivalent_setUniverse
    setUniverseUnit isCartesian_setUniverseUnit
    setUniverseSigma isCartesian_setUniverseSigma
    setUniversePi isCartesian_setUniversePi

/-- Composite polynomial monad structure on `setUniverse.{κ} ◃ setUniverse.{κ}` induced by
`setUniverseDistrLaw.{κ}`. -/
noncomputable def setUniverseDoublePolyMonad.{κ} :
    IsPolyMonad (setUniverse.{κ} ◃ setUniverse.{κ})
      (distrCompMonadUnit setUniverseUnit.{κ} setUniverseUnit.{κ})
      (distrCompMonadMul setUniverseSigma.{κ} setUniverseSigma.{κ}
        (putativeDistrLaw setUniverse.{κ} setUniversePi.{κ})) :=
  distrCompPolyMonad setUniversePolyMonad.default setUniversePolyMonad.default setUniverseDistrLaw

/-- Fiber equivalence `PLift (∀ h : x.fst.code, (x.snd ⟨h⟩).code) ≃
(∀ a : PLift x.fst.code, PLift (x.snd a).code)` identifying proofs of a universally quantified
proposition with dependent functions between `PLift`ed fibers. -/
def propPiFiberEquiv (x : CompPos propUniverse propUniverse) :
    PLift (∀ h : x.fst.code, (x.snd ⟨h⟩).code) ≃
      (∀ a : PLift x.fst.code, PLift (x.snd a).code) where
  toFun z a := ⟨z.down a.down⟩
  invFun g := ⟨fun h ↦ (g ⟨h⟩).down⟩
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv := fun g ↦ funext fun ⟨_⟩ ↦ by cases g ⟨_⟩; rfl

/-- Dependent function (`Π` / universal quantification) lens
`(propUniverse ⇈ propUniverse) ⇆ propUniverse` sending `⟨⟨φ⟩, ψ⟩` to
`⟨∀ h : φ, (ψ ⟨h⟩).code⟩`. -/
def propPi : (propUniverse ⇈ propUniverse) ⇆ propUniverse where
  onPos :=
    { obj := fun (x : CompPos propUniverse propUniverse) ↦
        (⟨∀ h : x.fst.code, (x.snd ⟨h⟩).code⟩ : EquivFamilyCode (PLift : Prop → Type))
      map := fun {x y} u ↦
        (propPiFiberEquiv x).trans
          (((propUniverse ⇈ propUniverse).fiberEquiv u).trans (propPiFiberEquiv y).symm)
      map_id := fun _ ↦ Equiv.ext fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Equiv.ext fun _ ↦ Subsingleton.elim _ _ }
  onDir := fun (_ : CompPos propUniverse propUniverse) z a ↦ ⟨z.down a.down⟩
  onDir_natural _ _ := funext fun ⟨_⟩ ↦ rfl

/-- Forward position of `propPi`. -/
@[simp, grind =]
theorem propPi_onPos_obj (x : CompPos propUniverse propUniverse) :
    propPi.onPos.obj x = ⟨∀ h : x.fst.code, (x.snd ⟨h⟩).code⟩ := rfl

/-- Backward direction evaluation of `propPi`. -/
@[simp, grind =]
theorem propPi_onDir_apply (x : CompPos propUniverse propUniverse)
    (z : propUniverse.B.obj (propPi.onPos.obj x)) (a : PLift x.fst.code) :
    propPi.onDir x z a = ⟨z.down a.down⟩ := rfl

/-- `propPi` is a Cartesian lens. -/
theorem isCartesian_propPi : propPi.IsCartesian :=
  fun x ↦ (propPiFiberEquiv x).bijective

/-- Self-distributive law of `(propUniverse, propUnit, propSigma)` over itself induced by
`propPi`. -/
noncomputable def propUniverseDistrLaw :
    IsDistributiveLaw propUniverse propUnit propSigma propUniverse propUnit propSigma
      (putativeDistrLaw propUniverse propPi) :=
  isDistributiveLaw_putativeDistrLaw isUnivalent_propUniverse
    propUnit isCartesian_propUnit propSigma isCartesian_propSigma propPi isCartesian_propPi

/-- Composite polynomial monad structure on `propUniverse ◃ propUniverse` induced by
`propUniverseDistrLaw`. -/
noncomputable def propUniverseDoublePolyMonad :
    IsPolyMonad (propUniverse ◃ propUniverse)
      (distrCompMonadUnit propUnit propUnit)
      (distrCompMonadMul propSigma propSigma (putativeDistrLaw propUniverse propPi)) :=
  distrCompPolyMonad propUniversePolyMonad.default propUniversePolyMonad.default
    propUniverseDistrLaw

/-! ### Bishop Finite Sets (`bishopFinUniverse`): `Π`-Types and Non-Cartesian Composite Monad -/

/-- Automorphisms `c ⟶ c` of a position `c : bishopFinUniverse.A` in the Bishop finite-set universe
are canonically equivalent to permutations `Equiv.Perm c.code.1` of its underlying finite set. -/
def bishopFinAutEquivPerm (c : bishopFinUniverse.A) : (c ⟶ c) ≃ Equiv.Perm c.code.1 :=
  Equiv.refl (Equiv.Perm c.code.1)

/-- For every position `c : bishopFinUniverse.A`, the number of automorphisms `c ⟶ c` equals
`(Nat.card c.code.1).factorial`. -/
theorem natCard_aut_bishopFinCode (c : bishopFinUniverse.A) :
    Nat.card (c ⟶ c) = (Nat.card c.code.1).factorial :=
  Nat.card_perm

/-- The `n`-element position `mkBishopFinCode (Fin n)` in `bishopFinUniverse.A` has `n!`
automorphisms, corresponding to permutations of `{m ∈ ℕ | m < n}` (`Fin n`). -/
theorem natCard_aut_mkBishopFinCode_fin (n : ℕ) :
    Nat.card (mkBishopFinCode (Fin n) ⟶ mkBishopFinCode (Fin n)) = n.factorial := by
  rw [natCard_aut_bishopFinCode, mkBishopFinCode_code_val, Nat.card_fin]

/-- Dependent function (`Π`) lens `(bishopFinUniverse ⇈ bishopFinUniverse) ⇆ bishopFinUniverse`
sending `⟨A, B⟩` to the Bishop finite set `∀ a : A.code.1, (B a).code.1`. -/
def bishopFinPi : (bishopFinUniverse ⇈ bishopFinUniverse) ⇆ bishopFinUniverse where
  onPos :=
    { obj := fun (x : CompPos bishopFinUniverse bishopFinUniverse) ↦
        mkBishopFinCode (∀ a : x.fst.code.1, (x.snd a).code.1)
      map := fun u ↦ (bishopFinUniverse ⇈ bishopFinUniverse).fiberEquiv u
      map_id := fun x ↦ (bishopFinUniverse ⇈ bishopFinUniverse).fiberEquiv_id x
      map_comp := fun u v ↦ (bishopFinUniverse ⇈ bishopFinUniverse).fiberEquiv_comp u v }
  onDir _ f := f
  onDir_natural _ _ := rfl

/-- Forward position of `bishopFinPi`. -/
@[simp, grind =]
theorem bishopFinPi_onPos_obj (x : CompPos bishopFinUniverse bishopFinUniverse) :
    bishopFinPi.onPos.obj x = mkBishopFinCode (∀ a : x.fst.code.1, (x.snd a).code.1) := rfl

/-- Morphism action of `bishopFinPi` on base positions. -/
@[simp, grind =]
theorem bishopFinPi_onPos_map {x y : CompPos bishopFinUniverse bishopFinUniverse} (u : x ⟶ y) :
    bishopFinPi.onPos.map u = (bishopFinUniverse ⇈ bishopFinUniverse).fiberEquiv u := rfl

/-- Backward direction map of `bishopFinPi`. -/
@[simp, grind =]
theorem bishopFinPi_onDir (x : CompPos bishopFinUniverse bishopFinUniverse)
    (f : bishopFinUniverse.B.obj (bishopFinPi.onPos.obj x)) :
    bishopFinPi.onDir x f = f := rfl

/-- `bishopFinPi` is a Cartesian lens. -/
theorem isCartesian_bishopFinPi : bishopFinPi.IsCartesian :=
  fun _ ↦ Function.bijective_id

/-- Self-distributive law of `(bishopFinUniverse, bishopFinUnit, bishopFinSigma)` over itself
induced by `bishopFinPi`. -/
noncomputable def bishopFinDistrLaw :
    IsDistributiveLaw bishopFinUniverse bishopFinUnit bishopFinSigma
      bishopFinUniverse bishopFinUnit bishopFinSigma
      (putativeDistrLaw bishopFinUniverse bishopFinPi) :=
  isDistributiveLaw_putativeDistrLaw isUnivalent_bishopFinUniverse
    bishopFinUnit isCartesian_bishopFinUnit
    bishopFinSigma isCartesian_bishopFinSigma
    bishopFinPi isCartesian_bishopFinPi

/-- Concrete instantiation of the Cartesian jump-structure characterization on `bishopFinUniverse`:
`bishopFinUniverse` admits a self-distributive law equipped with a Cartesian jump structure. -/
theorem exists_cartesian_jumpStructure_bishopFin :
    ∃ (ℵ : (bishopFinUniverse ◃ bishopFinUniverse) ⇆ (bishopFinUniverse ◃ bishopFinUniverse))
      (φ : bishopFinUniverse ⇆ bishopFinUniverse)
      (_ : IsDistributiveLaw bishopFinUniverse bishopFinUnit bishopFinSigma
        bishopFinUniverse bishopFinUnit bishopFinSigma ℵ)
      (J : JumpStructure φ ℵ), J.IsCartesian :=
  (exists_cartesian_jumpStructure_distributiveLaw_iff isUnivalent_bishopFinUniverse
    bishopFinUnit isCartesian_bishopFinUnit
    bishopFinSigma isCartesian_bishopFinSigma).mpr ⟨bishopFinPi, isCartesian_bishopFinPi⟩

/-- Composite polynomial monad structure on `bishopFinUniverse ◃ bishopFinUniverse` induced by
`bishopFinDistrLaw`. -/
noncomputable def bishopFinDoublePolyMonad :
    IsPolyMonad (bishopFinUniverse ◃ bishopFinUniverse)
      (distrCompMonadUnit bishopFinUnit bishopFinUnit)
      (distrCompMonadMul bishopFinSigma bishopFinSigma
        (putativeDistrLaw bishopFinUniverse bishopFinPi)) :=
  distrCompPolyMonad bishopFinPolyMonad.default bishopFinPolyMonad.default bishopFinDistrLaw

/-- The self-distributive law `putativeDistrLaw bishopFinUniverse bishopFinPi` on Bishop finite sets
is not Cartesian: over `Fin 2`, its fiber map `(Fin 2 → Fin 2) × Fin 2 → Σ _ : Fin 2, Fin 2` sends
both `(id, 0)` and `(fun _ ↦ 0, 0)` to `⟨0, 0⟩`. -/
theorem not_isCartesian_putativeDistrLaw_bishopFin :
    ¬ (putativeDistrLaw bishopFinUniverse bishopFinPi).IsCartesian := by
  intro hCart
  let c₂ : bishopFinUniverse.A := mkBishopFinCode (Fin 2)
  let x₂₂ : CompPos bishopFinUniverse bishopFinUniverse := ⟨c₂, fun _ ↦ c₂⟩
  let d₁ : (bishopFinUniverse ◃ bishopFinUniverse).B.obj
      ((putativeDistrLaw bishopFinUniverse bishopFinPi).onPos.obj x₂₂) :=
    ⟨fun j : Fin 2 ↦ j, (0 : Fin 2)⟩
  let d₂ : (bishopFinUniverse ◃ bishopFinUniverse).B.obj
      ((putativeDistrLaw bishopFinUniverse bishopFinPi).onPos.obj x₂₂) :=
    ⟨fun _ : Fin 2 ↦ (0 : Fin 2), (0 : Fin 2)⟩
  have heq : (putativeDistrLaw bishopFinUniverse bishopFinPi).onDir x₂₂ d₁ =
      (putativeDistrLaw bishopFinUniverse bishopFinPi).onDir x₂₂ d₂ := rfl
  have hd : d₁ = d₂ := (hCart x₂₂).injective heq
  have hf : (fun j : Fin 2 ↦ j) = (fun _ : Fin 2 ↦ (0 : Fin 2)) := congrArg Sigma.fst hd
  have h1 : (1 : Fin 2) = 0 := congrFun hf 1
  exact absurd h1 (by decide)

/-- The multiplication lens of the composite polynomial monad
`bishopFinUniverse ◃ bishopFinUniverse` is not Cartesian, even though `bishopFinUniverse` itself is
a Cartesian polynomial monad. -/
theorem not_isCartesian_bishopFinDoubleMul :
    ¬ (distrCompMonadMul bishopFinSigma bishopFinSigma
        (putativeDistrLaw bishopFinUniverse bishopFinPi)).IsCartesian := by
  intro hCart
  let c₁ : bishopFinUniverse.A := mkBishopFinCode PUnit
  let c₂ : bishopFinUniverse.A := mkBishopFinCode (Fin 2)
  let z : CompPos (bishopFinUniverse ◃ bishopFinUniverse)
      (bishopFinUniverse ◃ bishopFinUniverse) :=
    ⟨⟨c₁, fun _ ↦ c₂⟩, fun _ ↦ ⟨c₂, fun _ ↦ c₁⟩⟩
  let M := distrCompMonadMul bishopFinSigma bishopFinSigma
    (putativeDistrLaw bishopFinUniverse bishopFinPi)
  let w₁ : (bishopFinUniverse ◃ bishopFinUniverse).B.obj (M.onPos.obj z) :=
    ⟨⟨PUnit.unit, fun j : Fin 2 ↦ j⟩, ⟨(0 : Fin 2), PUnit.unit⟩⟩
  let w₂ : (bishopFinUniverse ◃ bishopFinUniverse).B.obj (M.onPos.obj z) :=
    ⟨⟨PUnit.unit, fun _ : Fin 2 ↦ (0 : Fin 2)⟩, ⟨(0 : Fin 2), PUnit.unit⟩⟩
  have heq : M.onDir z w₁ = M.onDir z w₂ := rfl
  have hw : w₁ = w₂ := (hCart z).injective heq
  have hw₁ : (⟨PUnit.unit, fun j : Fin 2 ↦ j⟩ : Σ _ : PUnit, (Fin 2 → Fin 2)) =
      ⟨PUnit.unit, fun _ : Fin 2 ↦ (0 : Fin 2)⟩ := (Sigma.mk.inj hw).1
  have hf : (fun j : Fin 2 ↦ j) = (fun _ : Fin 2 ↦ (0 : Fin 2)) :=
    eq_of_heq (Sigma.mk.inj hw₁).2
  have h1 : (1 : Fin 2) = 0 := congrFun hf 1
  exact absurd h1 (by decide)

end Papers.arxiv_2409_19176
