module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biswadeep Karmakar, Deepanshi Saraf,
   Mahender Singh, "Generalized (co)homology of symmetric quandles over homogeneous Beck
   modules", arXiv:2401.14143 (arXiv:2401.14143v1), https://arxiv.org/abs/2401.14143, DOI:
   https://doi.org/10.1016/j.jpaa.2025.107956. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14143.BeckModules
public import Papers.arxiv_2401_14143.ModuleExamples

/-!
# Categorical Equivalences between Algebraic Modules and Beck Modules

This module establishes the equivalences of categories between algebraic modules and Beck modules
(internal abelian group objects in the slice category) over symmetric racks and symmetric quandles
from Section 4 of Karmakar--Saraf--Singh (`arXiv:2401.14143v1`).

## Main declarations

* `beckUnitEquiv`, `beckUnitIso`: natural isomorphism `𝟭 (SymRackModuleCat X) ≅ T ⋙ S` (`λ`).
* `beckZetaEquiv`, `beckCounitEquiv`, `beckCounitIso`, `beckZetaNatIso`: natural isomorphisms
  `S ⋙ T ≅ 𝟭 (CommGrp (Over (SymRackCat.of X)))` and `𝟭 ≅ S ⋙ T` (`ζ`).
* `beckEquivalence`: `SymRackModuleCat X ≌ CommGrp (Over (SymRackCat.of X))`.
* `isQuandleModule_ofBeckObj`: condition (M9) for Beck modules whose total space is idempotent.
* `overForget₂`, `commGrpOverForget₂`, `quandleToBeckObj`, `quandleToBeckFunctor`,
  `quandleOfBeckFunctor`, `quandleBeckUnitIso`, `quandleBeckCounitIso`, `quandleBeckEquivalence`:
  `SymQuandleModuleCat X ≌ CommGrp (Over (SymQuandleCat.of X))`.
* `exists_nontrivial_beck_conj_perm_fin3`: intended-domain non-vacuity benchmark on
  `Quandle.Conj (Equiv.Perm (Fin 3))` with `ZMod 4` fibers.

## Source correspondence

* `2024Jan25gencohomsymmetricracks.tex` (`arXiv:2401.14143v1`):
  - Section 4, Theorem `\label{equivalence of categories for symmetric rack modules}`
    (`lines 478–543`): `beckUnitEquiv`, `beckUnitIso`, `beckZetaEquiv`, `beckCounitEquiv`,
    `beckCounitIso`, `beckZetaNatIso`, `beckEquivalence`.
  - Section 4, derivation of (M9) and Theorem
    `\label{equivalence of categories for symmetric quandle modules}` (`lines 545–558`):
    `isQuandleModule_ofBeckObj`, `quandleToBeckFunctor`, `quandleOfBeckFunctor`,
    `quandleBeckEquivalence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_14143

open Quandle CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped Quandles Quandle.SymRackCat Quandle.SymQuandleCat

universe u

/-! ### Equivalence of Categories for Symmetric Rack Modules -/

section RackBeckEquivalence
variable {X : Type u} [SymmetricRack X]

/-- Module isomorphism `λ_M : M ≃ ofBeckObj (toBeckObj M)` sending `a ∈ M_x` to `⟨⟨x, a⟩, rfl⟩`. -/
noncomputable def beckUnitEquiv (M : SymRackModule.{u, u} X) :
    SymRackModuleEquiv M (ofBeckObj (toBeckObj M)) where
  app x :=
    { toFun := fun a ↦ ⟨⟨x, a⟩, rfl⟩
      invFun := fun u ↦ M.transport u.prop u.val.val
      left_inv := fun a ↦ M.transport_apply_rfl a
      right_inv := fun u ↦ by
        rcases u with ⟨⟨y, a⟩, hy⟩; change y = x at hy; subst hy
        exact BeckFiber.ext (congrArg (SymRackModule.SemidirectProd.mk y) (M.transport_apply_rfl a))
      map_add' := fun a₁ a₂ ↦ BeckFiber.ext <| by
        let u₁ : BeckFiber (toBeckObj M) x := ⟨⟨x, a₁⟩, rfl⟩
        let u₂ : BeckFiber (toBeckObj M) x := ⟨⟨x, a₂⟩, rfl⟩
        let w : SymRack.FiberProd M.proj M.proj := ⟨(⟨x, a₁⟩, ⟨x, a₂⟩), rfl⟩
        have h₁ : (u₁ + u₂).val = beckMulHom (toBeckObj M) w := BeckFiber.val_add u₁ u₂
        have h₂ : beckMulHom (toBeckObj M) w = M.addHom w :=
          DFunLike.congr_fun (beckMulHom_toBeckObj M) w
        have h₃ : M.addHom w = ⟨x, a₁ + a₂⟩ :=
          (M.addHom_apply w).trans (congrArg (fun b ↦ (⟨x, a₁ + b⟩ : M.SemidirectProd))
            (M.transport_apply_rfl a₂))
        exact (h₁.trans (h₂.trans h₃)).symm }
  map_phi x y a := BeckFiber.ext <| by
    have h₁ := ofBeckObj_phi_apply_val (toBeckObj M) x y ⟨⟨x, a⟩, rfl⟩
    have h₀ : beckZeroHom (toBeckObj M) y = (⟨y, 0⟩ : M.SemidirectProd) :=
      (DFunLike.congr_fun (beckZeroHom_toBeckObj M) y).trans (M.zeroSection_apply y)
    have h₂ : (⟨y, (0 : M.fiber y)⟩ : M.SemidirectProd) ◃ ⟨x, a⟩ = ⟨y ◃ x, M.phi x y a⟩ := by simp
    exact h₁.trans ((congrArg (· ◃ (⟨x, a⟩ : (toBeckObj M).X.left)) h₀).trans h₂)
  map_psi x y b := BeckFiber.ext <| by
    have h₁ := ofBeckObj_psi_apply_val (toBeckObj M) x y ⟨⟨y, b⟩, rfl⟩
    have h₀ : beckZeroHom (toBeckObj M) x = (⟨x, 0⟩ : M.SemidirectProd) :=
      (DFunLike.congr_fun (beckZeroHom_toBeckObj M) x).trans (M.zeroSection_apply x)
    have h₂ : (⟨y, b⟩ : M.SemidirectProd) ◃ ⟨x, (0 : M.fiber x)⟩ = ⟨y ◃ x, M.psi x y b⟩ := by simp
    exact h₁.trans ((congrArg ((⟨y, b⟩ : (toBeckObj M).X.left) ◃ ·) h₀).trans h₂)
  map_eta x a := BeckFiber.ext <|
    (ofBeckObj_eta_apply_val (toBeckObj M) x ⟨⟨x, a⟩, rfl⟩).trans
      (SymRackModule.SemidirectProd.mk_symm x a)

@[simp, grind =] theorem beckUnitEquiv_app_apply_val (M : SymRackModule.{u, u} X) (x : X)
    (a : M.fiber x) : ((beckUnitEquiv M).app x a).val = ⟨x, a⟩ := by rfl

@[simp, grind =] theorem beckUnitEquiv_symm_app_apply (M : SymRackModule.{u, u} X) (x : X)
    (u : (ofBeckObj (toBeckObj M)).fiber x) :
    ((beckUnitEquiv M).app x).symm u = M.transport u.prop u.val.val := by rfl

variable (X) in
/-- Natural isomorphism `λ : 𝟭 (SymRackModuleCat X) ≅ toBeckFunctor X ⋙ ofBeckFunctor X`. -/
noncomputable def beckUnitIso :
    𝟭 (SymRackModuleCat.{u, u} X) ≅ toBeckFunctor X ⋙ ofBeckFunctor X :=
  NatIso.ofComponents (fun M ↦ SymRackModuleCat.isoOfEquiv (beckUnitEquiv M.obj)) fun {M N} f ↦
    SymRackModuleCat.hom_ext fun x ↦ AddMonoidHom.ext fun a ↦ BeckFiber.ext <| by
      change ((beckUnitEquiv N.obj).app x (f.app x a)).val =
        ((ofBeckMap (toBeckMap f)).app x ((beckUnitEquiv M.obj).app x a)).val
      rw [beckUnitEquiv_app_apply_val, ofBeckMap_app_apply_val, beckUnitEquiv_app_apply_val,
        toBeckMap_hom_left_apply, SymRackModule.SemidirectProd.mapHom_apply]

/-- Symmetric rack isomorphism `ζ_G : G.X.left ≃◃ (ofBeckObj G).SemidirectProd` sending
`y ↦ ⟨p(y), ⟨y, rfl⟩⟩`. -/
noncomputable def beckZetaEquiv (G : CommGrp (Over (SymRackCat.of X))) :
    SymRackEquiv G.X.left (ofBeckObj G).SemidirectProd where
  toFun y := ⟨G.X.hom.hom y, ⟨y, rfl⟩⟩
  invFun p := p.val.val
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨x, ⟨y, hy⟩⟩; subst hy; rfl
  map_act' {b a} := by
    refine SymRackModule.SemidirectProd.ext_transport (G.X.hom.hom.map_act b a) (BeckFiber.ext ?_)
    have hL := ofBeckObj_transport_val G (G.X.hom.hom.map_act b a) ⟨b ◃ a, rfl⟩
    let u₁ : (ofBeckObj G).fiber (G.X.hom.hom b ◃ G.X.hom.hom a) :=
      (ofBeckObj G).phi (G.X.hom.hom a) (G.X.hom.hom b) ⟨a, rfl⟩
    let u₂ : (ofBeckObj G).fiber (G.X.hom.hom b ◃ G.X.hom.hom a) :=
      (ofBeckObj G).psi (G.X.hom.hom a) (G.X.hom.hom b) ⟨b, rfl⟩
    have hR : (u₁ + u₂).val = beckMulHom G ⟨(u₁.val, u₂.val), u₁.prop.trans u₂.prop.symm⟩ :=
      BeckFiber.val_add u₁ u₂
    refine hL.trans (Eq.trans ?_ hR.symm)
    let w₁ : SymRack.FiberProd G.X.hom.hom G.X.hom.hom :=
      ⟨(beckZeroHom G (G.X.hom.hom b), b), proj_beckZeroHom G _⟩
    let w₂ : SymRack.FiberProd G.X.hom.hom G.X.hom.hom :=
      ⟨(a, beckZeroHom G (G.X.hom.hom a)), (proj_beckZeroHom G _).symm⟩
    have hact := (beckMulHom G).map_act w₁ w₂
    rw [BeckFiber.beckMulHom_zero_left b, BeckFiber.beckMulHom_zero_right a] at hact
    exact hact.symm.trans (BeckFiber.mulHom_congr
      (ofBeckObj_phi_apply_val G _ _ ⟨a, rfl⟩).symm
      (ofBeckObj_psi_apply_val G _ _ ⟨b, rfl⟩).symm _ _)
  map_symm' a := SymRackModule.SemidirectProd.ext_transport (G.X.hom.hom.map_symm a) <|
    BeckFiber.ext <| (ofBeckObj_transport_val G (G.X.hom.hom.map_symm a)
      ⟨SymmetricRack.symm a, rfl⟩).trans (ofBeckObj_eta_apply_val G _ ⟨a, rfl⟩).symm

/-- Symmetric rack isomorphism `(ofBeckObj G).SemidirectProd ≃◃ G.X.left` inverse to
`beckZetaEquiv G`, sending `⟨x, u⟩ ↦ u.val`. -/
noncomputable def beckCounitEquiv (G : CommGrp (Over (SymRackCat.of X))) :
    SymRackEquiv (ofBeckObj G).SemidirectProd G.X.left :=
  (beckZetaEquiv G).symm

@[simp, grind =] theorem beckZetaEquiv_apply (G : CommGrp (Over (SymRackCat.of X))) (y : G.X.left) :
    beckZetaEquiv G y = ⟨G.X.hom.hom y, ⟨y, rfl⟩⟩ := by rfl

@[simp, grind =] theorem beckCounitEquiv_apply (G : CommGrp (Over (SymRackCat.of X)))
    (p : (ofBeckObj G).SemidirectProd) : beckCounitEquiv G p = p.val.val := by rfl

@[simp, grind =] theorem beckCounitEquiv_symm_apply (G : CommGrp (Over (SymRackCat.of X)))
    (y : G.X.left) : (beckCounitEquiv G).symm y = ⟨G.X.hom.hom y, ⟨y, rfl⟩⟩ := by rfl

/-- Slice isomorphism `(toBeckObj (ofBeckObj G)).X ≅ G.X` in `Over (SymRackCat.of X)`. -/
noncomputable def beckCounitOverIso (G : CommGrp (Over (SymRackCat.of X))) :
    (toBeckObj (ofBeckObj G)).X ≅ G.X :=
  Over.isoMk (beckCounitEquiv G).toSymRackCatIso
    (SymRackCat.hom_ext <| SymRackHom.ext fun p ↦ p.val.prop)

@[simp] theorem beckCounitOverIso_hom_left_apply (G : CommGrp (Over (SymRackCat.of X)))
    (p : (ofBeckObj G).SemidirectProd) : (beckCounitOverIso G).hom.left p = p.val.val := by rfl

@[simp] theorem beckCounitOverIso_inv_left_apply (G : CommGrp (Over (SymRackCat.of X)))
    (y : G.X.left) : (beckCounitOverIso G).inv.left y = ⟨G.X.hom.hom y, ⟨y, rfl⟩⟩ := by rfl

/-- Component isomorphism `toBeckObj (ofBeckObj G) ≅ G` in `CommGrp (Over (SymRackCat.of X))`. -/
noncomputable def beckCounitIsoObj (G : CommGrp (Over (SymRackCat.of X))) :
    toBeckObj (ofBeckObj G) ≅ G :=
  CommGrp.mkIso (beckCounitOverIso G)
    (by
      ext x
      simp only [Over.comp_left, toBeckObj_one_left, ← beckZeroHom_apply]
      exact (beckCounitOverIso_hom_left_apply G ((ofBeckObj G).zeroSection x)).trans <|
        (congrArg (fun (p : (ofBeckObj G).SemidirectProd) ↦ p.val.val)
          ((ofBeckObj G).zeroSection_apply x)).trans BeckFiber.val_zero)
    (by
      let E := (toBeckObj (ofBeckObj G)).X
      let e := (beckCounitOverIso G).hom
      let π₁ := fst E E; let π₂ := snd E E
      have hL : μ[E] ≫ e = lift π₁ π₂ ≫ μ[E] ≫ e := by rw [lift_fst_snd, Category.id_comp]
      have hR : (e ⊗ₘ e) ≫ μ[G.X] = lift (π₁ ≫ e) (π₂ ≫ e) ≫ μ[G.X] := by
        rw [← lift_map_assoc, lift_fst_snd, Category.id_comp]
      refine hL.trans (Eq.trans ?_ hR.symm); ext t
      have h1 := congrArg (beckCounitOverIso G).hom.left
        (beckMul_lift_apply (toBeckObj (ofBeckObj G)) π₁ π₂ t)
      have h2 := beckMul_lift_apply G (π₁ ≫ e) (π₂ ≫ e) t
      have hp : (π₁.left t).base = (π₂.left t).base :=
        ConcreteCategory.congr_hom (π₁.w.trans π₂.w.symm) t
      let wE : SymRack.FiberProd (ofBeckObj G).proj (ofBeckObj G).proj :=
        ⟨(π₁.left t, π₂.left t), hp⟩
      have hmul : (beckCounitOverIso G).hom.left (beckMulHom (toBeckObj (ofBeckObj G)) wE) =
          ((π₁.left t).val + (ofBeckObj G).transport hp.symm (π₂.left t).val).val := by
        have hw : beckMulHom (toBeckObj (ofBeckObj G)) wE = (ofBeckObj G).addHom wE :=
          DFunLike.congr_fun (beckMulHom_toBeckObj (ofBeckObj G)) wE
        exact (congrArg (beckCounitOverIso G).hom.left hw).trans <|
          (beckCounitOverIso_hom_left_apply G _).trans <|
            congrArg (fun (p : (ofBeckObj G).SemidirectProd) ↦ p.val.val)
              ((ofBeckObj G).addHom_apply wE)
      have hv := BeckFiber.val_add (π₁.left t).val
        ((ofBeckObj G).transport hp.symm (π₂.left t).val)
      have ht := ofBeckObj_transport_val G hp.symm (π₂.left t).val
      exact h1.trans <| hmul.trans <| hv.trans <|
        (BeckFiber.mulHom_congr rfl ht _ _).trans h2.symm)

variable (X) in
/-- Natural counit isomorphism `ofBeckFunctor X ⋙ toBeckFunctor X ≅ 𝟭`. -/
noncomputable def beckCounitIso :
    ofBeckFunctor X ⋙ toBeckFunctor X ≅ 𝟭 (CommGrp (Over (SymRackCat.of X))) :=
  NatIso.ofComponents beckCounitIsoObj fun {G₁ G₂} f ↦ by
    apply CommGrp.hom_ext; apply Over.OverMorphism.ext; apply SymRackCat.hom_ext
    refine SymRackHom.ext fun (p : (ofBeckObj G₁).SemidirectProd) ↦ ?_
    change (beckCounitOverIso G₂).hom.left ((toBeckMap (ofBeckMap f)).hom.hom.hom.left p) =
      f.hom.hom.hom.left ((beckCounitOverIso G₁).hom.left p)
    rw [toBeckMap_hom_left_apply, beckCounitOverIso_hom_left_apply,
      beckCounitOverIso_hom_left_apply, SymRackModule.SemidirectProd.mapHom_apply,
      ofBeckMap_app_apply_val]

variable (X) in
/-- Natural isomorphism `ζ : 𝟭 ≅ ofBeckFunctor X ⋙ toBeckFunctor X` (`\zeta` in Section 4). -/
noncomputable def beckZetaNatIso :
    𝟭 (CommGrp (Over (SymRackCat.of X))) ≅ ofBeckFunctor X ⋙ toBeckFunctor X :=
  (beckCounitIso X).symm

variable (X) in
/-- Equivalence of categories between symmetric rack modules `SymRackModuleCat X` and internal
commutative group objects `CommGrp (Over (SymRackCat.of X))`. -/
noncomputable def beckEquivalence :
    SymRackModuleCat.{u, u} X ≌ CommGrp (Over (SymRackCat.of X)) where
  functor := toBeckFunctor X
  inverse := ofBeckFunctor X
  unitIso := beckUnitIso X
  counitIso := beckCounitIso X
  functor_unitIso_comp M := by
    apply CommGrp.hom_ext; apply Over.OverMorphism.ext; apply SymRackCat.hom_ext
    refine SymRackHom.ext fun ⟨x, a⟩ ↦ ?_
    change (beckCounitOverIso (toBeckObj M.obj)).hom.left
        ((toBeckMap (beckUnitEquiv M.obj).toHom).hom.hom.hom.left ⟨x, a⟩) = ⟨x, a⟩
    rw [toBeckMap_hom_left_apply, beckCounitOverIso_hom_left_apply,
      SymRackModule.SemidirectProd.mapHom_apply]
    exact beckUnitEquiv_app_apply_val M.obj x a

end RackBeckEquivalence

/-! ### Equivalence of Categories for Symmetric Quandle Modules -/

section QuandleBeckEquivalence
variable {X : Type u} [SymmetricQuandle X]

/-- If the total space `G.X.left` of `G : CommGrp (Over (SymRackCat.of X))` is idempotent
(`∀ y, y ◃ y = y`), then `ofBeckObj G` satisfies the symmetric quandle module condition (M9). -/
theorem isQuandleModule_ofBeckObj (G : CommGrp (Over (SymRackCat.of X)))
    (hfix : ∀ y : G.X.left, y ◃ y = y) : (ofBeckObj G).IsQuandleModule := fun x u ↦ by
  apply BeckFiber.ext
  have hL := BeckFiber.val_add ((ofBeckObj G).phi x x u) ((ofBeckObj G).psi x x u)
  have hR := ofBeckObj_transport_val G (Quandle.fix (x := x)).symm u
  refine hL.trans (Eq.trans ?_ hR.symm)
  let w₁ : SymRack.FiberProd G.X.hom.hom G.X.hom.hom :=
    ⟨(beckZeroHom G x, u.val), (proj_beckZeroHom G x).trans u.prop.symm⟩
  let w₂ : SymRack.FiberProd G.X.hom.hom G.X.hom.hom :=
    ⟨(u.val, beckZeroHom G x), u.prop.trans (proj_beckZeroHom G x).symm⟩
  have hact := (beckMulHom G).map_act w₁ w₂
  rw [show beckMulHom G w₁ = u.val by
        simpa [w₁, u.prop] using BeckFiber.beckMulHom_zero_left (G := G) u.val,
      show beckMulHom G w₂ = u.val by
        simpa [w₂, u.prop] using BeckFiber.beckMulHom_zero_right (G := G) u.val,
      hfix u.val] at hact
  exact (BeckFiber.mulHom_congr (ofBeckObj_phi_apply_val G x x u)
    (ofBeckObj_psi_apply_val G x x u) _ (w₁ ◃ w₂).prop).trans hact

variable (X) in
/-- Forgetful functor `Over (SymQuandleCat.of X) ⥤ Over (SymRackCat.of X)` induced by `forget₂`. -/
abbrev overForget₂ : Over (SymQuandleCat.of X) ⥤ Over (SymRackCat.of X) :=
  Over.post (forget₂ SymQuandleCat.{u} SymRackCat.{u})

variable (X) in
/-- `overForget₂ X` is fully faithful. -/
def overForget₂FullyFaithful : (overForget₂ X).FullyFaithful :=
  SymQuandleCat.fullyFaithfulForget₂.over (SymQuandleCat.of X)

private noncomputable def overForget₂ProdLeftIso (A B : Over (SymQuandleCat.of X)) :
    (forget₂ SymQuandleCat.{u} SymRackCat.{u}).obj (pullback A.hom B.hom) ≅
      pullback ((overForget₂ X).obj A).hom ((overForget₂ X).obj B).hom :=
  (forget₂ SymQuandleCat.{u} SymRackCat.{u}).mapIso (SymQuandleCat.pullbackIsoFiberProd A.hom B.hom)
    ≪≫ (SymRackCat.pullbackIsoFiberProd ((overForget₂ X).obj A).hom
      ((overForget₂ X).obj B).hom).symm

private noncomputable def overForget₂ProdCompIso (A B : Over (SymQuandleCat.of X)) :
    (overForget₂ X).obj (A ⊗ B) ≅ (overForget₂ X).obj A ⊗ (overForget₂ X).obj B :=
  Over.isoMk (overForget₂ProdLeftIso A B) <| by
    let G₀ := forget₂ SymQuandleCat.{u} SymRackCat.{u}
    change (overForget₂ProdLeftIso A B).hom ≫ pullback.fst _ _ ≫ G₀.map A.hom =
      G₀.map (pullback.fst A.hom B.hom ≫ A.hom)
    dsimp only [overForget₂ProdLeftIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [Category.assoc, SymRackCat.pullbackIsoFiberProd_inv_fst_assoc, G₀.map_comp]
    have hfst := congrArg G₀.map (SymQuandleCat.pullbackIsoFiberProd_hom_fst A.hom B.hom)
    rw [G₀.map_comp] at hfst
    exact (congrArg (· ≫ G₀.map A.hom) hfst)

private theorem overForget₂ProdCompIso_hom (A B : Over (SymQuandleCat.of X)) :
    (overForget₂ProdCompIso A B).hom =
      CartesianMonoidalCategory.prodComparison (overForget₂ X) A B := by
  apply Over.OverMorphism.ext; apply pullback.hom_ext
  · change (overForget₂ProdLeftIso A B).hom ≫ pullback.fst _ _ =
      (CartesianMonoidalCategory.prodComparison (overForget₂ X) A B ≫ fst _ _).left
    rw [CartesianMonoidalCategory.prodComparison_fst]
    dsimp only [overForget₂ProdLeftIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [Category.assoc, SymRackCat.pullbackIsoFiberProd_inv_fst]
    exact congrArg (forget₂ SymQuandleCat.{u} SymRackCat.{u}).map
      (SymQuandleCat.pullbackIsoFiberProd_hom_fst A.hom B.hom)
  · change (overForget₂ProdLeftIso A B).hom ≫ pullback.snd _ _ =
      (CartesianMonoidalCategory.prodComparison (overForget₂ X) A B ≫ snd _ _).left
    rw [CartesianMonoidalCategory.prodComparison_snd]
    dsimp only [overForget₂ProdLeftIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [Category.assoc, SymRackCat.pullbackIsoFiberProd_inv_snd]
    exact congrArg (forget₂ SymQuandleCat.{u} SymRackCat.{u}).map
      (SymQuandleCat.pullbackIsoFiberProd_hom_snd A.hom B.hom)

/-- `overForget₂ X` preserves finite products. -/
noncomputable instance instPreservesFiniteProductsOverForget₂ :
    PreservesFiniteProducts (overForget₂ X) := by
  let _ : (overForget₂ X).OplaxMonoidal :=
    Functor.OplaxMonoidal.ofChosenFiniteProducts (overForget₂ X)
  have _ : IsIso (Functor.OplaxMonoidal.η (overForget₂ X)) := by
    rw [Functor.OplaxMonoidal.η_of_cartesianMonoidalCategory]
    have hid : CartesianMonoidalCategory.terminalComparison (overForget₂ X) =
        𝟙 (𝟙_ (Over (SymRackCat.of X))) := toUnit_unique _ _
    rw [hid]; exact ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩
  have _ : ∀ A B, IsIso (Functor.OplaxMonoidal.δ (overForget₂ X) A B) := fun A B ↦ by
    rw [Functor.OplaxMonoidal.δ_of_cartesianMonoidalCategory, ← overForget₂ProdCompIso_hom A B]
    exact (overForget₂ProdCompIso A B).isIso_hom
  let _ : (overForget₂ X).Monoidal := Functor.Monoidal.ofOplaxMonoidal (overForget₂ X)
  infer_instance

/-- Braided monoidal functor structure on `overForget₂ X`. -/
noncomputable instance instBraidedOverForget₂ : (overForget₂ X).Braided :=
  Functor.Braided.ofChosenFiniteProducts (overForget₂ X)

/-- Fullness of `overForget₂ X`. -/
instance instFullOverForget₂ : (overForget₂ X).Full := (overForget₂FullyFaithful X).full
/-- Faithfulness of `overForget₂ X`. -/
instance instFaithfulOverForget₂ : (overForget₂ X).Faithful := (overForget₂FullyFaithful X).faithful

variable (X) in
/-- Induced fully faithful functor on internal commutative group objects
`CommGrp (Over (SymQuandleCat.of X)) ⥤ CommGrp (Over (SymRackCat.of X))`. -/
noncomputable def commGrpOverForget₂ :
    CommGrp (Over (SymQuandleCat.of X)) ⥤ CommGrp (Over (SymRackCat.of X)) :=
  (overForget₂ X).mapCommGrp

variable (X) in
/-- `commGrpOverForget₂ X` is fully faithful. -/
noncomputable def commGrpOverForget₂FullyFaithful : (commGrpOverForget₂ X).FullyFaithful :=
  (overForget₂FullyFaithful X).mapCommGrp

@[instance_reducible]
private noncomputable def quandleToBeckGrpObj (M : SymQuandleModule.{u, u} X) :
    GrpObj (Over.mk (SymQuandleCat.ofHom M.toSymRackModule.proj)) :=
  let H : Over (SymQuandleCat.of X) := Over.mk (SymQuandleCat.ofHom M.toSymRackModule.proj)
  let _ : GrpObj ((overForget₂ X).obj H) := (toBeckObj M.toSymRackModule).grp
  (overForget₂FullyFaithful X).grpObj H

private theorem quandleToBeckIsCommMonObj (M : SymQuandleModule.{u, u} X) :
    @IsCommMonObj (Over (SymQuandleCat.of X)) _ _ _
      (Over.mk (SymQuandleCat.ofHom M.toSymRackModule.proj)) (quandleToBeckGrpObj M).toMonObj := by
  let H : Over (SymQuandleCat.of X) := Over.mk (SymQuandleCat.ofHom M.toSymRackModule.proj)
  let _ : GrpObj ((overForget₂ X).obj H) := (toBeckObj M.toSymRackModule).grp
  let _ : IsCommMonObj ((overForget₂ X).obj H) := (toBeckObj M.toSymRackModule).comm
  let _ : GrpObj H := quandleToBeckGrpObj M
  refine { mul_comm := (overForget₂ X).map_injective ?_ }
  rw [Functor.map_comp, ← cancel_epi (Functor.LaxMonoidal.μ (overForget₂ X) H H),
    Functor.LaxBraided.braided_assoc]
  have hμ : Functor.LaxMonoidal.μ (overForget₂ X) H H ≫ (overForget₂ X).map μ[H] =
      μ[(overForget₂ X).obj H] := by
    change Functor.LaxMonoidal.μ (overForget₂ X) H H ≫
      (overForget₂ X).map ((overForget₂FullyFaithful X).preimage
        (Functor.OplaxMonoidal.δ (overForget₂ X) H H ≫ μ[(overForget₂ X).obj H])) = _
    rw [(overForget₂FullyFaithful X).map_preimage, Functor.Monoidal.μ_δ_assoc]
  rw [hμ, IsCommMonObj.mul_comm]

/-- Internal commutative group object in `Over (SymQuandleCat.of X)` associated to
`M : SymQuandleModule X`. -/
noncomputable def quandleToBeckObj (M : SymQuandleModule.{u, u} X) :
    CommGrp (Over (SymQuandleCat.of X)) where
  X := Over.mk (SymQuandleCat.ofHom M.toSymRackModule.proj)
  grp := quandleToBeckGrpObj M
  comm := quandleToBeckIsCommMonObj M

theorem quandleToBeckObj_X (M : SymQuandleModule.{u, u} X) :
    (quandleToBeckObj M).X = Over.mk (SymQuandleCat.ofHom M.toSymRackModule.proj) := by rfl

/-- Canonical isomorphism `(commGrpOverForget₂ X).obj (quandleToBeckObj M) ≅ toBeckObj M`. -/
noncomputable def commGrpOverForget₂ToBeckIso (M : SymQuandleModule.{u, u} X) :
    (commGrpOverForget₂ X).obj (quandleToBeckObj M) ≅ toBeckObj M.toSymRackModule :=
  let H : Over (SymQuandleCat.of X) := Over.mk (SymQuandleCat.ofHom M.toSymRackModule.proj)
  let G := toBeckObj M.toSymRackModule
  let _ : GrpObj ((overForget₂ X).obj H) := G.grp
  CommGrp.mkIso (Iso.refl G.X)
    (by
      change (Functor.LaxMonoidal.ε (overForget₂ X) ≫
        (overForget₂ X).map ((overForget₂FullyFaithful X).preimage
          (Functor.OplaxMonoidal.η (overForget₂ X) ≫ η[(overForget₂ X).obj H]))) ≫
        𝟙 ((overForget₂ X).obj H) = η[(overForget₂ X).obj H]
      rw [Category.comp_id, (overForget₂FullyFaithful X).map_preimage,
        Functor.Monoidal.ε_η_assoc])
    (by
      change (Functor.LaxMonoidal.μ (overForget₂ X) H H ≫
        (overForget₂ X).map ((overForget₂FullyFaithful X).preimage
          (Functor.OplaxMonoidal.δ (overForget₂ X) H H ≫ μ[(overForget₂ X).obj H]))) ≫
        𝟙 ((overForget₂ X).obj H) =
        (𝟙 ((overForget₂ X).obj H) ⊗ₘ 𝟙 ((overForget₂ X).obj H)) ≫ μ[(overForget₂ X).obj H]
      rw [Category.comp_id, id_tensorHom_id, Category.id_comp,
        (overForget₂FullyFaithful X).map_preimage, Functor.Monoidal.μ_δ_assoc])

variable (X) in
/-- Functor `SymQuandleModuleCat X ⥤ CommGrp (Over (SymQuandleCat.of X))`. -/
noncomputable def quandleToBeckFunctor :
    SymQuandleModuleCat.{u, u} X ⥤ CommGrp (Over (SymQuandleCat.of X)) where
  obj M := quandleToBeckObj M.obj
  map {M N} f := (commGrpOverForget₂FullyFaithful X).preimage
    ((commGrpOverForget₂ToBeckIso M.obj).hom ≫ toBeckMap f ≫
      (commGrpOverForget₂ToBeckIso N.obj).inv)
  map_id M := (commGrpOverForget₂FullyFaithful X).map_injective <| by
    rw [(commGrpOverForget₂ X).map_id, (commGrpOverForget₂FullyFaithful X).map_preimage]
    have hid : toBeckMap (𝟙 M : M ⟶ M) = 𝟙 (toBeckObj M.obj.toSymRackModule) :=
      (toBeckFunctor X).map_id ⟨M.obj.toSymRackModule⟩
    rw [hid, Category.id_comp, Iso.hom_inv_id]
  map_comp {M N P} f g := (commGrpOverForget₂FullyFaithful X).map_injective <| by
    rw [(commGrpOverForget₂ X).map_comp, (commGrpOverForget₂FullyFaithful X).map_preimage,
      (commGrpOverForget₂FullyFaithful X).map_preimage,
      (commGrpOverForget₂FullyFaithful X).map_preimage]
    have hcomp : toBeckMap (f ≫ g : M ⟶ P) = toBeckMap f ≫ toBeckMap g :=
      (toBeckFunctor X).map_comp (X := ⟨M.obj.toSymRackModule⟩)
        (Y := ⟨N.obj.toSymRackModule⟩) (Z := ⟨P.obj.toSymRackModule⟩) f g
    simp only [hcomp, Category.assoc, Iso.inv_hom_id_assoc]

@[simp] theorem quandleToBeckFunctor_obj (M : SymQuandleModuleCat.{u, u} X) :
    (quandleToBeckFunctor X).obj M = quandleToBeckObj M.obj := by rfl

variable (X) in
/-- Functor `CommGrp (Over (SymQuandleCat.of X)) ⥤ SymQuandleModuleCat X`. -/
noncomputable def quandleOfBeckFunctor :
    CommGrp (Over (SymQuandleCat.of X)) ⥤ SymQuandleModuleCat.{u, u} X where
  obj G := ⟨SymQuandleModule.ofSymRackModule (ofBeckObj ((commGrpOverForget₂ X).obj G))
    (isQuandleModule_ofBeckObj ((commGrpOverForget₂ X).obj G)
      fun (y : G.X.left) ↦ Quandle.fix (x := y))⟩
  map f := (ofBeckFunctor X).map ((commGrpOverForget₂ X).map f)
  map_id G := by
    rw [(commGrpOverForget₂ X).map_id]
    exact (ofBeckFunctor X).map_id ((commGrpOverForget₂ X).obj G)
  map_comp f g := by
    rw [(commGrpOverForget₂ X).map_comp]
    exact (ofBeckFunctor X).map_comp ((commGrpOverForget₂ X).map f)
      ((commGrpOverForget₂ X).map g)

theorem quandleOfBeckFunctor_obj_toSymRackModule
    (G : CommGrp (Over (SymQuandleCat.of X))) :
    ((quandleOfBeckFunctor X).obj G).obj.toSymRackModule =
      ofBeckObj ((commGrpOverForget₂ X).obj G) := by rfl

variable (X) in
/-- Natural isomorphism `quandleToBeckFunctor X ⋙ commGrpOverForget₂ X ≅
SymQuandleModuleCat.forgetToRack ⋙ toBeckFunctor X`. -/
noncomputable def quandleToBeckForgetIso :
    quandleToBeckFunctor X ⋙ commGrpOverForget₂ X ≅
      SymQuandleModuleCat.forgetToRack ⋙ toBeckFunctor X :=
  NatIso.ofComponents (fun M ↦ commGrpOverForget₂ToBeckIso M.obj) fun {M N} f ↦ by
    dsimp only [Functor.comp_obj, Functor.comp_map, quandleToBeckFunctor,
      SymQuandleModuleCat.forgetToRack_obj, SymQuandleModuleCat.forgetToRack_map,
      toBeckFunctor_obj, toBeckFunctor_map]
    simp only [(commGrpOverForget₂FullyFaithful X).map_preimage, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

variable (X) in
/-- Unit natural isomorphism `𝟭 (SymQuandleModuleCat X) ≅
quandleToBeckFunctor X ⋙ quandleOfBeckFunctor X`. -/
noncomputable def quandleBeckUnitIso :
    𝟭 (SymQuandleModuleCat.{u, u} X) ≅ quandleToBeckFunctor X ⋙ quandleOfBeckFunctor X :=
  NatIso.ofComponents
    (fun M ↦ SymQuandleModuleCat.fullyFaithfulForgetToRack.preimageIso
      ((beckUnitIso X).app ⟨M.obj.toSymRackModule⟩ ≪≫
        (ofBeckFunctor X).mapIso (commGrpOverForget₂ToBeckIso M.obj).symm))
    fun {M N} f ↦ SymQuandleModuleCat.fullyFaithfulForgetToRack.map_injective <| by
      have hnat := (beckUnitIso X).hom.naturality (SymQuandleModuleCat.forgetToRack.map f)
      have hfg : (ofBeckFunctor X).map (toBeckMap f ≫ (commGrpOverForget₂ToBeckIso N.obj).inv) =
          (ofBeckFunctor X).map ((commGrpOverForget₂ToBeckIso M.obj).inv ≫
            (commGrpOverForget₂ X).map ((quandleToBeckFunctor X).map f)) :=
        congrArg (ofBeckFunctor X).map ((quandleToBeckForgetIso X).inv.naturality f)
      rw [(ofBeckFunctor X).map_comp, (ofBeckFunctor X).map_comp] at hfg
      exact (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) hnat).trans <|
          (Category.assoc _ _ _).trans <|
            (congrArg (_ ≫ ·) hfg).trans (Category.assoc _ _ _).symm

variable (X) in
/-- Counit natural isomorphism `quandleOfBeckFunctor X ⋙ quandleToBeckFunctor X ≅
𝟭 (CommGrp (Over (SymQuandleCat.of X)))`. -/
noncomputable def quandleBeckCounitIso :
    quandleOfBeckFunctor X ⋙ quandleToBeckFunctor X ≅
      𝟭 (CommGrp (Over (SymQuandleCat.of X))) :=
  NatIso.ofComponents
    (fun G ↦ (commGrpOverForget₂FullyFaithful X).preimageIso
      ((quandleToBeckForgetIso X).app ((quandleOfBeckFunctor X).obj G) ≪≫
        (beckCounitIso X).app ((commGrpOverForget₂ X).obj G)))
    fun {G₁ G₂} f ↦ (commGrpOverForget₂FullyFaithful X).map_injective <| by
      let FF := commGrpOverForget₂FullyFaithful X
      let V := commGrpOverForget₂ X
      let c (G : CommGrp (Over (SymQuandleCat.of X))) :=
        (quandleToBeckForgetIso X).app ((quandleOfBeckFunctor X).obj G) ≪≫
          (beckCounitIso X).app (V.obj G)
      have eL : V.map (FF.preimageIso (c G₂)).hom = (c G₂).hom := FF.map_preimage (c G₂).hom
      have eR : V.map (FF.preimageIso (c G₁)).hom = (c G₁).hom := FF.map_preimage (c G₁).hom
      have h1 := (quandleToBeckForgetIso X).hom.naturality ((quandleOfBeckFunctor X).map f)
      have h2 := (beckCounitIso X).hom.naturality (V.map f)
      exact (V.map_comp _ _).trans <|
        (congrArg (_ ≫ ·) eL).trans <|
          (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ _) h1).trans <|
              (Category.assoc _ _ _).trans <|
                (congrArg (_ ≫ ·) h2).trans <|
                  (Category.assoc _ _ _).symm.trans <|
                    (congrArg (· ≫ _) eR.symm).trans (V.map_comp _ _).symm

variable (X) in
/-- Equivalence of categories between symmetric quandle modules `SymQuandleModuleCat X` and
internal commutative group objects `CommGrp (Over (SymQuandleCat.of X))`. -/
noncomputable def quandleBeckEquivalence :
    SymQuandleModuleCat.{u, u} X ≌ CommGrp (Over (SymQuandleCat.of X)) :=
  CategoryTheory.Equivalence.mk (quandleToBeckFunctor X) (quandleOfBeckFunctor X)
    (quandleBeckUnitIso X) (quandleBeckCounitIso X)

end QuandleBeckEquivalence

/-! ### Intended-Domain Non-Vacuity Benchmark -/

section NonVacuity

/-- Intended-domain non-vacuity benchmark on `Q = Quandle.Conj (Equiv.Perm (Fin 3))`: applying
`quandleToBeckFunctor Q` to `SymQuandleModule.ofFourSMulZero Q (ZMod 4)` produces a Beck module
`G : CommGrp (Over (SymQuandleCat.of Q))` whose total space is a non-involutory symmetric quandle,
whose recovered fibers are nontrivial at every conjugacy element, and which admits distinct global
sections in `Over (SymQuandleCat.of Q)`. -/
theorem exists_nontrivial_beck_conj_perm_fin3 :
    ∃ (G : CommGrp (Over (SymQuandleCat.of (Quandle.Conj (Equiv.Perm (Fin 3)))))),
      ¬ Rack.IsInvolutory G.X.left ∧
      (∀ x : Quandle.Conj (Equiv.Perm (Fin 3)),
        Nontrivial (((quandleOfBeckFunctor _).obj G).obj.fiber x)) ∧
      (∃ s₁ s₂ : 𝟙_ (Over (SymQuandleCat.of (Quandle.Conj (Equiv.Perm (Fin 3))))) ⟶ G.X,
        s₁ ≠ s₂) := by
  let Q := Quandle.Conj (Equiv.Perm (Fin 3))
  have h4 : ∀ a : ZMod 4, 4 • a = 0 := by decide
  let M : SymQuandleModule.{0, 0} Q := SymQuandleModule.ofFourSMulZero Q (ZMod 4) h4
  let G : CommGrp (Over (SymQuandleCat.of Q)) := (quandleToBeckFunctor Q).obj ⟨M⟩
  refine ⟨G, ?_, ?_, ?_⟩
  · intro hinv
    apply Quandle.not_isInvolutory_conj_perm_fin3
    rw [Rack.isInvolutory_iff]
    intro x y
    let p₀ : G.X.left := ⟨x, (0 : ZMod 4)⟩
    let q₀ : G.X.left := ⟨y, (0 : ZMod 4)⟩
    have hxy := congrArg G.X.hom.hom ((Rack.isInvolutory_iff.mp hinv) p₀ q₀)
    have e1 := G.X.hom.hom.map_act p₀ (p₀ ◃ q₀)
    have e2 := congrArg (G.X.hom.hom p₀ ◃ ·) (G.X.hom.hom.map_act p₀ q₀)
    exact e2.symm.trans (e1.symm.trans hxy)
  · intro x
    let e := ((quandleBeckUnitIso Q).app ⟨M⟩).hom.app x
    have h01 : (0 : ZMod 4) ≠ (1 : ZMod 4) := by decide
    refine ⟨⟨e (0 : ZMod 4), e (1 : ZMod 4), fun h ↦ h01 ?_⟩⟩
    have hinj := (SymRackModuleCat.isIso_iff_bijective
      (SymQuandleModuleCat.forgetToRack.map ((quandleBeckUnitIso Q).app ⟨M⟩).hom)).mp
      inferInstance x |>.injective
    exact hinj h
  · let sectwo : SymRackHom Q M.toSymRackModule.SemidirectProd :=
      { toFun := fun x ↦ ⟨x, (2 : ZMod 4)⟩
        map_act' := fun {y x} ↦ by
          refine SymRackModule.SemidirectProd.ext_transport rfl ?_
          change (2 : ZMod 4) = -(2 : ZMod 4) + (2 : ℕ) • (2 : ZMod 4)
          decide
        map_symm' := fun x ↦ by
          refine SymRackModule.SemidirectProd.ext_transport rfl ?_
          change -(2 : ZMod 4) = (2 : ZMod 4)
          decide }
    let s₁ : 𝟙_ (Over (SymQuandleCat.of Q)) ⟶ G.X :=
      Over.homMk (SymQuandleCat.ofHom M.toSymRackModule.zeroSection)
        (SymQuandleCat.hom_ext M.toSymRackModule.proj_comp_zeroSection)
    let s₂ : 𝟙_ (Over (SymQuandleCat.of Q)) ⟶ G.X :=
      Over.homMk (SymQuandleCat.ofHom sectwo) (SymQuandleCat.hom_ext <| SymRackHom.ext fun _ ↦ rfl)
    refine ⟨s₁, s₂, fun h ↦ ?_⟩
    have h1 : (s₁.left (1 : Q)).val = (s₂.left (1 : Q)).val :=
      congrArg SymRackModule.SemidirectProd.val
        (ConcreteCategory.congr_hom (congrArg Over.Hom.left h) (1 : Q))
    have hs1 : (s₁.left (1 : Q)).val = (0 : ZMod 4) := by
      change (M.toSymRackModule.zeroSection (1 : Q)).val = (0 : ZMod 4)
      rw [SymRackModule.zeroSection_apply]; rfl
    rw [hs1] at h1
    exact absurd h1 (by change (0 : ZMod 4) ≠ (2 : ZMod 4); decide)

end NonVacuity

end Papers.arxiv_2401_14143

end
