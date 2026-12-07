module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Malbos, Tanguy Massacrier, Georg
   Struth, "Single-set cubical categories and their formalisation with a proof assistant
   (extended version)", arXiv:2401.10553 (v3), https://arxiv.org/abs/2401.10553. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.NatIso
public import Papers.arxiv_2401_10553.EquivalenceBasic
public import Papers.arxiv_2401_10553.EquivalenceConnFunctors
public import Papers.arxiv_2401_10553.Inverses

import Papers.arxiv_2401_10553.AbelianCubicalNerve

/-!
# Equivalences with Connections and Inverses ($\SinCatG{\omega} \simeq \CubCatG{\omega}$ and
$\SinCatG{(\omega,p)} \simeq \CubCatG{(\omega,p)}$)

This module completes the main categorical equivalence theorems from Malbos, Massacrier, and
Struth (`arXiv:2401.10553v3`, Sections 3.3–3.4):

1. **Natural Isomorphisms for Connections**: `muConnHom`, `muConnInv`, `natIsoFSGFCGId`,
`etaConnHom`,
   `etaConnInv`, and `natIsoIdFCGFSG`.
2. **Equivalence with Connections**:
   `equivSinSetClassConn : SingleSetCubOmegaConnCat.Obj.{u} ≌ ClassCubOmegaConnCat.{u}`.
3. **Equivalence with Inverses**:
   `fcgInvObj`, `fsgInvObj`, `FCGInv`, `FSGInv`, `natIsoFSGInvFCGInvId`, `natIsoIdFCGInvFSGInv`,
   and `equivSinSetClassConnInv (p : ℕ) : SingleSetCubOmegaInvCat.Obj.{u} p ≌
   ClassCubOmegaInvCat.{u} p`.
4. **Non-Vacuity Witnesses**: `exists_nontrivial_singleSetCubOmegaConnCat` and
   `exists_nontrivial_singleSetCubOmegaInvCat` show both categories contain non-degenerate
   interacting objects with distinct cells and nontrivial compositions.

## Main declarations

- `muConnHom`, `muConnInv`, `FSG_FCG_map`, `natIsoFSGFCGId` (`L:NatIsoFSGFCGId`)
- `etaConnHom`, `etaConnInv`, `natIsoIdFCGFSG` (`L:NatIsoIdFCGFSG`)
- `equivSinSetClassConn` (`T:EquivSinSetClassConn`)
- `fcgInvObj`, `fsgInvObj`, `FCGInv`, `FSGInv`, `equivSinSetClassConnInv`
  (`T:EquivSinSetClassConnInv`)
- `exists_nontrivial_singleSetCubOmegaConnCat`, `exists_nontrivial_singleSetCubOmegaInvCat`

## Source correspondence

Compiled source `formal_arXiv_ExtendedVersion_V1.tex`
(`arXiv:2401.10553v3`, Sections 3.3–3.4):

- `\label{L:NatIsoFSGFCGId}`: `muConnHom`, `muConnInv`, `FSG_FCG_map`, `natIsoFSGFCGId`.
- `\label{L:NatIsoIdFCGFSG}`: `etaConnHom`, `etaConnInv`, `natIsoIdFCGFSG`.
- `\label{T:EquivSinSetClassConn}`: `equivSinSetClassConn`.
- `\label{T:EquivSinSetClassConnInv}`: `fcgInvObj`, `fsgInvObj`, `FCGInv`, `FSGInv`,
  `natIsoFSGInvFCGInvId`, `natIsoIdFCGInvFSGInv`, `equivSinSetClassConnInv`.

## Formalization Notes

None (uses the repaired `SingleSetCubOmegaConnCat.conn_assoc'` and
`ClassCubOmegaCat.interchange'` with `i ≠ j`).
-/

@[expose] public section

namespace Papers.arxiv_2401_10553

open CategoryTheory

universe u

/-! ### Natural Isomorphism $\mu : F_{\mathrm{S}}^\Gamma \circ F_{\mathrm{C}}^\Gamma
\Rightarrow \mathrm{id}$ (`L:NatIsoFSGFCGId`) -/

/-- Component morphism $\mu_{\Scal} : \FSG{\FCG{\Scal}} \to \Scal$ in $\SinCatG{\omega}$
(`L:NatIsoFSGFCGId`). -/
noncomputable def muConnHom (A : SingleSetCubOmegaConnCat.Obj.{u}) :
    (FCG ⋙ FSG).obj A ⟶ A where
  toMorphism := muHom ⟨A.Carrier, A.str.toSingleSetCubOmegaCat⟩
  map_conn' i hi α {x} hx := by
    let A₀ : SingleSetCubOmegaCat.Obj.{u} := ⟨A.Carrier, A.str.toSingleSetCubOmegaCat⟩
    obtain ⟨m, hm, a, ha⟩ := (FCG.obj A).toClassCubOmegaCat.exists_rep_above x (i + 1)
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    have hx_eq : x = (FCG.obj A).ι (n + 2) a := ha.symm
    subst hx_eq
    have hx₀ : (fsObj (fcObj A₀.str)).IsFixed i hi ((fcObj A₀.str).ι (n + 2) a) := hx
    have hfix_fc : (fcObj A₀.str).degen i hi (by omega)
        ((fcObj A₀.str).face i hi (by omega) false a) = a :=
      (fsIsFixed_iff_ι (fcObj A₀.str) i hi (by omega) a).mp hx₀
    have hfix_a : A₀.str.IsFixed i hi a.1 := by
      rw [SingleSetCubOmegaCat.isFixed_iff]
      exact (fcDegen_fcFace_val A₀.str i hi (by omega) false a).symm.trans
        (congrArg Subtype.val hfix_fc)
    let x' : (fcObj A₀.str).Cell (n + 2) :=
      (FCG.obj A).conn i hi (by omega) α ((FCG.obj A).face i hi (by omega) α a)
    change (muHom A₀).toFun (fsgConn (FCG.obj A).toClassCubOmegaConnCatBase i hi α
        ((FCG.obj A).ι (n + 2) a)) =
      A.str.conn i hi α ((muHom A₀).toFun ((FCG.obj A).ι (n + 2) a))
    rw [fsgConn_ι (FCG.obj A).toClassCubOmegaConnCatBase i hi (by omega) α a]
    have hx' : (muHom A₀).toFun ((fcObj A₀.str).ι (n + 2) x') = x'.1 := muHom_ι A₀ (n + 2) x'
    have ha' : (muHom A₀).toFun ((fcObj A₀.str).ι (n + 2) a) = a.1 := muHom_ι A₀ (n + 2) a
    change (muHom A₀).toFun ((fcObj A₀.str).ι (n + 2) x') =
      A.str.conn i hi α ((muHom A₀).toFun ((fcObj A₀.str).ι (n + 2) a))
    rw [hx', ha']
    have hx'_val : x'.1 =
        A.str.conn i hi α (A₀.str.invSymcomp i hi (n + 2 - i)
          ((FCG.obj A).face i hi (by omega) α a).1) := rfl
    have hface_val : ((FCG.obj A).face i hi (by omega) α a).1 =
        A₀.str.symcomp i hi (n + 2 - i) (A₀.str.face i hi α a.1) := rfl
    rw [hx'_val, hface_val, A₀.str.invSymcomp_symcomp hi (n + 2 - i)
      (A₀.str.isFixed_face_self i hi α a.1), (A₀.str.isFixed_iff_face i hi α a.1).mp hfix_a]

@[simp]
lemma muConnHom_toMorphism (A : SingleSetCubOmegaConnCat.Obj.{u}) :
    (muConnHom A).toMorphism = muHom ⟨A.Carrier, A.str.toSingleSetCubOmegaCat⟩ := rfl

lemma muConnHom_ι (A : SingleSetCubOmegaConnCat.Obj.{u}) (n : ℕ)
    (a : (FCG.obj A).Cell n) :
    (muConnHom A).toFun ((FCG.obj A).ι n a) = a.1 :=
  muHom_ι ⟨A.Carrier, A.str.toSingleSetCubOmegaCat⟩ n a

/-- Inverse component morphism $\mu_{\Scal}^{-1} : \Scal \to \FSG{\FCG{\Scal}}$ in
$\SinCatG{\omega}$ (`L:NatIsoFSGFCGId`). -/
noncomputable def muConnInv (A : SingleSetCubOmegaConnCat.Obj.{u}) :
    A ⟶ (FCG ⋙ FSG).obj A where
  toMorphism := muInv ⟨A.Carrier, A.str.toSingleSetCubOmegaCat⟩
  map_conn' i hi α {x} hx := by
    let A₀ : SingleSetCubOmegaCat.Obj.{u} := ⟨A.Carrier, A.str.toSingleSetCubOmegaCat⟩
    change (muInv A₀).toFun (A.str.conn i hi α x) =
      ((FCG ⋙ FSG).obj A).str.conn i hi α ((muInv A₀).toFun x)
    have hx_im : ((FCG ⋙ FSG).obj A).str.toSingleSetCubOmegaCat.IsFixed i hi
        ((muInv A₀).toFun x) :=
      (muInv A₀).map_isFixed hi hx
    have hback := (muConnHom A).map_conn i hi α hx_im
    change (muHom A₀).toFun (((FCG ⋙ FSG).obj A).str.conn i hi α ((muInv A₀).toFun x)) =
      A.str.conn i hi α ((muHom A₀).toFun ((muInv A₀).toFun x)) at hback
    rw [muHom_apply_muInv] at hback
    exact (congrArg (muInv A₀).toFun hback.symm).trans (muInv_apply_muHom A₀ _)

@[simp]
lemma muConnInv_toMorphism (A : SingleSetCubOmegaConnCat.Obj.{u}) :
    (muConnInv A).toMorphism = muInv ⟨A.Carrier, A.str.toSingleSetCubOmegaCat⟩ := rfl

lemma muConnInv_apply_eq_ι (A : SingleSetCubOmegaConnCat.Obj.{u}) (x : A.Carrier) (m : ℕ)
    (hm : A.str.IsFixedAbove m x) :
    (muConnInv A).toFun x = (FCG.obj A).ι m ⟨x, hm⟩ :=
  muInv_apply_eq_ι ⟨A.Carrier, A.str.toSingleSetCubOmegaCat⟩ x m hm

lemma muConnHom_muConnInv (A : SingleSetCubOmegaConnCat.Obj.{u}) :
    muConnInv A ≫ muConnHom A = 𝟙 A := by
  apply SingleSetCubOmegaConnCat.Morphism.ext
  funext x
  exact muHom_apply_muInv ⟨A.Carrier, A.str.toSingleSetCubOmegaCat⟩ x

lemma muConnInv_muConnHom (A : SingleSetCubOmegaConnCat.Obj.{u}) :
    muConnHom A ≫ muConnInv A = 𝟙 ((FCG ⋙ FSG).obj A) := by
  apply SingleSetCubOmegaConnCat.Morphism.ext
  funext y
  exact muInv_apply_muHom ⟨A.Carrier, A.str.toSingleSetCubOmegaCat⟩ y

lemma muConnHom_naturality {A B : SingleSetCubOmegaConnCat.Obj.{u}} (f : A ⟶ B) :
    (FCG ⋙ FSG).map f ≫ muConnHom B = muConnHom A ≫ f := by
  apply SingleSetCubOmegaConnCat.Morphism.ext
  funext y
  let A₀ : SingleSetCubOmegaCat.Obj.{u} := ⟨A.Carrier, A.str.toSingleSetCubOmegaCat⟩
  let B₀ : SingleSetCubOmegaCat.Obj.{u} := ⟨B.Carrier, B.str.toSingleSetCubOmegaCat⟩
  let f₀ : A₀ ⟶ B₀ := f.toMorphism
  exact congrFun (congrArg SingleSetCubOmegaCat.Morphism.toFun (muHom_naturality f₀)) y

lemma FSG_FCG_map {A B : SingleSetCubOmegaConnCat.Obj.{u}} (f : A ⟶ B) :
    (FCG ⋙ FSG).map f = muConnHom A ≫ f ≫ muConnInv B := by
  apply SingleSetCubOmegaConnCat.Morphism.ext
  funext y
  let A₀ : SingleSetCubOmegaCat.Obj.{u} := ⟨A.Carrier, A.str.toSingleSetCubOmegaCat⟩
  let B₀ : SingleSetCubOmegaCat.Obj.{u} := ⟨B.Carrier, B.str.toSingleSetCubOmegaCat⟩
  let f₀ : A₀ ⟶ B₀ := f.toMorphism
  exact FS_FC_map_apply f₀ y

/-- Natural isomorphism $\mu : F_{\mathrm{S}}^\Gamma \circ F_{\mathrm{C}}^\Gamma \Rightarrow
\mathrm{id}$ (`L:NatIsoFSGFCGId`). -/
noncomputable def natIsoFSGFCGId :
    FCG ⋙ FSG ≅ 𝟭 SingleSetCubOmegaConnCat.Obj.{u} :=
  NatIso.ofComponents
    (fun A ↦
      { hom := muConnHom A
        inv := muConnInv A
        hom_inv_id := muConnInv_muConnHom A
        inv_hom_id := muConnHom_muConnInv A })
    (fun f ↦ muConnHom_naturality f)

lemma natIsoFSGFCGId_hom_app (A : SingleSetCubOmegaConnCat.Obj.{u}) :
    natIsoFSGFCGId.hom.app A = muConnHom A := rfl

lemma natIsoFSGFCGId_inv_app (A : SingleSetCubOmegaConnCat.Obj.{u}) :
    natIsoFSGFCGId.inv.app A = muConnInv A := rfl

/-! ### Natural Isomorphism $\eta : \mathrm{id} \Rightarrow F_{\mathrm{C}}^\Gamma \circ
F_{\mathrm{S}}^\Gamma$ (`L:NatIsoIdFCGFSG`) -/

/-- Component morphism $\eta_{\Ccal} : \Ccal \to \FCG{\FSG{\Ccal}}$ in $\CubCatG{\omega}$
(`L:NatIsoIdFCGFSG`). -/
noncomputable def etaConnHom (C : ClassCubOmegaConnCat.{u}) : C ⟶ (FSG ⋙ FCG).obj C where
  toMorphism := etaHom C.toClassCubOmegaCat
  map_conn' {n} i hi1 hin α a := by
    apply Subtype.ext
    change C.ι (n + 2) (C.conn i hi1 hin α a) =
      fsgConn C.toClassCubOmegaConnCatBase i hi1 α
        ((fsObj C.toClassCubOmegaCat).invSymcomp i hi1 (n + 1 + 1 - i) (C.ι (n + 1) a))
    rw [fsObj_invSymcomp_ι (n := n + 1) hi1 (by omega) a,
      fsgConn_ι C.toClassCubOmegaConnCatBase i hi1 hin α (C.degen i hi1 (by omega) a),
      C.face_degen_eq]

@[simp]
lemma etaConnHom_toMorphism (C : ClassCubOmegaConnCat.{u}) :
    (etaConnHom C).toMorphism = etaHom C.toClassCubOmegaCat := rfl

lemma etaConnHom_mapCell_val (C : ClassCubOmegaConnCat.{u}) (n : ℕ) (a : C.Cell n) :
    ((etaConnHom C).mapCell n a).1 = C.ι n a := rfl

/-- Inverse component morphism $\overline{\eta}_{\Ccal} : \FCG{\FSG{\Ccal}} \to \Ccal$ in
$\CubCatG{\omega}$ (`L:NatIsoIdFCGFSG`). -/
noncomputable def etaConnInv (C : ClassCubOmegaConnCat.{u}) : (FSG ⋙ FCG).obj C ⟶ C where
  toMorphism := etaInv C.toClassCubOmegaCat
  map_conn' {n} i hi1 hin α b := by
    let b' : (fcObj (fsObj C.toClassCubOmegaCat)).Cell (n + 1) := ⟨b.1, b.2⟩
    let a := etaInvMapCell C.toClassCubOmegaCat (n + 1) b'
    change etaInvMapCell C.toClassCubOmegaCat (n + 2)
        ⟨((FSG ⋙ FCG).obj C).conn i hi1 hin α b |>.1, _⟩ =
      C.conn i hi1 hin α a
    have hb : (⟨b.1, b.2⟩ : (fcObj (fsObj C.toClassCubOmegaCat)).Cell (n + 1)) =
        (etaHom C.toClassCubOmegaCat).mapCell (n + 1) a :=
      (etaHom_etaInv C.toClassCubOmegaCat (n + 1) b').symm
    have hb_obj : b = (etaConnHom C).mapCell (n + 1) a :=
      Subtype.ext (congrArg Subtype.val hb)
    have hconn : (((FSG ⋙ FCG).obj C).conn i hi1 hin α b).1 =
        ((etaConnHom C).mapCell (n + 2) (C.conn i hi1 hin α a)).1 := by
      rw [hb_obj]
      exact congrArg Subtype.val ((etaConnHom C).map_conn i hi1 hin α a).symm
    have hcell : (⟨(((FSG ⋙ FCG).obj C).conn i hi1 hin α b).1,
        (((FSG ⋙ FCG).obj C).conn i hi1 hin α b).2⟩ :
          (fcObj (fsObj C.toClassCubOmegaCat)).Cell (n + 2)) =
        (etaHom C.toClassCubOmegaCat).mapCell (n + 2) (C.conn i hi1 hin α a) :=
      Subtype.ext (hconn.trans (etaConnHom_mapCell_val C (n + 2) _))
    rw [hcell]
    exact etaInv_etaHom C.toClassCubOmegaCat (n + 2) _

@[simp]
lemma etaConnInv_toMorphism (C : ClassCubOmegaConnCat.{u}) :
    (etaConnInv C).toMorphism = etaInv C.toClassCubOmegaCat := rfl

lemma etaConnInv_comp_etaConnHom (C : ClassCubOmegaConnCat.{u}) :
    etaConnHom C ≫ etaConnInv C = 𝟙 C := by
  apply ClassCubOmegaConnCat.Morphism.ext
  funext n a
  exact etaInv_etaHom C.toClassCubOmegaCat n a

lemma etaConnHom_comp_etaConnInv (C : ClassCubOmegaConnCat.{u}) :
    etaConnInv C ≫ etaConnHom C = 𝟙 ((FSG ⋙ FCG).obj C) := by
  apply ClassCubOmegaConnCat.Morphism.ext
  funext n b
  apply Subtype.ext
  exact congrArg Subtype.val (etaHom_etaInv C.toClassCubOmegaCat n ⟨b.1, b.2⟩)

lemma etaConnHom_naturality {C D : ClassCubOmegaConnCat.{u}} (F : C ⟶ D) :
    F ≫ etaConnHom D = etaConnHom C ≫ (FSG ⋙ FCG).map F := by
  apply ClassCubOmegaConnCat.Morphism.ext
  funext n a
  apply Subtype.ext
  change D.ι n (F.mapCell n a) = ((FSG.map F).toFun (C.ι n a))
  exact (FSG_map_ι F n a).symm

/-- Natural isomorphism $\eta : \mathrm{id} \Rightarrow F_{\mathrm{C}}^\Gamma \circ
F_{\mathrm{S}}^\Gamma$ (`L:NatIsoIdFCGFSG`). -/
noncomputable def natIsoIdFCGFSG : 𝟭 ClassCubOmegaConnCat.{u} ≅ FSG ⋙ FCG :=
  NatIso.ofComponents
    (fun C ↦
      { hom := etaConnHom C
        inv := etaConnInv C
        hom_inv_id := etaConnInv_comp_etaConnHom C
        inv_hom_id := etaConnHom_comp_etaConnInv C })
    (fun F ↦ etaConnHom_naturality F)

lemma natIsoIdFCGFSG_hom_app (C : ClassCubOmegaConnCat.{u}) :
    natIsoIdFCGFSG.hom.app C = etaConnHom C := rfl

lemma natIsoIdFCGFSG_inv_app (C : ClassCubOmegaConnCat.{u}) :
    natIsoIdFCGFSG.inv.app C = etaConnInv C := rfl

/-! ### Equivalence of Categories $\SinCatG{\omega} \simeq \CubCatG{\omega}$
(`T:EquivSinSetClassConn`) -/

/-- Equivalence of categories between single-set cubical $\omega$-categories with connections
and classical cubical $\omega$-categories with connections (`T:EquivSinSetClassConn`). -/
noncomputable def equivSinSetClassConn :
    SingleSetCubOmegaConnCat.Obj.{u} ≌ ClassCubOmegaConnCat.{u} where
  functor := FCG
  inverse := FSG
  unitIso := natIsoFSGFCGId.symm
  counitIso := natIsoIdFCGFSG.symm
  functor_unitIso_comp A := by
    apply ClassCubOmegaConnCat.Morphism.ext
    funext n x
    apply Subtype.ext
    let A₀ : SingleSetCubOmegaCat.Obj.{u} := ⟨A.Carrier, A.str.toSingleSetCubOmegaCat⟩
    let x₀ : (FC.obj A₀).Cell n := ⟨x.1, x.2⟩
    have hcell : (⟨((FCG.map (muConnInv A)).mapCell n x).1,
        ((FCG.map (muConnInv A)).mapCell n x).2⟩ :
          (fcObj (fsObj (FC.obj A₀))).Cell n) = (etaHom (FC.obj A₀)).mapCell n x₀ := by
      apply Subtype.ext
      rw [FCG_map_mapCell, etaHom_mapCell_val]
      exact muConnInv_apply_eq_ι A x.1 n x.2
    change (etaInvMapCell (FC.obj A₀) n
      ⟨((FCG.map (muConnInv A)).mapCell n x).1,
        ((FCG.map (muConnInv A)).mapCell n x).2⟩).1 = x₀.1
    rw [hcell, etaInv_etaHom (FC.obj A₀) n x₀]

/-! ### Equivalence for $(\omega, p)$-Categories with Inverses
(`T:EquivSinSetClassConnInv`) -/

private lemma singleSet_riInvPair_congr_idx {S : Type u} (C : SingleSetCubOmegaConnCatBase S)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i = j) {x y : S}
    (h : C.IsRiInvPair i hi x y) : C.IsRiInvPair j hj x y := by
  subst hij; exact h

lemma fcgObj_isRiInvPair_iff {S : Type u} (A : SingleSetCubOmegaConnCat.{u} S) {n i : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (a b : (fcgObj A).Cell (n + 1)) :
    (fcgObj A).toClassCubOmegaConnCatBase.IsRiInvPair hi1 hin a b ↔
      A.toSingleSetCubOmegaConnCatBase.IsRiInvPair i hi1 a.1 b.1 := by
  let Ω := A.toSingleSetCubOmegaCat
  let a' : (fcObj Ω).Cell (n + 1) := a
  let b' : (fcObj Ω).Cell (n + 1) := b
  constructor
  · rintro ⟨hab, hba, h1, h2⟩
    have hab' := (fcObj_composable_iff Ω i hi1 hin a' b').mp hab
    have hba' := (fcObj_composable_iff Ω i hi1 hin b' a').mp hba
    refine ⟨hab', hba', ?_, ?_⟩
    · have hval := congrArg Subtype.val h1
      have hcomp : ((fcgObj A).comp i hi1 hin a b hab).1 = Ω.comp i hi1 a.1 b.1 hab' := rfl
      have hdeg : ((fcgObj A).degen i hi1 hin ((fcgObj A).face i hi1 hin false a)).1 =
          Ω.face i hi1 false a.1 :=
        fcDegen_fcFace_val Ω i hi1 hin false a'
      exact hcomp.symm.trans (hval.trans hdeg)
    · have hval := congrArg Subtype.val h2
      have hcomp : ((fcgObj A).comp i hi1 hin b a hba).1 = Ω.comp i hi1 b.1 a.1 hba' := rfl
      have hdeg : ((fcgObj A).degen i hi1 hin ((fcgObj A).face i hi1 hin true a)).1 =
          Ω.face i hi1 true a.1 :=
        fcDegen_fcFace_val Ω i hi1 hin true a'
      exact hcomp.symm.trans (hval.trans hdeg)
  · rintro ⟨hab', hba', h1', h2'⟩
    have hab := (fcObj_composable_iff Ω i hi1 hin a' b').mpr hab'
    have hba := (fcObj_composable_iff Ω i hi1 hin b' a').mpr hba'
    refine ⟨hab, hba, Subtype.ext ?_, Subtype.ext ?_⟩
    · have hcomp : ((fcgObj A).comp i hi1 hin a b hab).1 = Ω.comp i hi1 a.1 b.1 hab' := rfl
      have hdeg : ((fcgObj A).degen i hi1 hin ((fcgObj A).face i hi1 hin false a)).1 =
          Ω.face i hi1 false a.1 :=
        fcDegen_fcFace_val Ω i hi1 hin false a'
      exact hcomp.trans (h1'.trans hdeg.symm)
    · have hcomp : ((fcgObj A).comp i hi1 hin b a hba).1 = Ω.comp i hi1 b.1 a.1 hba' := rfl
      have hdeg : ((fcgObj A).degen i hi1 hin ((fcgObj A).face i hi1 hin true a)).1 =
          Ω.face i hi1 true a.1 :=
        fcDegen_fcFace_val Ω i hi1 hin true a'
      exact hcomp.trans (h2'.trans hdeg.symm)

lemma fcgObj_isRiInv_iff {S : Type u} (A : SingleSetCubOmegaConnCat.{u} S) {n i : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (a : (fcgObj A).Cell (n + 1)) :
    (fcgObj A).toClassCubOmegaConnCatBase.IsRiInv hi1 hin a ↔
      A.toSingleSetCubOmegaConnCatBase.IsRiInv i hi1 a.1 := by
  constructor
  · rintro ⟨b, hb⟩; exact ⟨b.1, (fcgObj_isRiInvPair_iff A hi1 hin a b).mp hb⟩
  · intro hinv
    let b : (fcgObj A).Cell (n + 1) :=
      ⟨A.rInv i hi1 a.1, A.toSingleSetCubOmegaConnCatBase.isFixedAbove_rInv hi1 a.2 hinv⟩
    exact ⟨b, (fcgObj_isRiInvPair_iff A hi1 hin a b).mpr
      (A.toSingleSetCubOmegaConnCatBase.isRiInvPair_rInv hi1 hinv)⟩

/-- Classical cubical $(\omega, p)$-category `FCGInv.obj A` associated to
`A : SingleSetCubOmegaInvCat.Obj.{u} p` (`T:EquivSinSetClassConnInv`). -/
noncomputable def fcgInvObj (p : ℕ) (A : SingleSetCubOmegaInvCat.Obj.{u} p) :
    ClassCubOmegaInvCat.{u} p where
  toClassCubOmegaConnCat := fcgObj A.str.toSingleSetCubOmegaConnCat
  isOmegaP := by
    let B := A.str.toSingleSetCubOmegaConnCatBase
    let Ω := A.str.toSingleSetCubOmegaCat
    refine ⟨fun h0 a ↦ ?_, fun n hpn i hi1 hin a hshell ↦ ?_⟩
    · rw [fcgObj_isRiInv_iff]
      exact A.str.isOmegaP' 1 (by omega) 1 (le_refl 1) (le_refl 1) a.2 (fun j hj hjn hji ↦ by
        omega)
    · rw [fcgObj_isRiInv_iff]
      refine A.str.isOmegaP' (n + 2) hpn i hi1 hin a.2 fun j hj1 hjn hji α ↦ ?_
      set w := (fcgObj A.str.toSingleSetCubOmegaConnCat).face j hj1 hjn α a
      set k := n + 2 - j
      have hw_j : Ω.IsFixed j hj1 (Ω.face j hj1 α a.1) := Ω.isFixed_face_self j hj1 α a.1
      have hw_eq : Ω.invSymcomp j hj1 k w.1 = Ω.face j hj1 α a.1 :=
        Ω.invSymcomp_symcomp hj1 k hw_j
      have hw_n2 : Ω.IsFixed (j + k) (by omega) w.1 :=
        Ω.isFixed_congr_idx (by omega) (by omega) (by omega) (w.2 (n + 2) (by omega) (by omega))
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
        have hw_inv : B.IsRiInv m (by omega) w.1 :=
          (fcgObj_isRiInv_iff A.str.toSingleSetCubOmegaConnCat (n := n) (i := m)
            (by omega) (by omega) w).mp (hshell.1 j hj1 hlt α)
        set y := B.rInv m (by omega) w.1
        have hy_above := B.isFixedAbove_rInv (by omega) w.2 hw_inv
        have hy_n2 : Ω.IsFixed (j + k) (by omega) y :=
          Ω.isFixed_congr_idx (by omega) (by omega) (by omega)
            (hy_above (n + 2) (by omega) (by omega))
        rcases B.isRiInvPair_rInv (by omega) hw_inv with ⟨hwy, hyw, hcomp1, hcomp2⟩
        exact ⟨_, hw_eq ▸
          (⟨Ω.composable_invSymcomp_within hj1 (by omega) (by omega) hw_n2 hy_n2 hwy,
            Ω.composable_invSymcomp_within hj1 (by omega) (by omega) hy_n2 hw_n2 hyw,
            (Ω.invSymcomp_comp_within (i := j) (j := k) (m := m) hj1 (by omega) (by omega)
              hw_n2 hy_n2 hwy).symm.trans ((congrArg _ hcomp1).trans (Ω.face_invSymcomp_within
                (m := m + 1) (i := j) (j := k) hj1 (by omega) (by omega) false hw_n2).symm),
            (Ω.invSymcomp_comp_within (i := j) (j := k) (m := m) hj1 (by omega) (by omega)
              hy_n2 hw_n2 hyw).symm.trans ((congrArg _ hcomp2).trans (Ω.face_invSymcomp_within
                (m := m + 1) (i := j) (j := k) hj1 (by omega) (by omega) true hw_n2).symm)⟩ :
            B.IsRiInvPair (m + 1) hi1 (Ω.invSymcomp j hj1 k w.1) (Ω.invSymcomp j hj1 k y))⟩
      · have hw_inv : B.IsRiInv i hi1 w.1 :=
          (fcgObj_isRiInv_iff A.str.toSingleSetCubOmegaConnCat (n := n) (i := i)
            hi1 (by omega) w).mp (hshell.2 j hgt hjn α)
        set y := B.rInv i hi1 w.1
        have hy_above := B.isFixedAbove_rInv hi1 w.2 hw_inv
        have hy_n2 : Ω.IsFixed (j + k) (by omega) y :=
          Ω.isFixed_congr_idx (by omega) (by omega) (by omega)
            (hy_above (n + 2) (by omega) (by omega))
        rcases B.isRiInvPair_rInv hi1 hw_inv with ⟨hwy, hyw, hcomp1, hcomp2⟩
        exact ⟨_, hw_eq ▸
          (⟨Ω.composable_invSymcomp_lt hj1 hi1 hgt hw_n2 hy_n2 hwy,
            Ω.composable_invSymcomp_lt hj1 hi1 hgt hy_n2 hw_n2 hyw,
            (Ω.invSymcomp_comp_lt hj1 hi1 hgt hw_n2 hy_n2 hwy).symm.trans
              ((congrArg _ hcomp1).trans (Ω.face_invSymcomp_lt hi1 hj1 hgt k false hw_n2).symm),
            (Ω.invSymcomp_comp_lt hj1 hi1 hgt hy_n2 hw_n2 hyw).symm.trans
              ((congrArg _ hcomp2).trans (Ω.face_invSymcomp_lt hi1 hj1 hgt k true hw_n2).symm)⟩ :
            B.IsRiInvPair i hi1 (Ω.invSymcomp j hj1 k w.1) (Ω.invSymcomp j hj1 k y))⟩

/-- The functor $F_{\mathrm{C}}^\Gamma : \SinCatG{(\omega,p)} \to \CubCatG{(\omega,p)}$
(`T:EquivSinSetClassConnInv`). -/
noncomputable def FCGInv (p : ℕ) :
    SingleSetCubOmegaInvCat.Obj.{u} p ⥤ ClassCubOmegaInvCat.{u} p where
  obj A := fcgInvObj p A
  map f := fcgMap f
  map_id _ := by apply ClassCubOmegaConnCat.Morphism.ext; rfl
  map_comp _ _ := by apply ClassCubOmegaConnCat.Morphism.ext; rfl

lemma fsgObj_isRiInvPair_of_class (C : ClassCubOmegaConnCat.{u}) {m i : ℕ} (hi1 : 1 ≤ i)
    (him : i ≤ m + 1) {a b : C.Cell (m + 1)}
    (h : C.toClassCubOmegaConnCatBase.IsRiInvPair hi1 him a b) :
    (fsgObj C).toSingleSetCubOmegaConnCatBase.IsRiInvPair i hi1
      (C.ι (m + 1) a) (C.ι (m + 1) b) := by
  let C₀ := C.toClassCubOmegaCat
  rcases h with ⟨hab, hba, h1, h2⟩
  have h1' : (fsObj C₀).Composable i hi1 (C₀.ι (m + 1) a) (C₀.ι (m + 1) b) := by
    rw [fsObj_composable_iff, fsFace_ι C₀ i hi1 him true a, fsFace_ι C₀ i hi1 him false b, hab]
  have h2' : (fsObj C₀).Composable i hi1 (C₀.ι (m + 1) b) (C₀.ι (m + 1) a) := by
    rw [fsObj_composable_iff, fsFace_ι C₀ i hi1 him true b, fsFace_ι C₀ i hi1 him false a, hba]
  refine ⟨h1', h2', ?_, ?_⟩
  · change (fsObj C₀).comp i hi1 _ _ h1' = (fsObj C₀).face i hi1 false (C₀.ι (m + 1) a)
    rw [fsObj_comp_ι C₀ i hi1 him hab h1', h1, fsObj_face, fsFace_ι C₀ i hi1 him false a]
  · change (fsObj C₀).comp i hi1 _ _ h2' = (fsObj C₀).face i hi1 true (C₀.ι (m + 1) a)
    rw [fsObj_comp_ι C₀ i hi1 him hba h2', h2, fsObj_face, fsFace_ι C₀ i hi1 him true a]

private lemma fsg_class_face_inv_of_shell (C : ClassCubOmegaConnCat.{u}) {k i j : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ k + 2) (hj1 : 1 ≤ j) (hjn : j ≤ k + 2) (hji : j ≠ i)
    (α : Bool) {c : C.Cell (k + 2)}
    (hx : (fsgObj C).toSingleSetCubOmegaCat.IsFixedAbove (k + 2) (C.ι (k + 2) c))
    (hinv : (fsgObj C).toSingleSetCubOmegaConnCatBase.IsRiInv i hi1
      ((fsgObj C).toSingleSetCubOmegaCat.face j hj1 α (C.ι (k + 2) c))) :
    (∃ (_ : j < i), C.toClassCubOmegaConnCatBase.IsRiInv (n := k) (i := i - 1)
      (by omega) (by omega) (C.face j hj1 hjn α c)) ∨
    (∃ (_ : i < j), C.toClassCubOmegaConnCatBase.IsRiInv (n := k) (i := i)
      hi1 (by omega) (C.face j hj1 hjn α c)) := by
  let C₀ := C.toClassCubOmegaCat
  let S := (fsgObj C).toSingleSetCubOmegaConnCatBase
  set t := S.rInv i hi1 (S.face j hj1 α (C₀.ι (k + 2) c))
  have hx_face : S.IsFixedAbove (k + 2) (S.face j hj1 α (C₀.ι (k + 2) c)) :=
    S.toSingleSetCubOmegaCat.isFixedAbove_face hj1 α hx
  have ht_above : S.IsFixedAbove (k + 2) t := S.isFixedAbove_rInv hi1 hx_face hinv
  let d : C₀.Cell (k + 2) := etaInvMapCell C₀ (k + 2) ⟨t, ht_above⟩
  have hd_ι : C₀.ι (k + 2) d = t := congrArg Subtype.val (etaHom_etaInv C₀ (k + 2) ⟨t, ht_above⟩)
  let c_j : C₀.Cell (k + 2) := C₀.degen j hj1 hjn (C₀.face j hj1 hjn α c)
  have hcj_ι : S.face j hj1 α (C₀.ι (k + 2) c) = C₀.ι (k + 2) c_j := by
    change (fsObj C₀).face j hj1 α (C₀.ι (k + 2) c) = _
    rw [fsObj_face, fsFace_ι C₀ j hj1 hjn α c]
  rcases S.isRiInvPair_rInv hi1 hinv with ⟨hxt0, htx0, hc10, hc20⟩
  have hxt : (fsObj C₀).Composable i hi1 (C₀.ι (k + 2) c_j) (C₀.ι (k + 2) d) := by
    rwa [← hcj_ι, hd_ι]
  have htx : (fsObj C₀).Composable i hi1 (C₀.ι (k + 2) d) (C₀.ι (k + 2) c_j) := by
    rwa [← hcj_ι, hd_ι]
  have hc1 : (fsObj C₀).comp i hi1 (C₀.ι (k + 2) c_j) (C₀.ι (k + 2) d) hxt =
      (fsObj C₀).face i hi1 false (C₀.ι (k + 2) c_j) :=
    calc (fsObj C₀).comp i hi1 (C₀.ι (k + 2) c_j) (C₀.ι (k + 2) d) hxt
        = S.comp i hi1 (S.face j hj1 α (C₀.ι (k + 2) c)) t hxt0 :=
          (S.cat i hi1).comp_congr_cells hcj_ι.symm hd_ι hxt hxt0
      _ = S.face i hi1 false (S.face j hj1 α (C₀.ι (k + 2) c)) := hc10
      _ = (fsObj C₀).face i hi1 false (C₀.ι (k + 2) c_j) := congrArg _ hcj_ι
  have hc2 : (fsObj C₀).comp i hi1 (C₀.ι (k + 2) d) (C₀.ι (k + 2) c_j) htx =
      (fsObj C₀).face i hi1 true (C₀.ι (k + 2) c_j) :=
    calc (fsObj C₀).comp i hi1 (C₀.ι (k + 2) d) (C₀.ι (k + 2) c_j) htx
        = S.comp i hi1 t (S.face j hj1 α (C₀.ι (k + 2) c)) htx0 :=
          (S.cat i hi1).comp_congr_cells hd_ι hcj_ι.symm htx htx0
      _ = S.face i hi1 true (S.face j hj1 α (C₀.ι (k + 2) c)) := hc20
      _ = (fsObj C₀).face i hi1 true (C₀.ι (k + 2) c_j) := congrArg _ hcj_ι
  have hcd : C₀.face i hi1 hin true c_j = C₀.face i hi1 hin false d := by
    have hι := (fsObj_composable_iff C₀ i hi1 _ _).mp hxt
    rw [fsFace_ι C₀ i hi1 hin true c_j, fsFace_ι C₀ i hi1 hin false d] at hι
    have hres := congrArg (C₀.face i hi1 hin false) (C₀.ι_injective (k + 2) hι)
    rwa [C₀.face_degen_eq, C₀.face_degen_eq] at hres
  have hdc : C₀.face i hi1 hin true d = C₀.face i hi1 hin false c_j := by
    have hι := (fsObj_composable_iff C₀ i hi1 _ _).mp htx
    rw [fsFace_ι C₀ i hi1 hin true d, fsFace_ι C₀ i hi1 hin false c_j] at hι
    have hres := congrArg (C₀.face i hi1 hin false) (C₀.ι_injective (k + 2) hι)
    rwa [C₀.face_degen_eq, C₀.face_degen_eq] at hres
  have hc1_cell : C₀.comp i hi1 hin c_j d hcd =
      C₀.degen i hi1 hin (C₀.face i hi1 hin false c_j) := by
    have h1' : (fsObj C₀).comp i hi1 (C₀.ι (k + 2) c_j) (C₀.ι (k + 2) d) hxt =
        C₀.ι (k + 2) (C₀.comp i hi1 hin c_j d hcd) :=
      fsObj_comp_ι C₀ i hi1 hin hcd hxt
    have h2' : (fsObj C₀).face i hi1 false (C₀.ι (k + 2) c_j) =
        C₀.ι (k + 2) (C₀.degen i hi1 hin (C₀.face i hi1 hin false c_j)) := by
      rw [fsObj_face, fsFace_ι C₀ i hi1 hin false c_j]
    exact C₀.ι_injective (k + 2) (h1'.symm.trans (hc1.trans h2'))
  have hc2_cell : C₀.comp i hi1 hin d c_j hdc =
      C₀.degen i hi1 hin (C₀.face i hi1 hin true c_j) := by
    have h1' : (fsObj C₀).comp i hi1 (C₀.ι (k + 2) d) (C₀.ι (k + 2) c_j) htx =
        C₀.ι (k + 2) (C₀.comp i hi1 hin d c_j hdc) :=
      fsObj_comp_ι C₀ i hi1 hin hdc htx
    have h2' : (fsObj C₀).face i hi1 true (C₀.ι (k + 2) c_j) =
        C₀.ι (k + 2) (C₀.degen i hi1 hin (C₀.face i hi1 hin true c_j)) := by
      rw [fsObj_face, fsFace_ι C₀ i hi1 hin true c_j]
    exact C₀.ι_injective (k + 2) (h1'.symm.trans (hc2.trans h2'))
  have hfj_cj : C₀.face j hj1 hjn α c_j = C₀.face j hj1 hjn α c :=
    C₀.face_degen_eq hj1 hjn α (C₀.face j hj1 hjn α c)
  rcases lt_or_gt_of_ne hji with hlt | hgt
  · refine Or.inl ⟨hlt, C₀.face j hj1 hjn α d, ?_⟩
    have hfe1 : C₀.face (i - 1) (by omega) (by omega) true (C₀.face j hj1 hjn α c) =
        C₀.face (i - 1) (by omega) (by omega) false (C₀.face j hj1 hjn α d) := by
      rw [← hfj_cj, ← C₀.face_face' hj1 hlt hin α true c_j,
        ← C₀.face_face' hj1 hlt hin α false d, hcd]
    have hfe2 : C₀.face (i - 1) (by omega) (by omega) true (C₀.face j hj1 hjn α d) =
        C₀.face (i - 1) (by omega) (by omega) false (C₀.face j hj1 hjn α c) := by
      rw [← hfj_cj, ← C₀.face_face' hj1 hlt hin α true d,
        ← C₀.face_face' hj1 hlt hin α false c_j, hdc]
    refine ⟨hfe1, hfe2, ?_, ?_⟩
    · have hfc := C₀.face_comp_lt' hj1 hlt hin α hcd (by rw [hfj_cj]; exact hfe1)
      rw [hc1_cell, C₀.face_degen_lt' hj1 hlt hin α (C₀.face i hi1 hin false c_j),
        C₀.face_face' hj1 hlt hin α false c_j] at hfc
      exact (C₀.comp_congr_cells (by omega) (by omega) hfj_cj.symm rfl hfe1 _).trans
        (hfc.symm.trans (congrArg (C₀.degen (i - 1) (by omega) (by omega))
          (congrArg (C₀.face (i - 1) (by omega) (by omega) false) hfj_cj)))
    · have hfc := C₀.face_comp_lt' hj1 hlt hin α hdc (by rw [hfj_cj]; exact hfe2)
      rw [hc2_cell, C₀.face_degen_lt' hj1 hlt hin α (C₀.face i hi1 hin true c_j),
        C₀.face_face' hj1 hlt hin α true c_j] at hfc
      exact (C₀.comp_congr_cells (by omega) (by omega) rfl hfj_cj.symm hfe2 _).trans
        (hfc.symm.trans (congrArg (C₀.degen (i - 1) (by omega) (by omega))
          (congrArg (C₀.face (i - 1) (by omega) (by omega) true) hfj_cj)))
  · refine Or.inr ⟨hgt, C₀.face j hj1 hjn α d, ?_⟩
    have hfe1 : C₀.face i hi1 (by omega) true (C₀.face j hj1 hjn α c) =
        C₀.face i hi1 (by omega) false (C₀.face j hj1 hjn α d) := by
      rw [← hfj_cj, C₀.face_face' hi1 hgt hjn true α c_j,
        C₀.face_face' hi1 hgt hjn false α d, hcd]
    have hfe2 : C₀.face i hi1 (by omega) true (C₀.face j hj1 hjn α d) =
        C₀.face i hi1 (by omega) false (C₀.face j hj1 hjn α c) := by
      rw [← hfj_cj, C₀.face_face' hi1 hgt hjn true α d,
        C₀.face_face' hi1 hgt hjn false α c_j, hdc]
    refine ⟨hfe1, hfe2, ?_, ?_⟩
    · have hfc := C₀.face_comp_gt' hi1 hgt hjn α hcd (by rw [hfj_cj]; exact hfe1)
      rw [hc1_cell, C₀.face_degen_gt' hi1 hgt hjn α (C₀.face i hi1 hin false c_j),
        ← C₀.face_face' hi1 hgt hjn false α c_j] at hfc
      exact (C₀.comp_congr_cells hi1 (by omega) hfj_cj.symm rfl hfe1 _).trans
        (hfc.symm.trans (congrArg (C₀.degen i hi1 (by omega))
          (congrArg (C₀.face i hi1 (by omega) false) hfj_cj)))
    · have hfc := C₀.face_comp_gt' hi1 hgt hjn α hdc (by rw [hfj_cj]; exact hfe2)
      rw [hc2_cell, C₀.face_degen_gt' hi1 hgt hjn α (C₀.face i hi1 hin true c_j),
        ← C₀.face_face' hi1 hgt hjn true α c_j] at hfc
      exact (C₀.comp_congr_cells hi1 (by omega) rfl hfj_cj.symm hfe2 _).trans
        (hfc.symm.trans (congrArg (C₀.degen i hi1 (by omega))
          (congrArg (C₀.face i hi1 (by omega) true) hfj_cj)))

/-- Single-set cubical $(\omega, p)$-category `FSGInv.obj C` associated to
`C : ClassCubOmegaInvCat.{u} p` (`T:EquivSinSetClassConnInv`). -/
noncomputable def fsgInvObj (p : ℕ) (C : ClassCubOmegaInvCat.{u} p) :
    SingleSetCubOmegaInvCat p (fsCell C.toClassCubOmegaCat) where
  toSingleSetCubOmegaConnCat := fsgObj C.toClassCubOmegaConnCat
  isOmegaP' n hpn i hi1 hin {x} hx hshell := by
    let C₀ := C.toClassCubOmegaCat
    let c : C₀.Cell n := etaInvMapCell C₀ n ⟨x, hx⟩
    have hc_ι : C₀.ι n c = x := congrArg Subtype.val (etaHom_etaInv C₀ n ⟨x, hx⟩)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    cases m with
    | zero =>
      obtain rfl : i = 1 := by omega
      obtain ⟨b, hb⟩ := C.isOmegaP.1 (by omega) c
      exact ⟨C₀.ι 1 b, hc_ι ▸ fsgObj_isRiInvPair_of_class C.toClassCubOmegaConnCat
        (le_refl 1) (le_refl 1) hb⟩
    | succ k =>
      have hx_c : (fsgObj C.toClassCubOmegaConnCat).toSingleSetCubOmegaCat.IsFixedAbove (k + 2)
          (C₀.ι (k + 2) c) := by
        rw [hc_ι]; exact hx
      have hshell_c : C.toClassCubOmegaConnCatBase.HasRiInvShell hi1 hin c := by
        refine ⟨fun j hj1 hji α ↦ ?_, fun j hji hjn α ↦ ?_⟩
        · have hinv : (fsgObj C.toClassCubOmegaConnCat).toSingleSetCubOmegaConnCatBase.IsRiInv i hi1
              ((fsgObj C.toClassCubOmegaConnCat).toSingleSetCubOmegaCat.face j hj1 α
                (C₀.ι (k + 2) c)) := by
            rw [hc_ι]; exact hshell j hj1 (by omega) (by omega) α
          rcases fsg_class_face_inv_of_shell C.toClassCubOmegaConnCat hi1 hin hj1 (by omega)
              (by omega) α hx_c hinv with ⟨_, h⟩ | ⟨hgt, _⟩
          · exact h
          · omega
        · have hinv : (fsgObj C.toClassCubOmegaConnCat).toSingleSetCubOmegaConnCatBase.IsRiInv i hi1
              ((fsgObj C.toClassCubOmegaConnCat).toSingleSetCubOmegaCat.face j (by omega) α
                (C₀.ι (k + 2) c)) := by
            rw [hc_ι]; exact hshell j (by omega) hjn (by omega) α
          rcases fsg_class_face_inv_of_shell C.toClassCubOmegaConnCat hi1 hin (by omega) hjn
              (by omega) α hx_c hinv with ⟨hlt, _⟩ | ⟨_, h⟩
          · omega
          · exact h
      obtain ⟨b, hb⟩ := C.isOmegaP.2 k hpn i hi1 hin c hshell_c
      exact ⟨C₀.ι (k + 2) b, hc_ι ▸ fsgObj_isRiInvPair_of_class C.toClassCubOmegaConnCat
        hi1 hin hb⟩

/-- The functor $F_{\mathrm{S}}^\Gamma : \CubCatG{(\omega,p)} \to \SinCatG{(\omega,p)}$
(`T:EquivSinSetClassConnInv`). -/
noncomputable def FSGInv (p : ℕ) :
    ClassCubOmegaInvCat.{u} p ⥤ SingleSetCubOmegaInvCat.Obj.{u} p where
  obj C := ⟨fsCell C.toClassCubOmegaCat, fsgInvObj p C⟩
  map F := fsgMap F
  map_id C := SingleSetCubOmegaConnCat.Morphism.ext (funext fun x ↦ by
    obtain ⟨n, _, a, rfl⟩ := C.exists_rep_above x 0; exact fsMap_ι (𝟙 C.toClassCubOmegaCat) n a)
  map_comp {C D E} F G := SingleSetCubOmegaConnCat.Morphism.ext (funext fun x ↦ by
    obtain ⟨n, _, a, rfl⟩ := C.exists_rep_above x 0
    change (fsMap (F ≫ G).toMorphism).toFun (C.ι n a) =
      (fsMap G.toMorphism).toFun ((fsMap F.toMorphism).toFun (C.ι n a))
    rw [fsMap_ι, fsMap_ι, fsMap_ι]; rfl)

/-- Natural isomorphism $\mu : F_{\mathrm{S}}^\Gamma \circ F_{\mathrm{C}}^\Gamma \Rightarrow
\mathrm{id}$ on $(\omega,p)$-categories (`T:EquivSinSetClassConnInv`). -/
noncomputable def natIsoFSGInvFCGInvId (p : ℕ) :
    FCGInv p ⋙ FSGInv p ≅ 𝟭 (SingleSetCubOmegaInvCat.Obj.{u} p) :=
  NatIso.ofComponents
    (fun A ↦
      { hom := muConnHom ⟨A.Carrier, A.str.toSingleSetCubOmegaConnCat⟩
        inv := muConnInv ⟨A.Carrier, A.str.toSingleSetCubOmegaConnCat⟩
        hom_inv_id := muConnInv_muConnHom ⟨A.Carrier, A.str.toSingleSetCubOmegaConnCat⟩
        inv_hom_id := muConnHom_muConnInv ⟨A.Carrier, A.str.toSingleSetCubOmegaConnCat⟩ })
    (fun {X Y} (f : X ⟶ Y) ↦ muConnHom_naturality
      (A := ⟨X.Carrier, X.str.toSingleSetCubOmegaConnCat⟩)
      (B := ⟨Y.Carrier, Y.str.toSingleSetCubOmegaConnCat⟩) f)

/-- Natural isomorphism $\eta : \mathrm{id} \Rightarrow F_{\mathrm{C}}^\Gamma \circ
F_{\mathrm{S}}^\Gamma$ on $(\omega,p)$-categories (`T:EquivSinSetClassConnInv`). -/
noncomputable def natIsoIdFCGInvFSGInv (p : ℕ) :
    𝟭 (ClassCubOmegaInvCat.{u} p) ≅ FSGInv p ⋙ FCGInv p :=
  NatIso.ofComponents
    (fun C ↦
      { hom := etaConnHom C.toClassCubOmegaConnCat
        inv := etaConnInv C.toClassCubOmegaConnCat
        hom_inv_id := etaConnInv_comp_etaConnHom C.toClassCubOmegaConnCat
        inv_hom_id := etaConnHom_comp_etaConnInv C.toClassCubOmegaConnCat })
    (fun F ↦ etaConnHom_naturality F)

/-- Equivalence of categories $\SinCatG{(\omega,p)} \simeq \CubCatG{(\omega,p)}$ between
single-set and classical cubical $(\omega, p)$-categories (`T:EquivSinSetClassConnInv`). -/
noncomputable def equivSinSetClassConnInv (p : ℕ) :
    SingleSetCubOmegaInvCat.Obj.{u} p ≌ ClassCubOmegaInvCat.{u} p where
  functor := FCGInv p
  inverse := FSGInv p
  unitIso := (natIsoFSGInvFCGInvId p).symm
  counitIso := (natIsoIdFCGInvFSGInv p).symm
  functor_unitIso_comp A := by
    apply ClassCubOmegaConnCat.Morphism.ext
    funext n x
    apply Subtype.ext
    let A' : SingleSetCubOmegaConnCat.Obj.{u} := ⟨A.Carrier, A.str.toSingleSetCubOmegaConnCat⟩
    let A₀ : SingleSetCubOmegaCat.Obj.{u} := ⟨A.Carrier, A.str.toSingleSetCubOmegaCat⟩
    let x' : (FCG.obj A').Cell n := x
    let x₀ : (FC.obj A₀).Cell n := ⟨x.1, x.2⟩
    have hcell : (⟨((FCG.map (muConnInv A')).mapCell n x').1,
        ((FCG.map (muConnInv A')).mapCell n x').2⟩ :
          (fcObj (fsObj (FC.obj A₀))).Cell n) = (etaHom (FC.obj A₀)).mapCell n x₀ := by
      apply Subtype.ext
      rw [FCG_map_mapCell, etaHom_mapCell_val]
      exact muConnInv_apply_eq_ι A' x.1 n x.2
    change (etaInvMapCell (FC.obj A₀) n
      ⟨((FCG.map (muConnInv A')).mapCell n x').1,
        ((FCG.map (muConnInv A')).mapCell n x').2⟩).1 = x₀.1
    rw [hcell, etaInv_etaHom (FC.obj A₀) n x₀]

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness: there exists a nontrivial single-set cubical $(\omega, 0)$-category
with connections (`SingleSetCubOmegaInvCat.Obj 0`) containing distinct cells with a nontrivial
composition. -/
theorem exists_nontrivial_singleSetCubOmegaInvCat :
    ∃ (A : SingleSetCubOmegaInvCat.Obj.{0} 0) (x y : A.Carrier)
      (h : A.str.Composable 1 (le_refl _) x y),
      x ≠ y ∧ A.str.comp 1 (le_refl _) x y h ≠ x ∧ A.str.comp 1 (le_refl _) x y h ≠ y := by
  obtain ⟨C, a, b, h, hne, hca, hcb⟩ := exists_nontrivial_classCubOmegaInvCat
  let A := (FSGInv 0).obj C
  have hcomp : A.str.Composable 1 (le_refl _) (C.ι 1 a) (C.ι 1 b) := by
    change (fsObj C.toClassCubOmegaCat).Composable 1 (le_refl _) _ _
    rw [fsObj_composable_iff, fsFace_ι C.toClassCubOmegaCat 1 (le_refl _) (le_refl _) true a,
      fsFace_ι C.toClassCubOmegaCat 1 (le_refl _) (le_refl _) false b, h]
  have hval : A.str.comp 1 (le_refl _) (C.ι 1 a) (C.ι 1 b) hcomp =
      C.ι 1 (C.comp 1 (le_refl _) (le_refl _) a b h) :=
    fsObj_comp_ι C.toClassCubOmegaCat 1 (le_refl _) (le_refl _) h hcomp
  refine ⟨A, C.ι 1 a, C.ι 1 b, hcomp, ?_, ?_, ?_⟩
  · intro heq; exact hne (C.ι_injective 1 heq)
  · intro heq; rw [hval] at heq; exact hca (C.ι_injective 1 heq)
  · intro heq; rw [hval] at heq; exact hcb (C.ι_injective 1 heq)

/-- Non-vacuity witness: there exists a nontrivial single-set cubical $\omega$-category with
connections (`SingleSetCubOmegaConnCat.Obj`) with distinct cells and nontrivial composition. -/
theorem exists_nontrivial_singleSetCubOmegaConnCat :
    ∃ (A : SingleSetCubOmegaConnCat.Obj.{0}) (x y : A.Carrier)
      (h : A.str.Composable 1 (le_refl _) x y),
      x ≠ y ∧ A.str.comp 1 (le_refl _) x y h ≠ x ∧ A.str.comp 1 (le_refl _) x y h ≠ y := by
  obtain ⟨A, x, y, h, hxy, hx, hy⟩ := exists_nontrivial_singleSetCubOmegaInvCat
  exact ⟨⟨A.Carrier, A.str.toSingleSetCubOmegaConnCat⟩, x, y, h, hxy, hx, hy⟩

end Papers.arxiv_2401_10553
