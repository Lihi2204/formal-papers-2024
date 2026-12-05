module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peiyu Zhang, Yiwen Shi, Dajun Liu, Li Wang,
   Jiaqun Wei, "Quotients of extriangulated categories induced by selforthogonal subcategories",
   arXiv:2408.14098, https://arxiv.org/abs/2408.14098. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_14098/README.md.
-/

public import Papers.arxiv_2408_14098.Defs
import PaperLib.CategoryTheory.FinitelyPresentedFunctor.Basic

/-!
# Right Quotient Subcategories, Restricted Hom Functor, and Coherent Presentation

This module formalizes the first half of Section 4 of Peiyu Zhang, Yiwen Shi, Dajun Liu, Li Wang,
and Jiaqun Wei, *Quotients of extriangulated categories induced by selforthogonal subcategories*
(`arXiv:2408.14098`), on top of `CategoryTheory.Extriangulated.ExtriangulatedStructure`:

- the right admissible subcategory $\mathcal{X}^R_{\mathcal{V}}$ (`rightAdmissibleSubcat`) and
  the cosyzygy subcategory $\Omega^{-1}_{\mathcal{V}}\mathcal{X}$ (`cosyzygySubcat`), together
  with the inclusion $\Omega^{-1}_{\mathcal{V}}\mathcal{X} \subseteq \mathcal{X}^R_{\mathcal{V}}$
  (`cosyzygySubcat_le_rightAdmissibleSubcat`);
- the restricted Hom functor $\mathbb{K} : \mathcal{X}^R_{\mathcal{V}} \to
  \mathrm{Mod}\,\overline{\mathcal{X}}$ (`rightHomFunctorK`) and its descent
  $\mathbb{G} : \mathcal{X}^R_{\mathcal{V}} / [\Omega^{-1}_{\mathcal{V}}\mathcal{X}] \to
  \mathrm{Mod}\,\overline{\mathcal{X}}$ (`rightHomFunctorG_Mod`);
- Lemma 4.1: for any $\mathcal{V}$-coexact $\mathbb{E}$-triangle
  $X_1 \to X_0 \to A \dashrightarrow$ with $X_1, X_0 \in \mathcal{X}$, the Yoneda presentation
  $\mathrm{Hom}_{\overline{\mathcal{C}}}(-, X_1) \to
  \mathrm{Hom}_{\overline{\mathcal{C}}}(-, X_0) \to \mathbb{K}(A) \to 0$ is exact in
  $\mathrm{Mod}\,\overline{\mathcal{X}}$ (`rightHomFunctorK_exact`), so $\mathbb{K}(A)$ lies in
  $\mathrm{mod}\,\overline{\mathcal{X}}$ (`isFinitelyPresented_rightHomFunctorK_obj`), yielding
  the functor $\mathbb{G} : \mathcal{X}^R_{\mathcal{V}} / [\Omega^{-1}_{\mathcal{V}}\mathcal{X}]
  \to \mathrm{mod}\,\overline{\mathcal{X}}$ (`rightHomFunctorG`).

## Source correspondence

Corresponds to Section 4 (`lines 675--753`, including Lemma 4.1 `\label{lemma2}`) of
`main.tex` (`arXiv:2408.14098`). All results are proved under
standard Lean axioms.

## Source note

In `main.tex` (lines 682--683), $\mathcal{X}^R_{\mathcal{V}}$ is
described via $\mathcal{V}$-coexact $\mathbb{E}$-triangles $X_1 \to X_0 \to A \dashrightarrow$,
while the proofs of Theorem 4.2(2) (lines 802--805) and Theorem 4.2(3) (lines 855--856) also
require $\mathcal{V}$-exactness (`IsExactOn S V`). Both conditions are included in
`rightAdmissibleSubcat`; when $\mathcal{V} = \mathcal{I}(C)$, `IsExactOn` holds automatically.
-/

namespace Papers.arxiv_2408_14098

open CategoryTheory CategoryTheory.Extriangulated CategoryTheory.Limits Preadditive Opposite
open TauCeti ZeroObject

universe w v u

public section

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]

/-! ### Subcategories `X^R_V` and `Ω⁻¹_V X` -/

/-- The right admissible subcategory `X^R_V` consisting of objects `A` admitting an `𝔼`-triangle
`X₁ ⟶ X₀ ⟶ A` with `X₁, X₀ ∈ X` that is both `V`-coexact and `V`-exact.
Note: `main.tex` (lines 682--683) writes only `V`-coexactness in
the definition of `X^R_V`, while Theorem 4.2(2)--(3) (lines 802--805, 855--856) also apply
`V`-exactness (`IsExactOn S V`); when `V = injectiveSubcat S`, `IsExactOn` holds automatically. -/
@[expose]
def rightAdmissibleSubcat (S : ExtriangulatedStructure.{w} C) (V X : ObjectProperty C) :
    ObjectProperty C :=
  fun A ↦ ∃ (X₁ X₀ : C) (a : X₁ ⟶ X₀) (b : X₀ ⟶ A) (δ : S.EObj A X₁),
    X X₁ ∧ X X₀ ∧ IsCoexactOn S V a b δ ∧ IsExactOn S V a b δ

/-- Unfolding lemma for `rightAdmissibleSubcat`. -/
lemma rightAdmissibleSubcat_def (S : ExtriangulatedStructure.{w} C) (V X : ObjectProperty C)
    (A : C) :
    rightAdmissibleSubcat S V X A =
      ∃ (X₁ X₀ : C) (a : X₁ ⟶ X₀) (b : X₀ ⟶ A) (δ : S.EObj A X₁),
        X X₁ ∧ X X₀ ∧ IsCoexactOn S V a b δ ∧ IsExactOn S V a b δ :=
  rfl

/-- Membership characterization for `rightAdmissibleSubcat`. -/
@[simp]
lemma rightAdmissibleSubcat_iff (S : ExtriangulatedStructure.{w} C) (V X : ObjectProperty C)
    (A : C) :
    rightAdmissibleSubcat S V X A ↔
      ∃ (X₁ X₀ : C) (a : X₁ ⟶ X₀) (b : X₀ ⟶ A) (δ : S.EObj A X₁),
        X X₁ ∧ X X₀ ∧ IsCoexactOn S V a b δ ∧ IsExactOn S V a b δ :=
  Iff.rfl

/-- The cosyzygy subcategory `Ω⁻¹_V X` consisting of objects `B` admitting an `𝔼`-triangle
`X₀ ⟶ V₀ ⟶ B` with `X₀ ∈ X` and `x : X₀ ⟶ V₀` a left `V`-approximation of `X₀`. -/
@[expose]
def cosyzygySubcat (S : ExtriangulatedStructure.{w} C) (V X : ObjectProperty C) :
    ObjectProperty C :=
  fun B ↦ ∃ (X₀ V₀ : C) (x : X₀ ⟶ V₀) (y : V₀ ⟶ B) (δ : S.EObj B X₀),
    X X₀ ∧ S.IsETriangle x y δ ∧ IsLeftApproximation V x

/-- Unfolding lemma for `cosyzygySubcat`. -/
lemma cosyzygySubcat_def (S : ExtriangulatedStructure.{w} C) (V X : ObjectProperty C) (B : C) :
    cosyzygySubcat S V X B =
      ∃ (X₀ V₀ : C) (x : X₀ ⟶ V₀) (y : V₀ ⟶ B) (δ : S.EObj B X₀),
        X X₀ ∧ S.IsETriangle x y δ ∧ IsLeftApproximation V x :=
  rfl

/-- Membership characterization for `cosyzygySubcat`. -/
@[simp]
lemma cosyzygySubcat_iff (S : ExtriangulatedStructure.{w} C) (V X : ObjectProperty C) (B : C) :
    cosyzygySubcat S V X B ↔
      ∃ (X₀ V₀ : C) (x : X₀ ⟶ V₀) (y : V₀ ⟶ B) (δ : S.EObj B X₀),
        X X₀ ∧ S.IsETriangle x y δ ∧ IsLeftApproximation V x :=
  Iff.rfl

/-- Every object in `Ω⁻¹_V X` belongs to `X^R_V` when `X` is selforthogonal and `V ≤ X`. -/
theorem cosyzygySubcat_le_rightAdmissibleSubcat {S : ExtriangulatedStructure.{w} C}
    {V X : ObjectProperty C} (hX : IsSelforthogonal S X) (hVX : V ≤ X) :
    cosyzygySubcat S V X ≤ rightAdmissibleSubcat S V X := by
  rintro B ⟨X₀, V₀, x, y, δ, hX₀, htri, hx⟩
  refine ⟨X₀, V₀, x, y, δ, hX₀, hVX V₀ hx.prop, ⟨htri, fun {W} hW f ↦ ?_⟩,
    isExactOn_of_isLeftApproximation htri hx⟩
  exact (htri.exists_comp_y_eq_iff f).mp (hX.ext_eq_zero (hVX W hW) hX₀ (S.pullback f δ))

/-! ### Private colimit helper -/

private noncomputable def isColimitCokernelCoforkOfPointwiseExact
    {D : Type u} [Category.{v} D] [Preadditive D]
    {X₁ X₀ : D} {f : X₁ ⟶ X₀} {F : Dᵒᵖ ⥤ AddCommGrpCat.{v}}
    (p : preadditiveYoneda.obj X₀ ⟶ F) (w : preadditiveYoneda.map f ≫ p = 0)
    (hsurj : ∀ (z : D) (y : F.obj (op z)), ∃ u : z ⟶ X₀, p.app (op z) u = y)
    (hexact : ∀ (z : D) (u : z ⟶ X₀), p.app (op z) u = 0 → ∃ v : z ⟶ X₁, v ≫ f = u) :
    IsColimit (CokernelCofork.ofπ p w) := by
  have hwd : ∀ {Z : ModCat D} (s : preadditiveYoneda.obj X₀ ⟶ Z)
      (_ : preadditiveYoneda.map f ≫ s = 0) (z : Dᵒᵖ) {u₁ u₂ : z.unop ⟶ X₀},
      p.app z u₁ = p.app z u₂ → s.app z u₁ = s.app z u₂ := by
    intro Z s hs z u₁ u₂ hu
    let u₁' : (preadditiveYoneda.obj X₀).obj z := u₁
    let u₂' : (preadditiveYoneda.obj X₀).obj z := u₂
    have h0 : p.app z (u₁' - u₂') = 0 := by
      change (p.app z).hom (u₁' - u₂') = 0
      rw [map_sub]
      exact sub_eq_zero.mpr hu
    obtain ⟨v, hv⟩ := hexact z.unop (u₁ - u₂) h0
    have hcomp : s.app z (v ≫ f : z.unop ⟶ X₀) = 0 := by
      have hnat := congrArg (fun α ↦ α.app z (v : (preadditiveYoneda.obj X₁).obj z)) hs
      have hcomp' : (preadditiveYoneda.map f ≫ s).app z v =
          s.app z (v ≫ f : z.unop ⟶ X₀) := rfl
      rw [hcomp'] at hnat
      exact hnat
    have hv' : (v ≫ f : z.unop ⟶ X₀) = u₁' - u₂' := hv
    rw [hv'] at hcomp
    have hsub : (s.app z).hom (u₁' - u₂') = s.app z u₁' - s.app z u₂' := map_sub _ _ _
    exact sub_eq_zero.mp (hsub.symm.trans hcomp)
  refine CokernelCofork.IsColimit.ofπ p w
    (fun {Z} s hs ↦
      { app := fun z ↦
          let choosePre (y : F.obj z) : z.unop ⟶ X₀ := (hsurj z.unop y).choose
          have hchoose (y : F.obj z) : p.app z (choosePre y) = y :=
            (hsurj z.unop y).choose_spec
          AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun y ↦ s.app z (choosePre y))
            (fun y₁ y₂ ↦ by
              let c₁ : (preadditiveYoneda.obj X₀).obj z := choosePre y₁
              let c₂ : (preadditiveYoneda.obj X₀).obj z := choosePre y₂
              have hp : p.app z (choosePre (y₁ + y₂)) = p.app z (c₁ + c₂) := by
                change (p.app z).hom (choosePre (y₁ + y₂)) = (p.app z).hom (c₁ + c₂)
                rw [map_add]
                dsimp [c₁, c₂]
                rw [hchoose, hchoose, hchoose]
              have heq := hwd s hs z hp
              have hadd : (s.app z).hom (c₁ + c₂) = s.app z c₁ + s.app z c₂ := map_add _ _ _
              exact heq.trans hadd))
        naturality := fun {z w'} g ↦ by
          ext y
          obtain ⟨u, rfl⟩ := hsurj z.unop y
          let choosePreZ (a : F.obj z) : z.unop ⟶ X₀ := (hsurj z.unop a).choose
          let choosePreW (a : F.obj w') : w'.unop ⟶ X₀ := (hsurj w'.unop a).choose
          have hchooseZ (a : F.obj z) : p.app z (choosePreZ a) = a :=
            (hsurj z.unop a).choose_spec
          have hchooseW (a : F.obj w') : p.app w' (choosePreW a) = a :=
            (hsurj w'.unop a).choose_spec
          have hnat_p := congrArg (fun α ↦ α u) (p.naturality g)
          change ((preadditiveYoneda.obj X₀).map g ≫ p.app w') u =
            (p.app z ≫ F.map g) u at hnat_p
          have hp1 : ((preadditiveYoneda.obj X₀).map g ≫ p.app w') u =
              p.app w' (g.unop ≫ u) := rfl
          have hp2 : (p.app z ≫ F.map g) u = F.map g (p.app z u) := rfl
          rw [hp1, hp2] at hnat_p
          have hpW : p.app w' (choosePreW (F.map g (p.app z u))) =
              p.app w' (g.unop ≫ u) := (hchooseW _).trans hnat_p.symm
          have hnat_s := congrArg (fun α ↦ α u) (s.naturality g)
          change ((preadditiveYoneda.obj X₀).map g ≫ s.app w') u =
            (s.app z ≫ Z.map g) u at hnat_s
          have hs1 : ((preadditiveYoneda.obj X₀).map g ≫ s.app w') u =
              s.app w' (g.unop ≫ u) := rfl
          have hs2 : (s.app z ≫ Z.map g) u = Z.map g (s.app z u) := rfl
          rw [hs1, hs2] at hnat_s
          change s.app w' (choosePreW (F.map g (p.app z u))) =
            Z.map g (s.app z (choosePreZ (p.app z u)))
          rw [hwd s hs w' hpW, hwd s hs z (hchooseZ _)]
          exact hnat_s })
    (fun {Z} s hs ↦ by
      ext z (u : z.unop ⟶ X₀)
      exact hwd s hs z ((hsurj z.unop (p.app z u)).choose_spec))
    (fun {Z} s hs m hm ↦ by
      ext z y
      obtain ⟨u, rfl⟩ := hsurj z.unop y
      have h1 := congrArg (fun α ↦ α.app z u) hm
      have h2 : (p ≫ m).app z u = m.app z (p.app z u) := rfl
      rw [h2] at h1
      rw [h1]
      exact (hwd s hs z ((hsurj z.unop (p.app z u)).choose_spec)).symm)

/-! ### The restricted Hom functor `K` and induced functor `G` -/

/-- Pre-quotient contravariant Hom functor `Xᵒᵖ ⥤ AddCommGrpCat` into `C / [V]`. -/
@[expose]
noncomputable def rightHomFunctorKObjPre (V X : ObjectProperty C) (A : C) :
    (X.FullSubcategory)ᵒᵖ ⥤ AddCommGrpCat.{v} where
  obj x := AddCommGrpCat.of ((quotientFunctor V).obj x.unop.obj ⟶ (quotientFunctor V).obj A)
  map f := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (fun h ↦ (quotientFunctor V).map f.unop.hom ≫ h)
      (fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _))
  map_id x := by
    ext h
    simp
  map_comp f g := by
    ext h
    simp

/-- Additivity of `rightHomFunctorKObjPre`. -/
instance instAdditiveRightHomFunctorKObjPre (V X : ObjectProperty C) (A : C) :
    (rightHomFunctorKObjPre V X A).Additive where
  map_add {x y f g} := by
    ext (h : (quotientFunctor V).obj x.unop.obj ⟶ (quotientFunctor V).obj A)
    change (quotientFunctor V).map (f.unop.hom + g.unop.hom) ≫ h =
      (quotientFunctor V).map f.unop.hom ≫ h + (quotientFunctor V).map g.unop.hom ≫ h
    rw [(quotientFunctor V).map_add, Preadditive.add_comp]

omit [HasZeroObject C] [HasBinaryBiproducts C] in
/-- The ideal `(subcatProp V X).factorIdeal` lies in the kernel ideal of
`rightHomFunctorKObjPre`. -/
lemma subcatFactorIdeal_le_rightHomFunctorKObjPre_kerIdeal (V X : ObjectProperty C) (A : C) :
    (subcatProp V X).factorIdeal ≤ (rightHomFunctorKObjPre V X A).rightOp.kerIdeal := by
  intro x y f hf
  rw [Functor.mem_kerIdeal_hom]
  have hmap : (rightHomFunctorKObjPre V X A).map f.op = 0 := by
    ext (h : (quotientFunctor V).obj y.obj ⟶ (quotientFunctor V).obj A)
    have hfV : f.hom ∈ V.factorIdeal.hom x.obj y.obj :=
      mem_factorIdeal_of_mem_subcatFactorIdeal hf
    have hzero : (quotientFunctor V).map f.hom = 0 :=
      (V.factorIdeal.quotientFunctor_map_eq_zero_iff).mpr hfV
    change (quotientFunctor V).map f.hom ≫ h = 0
    rw [hzero, zero_comp]
  exact Quiver.Hom.unop_inj (by simpa using hmap)

/-- Underlying object functor `K(A) : (X / [V])ᵒᵖ ⥤ AddCommGrpCat` for `A : C`. -/
@[expose]
noncomputable def rightHomFunctorKObj (V X : ObjectProperty C) (A : C) :
    ModCat (stableQuotient V X) :=
  ((subcatProp V X).factorIdeal.lift (rightHomFunctorKObjPre V X A).rightOp
    (subcatFactorIdeal_le_rightHomFunctorKObjPre_kerIdeal V X A)).leftOp

/-- The restricted Hom functor `K : X^R_V ⥤ Mod (X / [V])` sending `A ∈ X^R_V` to
`Hom_{C/[V]}(-, A)|_{\overline{X}}`. -/
@[expose]
noncomputable def rightHomFunctorK (S : ExtriangulatedStructure.{w} C) (V X : ObjectProperty C) :
    (rightAdmissibleSubcat S V X).FullSubcategory ⥤ ModCat (stableQuotient V X) where
  obj A := rightHomFunctorKObj V X A.obj
  map {A B} u :=
    { app := fun x ↦ AddCommGrpCat.ofHom
        (AddMonoidHom.mk'
          (fun (h : (quotientFunctor V).obj x.unop.as.obj ⟶ (quotientFunctor V).obj A.obj) ↦
            h ≫ (quotientFunctor V).map u.hom)
          (fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _))
      naturality := fun {x y} f ↦ by
        obtain ⟨x₀⟩ := x
        obtain ⟨y₀⟩ := y
        obtain ⟨x₁⟩ := x₀
        obtain ⟨y₁⟩ := y₀
        obtain ⟨g, hg⟩ := (stableQuotientFunctor V X).map_surjective f.unop
        have hfop : f = ((stableQuotientFunctor V X).map g).op := by
          rw [hg]
          rfl
        rw [hfop]
        ext (h : (quotientFunctor V).obj x₁.obj ⟶ (quotientFunctor V).obj A.obj)
        change ((quotientFunctor V).map g.hom ≫ h) ≫ (quotientFunctor V).map u.hom =
          (quotientFunctor V).map g.hom ≫ (h ≫ (quotientFunctor V).map u.hom)
        rw [Category.assoc] }
  map_id A := by
    ext x (h : (quotientFunctor V).obj x.unop.as.obj ⟶ (quotientFunctor V).obj A.obj)
    change h ≫ (quotientFunctor V).map (𝟙 A.obj) = h
    simp
  map_comp {A B D} u w := by
    ext x (h : (quotientFunctor V).obj x.unop.as.obj ⟶ (quotientFunctor V).obj A.obj)
    change h ≫ (quotientFunctor V).map (u.hom ≫ w.hom) =
      (h ≫ (quotientFunctor V).map u.hom) ≫ (quotientFunctor V).map w.hom
    simp [Category.assoc]

/-- Additivity of `rightHomFunctorK`. -/
noncomputable instance instAdditiveRightHomFunctorK (S : ExtriangulatedStructure.{w} C)
    (V X : ObjectProperty C) : (rightHomFunctorK S V X).Additive where
  map_add {A B u w} := by
    ext x (h : (quotientFunctor V).obj x.unop.as.obj ⟶ (quotientFunctor V).obj A.obj)
    change h ≫ (quotientFunctor V).map (u.hom + w.hom) =
      h ≫ (quotientFunctor V).map u.hom + h ≫ (quotientFunctor V).map w.hom
    rw [(quotientFunctor V).map_add, Preadditive.comp_add]

/-- Object action of `rightHomFunctorK` at `x : stableQuotient V X`. -/
lemma rightHomFunctorK_obj_obj (S : ExtriangulatedStructure.{w} C) (V X : ObjectProperty C)
    (A : (rightAdmissibleSubcat S V X).FullSubcategory) (x : stableQuotient V X) :
    ((rightHomFunctorK S V X).obj A).obj (op x) =
      AddCommGrpCat.of ((quotientFunctor V).obj x.as.obj ⟶ (quotientFunctor V).obj A.obj) :=
  rfl

/-- Morphism action of `(rightHomFunctorK S V X).obj A` on `stableQuotientFunctor V X`. -/
lemma rightHomFunctorK_obj_map (S : ExtriangulatedStructure.{w} C) (V X : ObjectProperty C)
    (A : (rightAdmissibleSubcat S V X).FullSubcategory) {x y : X.FullSubcategory} (g : x ⟶ y)
    (h : (quotientFunctor V).obj y.obj ⟶ (quotientFunctor V).obj A.obj) :
    ((rightHomFunctorK S V X).obj A).map ((stableQuotientFunctor V X).map g).op h =
      (quotientFunctor V).map g.hom ≫ h :=
  rfl

/-- Component formula for `(rightHomFunctorK S V X).map u`. -/
lemma rightHomFunctorK_map_app (S : ExtriangulatedStructure.{w} C) (V X : ObjectProperty C)
    {A B : (rightAdmissibleSubcat S V X).FullSubcategory} (u : A ⟶ B)
    (x : stableQuotient V X)
    (h : (quotientFunctor V).obj x.as.obj ⟶ (quotientFunctor V).obj A.obj) :
    ((rightHomFunctorK S V X).map u).app (op x) h = h ≫ (quotientFunctor V).map u.hom :=
  rfl

/-- The Yoneda natural transformation `Hom_{X/[V]}(-, X₀) ⟶ K(A)` induced by `b : X₀ ⟶ A`. -/
noncomputable def rightHomYonedaPi (S : ExtriangulatedStructure.{w} C) (V X : ObjectProperty C)
    (A : (rightAdmissibleSubcat S V X).FullSubcategory)
    {X₀ : C} (hX₀ : X X₀) (b : X₀ ⟶ A.obj) :
    preadditiveYoneda.obj ((stableQuotientFunctor V X).obj ⟨X₀, hX₀⟩) ⟶
      (rightHomFunctorK S V X).obj A where
  app z := AddCommGrpCat.ofHom
    (AddMonoidHom.mk'
      (fun (u : z.unop ⟶ (stableQuotientFunctor V X).obj ⟨X₀, hX₀⟩) ↦
        ((rightHomFunctorK S V X).obj A).map u.op
          ((quotientFunctor V).map b :
            ((rightHomFunctorK S V X).obj A).obj
              (op ((stableQuotientFunctor V X).obj ⟨X₀, hX₀⟩))))
      (fun u₁ u₂ ↦ by
        obtain ⟨z₀⟩ := z
        obtain ⟨z₁⟩ := z₀
        obtain ⟨u₁', hu₁⟩ := (stableQuotientFunctor V X).map_surjective u₁
        obtain ⟨u₂', hu₂⟩ := (stableQuotientFunctor V X).map_surjective u₂
        have hu12 : u₁ + u₂ = (stableQuotientFunctor V X).map (u₁' + u₂') := by
          have hadd' : (stableQuotientFunctor V X).map (u₁' + u₂') =
              (stableQuotientFunctor V X).map u₁' + (stableQuotientFunctor V X).map u₂' :=
            (stableQuotientFunctor V X).map_add
          rw [hadd', hu₁, hu₂]
          rfl
        have heq1 : ((rightHomFunctorK S V X).obj A).map (u₁ + u₂).op
              ((quotientFunctor V).map b :
                ((rightHomFunctorK S V X).obj A).obj
                  (op ((stableQuotientFunctor V X).obj ⟨X₀, hX₀⟩))) =
            ((rightHomFunctorK S V X).obj A).map
              ((stableQuotientFunctor V X).map (u₁' + u₂')).op
              ((quotientFunctor V).map b) := by
          rw [hu12]
        have heq2 : ((rightHomFunctorK S V X).obj A).map u₁.op ((quotientFunctor V).map b) =
            ((rightHomFunctorK S V X).obj A).map ((stableQuotientFunctor V X).map u₁').op
              ((quotientFunctor V).map b) := by
          rw [← hu₁]
        have heq3 : ((rightHomFunctorK S V X).obj A).map u₂.op ((quotientFunctor V).map b) =
            ((rightHomFunctorK S V X).obj A).map ((stableQuotientFunctor V X).map u₂').op
              ((quotientFunctor V).map b) := by
          rw [← hu₂]
        change ((rightHomFunctorK S V X).obj A).map (u₁ + u₂).op ((quotientFunctor V).map b) =
          ((rightHomFunctorK S V X).obj A).map u₁.op ((quotientFunctor V).map b) +
            ((rightHomFunctorK S V X).obj A).map u₂.op ((quotientFunctor V).map b)
        rw [heq1, heq2, heq3, rightHomFunctorK_obj_map, rightHomFunctorK_obj_map,
          rightHomFunctorK_obj_map]
        have hadd : (u₁' + u₂').hom = u₁'.hom + u₂'.hom := rfl
        rw [hadd, (quotientFunctor V).map_add, Preadditive.add_comp]
        rfl))
  naturality {z w} g := by
    ext (u : z.unop ⟶ (stableQuotientFunctor V X).obj ⟨X₀, hX₀⟩)
    obtain ⟨z₀⟩ := z
    obtain ⟨w₀⟩ := w
    obtain ⟨z₁⟩ := z₀
    obtain ⟨w₁⟩ := w₀
    obtain ⟨g', hg'⟩ := (stableQuotientFunctor V X).map_surjective g.unop
    obtain ⟨u', hu'⟩ := (stableQuotientFunctor V X).map_surjective u
    have hcomp : g.unop ≫ u = (stableQuotientFunctor V X).map (g' ≫ u') := by
      rw [← hg', ← hu', (stableQuotientFunctor V X).map_comp]
    have hgop : g = ((stableQuotientFunctor V X).map g').op := by
      rw [hg']
      rfl
    have heq1 : ((rightHomFunctorK S V X).obj A).map (g.unop ≫ u).op
          ((quotientFunctor V).map b) =
        ((rightHomFunctorK S V X).obj A).map ((stableQuotientFunctor V X).map (g' ≫ u')).op
          ((quotientFunctor V).map b) := by
      rw [hcomp]
    have heq2 : ((rightHomFunctorK S V X).obj A).map g
          (((rightHomFunctorK S V X).obj A).map u.op ((quotientFunctor V).map b)) =
        ((rightHomFunctorK S V X).obj A).map ((stableQuotientFunctor V X).map g').op
          (((rightHomFunctorK S V X).obj A).map ((stableQuotientFunctor V X).map u').op
            ((quotientFunctor V).map b)) := by
      rw [← hu', hgop]
    change ((rightHomFunctorK S V X).obj A).map (g.unop ≫ u).op ((quotientFunctor V).map b) =
      ((rightHomFunctorK S V X).obj A).map g
        (((rightHomFunctorK S V X).obj A).map u.op ((quotientFunctor V).map b))
    rw [heq1, heq2, rightHomFunctorK_obj_map, rightHomFunctorK_obj_map, rightHomFunctorK_obj_map]
    have hhom : (g' ≫ u').hom = g'.hom ≫ u'.hom := rfl
    rw [hhom, (quotientFunctor V).map_comp, Category.assoc]

/-- Component formula for `rightHomYonedaPi` on `(stableQuotientFunctor V X).map g`. -/
@[simp]
lemma rightHomYonedaPi_app_map (S : ExtriangulatedStructure.{w} C) (V X : ObjectProperty C)
    (A : (rightAdmissibleSubcat S V X).FullSubcategory)
    {X₀ : C} (hX₀ : X X₀) (b : X₀ ⟶ A.obj)
    {z : X.FullSubcategory} (g : z ⟶ ⟨X₀, hX₀⟩) :
    (rightHomYonedaPi S V X A hX₀ b).app (op ((stableQuotientFunctor V X).obj z))
      ((stableQuotientFunctor V X).map g) =
      ((quotientFunctor V).map (g.hom ≫ b) :
        ((rightHomFunctorK S V X).obj A).obj (op ((stableQuotientFunctor V X).obj z))) := by
  have h1 : (rightHomYonedaPi S V X A hX₀ b).app (op ((stableQuotientFunctor V X).obj z))
      ((stableQuotientFunctor V X).map g) =
      ((rightHomFunctorK S V X).obj A).map ((stableQuotientFunctor V X).map g).op
        ((quotientFunctor V).map b) := rfl
  rw [h1, rightHomFunctorK_obj_map, ← (quotientFunctor V).map_comp]

/-- Vanishing criterion for `rightHomYonedaPi` on quotient morphisms. -/
lemma rightHomYonedaPi_app_map_eq_zero_iff (S : ExtriangulatedStructure.{w} C)
    (V X : ObjectProperty C) (A : (rightAdmissibleSubcat S V X).FullSubcategory)
    {X₀ : C} (hX₀ : X X₀) (b : X₀ ⟶ A.obj)
    {z : X.FullSubcategory} (g : z ⟶ ⟨X₀, hX₀⟩) :
    (rightHomYonedaPi S V X A hX₀ b).app (op ((stableQuotientFunctor V X).obj z))
      ((stableQuotientFunctor V X).map g) = 0 ↔
      (quotientFunctor V).map (g.hom ≫ b) = 0 := by
  rw [rightHomYonedaPi_app_map]
  rfl

/-- Postcomposing `rightHomYonedaPi` with `(rightHomFunctorK S V X).map u` equals
`rightHomYonedaPi` for `b ≫ u.hom`. -/
lemma rightHomYonedaPi_comp_map (S : ExtriangulatedStructure.{w} C) (V X : ObjectProperty C)
    {A B : (rightAdmissibleSubcat S V X).FullSubcategory} (u : A ⟶ B)
    {X₀ : C} (hX₀ : X X₀) (b : X₀ ⟶ A.obj) :
    rightHomYonedaPi S V X A hX₀ b ≫ (rightHomFunctorK S V X).map u =
      rightHomYonedaPi S V X B hX₀ (b ≫ u.hom) := by
  ext z v
  obtain ⟨z₀⟩ := z
  obtain ⟨z₁⟩ := z₀
  obtain ⟨g, rfl⟩ := (stableQuotientFunctor V X).map_surjective v
  change ((rightHomFunctorK S V X).map u).app (op ((stableQuotientFunctor V X).obj z₁))
      ((rightHomYonedaPi S V X A hX₀ b).app (op ((stableQuotientFunctor V X).obj z₁))
        ((stableQuotientFunctor V X).map g)) =
    (rightHomYonedaPi S V X B hX₀ (b ≫ u.hom)).app (op ((stableQuotientFunctor V X).obj z₁))
      ((stableQuotientFunctor V X).map g)
  rw [rightHomYonedaPi_app_map, rightHomYonedaPi_app_map, rightHomFunctorK_map_app,
    ← (quotientFunctor V).map_comp, Category.assoc]

/-- Precomposing `rightHomYonedaPi` with
`preadditiveYoneda.map ((stableQuotientFunctor V X).map g)` equals `rightHomYonedaPi` for
`g.hom ≫ b`. -/
lemma preadditiveYoneda_map_comp_rightHomYonedaPi (S : ExtriangulatedStructure.{w} C)
    (V X : ObjectProperty C) (A : (rightAdmissibleSubcat S V X).FullSubcategory)
    {X₀ X₁ : C} (hX₀ : X X₀) (hX₁ : X X₁)
    (g : (⟨X₁, hX₁⟩ : X.FullSubcategory) ⟶ ⟨X₀, hX₀⟩) (b : X₀ ⟶ A.obj) :
    preadditiveYoneda.map ((stableQuotientFunctor V X).map g) ≫ rightHomYonedaPi S V X A hX₀ b =
      rightHomYonedaPi S V X A hX₁ (g.hom ≫ b) := by
  ext z v
  obtain ⟨z₀⟩ := z
  obtain ⟨z₁⟩ := z₀
  obtain ⟨k, rfl⟩ := (stableQuotientFunctor V X).map_surjective v
  change (rightHomYonedaPi S V X A hX₀ b).app (op ((stableQuotientFunctor V X).obj z₁))
      ((stableQuotientFunctor V X).map k ≫ (stableQuotientFunctor V X).map g) =
    (rightHomYonedaPi S V X A hX₁ (g.hom ≫ b)).app (op ((stableQuotientFunctor V X).obj z₁))
      ((stableQuotientFunctor V X).map k)
  rw [← (stableQuotientFunctor V X).map_comp, rightHomYonedaPi_app_map, rightHomYonedaPi_app_map]
  change (quotientFunctor V).map ((k.hom ≫ g.hom) ≫ b) =
    (quotientFunctor V).map (k.hom ≫ g.hom ≫ b)
  rw [Category.assoc]

/-- For any `𝔼`-triangle `X₁ ⟶ X₀ ⟶ A` with `X₁ ∈ X` and `X` selforthogonal, the Yoneda map
`rightHomYonedaPi` is pointwise surjective. -/
lemma rightHomYonedaPi_app_surjective {S : ExtriangulatedStructure.{w} C} {V X : ObjectProperty C}
    (hX : IsSelforthogonal S X) (A : (rightAdmissibleSubcat S V X).FullSubcategory)
    {X₁ X₀ : C} (hX₁ : X X₁) (hX₀ : X X₀) {a : X₁ ⟶ X₀} {b : X₀ ⟶ A.obj}
    {δ : S.EObj A.obj X₁} (htri : S.IsETriangle a b δ)
    (z : stableQuotient V X) (y : ((rightHomFunctorK S V X).obj A).obj (op z)) :
    ∃ u : z ⟶ (stableQuotientFunctor V X).obj ⟨X₀, hX₀⟩,
      (rightHomYonedaPi S V X A hX₀ b).app (op z) u = y := by
  obtain ⟨z₀⟩ := z
  obtain ⟨f, hf⟩ := (quotientFunctor V).map_surjective
    (y : (quotientFunctor V).obj z₀.obj ⟶ (quotientFunctor V).obj A.obj)
  have hpull : S.pullback f δ = 0 := hX.ext_eq_zero z₀.property hX₁ (S.pullback f δ)
  obtain ⟨g, hg⟩ := (htri.exists_comp_y_eq_iff f).mp hpull
  let g' : z₀ ⟶ ⟨X₀, hX₀⟩ := ObjectProperty.homMk g
  have h1 := rightHomYonedaPi_app_map S V X A hX₀ b g'
  refine ⟨(stableQuotientFunctor V X).map g', h1.trans ?_⟩
  change (quotientFunctor V).map (g ≫ b) = y
  rw [hg, hf]

/-- `K(A)` is the zero functor whenever `A ∈ Ω⁻¹_V X` and `X` is selforthogonal. -/
theorem isZero_rightHomFunctorK_of_mem_cosyzygySubcat {S : ExtriangulatedStructure.{w} C}
    {V X : ObjectProperty C} (hX : IsSelforthogonal S X)
    {A : (rightAdmissibleSubcat S V X).FullSubcategory}
    (hA : cosyzygySubcat S V X A.obj) :
    IsZero ((rightHomFunctorK S V X).obj A) := by
  rw [Functor.isZero_iff]
  intro z
  rw [IsZero.iff_id_eq_zero]
  ext hbar
  obtain ⟨z₀⟩ := z
  obtain ⟨z₁⟩ := z₀
  obtain ⟨X₀, V₀, x, y, δ, hX₀, htri, hx⟩ := hA
  obtain ⟨f, hf⟩ := (quotientFunctor V).map_surjective
    (hbar : (quotientFunctor V).obj z₁.obj ⟶ (quotientFunctor V).obj A.obj)
  change hbar = 0
  rw [← hf]
  have hpull : S.pullback f δ = 0 := hX.ext_eq_zero z₁.property hX₀ (S.pullback f δ)
  obtain ⟨g, hg⟩ := (htri.exists_comp_y_eq_iff f).mp hpull
  rw [← hg, (quotientFunctor V).map_comp]
  have hgy : (quotientFunctor V).map y = 0 := by
    rw [V.factorIdeal.quotientFunctor_map_eq_zero_iff]
    simpa using V.comp_mem_factorIdeal hx.prop (𝟙 V₀) y
  change (quotientFunctor V).map g ≫ (quotientFunctor V).map y = 0
  rw [hgy, comp_zero]

/-- The ideal generated by `Ω⁻¹_V X` in `X^R_V` lies in the kernel ideal of `K`. -/
lemma cosyzygyFactorIdeal_le_rightHomFunctorK_kerIdeal
    {S : ExtriangulatedStructure.{w} C} {V X : ObjectProperty C} (hX : IsSelforthogonal S X) :
    (subcatProp (cosyzygySubcat S V X) (rightAdmissibleSubcat S V X)).factorIdeal ≤
      (rightHomFunctorK S V X).kerIdeal := by
  rw [ObjectProperty.factorIdeal_le_iff]
  intro A B J hJ i p
  rw [Functor.mem_kerIdeal_hom, Functor.map_comp]
  have hzero : IsZero ((rightHomFunctorK S V X).obj J) :=
    isZero_rightHomFunctorK_of_mem_cosyzygySubcat hX hJ
  rw [hzero.eq_of_tgt ((rightHomFunctorK S V X).map i) 0, zero_comp]

/-- The induced functor `G : X^R_V / [Ω⁻¹_V X] ⥤ Mod (X / [V])`. -/
@[expose]
noncomputable def rightHomFunctorG_Mod (S : ExtriangulatedStructure.{w} C)
    (V X : ObjectProperty C) (hX : IsSelforthogonal S X) :
    quotientCat (subcatProp (cosyzygySubcat S V X) (rightAdmissibleSubcat S V X)) ⥤
      ModCat (stableQuotient V X) :=
  (subcatProp (cosyzygySubcat S V X) (rightAdmissibleSubcat S V X)).factorIdeal.lift
    (rightHomFunctorK S V X) (cosyzygyFactorIdeal_le_rightHomFunctorK_kerIdeal hX)

/-- Compatibility `π' ⋙ G = K` into `Mod (X / [V])`. -/
theorem quotientFunctor_comp_rightHomFunctorG_Mod (S : ExtriangulatedStructure.{w} C)
    (V X : ObjectProperty C) (hX : IsSelforthogonal S X) :
    quotientFunctor (subcatProp (cosyzygySubcat S V X) (rightAdmissibleSubcat S V X)) ⋙
      rightHomFunctorG_Mod S V X hX = rightHomFunctorK S V X :=
  rfl

/-! ### Lemma 4.1: Coherent presentation of `K(A)` -/

/-- **Lemma 4.1**: For any `V`-coexact `𝔼`-triangle `X₁ ⟶ X₀ ⟶ A` with
`X₁, X₀ ∈ X`, the induced sequence
`Hom_{C/[V]}(-, X₁) ⟶ Hom_{C/[V]}(-, X₀) ⟶ K(A) ⟶ 0` is a cokernel presentation in
`Mod (X / [V])`. -/
noncomputable def rightHomFunctorK_exact {S : ExtriangulatedStructure.{w} C}
    {V X : ObjectProperty C} (hX : IsSelforthogonal S X) (hVX : V ≤ X)
    [V.Nonempty] [V.IsClosedUnderBinaryProducts]
    (A : (rightAdmissibleSubcat S V X).FullSubcategory)
    {X₁ X₀ : C} (hX₁ : X X₁) (hX₀ : X X₀)
    {a : X₁ ⟶ X₀} {b : X₀ ⟶ A.obj} {δ : S.EObj A.obj X₁}
    (hco : IsCoexactOn S V a b δ) :
    IsColimit (CokernelCofork.ofπ
      (f := preadditiveYoneda.map
        ((stableQuotientFunctor V X).map
          (ObjectProperty.homMk a : (⟨X₁, hX₁⟩ : X.FullSubcategory) ⟶ ⟨X₀, hX₀⟩)))
      (rightHomYonedaPi S V X A hX₀ b)
      (by
        rw [TauCeti.preadditiveYoneda_map_comp_eq_zero_iff, rightHomYonedaPi_app_map]
        have hab : (ObjectProperty.homMk a :
            (⟨X₁, hX₁⟩ : X.FullSubcategory) ⟶ ⟨X₀, hX₀⟩).hom ≫ b = 0 :=
          hco.isETriangle.comp_eq_zero
        change (quotientFunctor V).map
            ((ObjectProperty.homMk a :
              (⟨X₁, hX₁⟩ : X.FullSubcategory) ⟶ ⟨X₀, hX₀⟩).hom ≫ b) = 0
        rw [hab, Functor.map_zero])) := by
  let x₁ : X.FullSubcategory := ⟨X₁, hX₁⟩
  let x₀ : X.FullSubcategory := ⟨X₀, hX₀⟩
  let a' : x₁ ⟶ x₀ := ObjectProperty.homMk a
  let π := stableQuotientFunctor V X
  let p := rightHomYonedaPi S V X A hX₀ b
  refine isColimitCokernelCoforkOfPointwiseExact p _
    (fun z fbar ↦ rightHomYonedaPi_app_surjective hX A hX₁ hX₀ hco.isETriangle z fbar)
    (fun z u hu ↦ ?_)
  obtain ⟨c', hc'⟩ := π.map_surjective u
  rw [← hc'] at hu
  obtain ⟨z₀⟩ := z
  have hu' : (quotientFunctor V).map (c'.hom ≫ b) = 0 :=
    (rightHomYonedaPi_app_map_eq_zero_iff S V X A hX₀ b c').mp hu
  rw [V.factorIdeal.quotientFunctor_map_eq_zero_iff, V.mem_factorIdeal_iff,
    V.factorsThrough_iff] at hu'
  obtain ⟨V₀, hV₀, d, e, hde⟩ := hu'
  obtain ⟨f, hf⟩ := hco.exists_lift hV₀ e
  have hsub : (d ≫ f - c'.hom) ≫ b = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, hf, ← hde, sub_self]
  obtain ⟨g, hg⟩ := (hco.isETriangle.exists_comp_x_eq_iff _).mp hsub
  refine ⟨π.map (ObjectProperty.homMk (-g) : z₀ ⟶ x₁), ?_⟩
  rw [← hc', ← π.map_comp, (subcatProp V X).factorIdeal.quotientFunctor_map_eq_iff]
  have hdiff : (ObjectProperty.homMk (-g) : z₀ ⟶ x₁) ≫ a' - c' =
      (ObjectProperty.homMk (-(d ≫ f)) : z₀ ⟶ x₀) := by
    ext
    change (-g) ≫ a - c'.hom = -(d ≫ f)
    rw [Preadditive.neg_comp, hg]
    abel
  rw [hdiff]
  have hmem := ((subcatProp V X).factorIdeal.hom z₀ x₀).neg_mem
    (mem_subcatFactorIdeal_of_comp hVX hV₀ d f)
  have heq : -(ObjectProperty.homMk (d ≫ f) : z₀ ⟶ x₀) =
      (ObjectProperty.homMk (-(d ≫ f)) : z₀ ⟶ x₀) := rfl
  exact heq ▸ hmem

/-- **Lemma 4.1**: For every `A ∈ X^R_V`, `K(A)` is a finitely presented
(coherent) module over `X / [V]`. -/
theorem isFinitelyPresented_rightHomFunctorK_obj {S : ExtriangulatedStructure.{w} C}
    {V X : ObjectProperty C} (hX : IsSelforthogonal S X) (hVX : V ≤ X)
    [V.Nonempty] [V.IsClosedUnderBinaryProducts]
    (A : (rightAdmissibleSubcat S V X).FullSubcategory) :
    TauCeti.isFinitelyPresentedFunctor (stableQuotient V X)
      ((rightHomFunctorK S V X).obj A) := by
  obtain ⟨X₁, X₀, a, b, δ, hX₁, hX₀, hco, _⟩ := A.property
  exact TauCeti.isFinitelyPresentedFunctor_iff_exists_isColimit.mpr
    ⟨(stableQuotientFunctor V X).obj ⟨X₁, hX₁⟩,
      (stableQuotientFunctor V X).obj ⟨X₀, hX₀⟩,
      (stableQuotientFunctor V X).map (ObjectProperty.homMk a),
      rightHomYonedaPi S V X A hX₀ b,
      _,
      ⟨rightHomFunctorK_exact hX hVX A hX₁ hX₀ hco⟩⟩

/-- The restriction of `K : X^R_V ⥤ Mod (X / [V])` to coherent modules `mod (X / [V])`. -/
@[expose]
noncomputable def rightHomFunctorKMod {S : ExtriangulatedStructure.{w} C} {V X : ObjectProperty C}
    (hX : IsSelforthogonal S X) (hVX : V ≤ X)
    [V.Nonempty] [V.IsClosedUnderBinaryProducts] :
    (rightAdmissibleSubcat S V X).FullSubcategory ⥤ modCat (stableQuotient V X) :=
  (TauCeti.isFinitelyPresentedFunctor (stableQuotient V X)).lift (rightHomFunctorK S V X)
    (isFinitelyPresented_rightHomFunctorK_obj hX hVX)

/-- Additivity of `rightHomFunctorKMod`. -/
noncomputable instance instAdditiveRightHomFunctorKMod {S : ExtriangulatedStructure.{w} C}
    {V X : ObjectProperty C} (hX : IsSelforthogonal S X) (hVX : V ≤ X)
    [V.Nonempty] [V.IsClosedUnderBinaryProducts] :
    (rightHomFunctorKMod hX hVX).Additive where
  map_add {A B f g} := by
    apply ObjectProperty.hom_ext
    exact (rightHomFunctorK S V X).map_add

/-- The ideal generated by `Ω⁻¹_V X` in `X^R_V` lies in the kernel ideal of
`rightHomFunctorKMod`. -/
lemma cosyzygyFactorIdeal_le_rightHomFunctorKMod_kerIdeal
    {S : ExtriangulatedStructure.{w} C} {V X : ObjectProperty C}
    (hX : IsSelforthogonal S X) (hVX : V ≤ X)
    [V.Nonempty] [V.IsClosedUnderBinaryProducts] :
    (subcatProp (cosyzygySubcat S V X) (rightAdmissibleSubcat S V X)).factorIdeal ≤
      (rightHomFunctorKMod hX hVX).kerIdeal := by
  intro A B f hf
  rw [Functor.mem_kerIdeal_hom]
  apply ObjectProperty.hom_ext
  have hmem := TauCeti.MorphismIdeal.le_def.mp
    (cosyzygyFactorIdeal_le_rightHomFunctorK_kerIdeal hX) f hf
  exact (Functor.mem_kerIdeal_hom (rightHomFunctorK S V X)).mp hmem

/-- The functor `G : X^R_V / [Ω⁻¹_V X] ⥤ mod (X / [V])` induced by `K`. -/
@[expose]
noncomputable def rightHomFunctorG (S : ExtriangulatedStructure.{w} C) (V X : ObjectProperty C)
    (hX : IsSelforthogonal S X) (hVX : V ≤ X)
    [V.Nonempty] [V.IsClosedUnderBinaryProducts] :
    quotientCat (subcatProp (cosyzygySubcat S V X) (rightAdmissibleSubcat S V X)) ⥤
      modCat (stableQuotient V X) :=
  (subcatProp (cosyzygySubcat S V X) (rightAdmissibleSubcat S V X)).factorIdeal.lift
    (rightHomFunctorKMod hX hVX) (cosyzygyFactorIdeal_le_rightHomFunctorKMod_kerIdeal hX hVX)

/-- Additivity of `rightHomFunctorG`. -/
noncomputable instance instAdditiveRightHomFunctorG (S : ExtriangulatedStructure.{w} C)
    (V X : ObjectProperty C) (hX : IsSelforthogonal S X) (hVX : V ≤ X)
    [V.Nonempty] [V.IsClosedUnderBinaryProducts] :
    (rightHomFunctorG S V X hX hVX).Additive where
  map_add {A' B' f g} := by
    obtain ⟨f, rfl⟩ :=
      (quotientFunctor (subcatProp (cosyzygySubcat S V X)
        (rightAdmissibleSubcat S V X))).map_surjective f
    obtain ⟨g, rfl⟩ :=
      (quotientFunctor (subcatProp (cosyzygySubcat S V X)
        (rightAdmissibleSubcat S V X))).map_surjective g
    rw [← Functor.map_add]
    exact (rightHomFunctorKMod hX hVX).map_add

/-- Compatibility `π' ⋙ G = K` into `mod (X / [V])`. -/
theorem quotientFunctor_comp_rightHomFunctorG (S : ExtriangulatedStructure.{w} C)
    (V X : ObjectProperty C) (hX : IsSelforthogonal S X) (hVX : V ≤ X)
    [V.Nonempty] [V.IsClosedUnderBinaryProducts] :
    quotientFunctor (subcatProp (cosyzygySubcat S V X) (rightAdmissibleSubcat S V X)) ⋙
      rightHomFunctorG S V X hX hVX = rightHomFunctorKMod hX hVX :=
  rfl

/-- Underlying module functor of `(rightHomFunctorG S V X hX hVX).obj A'`. -/
lemma rightHomFunctorG_obj_obj (S : ExtriangulatedStructure.{w} C)
    (V X : ObjectProperty C) (hX : IsSelforthogonal S X) (hVX : V ≤ X)
    [V.Nonempty] [V.IsClosedUnderBinaryProducts]
    (A' : quotientCat (subcatProp (cosyzygySubcat S V X) (rightAdmissibleSubcat S V X))) :
    ((rightHomFunctorG S V X hX hVX).obj A').obj = (rightHomFunctorK S V X).obj A'.as :=
  rfl

/-- Underlying natural transformation of `(rightHomFunctorG S V X hX hVX).map (π'.map u)`. -/
lemma rightHomFunctorG_map_quotientFunctor_hom (S : ExtriangulatedStructure.{w} C)
    (V X : ObjectProperty C) (hX : IsSelforthogonal S X) (hVX : V ≤ X)
    [V.Nonempty] [V.IsClosedUnderBinaryProducts]
    {A B : (rightAdmissibleSubcat S V X).FullSubcategory} (u : A ⟶ B) :
    ((rightHomFunctorG S V X hX hVX).map
      ((quotientFunctor (subcatProp (cosyzygySubcat S V X)
        (rightAdmissibleSubcat S V X))).map u)).hom =
      (rightHomFunctorK S V X).map u :=
  rfl

end

end Papers.arxiv_2408_14098
