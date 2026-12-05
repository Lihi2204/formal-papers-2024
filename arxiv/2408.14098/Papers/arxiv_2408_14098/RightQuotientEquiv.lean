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

public import Papers.arxiv_2408_14098.RightQuotientBasic
import PaperLib.CategoryTheory.FinitelyPresentedFunctor.Basic

/-!
# Right Quotient Equivalence Theorem and Corollaries

This module formalizes the second half of Section 4 of Peiyu Zhang, Yiwen Shi, Dajun Liu, Li Wang,
and Jiaqun Wei, *Quotients of extriangulated categories induced by selforthogonal subcategories*
(`arXiv:2408.14098`), on top of `CategoryTheory.Extriangulated.ExtriangulatedStructure`:

- **Theorem 4.2** (`isEquivalence_rightHomFunctorG`): for a selforthogonal
  subcategory $\mathcal{X}$ and a strongly covariantly finite subcategory $\mathcal{V} \subseteq
  \mathcal{X}$ closed under finite direct sums, the functor
  $\mathbb{G} : \mathcal{X}^R_{\mathcal{V}} / [\Omega^{-1}_{\mathcal{V}}\mathcal{X}]
  \xrightarrow{\sim} \mathrm{mod}\,\overline{\mathcal{X}}$ is an equivalence of categories.
- **Corollary 4.3 (`lines 866--881`)** (`cosyzygySubcat_eq_setOf_hom_zero`):
  $\Omega^{-1}_{\mathcal{V}}\mathcal{X} = \{ A \in \mathcal{X}^R_{\mathcal{V}} \mid
  \mathrm{Hom}_{\mathcal{C}/[\mathcal{V}]}(\mathcal{X}, A) = 0 \}$ (keeping closure of
  $\Omega^{-1}_{\mathcal{V}}\mathcal{X}$ under retracts explicit, as omitted in the source).
- **Corollary 4.4 (Specialization to injectives, `[ZZ1, Theorem 3.13]`, `lines 886--889`)**
  (`rightAdmissibleSubcat_injectiveSubcat_iff`, `isEquivalence_rightHomFunctorG_injectiveSubcat`):
  when $\mathcal{V} = \mathcal{I}(\mathcal{C})$, $\mathcal{V}$-exactness holds automatically and
  $\mathcal{X}^R_{\mathcal{I}} / [\Omega^{-1}_{\mathcal{I}}\mathcal{X}] \simeq
  \mathrm{mod}\,(\mathcal{X}/[\mathcal{I}])$.

## Source correspondence

Corresponds to Section 4 (`lines 757--889`) and Theorem 1.1(2) (`\label{Th0}`, `lines 129--135`)
of `main.tex` (`arXiv:2408.14098`). All results are proved under
standard Lean axioms.
-/

namespace Papers.arxiv_2408_14098

open CategoryTheory CategoryTheory.Extriangulated CategoryTheory.Limits Preadditive Opposite
open TauCeti ZeroObject

universe w v u

public section

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]

/-! ### Theorem 4.2: Equivalence `X^R_V / [Ω⁻¹_V X] ≃ mod (X / [V])` -/

private lemma rightHomFunctorG_essSurj {S : ExtriangulatedStructure.{w} C}
    {V X : ObjectProperty C} (hX : IsSelforthogonal S X) (hVX : V ≤ X)
    [V.Nonempty] [V.IsClosedUnderBinaryProducts] [X.IsClosedUnderBinaryProducts]
    (hV : IsStronglyCovariantlyFiniteIn S V X) :
    (rightHomFunctorG S V X hX hVX).EssSurj := by
  refine ⟨fun F ↦ ?_⟩
  obtain ⟨x₁, x₀, u, q, huq, ⟨hc⟩⟩ := TauCeti.exists_isColimit_cokernelCofork_modYoneda F
  have hcF : IsColimit (CokernelCofork.ofπ (f := preadditiveYoneda.map u) q.hom
      (by simpa using
        (TauCeti.isFinitelyPresentedFunctor (stableQuotient V X)).ι.congr_map huq)) :=
    TauCeti.isColimitPreadditiveYonedaOfModYoneda hc
  let π := stableQuotientFunctor V X
  obtain ⟨a', ha'⟩ := π.map_surjective u
  obtain ⟨V₁, M, b, y', δ', htri', hb⟩ := hV x₁.as.property
  obtain ⟨N, g, δ'', htri''⟩ :=
    isInflation_biprod_lift a'.hom (isInflation_of_isETriangle htri')
  have hX₀V₁ : X (x₀.as.obj ⊞ V₁) :=
    X.prop_biprod_of_isClosedUnderBinaryProducts x₀.as.property (hVX V₁ hb.prop)
  have hcoN : IsCoexactOn S V (biprod.lift a'.hom b) g δ'' := by
    refine ⟨htri'', fun {W} hW f ↦ ?_⟩
    exact (htri''.exists_comp_y_eq_iff f).mp
      (hX.ext_eq_zero (hVX W hW) x₁.as.property (S.pullback f δ''))
  have hexN : IsExactOn S V (biprod.lift a'.hom b) g δ'' := by
    refine ⟨htri'', fun {W} hW n ↦ ?_⟩
    obtain ⟨h, hh⟩ := hb.exists_comp_eq hW n
    exact ⟨biprod.desc 0 h, by simp [hh]⟩
  have hN : rightAdmissibleSubcat S V X N :=
    ⟨x₁.as.obj, x₀.as.obj ⊞ V₁, biprod.lift a'.hom b, g, δ'',
      x₁.as.property, hX₀V₁, hcoN, hexN⟩
  let A_N : (rightAdmissibleSubcat S V X).FullSubcategory := ⟨N, hN⟩
  have hcN := rightHomFunctorK_exact hX hVX A_N x₁.as.property hX₀V₁ hcoN
  let x₀V₁ : X.FullSubcategory := ⟨x₀.as.obj ⊞ V₁, hX₀V₁⟩
  let eFst : π.obj x₀V₁ ≅ x₀ :=
    { hom := π.map (ObjectProperty.homMk biprod.fst : x₀V₁ ⟶ x₀.as)
      inv := π.map (ObjectProperty.homMk biprod.inl : x₀.as ⟶ x₀V₁)
      hom_inv_id := by
        rw [← π.map_comp, ← π.map_id x₀V₁,
          (subcatProp V X).factorIdeal.quotientFunctor_map_eq_iff]
        have hdiff : (ObjectProperty.homMk biprod.fst : x₀V₁ ⟶ x₀.as) ≫
            (ObjectProperty.homMk biprod.inl : x₀.as ⟶ x₀V₁) - 𝟙 x₀V₁ =
            (ObjectProperty.homMk (-(biprod.snd ≫ biprod.inr)) : x₀V₁ ⟶ x₀V₁) := by
          apply ObjectProperty.hom_ext
          change biprod.fst ≫ biprod.inl - 𝟙 (x₀.as.obj ⊞ V₁) = -(biprod.snd ≫ biprod.inr)
          apply biprod.hom_ext'
          · simp
          · simp
        rw [hdiff]
        have hmem := ((subcatProp V X).factorIdeal.hom x₀V₁ x₀V₁).neg_mem
          (mem_subcatFactorIdeal_of_comp hVX hb.prop biprod.snd biprod.inr)
        have heq : -(ObjectProperty.homMk (biprod.snd ≫ biprod.inr) : x₀V₁ ⟶ x₀V₁) =
            (ObjectProperty.homMk (-(biprod.snd ≫ biprod.inr)) : x₀V₁ ⟶ x₀V₁) := rfl
        exact heq ▸ hmem
      inv_hom_id := by
        obtain ⟨x₀'⟩ := x₀
        have heq : (ObjectProperty.homMk biprod.inl : x₀' ⟶ x₀V₁) ≫
            (ObjectProperty.homMk biprod.fst : x₀V₁ ⟶ x₀') = 𝟙 x₀' := by
          ext
          simp
        change π.map ((ObjectProperty.homMk biprod.inl : x₀' ⟶ x₀V₁) ≫
            (ObjectProperty.homMk biprod.fst : x₀V₁ ⟶ x₀')) = 𝟙 (π.obj x₀')
        rw [heq, π.map_id] }
  have hcomm : π.map (ObjectProperty.homMk (biprod.lift a'.hom b) : x₁.as ⟶ x₀V₁) ≫
      eFst.hom = u := by
    rw [← ha', ← π.map_comp]
    congr 1
    ext
    simp
  let pN := rightHomYonedaPi S V X A_N hX₀V₁ g
  have hpN_zero :
      preadditiveYoneda.map
        (π.map (ObjectProperty.homMk (biprod.lift a'.hom b) : x₁.as ⟶ x₀V₁)) ≫ pN = 0 := by
    rw [TauCeti.preadditiveYoneda_map_comp_eq_zero_iff, rightHomYonedaPi_app_map]
    have hab : (ObjectProperty.homMk (biprod.lift a'.hom b) : x₁.as ⟶ x₀V₁).hom ≫ g = 0 :=
      htri''.comp_eq_zero
    change (quotientFunctor V).map
        ((ObjectProperty.homMk (biprod.lift a'.hom b) : x₁.as ⟶ x₀V₁).hom ≫ g) = 0
    rw [hab, Functor.map_zero]
  have hcompZero : preadditiveYoneda.map u ≫ (preadditiveYoneda.map eFst.inv ≫ pN) = 0 := by
    rw [← Category.assoc, ← Functor.map_comp, ← hcomm, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
    exact hpN_zero
  let sN : CokernelCofork (preadditiveYoneda.map u) :=
    CokernelCofork.ofπ (preadditiveYoneda.map eFst.inv ≫ pN) hcompZero
  have hq_zero : preadditiveYoneda.map u ≫ q.hom = 0 := by
    simpa using (TauCeti.isFinitelyPresentedFunctor (stableQuotient V X)).ι.congr_map huq
  let sF : CokernelCofork
      (preadditiveYoneda.map (π.map (ObjectProperty.homMk (biprod.lift a'.hom b) :
        x₁.as ⟶ x₀V₁))) :=
    CokernelCofork.ofπ (preadditiveYoneda.map eFst.hom ≫ q.hom)
      (by rw [← Category.assoc, ← Functor.map_comp, hcomm]; exact hq_zero)
  let homNF := hcN.desc sF
  let invFN := hcF.desc sN
  have hfacN : pN ≫ homNF = preadditiveYoneda.map eFst.hom ≫ q.hom :=
    hcN.fac sF WalkingParallelPair.one
  have hfacF : q.hom ≫ invFN = preadditiveYoneda.map eFst.inv ≫ pN :=
    hcF.fac sN WalkingParallelPair.one
  have hcomp_NF_FN : pN ≫ (homNF ≫ invFN) = pN ≫ 𝟙 _ := by
    calc
      pN ≫ (homNF ≫ invFN) = (pN ≫ homNF) ≫ invFN := by rw [Category.assoc]
      _ = preadditiveYoneda.map eFst.hom ≫ (q.hom ≫ invFN) := by rw [hfacN, Category.assoc]
      _ = (preadditiveYoneda.map eFst.hom ≫ preadditiveYoneda.map eFst.inv) ≫ pN := by
        rw [hfacF, Category.assoc]
      _ = preadditiveYoneda.map (𝟙 (π.obj x₀V₁)) ≫ pN := by
        rw [← Functor.map_comp, Iso.hom_inv_id]
      _ = pN ≫ 𝟙 _ := by
        rw [preadditiveYoneda.map_id, Category.id_comp, Category.comp_id]
  have hcomp_FN_NF : q.hom ≫ (invFN ≫ homNF) = q.hom ≫ 𝟙 _ := by
    calc
      q.hom ≫ (invFN ≫ homNF) = (q.hom ≫ invFN) ≫ homNF := by rw [Category.assoc]
      _ = preadditiveYoneda.map eFst.inv ≫ (pN ≫ homNF) := by rw [hfacF, Category.assoc]
      _ = (preadditiveYoneda.map eFst.inv ≫ preadditiveYoneda.map eFst.hom) ≫ q.hom := by
        rw [hfacN, Category.assoc]
      _ = preadditiveYoneda.map (𝟙 x₀) ≫ q.hom := by
        rw [← Functor.map_comp, Iso.inv_hom_id]
      _ = q.hom ≫ 𝟙 _ := by
        rw [preadditiveYoneda.map_id, Category.id_comp, Category.comp_id]
  have : Epi pN := Cofork.IsColimit.epi hcN
  have : Epi q.hom := Cofork.IsColimit.epi hcF
  let isoObj : ((rightHomFunctorK S V X).obj A_N) ≅ F.obj :=
    { hom := homNF
      inv := invFN
      hom_inv_id := (cancel_epi pN).mp hcomp_NF_FN
      inv_hom_id := (cancel_epi q.hom).mp hcomp_FN_NF }
  let π_cosyz :=
    quotientFunctor (subcatProp (cosyzygySubcat S V X) (rightAdmissibleSubcat S V X))
  refine ⟨π_cosyz.obj A_N, ⟨?_⟩⟩
  exact (TauCeti.isFinitelyPresentedFunctor (stableQuotient V X)).fullyFaithfulι.preimageIso
    isoObj

private lemma rightHomFunctorG_full {S : ExtriangulatedStructure.{w} C} {V X : ObjectProperty C}
    (hX : IsSelforthogonal S X) (hVX : V ≤ X)
    [V.Nonempty] [V.IsClosedUnderBinaryProducts] :
    (rightHomFunctorG S V X hX hVX).Full where
  map_surjective {A' B'} α := by
    let A := A'.as
    let B := B'.as
    obtain ⟨X₁, X₀, c, d, δ_A, hX₁, hX₀, hco_A, hex_A⟩ := A.property
    obtain ⟨Y₁, Y₀, e, f, δ_B, hY₁, hY₀, hco_B, _⟩ := B.property
    let π := stableQuotientFunctor V X
    let x₁ : X.FullSubcategory := ⟨X₁, hX₁⟩
    let x₀ : X.FullSubcategory := ⟨X₀, hX₀⟩
    let y₁ : X.FullSubcategory := ⟨Y₁, hY₁⟩
    let y₀ : X.FullSubcategory := ⟨Y₀, hY₀⟩
    let pA := rightHomYonedaPi S V X A hX₀ d
    let pB := rightHomYonedaPi S V X B hY₀ f
    let c' : x₁ ⟶ x₀ := ObjectProperty.homMk c
    let e' : y₁ ⟶ y₀ := ObjectProperty.homMk e
    let αK : (rightHomFunctorK S V X).obj A ⟶ (rightHomFunctorK S V X).obj B := α.hom
    have hcA := rightHomFunctorK_exact hX hVX A hX₁ hX₀ hco_A
    have : Epi pA := Cofork.IsColimit.epi hcA
    obtain ⟨ug, hug⟩ := rightHomYonedaPi_app_surjective hX B hY₁ hY₀ hco_B.isETriangle
      (π.obj x₀) (αK.app (op (π.obj x₀)) (pA.app (op (π.obj x₀)) (𝟙 (π.obj x₀))))
    have hβ : preadditiveYoneda.map ug ≫ pB = pA ≫ αK := by
      apply preadditiveYoneda_obj_hom_ext
      change pB.app (op (π.obj x₀)) (𝟙 (π.obj x₀) ≫ ug) =
        αK.app (op (π.obj x₀)) (pA.app (op (π.obj x₀)) (𝟙 (π.obj x₀)))
      rw [Category.id_comp, hug]
    have hzeroB : pB.app (op (π.obj x₁)) (π.map c' ≫ ug) = 0 := by
      have hwA : preadditiveYoneda.map (π.map c') ≫ pA = 0 := by
        rw [TauCeti.preadditiveYoneda_map_comp_eq_zero_iff, rightHomYonedaPi_app_map]
        have hcd : c'.hom ≫ d = 0 := hco_A.isETriangle.comp_eq_zero
        change (quotientFunctor V).map (c'.hom ≫ d) = 0
        rw [hcd, Functor.map_zero]
      have h0 : preadditiveYoneda.map (π.map c' ≫ ug) ≫ pB = 0 := by
        rw [Functor.map_comp, Category.assoc, hβ, ← Category.assoc, hwA, zero_comp]
      rwa [TauCeti.preadditiveYoneda_map_comp_eq_zero_iff] at h0
    obtain ⟨g', hg'⟩ := π.map_surjective ug
    have hzeroB' : (quotientFunctor V).map ((c ≫ g'.hom) ≫ f) = 0 := by
      rw [← hg', ← π.map_comp] at hzeroB
      exact (rightHomYonedaPi_app_map_eq_zero_iff S V X B hY₀ f (c' ≫ g')).mp hzeroB
    rw [V.factorIdeal.quotientFunctor_map_eq_zero_iff, V.mem_factorIdeal_iff,
      V.factorsThrough_iff] at hzeroB'
    obtain ⟨V₁, hV₁, r, s, hrs⟩ := hzeroB'
    obtain ⟨t, ht⟩ := hco_B.exists_lift hV₁ s
    have hsubB : (r ≫ t - c ≫ g'.hom) ≫ f = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, ht, ← hrs, sub_self]
    obtain ⟨h_hom, hh_hom⟩ := (hco_B.isETriangle.exists_comp_x_eq_iff _).mp hsubB
    have hrel : π.map (c' ≫ g') = π.map (ObjectProperty.homMk (-h_hom) ≫ e') := by
      rw [(subcatProp V X).factorIdeal.quotientFunctor_map_eq_iff]
      have hdiff : c' ≫ g' - (ObjectProperty.homMk (-h_hom) : x₁ ⟶ y₁) ≫ e' =
          (ObjectProperty.homMk (r ≫ t) : x₁ ⟶ y₀) := by
        apply ObjectProperty.hom_ext
        change c ≫ g'.hom - (-h_hom) ≫ e = r ≫ t
        rw [Preadditive.neg_comp, hh_hom]
        abel
      rw [hdiff]
      exact mem_subcatFactorIdeal_of_comp (x := x₁) (y := y₀) hVX hV₁ r t
    let h' : x₁ ⟶ y₁ := ObjectProperty.homMk (-h_hom)
    rw [(subcatProp V X).factorIdeal.quotientFunctor_map_eq_iff,
      mem_subcatFactorIdeal_iff hVX] at hrel
    obtain ⟨V₀, hV₀, n, m, hnm⟩ := hrel
    obtain ⟨i, hi⟩ := hex_A.exists_ext hV₀ n
    have hsq : c ≫ (g'.hom - i ≫ m) = h'.hom ≫ e := by
      have hnm' : c ≫ g'.hom - h'.hom ≫ e = n ≫ m := hnm
      rw [Preadditive.comp_sub, ← Category.assoc, hi, ← hnm']
      abel
    obtain ⟨j, hdj, _⟩ := S.et3 hco_A.isETriangle hco_B.isETriangle hsq
    let π_cosyz :=
      quotientFunctor (subcatProp (cosyzygySubcat S V X) (rightAdmissibleSubcat S V X))
    refine ⟨π_cosyz.map (ObjectProperty.homMk j : A ⟶ B), ?_⟩
    apply ObjectProperty.hom_ext
    rw [rightHomFunctorG_map_quotientFunctor_hom]
    apply (cancel_epi pA).mp
    let g₂ : x₀ ⟶ y₀ := ObjectProperty.homMk (g'.hom - i ≫ m)
    have hg₂ : π.map g₂ = ug := by
      rw [← hg', (subcatProp V X).factorIdeal.quotientFunctor_map_eq_iff]
      have hdiff : g₂ - g' = (ObjectProperty.homMk (-(i ≫ m)) : x₀ ⟶ y₀) := by
        ext
        change (g'.hom - i ≫ m) - g'.hom = -(i ≫ m)
        abel
      rw [hdiff]
      have hmem := ((subcatProp V X).factorIdeal.hom x₀ y₀).neg_mem
        (mem_subcatFactorIdeal_of_comp hVX hV₀ i m)
      have heq : -(ObjectProperty.homMk (i ≫ m) : x₀ ⟶ y₀) =
          (ObjectProperty.homMk (-(i ≫ m)) : x₀ ⟶ y₀) := rfl
      exact heq ▸ hmem
    calc
      pA ≫ (rightHomFunctorK S V X).map (ObjectProperty.homMk j : A ⟶ B)
          = rightHomYonedaPi S V X B hX₀ (d ≫ j) :=
        rightHomYonedaPi_comp_map S V X (ObjectProperty.homMk j : A ⟶ B) hX₀ d
      _ = rightHomYonedaPi S V X B hX₀ (g₂.hom ≫ f) :=
        congrArg (rightHomYonedaPi S V X B hX₀) hdj.symm
      _ = preadditiveYoneda.map (π.map g₂) ≫ pB :=
        (preadditiveYoneda_map_comp_rightHomYonedaPi S V X B hY₀ hX₀ g₂ f).symm
      _ = preadditiveYoneda.map ug ≫ pB := by
        rw [hg₂]
      _ = pA ≫ αK := hβ

private lemma rightHomFunctorG_faithful {S : ExtriangulatedStructure.{w} C}
    {V X : ObjectProperty C} (hX : IsSelforthogonal S X) (hVX : V ≤ X)
    [V.Nonempty] [V.IsClosedUnderBinaryProducts]
    (hV : IsStronglyCovariantlyFiniteIn S V X) :
    (rightHomFunctorG S V X hX hVX).Faithful where
  map_injective {A' B'} x₁' x₂' hx := by
    suffices h0 : ∀ x' : A' ⟶ B', (rightHomFunctorG S V X hX hVX).map x' = 0 → x' = 0 by
      rw [← sub_eq_zero]
      exact h0 (x₁' - x₂') (by rw [Functor.map_sub, hx, sub_self])
    intro x' hx'
    let π_cosyz :=
      quotientFunctor (subcatProp (cosyzygySubcat S V X) (rightAdmissibleSubcat S V X))
    obtain ⟨A⟩ := A'
    obtain ⟨B⟩ := B'
    obtain ⟨x_sub, rfl⟩ := π_cosyz.map_surjective x'
    have hxK : (rightHomFunctorK S V X).map x_sub = 0 :=
      (TauCeti.isFinitelyPresentedFunctor (stableQuotient V X)).ι.congr_map hx'
    obtain ⟨X₁, X₀, y, z, δ_A, hX₁, hX₀, hco_A, hex_A⟩ := A.property
    obtain ⟨V₀, X'₀, u, v, δ_u, htri_u, hu⟩ := hV hX₀
    obtain ⟨J, j, i, k, δ'', htri_J, htri_AJ, _, _, _, _⟩ := S.et4 hco_A.isETriangle htri_u
    have hzx_quot : (quotientFunctor V).map (z ≫ x_sub.hom) = 0 := by
      have hcomp : rightHomYonedaPi S V X A hX₀ z ≫ (rightHomFunctorK S V X).map x_sub = 0 := by
        rw [hxK, comp_zero]
      rw [rightHomYonedaPi_comp_map] at hcomp
      let x₀ : X.FullSubcategory := ⟨X₀, hX₀⟩
      have happ := congrArg
        (fun η ↦ η.app (op ((stableQuotientFunctor V X).obj x₀))
          ((stableQuotientFunctor V X).map (𝟙 x₀))) hcomp
      have h0 := (rightHomYonedaPi_app_map_eq_zero_iff S V X B hX₀ (z ≫ x_sub.hom) (𝟙 x₀)).mp
        happ
      simpa using h0
    rw [V.factorIdeal.quotientFunctor_map_eq_zero_iff, V.mem_factorIdeal_iff,
      V.factorsThrough_iff] at hzx_quot
    obtain ⟨V₁, hV₁, n, m, hnm⟩ := hzx_quot
    obtain ⟨l, hl⟩ := hu.exists_comp_eq hV₁ n
    have hpush_zero : S.pushout x_sub.hom (S.pushout z δ_u) = 0 := by
      rw [← S.pushout_comp, hnm, ← hl, Category.assoc, S.pushout_comp,
        (htri_u.exists_x_comp_eq_iff u).mpr ⟨𝟙 _, Category.comp_id _⟩,
        (S.pushout (l ≫ m)).map_zero]
    obtain ⟨q, hiq⟩ := (htri_AJ.exists_x_comp_eq_iff x_sub.hom).mp hpush_zero
    have hJ_cosyz : cosyzygySubcat S V X J := by
      refine ⟨X₁, V₀, y ≫ u, j, δ'', hX₁, htri_J, ⟨hu.prop, fun {W} hW p ↦ ?_⟩⟩
      obtain ⟨s, hs⟩ := hex_A.exists_ext hW p
      obtain ⟨w, hw⟩ := hu.exists_comp_eq hW s
      exact ⟨w, by rw [Category.assoc, hw, hs]⟩
    rw [(subcatProp (cosyzygySubcat S V X)
      (rightAdmissibleSubcat S V X)).factorIdeal.quotientFunctor_map_eq_zero_iff]
    have hsub_eq : x_sub = (ObjectProperty.homMk (i ≫ q) : A ⟶ B) := by
      ext
      exact hiq.symm
    rw [hsub_eq]
    exact mem_subcatFactorIdeal_of_comp (cosyzygySubcat_le_rightAdmissibleSubcat hX hVX)
      hJ_cosyz i q

/-- **Theorem 4.2**: Let `X` be a selforthogonal subcategory of `C` and `V ≤ X`
a strongly covariantly finite subcategory in `X` closed under finite direct sums. Then
`G : X^R_V / [Ω⁻¹_V X] ⥤ mod (X / [V])` is an equivalence of categories. -/
theorem isEquivalence_rightHomFunctorG {S : ExtriangulatedStructure.{w} C}
    {V X : ObjectProperty C} (hX : IsSelforthogonal S X) (hVX : V ≤ X)
    [V.Nonempty] [V.IsClosedUnderBinaryProducts] [X.IsClosedUnderBinaryProducts]
    (hV : IsStronglyCovariantlyFiniteIn S V X) :
    (rightHomFunctorG S V X hX hVX).IsEquivalence :=
  { essSurj := rightHomFunctorG_essSurj hX hVX hV
    full := rightHomFunctorG_full hX hVX
    faithful := rightHomFunctorG_faithful hX hVX hV }

/-! ### Corollaries of Theorem 4.2 (`lines 866--889`) -/

private lemma cosyzygySubcat_biprod {S : ExtriangulatedStructure.{w} C} {V X : ObjectProperty C}
    [V.IsClosedUnderBinaryProducts] [X.IsClosedUnderBinaryProducts]
    {J₁ J₂ : C} (hJ₁ : cosyzygySubcat S V X J₁) (hJ₂ : cosyzygySubcat S V X J₂) :
    cosyzygySubcat S V X (J₁ ⊞ J₂) := by
  obtain ⟨X₁, V₁, x₁, y₁, δ₁, hX₁, htri₁, hx₁⟩ := hJ₁
  obtain ⟨X₂, V₂, x₂, y₂, δ₂, hX₂, htri₂, hx₂⟩ := hJ₂
  exact ⟨X₁ ⊞ X₂, V₁ ⊞ V₂, biprod.map x₁ x₂, biprod.map y₁ y₂,
    S.pullback biprod.fst (S.pushout biprod.inl δ₁) +
      S.pullback biprod.snd (S.pushout biprod.inr δ₂),
    X.prop_biprod_of_isClosedUnderBinaryProducts hX₁ hX₂,
    S.isETriangle_biprod htri₁ htri₂, hx₁.biprodMap hx₂⟩

/-- **Corollary 4.3 (`lines 866--881`)**: Under the hypotheses of Theorem 4.2,
`Ω⁻¹_V X = { A ∈ X^R_V | Hom_{C/[V]}(X, A) = 0 }` (assuming `Ω⁻¹_V X` is closed under retracts,
which is used implicitly in the source proof). -/
theorem cosyzygySubcat_eq_setOf_hom_zero {S : ExtriangulatedStructure.{w} C}
    {V X : ObjectProperty C} (hX : IsSelforthogonal S X) (hVX : V ≤ X)
    [V.Nonempty] [V.IsClosedUnderBinaryProducts] [X.IsClosedUnderBinaryProducts]
    [(cosyzygySubcat S V X).IsStableUnderRetracts]
    (hV : IsStronglyCovariantlyFiniteIn S V X) (A : C) :
    cosyzygySubcat S V X A ↔
      rightAdmissibleSubcat S V X A ∧
        ∀ {X₀ : C}, X X₀ → ∀ f : X₀ ⟶ A, (quotientFunctor V).map f = 0 := by
  constructor
  · intro hA
    refine ⟨cosyzygySubcat_le_rightAdmissibleSubcat hX hVX A hA, fun {X₀} hX₀ f ↦ ?_⟩
    obtain ⟨X', V₀, x, y, δ, hX', htri, hx⟩ := hA
    obtain ⟨g, hg⟩ := (htri.exists_comp_y_eq_iff f).mp (hX.ext_eq_zero hX₀ hX' (S.pullback f δ))
    rw [← hg, (quotientFunctor V).map_comp]
    have hy0 : (quotientFunctor V).map y = 0 := by
      rw [V.factorIdeal.quotientFunctor_map_eq_zero_iff]
      simpa using V.comp_mem_factorIdeal hx.prop (𝟙 V₀) y
    rw [hy0, comp_zero]
  · rintro ⟨hA, hhom⟩
    let A_sub : (rightAdmissibleSubcat S V X).FullSubcategory := ⟨A, hA⟩
    let π_cosyz :=
      quotientFunctor (subcatProp (cosyzygySubcat S V X) (rightAdmissibleSubcat S V X))
    have hKzero : IsZero ((rightHomFunctorK S V X).obj A_sub) := by
      rw [Functor.isZero_iff]
      intro z
      obtain ⟨z₀⟩ := z
      rw [rightHomFunctorK_obj_obj, IsZero.iff_id_eq_zero]
      ext fbar
      obtain ⟨f, rfl⟩ := (quotientFunctor V).map_surjective
        (fbar : (quotientFunctor V).obj z₀.as.obj ⟶ (quotientFunctor V).obj A)
      exact hhom z₀.as.property f
    have hGid : (rightHomFunctorG S V X hX hVX).map (𝟙 (π_cosyz.obj A_sub)) = 0 := by
      rw [(rightHomFunctorG S V X hX hVX).map_id]
      apply ObjectProperty.hom_ext
      exact hKzero.eq_of_src _ _
    have : (rightHomFunctorG S V X hX hVX).Faithful := rightHomFunctorG_faithful hX hVX hV
    have hid0 : 𝟙 (π_cosyz.obj A_sub) = 0 :=
      (rightHomFunctorG S V X hX hVX).map_injective
        (hGid.trans ((rightHomFunctorG S V X hX hVX).map_zero _ _).symm)
    rw [← π_cosyz.map_id,
      (subcatProp (cosyzygySubcat S V X)
        (rightAdmissibleSubcat S V X)).factorIdeal.quotientFunctor_map_eq_zero_iff] at hid0
    obtain ⟨v, hv⟩ := ‹V.Nonempty›
    obtain ⟨V₀, B₀, x₀, y₀, δ₀, htri₀, hx₀⟩ := hV (hVX v hv)
    have hB₀ : cosyzygySubcat S V X B₀ := ⟨v, V₀, x₀, y₀, δ₀, hVX v hv, htri₀, hx₀⟩
    have : (cosyzygySubcat S V X).Nonempty := ⟨B₀, hB₀⟩
    have : (cosyzygySubcat S V X).IsClosedUnderBinaryProducts :=
      (cosyzygySubcat S V X).isClosedUnderBinaryProducts_of_prop_biprod
        fun _ _ h₁ h₂ ↦ cosyzygySubcat_biprod h₁ h₂
    rw [mem_subcatFactorIdeal_iff (cosyzygySubcat_le_rightAdmissibleSubcat hX hVX)] at hid0
    obtain ⟨J, hJ, i, p, hip⟩ := hid0
    exact (cosyzygySubcat S V X).prop_of_retract ⟨i, p, hip.symm⟩ hJ

/-- Every `𝔼`-triangle is automatically `I(C)`-exact. -/
private lemma isExactOn_injectiveSubcat {S : ExtriangulatedStructure.{w} C} {A B X : C}
    {x : A ⟶ B} {y : B ⟶ X} {δ : S.EObj X A} (htri : S.IsETriangle x y δ) :
    IsExactOn S (injectiveSubcat S) x y δ :=
  ⟨htri, fun hI f ↦ hI htri f⟩

/-- When `V = I(C)`, `X^R_I` consists precisely of objects `A` admitting an `I(C)`-coexact
`𝔼`-triangle `X₁ ⟶ X₀ ⟶ A` with `X₁, X₀ ∈ X`. -/
theorem rightAdmissibleSubcat_injectiveSubcat_iff (S : ExtriangulatedStructure.{w} C)
    (X : ObjectProperty C) (A : C) :
    rightAdmissibleSubcat S (injectiveSubcat S) X A ↔
      ∃ (X₁ X₀ : C) (a : X₁ ⟶ X₀) (b : X₀ ⟶ A) (δ : S.EObj A X₁),
        X X₁ ∧ X X₀ ∧ IsCoexactOn S (injectiveSubcat S) a b δ := by
  constructor
  · rintro ⟨X₁, X₀, a, b, δ, hX₁, hX₀, hco, _⟩
    exact ⟨X₁, X₀, a, b, δ, hX₁, hX₀, hco⟩
  · rintro ⟨X₁, X₀, a, b, δ, hX₁, hX₀, hco⟩
    exact ⟨X₁, X₀, a, b, δ, hX₁, hX₀, hco, isExactOn_injectiveSubcat hco.isETriangle⟩

/-- **Corollary 4.4 (`lines 886--889`, `[ZZ1, Theorem 3.13]`)**: Taking `V = I(C)`,
for any selforthogonal subcategory `X` containing `I(C)` and closed under finite direct sums,
`G : X^R_I / [Ω⁻¹_I X] ⥤ mod (X / [I])` is an equivalence of categories. -/
theorem isEquivalence_rightHomFunctorG_injectiveSubcat {S : ExtriangulatedStructure.{w} C}
    {X : ObjectProperty C} (hX : IsSelforthogonal S X) (hIX : injectiveSubcat S ≤ X)
    [X.IsClosedUnderBinaryProducts] (hInj : HasEnoughInjectives S) :
    (rightHomFunctorG S (injectiveSubcat S) X hX hIX).IsEquivalence :=
  isEquivalence_rightHomFunctorG hX hIX
    (isStronglyCovariantlyFiniteIn_injectiveSubcat hInj X)

end

end Papers.arxiv_2408_14098
