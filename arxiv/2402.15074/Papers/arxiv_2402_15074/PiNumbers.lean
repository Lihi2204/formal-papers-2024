module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuta Takahashi, "Interpretation of
   Inaccessible Sets in Martin-Löf Type Theory with One Mahlo Universe", arXiv:2402.15074 (v1),
   https://arxiv.org/abs/2402.15074v1, DOI: https://doi.org/10.46298/lmcs-21(4:16)2025. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15074.AczelInaccessible
public import Papers.arxiv_2402_15074.Hierarchy
public import Papers.arxiv_2402_15074.ExtensionalAcc
public import Papers.arxiv_2402_15074.MahloModel

/-!
# Interpretation of the `Pi-Numbers` Axiom in `MLM^{Acc}` and `MLM_{ext}`

This module completes the constructive type-theoretic interpretation of the `CZF_π` axiom
`Pi-Numbers` (existence of `$α$-set-inaccessible` sets containing any given set `γ`) inside
Martin-Löf type theory with one Mahlo universe (`MahloUniverse`), together with its extensional
simulation via `ExtAcc` and its intended-domain realization on `↥(V_ κ.ord)` for Mahlo cardinals
`κ`, following Yuta Takahashi, *Interpretation of Inaccessible Sets in Martin-Löf Type Theory
with One Mahlo Universe* (`arXiv:2402.15074v1`):

1. **Set-encoded order-inaccessibility families**: constructive equivalence between
   `IsSetInaccessibleOfOrderV a b` and the existence of an `IterativeSet U` family `F` of
   Kuratowski pairs `⟨c, x_c⟩` indexed by `c ∈ tcV a` (`IsOrderInaccessibleSetFamilyV`,
   `isSetInaccessibleOfOrderV_iff_exists_setFamilyV`).
2. **Set-inaccessibility of hierarchy stages**: every hierarchy set `inaccSetV α t a f` is
   set-inaccessible (`inaccSetV_eq_uniIterSet`, `isSetInaccessibleV_inaccSetV`).
3. **Child-stage bounding and transfinite-order set-inaccessibility**: unboundedness of
   child-stage hierarchy sets inside `inaccSetV α (.prog f') a f`
   (`exists_memType_inaccSetV_child_of_memType`), yielding `$α$-set-inaccessibility` of
   `inaccSetV α t a f` (`isSetInaccessibleOfOrderV_inaccSetV`,
   `isSetInaccessibleOfOrderV_inaccSetVOfSet`) and transitive-set embedding into
   `inaccSetVOfSet α t β` (`memType_inaccSetVOfSet_of_isTransitiveV`).
4. **Interpretation of `Pi-Numbers`, extensional simulation, and Mahlo-cardinal realization**:
   constructive witness `czfPiNumbersV` for all `γ α : IterativeSet M`, extensional simulation
   `extPhiIter_eq_phiIter` and `czfPiNumbersV_via_extAcc` via `extAccAll` without primitive
   inductive `TcAcc`, and set-theoretic Grothendieck-universe verification
   `mahloModel_czfPiNumbers` on `mahloUniverseOfIsMahlo hκ`.

All results hold under standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).

## Main declarations
* `Papers.arxiv_2402_15074.IsOrderInaccessibleSetFamilyV`,
  `Papers.arxiv_2402_15074.isSetInaccessibleOfOrderV_iff_exists_setFamilyV`
* `Papers.arxiv_2402_15074.inaccSetV_eq_uniIterSet`,
  `Papers.arxiv_2402_15074.isSetInaccessibleV_inaccSetV`
* `Papers.arxiv_2402_15074.exists_memType_inaccSetV_child_of_memType`
* `Papers.arxiv_2402_15074.isSetInaccessibleOfOrderV_inaccSetV`,
  `Papers.arxiv_2402_15074.isSetInaccessibleOfOrderV_inaccSetVOfSet`
* `Papers.arxiv_2402_15074.memType_inaccSetVOfSet_of_isTransitiveV`
* `Papers.arxiv_2402_15074.czfPiNumbersV`,
  `Papers.arxiv_2402_15074.czfPiNumbersV_setFamily`
* `Papers.arxiv_2402_15074.extPhiIter_eq_phiIter`,
  `Papers.arxiv_2402_15074.czfPiNumbersV_via_extAcc`
* `Papers.arxiv_2402_15074.mahloModel_czfPiNumbers`

## Source correspondence
* `mahlo_czf_final.tex`:
  - Section 3.1, Definition 3.3 (`\label{def:ainacc}`, lines 597–606): constructive set-family
    witness formulation `IsOrderInaccessibleSetFamilyV` and
    `isSetInaccessibleOfOrderV_iff_exists_setFamilyV`.
  - Section 3.2, Lemma 3.17(5) (`\label{lem:lemsone}`, lines 915–921, 1194–1204):
    `inaccSetV_eq_uniIterSet`, `isSetInaccessibleV_inaccSetV`.
  - Section 3.2, Main Lemma 3.20 (`\label{lem:main}`, lines 962–1093):
    `exists_memType_inaccSetV_child_of_memType`.
  - Section 3.2, Lemma 3.21 (`\label{lem:lastone}`, lines 1096–1109):
    `isSetInaccessibleOfOrderV_inaccSetV`, `isSetInaccessibleOfOrderV_inaccSetVOfSet`.
  - Section 3.2, Lemma 3.22 (`\label{lem:lasttwo}`, lines 1122–1156):
    `memType_inaccSetVOfSet_of_isTransitiveV`.
  - Section 3.2, Theorem 3.24 (lines 1183–1192): `czfPiNumbersV`, `czfPiNumbersV_setFamily`.
  - Appendix B (`\label{sec:accproof}`, line 1727): `extPhiIter_eq_phiIter`,
    `czfPiNumbersV_via_extAcc`.
  - Sections 1 & 2.1–2.2 & Section 3.2:
    `mahloModel_czfPiNumbers`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2402_15074

universe u v w
open TarskiUniverse MahloUniverse PaperLib

private def tiIterativeSet_ext {U : Type v} [TarskiUniverse.{u, v} U]
    {F : IterativeSet U → Type w}
    (hcongr : ∀ {δ₁ δ₂ : IterativeSet U}, BisimType δ₁ δ₂ → F δ₁ → F δ₂)
    (step : ∀ δ : IterativeSet U, (∀ η : IterativeSet U, MemType η δ → F η) → F δ) :
    ∀ δ : IterativeSet U, F δ :=
  tiIterativeSet fun δ ih ↦ step δ fun _ ⟨k, hηk⟩ ↦ hcongr hηk.symm (ih k)

/-! ### 1. Constructive Set-Encoded Order-Inaccessibility Families -/

section SetFamilyBridge
variable {U : Type v} [TarskiUniverse.{u, v} U]

/-- Constructive set-family witness predicate on `IterativeSet U`: `F` consists up to
`BisimType` of Kuratowski pairs `kpairV c s` with `c ∈ tcV a`, assigns to each `c ∈ tcV a` a
unique-up-to-`BisimType` fiber `s` with `MemType (kpairV c s) F`, and every such `s` is
unbounded in `b`, consists of set-inaccessible sets, and has hereditary unboundedness along
`tcV c`. -/
@[expose] def IsOrderInaccessibleSetFamilyV (a b F : IterativeSet U) : Type (max u v) :=
  BAll F (fun p ↦ BEx (tcV a) (fun c ↦ Σ s : IterativeSet U, BisimType p (kpairV c s))) ×
    BAll (tcV a) (fun c ↦
      Σ s : IterativeSet U, MemType (kpairV c s) F ×
        ∀ s' : IterativeSet U, MemType (kpairV c s') F → BisimType s s') ×
    BAll (tcV a) (fun c ↦ ∀ s : IterativeSet U, MemType (kpairV c s) F →
      IsSetUnboundedInV s b ×
        BAll s IsSetInaccessibleV ×
        BAll s (fun y ↦ BAll (tcV c) (fun d ↦ ∀ t : IterativeSet U,
          MemType (kpairV d t) F → IsSetUnboundedInV t y)))

/-- Constructive bi-implication between `$a$-set-inaccessibility` of `b`
(`IsSetInaccessibleOfOrderV a b`) and set-inaccessibility of `b` paired with an `IterativeSet U`
family `F` satisfying `IsOrderInaccessibleSetFamilyV a b F`. -/
def isSetInaccessibleOfOrderV_iff_exists_setFamilyV (a b : IterativeSet U) :
    TypeIff (IsSetInaccessibleOfOrderV a b)
      (IsSetInaccessibleV b × Σ F : IterativeSet U, IsOrderInaccessibleSetFamilyV a b F) := by
  refine ⟨fun ⟨hb, x, hx_ext, hx_unb, hx_inacc, hx_hered⟩ ↦ ?_,
    fun ⟨hb, F, _, hF_uniq, hF_prop⟩ ↦ ?_⟩
  · let F : IterativeSet U := WType.mk (tcV a).head (fun u ↦ kpairV ((tcV a).child u) (x u))
    have hmem_elim : ∀ (c s : IterativeSet U), MemType (kpairV c s) F →
        Σ u' : El (tcV a).head, BisimType c ((tcV a).child u') × BisimType s (x u') :=
      fun c s ⟨u', hp⟩ ↦ ⟨u', bisimType_of_kpairV_bisimType hp⟩
    have hmem_self : ∀ u : El (tcV a).head, MemType (kpairV ((tcV a).child u) (x u)) F :=
      fun u ↦ ⟨u, BisimType.refl _⟩
    have huniq : ∀ (u : El (tcV a).head) (s' : IterativeSet U),
        MemType (kpairV ((tcV a).child u) s') F → BisimType (x u) s' := fun u s' hm ↦ by
      rcases hmem_elim ((tcV a).child u) s' hm with ⟨u', hc, hs'⟩
      exact (hx_ext u u' hc).trans hs'.symm
    refine ⟨hb, F, fun u ↦ ⟨u, x u, BisimType.refl _⟩,
      fun u ↦ ⟨x u, hmem_self u, huniq u⟩, fun u s hm ↦ ?_⟩
    have hxs : BisimType (x u) s := huniq u s hm
    refine ⟨(hx_unb u).congr hxs (BisimType.refl b),
      fun j ↦ let ⟨i, hij⟩ := hxs.bwd j; (hx_inacc u i).congr hij,
      fun j d t ht ↦ ?_⟩
    rcases hxs.bwd j with ⟨i, hij⟩
    rcases hmem_elim ((tcV ((tcV a).child u)).child d) t ht with ⟨u', hd, htx⟩
    exact (hx_hered u i d u' hd).congr htx.symm hij
  · let x : El (tcV a).head → IterativeSet U := fun u ↦ (hF_uniq u).1
    have hm : ∀ u : El (tcV a).head, MemType (kpairV ((tcV a).child u) (x u)) F :=
      fun u ↦ (hF_uniq u).2.1
    refine ⟨hb, x, fun u₁ u₂ hu ↦ (hF_uniq u₁).2.2 (x u₂)
      (memType_of_bisimType_left (bisimType_kpairV_congr hu.symm (BisimType.refl (x u₂)))
        (hm u₂)),
      fun u ↦ (hF_prop u (x u) (hm u)).1,
      fun u ↦ (hF_prop u (x u) (hm u)).2.1,
      fun u y d u' hd ↦ (hF_prop u (x u) (hm u)).2.2 y d (x u')
        (memType_of_bisimType_left (bisimType_kpairV_congr hd.symm (BisimType.refl (x u')))
          (hm u'))⟩

end SetFamilyBridge

/-! ### 2. Set-Inaccessibility and Child-Stage Bounding of `inaccSetV` -/

section HierarchyInaccessibility
variable {M : Type v} [MahloUniverse.{u, v} M]

private theorem iterSetEmbedW_eq_embedIterSet (α : IterativeSet M) (t : TcAcc α)
    (a : M) (f : El a → M) (w : WType (SubUniEl α t a f)) :
    let u₀Equiv := Equiv.refl (SubUni α t a f)
    let elEquiv₀ := fun b ↦ Equiv.refl (SubUniEl α t a f b)
    iterSetEmbedW α t a f w =
      embedIterSet (U := M) (U₀ := SubUni α t a f) (subUniDecodeCode α t a f) elEquiv₀
        (WType.mapEquiv u₀Equiv (fun x ↦ elEquiv₀ (u₀Equiv x)) w) := by
  intro u₀Equiv elEquiv₀
  induction w with
  | mk b g ih =>
    exact (iterSetEmbedW_mk α t a f b g).trans <|
      (congrArg (WType.mk (subUniDecodeCode α t a f b)) (funext ih)).trans <|
        (embedIterSet_mk (U := M) (U₀ := SubUni α t a f) (subUniDecodeCode α t a f) elEquiv₀
          (u₀Equiv b) _).symm.trans <|
          (congrArg (embedIterSet (subUniDecodeCode α t a f) elEquiv₀)
            (WType.mapEquiv_mk u₀Equiv (fun x ↦ elEquiv₀ (u₀Equiv x)) b g)).symm

/-- Propositional equality identifying the hierarchy set `inaccSetV α t a f` with the reflected
universe iterative set `uniIterSet` of the Tarski subuniverse `SubUni α t a f`. -/
theorem inaccSetV_eq_uniIterSet (α : IterativeSet M) (t : TcAcc α) (a : M) (f : El a → M) :
    inaccSetV α t a f =
      uniIterSet (U := M) (U₀ := SubUni α t a f) (subUniCode α t a f)
        (Equiv.refl (SubUni α t a f)) (subUniDecodeCode α t a f)
        (fun b ↦ Equiv.refl (SubUniEl α t a f b)) :=
  let u₀Code := subUniCode α t a f
  let u₀Equiv := Equiv.refl (SubUni α t a f)
  let decode₀ := subUniDecodeCode α t a f
  let elEquiv₀ := fun b ↦ Equiv.refl (SubUniEl α t a f b)
  (congrArg (WType.mk (iterSetCode α t a f)) (funext fun w ↦
    (iterSetEmbedW_eq_embedIterSet α t a f (iterSetEquiv α t a f w)).trans
      (congrArg (embedIterSet decode₀ elEquiv₀)
        (uniIterSetEquiv_apply u₀Code u₀Equiv decode₀ elEquiv₀ w)).symm)).trans
    (uniIterSet_def u₀Code u₀Equiv decode₀ elEquiv₀).symm

/-- Every stage `inaccSetV α t a f` in the transfinite hierarchy over a Mahlo universe `M` is
set-inaccessible (`IsSetInaccessibleV`). -/
def isSetInaccessibleV_inaccSetV (α : IterativeSet M) (t : TcAcc α) (a : M) (f : El a → M) :
    IsSetInaccessibleV (inaccSetV α t a f) :=
  inaccSetV_eq_uniIterSet α t a f ▸
    isSetInaccessibleV_uniIterSet (U := M) (U₀ := SubUni α t a f) (subUniCode α t a f)
      (Equiv.refl (SubUni α t a f)) (subUniDecodeCode α t a f)
      (fun b ↦ Equiv.refl (SubUniEl α t a f b))

private def bisimType_iterSetEmbed_eta (α : IterativeSet M) (t : TcAcc α)
    (a : M) (f : El a → M) (y : IterSetType α t a f) :
    BisimType (iterSetEmbed α t a f y)
      (WType.mk (subUniDecodeCode α t a f (iterSetIdx α t a f y))
        (fun z ↦ iterSetEmbed α t a f (iterSetPred α t a f y z))) :=
  ((subBisimType_iff_bisimType_iterSetEmbed α t a f y _).1
    (subBisimType_eta α t a f y)).trans
    (bisimType_of_eq (iterSetEmbed_mk α t a f (iterSetIdx α t a f y) (iterSetPred α t a f y)))

private def memType_singleton_and_regular_of_isSetInaccessibleV
    {V ξ : IterativeSet M} (hV : IsSetInaccessibleV V) (hξ : MemType ξ V) :
    MemType (singletonV ξ) V ×
      BEx V (fun β ↦ MemType ξ β × IsRegularV β) := by
  rcases hξ with ⟨x_ξ, hξ_eq⟩
  rcases hV with ⟨hreg_V, hrea_V, ⟨hczf_V⟩⟩
  rcases hczf_V.1 x_ξ x_ξ with ⟨x_sing, h_sing⟩
  have hξ_in_sing : MemType ξ (V.child x_sing) :=
    memType_of_bisimType_left hξ_eq.symm
      ((h_sing x_ξ).2 (.inl (BisimType.refl (V.child x_ξ))))
  have hsing_bisim : BisimType (singletonV ξ) (V.child x_sing) :=
    bisimType_of_ext
      (fun γ hm ↦ memType_of_bisimType_left ((memType_singletonV_iff γ ξ).1 hm).symm hξ_in_sing)
      (fun γ hm ↦ by
        rcases hreg_V.2.1.memType_trans hm (memType_child V x_sing) with ⟨w, hγw⟩
        rcases (h_sing w).1 (memType_of_bisimType_left hγw hm) with hw | hw
        · exact (memType_singletonV_iff γ ξ).2 (hγw.trans (hw.trans hξ_eq.symm))
        · exact (memType_singletonV_iff γ ξ).2 (hγw.trans (hw.trans hξ_eq.symm)))
  rcases hrea_V x_sing with ⟨x, hsub, hreg_x⟩
  exact ⟨⟨x_sing, hsing_bisim⟩, ⟨x, hsub ξ hξ_in_sing, hreg_x⟩⟩

/-- Child-stage bounding inside `inaccSetV α (.prog f') a f`: for every `ξ` belonging to
`inaccSetV α (.prog f') a f` and every index `u : El (tcV α).head`, there exist a code
`b : SubUni α (.prog f') a f` and a family
`g : SubUniEl α (.prog f') a f b → SubUni α (.prog f') a f` whose decoded child-stage set
`inaccSetV ((tcV α).child u) (f' u) bStar gStar` contains `ξ` and belongs to
`inaccSetV α (.prog f') a f`. -/
def exists_memType_inaccSetV_child_of_memType (α : IterativeSet M)
    (f' : ∀ x : El (tcV α).head, TcAcc ((tcV α).child x)) (a : M) (f : El a → M)
    {ξ : IterativeSet M} (hξ : MemType ξ (inaccSetV α (.prog f') a f))
    (u : El (tcV α).head) :
    Σ (b : SubUni α (.prog f') a f)
      (g : SubUniEl α (.prog f') a f b → SubUni α (.prog f') a f),
      let bStar := subUniDecodeCode α (.prog f') a f b
      let gStar := fun x ↦ subUniDecodeCode α (.prog f') a f (g x)
      MemType ξ (inaccSetV ((tcV α).child u) (f' u) bStar gStar) ×
        MemType (inaccSetV ((tcV α).child u) (f' u) bStar gStar)
          (inaccSetV α (.prog f') a f) := by
  let t : TcAcc α := .prog f'
  let V := inaccSetV α t a f
  rcases memType_singleton_and_regular_of_isSetInaccessibleV
      (isSetInaccessibleV_inaccSetV α t a f) hξ with
    ⟨_, ⟨x, hξ_β, hreg_β⟩⟩
  let β := iterSetEmbed α t a f x
  have htrans_β : IsTransitiveV β := hreg_β.2.1
  let b : SubUni α t a f := iterSetIdx α t a f x
  let g : SubUniEl α t a f b → SubUni α t a f :=
    fun z ↦ iterSetIdx α t a f (iterSetPred α t a f x z)
  let bStar : M := subUniDecodeCode α t a f b
  let gStar : SubUniEl α t a f b → M := fun w ↦ subUniDecodeCode α t a f (g w)
  let VHat := inaccSetV ((tcV α).child u) (f' u) bStar gStar
  have hβ_eta : BisimType β
      (WType.mk bStar (fun z ↦ iterSetEmbed α t a f (iterSetPred α t a f x z))) :=
    bisimType_iterSetEmbed_eta α t a f x
  have hSub : ∀ δ : IterativeSet M, MemType δ β → MemType δ VHat :=
    tiIterativeSet_ext
      (fun hδ ih hm ↦ memType_of_bisimType_left hδ (ih (memType_of_bisimType_left hδ.symm hm)))
      fun δ ih hδβ ↦ by
        rcases memType_of_bisimType_right hβ_eta δ hδβ with ⟨z, hδ_zx⟩
        let pxz := iterSetPred α t a f x z
        let C' : SubUni α t a f := g z
        let W := WType.mk (subUniDecodeCode α t a f C')
          (fun v ↦ iterSetEmbed α t a f (iterSetPred α t a f pxz v))
        have hδ_W : BisimType δ W := hδ_zx.trans (bisimType_iterSetEmbed_eta α t a f pxz)
        have hm_v : ∀ v : SubUniEl α t a f C',
            MemType (iterSetEmbed α t a f (iterSetPred α t a f pxz v)) VHat := fun v ↦ by
          have hcv_δ : MemType (W.child v) δ :=
            memType_of_bisimType_right hδ_W.symm (W.child v) (memType_child W v)
          exact ih (W.child v) hcv_δ (htrans_β.memType_trans hcv_δ hδβ)
        let g' : SubUniEl α t a f C' → IterSetType ((tcV α).child u) (f' u) bStar gStar :=
          fun v ↦ (hm_v v).1
        have hg' : ∀ v : SubUniEl α t a f C',
            BisimType (iterSetEmbed α t a f (iterSetPred α t a f pxz v))
              (iterSetEmbed ((tcV α).child u) (f' u) bStar gStar (g' v)) :=
          fun v ↦ (hm_v v).2
        rcases subUniFiberCode ((tcV α).child u) (f' u) bStar gStar z with ⟨C, p⟩
        let w_δ : IterSetType ((tcV α).child u) (f' u) bStar gStar :=
          iterSetMk ((tcV α).child u) (f' u) bStar gStar C (fun y ↦ g' (transportEl p y))
        have hw_eq : iterSetEmbed ((tcV α).child u) (f' u) bStar gStar w_δ =
            WType.mk (subUniDecodeCode ((tcV α).child u) (f' u) bStar gStar C)
              (fun y ↦ iterSetEmbed ((tcV α).child u) (f' u) bStar gStar
                (g' (transportEl p y))) :=
          iterSetEmbed_mk ((tcV α).child u) (f' u) bStar gStar C _
        have hw_W : BisimType (iterSetEmbed ((tcV α).child u) (f' u) bStar gStar w_δ) W :=
          (bisimType_of_eq hw_eq).trans <|
            (bisimType_mk_of_pointwise _ _ _ (fun y ↦ (hg' (transportEl p y)).symm)).trans
              (bisimType_mk_transportEl p
                (fun v ↦ iterSetEmbed α t a f (iterSetPred α t a f pxz v)))
        exact ⟨w_δ, hδ_W.trans hw_W.symm⟩
  exact ⟨b, g, hSub ξ hξ_β, memType_inaccSetV_subUniOp α f' a f b g u⟩

/-! ### 3. Transfinite `$α$-Set-Inaccessibility` and Transitive-Set Inclusion -/

/-- Every hierarchy stage `inaccSetV α t a f` over a Mahlo universe `M` is
`$α$-set-inaccessible` (`IsSetInaccessibleOfOrderV α (inaccSetV α t a f)`). -/
def isSetInaccessibleOfOrderV_inaccSetV (α : IterativeSet M) (t : TcAcc α)
    (a : M) (f : El a → M) :
    IsSetInaccessibleOfOrderV α (inaccSetV α t a f) :=
  elimTcAcc
    (C := fun γ s ↦ ∀ (a₀ : M) (f₀ : El a₀ → M),
      IsSetInaccessibleOfOrderV γ (inaccSetV γ s a₀ f₀))
    α t
    (fun γ f' ih a₀ f₀ ↦
      (isSetInaccessibleOfOrderV_iff (isSetInaccessibleV_inaccSetV γ (.prog f') a₀ f₀)).2
        fun i k ↦
          let ⟨u, hβu⟩ := memType_tcV_of_memType (memType_child γ i)
          let ⟨b, g, hξ_sub, ⟨w_sub, hsub_eq⟩⟩ :=
            exists_memType_inaccSetV_child_of_memType γ f' a₀ f₀
              (memType_child (inaccSetV γ (.prog f') a₀ f₀) k) u
          let bStar := subUniDecodeCode γ (.prog f') a₀ f₀ b
          let gStar := fun x ↦ subUniDecodeCode γ (.prog f') a₀ f₀ (g x)
          ⟨w_sub, memType_of_bisimType_right hsub_eq _ hξ_sub,
            ((ih u bStar gStar).congr_order hβu.symm).congr_target hsub_eq⟩)
    a f

/-- Specialization of `isSetInaccessibleOfOrderV_inaccSetV` to the set-indexed hierarchy stage
`inaccSetVOfSet α t β`. -/
def isSetInaccessibleOfOrderV_inaccSetVOfSet (α : IterativeSet M) (t : TcAcc α)
    (β : IterativeSet M) :
    IsSetInaccessibleOfOrderV α (inaccSetVOfSet α t β) :=
  isSetInaccessibleOfOrderV_inaccSetV α t β.head (fun x ↦ (β.child x).head)

/-- Every transitive iterative set `β` embeds as a subset into `inaccSetVOfSet α t β` for any
`α : IterativeSet M` and `t : TcAcc α`. -/
def memType_inaccSetVOfSet_of_isTransitiveV (β : IterativeSet M) (hβ : IsTransitiveV β)
    (α : IterativeSet M) (t : TcAcc α) :
    ∀ γ : IterativeSet M, MemType γ β → MemType γ (inaccSetVOfSet α t β) :=
  tiIterativeSet_ext
    (fun hγ ih hm ↦ memType_of_bisimType_left hγ (ih (memType_of_bisimType_left hγ.symm hm)))
    fun γ ih ⟨x, hγx⟩ ↦ by
      let ξ := β.child x
      let a₀ := β.head
      let f₀ : El β.head → M := fun z ↦ (β.child z).head
      have hm_u : ∀ u : El ξ.head, MemType (ξ.child u) (inaccSetVOfSet α t β) := fun u ↦
        ih (ξ.child u)
          (memType_of_bisimType_right hγx.symm (ξ.child u) (memType_child ξ u))
          (hβ x u)
      let f_wit : El ξ.head → IterSetTypeOfSet α t β := fun u ↦ (hm_u u).1
      have hf_wit : ∀ u : El ξ.head,
          BisimType (ξ.child u) (iterSetEmbedOfSet α t β (f_wit u)) :=
        fun u ↦ (hm_u u).2
      rcases subUniFiberCodeOfSet α t β x with ⟨c, p⟩
      let w_γ : IterSetTypeOfSet α t β :=
        iterSetMk α t a₀ f₀ c (fun y ↦ f_wit (transportEl p y))
      have hw_eq : iterSetEmbedOfSet α t β w_γ =
          WType.mk (subUniDecodeCodeOfSet α t β c)
            (fun y ↦ iterSetEmbedOfSet α t β (f_wit (transportEl p y))) :=
        iterSetEmbed_mk α t a₀ f₀ c _
      have hw_ξ : BisimType (iterSetEmbedOfSet α t β w_γ) ξ :=
        (bisimType_of_eq hw_eq).trans <|
          (bisimType_mk_transportEl p (fun u ↦ iterSetEmbedOfSet α t β (f_wit u))).trans <|
            (bisimType_mk_of_pointwise ξ.head _ ξ.child (fun u ↦ (hf_wit u).symm)).trans
              (bisimType_eta ξ).symm
      exact ⟨w_γ, hγx.trans hw_ξ.symm⟩

/-! ### 4. Interpretation of `Pi-Numbers`, Extensional Simulation, and Mahlo Realization -/

/-- Constructive interpretation of the `Pi-Numbers` axiom over any `MahloUniverse M`: for all
`γ α : IterativeSet M`, there exists an iterative set `β : IterativeSet M` such that
`MemType γ β` and `IsSetInaccessibleOfOrderV α β`. -/
def czfPiNumbersV (γ α : IterativeSet M) :
    Σ β : IterativeSet M, MemType γ β × IsSetInaccessibleOfOrderV α β :=
  let γ' := singletonV γ
  let t := accTcAcc α
  ⟨inaccSetVOfSet α t (tcV γ'),
    memType_inaccSetVOfSet_of_isTransitiveV (tcV γ') (isTransitiveV_tcV γ') α t γ
      (memType_tcV_of_memType (memType_singletonV_self γ)),
    isSetInaccessibleOfOrderV_inaccSetVOfSet α t (tcV γ')⟩

/-- Set-family formulation of `czfPiNumbersV`: for all `γ α : IterativeSet M`, there exist
`β : IterativeSet M` containing `γ` and a set-encoded family `F : IterativeSet M` witnessing
`IsOrderInaccessibleSetFamilyV α β F`. -/
def czfPiNumbersV_setFamily (γ α : IterativeSet M) :
    Σ β : IterativeSet M, MemType γ β × IsSetInaccessibleV β ×
      Σ F : IterativeSet M, IsOrderInaccessibleSetFamilyV α β F :=
  let ⟨β, hγβ, hαβ⟩ := czfPiNumbersV γ α
  ⟨β, hγβ, (isSetInaccessibleOfOrderV_iff_exists_setFamilyV α β).1 hαβ⟩

/-- Agreement between the extensional iterator `extPhiIter α t` defined directly on `ExtAcc α`
via `extElimAcc` and the inductive iterator `phiIter α` applied along `extAccEquivTcAcc`. -/
theorem extPhiIter_eq_phiIter (α : IterativeSet M) (t : ExtAcc α) :
    extPhiIter α t = phiIter α (extAccEquivTcAcc α (ULift.up t)) := by
  have h : ∀ β : IterativeSet M,
      PLift (∀ s : ExtAcc β, extPhiIter β s = phiIter β (ExtAcc.toTcAcc β s)) :=
    tiTc fun β ih ↦ ⟨fun s ↦ by
      rw [← extProg_extAccEquiv β s]
      funext ch
      rw [extPhiIter_extProg, ExtAcc.toTcAcc_extProg, phiIter_prog]
      exact congrArg (fun k ↦ uMahlo ⟨(tcV β).head, k⟩ ch)
        (funext fun x ↦ (ih x).down (extAccEquiv β s x))⟩
  exact (h α).down t

/-- Extensional simulation of the `Pi-Numbers` interpretation using the `W`-type accessibility
witness `extAccAll α : ExtAcc α` and `extAccEquivTcAcc` without primitive inductive `accTcAcc`. -/
def czfPiNumbersV_via_extAcc (γ α : IterativeSet M) :
    Σ β : IterativeSet M, MemType γ β × IsSetInaccessibleOfOrderV α β :=
  let γ' := singletonV γ
  let t : TcAcc α := extAccEquivTcAcc α (ULift.up (extAccAll α))
  ⟨inaccSetVOfSet α t (tcV γ'),
    memType_inaccSetVOfSet_of_isTransitiveV (tcV γ') (isTransitiveV_tcV γ') α t γ
      (memType_tcV_of_memType (memType_singletonV_self γ)),
    isSetInaccessibleOfOrderV_inaccSetVOfSet α t (tcV γ')⟩

end HierarchyInaccessibility

section MahloModelRealization

open scoped Cardinal Ordinal ZFSet

/-- Concrete intended-domain instantiation of `czfPiNumbersV` and the subuniverse hierarchy on
`↥(V_ κ.ord)` via `mahloUniverseOfIsMahlo hκ` for any Mahlo cardinal `κ`: `czfPiNumbersV`
inhabits the `Pi-Numbers` specification on `IterativeSet ↥(V_ κ.ord)` simultaneously with every
reflected hierarchy code `(subUniCode α t a f).1` forming an uncountable Grothendieck universe
strictly belonging to `V_ κ.ord`. -/
theorem mahloModel_czfPiNumbers {κ : Cardinal.{u}} (hκ : Cardinal.IsMahlo κ) :
    let _ : MahloUniverse.{u + 1, u + 1} ↥(V_ κ.ord) := mahloUniverseOfIsMahlo hκ
    Nonempty (∀ γ α : IterativeSet ↥(V_ κ.ord),
        Σ β : IterativeSet ↥(V_ κ.ord), MemType γ β × IsSetInaccessibleOfOrderV α β) ∧
      ∀ (α : IterativeSet ↥(V_ κ.ord)) (t : TcAcc α) (a : ↥(V_ κ.ord))
        (f : El a → ↥(V_ κ.ord)),
        ZFSet.IsGrothendieckUniverse (subUniCode α t a f).1 ∧
          ZFSet.omega.{u} ∈ (subUniCode α t a f).1 ∧
          ℵ₀ < (subUniCode α t a f).1.card ∧
          (subUniCode α t a f).1 ∈ V_ κ.ord := by
  let _ : MahloUniverse.{u + 1, u + 1} ↥(V_ κ.ord) := mahloUniverseOfIsMahlo hκ
  refine ⟨⟨czfPiNumbersV⟩, fun α t a f ↦ ?_⟩
  rcases t with ⟨f'⟩
  obtain ⟨hGroth, hOmega, _, _⟩ :=
    mahloUniverseOfIsMahlo_uMahlo_isGrothendieckUniverse hκ
      ⟨(tcV α).head, fun x ↦ phiIter ((tcV α).child x) (f' x)⟩ ⟨a, f⟩
  have hCard : (subUniCode α (.prog f') a f).1.card.IsInaccessible :=
    hGroth.isInaccessible_card_of_omega_mem hOmega
  exact ⟨hGroth, hOmega, hCard.aleph0_lt, (subUniCode α (.prog f') a f).2⟩

end MahloModelRealization

end Papers.arxiv_2402_15074
