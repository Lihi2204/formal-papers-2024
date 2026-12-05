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

public import Papers.arxiv_2402_15074.AczelCZF

/-!
# Regular Extension, Set-Inaccessible Sets, and Transfinite Inaccessibility in `𝕍`

This module formalizes Aczel's Regular Extension Axiom (`REA`), set-inaccessible sets, and
transfinite `$a$-set-inaccessible` sets on `IterativeSet U` over any `TarskiUniverse.{u, v} U`,
together with constructive bisimulation invariance and the transfinite-order characterization
lemmas from Sections 3.1–3.2 of Yuta Takahashi, *Interpretation of Inaccessible Sets in
Martin-Löf Type Theory with One Mahlo Universe* (`arXiv:2402.15074v1`).

## Main declarations
* `Papers.arxiv_2402_15074.IsRegularV`, `Papers.arxiv_2402_15074.wTreeToIterSet`,
  `Papers.arxiv_2402_15074.wIterSet`, `Papers.arxiv_2402_15074.isRegularV_wIterSet`
* `Papers.arxiv_2402_15074.nodesArityFam`, `Papers.arxiv_2402_15074.reaSet`,
  `Papers.arxiv_2402_15074.memType_self_reaSet`, `Papers.arxiv_2402_15074.subsetType_reaSet`,
  `Papers.arxiv_2402_15074.isRegularV_reaSet`
* `Papers.arxiv_2402_15074.isRegularV_uniIterSet`,
  `Papers.arxiv_2402_15074.isRegularV_embedIterSet_reaSet`
* `Papers.arxiv_2402_15074.IsSetInaccessibleV`,
  `Papers.arxiv_2402_15074.isSetInaccessibleV_uniIterSet`
* `Papers.arxiv_2402_15074.IsSetUnboundedInV`, `Papers.arxiv_2402_15074.IsClassUnboundedInV`,
  `Papers.arxiv_2402_15074.fiberV`, `Papers.arxiv_2402_15074.IsSetInaccessibleOfOrderV`
* `Papers.arxiv_2402_15074.isSetInaccessibleOfOrderV_of_memType_tcV`,
  `Papers.arxiv_2402_15074.isSetInaccessibleOfOrderV_iff`

## Source correspondence
* `mahlo_czf_final.tex`:
  - Section 3.1 (lines 567–662): constructive `IterativeSet U` counterparts `IsRegularV`,
    `IsSetInaccessibleV`, `IsSetInaccessibleOfOrderV`, `isSetInaccessibleOfOrderV_of_memType_tcV`,
    and `isSetInaccessibleOfOrderV_iff`.
  - Section 3.2 (lines 901–921, 1194–1204): `reaSet`, `isRegularV_reaSet`,
    `isSetInaccessibleV_uniIterSet` (`\label{lem:lemsone}`(5) & `\label{todo:one}`),
    `IsSetInaccessibleV.congr`, and `IsSetInaccessibleOfOrderV.congr_order`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2402_15074

universe u v w
open TarskiUniverse

section ConstructiveInaccessibles
variable {U : Type v} [TarskiUniverse.{u, v} U]

private def memType_congr_both {U' : Type*} [TarskiUniverse.{u, _} U']
    {x₁ x₂ y₁ y₂ : IterativeSet U'} (hx : BisimType x₁ x₂) (hy : BisimType y₁ y₂) :
    MemType x₁ y₁ → MemType x₂ y₂ :=
  fun hm ↦ memType_of_bisimType_right hy _ (memType_of_bisimType_left hx hm)

/-! ### 1. Regular Sets (`IsRegularV`), Aczel's `REA`, and Set-Inaccessible Sets -/

/-- Constructive regularity predicate on `IterativeSet U`. -/
@[expose] def IsRegularV (a : IterativeSet U) : Type (max u v) :=
  (Σ y : IterativeSet U, MemType y a) × IsTransitiveV a ×
    BAll a (fun b ↦ ∀ R : IterativeSet U, SubsetType R (prodV b a) →
      BAll b (fun x ↦ Σ y : IterativeSet U, MemType (kpairV x y) R) →
      BEx a (fun c ↦ BAll b (fun x ↦ BEx c (fun y ↦ MemType (kpairV x y) R)) ×
        BAll c (fun y ↦ BEx b (fun x ↦ MemType (kpairV x y) R))))

private def bisimType_prodV_congr {α₁ α₂ β₁ β₂ : IterativeSet U}
    (hα : BisimType α₁ α₂) (hβ : BisimType β₁ β₂) : BisimType (prodV α₁ β₁) (prodV α₂ β₂) :=
  bisimType_of_ext
    (fun γ hm ↦ let ⟨i₁, j₁, hγ⟩ := (memType_prodV_iff α₁ β₁ γ).1 hm
      let ⟨i₂, hi⟩ := hα.fwd i₁; let ⟨j₂, hj⟩ := hβ.fwd j₁
      (memType_prodV_iff α₂ β₂ γ).2 ⟨i₂, j₂, hγ.trans (bisimType_kpairV_congr hi hj)⟩)
    (fun γ hm ↦ let ⟨i₂, j₂, hγ⟩ := (memType_prodV_iff α₂ β₂ γ).1 hm
      let ⟨i₁, hi⟩ := hα.bwd i₂; let ⟨j₁, hj⟩ := hβ.bwd j₂
      (memType_prodV_iff α₁ β₁ γ).2 ⟨i₁, j₁, hγ.trans (bisimType_kpairV_congr hi.symm hj.symm)⟩)

/-- Constructive bisimulation invariance of `IsRegularV`. -/
def IsRegularV.congr {a₁ a₂ : IterativeSet U} (h : BisimType a₁ a₂) (hr : IsRegularV a₁) :
    IsRegularV a₂ := by
  rcases hr with ⟨⟨y₀, hy₀⟩, htr₁, hcol₁⟩
  refine ⟨⟨y₀, memType_of_bisimType_right h y₀ hy₀⟩, htr₁.congr h, fun i₂ R hRsub hRtot ↦ ?_⟩
  rcases h.bwd i₂ with ⟨i₁, hb⟩
  rcases hcol₁ i₁ R
    (fun γ hγ ↦ memType_of_bisimType_right (bisimType_prodV_congr hb.symm h.symm) γ (hRsub γ hγ))
    (fun j₁ ↦ let ⟨j₂, hj⟩ := hb.fwd j₁; let ⟨y, hy⟩ := hRtot j₂
      ⟨y, memType_of_bisimType_left (bisimType_kpairV_congr hj.symm (BisimType.refl y)) hy⟩) with
    ⟨k₁, hfwd₁, hbwd₁⟩
  rcases h.fwd k₁ with ⟨k₂, hc⟩
  exact ⟨k₂,
    fun j₂ ↦ let ⟨j₁, hj⟩ := hb.bwd j₂; let ⟨l₁, hl⟩ := hfwd₁ j₁; let ⟨l₂, hl'⟩ := hc.fwd l₁
      ⟨l₂, memType_of_bisimType_left (bisimType_kpairV_congr hj hl') hl⟩,
    fun l₂ ↦ let ⟨l₁, hl'⟩ := hc.bwd l₂; let ⟨j₁, hl⟩ := hbwd₁ l₁; let ⟨j₂, hj⟩ := hb.fwd j₁
      ⟨j₂, memType_of_bisimType_left (bisimType_kpairV_congr hj hl') hl⟩⟩

/-- Recursive interpretation of a `WType` over `(idxC, arC)` as an `IterativeSet U`. -/
def wTreeToIterSet (idxC : U) (arC : El idxC → U) :
    WType (fun i : El idxC ↦ El (arC i)) → IterativeSet U
  | ⟨i, c⟩ => ⟨arC i, fun j ↦ wTreeToIterSet idxC arC (c j)⟩

/-- Aczel's `W`-type iterative set collecting all `wTreeToIterSet` trees over `(idxC, arC)`. -/
@[expose] def wIterSet (idxC : U) (arC : El idxC → U) : IterativeSet U :=
  WType.mk (wCode idxC arC) (fun w ↦ wTreeToIterSet idxC arC (wEquiv idxC arC w))

/-- Every `wIterSet idxC arC` is transitive (`IsTransitiveV`). -/
def isTransitiveV_wIterSet (idxC : U) (arC : El idxC → U) : IsTransitiveV (wIterSet idxC arC) := by
  intro w
  change BAll (wTreeToIterSet idxC arC (wEquiv idxC arC w)) (fun γ ↦ MemType γ (wIterSet idxC arC))
  rcases wEquiv idxC arC w with ⟨i, c⟩; intro j; refine ⟨(wEquiv idxC arC).symm (c j), ?_⟩
  refine bisimType_of_eq ?_
  dsimp only [wIterSet, WType.child_mk, wTreeToIterSet]; rw [Equiv.apply_symm_apply]; rfl

private def wIterSet_regular_collection (idxC : U) (arC : El idxC → U) :
    BAll (wIterSet idxC arC) (fun b ↦ ∀ R : IterativeSet U,
      SubsetType R (prodV b (wIterSet idxC arC)) →
      BAll b (fun x ↦ Σ y : IterativeSet U, MemType (kpairV x y) R) →
      BEx (wIterSet idxC arC) (fun c ↦
        BAll b (fun x ↦ BEx c (fun y ↦ MemType (kpairV x y) R)) ×
          BAll c (fun y ↦ BEx b (fun x ↦ MemType (kpairV x y) R)))) := by
  let A := wIterSet idxC arC
  suffices hTree : ∀ (t : WType (fun i : El idxC ↦ El (arC i))) (R : IterativeSet U),
      SubsetType R (prodV (wTreeToIterSet idxC arC t) A) →
      BAll (wTreeToIterSet idxC arC t) (fun x ↦ Σ y : IterativeSet U, MemType (kpairV x y) R) →
      BEx A (fun c ↦
        BAll (wTreeToIterSet idxC arC t) (fun x ↦ BEx c (fun y ↦ MemType (kpairV x y) R)) ×
          BAll c (fun y ↦ BEx (wTreeToIterSet idxC arC t) (fun x ↦ MemType (kpairV x y) R))) by
    exact fun w_b ↦ hTree (wEquiv idxC arC w_b)
  rintro ⟨i_b, c_b⟩ R hRsub hRtot
  let b := wTreeToIterSet idxC arC ⟨i_b, c_b⟩
  have hwit : ∀ j : El (arC i_b), Σ t_j : WType (fun i : El idxC ↦ El (arC i)),
      MemType (kpairV (b.child j) (wTreeToIterSet idxC arC t_j)) R := fun j ↦
    let ⟨y_j, hm_j⟩ := hRtot j
    let ⟨_, w_j, hy_j⟩ := (kpairV_memType_prodV_iff b A (b.child j) y_j).1 (hRsub _ hm_j)
    ⟨wEquiv idxC arC w_j,
      memType_of_bisimType_left (bisimType_kpairV_congr (BisimType.refl _) hy_j) hm_j⟩
  let c₀ : IterativeSet U := WType.mk (arC i_b) (fun j ↦ wTreeToIterSet idxC arC (hwit j).1)
  have hc₀ : BAll b (fun x ↦ BEx c₀ (fun y ↦ MemType (kpairV x y) R)) ×
      BAll c₀ (fun y ↦ BEx b (fun x ↦ MemType (kpairV x y) R)) :=
    ⟨fun j ↦ ⟨j, (hwit j).2⟩, fun j ↦ ⟨j, (hwit j).2⟩⟩
  let w_c := (wEquiv idxC arC).symm (WType.mk i_b fun j ↦ (hwit j).1)
  have h_eq : c₀ = A.child w_c := by
    dsimp only [A, wIterSet, WType.child_mk]; rw [Equiv.apply_symm_apply]; rfl
  exact ⟨w_c, h_eq ▸ hc₀⟩

/-- Every inhabited `wIterSet idxC arC` is a regular set (`IsRegularV`). -/
def isRegularV_wIterSet (idxC : U) (arC : El idxC → U)
    (hinh : Σ y : IterativeSet U, MemType y (wIterSet idxC arC)) :
    IsRegularV (wIterSet idxC arC) := by
  exact ⟨hinh, isTransitiveV_wIterSet idxC arC, wIterSet_regular_collection idxC arC⟩

/-- Recursive small family of node labels and arities generated by an `IterativeSet U`. -/
def nodesArityFam : IterativeSet U → Fam U
  | ⟨a, f⟩ =>
    let sub := fun x ↦ nodesArityFam (f x); let sc := sigmaCode a (fun x ↦ (sub x).1)
    ⟨sumCode (finCode 1) sc, fun k ↦ match sumEquiv (finCode 1) sc k with
      | .inl _ => a
      | .inr p => let xi := sigmaEquiv a (fun x ↦ (sub x).1) p; (sub xi.1).2 xi.2⟩

/-- Aczel's regular extension set `reaSet x₀` containing `x₀` as an element and subset. -/
@[expose] def reaSet (x₀ : IterativeSet U) : IterativeSet U :=
  wIterSet (nodesArityFam x₀).1 (nodesArityFam x₀).2

private theorem wTreeToIterSet_map {idx₁ idx₂ : U} {ar₁ : El idx₁ → U} {ar₂ : El idx₂ → U}
    (g : El idx₁ → El idx₂) (hg : ∀ i : El idx₁, ar₂ (g i) = ar₁ i)
    (t : WType (fun i ↦ El (ar₁ i))) :
    wTreeToIterSet idx₂ ar₂ (t.map g (fun i ↦ transportEl (hg i))) =
      wTreeToIterSet idx₁ ar₁ t := by
  induction t with
  | mk i c ih =>
    dsimp only [WType.map_mk, wTreeToIterSet]; simp only [ih]
    exact mk_transportEl_eq (hg i) (fun j ↦ wTreeToIterSet idx₁ ar₁ (c j))

private def reaTreeOf : ∀ x₀ : IterativeSet U,
    { t : WType (fun k : El (nodesArityFam x₀).1 ↦ El ((nodesArityFam x₀).2 k)) //
      wTreeToIterSet (nodesArityFam x₀).1 (nodesArityFam x₀).2 t = x₀ }
  | ⟨a, f⟩ => by
    let sub := fun x ↦ nodesArityFam (f x); let sc := sigmaCode a (fun x ↦ (sub x).1)
    let idxC := (nodesArityFam ⟨a, f⟩).1; let arC := (nodesArityFam ⟨a, f⟩).2
    let k₀ : El idxC := (sumEquiv (finCode 1) sc).symm (.inl ((finEquiv 1).symm 0))
    have hk₀ : arC k₀ = a := by dsimp only [arC, k₀, nodesArityFam]; rw [Equiv.apply_symm_apply]
    let liftChild : ∀ x : El a, WType (fun k : El idxC ↦ El (arC k)) := fun x ↦
      let g : El (sub x).1 → El idxC := fun i ↦
        (sumEquiv (finCode 1) sc).symm (.inr ((sigmaEquiv a (fun z ↦ (sub z).1)).symm ⟨x, i⟩))
      have hg : ∀ i : El (sub x).1, arC (g i) = (sub x).2 i := fun i ↦ by
        dsimp only [arC, g, nodesArityFam]; rw [Equiv.apply_symm_apply]
        dsimp only; rw [Equiv.apply_symm_apply]
      (reaTreeOf (f x)).1.map g (fun i ↦ transportEl (hg i))
    refine ⟨WType.mk k₀ (fun j ↦ liftChild (transportEl hk₀ j)), ?_⟩
    dsimp only [wTreeToIterSet]
    rw [mk_transportEl_eq hk₀ (fun x ↦ wTreeToIterSet idxC arC (liftChild x))]
    exact congrArg (WType.mk a) (funext fun x ↦
      (wTreeToIterSet_map _ _ (reaTreeOf (f x)).1).trans (reaTreeOf (f x)).2)

/-- Every `x₀ : IterativeSet U` belongs to its Aczel regular extension `reaSet x₀`. -/
def memType_self_reaSet (x₀ : IterativeSet U) : MemType x₀ (reaSet x₀) := by
  rcases reaTreeOf x₀ with ⟨t, ht⟩
  refine ⟨(wEquiv (nodesArityFam x₀).1 (nodesArityFam x₀).2).symm t,
    bisimType_of_eq (ht.symm.trans ?_)⟩
  dsimp only [reaSet, wIterSet, WType.child_mk]; rw [Equiv.apply_symm_apply]

/-- Aczel's Regular Extension inclusion `x₀ ⊆ reaSet x₀`. -/
def subsetType_reaSet (x₀ : IterativeSet U) : SubsetType x₀ (reaSet x₀) := by
  exact fun _ hγ ↦ (isTransitiveV_wIterSet (nodesArityFam x₀).1 (nodesArityFam x₀).2).memType_trans
    hγ (memType_self_reaSet x₀)

/-- Aczel's Regular Extension Axiom (`REA`) on `IterativeSet U`: every `reaSet x₀` is regular. -/
def isRegularV_reaSet (x₀ : IterativeSet U) : IsRegularV (reaSet x₀) := by
  exact isRegularV_wIterSet (nodesArityFam x₀).1 (nodesArityFam x₀).2 ⟨x₀, memType_self_reaSet x₀⟩

section SubuniverseRegularity
variable {U₀ : Type u} [TarskiUniverse.{u, u} U₀]

private theorem embedIterSet_wTreeToIterSet_eq (decode₀ : U₀ → U)
    (elEquiv₀ : ∀ b : U₀, El (decode₀ b) ≃ TarskiUniverse.El (U := U₀) b)
    (idx₀ : U₀) (ar₀ : TarskiUniverse.El (U := U₀) idx₀ → U₀)
    (t : WType (fun i : El (decode₀ idx₀) ↦ El (decode₀ (ar₀ (elEquiv₀ idx₀ i))))) :
    embedIterSet decode₀ elEquiv₀
      (wTreeToIterSet (U := U₀) idx₀ ar₀
        (WType.mapEquiv (elEquiv₀ idx₀) (fun i ↦ elEquiv₀ (ar₀ (elEquiv₀ idx₀ i))) t)) =
      wTreeToIterSet (decode₀ idx₀) (fun i ↦ decode₀ (ar₀ (elEquiv₀ idx₀ i))) t := by
  induction t with
  | mk i c ih =>
    simp only [WType.mapEquiv_mk, wTreeToIterSet, embedIterSet_mk]
    exact congrArg (WType.mk _) (funext fun j ↦ by rw [Equiv.symm_apply_apply]; exact ih j)

/-- Propositional equality identifying `uniIterSet` with `wIterSet`. -/
theorem uniIterSet_eq_wIterSet (u₀Code : U) (u₀Equiv : El u₀Code ≃ U₀) (decode₀ : U₀ → U)
    (elEquiv₀ : ∀ b : U₀, El (decode₀ b) ≃ TarskiUniverse.El (U := U₀) b) :
    uniIterSet u₀Code u₀Equiv decode₀ elEquiv₀ =
      wIterSet u₀Code (fun x ↦ decode₀ (u₀Equiv x)) := by
  rw [uniIterSet_def, wIterSet]
  refine congrArg (WType.mk _) (funext fun w ↦ ?_)
  rw [uniIterSetEquiv_apply]
  induction wEquiv u₀Code (fun x ↦ decode₀ (u₀Equiv x)) w with
  | mk x c ih =>
    simp only [WType.mapEquiv_mk, embedIterSet_mk, wTreeToIterSet]
    exact congrArg (WType.mk _) (funext fun i ↦ by rw [Equiv.symm_apply_apply]; exact ih i)

/-- Every reflected universe set `uniIterSet` is a regular set in the ambient `IterativeSet U`. -/
def isRegularV_uniIterSet (u₀Code : U) (u₀Equiv : El u₀Code ≃ U₀) (decode₀ : U₀ → U)
    (elEquiv₀ : ∀ b : U₀, El (decode₀ b) ≃ TarskiUniverse.El (U := U₀) b) :
    IsRegularV (uniIterSet u₀Code u₀Equiv decode₀ elEquiv₀) := by
  let eW := uniIterSetEquiv u₀Code u₀Equiv decode₀ elEquiv₀
  have hinh : Σ y : IterativeSet U, MemType y (uniIterSet u₀Code u₀Equiv decode₀ elEquiv₀) :=
    ⟨embedIterSet decode₀ elEquiv₀ (emptyV (U := U₀)), eW.symm (emptyV (U := U₀)),
      bisimType_of_eq (by rw [uniIterSet_child]; simp only [eW, Equiv.apply_symm_apply])⟩
  rw [uniIterSet_eq_wIterSet] at hinh ⊢
  exact isRegularV_wIterSet u₀Code (fun x ↦ decode₀ (u₀Equiv x)) hinh

/-- Bisimilarity of `embedIterSet (wIterSet idx₀ ar₀)` with an ambient `wIterSet`. -/
def bisimType_embedIterSet_wIterSet (decode₀ : U₀ → U)
    (elEquiv₀ : ∀ b : U₀, El (decode₀ b) ≃ TarskiUniverse.El (U := U₀) b)
    (idx₀ : U₀) (ar₀ : TarskiUniverse.El (U := U₀) idx₀ → U₀) :
    BisimType (embedIterSet decode₀ elEquiv₀ (wIterSet (U := U₀) idx₀ ar₀))
      (wIterSet (decode₀ idx₀) (fun i ↦ decode₀ (ar₀ (elEquiv₀ idx₀ i)))) := by
  let ar₁ : El (decode₀ idx₀) → U := fun i ↦ decode₀ (ar₀ (elEquiv₀ idx₀ i))
  let eTree : WType (fun i : El (decode₀ idx₀) ↦ El (ar₁ i)) ≃
      WType (fun i₀ : TarskiUniverse.El (U := U₀) idx₀ ↦ TarskiUniverse.El (U := U₀) (ar₀ i₀)) :=
    WType.mapEquiv (elEquiv₀ idx₀) (fun i ↦ elEquiv₀ (ar₀ (elEquiv₀ idx₀ i)))
  let eIdx : El (decode₀ (TarskiUniverse.wCode (U := U₀) idx₀ ar₀)) ≃
      El (wCode (decode₀ idx₀) ar₁) :=
    (elEquiv₀ _).trans ((TarskiUniverse.wEquiv (U := U₀) idx₀ ar₀).trans
      (eTree.symm.trans (wEquiv (decode₀ idx₀) ar₁).symm))
  refine ⟨fun k ↦ ⟨eIdx k, bisimType_of_eq ?_⟩, fun w ↦ ⟨eIdx.symm w, bisimType_of_eq ?_⟩⟩
  · simp only [eIdx, Equiv.trans_apply]
    rw [Equiv.apply_symm_apply, ← embedIterSet_wTreeToIterSet_eq decode₀ elEquiv₀ idx₀ ar₀,
      Equiv.apply_symm_apply]
  · simp only [eIdx, Equiv.symm_trans_apply, Equiv.symm_symm]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      ← embedIterSet_wTreeToIterSet_eq decode₀ elEquiv₀ idx₀ ar₀]

/-- For any `x₀ : IterativeSet U₀`, `embedIterSet (reaSet x₀)` is regular in `IterativeSet U`. -/
def isRegularV_embedIterSet_reaSet (decode₀ : U₀ → U)
    (elEquiv₀ : ∀ b : U₀, El (decode₀ b) ≃ TarskiUniverse.El (U := U₀) b)
    (x₀ : IterativeSet U₀) :
    IsRegularV (embedIterSet decode₀ elEquiv₀ (reaSet (U := U₀) x₀)) := by
  let idx₀ := (nodesArityFam x₀).1; let ar₀ := (nodesArityFam x₀).2
  have hb := bisimType_embedIterSet_wIterSet decode₀ elEquiv₀ idx₀ ar₀
  have hinh₀ :=
    (embedIterSet_memType_iff decode₀ elEquiv₀ x₀ (reaSet x₀)).1 (memType_self_reaSet x₀)
  exact (isRegularV_wIterSet (decode₀ idx₀) (fun i ↦ decode₀ (ar₀ (elEquiv₀ idx₀ i)))
    ⟨embedIterSet decode₀ elEquiv₀ x₀, memType_of_bisimType_right hb _ hinh₀⟩).congr hb.symm

end SubuniverseRegularity

/-- Constructive set-inaccessibility predicate on `IterativeSet U`. -/
@[expose] def IsSetInaccessibleV (a : IterativeSet U) : Type (max u v) :=
  IsRegularV a × BAll a (fun x ↦ BEx a (fun y ↦ SubsetType x y × IsRegularV y)) ×
    ULift.{v} (IsCZFModelV a)

/-- Constructive bisimulation invariance of `IsSetInaccessibleV`. -/
def IsSetInaccessibleV.congr {a b : IterativeSet U} (h : BisimType a b)
    (ha : IsSetInaccessibleV a) : IsSetInaccessibleV b := by
  rcases ha with ⟨hreg, hrea, ⟨hczf⟩⟩
  refine ⟨hreg.congr h, fun j ↦ ?_, ⟨hczf.congr h⟩⟩
  rcases h.bwd j with ⟨i, hij⟩; rcases hrea i with ⟨k, hsub, hregk⟩; rcases h.fwd k with ⟨l, hkl⟩
  exact ⟨l,
    fun γ hγ ↦ memType_of_bisimType_right hkl γ (hsub γ (memType_of_bisimType_right hij.symm γ hγ)),
    hregk.congr hkl⟩

/-- Every reflected universe set `uniIterSet` is set-inaccessible (`IsSetInaccessibleV`). -/
def isSetInaccessibleV_uniIterSet {U₀ : Type u} [TarskiUniverse.{u, u} U₀]
    (u₀Code : U) (u₀Equiv : El u₀Code ≃ U₀) (decode₀ : U₀ → U)
    (elEquiv₀ : ∀ b : U₀, El (decode₀ b) ≃ TarskiUniverse.El (U := U₀) b) :
    IsSetInaccessibleV (uniIterSet u₀Code u₀Equiv decode₀ elEquiv₀) := by
  let eW := uniIterSetEquiv u₀Code u₀Equiv decode₀ elEquiv₀
  refine ⟨isRegularV_uniIterSet u₀Code u₀Equiv decode₀ elEquiv₀, fun w ↦ ?_,
    ⟨isCZFModelV_uniIterSet u₀Code u₀Equiv decode₀ elEquiv₀⟩⟩
  let x₀ := eW w; let r₀ := reaSet (U := U₀) x₀; let w_r := eW.symm r₀
  have hr_eq : (uniIterSet u₀Code u₀Equiv decode₀ elEquiv₀).child w_r =
      embedIterSet decode₀ elEquiv₀ r₀ := by
    rw [uniIterSet_child]; exact congrArg _ (eW.apply_symm_apply r₀)
  refine ⟨w_r, fun γ hγ ↦ ?_, hr_eq.symm ▸ isRegularV_embedIterSet_reaSet decode₀ elEquiv₀ x₀⟩
  rw [hr_eq]; change MemType γ (embedIterSet decode₀ elEquiv₀ x₀) at hγ
  rcases hx₀ : x₀ with ⟨b, g⟩; rcases hx₀ ▸ hγ with ⟨i, hi⟩
  have hm₀ := subsetType_reaSet x₀ (g (elEquiv₀ b i)) (hx₀ ▸ memType_child ⟨b, g⟩ (elEquiv₀ b i))
  exact memType_of_bisimType_left hi.symm ((embedIterSet_memType_iff decode₀ elEquiv₀ _ r₀).1 hm₀)

/-! ### 2. Transfinite-Order Set-Inaccessibility (`IsSetInaccessibleOfOrderV`) & Lemmas 3.4–3.5 -/

/-- Set-unboundedness `∀ z ∈ b, ∃ y ∈ x, z ∈ y × y ∈ b` on `IterativeSet U`. -/
@[expose] def IsSetUnboundedInV (x b : IterativeSet U) : Type u :=
  BAll b (fun z ↦ BEx x (fun y ↦ MemType z y × MemType y b))

/-- Class-unboundedness `∀ z ∈ b, ∃ y ∈ b, z ∈ y × P y` on `IterativeSet U`. -/
@[expose] def IsClassUnboundedInV (P : IterativeSet U → Type w) (b : IterativeSet U) :
    Type (max u w) := BAll b (fun z ↦ BEx b (fun y ↦ MemType z y × P y))

/-- Bisimulation invariance of `IsSetUnboundedInV`. -/
def IsSetUnboundedInV.congr {x₁ x₂ b₁ b₂ : IterativeSet U}
    (hx : BisimType x₁ x₂) (hb : BisimType b₁ b₂) (hu : IsSetUnboundedInV x₁ b₁) :
    IsSetUnboundedInV x₂ b₂ := by
  exact fun i₂ ↦ let ⟨i₁, hi⟩ := hb.bwd i₂; let ⟨j₁, hz, hy⟩ := hu i₁; let ⟨j₂, hj⟩ := hx.fwd j₁
    ⟨j₂, memType_congr_both hi hj hz, memType_congr_both hj hb hy⟩

/-- Monotonicity of `IsSetUnboundedInV` in the first argument under `SubsetType`. -/
def IsSetUnboundedInV.mono_left {x₁ x₂ b : IterativeSet U}
    (hsub : SubsetType x₁ x₂) (hu : IsSetUnboundedInV x₁ b) : IsSetUnboundedInV x₂ b := by
  exact fun i ↦ let ⟨j₁, hz, hy⟩ := hu i; let ⟨j₂, hj⟩ := hsub (x₁.child j₁) (memType_child x₁ j₁)
    ⟨j₂, memType_of_bisimType_right hj _ hz, memType_of_bisimType_left hj hy⟩

/-- Constructive fiber `{y | ⟨c, y⟩ ∈ X}` separated from `sUnionV (sUnionV X)` via `memCode`. -/
@[expose] def fiberV (X c : IterativeSet U) : IterativeSet U :=
  sepByCode (sUnionV (sUnionV X)) (fun j ↦ memCode (kpairV c ((sUnionV (sUnionV X)).child j)) X)

/-- Bidirectional characterization `y ∈ fiberV X c ↔ ⟨c, y⟩ ∈ X`. -/
def memType_fiberV_iff (X c y : IterativeSet U) :
    TypeIff (MemType y (fiberV X c)) (MemType (kpairV c y) X) := by
  let dom := sUnionV (sUnionV X)
  let cd := fun j : El dom.head ↦ memCode (kpairV c (dom.child j)) X
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · rcases (memType_sepByCode_iff dom cd y).1 hm with ⟨j, wj, hyj⟩
    exact memType_of_bisimType_left (bisimType_kpairV_congr (BisimType.refl c) hyj.symm)
      (memCodeEquiv (kpairV c (dom.child j)) X wj)
  · have hu₁ := memType_sUnionV_of_memType (memType_upairV_right (singletonV c) (upairV c y)) hm
    rcases memType_sUnionV_of_memType (memType_upairV_right c y) hu₁ with ⟨j, hyj⟩
    have hm' := memType_of_bisimType_left (bisimType_kpairV_congr (BisimType.refl c) hyj) hm
    exact (memType_sepByCode_iff dom cd y).2 ⟨j, (memCodeEquiv _ X).symm hm', hyj⟩

/-- Bisimulation congruence for `fiberV`. -/
def bisimType_fiberV_congr {X₁ X₂ c₁ c₂ : IterativeSet U}
    (hX : BisimType X₁ X₂) (hc : BisimType c₁ c₂) : BisimType (fiberV X₁ c₁) (fiberV X₂ c₂) := by
  exact bisimType_of_ext
    (fun y hm ↦ (memType_fiberV_iff X₂ c₂ y).2 <|
      memType_congr_both (bisimType_kpairV_congr hc (BisimType.refl y)) hX
        ((memType_fiberV_iff X₁ c₁ y).1 hm))
    (fun y hm ↦ (memType_fiberV_iff X₁ c₁ y).2 <|
      memType_congr_both (bisimType_kpairV_congr hc.symm (BisimType.refl y)) hX.symm
        ((memType_fiberV_iff X₂ c₂ y).1 hm))

/-- Constructive `$a$-set-inaccessibility` (`IsSetInaccessibleOfOrderV a b` means `$b$ is
$a$-set-inaccessible`). -/
@[expose] def IsSetInaccessibleOfOrderV (a b : IterativeSet U) : Type (max u v) :=
  IsSetInaccessibleV b ×
    Σ x : El (tcV a).head → IterativeSet U,
      (∀ u₁ u₂ : El (tcV a).head,
        BisimType ((tcV a).child u₁) ((tcV a).child u₂) → BisimType (x u₁) (x u₂)) ×
      (∀ u : El (tcV a).head, IsSetUnboundedInV (x u) b) ×
      (∀ u : El (tcV a).head, BAll (x u) IsSetInaccessibleV) ×
      (∀ (u : El (tcV a).head) (y : El (x u).head) (d : El (tcV ((tcV a).child u)).head)
        (u' : El (tcV a).head),
        BisimType ((tcV ((tcV a).child u)).child d) ((tcV a).child u') →
        IsSetUnboundedInV (x u') ((x u).child y))

private def restrictOrderWitness {b c z : IterativeSet U} (hz : IsSetInaccessibleV z)
    (x : El (tcV b).head → IterativeSet U)
    (hx_ext : ∀ u₁ u₂, BisimType ((tcV b).child u₁) ((tcV b).child u₂) → BisimType (x u₁) (x u₂))
    (hx_inacc : ∀ u, BAll (x u) IsSetInaccessibleV)
    (hx_hered : ∀ u y d u', BisimType ((tcV ((tcV b).child u)).child d) ((tcV b).child u') →
      IsSetUnboundedInV (x u') ((x u).child y))
    (m : ∀ u : El (tcV c).head, MemType ((tcV c).child u) (tcV b))
    (hz_unb : ∀ u : El (tcV c).head, IsSetUnboundedInV (x (m u).1) z) :
    IsSetInaccessibleOfOrderV c z := by
  refine ⟨hz, fun u ↦ x (m u).1,
    fun u₁ u₂ hu ↦ hx_ext _ _ ((m u₁).2.symm.trans (hu.trans (m u₂).2)),
    hz_unb, fun u ↦ hx_inacc (m u).1, fun u y d u' hd ↦ ?_⟩
  rcases (bisimType_tcV_congr (m u).2).fwd d with ⟨d_b, hdb⟩
  exact hx_hered (m u).1 y d_b (m u').1 (hdb.symm.trans (hd.trans (m u').2))

/-- Order-argument bisimulation invariance of `IsSetInaccessibleOfOrderV`. -/
def IsSetInaccessibleOfOrderV.congr_order {a₁ a₂ b : IterativeSet U}
    (ha : BisimType a₁ a₂) (h : IsSetInaccessibleOfOrderV a₁ b) :
    IsSetInaccessibleOfOrderV a₂ b := by
  rcases h with ⟨hb, x₁, hx_ext, hx_unb, hx_inacc, hx_hered⟩
  let m : ∀ u₂ : El (tcV a₂).head, MemType ((tcV a₂).child u₂) (tcV a₁) :=
    fun u₂ ↦ let ⟨u₁, hu⟩ := (bisimType_tcV_congr ha).bwd u₂; ⟨u₁, hu.symm⟩
  exact restrictOrderWitness hb x₁ hx_ext hx_inacc hx_hered m (fun u₂ ↦ hx_unb (m u₂).1)

/-- Target-argument bisimulation invariance of `IsSetInaccessibleOfOrderV`. -/
def IsSetInaccessibleOfOrderV.congr_target {a b₁ b₂ : IterativeSet U}
    (hb : BisimType b₁ b₂) (h : IsSetInaccessibleOfOrderV a b₁) :
    IsSetInaccessibleOfOrderV a b₂ := by
  rcases h with ⟨hb₁, x, hx_ext, hx_unb, hx_inacc, hx_hered⟩
  exact ⟨hb₁.congr hb, x, hx_ext, fun u ↦ (hx_unb u).congr (BisimType.refl _) hb, hx_inacc,
    hx_hered⟩

/-- Downward closure of `IsSetInaccessibleOfOrderV` along `tcV`. -/
def isSetInaccessibleOfOrderV_of_memType_tcV {a b c : IterativeSet U}
    (hab : IsSetInaccessibleOfOrderV b a) (hc : MemType c (tcV b)) :
    IsSetInaccessibleOfOrderV c a := by
  rcases hab with ⟨ha, x, hx_ext, hx_unb, hx_inacc, hx_hered⟩
  let m := fun u : El (tcV c).head ↦ memType_tcV_trans (memType_child (tcV c) u) hc
  exact restrictOrderWitness ha x hx_ext hx_inacc hx_hered m (fun u ↦ hx_unb (m u).1)

/-- Constructive characterization of `$b$-set-inaccessibility` of a set-inaccessible `a`. -/
def isSetInaccessibleOfOrderV_iff {a b : IterativeSet U} (ha : IsSetInaccessibleV a) :
    TypeIff (IsSetInaccessibleOfOrderV b a)
      (BAll b (fun c ↦ IsClassUnboundedInV (IsSetInaccessibleOfOrderV c) a)) := by
  refine ⟨fun hab i k ↦ ?_, fun hUnb ↦ ?_⟩
  · let mc := memType_tcV_of_memType (memType_child b i)
    rcases hab with ⟨_, x, hx_ext, hx_unb, hx_inacc, hx_hered⟩
    rcases hx_unb mc.1 k with ⟨j, hzv, l, hvl⟩
    let m := fun d ↦ memType_tcV_trans (memType_child _ d) (memType_child (tcV b) mc.1)
    have hmem := restrictOrderWitness (hx_inacc mc.1 j) x hx_ext hx_inacc hx_hered m
      (fun d ↦ hx_hered mc.1 j d (m d).1 (m d).2)
    exact ⟨l, memType_of_bisimType_right hvl _ hzv, (hmem.congr_order mc.2.symm).congr_target hvl⟩
  · have hTcUnb : ∀ u : El (tcV b).head,
        IsClassUnboundedInV (IsSetInaccessibleOfOrderV ((tcV b).child u)) a := by
      rcases b with ⟨b_idx, b_ch⟩
      exact tcVMkCases (P := fun d ↦ IsClassUnboundedInV (IsSetInaccessibleOfOrderV d) a) b_idx b_ch
        (fun z ↦ hUnb z) (fun z w k ↦ let ⟨l, hzl, hvl⟩ := hUnb z k
          ⟨l, hzl, isSetInaccessibleOfOrderV_of_memType_tcV hvl (memType_child (tcV (b_ch z)) w)⟩)
    let hvOrd := fun u k ↦ (hTcUnb u k).2.2; let fam := fun u k ↦ (hvOrd u k).2.1
    let Y₁ : IterativeSet U := WType.mk (sigmaCode (tcV b).head fun _ ↦ a.head) fun p ↦
      let uk := sigmaEquiv (tcV b).head (fun _ ↦ a.head) p
      kpairV ((tcV b).child uk.1) (a.child (hTcUnb uk.1 uk.2).1)
    let c₂ := fun u₁ k₁ ↦ sigmaCode (tcV ((tcV b).child u₁)).head fun u₂ ↦ (fam u₁ k₁ u₂).head
    let c₁ : El (tcV b).head → U := fun u₁ ↦ sigmaCode a.head (c₂ u₁)
    let Y₂ : IterativeSet U := WType.mk (sigmaCode (tcV b).head c₁) fun p ↦
      let s₁ := sigmaEquiv (tcV b).head c₁ p; let s₂ := sigmaEquiv a.head (c₂ s₁.1) s₁.2
      let s₃ := sigmaEquiv (tcV ((tcV b).child s₁.1)).head (fun u₂ ↦ (fam s₁.1 s₂.1 u₂).head) s₂.2
      kpairV ((tcV ((tcV b).child s₁.1)).child s₃.1) ((fam s₁.1 s₂.1 s₃.1).child s₃.2)
    let Y : IterativeSet U := bUnionV Y₁ Y₂
    let y : El (tcV b).head → IterativeSet U := fun u ↦ fiberV Y ((tcV b).child u)
    have hfam_sub_y : ∀ u₁ k₁ u₂ u,
        BisimType ((tcV b).child u) ((tcV ((tcV b).child u₁)).child u₂) →
        SubsetType (fam u₁ k₁ u₂) (y u) := fun u₁ k₁ u₂ u hdu γ ⟨q, hγq⟩ ↦ by
      refine memType_of_bisimType_left hγq.symm
        ((memType_fiberV_iff Y ((tcV b).child u) _).2 (memType_bUnionV_right Y₁ Y₂ ?_))
      let p₃ := (sigmaEquiv (tcV ((tcV b).child u₁)).head
        (fun z ↦ (fam u₁ k₁ z).head)).symm ⟨u₂, q⟩
      let p₂ := (sigmaEquiv a.head (c₂ u₁)).symm ⟨k₁, p₃⟩
      let idx := (sigmaEquiv (tcV b).head c₁).symm ⟨u₁, p₂⟩
      refine ⟨idx, (bisimType_kpairV_congr hdu (BisimType.refl _)).trans (bisimType_of_eq ?_)⟩
      dsimp only [Y₂, WType.child_mk, idx, p₂, p₃]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hy_prop : ∀ u (j : El (y u).head), IsSetInaccessibleV ((y u).child j) ×
        ∀ (d' : El (tcV ((tcV b).child u)).head) (u' : El (tcV b).head),
          BisimType ((tcV ((tcV b).child u)).child d') ((tcV b).child u') →
          IsSetUnboundedInV (y u') ((y u).child j) := fun u j ↦ by
      rcases memType_bUnionV_elim
        ((memType_fiberV_iff Y ((tcV b).child u) ((y u).child j)).1 (memType_child (y u) j)) with
        ⟨p, hp⟩ | ⟨p, hp⟩
      · let uk := sigmaEquiv (tcV b).head (fun _ ↦ a.head) p
        rcases bisimType_of_kpairV_bisimType hp with ⟨hd, hw⟩
        exact ⟨(hvOrd uk.1 uk.2).1.congr hw.symm, fun d' u' hu' ↦
          let s := (bisimType_tcV_congr hd).fwd d'
          (((hvOrd uk.1 uk.2).2.2.2.1 s.1).mono_left
            (hfam_sub_y uk.1 uk.2 s.1 u' (hu'.symm.trans s.2))).congr (BisimType.refl _) hw.symm⟩
      · let s₁ := sigmaEquiv (tcV b).head c₁ p; let s₂ := sigmaEquiv a.head (c₂ s₁.1) s₁.2
        let s₃ := sigmaEquiv (tcV ((tcV b).child s₁.1)).head _ s₂.2
        rcases bisimType_of_kpairV_bisimType hp with ⟨hd, hw⟩
        exact ⟨((hvOrd s₁.1 s₂.1).2.2.2.2.1 s₃.1 s₃.2).congr hw.symm, fun d' u' hu' ↦
          let sd := (bisimType_tcV_congr hd).fwd d'
          let m₂ := memType_tcV_trans (memType_child _ sd.1) (memType_child _ s₃.1)
          (((hvOrd s₁.1 s₂.1).2.2.2.2.2 s₃.1 s₃.2 sd.1 m₂.1 m₂.2).mono_left
            (hfam_sub_y s₁.1 s₂.1 m₂.1 u' (hu'.symm.trans (sd.2.trans m₂.2)))).congr
            (BisimType.refl _) hw.symm⟩
    refine ⟨ha, y, fun u₁ u₂ hu ↦ bisimType_fiberV_congr (BisimType.refl Y) hu, fun u k ↦ ?_,
      fun u j ↦ (hy_prop u j).1, fun u j ↦ (hy_prop u j).2⟩
    rcases (memType_fiberV_iff Y ((tcV b).child u) (a.child (hTcUnb u k).1)).2
      (memType_bUnionV_left Y₁ Y₂ ⟨(sigmaEquiv (tcV b).head (fun _ ↦ a.head)).symm ⟨u, k⟩,
        bisimType_of_eq (by dsimp only [Y₁, WType.child_mk]; rw [Equiv.apply_symm_apply])⟩) with
      ⟨j, hvj⟩
    exact ⟨j, memType_of_bisimType_right hvj _ (hTcUnb u k).2.1,
      memType_of_bisimType_left hvj (memType_child a (hTcUnb u k).1)⟩

end ConstructiveInaccessibles

end Papers.arxiv_2402_15074
