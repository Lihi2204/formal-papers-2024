module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Engström, "Generalized quantifiers
   using team semantics", arXiv:2404.17295, https://arxiv.org/abs/2404.17295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Semantics
public import Papers.arxiv_2404_17295.Teams
public import Papers.arxiv_2404_17295.FOFormula
public import Papers.arxiv_2404_17295.DependenceLogic
public import Papers.arxiv_2404_17295.MtLogic
public import Papers.arxiv_2404_17295.ExistentialSecondOrder
public import Papers.arxiv_2404_17295.GeneralizedQuantifiers
public import Papers.arxiv_2404_17295.ESOQLogic
public import Papers.arxiv_2404_17295.ESOQCombinators

/-!
# Translations `mt(Q) ≤ ESO(Q)` and `D(Q) ≤ ESO(Q)`

Formalization of the Section 3 upper-bound translations (`quantifiers_by_teams_arxiv.tex`,
lines 937–948) for arbitrary generalized quantifier families `Q`:

1. `exists_esoQFormula_mtQModels`, `exists_esoQSentence_mtQModels`: `mt(Q) ≤ ESO(Q)` for
   formulas and sentences.
2. `exists_esoQFormula_dqModels`, `exists_esoQSentence_dqModels`: `D(Q) ≤ ESO(Q)` for
   formulas and sentences (without assuming monotonicity or `¬ Q ∅`).
-/

namespace Papers.arxiv_2404_17295

open FirstOrder FirstOrder.Language

universe u w uq u' v

public section

variable {L : Language.{u, w}} {ι : Type uq} {arity : ι → ℕ} {V : Type u'} {M : Type v}

/-! ## Section 1: Shared Atomic and Sentence Combinators -/

private noncomputable def esoQLitFormula [DecidableEq V] {n : ℕ} (isD : Bool) (xs : Fin n → V)
    (ℓ : Literal L V) (hℓ : ℓ.fv ⊆ tupleFinset xs) : ESOQFormula L arity n :=
  let r0 : ESOQMatrix L arity [n] n :=
    esoQRelAtom (L := L) (arity := arity) (as := [n]) 0 rfl id
  let mat := qLitToMatrix (arity := arity) xs ℓ hℓ
  let body := esoQAllN (if isD then .or (.neg r0) mat else esoQIff r0 mat)
  { arities := [], body := body }

private lemma realize_esoQLitFormula (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [DecidableEq V] [L.Structure M] [Nonempty M] {n : ℕ} {xs : Fin n → V}
    (hxs : Function.Injective xs) (isD : Bool) (ℓ : Literal L V)
    (hℓ : ℓ.fv ⊆ tupleFinset xs) {X : DomTeam V M} (hdom : X.dom = tupleFinset xs) :
    (esoQLitFormula (arity := arity) isD xs ℓ hℓ).Realize Q M (X.relOf xs) ↔
      if isD then (∀ s ∈ X, ℓ.Realize (toTotal s))
      else (∀ s, HasDom s X.dom → (s ∈ X ↔ ℓ.Realize (toTotal s))) := by
  let r0 : ESOQMatrix L arity [n] n :=
    esoQRelAtom (L := L) (arity := arity) (as := [n]) 0 rfl id
  let mat := qLitToMatrix (arity := arity) xs ℓ hℓ
  have hr0 : ∀ (Rs : ∀ j : Fin ([] : List ℕ).length, (Fin ([][j]) → M) → Prop) (a : Fin n → M),
      r0.Realize Q M (esoConsRel (fun a ↦ a ∈ X.relOf xs) Rs) a ↔ assignOfTuple xs a ∈ X :=
    fun Rs a ↦ (realize_esoQRelAtom Q (esoConsRel (fun a ↦ a ∈ X.relOf xs) Rs) 0 rfl id a).trans
      (mem_relOf_iff_assignOfTuple hxs hdom a)
  have hmat : ∀ (Rs : ∀ j : Fin ([] : List ℕ).length, (Fin ([][j]) → M) → Prop) (a : Fin n → M),
      mat.Realize Q M (esoConsRel (fun a ↦ a ∈ X.relOf xs) Rs) a ↔
        ℓ.Realize (toTotal (assignOfTuple xs a)) :=
    fun Rs a ↦ realize_qLitToMatrix Q hxs a _ ℓ hℓ
  cases isD <;> simp only [esoQLitFormula, ESOQFormula.realize_iff, Bool.false_eq_true, ↓reduceIte]
  · constructor
    · rintro ⟨Rs, hbody⟩ s hds
      have ha := (realize_esoQIff Q _ _ _ _).mp
        ((realize_esoQAllN Q _ _).mp hbody (fun i ↦ toTotal s (xs i)))
      rw [hr0, hmat, ← eq_assignOfTuple hxs (hdom ▸ hds)] at ha; exact ha
    · intro h
      refine ⟨fun i ↦ Fin.elim0 (i.cast rfl), (realize_esoQAllN Q _ _).mpr fun a ↦
        (realize_esoQIff Q _ a _ _).mpr ?_⟩
      rw [hr0, hmat]; exact h _ (hdom ▸ hasDom_assignOfTuple xs a)
  · constructor
    · rintro ⟨Rs, hbody⟩ s hs
      have ha := (realize_esoQAllN Q _ _).mp hbody (fun i ↦ toTotal s (xs i))
      rw [ESOQMatrix.realize_or, ESOQMatrix.realize_neg, hr0, hmat,
        ← eq_assignOfTuple hxs (hdom ▸ X.mem_dom s hs)] at ha
      exact ha.elim (fun hn ↦ absurd hs hn) id
    · intro h
      refine ⟨fun i ↦ Fin.elim0 (i.cast rfl), (realize_esoQAllN Q _ _).mpr fun a ↦ ?_⟩
      rw [ESOQMatrix.realize_or, ESOQMatrix.realize_neg, hr0, hmat, imp_iff_not_or.symm]
      exact h _
where
  imp_iff_not_or {p q : Prop} : (p → q) ↔ (¬ p ∨ q) := by tauto

private def esoQSentenceOfZero (Θ₀ : ESOQFormula L arity 0) : ESOQSentence L arity :=
  let r0 : ESOQMatrix L arity (0 :: Θ₀.arities) 0 :=
    esoQRelAtom (L := L) (arity := arity) (as := 0 :: Θ₀.arities) 0 rfl Fin.elim0
  { arities := 0 :: Θ₀.arities, body := .and r0 Θ₀.body }

private lemma realize_esoQSentenceOfZero (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] (Θ₀ : ESOQFormula L arity 0) :
    (esoQSentenceOfZero Θ₀).Realize Q M ↔ Θ₀.Realize Q M Set.univ := by
  simp only [esoQSentenceOfZero, ESOQFormula.realize_iff]
  rw [ESOQSentence.realize_iff]
  constructor
  · rintro ⟨Rs, hr, hsub⟩
    have hr' := (realize_esoQRelAtom Q Rs 0 rfl Fin.elim0 Fin.elim0).mp hr
    have hRs : esoConsRel (fun a ↦ a ∈ (Set.univ : Set (Fin 0 → M)))
        (fun i ↦ Rs i.succ) = Rs := by
      funext i a; cases i using Fin.cases with
      | zero =>
        have ha : a = Fin.elim0 := funext fun ⟨k, hk⟩ ↦ absurd hk (Nat.not_lt_zero k)
        exact propext ⟨fun _ ↦ ha ▸ hr', fun _ ↦ Set.mem_univ _⟩
      | succ _ => rfl
    exact ⟨fun i ↦ Rs i.succ, hRs ▸ hsub⟩
  · rintro ⟨Rs, hsub⟩
    refine ⟨esoConsRel (fun _ ↦ True) Rs, ?_, hsub⟩
    exact (realize_esoQRelAtom Q (esoConsRel (fun _ ↦ True) Rs) 0 rfl Fin.elim0 Fin.elim0).mpr
      (by simp [esoConsRel_zero])

/-! ## Section 2: Translation `mt(Q) ≤ ESO(Q)` -/

section MtQToESOQ

private lemma mtQModels_bin_step [DecidableEq V] [L.Structure M] [Nonempty M]
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)) (isAnd : Bool)
    {n : ℕ} {xs : Fin n → V} (hxs : Function.Injective xs)
    {φ ψ : MtQFormula L arity V} {Θ₁ Θ₂ : ESOQFormula L arity n}
    (ih₁ : ∀ {Y : DomTeam V M}, Y.dom = tupleFinset xs →
      (MtQModels Q Y φ ↔ Θ₁.Realize Q M (Y.relOf xs)))
    (ih₂ : ∀ {Z : DomTeam V M}, Z.dom = tupleFinset xs →
      (MtQModels Q Z ψ ↔ Θ₂.Realize Q M (Z.relOf xs)))
    {X : DomTeam V M} (hdom : X.dom = tupleFinset xs) :
    (∃ Y Z : DomTeam V M,
      (if isAnd then X.IsInter Y Z else X.IsUnion Y Z) ∧
        MtQModels Q Y φ ∧ MtQModels Q Z ψ) ↔
      (esoQBinOp isAnd Θ₁ Θ₂).Realize Q M (X.relOf xs) := by
  rw [realize_esoQBinOp]
  constructor
  · rintro ⟨Y, Z, hYZ, hY, hZ⟩
    have hYd : Y.dom = tupleFinset xs := by cases isAnd <;> exact hYZ.1.trans hdom
    have hZd : Z.dom = tupleFinset xs := by cases isAnd <;> exact hYZ.2.1.trans hdom
    refine ⟨Y.relOf xs, Z.relOf xs, fun a ↦ ?_, (ih₁ hYd).mp hY, (ih₂ hZd).mp hZ⟩
    simp only [mem_relOf_iff_assignOfTuple hxs hdom, mem_relOf_iff_assignOfTuple hxs hYd,
      mem_relOf_iff_assignOfTuple hxs hZd]
    cases isAnd <;> exact hYZ.2.2 _
  · rintro ⟨R₁, R₂, hlink, h1, h2⟩
    let Y := teamOfRel xs (fun a ↦ a ∈ R₁); let Z := teamOfRel xs (fun a ↦ a ∈ R₂)
    have hYdom : Y.dom = tupleFinset xs := teamOfRel_dom _ _
    have hZdom : Z.dom = tupleFinset xs := teamOfRel_dom _ _
    have hYrel : Y.relOf xs = R₁ := relOf_teamOfRel hxs _
    have hZrel : Z.relOf xs = R₂ := relOf_teamOfRel hxs _
    refine ⟨Y, Z, ?_, (ih₁ hYdom).mpr (by rwa [hYrel]), (ih₂ hZdom).mpr (by rwa [hZrel])⟩
    have hmem : ∀ s, s ∈ X ↔ if isAnd then s ∈ Y ∧ s ∈ Z else s ∈ Y ∨ s ∈ Z := fun s ↦ by
      by_cases hds : HasDom s (tupleFinset xs)
      · rw [eq_assignOfTuple hxs hds, ← mem_relOf_iff_assignOfTuple hxs hdom,
          ← mem_relOf_iff_assignOfTuple hxs hYdom, ← mem_relOf_iff_assignOfTuple hxs hZdom,
          hYrel, hZrel]
        exact hlink _
      · cases isAnd
        · exact ⟨fun h ↦ absurd (hdom ▸ X.mem_dom s h) hds, fun h ↦ h.elim
            (fun h1 ↦ absurd (hYdom ▸ Y.mem_dom s h1) hds)
            (fun h2 ↦ absurd (hZdom ▸ Z.mem_dom s h2) hds)⟩
        · exact ⟨fun h ↦ absurd (hdom ▸ X.mem_dom s h) hds,
            fun h ↦ absurd (hYdom ▸ Y.mem_dom s h.1) hds⟩
    cases isAnd <;> exact ⟨hYdom.trans hdom.symm, hZdom.trans hdom.symm,
      fun s ↦ by simpa using hmem s⟩

private noncomputable def gqMtStep [DecidableEq V] (i : ι) {n : ℕ} (xs : Fin n → V)
    (zs : Fin (arity i) → V)
    (sub : ∀ (m : ℕ) (ys : Fin m → V), tupleFinset ys = tupleFinset xs ∪ tupleFinset zs →
      ESOQFormula L arity m) : ESOQFormula L arity n :=
  let m := (appendVars xs (tupleList zs)).1
  let ys := (appendVars xs (tupleList zs)).2
  let hys : tupleFinset ys = tupleFinset xs ∪ tupleFinset zs := by
    rw [tupleFinset_appendVars, tupleList_toFinset]
  let ws := (Classical.choose (Classical.choose_spec (exists_sdiff_tuple xs zs)))
  let hws_eq : tupleFinset ws = tupleFinset xs \ tupleFinset zs :=
    (Classical.choose_spec (Classical.choose_spec (exists_sdiff_tuple xs zs))).2
  let hwsX : tupleFinset ws ⊆ tupleFinset xs := by rw [hws_eq]; exact Finset.sdiff_subset
  let hysWZ : tupleFinset ys ⊆ tupleFinset ws ∪ tupleFinset zs := by
    rw [hys, hws_eq, Finset.sdiff_union_self_eq_union]
  let Θ := sub m ys hys
  esoQQuantPair Θ (gqLinkMatrix (L := L) i xs ys zs ws hwsX hysWZ Θ.arities)

private lemma realize_gqMtStep [DecidableEq V] [L.Structure M] [Nonempty M]
    (Q : ∀ j : ι, GeneralizedQuantifier.{v} (arity j))
    (i : ι) {n : ℕ} {xs : Fin n → V} (hxs : Function.Injective xs)
    {zs : Fin (arity i) → V} (hzs : Function.Injective zs)
    {φ : MtQFormula L arity V}
    (sub : ∀ (m : ℕ) (ys : Fin m → V), tupleFinset ys = tupleFinset xs ∪ tupleFinset zs →
      ESOQFormula L arity m)
    (ih : ∀ {m : ℕ} {ys : Fin m → V} (hys : tupleFinset ys = tupleFinset xs ∪ tupleFinset zs),
      Function.Injective ys → ∀ {Y : DomTeam V M}, Y.dom = tupleFinset ys →
      (MtQModels Q Y φ ↔ (sub m ys hys).Realize Q M (Y.relOf ys)))
    {X : DomTeam V M} (hdom : X.dom = tupleFinset xs) :
    MtQModels Q X (.gq i zs φ) ↔ (gqMtStep i xs zs sub).Realize Q M (X.relOf xs) := by
  let m := (appendVars xs (tupleList zs)).1
  let ys := (appendVars xs (tupleList zs)).2
  have hys_inj : Function.Injective ys := appendVars_inj hxs _
  have hys_eq : tupleFinset ys = tupleFinset xs ∪ tupleFinset zs := by
    rw [tupleFinset_appendVars, tupleList_toFinset]
  let hspec := Classical.choose_spec (exists_sdiff_tuple xs zs)
  let ws := Classical.choose hspec
  have hws_inj : Function.Injective ws := (Classical.choose_spec hspec).1
  have hws_eq : tupleFinset ws = tupleFinset xs \ tupleFinset zs := (Classical.choose_spec hspec).2
  change _ ↔ (esoQQuantPair (sub m ys hys_eq) (gqLinkMatrix i xs ys zs ws _ _ _)).Realize Q M _
  rw [realize_esoQQuantPair_iff Q (P := fun R_Y ↦
      (teamOfRel ys fun a ↦ a ∈ R_Y).teamGQ (Q i) zs = X.teamExList (tupleList zs))
    (sub m ys hys_eq) (X.relOf xs) _ (fun R_Y Rs' ↦ by
      have hr := realize_gqLinkMatrix (L := L) Q i hxs hys_inj hzs hws_inj hws_eq hys_eq
        Rs' X (teamOfRel ys fun a ↦ a ∈ R_Y) hdom (teamOfRel_dom _ _)
      rwa [relOf_teamOfRel hys_inj] at hr)]
  constructor
  · rintro ⟨Y, hzsY, hYeq, hY⟩
    have hYdom : Y.dom = tupleFinset ys := by
      have hsd : Y.dom \ tupleFinset zs = tupleFinset xs \ tupleFinset zs := by
        have h1 := congrArg DomTeam.dom hYeq
        rw [DomTeam.teamGQ_dom, DomTeam.teamExList_dom_eq, tupleList_toFinset, hdom] at h1
        exact h1
      have hsub : tupleFinset zs ⊆ Y.dom :=
        Finset.image_subset_iff.mpr fun j _ ↦ hzsY j
      rw [hys_eq, ← Finset.sdiff_union_of_subset hsub, hsd, Finset.sdiff_union_self_eq_union]
    have hteam : teamOfRel ys (fun a ↦ a ∈ Y.relOf ys) = Y := by
      refine DomTeam.ext ((teamOfRel_dom _ _).trans hYdom.symm) fun s ↦ ?_
      rw [mem_teamOfRel_iff]
      refine ⟨fun ⟨hds, a, ha, hsa⟩ ↦ ?_, fun hs ↦ ?_⟩
      · have hmem : assignOfTuple ys a ∈ Y :=
          (mem_relOf_iff_assignOfTuple hys_inj hYdom a).mp ha
        rwa [assignOfTuple_eq_of_eq hys_inj hds hsa] at hmem
      · have hds : HasDom s (tupleFinset ys) := hYdom ▸ Y.mem_dom s hs
        refine ⟨hds, fun k ↦ toTotal s (ys k), ?_, fun k ↦
          (some_toTotal_of_mem_dom hds (mem_tupleFinset_iff.mpr ⟨k, rfl⟩)).symm⟩
        change (fun k ↦ toTotal s (ys k)) ∈ Y.relOf ys
        rwa [mem_relOf_iff_assignOfTuple hys_inj hYdom, ← eq_assignOfTuple hys_inj hds]
    exact ⟨Y.relOf ys, by rwa [hteam], (ih hys_eq hys_inj hYdom).mp hY⟩
  · rintro ⟨R_Y, hlink, hsub⟩
    let Y := teamOfRel ys (fun a ↦ a ∈ R_Y)
    have hYdom : Y.dom = tupleFinset ys := teamOfRel_dom _ _
    have hYrel : Y.relOf ys = R_Y := relOf_teamOfRel hys_inj _
    refine ⟨Y, fun j ↦ ?_, hlink, (ih hys_eq hys_inj hYdom).mpr (by rwa [hYrel])⟩
    rw [hYdom, hys_eq]
    exact Finset.mem_union_right _ (mem_tupleFinset_iff.mpr ⟨j, rfl⟩)

private lemma fv_subset_union_of_sdiff [DecidableEq V] {A B C : Finset V}
    (h : A \ B ⊆ C) : A ⊆ C ∪ B := fun v hv ↦ by
  by_cases hvB : v ∈ B
  · exact Finset.mem_union_right _ hvB
  · exact Finset.mem_union_left _ (h (Finset.mem_sdiff.mpr ⟨hv, hvB⟩))

/-- Constructive translation of an `mt(Q)` formula `φ` along an injective tuple `xs`
covering `fv(φ)` into `ESOQFormula L arity n` (assuming injective quantifier tuples). -/
noncomputable def mtQToESOQ [DecidableEq V] :
    ∀ {n : ℕ} (xs : Fin n → V) (φ : MtQFormula L arity V),
      φ.fv ⊆ tupleFinset xs → ESOQFormula L arity n
  | _, xs, .lit ℓ, hfv => esoQLitFormula false xs ℓ hfv
  | _, xs, .and φ ψ, hfv =>
      esoQBinOp true (mtQToESOQ xs φ (Finset.Subset.trans Finset.subset_union_left hfv))
        (mtQToESOQ xs ψ (Finset.Subset.trans Finset.subset_union_right hfv))
  | _, xs, .or φ ψ, hfv =>
      esoQBinOp false (mtQToESOQ xs φ (Finset.Subset.trans Finset.subset_union_left hfv))
        (mtQToESOQ xs ψ (Finset.Subset.trans Finset.subset_union_right hfv))
  | _, xs, .extAnd φ ψ, hfv =>
      esoQExtOp true (mtQToESOQ xs φ (Finset.Subset.trans Finset.subset_union_left hfv))
        (mtQToESOQ xs ψ (Finset.Subset.trans Finset.subset_union_right hfv))
  | _, xs, .extOr φ ψ, hfv =>
      esoQExtOp false (mtQToESOQ xs φ (Finset.Subset.trans Finset.subset_union_left hfv))
        (mtQToESOQ xs ψ (Finset.Subset.trans Finset.subset_union_right hfv))
  | _, xs, .ex x φ, hfv =>
      if hx : x ∈ tupleFinset xs then
        esoQQuantMem false (mem_tupleFinset_iff.mp hx).choose
          (mtQToESOQ xs φ (Finset.insert_eq_of_mem hx ▸ fv_subset_insert_of_erase hfv))
      else
        esoQQuantNotMem false (mtQToESOQ (Fin.snoc xs x) φ
          (tupleFinset_snoc xs x ▸ fv_subset_insert_of_erase hfv))
  | _, xs, .all x φ, hfv =>
      if hx : x ∈ tupleFinset xs then
        esoQQuantMem true (mem_tupleFinset_iff.mp hx).choose
          (mtQToESOQ xs φ (Finset.insert_eq_of_mem hx ▸ fv_subset_insert_of_erase hfv))
      else
        esoQQuantNotMem true (mtQToESOQ (Fin.snoc xs x) φ
          (tupleFinset_snoc xs x ▸ fv_subset_insert_of_erase hfv))
  | _, xs, .gq i zs φ, hfv =>
      gqMtStep i xs zs fun _ ys hys ↦
        mtQToESOQ ys φ (hys ▸ fv_subset_union_of_sdiff hfv)

/-- Condition that every generalized quantifier binder `Q_i x̄` inside an `mt(Q)` formula uses a
tuple of distinct variables (`Function.Injective x̄`). -/
@[expose] def MtQFormula.InjQuantifiers : MtQFormula L arity V → Prop
  | .lit _ => True
  | .and φ ψ | .or φ ψ | .extAnd φ ψ | .extOr φ ψ => φ.InjQuantifiers ∧ ψ.InjQuantifiers
  | .ex _ φ | .all _ φ => φ.InjQuantifiers
  | .gq _ xs φ => Function.Injective xs ∧ φ.InjQuantifiers

private lemma mtQModels_quant_step [DecidableEq V] [L.Structure M] [Nonempty M]
    (Q : ∀ j : ι, GeneralizedQuantifier.{v} (arity j)) (isAll : Bool) {n : ℕ}
    {xs : Fin n → V} (hxs : Function.Injective xs) (x : V) {φ : MtQFormula L arity V}
    (hfv : φ.fv.erase x ⊆ tupleFinset xs)
    (ih : ∀ {m : ℕ} {ys : Fin m → V}, Function.Injective ys →
      (h : φ.fv ⊆ tupleFinset ys) → ∀ {Y : DomTeam V M}, Y.dom = tupleFinset ys →
      (MtQModels Q Y φ ↔ (mtQToESOQ ys φ h).Realize Q M (Y.relOf ys)))
    {X : DomTeam V M} (hdom : X.dom = tupleFinset xs) :
    (∃ Y : DomTeam V M, x ∈ Y.dom ∧
        (if isAll then Y.teamAll x else Y.teamEx x) = X.teamEx x ∧ MtQModels Q Y φ) ↔
      (if hx : x ∈ tupleFinset xs then
          esoQQuantMem isAll (mem_tupleFinset_iff.mp hx).choose
            (mtQToESOQ xs φ (Finset.insert_eq_of_mem hx ▸ fv_subset_insert_of_erase hfv))
        else esoQQuantNotMem isAll (mtQToESOQ (Fin.snoc xs x) φ
            (tupleFinset_snoc xs x ▸ fv_subset_insert_of_erase hfv))).Realize
        Q M (X.relOf xs) := by
  by_cases hx : x ∈ tupleFinset xs
  · simp only [hx, ↓reduceDIte, realize_esoQQuantMem]
    have hj : xs (mem_tupleFinset_iff.mp hx).choose = x :=
      (mem_tupleFinset_iff.mp hx).choose_spec
    constructor
    · rintro ⟨Y, hxY, hYop, hY⟩
      have hYdom : Y.dom = tupleFinset xs := by
        have heq : Y.dom.erase x = X.dom.erase x := by
          cases isAll <;> simpa using congrArg DomTeam.dom hYop
        rw [dom_eq_insert_of_erase_eq hxY heq, hdom, Finset.insert_eq_of_mem hx]
      refine ⟨Y.relOf xs, ?_, (ih hxs _ hYdom).mp hY⟩
      rw [← hj] at hYop; exact (quant_eq_iff_relOf_mem hxs hdom hYdom _ isAll).mp hYop
    · rintro ⟨R_Y, hlink, hY⟩
      let Y := teamOfRel (M := M) xs (fun a ↦ a ∈ R_Y)
      have hYdom : Y.dom = tupleFinset xs := teamOfRel_dom _ _
      have hYrel : Y.relOf xs = R_Y := relOf_teamOfRel hxs _
      refine ⟨Y, hYdom.symm ▸ hx, ?_, (ih hxs _ hYdom).mpr (by rwa [hYrel])⟩
      rw [← hj]
      exact (quant_eq_iff_relOf_mem hxs hdom hYdom _ isAll).mpr (by rwa [hYrel])
  · simp only [hx, ↓reduceDIte, realize_esoQQuantNotMem]
    have hsnoc := snoc_injective hxs hx
    constructor
    · rintro ⟨Y, hxY, hYop, hY⟩
      have hYdom : Y.dom = tupleFinset (Fin.snoc xs x) := by
        have heq : Y.dom.erase x = X.dom.erase x := by
          cases isAll <;> simpa using congrArg DomTeam.dom hYop
        rw [dom_eq_insert_of_erase_eq hxY heq, hdom, tupleFinset_snoc]
      refine ⟨Y.relOf (Fin.snoc xs x),
        (quant_eq_iff_relOf_notMem hxs hx hdom hYdom isAll).mp hYop, (ih hsnoc _ hYdom).mp hY⟩
    · rintro ⟨R_Y, hlink, hY⟩
      let Y := teamOfRel (M := M) (Fin.snoc xs x) (fun a ↦ a ∈ R_Y)
      have hYdom : Y.dom = tupleFinset (Fin.snoc xs x) := teamOfRel_dom _ _
      have hYrel : Y.relOf (Fin.snoc xs x) = R_Y := relOf_teamOfRel hsnoc _
      have hxY : x ∈ Y.dom := by rw [hYdom, tupleFinset_snoc]; simp
      refine ⟨Y, hxY,
        (quant_eq_iff_relOf_notMem hxs hx hdom hYdom isAll).mpr (by rwa [hYrel]),
        (ih hsnoc _ hYdom).mpr (by rwa [hYrel])⟩

private lemma mtQModels_iff_realize_mtQToESOQ [DecidableEq V] [L.Structure M] [Nonempty M]
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    {n : ℕ} {xs : Fin n → V} (hxs : Function.Injective xs) {φ : MtQFormula L arity V}
    (hinj : φ.InjQuantifiers) (hfv : φ.fv ⊆ tupleFinset xs)
    {X : DomTeam V M} (hdom : X.dom = tupleFinset xs) :
    MtQModels Q X φ ↔ (mtQToESOQ xs φ hfv).Realize Q M (X.relOf xs) := by
  induction φ generalizing n xs X with
  | lit ℓ =>
    exact (realize_esoQLitFormula Q hxs false ℓ hfv hdom).symm
  | and _ _ ih₁ ih₂ =>
    exact mtQModels_bin_step Q true hxs (fun {Y} hYd ↦ ih₁ hxs hinj.1 _ hYd)
      (fun {Z} hZd ↦ ih₂ hxs hinj.2 _ hZd) hdom
  | or _ _ ih₁ ih₂ =>
    exact mtQModels_bin_step Q false hxs (fun {Y} hYd ↦ ih₁ hxs hinj.1 _ hYd)
      (fun {Z} hZd ↦ ih₂ hxs hinj.2 _ hZd) hdom
  | extAnd _ _ ih₁ ih₂ =>
    simp only [mtQToESOQ, realize_esoQExtOp, ↓reduceIte]
    exact and_congr (ih₁ hxs hinj.1 _ hdom) (ih₂ hxs hinj.2 _ hdom)
  | extOr _ _ ih₁ ih₂ =>
    simp only [mtQToESOQ, realize_esoQExtOp, Bool.false_eq_true, ↓reduceIte]
    exact or_congr (ih₁ hxs hinj.1 _ hdom) (ih₂ hxs hinj.2 _ hdom)
  | ex x _ ih =>
    exact mtQModels_quant_step Q false hxs x hfv (fun {m} {ys} hys h {Y} hY ↦ ih hys hinj h hY)
      hdom
  | all x _ ih =>
    exact mtQModels_quant_step Q true hxs x hfv (fun {m} {ys} hys h {Y} hY ↦ ih hys hinj h hY)
      hdom
  | gq i zs _ ih =>
    exact realize_gqMtStep Q i hxs hinj.1 _ (fun {m} {ys} _ hys {Y} hY ↦ ih hys hinj.2 _ hY) hdom

/-- Theorem (`quantifiers_by_teams_arxiv.tex`, lines 941–948, `mt(Q) ≤ ESO(Q)` for formulas):
every `mt(Q)`-logic formula `φ` (with injective quantifier tuples) translates to an `ESO(Q)`
formula `Θ : ESOQFormula L arity n` such that `M, X ⊨_mt φ ↔ (M, X.relOf xs) ⊨ Θ`
uniformly over all quantifier families `Q` and nonempty `L`-structures `M`. -/
theorem exists_esoQFormula_mtQModels [DecidableEq V] {n : ℕ} {xs : Fin n → V}
    (hxs : Function.Injective xs) (φ : MtQFormula L arity V) (hinj : φ.InjQuantifiers)
    (hfv : φ.fv ⊆ tupleFinset xs) :
    ∃ Θ : ESOQFormula L arity n,
      ∀ (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
        (M : Type v) [L.Structure M] [Nonempty M] (X : DomTeam V M),
        X.dom = tupleFinset xs → (MtQModels Q X φ ↔ Θ.Realize Q M (X.relOf xs)) :=
  ⟨mtQToESOQ xs φ hfv, fun Q _ _ _ _ hdom ↦
    mtQModels_iff_realize_mtQToESOQ Q hxs hinj hfv hdom⟩

/-- Sentence corollary of `exists_esoQFormula_mtQModels`: every `mt(Q)` sentence translates to an
`ESOQSentence L arity` uniformly over `Q` and nonempty `L`-structures `M`. -/
theorem exists_esoQSentence_mtQModels [DecidableEq V] (φ : MtQFormula L arity V)
    (hinj : φ.InjQuantifiers) (hfv : φ.fv = ∅) :
    ∃ Θ : ESOQSentence L arity,
      ∀ (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
        (M : Type v) [L.Structure M] [Nonempty M],
        MtQModelsSentence Q (M := M) φ ↔ Θ.Realize Q M := by
  have hsub : φ.fv ⊆ tupleFinset (Fin.elim0 : Fin 0 → V) := fun _ hv ↦ by simp [hfv] at hv
  let Θ₀ := mtQToESOQ (Fin.elim0 : Fin 0 → V) φ hsub
  refine ⟨esoQSentenceOfZero Θ₀, fun Q M _ _ ↦ ?_⟩
  have hrel : (DomTeam.singletonEmpty : DomTeam V M).relOf Fin.elim0 = Set.univ := by
    ext a
    simp only [DomTeam.mem_relOf_iff, DomTeam.mem_singletonEmpty_iff, Set.mem_univ, iff_true]
    exact ⟨fun _ ↦ none, rfl, fun i ↦ Fin.elim0 i⟩
  have hdom0 : (DomTeam.singletonEmpty : DomTeam V M).dom =
      tupleFinset (Fin.elim0 : Fin 0 → V) := by
    ext v; simp [mem_tupleFinset_iff]
  change MtQModels Q (DomTeam.singletonEmpty : DomTeam V M) φ ↔ _
  rw [mtQModels_iff_realize_mtQToESOQ Q (fun i ↦ Fin.elim0 i) hinj hsub hdom0,
    hrel, realize_esoQSentenceOfZero]

end MtQToESOQ

/-! ## Section 3: Translation `D(Q) ≤ ESO(Q)` -/

section DQToESOQ

private lemma dqModels_ex_iff [DecidableEq V] [L.Structure M] [Nonempty M]
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    (X : DomTeam V M) (x : V) (φ : DQFormula L arity V) :
    DQModels Q X (.ex x φ) ↔
      ∃ Y : DomTeam V M, x ∈ Y.dom ∧ Y.teamEx x = X.teamEx x ∧ DQModels Q Y φ := by
  constructor
  · rintro ⟨f, hf⟩; exact ⟨X.extendFun x f, by simp, DomTeam.teamEx_extendFun x f X, hf⟩
  · rintro ⟨Y, hxY, hEx, hY⟩
    have hdom : Y.dom.erase x = X.dom.erase x := by
      simpa [DomTeam.teamEx_dom] using congrArg DomTeam.dom hEx
    have hinsert : insert x (X.dom.erase x) = Y.dom := by
      ext y; by_cases hy : y = x
      · simp [hy, hxY]
      · have := congrArg (y ∈ ·) hdom; simpa [Finset.mem_erase, hy] using this.symm
    classical
    let f' : (V → Option M) → M := fun t ↦
      if ht : t ∈ Y.teamEx x then
        Classical.choose ((DomTeam.mem_teamEx_iff_of_mem hxY).mp ht).2
      else Classical.arbitrary M
    refine ⟨fun s ↦ f' (restrictAssign s (X.dom.erase x)),
      hY.anti ⟨by simpa [Finset.insert_erase] using hinsert, ?_⟩⟩
    rintro u ⟨s, hs, rfl⟩
    have hres : restrictAssign s (X.dom.erase x) ∈ X.teamEx x := by
      by_cases hxX : x ∈ X.dom
      · rw [DomTeam.mem_teamEx_iff_of_mem hxX]
        have hd : HasDom (restrictAssign s (X.dom.erase x)) (X.dom.erase x) := by
          simpa [Finset.inter_eq_right.mpr (Finset.erase_subset _ _)] using
            hasDom_restrictAssign (X.mem_dom s hs) (X.dom.erase x)
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((X.mem_dom s hs x).mpr hxX)
        refine ⟨hd, a, ?_⟩
        have heq : Function.update (restrictAssign s (X.dom.erase x)) x (some a) = s := by
          ext v; by_cases hv : v = x
          · subst hv; simp [ha]
          · by_cases hvd : v ∈ X.dom
            · simp [hv, hvd, Finset.mem_erase]
            · simp [hv, hvd, Finset.mem_erase,
                Option.not_isSome_iff_eq_none.mp (mt (X.mem_dom s hs v).mp hvd)]
        rwa [heq]
      · rw [DomTeam.teamEx_of_notMem hxX, Finset.erase_eq_self.mpr hxX]
        have heq : restrictAssign s X.dom = s := by
          ext v; by_cases hv : v = x
          · subst hv
            simp [Option.not_isSome_iff_eq_none.mp (mt (X.mem_dom s hs v).mp hxX)]
          · by_cases hvd : v ∈ X.dom
            · simp [hvd]
            · simp [hvd, Option.not_isSome_iff_eq_none.mp (mt (X.mem_dom s hs v).mp hvd)]
        rwa [heq]
    have ht : restrictAssign s (X.dom.erase x) ∈ Y.teamEx x := hEx ▸ hres
    have hspec :
        Function.update (restrictAssign s (X.dom.erase x)) x
          (some (f' (restrictAssign s (X.dom.erase x)))) ∈ Y := by
      dsimp [f']; split_ifs
      · exact Classical.choose_spec ((DomTeam.mem_teamEx_iff_of_mem hxY).mp ht).2
      · contradiction
    have hup :
        Function.update (restrictAssign s (X.dom.erase x)) x
            (some (f' (restrictAssign s (X.dom.erase x)))) =
          Function.update s x (some (f' (restrictAssign s (X.dom.erase x)))) := by
      ext v; by_cases hv : v = x
      · subst hv; simp
      · by_cases hvd : v ∈ X.dom
        · simp [hv, Finset.mem_erase, hvd]
        · simp [hv, Finset.mem_erase, hvd,
            Option.not_isSome_iff_eq_none.mp (mt (X.mem_dom s hs v).mp hvd)]
    rwa [hup] at hspec

private lemma dqModels_all_iff_team [DecidableEq V] [L.Structure M] [Nonempty M]
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    (X : DomTeam V M) (x : V) (φ : DQFormula L arity V) :
    DQModels Q X (.all x φ) ↔ DQModels Q (X.extendUniv x) φ := Iff.rfl

private noncomputable def esoQDepAtom [DecidableEq V] {n k : ℕ} (xs : Fin n → V)
    (ts : Fin k → L.Term V) (t : L.Term V)
    (ht : (Finset.univ.biUnion fun i ↦ (ts i).varFinset) ∪ t.varFinset ⊆ tupleFinset xs) :
    ESOQFormula L arity n :=
  let hts : ∀ i : Fin k, (ts i).varFinset ⊆ tupleFinset xs := fun i _ hv ↦ ht
    (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩))
  let ht0 : t.varFinset ⊆ tupleFinset xs := fun _ hv ↦ ht (Finset.mem_union_right _ hv)
  let rA : ESOQMatrix L arity [n] (n + n) :=
    esoQRelAtom (L := L) (arity := arity) (as := [n]) 0 rfl (fun j ↦ Fin.castAdd n j)
  let rB : ESOQMatrix L arity [n] (n + n) :=
    esoQRelAtom (L := L) (arity := arity) (as := [n]) 0 rfl (fun j ↦ Fin.natAdd n j)
  let termEq (u : L.Term (Fin n)) : ESOQMatrix L arity [n] (n + n) :=
    .atom (esoQLiftAtom (.eq (u.relabel (Fin.castAdd n)) (u.relabel (Fin.natAdd n))))
  let prems : ESOQMatrix L arity [n] (n + n) :=
    esoQAndList (rA :: rB :: List.ofFn fun i : Fin k ↦ termEq (qTermToFin xs (ts i) (hts i)))
  let concl : ESOQMatrix L arity [n] (n + n) := termEq (qTermToFin xs t ht0)
  { arities := [], body := esoQAllN (.or (.neg prems) concl) }

private lemma realize_esoQDepAtom (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [DecidableEq V] [L.Structure M] [Nonempty M] {n k : ℕ} {xs : Fin n → V}
    (hxs : Function.Injective xs) (ts : Fin k → L.Term V) (t : L.Term V)
    (ht : (Finset.univ.biUnion fun i ↦ (ts i).varFinset) ∪ t.varFinset ⊆ tupleFinset xs)
    {X : DomTeam V M} (hdom : X.dom = tupleFinset xs) :
    (esoQDepAtom (arity := arity) xs ts t ht).Realize Q M (X.relOf xs) ↔
      DQModels Q X (.depAtom ts t) := by
  let hts : ∀ i : Fin k, (ts i).varFinset ⊆ tupleFinset xs := fun i _ hv ↦ ht
    (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩))
  let ht0 : t.varFinset ⊆ tupleFinset xs := fun _ hv ↦ ht (Finset.mem_union_right _ hv)
  let termEq (u : L.Term (Fin n)) : ESOQMatrix L arity [n] (n + n) :=
    .atom (esoQLiftAtom (.eq (u.relabel (Fin.castAdd n)) (u.relabel (Fin.natAdd n))))
  have hterm : ∀ (Rs : ∀ j : Fin ([] : List ℕ).length, (Fin ([][j]) → M) → Prop)
      (a b : Fin n → M) (u : L.Term (Fin n)),
      (termEq u).Realize Q M (esoConsRel (fun x ↦ x ∈ X.relOf xs) Rs) (Fin.append a b) ↔
        u.realize a = u.realize b := fun Rs a b u ↦ by
    let _ := esoStructure L [n] (esoConsRel (fun x ↦ x ∈ X.relOf xs) Rs)
    change @Atom.Realize (esoLang L [n]) (Fin (n + n)) M _ (Fin.append a b)
        (esoQLiftAtom (.eq (u.relabel (Fin.castAdd n)) (u.relabel (Fin.natAdd n)))) ↔ _
    rw [realize_esoQLiftAtom]
    have h1 : (fun x : Fin n ↦ Fin.append a b (Fin.castAdd n x)) = a := by
      ext j; simp [Fin.append_left]
    have h2 : (fun x : Fin n ↦ Fin.append a b (Fin.natAdd n x)) = b := by
      ext j; exact Fin.append_right a b j
    simp only [Atom.realize_eq, Term.realize_relabel, Function.comp_def, Fin.append_left]
    change u.realize a = u.realize (fun x ↦ Fin.append a b (Fin.natAdd n x)) ↔ _
    rw [h2]
  let rA : ESOQMatrix L arity [n] (n + n) :=
    esoQRelAtom (L := L) (arity := arity) (as := [n]) 0 rfl (fun j ↦ Fin.castAdd n j)
  let rB : ESOQMatrix L arity [n] (n + n) :=
    esoQRelAtom (L := L) (arity := arity) (as := [n]) 0 rfl (fun j ↦ Fin.natAdd n j)
  have hrA : ∀ (Rs : ∀ j : Fin ([] : List ℕ).length, (Fin ([][j]) → M) → Prop)
      (a b : Fin n → M),
      rA.Realize Q M (esoConsRel (fun x ↦ x ∈ X.relOf xs) Rs)
        (Fin.append a b) ↔ assignOfTuple xs a ∈ X := fun Rs a b ↦
    (realize_esoQRelAtom Q (esoConsRel (fun x ↦ x ∈ X.relOf xs) Rs) 0 rfl _
      (Fin.append a b)).trans
      (by simpa [Fin.append_left] using mem_relOf_iff_assignOfTuple hxs hdom a)
  have hrB : ∀ (Rs : ∀ j : Fin ([] : List ℕ).length, (Fin ([][j]) → M) → Prop)
      (a b : Fin n → M),
      rB.Realize Q M (esoConsRel (fun x ↦ x ∈ X.relOf xs) Rs)
        (Fin.append a b) ↔ assignOfTuple xs b ∈ X := fun Rs a b ↦
    (realize_esoQRelAtom Q (esoConsRel (fun x ↦ x ∈ X.relOf xs) Rs) 0 rfl _
      (Fin.append a b)).trans (by
      have hfn : (fun j : Fin n ↦ Fin.append a b (Fin.natAdd n j)) = b := by
        ext j; exact Fin.append_right a b j
      change (fun j : Fin [n][0] ↦ Fin.append a b (Fin.natAdd n (j.cast rfl))) ∈ X.relOf xs ↔
        _
      have hfn' : (fun j : Fin [n][0] ↦ Fin.append a b (Fin.natAdd n (j.cast rfl))) = b :=
        hfn
      rw [hfn', mem_relOf_iff_assignOfTuple hxs hdom b])
  simp only [esoQDepAtom, ESOQFormula.realize_iff]
  change _ ↔ ∀ s ∈ X, ∀ s' ∈ X,
      (∀ k_1 : Fin k, (ts k_1).realize (toTotal s) = (ts k_1).realize (toTotal s')) →
        t.realize (toTotal s) = t.realize (toTotal s')
  constructor
  · rintro ⟨Rs, hbody⟩ s hs s' hs' heq
    let a : Fin n → M := fun j ↦ toTotal s (xs j)
    let b : Fin n → M := fun j ↦ toTotal s' (xs j)
    have ha := (realize_esoQAllN Q _ _).mp hbody (Fin.append a b)
    rw [ESOQMatrix.realize_or, ESOQMatrix.realize_neg, realize_esoQAndList] at ha
    have hpre : ∀ Φ ∈ (rA :: rB ::
        List.ofFn fun i : Fin k ↦ termEq (qTermToFin xs (ts i) (hts i))),
        Φ.Realize Q M (esoConsRel (fun x ↦ x ∈ X.relOf xs) Rs) (Fin.append a b) := by
      intro Φ hΦ; rcases List.mem_cons.mp hΦ with rfl | hΦ
      · rw [hrA, ← eq_assignOfTuple hxs (hdom ▸ X.mem_dom s hs)]; exact hs
      · rcases List.mem_cons.mp hΦ with rfl | hΦ
        · rw [hrB, ← eq_assignOfTuple hxs (hdom ▸ X.mem_dom s' hs')]; exact hs'
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hΦ
          rw [hterm, realize_qTermToFin hxs, realize_qTermToFin hxs,
            ← eq_assignOfTuple hxs (hdom ▸ X.mem_dom s hs),
            ← eq_assignOfTuple hxs (hdom ▸ X.mem_dom s' hs')]
          exact heq i
    have hconc := ha.elim (fun hn ↦ absurd hpre hn) id
    rw [hterm, realize_qTermToFin hxs, realize_qTermToFin hxs,
      ← eq_assignOfTuple hxs (hdom ▸ X.mem_dom s hs),
      ← eq_assignOfTuple hxs (hdom ▸ X.mem_dom s' hs')] at hconc
    exact hconc
  · intro h
    refine ⟨fun i ↦ Fin.elim0 (i.cast rfl), (realize_esoQAllN Q _ _).mpr fun ab ↦ ?_⟩
    let a : Fin n → M := fun j ↦ ab (Fin.castAdd n j)
    let b : Fin n → M := fun j ↦ ab (Fin.natAdd n j)
    have hab : ab = Fin.append a b := funext <| Fin.addCases
      (fun j ↦ (Fin.append_left a b j).symm) (fun j ↦ (Fin.append_right a b j).symm)
    rw [hab, ESOQMatrix.realize_or, ESOQMatrix.realize_neg, realize_esoQAndList,
      imp_iff_not_or.symm]
    intro hpre
    have haX : assignOfTuple xs a ∈ X := (hrA _ a b).mp (hpre _ List.mem_cons_self)
    have hbX : assignOfTuple xs b ∈ X :=
      (hrB _ a b).mp (hpre _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have htsEq : ∀ i : Fin k,
        (ts i).realize (toTotal (assignOfTuple xs a)) =
          (ts i).realize (toTotal (assignOfTuple xs b)) := fun i ↦ by
      have hi := hpre _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
      rwa [hterm, realize_qTermToFin hxs, realize_qTermToFin hxs] at hi
    rw [hterm, realize_qTermToFin hxs, realize_qTermToFin hxs]
    exact h _ haX _ hbX htsEq
where
  imp_iff_not_or {p q : Prop} : (p → q) ↔ (¬ p ∨ q) := by tauto

private def esoQExtendUnivMem {n : ℕ} (j : Fin n) (Θ : ESOQFormula L arity n) :
    ESOQFormula L arity n :=
  let as := n :: Θ.arities
  let ts : Fin n → Fin (n + 1) := fun i ↦ if i = j then Fin.last n else i.castSucc
  let rY : ESOQMatrix L arity (n :: as) n :=
    esoQRelAtom (L := L) (arity := arity) (as := n :: as) 1 rfl id
  let rX : ESOQMatrix L arity (n :: as) (n + 1) :=
    esoQRelAtom (L := L) (arity := arity) (as := n :: as) 0 rfl ts
  esoQQuantPair Θ (esoQAllN (esoQIff rY (.ex rX)))

private lemma realize_esoQExtendUnivMem (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] {n : ℕ} (j : Fin n) (Θ : ESOQFormula L arity n) (R : Set (Fin n → M)) :
    (esoQExtendUnivMem j Θ).Realize Q M R ↔
      ∃ R_Y : Set (Fin n → M),
        (∀ a : Fin n → M, a ∈ R_Y ↔ ∃ b : M, Function.update a j b ∈ R) ∧ Θ.Realize Q M R_Y := by
  let as := n :: Θ.arities
  let ts : Fin n → Fin (n + 1) := fun i ↦ if i = j then Fin.last n else i.castSucc
  let rY : ESOQMatrix L arity (n :: as) n :=
    esoQRelAtom (L := L) (arity := arity) (as := n :: as) 1 rfl id
  let rX : ESOQMatrix L arity (n :: as) (n + 1) :=
    esoQRelAtom (L := L) (arity := arity) (as := n :: as) 0 rfl ts
  refine realize_esoQQuantPair_iff Q _ Θ R _ fun R_Y Rs' ↦ ?_
  rw [realize_esoQAllN]; refine forall_congr' fun a ↦ ?_
  let S := esoConsRel (fun a ↦ a ∈ R) (esoConsRel (fun a ↦ a ∈ R_Y) Rs')
  have hts : ∀ (b : M),
      (fun i : Fin n ↦ Fin.snoc (α := fun _ ↦ M) a b (ts (i.cast rfl))) =
        Function.update a j b := fun b ↦ funext fun i ↦ by
    by_cases h : i = j <;> simp [ts, h]
  have hY : rY.Realize Q M S a ↔ a ∈ R_Y := (realize_esoQRelAtom Q S 1 rfl id a).trans Iff.rfl
  have hX : ∀ b : M, rX.Realize Q M S (Fin.snoc a b) ↔ Function.update a j b ∈ R := fun b ↦
    (realize_esoQRelAtom Q S 0 rfl ts (Fin.snoc a b)).trans
      (iff_of_eq (congrArg (S 0) (hts b)))
  change (esoQIff rY (.ex rX)).Realize Q M S a ↔ _
  rw [realize_esoQIff, ESOQMatrix.realize_ex]
  exact iff_congr hY (exists_congr hX)

private def esoQExtendUnivNotMem {n : ℕ} (Θ : ESOQFormula L arity (n + 1)) :
    ESOQFormula L arity n :=
  let as := (n + 1) :: Θ.arities
  let rY : ESOQMatrix L arity (n :: as) (n + 1) :=
    esoQRelAtom (L := L) (arity := arity) (as := n :: as) 1 rfl id
  let rX : ESOQMatrix L arity (n :: as) (n + 1) :=
    esoQRelAtom (L := L) (arity := arity) (as := n :: as) 0 rfl (fun i ↦ i.castSucc)
  esoQQuantPair Θ (esoQAllN (esoQIff rY rX))

private lemma realize_esoQExtendUnivNotMem (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] {n : ℕ} (Θ : ESOQFormula L arity (n + 1)) (R : Set (Fin n → M)) :
    (esoQExtendUnivNotMem Θ).Realize Q M R ↔
      ∃ R_Y : Set (Fin (n + 1) → M),
        (∀ a : Fin n → M, ∀ b : M, Fin.snoc a b ∈ R_Y ↔ a ∈ R) ∧ Θ.Realize Q M R_Y := by
  let as := (n + 1) :: Θ.arities
  let rY : ESOQMatrix L arity (n :: as) (n + 1) :=
    esoQRelAtom (L := L) (arity := arity) (as := n :: as) 1 rfl id
  let rX : ESOQMatrix L arity (n :: as) (n + 1) :=
    esoQRelAtom (L := L) (arity := arity) (as := n :: as) 0 rfl (fun i ↦ i.castSucc)
  refine realize_esoQQuantPair_iff Q _ Θ R _ fun R_Y Rs' ↦ ?_
  rw [realize_esoQAllN]
  let S := esoConsRel (fun a ↦ a ∈ R) (esoConsRel (fun a ↦ a ∈ R_Y) Rs')
  have hiff : ∀ (a : Fin n → M) (b : M),
      (esoQIff rY rX).Realize Q M S (Fin.snoc a b) ↔ (Fin.snoc a b ∈ R_Y ↔ a ∈ R) := fun a b ↦ by
    rw [realize_esoQIff]
    have hY : rY.Realize Q M S (Fin.snoc a b) ↔ Fin.snoc a b ∈ R_Y :=
      (realize_esoQRelAtom Q S 1 rfl id (Fin.snoc a b)).trans Iff.rfl
    have hX : rX.Realize Q M S (Fin.snoc a b) ↔ a ∈ R := by
      refine (realize_esoQRelAtom Q S 0 rfl _ (Fin.snoc a b)).trans ?_
      change S 0 (fun i : Fin n ↦ Fin.snoc (α := fun _ ↦ M) a b i.castSucc) ↔ a ∈ R
      simp [S, esoConsRel_zero]
    exact iff_congr hY hX
  exact ⟨fun h a b ↦ (hiff a b).mp (h (Fin.snoc a b)), fun h ab ↦ by
    have heq : ab = Fin.snoc (Fin.init ab) (ab (Fin.last n)) := (Fin.snoc_init_self ab).symm
    rw [heq]; exact (hiff _ _).mpr (h _ _)⟩

private noncomputable def dqLinkMatrix [DecidableEq V] (i : ι) {n m p : ℕ}
    (xs : Fin n → V) (ys : Fin m → V) (zs : Fin (arity i) → V) (ws : Fin p → V)
    (hwsX : tupleFinset ws ⊆ tupleFinset xs)
    (hysWZ : tupleFinset ys ⊆ tupleFinset ws ∪ tupleFinset zs)
    (as : List ℕ) : ESOQMatrix L arity (n :: m :: as) 0 :=
  let idxX : Fin p → Fin n := liftIndex ws xs hwsX
  let idxY : Fin m → Fin (p + arity i) := gqCombineIdx ws zs ys hysWZ
  let rY : ESOQMatrix L arity (n :: m :: as) (p + arity i) :=
    esoQRelAtom (L := L) (arity := arity) (as := n :: m :: as) 1 rfl idxY
  let eqW : List (ESOQMatrix L arity (n :: m :: as) (p + n)) :=
    List.ofFn fun u : Fin p ↦
      .atom (.eq (.var (Fin.castAdd n u)) (.var (Fin.natAdd p (idxX u))))
  let rX : ESOQMatrix L arity (n :: m :: as) (p + n) :=
    esoQRelAtom (L := L) (arity := arity) (as := n :: m :: as) 0 rfl (fun j ↦ Fin.natAdd p j)
  let rhs : ESOQMatrix L arity (n :: m :: as) p :=
    esoQExN (k := n) (esoQAndList (rX :: eqW))
  let cond1 : ESOQMatrix L arity (n :: m :: as) p := .or (.neg rhs) (.gq i rY)
  let rhs' : ESOQMatrix L arity (n :: m :: as) (p + arity i) :=
    esoQExN (k := n) (esoQAndList (
      esoQRelAtom (L := L) (arity := arity) (as := n :: m :: as) 0 rfl
        (fun j ↦ Fin.natAdd (p + arity i) j) ::
      List.ofFn fun u : Fin p ↦
        .atom (.eq (.var (Fin.castAdd n (Fin.castAdd (arity i) u)))
          (.var (Fin.natAdd (p + arity i) (idxX u))))))
  let cond2 : ESOQMatrix L arity (n :: m :: as) 0 :=
    esoQAllN (.or (.neg rY) rhs')
  .and (esoQAllN cond1) cond2

private lemma realize_dqLinkMatrix (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] [Nonempty M] [DecidableEq V] (i : ι) {n m p : ℕ}
    {xs : Fin n → V} {ys : Fin m → V} {zs : Fin (arity i) → V} {ws : Fin p → V}
    (hxs : Function.Injective xs) (hys : Function.Injective ys)
    (hzs : Function.Injective zs) (hws : Function.Injective ws)
    (hws_eq : tupleFinset ws = tupleFinset xs \ tupleFinset zs)
    (hys_eq : tupleFinset ys = tupleFinset xs ∪ tupleFinset zs)
    {as : List ℕ} (Rs : ∀ j : Fin as.length, (Fin as[j] → M) → Prop)
    (X Y : DomTeam V M) (hX : X.dom = tupleFinset xs) (hY : Y.dom = tupleFinset ys) :
    let hwsX : tupleFinset ws ⊆ tupleFinset xs := by rw [hws_eq]; exact Finset.sdiff_subset
    let hysWZ : tupleFinset ys ⊆ tupleFinset ws ∪ tupleFinset zs := by
      rw [hys_eq, hws_eq, Finset.sdiff_union_self_eq_union]
    (dqLinkMatrix (L := L) i xs ys zs ws hwsX hysWZ as).Realize Q M
      (esoConsRel (fun a ↦ a ∈ X.relOf xs) (esoConsRel (fun a ↦ a ∈ Y.relOf ys) Rs))
      Fin.elim0 ↔
      (∀ s ∈ X.teamExList (tupleList zs), (Q i).mem M (Y.fiberTuple zs s)) ∧
      (∀ t ∈ Y, restrictAssign t (Y.dom \ tupleFinset zs) ∈ X.teamExList (tupleList zs)) := by
  intro hwsX hysWZ
  have hdisj : Disjoint (tupleFinset ws) (tupleFinset zs) := by
    rw [hws_eq]; exact Finset.sdiff_disjoint
  have hysY : ∀ j : Fin (arity i), zs j ∈ Y.dom := fun j ↦ by
    rw [hY, hys_eq]; exact Finset.mem_union_right _ (mem_tupleFinset_iff.mpr ⟨j, rfl⟩)
  let S := esoConsRel (fun a ↦ a ∈ X.relOf xs) (esoConsRel (fun a ↦ a ∈ Y.relOf ys) Rs)
  let rY : ESOQMatrix L arity (n :: m :: as) (p + arity i) :=
    esoQRelAtom (L := L) (arity := arity) (as := n :: m :: as) 1 rfl
      (gqCombineIdx ws zs ys hysWZ)
  have hrY : ∀ (a : Fin p → M) (c : Fin (arity i) → M),
      rY.Realize Q M S (Fin.append a c) ↔ updateTupleOpt (assignOfTuple ws a) zs c ∈ Y := by
    intro a c
    have hd_a : HasDom (assignOfTuple ws a) (Y.dom \ tupleFinset zs) := by
      have heq : Y.dom \ tupleFinset zs = tupleFinset ws := by
        rw [hY, hys_eq, hws_eq]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
      rw [heq]; exact hasDom_assignOfTuple ws a
    refine (realize_esoQRelAtom Q S 1 rfl _ (Fin.append a c)).trans ?_
    have h1 : S 1 (fun j : Fin (n :: m :: as)[1] ↦
        Fin.append a c (gqCombineIdx ws zs ys hysWZ (j.cast rfl))) ↔
        (fun j : Fin m ↦ Fin.append a c (gqCombineIdx ws zs ys hysWZ j)) ∈ Y.relOf ys := by
      change esoConsRel (fun a ↦ a ∈ X.relOf xs) (esoConsRel (fun a ↦ a ∈ Y.relOf ys) Rs)
        (Fin.succ 0) _ ↔ _
      rw [esoConsRel_succ, esoConsRel_zero]; rfl
    exact h1.trans ((mem_relOf_iff_assignOfTuple hys hY _).trans (by
      suffices hassign :
          assignOfTuple ys (fun j ↦ Fin.append a c (gqCombineIdx ws zs ys hysWZ j)) =
            updateTupleOpt (assignOfTuple ws a) zs c by rw [hassign]
      refine assignOfTuple_eq_of_eq hys (by
        have hu : tupleFinset ys = tupleFinset ws ∪ tupleFinset zs := by
          rw [hys_eq, hws_eq, Finset.sdiff_union_self_eq_union]
        rw [hu]; exact hasDom_updateTupleOpt (hasDom_assignOfTuple ws a) zs c) fun j ↦ ?_
      rcases Finset.mem_union.mp (hysWZ (mem_tupleFinset_iff.mpr ⟨j, rfl⟩)) with hw | hz
      · obtain ⟨u, hu⟩ := mem_tupleFinset_iff.mp hw
        have hnot : ys j ∉ tupleFinset zs := fun hm ↦
          Finset.disjoint_left.mp hdisj (hu ▸ hw) hm
        rw [(gqCombineIdx_spec hws hzs hysWZ hdisj a c j).1 u hu.symm]
        change updateTuple (assignOfTuple ws a) zs (fun i ↦ some (c i)) (ys j) = some (a u)
        rw [updateTuple_apply_of_notMem _ _ hnot, ← hu, assignOfTuple_apply hws]
      · obtain ⟨v, hv⟩ := mem_tupleFinset_iff.mp hz
        rw [(gqCombineIdx_spec hws hzs hysWZ hdisj a c j).2 v hv.symm]
        change updateTuple (assignOfTuple ws a) zs (fun i ↦ some (c i)) (ys j) = some (c v)
        rw [← hv, updateTuple_apply_of_inj _ hzs]))
  have hfib : ∀ a : Fin p → M,
      (ESOQMatrix.gq (L := L) (arity := arity) (as := n :: m :: as) i rY).Realize Q M S a ↔
        (Q i).mem M (Y.fiberTuple zs (assignOfTuple ws a)) := fun a ↦ by
    rw [ESOQMatrix.realize_gq]
    have hd_a : HasDom (assignOfTuple ws a) (Y.dom \ tupleFinset zs) := by
      have heq : Y.dom \ tupleFinset zs = tupleFinset ws := by
        rw [hY, hys_eq, hws_eq]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
      rw [heq]; exact hasDom_assignOfTuple ws a
    exact iff_of_eq (congrArg ((Q i).mem M) (Set.ext fun c ↦ by
      rw [Set.mem_ofPred_eq, hrY a c, DomTeam.mem_fiberTuple_iff_of_inj hzs hysY hd_a]))
  let rhs1 : ESOQMatrix L arity (n :: m :: as) p :=
    esoQExN (k := n) (esoQAndList
      (esoQRelAtom (L := L) (arity := arity) (as := n :: m :: as) 0 rfl
          (fun j ↦ Fin.natAdd p j) ::
        List.ofFn fun u : Fin p ↦
          .atom (.eq (.var (Fin.castAdd n u))
            (.var (Fin.natAdd p (liftIndex ws xs hwsX u))))))
  have hExP : ∀ a : Fin p → M,
      rhs1.Realize Q M S a ↔ assignOfTuple ws a ∈ X.teamExList (tupleList zs) := by
    intro a
    rw [realize_esoQExN, DomTeam.mem_teamExList_iff, tupleList_toFinset, hX, ← hws_eq]
    simp only [hasDom_assignOfTuple ws a, true_and]
    constructor
    · rintro ⟨b, hb⟩
      rw [realize_esoQAndList Q S] at hb
      have hb0 := hb _ List.mem_cons_self
      simp only [realize_esoQRelAtom, Fin.cast_refl] at hb0
      have hbmem : assignOfTuple xs b ∈ X := by
        have hb0' : S 0 (fun j : Fin n ↦ Fin.append a b (Fin.natAdd p j)) := hb0
        simp only [esoConsRel_zero, S] at hb0'
        have hb0'' : b ∈ X.relOf xs := by simpa [Fin.append_right] using hb0'
        exact (mem_relOf_iff_assignOfTuple hxs hX b).mp hb0''
      refine ⟨assignOfTuple xs b, hbmem, fun v hv ↦ ?_⟩
      obtain ⟨u, rfl⟩ := mem_tupleFinset_iff.mp hv
      have heq := hb _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨u, rfl⟩))
      simp only [ESOQMatrix.realize_atom, Atom.realize_eq, Term.realize_var, Fin.append_left,
        Fin.append_right] at heq
      rw [assignOfTuple_apply hws]; conv_rhs => rw [← liftIndex_spec ws xs hwsX u]
      rw [assignOfTuple_apply hxs, heq]
    · rintro ⟨s', hs'X, hs'eq⟩
      have hds' : HasDom s' (tupleFinset xs) := hX ▸ X.mem_dom s' hs'X
      let b : Fin n → M := fun j ↦ toTotal s' (xs j)
      refine ⟨b, (realize_esoQAndList Q S _ _).mpr ?_⟩
      intro Φ hΦ; rcases List.mem_cons.mp hΦ with rfl | hΦ
      · simp only [realize_esoQRelAtom, Fin.cast_refl]
        have hmem : b ∈ X.relOf xs := by
          rw [mem_relOf_iff_assignOfTuple hxs hX, ← eq_assignOfTuple hxs hds']; exact hs'X
        change S 0 (fun j : Fin n ↦ Fin.append a b (Fin.natAdd p j))
        simpa [esoConsRel_zero, S, Fin.append_right] using hmem
      · obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hΦ
        simp only [ESOQMatrix.realize_atom, Atom.realize_eq, Term.realize_var, Fin.append_left,
          Fin.append_right]
        have heqv := hs'eq (ws u) (mem_tupleFinset_iff.mpr ⟨u, rfl⟩)
        rw [assignOfTuple_apply hws] at heqv
        have hto : some (b (liftIndex ws xs hwsX u)) = s' (ws u) := by
          dsimp [b]; rw [liftIndex_spec ws xs hwsX u]
          exact some_toTotal_of_mem_dom hds' (hwsX (mem_tupleFinset_iff.mpr ⟨u, rfl⟩))
        exact Option.some.inj (heqv.trans hto.symm)
  let rhs2 : ESOQMatrix L arity (n :: m :: as) (p + arity i) :=
    esoQExN (k := n) (esoQAndList
      (esoQRelAtom (L := L) (arity := arity) (as := n :: m :: as) 0 rfl
          (fun j ↦ Fin.natAdd (p + arity i) j) ::
        List.ofFn fun u : Fin p ↦
          .atom (.eq (.var (Fin.castAdd n (Fin.castAdd (arity i) u)))
            (.var (Fin.natAdd (p + arity i) (liftIndex ws xs hwsX u))))))
  have hExP2 : ∀ (a : Fin p → M) (c : Fin (arity i) → M),
      rhs2.Realize Q M S (Fin.append a c) ↔ assignOfTuple ws a ∈ X.teamExList (tupleList zs) := by
    intro a c
    rw [realize_esoQExN, DomTeam.mem_teamExList_iff, tupleList_toFinset, hX, ← hws_eq]
    simp only [hasDom_assignOfTuple ws a, true_and]
    constructor
    · rintro ⟨b, hb⟩
      rw [realize_esoQAndList Q S] at hb
      have hb0 := hb _ List.mem_cons_self
      simp only [realize_esoQRelAtom, Fin.cast_refl] at hb0
      have hbmem : assignOfTuple xs b ∈ X := by
        have hb0' : S 0 (fun j : Fin n ↦ Fin.append (Fin.append a c) b
            (Fin.natAdd (p + arity i) j)) := hb0
        simp only [esoConsRel_zero, S, Fin.append_right] at hb0'
        exact (mem_relOf_iff_assignOfTuple hxs hX b).mp hb0'
      refine ⟨assignOfTuple xs b, hbmem, fun v hv ↦ ?_⟩
      obtain ⟨u, rfl⟩ := mem_tupleFinset_iff.mp hv
      have heq := hb _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨u, rfl⟩))
      simp only [ESOQMatrix.realize_atom, Atom.realize_eq, Term.realize_var, Fin.append_left,
        Fin.append_right] at heq
      rw [assignOfTuple_apply hws]; conv_rhs => rw [← liftIndex_spec ws xs hwsX u]
      rw [assignOfTuple_apply hxs, heq]
    · rintro ⟨s', hs'X, hs'eq⟩
      have hds' : HasDom s' (tupleFinset xs) := hX ▸ X.mem_dom s' hs'X
      let b : Fin n → M := fun j ↦ toTotal s' (xs j)
      refine ⟨b, (realize_esoQAndList Q S _ _).mpr ?_⟩
      intro Φ hΦ; rcases List.mem_cons.mp hΦ with rfl | hΦ
      · simp only [realize_esoQRelAtom, Fin.cast_refl]
        have hmem : b ∈ X.relOf xs := by
          rw [mem_relOf_iff_assignOfTuple hxs hX, ← eq_assignOfTuple hxs hds']; exact hs'X
        change S 0 (fun j : Fin n ↦ Fin.append (Fin.append a c) b (Fin.natAdd (p + arity i) j))
        simpa [esoConsRel_zero, S, Fin.append_right] using hmem
      · obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hΦ
        simp only [ESOQMatrix.realize_atom, Atom.realize_eq, Term.realize_var, Fin.append_left,
          Fin.append_right]
        have heqv := hs'eq (ws u) (mem_tupleFinset_iff.mpr ⟨u, rfl⟩)
        rw [assignOfTuple_apply hws] at heqv
        have hto : some (b (liftIndex ws xs hwsX u)) = s' (ws u) := by
          dsimp [b]; rw [liftIndex_spec ws xs hwsX u]
          exact some_toTotal_of_mem_dom hds' (hwsX (mem_tupleFinset_iff.mpr ⟨u, rfl⟩))
        exact Option.some.inj (heqv.trans hto.symm)
  have hexDom : (X.teamExList (tupleList zs)).dom = tupleFinset ws := by
    rw [DomTeam.teamExList_dom_eq, tupleList_toFinset, hX, hws_eq]
  have hYsd : Y.dom \ tupleFinset zs = tupleFinset ws := by
    rw [hY, hys_eq, hws_eq]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  change (ESOQMatrix.and (esoQAllN (.or (.neg rhs1) (.gq i rY)))
    (esoQAllN (.or (.neg rY) rhs2))).Realize Q M S Fin.elim0 ↔ _
  simp only [ESOQMatrix.realize_and, realize_esoQAllN]
  refine and_congr ?_ ?_
  · constructor
    · intro h s hs
      have hds : HasDom s (tupleFinset ws) := hexDom ▸ (X.teamExList (tupleList zs)).mem_dom s hs
      have ha := h (fun u ↦ toTotal s (ws u))
      rw [ESOQMatrix.realize_or, ESOQMatrix.realize_neg, hExP, hfib,
        ← eq_assignOfTuple hws hds] at ha
      exact ha.elim (fun hn ↦ absurd hs hn) id
    · intro h a
      rw [ESOQMatrix.realize_or, ESOQMatrix.realize_neg, hExP, hfib, imp_iff_not_or.symm]
      exact h _
  · constructor
    · intro h t ht
      obtain ⟨c, hcres, hceq⟩ := updateTupleOpt_restrictAssign_restore (Y.mem_dom t ht) hzs hysY
      have hcres' : HasDom (restrictAssign t (Y.dom \ tupleFinset zs)) (tupleFinset ws) :=
        hYsd ▸ hcres
      let a : Fin p → M := fun u ↦ toTotal (restrictAssign t (Y.dom \ tupleFinset zs)) (ws u)
      have ha := h (Fin.append a c)
      rw [ESOQMatrix.realize_or, ESOQMatrix.realize_neg, hrY a c, hExP2 a c,
        ← eq_assignOfTuple hws hcres', hceq] at ha
      exact ha.elim (fun hn ↦ absurd ht hn) id
    · intro h ac
      let a : Fin p → M := fun u ↦ ac (Fin.castAdd (arity i) u)
      let c : Fin (arity i) → M := fun v ↦ ac (Fin.natAdd p v)
      have hac : ac = Fin.append a c := funext <| Fin.addCases
        (fun j ↦ (Fin.append_left a c j).symm) (fun j ↦ (Fin.append_right a c j).symm)
      rw [hac, ESOQMatrix.realize_or, ESOQMatrix.realize_neg, hrY a c, hExP2 a c,
        imp_iff_not_or.symm]
      intro hmem
      have hd_a : HasDom (assignOfTuple ws a) (Y.dom \ tupleFinset zs) :=
        hYsd ▸ hasDom_assignOfTuple ws a
      have hres := h _ hmem
      rwa [restrictAssign_updateTupleOpt_sdiff hd_a] at hres
where
  imp_iff_not_or {p q : Prop} : (p → q) ↔ (¬ p ∨ q) := by tauto

private noncomputable def gqDStep [DecidableEq V] (i : ι) {n : ℕ} (xs : Fin n → V)
    (zs : Fin (arity i) → V)
    (sub : ∀ (m : ℕ) (ys : Fin m → V), tupleFinset ys = tupleFinset xs ∪ tupleFinset zs →
      ESOQFormula L arity m) : ESOQFormula L arity n :=
  let m := (appendVars xs (tupleList zs)).1
  let ys := (appendVars xs (tupleList zs)).2
  let hys : tupleFinset ys = tupleFinset xs ∪ tupleFinset zs := by
    rw [tupleFinset_appendVars, tupleList_toFinset]
  let ws := (Classical.choose (Classical.choose_spec (exists_sdiff_tuple xs zs)))
  let hws_eq : tupleFinset ws = tupleFinset xs \ tupleFinset zs :=
    (Classical.choose_spec (Classical.choose_spec (exists_sdiff_tuple xs zs))).2
  let hwsX : tupleFinset ws ⊆ tupleFinset xs := by rw [hws_eq]; exact Finset.sdiff_subset
  let hysWZ : tupleFinset ys ⊆ tupleFinset ws ∪ tupleFinset zs := by
    rw [hys, hws_eq, Finset.sdiff_union_self_eq_union]
  let Θ := sub m ys hys
  esoQQuantPair Θ (dqLinkMatrix (L := L) i xs ys zs ws hwsX hysWZ Θ.arities)

private lemma realize_gqDStep [DecidableEq V] [L.Structure M] [Nonempty M]
    (Q : ∀ j : ι, GeneralizedQuantifier.{v} (arity j))
    (i : ι) {n : ℕ} {xs : Fin n → V} (hxs : Function.Injective xs)
    {zs : Fin (arity i) → V} (hzs : Function.Injective zs)
    {φ : DQFormula L arity V}
    (sub : ∀ (m : ℕ) (ys : Fin m → V), tupleFinset ys = tupleFinset xs ∪ tupleFinset zs →
      ESOQFormula L arity m)
    (ih : ∀ {m : ℕ} {ys : Fin m → V} (hys : tupleFinset ys = tupleFinset xs ∪ tupleFinset zs),
      Function.Injective ys → ∀ {Y : DomTeam V M}, Y.dom = tupleFinset ys →
      (DQModels Q Y φ ↔ (sub m ys hys).Realize Q M (Y.relOf ys)))
    {X : DomTeam V M} (hdom : X.dom = tupleFinset xs) :
    DQModels Q X (.gq i zs φ) ↔ (gqDStep i xs zs sub).Realize Q M (X.relOf xs) := by
  let m := (appendVars xs (tupleList zs)).1
  let ys := (appendVars xs (tupleList zs)).2
  have hys_inj : Function.Injective ys := appendVars_inj hxs _
  have hys_eq : tupleFinset ys = tupleFinset xs ∪ tupleFinset zs := by
    rw [tupleFinset_appendVars, tupleList_toFinset]
  let hspec := Classical.choose_spec (exists_sdiff_tuple xs zs)
  let ws := Classical.choose hspec
  have hws_inj : Function.Injective ws := (Classical.choose_spec hspec).1
  have hws_eq : tupleFinset ws = tupleFinset xs \ tupleFinset zs := (Classical.choose_spec hspec).2
  change _ ↔ (esoQQuantPair (sub m ys hys_eq) (dqLinkMatrix i xs ys zs ws _ _ _)).Realize Q M _
  rw [realize_esoQQuantPair_iff Q (P := fun R_Y ↦
      (∀ s ∈ X.teamExList (tupleList zs),
        (Q i).mem M ((teamOfRel ys fun a ↦ a ∈ R_Y).fiberTuple zs s)) ∧
      (∀ t ∈ teamOfRel ys fun a ↦ a ∈ R_Y,
        restrictAssign t ((teamOfRel ys fun a ↦ a ∈ R_Y).dom \ tupleFinset zs) ∈
          X.teamExList (tupleList zs)))
    (sub m ys hys_eq) (X.relOf xs) _ (fun R_Y Rs' ↦ by
      have hr := realize_dqLinkMatrix (L := L) Q i hxs hys_inj hzs hws_inj hws_eq hys_eq
        Rs' X (teamOfRel ys fun a ↦ a ∈ R_Y) hdom (teamOfRel_dom _ _)
      rwa [relOf_teamOfRel hys_inj] at hr)]
  let B := X.teamExList (tupleList zs)
  have hexDom : B.dom = tupleFinset xs \ tupleFinset zs := by
    rw [DomTeam.teamExList_dom_eq, tupleList_toFinset, hdom]
  have hdisj : Disjoint B.dom (tupleFinset zs) := by rw [hexDom]; exact Finset.sdiff_disjoint
  constructor
  · rintro ⟨F, hFQ, hmod⟩
    let Y := B.extendRelTuple zs F
    have hYdom : Y.dom = tupleFinset ys := by
      simp [Y, DomTeam.extendRelTuple_dom, hexDom, hys_eq]
    have hysY : ∀ j, zs j ∈ Y.dom := fun j ↦ by
      rw [hYdom, hys_eq]; exact Finset.mem_union_right _ (mem_tupleFinset_iff.mpr ⟨j, rfl⟩)
    have hYsd : Y.dom \ tupleFinset zs = B.dom := by
      simpa [Y, DomTeam.extendRelTuple_dom] using Finset.union_sdiff_cancel_right hdisj
    have hteam : teamOfRel ys (fun a ↦ a ∈ Y.relOf ys) = Y := by
      refine DomTeam.ext ((teamOfRel_dom _ _).trans hYdom.symm) fun s ↦ ?_
      rw [mem_teamOfRel_iff]
      refine ⟨fun ⟨hds, a, ha, hsa⟩ ↦ ?_, fun hs ↦ ?_⟩
      · have hmem : assignOfTuple ys a ∈ Y :=
          (mem_relOf_iff_assignOfTuple hys_inj hYdom a).mp ha
        rwa [assignOfTuple_eq_of_eq hys_inj hds hsa] at hmem
      · have hds : HasDom s (tupleFinset ys) := hYdom ▸ Y.mem_dom s hs
        refine ⟨hds, fun k ↦ toTotal s (ys k), ?_, fun k ↦
          (some_toTotal_of_mem_dom hds (mem_tupleFinset_iff.mpr ⟨k, rfl⟩)).symm⟩
        change (fun k ↦ toTotal s (ys k)) ∈ Y.relOf ys
        rwa [mem_relOf_iff_assignOfTuple hys_inj hYdom, ← eq_assignOfTuple hys_inj hds]
    refine ⟨Y.relOf ys, ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩, (ih hys_eq hys_inj hYdom).mp hmod⟩
    · rw [hteam]
      have hfib_eq : Y.fiberTuple zs s = F s := by
        have hdom_s : HasDom s (Y.dom \ tupleFinset zs) := hYsd.symm ▸ B.mem_dom s hs
        ext a; rw [DomTeam.mem_fiberTuple_iff_of_inj hzs hysY hdom_s,
          DomTeam.mem_extendRelTuple_iff]
        refine ⟨fun ⟨s', _, a', ha', heq⟩ ↦ ?_, fun ha ↦ ⟨s, hs, a, ha, rfl⟩⟩
        have heq' := (updateTupleOpt_eq_iff hzs (d := Y.dom) hdom_s
          (hYsd.symm ▸ B.mem_dom _ ‹_›)).mp heq
        exact heq'.2 ▸ heq'.1 ▸ ha'
      rw [hfib_eq]; exact hFQ s hs
    · rw [hteam] at ht ⊢; rcases ht with ⟨s, hsB, a, _, rfl⟩
      have hd_s : HasDom s (Y.dom \ tupleFinset zs) := hYsd.symm ▸ B.mem_dom s hsB
      rw [restrictAssign_updateTupleOpt_sdiff hd_s]; exact hsB
  · rintro ⟨R_Y, ⟨hQ, _⟩, hsub⟩
    let Y := teamOfRel ys (fun a ↦ a ∈ R_Y)
    have hYrel : Y.relOf ys = R_Y := relOf_teamOfRel hys_inj _
    have hYdom : Y.dom = tupleFinset ys := teamOfRel_dom _ _
    have hysY : ∀ j, zs j ∈ Y.dom := fun j ↦ by
      rw [hYdom, hys_eq]; exact Finset.mem_union_right _ (mem_tupleFinset_iff.mpr ⟨j, rfl⟩)
    have hYsd : Y.dom \ tupleFinset zs = B.dom := by
      rw [hYdom, hys_eq, hexDom]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    have hYmod : DQModels Q Y φ := (ih hys_eq hys_inj hYdom).mpr (by rwa [hYrel])
    refine ⟨fun s ↦ Y.fiberTuple zs s, hQ, hYmod.anti ⟨?_, ?_⟩⟩
    · rw [DomTeam.extendRelTuple_dom, hexDom, hYdom, hys_eq, Finset.sdiff_union_self_eq_union]
    · rintro _ ⟨s, hsB, a, ha, rfl⟩
      have hdom_s : HasDom s (Y.dom \ tupleFinset zs) := hYsd.symm ▸ B.mem_dom s hsB
      exact (DomTeam.mem_fiberTuple_iff_of_inj hzs hysY hdom_s).mp ha

/-- Constructive translation of a `D(Q)` formula `φ` along an injective tuple `xs`
covering `fv(φ)` into `ESOQFormula L arity n`. -/
noncomputable def dqToESOQ [DecidableEq V] :
    ∀ {n : ℕ} (xs : Fin n → V) (φ : DQFormula L arity V),
      φ.fv ⊆ tupleFinset xs → ESOQFormula L arity n
  | _, xs, .lit ℓ, hfv => esoQLitFormula true xs ℓ hfv
  | _, xs, .depAtom ts t, hfv => esoQDepAtom xs ts t hfv
  | _, xs, .and φ ψ, hfv =>
      esoQExtOp true (dqToESOQ xs φ (Finset.Subset.trans Finset.subset_union_left hfv))
        (dqToESOQ xs ψ (Finset.Subset.trans Finset.subset_union_right hfv))
  | _, xs, .or φ ψ, hfv =>
      esoQBinOp false (dqToESOQ xs φ (Finset.Subset.trans Finset.subset_union_left hfv))
        (dqToESOQ xs ψ (Finset.Subset.trans Finset.subset_union_right hfv))
  | _, xs, .ex x φ, hfv =>
      if hx : x ∈ tupleFinset xs then
        esoQQuantMem false (mem_tupleFinset_iff.mp hx).choose
          (dqToESOQ xs φ (Finset.insert_eq_of_mem hx ▸ fv_subset_insert_of_erase hfv))
      else
        esoQQuantNotMem false (dqToESOQ (Fin.snoc xs x) φ
          (tupleFinset_snoc xs x ▸ fv_subset_insert_of_erase hfv))
  | _, xs, .all x φ, hfv =>
      if hx : x ∈ tupleFinset xs then
        esoQExtendUnivMem (mem_tupleFinset_iff.mp hx).choose
          (dqToESOQ xs φ (Finset.insert_eq_of_mem hx ▸ fv_subset_insert_of_erase hfv))
      else
        esoQExtendUnivNotMem (dqToESOQ (Fin.snoc xs x) φ
          (tupleFinset_snoc xs x ▸ fv_subset_insert_of_erase hfv))
  | _, xs, .gq i zs φ, hfv =>
      gqDStep i xs zs fun _ ys hys ↦
        dqToESOQ ys φ (hys ▸ fv_subset_union_of_sdiff hfv)

/-- Condition that every generalized quantifier binder `Q_i x̄` inside a `D(Q)` formula uses a
tuple of distinct variables (`Function.Injective x̄`). -/
@[expose] def DQFormula.InjQuantifiers : DQFormula L arity V → Prop
  | .lit _ | .depAtom _ _ => True
  | .and φ ψ | .or φ ψ => φ.InjQuantifiers ∧ ψ.InjQuantifiers
  | .ex _ φ | .all _ φ => φ.InjQuantifiers
  | .gq _ xs φ => Function.Injective xs ∧ φ.InjQuantifiers

private lemma dqModels_ex_step [DecidableEq V] [L.Structure M] [Nonempty M]
    (Q : ∀ j : ι, GeneralizedQuantifier.{v} (arity j)) {n : ℕ}
    {xs : Fin n → V} (hxs : Function.Injective xs) (x : V) {φ : DQFormula L arity V}
    (hfv : φ.fv.erase x ⊆ tupleFinset xs)
    (ih : ∀ {m : ℕ} {ys : Fin m → V}, Function.Injective ys →
      (h : φ.fv ⊆ tupleFinset ys) → ∀ {Y : DomTeam V M}, Y.dom = tupleFinset ys →
      (DQModels Q Y φ ↔ (dqToESOQ ys φ h).Realize Q M (Y.relOf ys)))
    {X : DomTeam V M} (hdom : X.dom = tupleFinset xs) :
    DQModels Q X (.ex x φ) ↔
      (if hx : x ∈ tupleFinset xs then
          esoQQuantMem false (mem_tupleFinset_iff.mp hx).choose
            (dqToESOQ xs φ (Finset.insert_eq_of_mem hx ▸ fv_subset_insert_of_erase hfv))
        else esoQQuantNotMem false (dqToESOQ (Fin.snoc xs x) φ
            (tupleFinset_snoc xs x ▸ fv_subset_insert_of_erase hfv))).Realize
        Q M (X.relOf xs) := by
  rw [dqModels_ex_iff]
  by_cases hx : x ∈ tupleFinset xs
  · simp only [hx, ↓reduceDIte, realize_esoQQuantMem, Bool.false_eq_true]
    have hj : xs (mem_tupleFinset_iff.mp hx).choose = x :=
      (mem_tupleFinset_iff.mp hx).choose_spec
    constructor
    · rintro ⟨Y, hxY, hYop, hY⟩
      have hYdom : Y.dom = tupleFinset xs := by
        have heq : Y.dom.erase x = X.dom.erase x := by
          simpa using congrArg DomTeam.dom hYop
        rw [dom_eq_insert_of_erase_eq hxY heq, hdom, Finset.insert_eq_of_mem hx]
      refine ⟨Y.relOf xs, ?_, (ih hxs _ hYdom).mp hY⟩
      rw [← hj] at hYop; simpa using (quant_eq_iff_relOf_mem hxs hdom hYdom _ false).mp hYop
    · rintro ⟨R_Y, hlink, hY⟩
      let Y := teamOfRel (M := M) xs (fun a ↦ a ∈ R_Y)
      have hYdom : Y.dom = tupleFinset xs := teamOfRel_dom _ _
      have hYrel : Y.relOf xs = R_Y := relOf_teamOfRel hxs _
      refine ⟨Y, hYdom.symm ▸ hx, ?_, (ih hxs _ hYdom).mpr (by rwa [hYrel])⟩
      rw [← hj]
      simpa using (quant_eq_iff_relOf_mem hxs hdom hYdom _ false).mpr (by rwa [hYrel])
  · simp only [hx, ↓reduceDIte, realize_esoQQuantNotMem, Bool.false_eq_true]
    have hsnoc := snoc_injective hxs hx
    constructor
    · rintro ⟨Y, hxY, hYop, hY⟩
      have hYdom : Y.dom = tupleFinset (Fin.snoc xs x) := by
        have heq : Y.dom.erase x = X.dom.erase x := by
          simpa using congrArg DomTeam.dom hYop
        rw [dom_eq_insert_of_erase_eq hxY heq, hdom, tupleFinset_snoc]
      refine ⟨Y.relOf (Fin.snoc xs x), ?_, (ih hsnoc _ hYdom).mp hY⟩
      simpa using (quant_eq_iff_relOf_notMem hxs hx hdom hYdom false).mp hYop
    · rintro ⟨R_Y, hlink, hY⟩
      let Y := teamOfRel (M := M) (Fin.snoc xs x) (fun a ↦ a ∈ R_Y)
      have hYdom : Y.dom = tupleFinset (Fin.snoc xs x) := teamOfRel_dom _ _
      have hYrel : Y.relOf (Fin.snoc xs x) = R_Y := relOf_teamOfRel hsnoc _
      have hxY : x ∈ Y.dom := by rw [hYdom, tupleFinset_snoc]; simp
      refine ⟨Y, hxY, ?_, (ih hsnoc _ hYdom).mpr (by rwa [hYrel])⟩
      simpa using (quant_eq_iff_relOf_notMem hxs hx hdom hYdom false).mpr (by rwa [hYrel])

private lemma dqModels_all_step [DecidableEq V] [L.Structure M] [Nonempty M]
    (Q : ∀ j : ι, GeneralizedQuantifier.{v} (arity j)) {n : ℕ}
    {xs : Fin n → V} (hxs : Function.Injective xs) (x : V) {φ : DQFormula L arity V}
    (hfv : φ.fv.erase x ⊆ tupleFinset xs)
    (ih : ∀ {m : ℕ} {ys : Fin m → V}, Function.Injective ys →
      (h : φ.fv ⊆ tupleFinset ys) → ∀ {Y : DomTeam V M}, Y.dom = tupleFinset ys →
      (DQModels Q Y φ ↔ (dqToESOQ ys φ h).Realize Q M (Y.relOf ys)))
    {X : DomTeam V M} (hdom : X.dom = tupleFinset xs) :
    DQModels Q X (.all x φ) ↔
      (if hx : x ∈ tupleFinset xs then
          esoQExtendUnivMem (mem_tupleFinset_iff.mp hx).choose
            (dqToESOQ xs φ (Finset.insert_eq_of_mem hx ▸ fv_subset_insert_of_erase hfv))
        else esoQExtendUnivNotMem (dqToESOQ (Fin.snoc xs x) φ
            (tupleFinset_snoc xs x ▸ fv_subset_insert_of_erase hfv))).Realize
        Q M (X.relOf xs) := by
  rw [dqModels_all_iff_team]
  by_cases hx : x ∈ tupleFinset xs
  · simp only [hx, ↓reduceDIte, realize_esoQExtendUnivMem]
    have hj : xs (mem_tupleFinset_iff.mp hx).choose = x :=
      (mem_tupleFinset_iff.mp hx).choose_spec
    have hYdom : (X.extendUniv x).dom = tupleFinset xs := by
      simp [hdom, Finset.insert_eq_of_mem hx]
    have hlink : ∀ a : Fin n → M, a ∈ (X.extendUniv x).relOf xs ↔
        ∃ b : M, Function.update a (mem_tupleFinset_iff.mp hx).choose b ∈ X.relOf xs := by
      intro a
      rw [mem_relOf_iff_assignOfTuple hxs hYdom, DomTeam.mem_extendUniv_iff]
      constructor
      · rintro ⟨s, hsX, b, heq⟩
        have hds : HasDom s (tupleFinset xs) := hdom ▸ X.mem_dom s hsX
        have hseq : Function.update (assignOfTuple xs a) x (some (toTotal s x)) = s := by
          refine funext fun v ↦ ?_; by_cases hv : v = x
          · subst hv; rw [Function.update_self]; exact some_toTotal_of_mem_dom hds hx
          · rw [Function.update_of_ne hv]
            have hv' := congrFun heq v
            rwa [Function.update_of_ne hv] at hv'
        refine ⟨toTotal s x, ?_⟩
        rw [mem_relOf_iff_assignOfTuple hxs hdom, ← assignOfTuple_update hxs, hj, hseq]
        exact hsX
      · rintro ⟨b, hb⟩
        rw [mem_relOf_iff_assignOfTuple hxs hdom, ← assignOfTuple_update hxs, hj] at hb
        refine ⟨_, hb, a (mem_tupleFinset_iff.mp hx).choose, ?_⟩
        refine funext fun v ↦ ?_; by_cases hv : v = x
        · subst hv; rw [Function.update_self]
          calc assignOfTuple xs a v = assignOfTuple xs a (xs (mem_tupleFinset_iff.mp hx).choose) :=
                by rw [hj]
            _ = some (a (mem_tupleFinset_iff.mp hx).choose) := assignOfTuple_apply hxs a _
        · rw [Function.update_of_ne hv, Function.update_of_ne hv]
    constructor
    · intro h
      exact ⟨(X.extendUniv x).relOf xs, hlink, (ih hxs _ hYdom).mp h⟩
    · rintro ⟨R_Y, hRY, hmod⟩
      have heq : (X.extendUniv x).relOf xs = R_Y := by
        ext a; exact (hlink a).trans (hRY a).symm
      exact (ih hxs _ hYdom).mpr (heq ▸ hmod)
  · simp only [hx, ↓reduceDIte, realize_esoQExtendUnivNotMem]
    have hsnoc := snoc_injective hxs hx
    have hYdom : (X.extendUniv x).dom = tupleFinset (Fin.snoc xs x) := by
      simp [hdom, tupleFinset_snoc]
    have hlink : ∀ (a : Fin n → M) (b : M),
        Fin.snoc a b ∈ (X.extendUniv x).relOf (Fin.snoc xs x) ↔ a ∈ X.relOf xs := by
      intro a b
      rw [mem_relOf_iff_assignOfTuple hsnoc hYdom, mem_relOf_iff_assignOfTuple hxs hdom,
        ← assignOfTuple_snoc hxs hx, DomTeam.mem_extendUniv_iff]
      constructor
      · rintro ⟨s, hsX, b', heq⟩
        have hxX : x ∉ X.dom := hdom ▸ hx
        have hseq : assignOfTuple xs a = s := by
          refine funext fun v ↦ ?_; by_cases hv : v = x
          · subst hv
            rw [assignOfTuple_of_notMem _ fun i hi ↦
              hx (mem_tupleFinset_iff.mpr ⟨i, hi⟩)]
            exact (Option.not_isSome_iff_eq_none.mp (mt (X.mem_dom s hsX v).mp hxX)).symm
          · have hv' := congrFun heq v
            rwa [Function.update_of_ne hv, Function.update_of_ne hv] at hv'
        exact hseq ▸ hsX
      · intro ha; exact ⟨assignOfTuple xs a, ha, b, rfl⟩
    constructor
    · intro h
      exact ⟨(X.extendUniv x).relOf (Fin.snoc xs x), hlink, (ih hsnoc _ hYdom).mp h⟩
    · rintro ⟨R_Y, hRY, hmod⟩
      have heq : (X.extendUniv x).relOf (Fin.snoc xs x) = R_Y := by
        ext ab; have hab : ab = Fin.snoc (Fin.init ab) (ab (Fin.last n)) :=
          (Fin.snoc_init_self ab).symm
        rw [hab]; exact (hlink _ _).trans (hRY _ _).symm
      exact (ih hsnoc _ hYdom).mpr (heq ▸ hmod)

private lemma dqModels_iff_realize_dqToESOQ [DecidableEq V] [L.Structure M] [Nonempty M]
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    {n : ℕ} {xs : Fin n → V} (hxs : Function.Injective xs) {φ : DQFormula L arity V}
    (hinj : φ.InjQuantifiers) (hfv : φ.fv ⊆ tupleFinset xs)
    {X : DomTeam V M} (hdom : X.dom = tupleFinset xs) :
    DQModels Q X φ ↔ (dqToESOQ xs φ hfv).Realize Q M (X.relOf xs) := by
  induction φ generalizing n xs X with
  | lit ℓ => exact (realize_esoQLitFormula Q hxs true ℓ hfv hdom).symm
  | depAtom ts t => exact (realize_esoQDepAtom Q hxs ts t hfv hdom).symm
  | and _ _ ih₁ ih₂ =>
    simp only [dqToESOQ, realize_esoQExtOp, ↓reduceIte]
    exact and_congr (ih₁ hxs hinj.1 _ hdom) (ih₂ hxs hinj.2 _ hdom)
  | or φ₁ φ₂ ih₁ ih₂ =>
    have h₁ : ∀ {Y : DomTeam V M}, Y.dom = tupleFinset xs →
        (DQModels Q Y φ₁ ↔
          (dqToESOQ xs φ₁ (Finset.Subset.trans Finset.subset_union_left hfv)).Realize Q M
            (Y.relOf xs)) :=
      fun hYd ↦ ih₁ hxs hinj.1 _ hYd
    have h₂ : ∀ {Z : DomTeam V M}, Z.dom = tupleFinset xs →
        (DQModels Q Z φ₂ ↔
          (dqToESOQ xs φ₂ (Finset.Subset.trans Finset.subset_union_right hfv)).Realize Q M
            (Z.relOf xs)) :=
      fun hZd ↦ ih₂ hxs hinj.2 _ hZd
    rw [dqToESOQ, realize_esoQBinOp]
    constructor
    · rintro ⟨Y, Z, hYZ, hY, hZ⟩
      have hYd : Y.dom = tupleFinset xs := hYZ.1.trans hdom
      have hZd : Z.dom = tupleFinset xs := hYZ.2.1.trans hdom
      refine ⟨Y.relOf xs, Z.relOf xs, fun a ↦ ?_, (h₁ hYd).mp hY, (h₂ hZd).mp hZ⟩
      simp only [Bool.false_eq_true, ↓reduceIte, mem_relOf_iff_assignOfTuple hxs hdom,
        mem_relOf_iff_assignOfTuple hxs hYd, mem_relOf_iff_assignOfTuple hxs hZd]
      exact hYZ.2.2 _
    · rintro ⟨R₁, R₂, hlink, h1, h2⟩
      let Y := teamOfRel (M := M) xs (fun a ↦ a ∈ R₁)
      let Z := teamOfRel (M := M) xs (fun a ↦ a ∈ R₂)
      have hYdom : Y.dom = tupleFinset xs := teamOfRel_dom _ _
      have hZdom : Z.dom = tupleFinset xs := teamOfRel_dom _ _
      have hYrel : Y.relOf xs = R₁ := relOf_teamOfRel hxs _
      have hZrel : Z.relOf xs = R₂ := relOf_teamOfRel hxs _
      refine ⟨Y, Z, ⟨hYdom.trans hdom.symm, hZdom.trans hdom.symm, fun s ↦ ?_⟩,
        (h₁ hYdom).mpr (by rwa [hYrel]), (h₂ hZdom).mpr (by rwa [hZrel])⟩
      by_cases hds : HasDom s (tupleFinset xs)
      · rw [eq_assignOfTuple hxs hds, ← mem_relOf_iff_assignOfTuple hxs hdom,
          ← mem_relOf_iff_assignOfTuple hxs hYdom, ← mem_relOf_iff_assignOfTuple hxs hZdom,
          hYrel, hZrel]
        simpa using hlink _
      · exact ⟨fun h ↦ absurd (hdom ▸ X.mem_dom s h) hds, fun h ↦ h.elim
          (fun h1 ↦ absurd (hYdom ▸ Y.mem_dom s h1) hds)
          (fun h2 ↦ absurd (hZdom ▸ Z.mem_dom s h2) hds)⟩
  | ex x _ ih =>
    exact dqModels_ex_step Q hxs x hfv (fun {m} {ys} hys h {Y} hY ↦ ih hys hinj h hY) hdom
  | all x _ ih =>
    exact dqModels_all_step Q hxs x hfv (fun {m} {ys} hys h {Y} hY ↦ ih hys hinj h hY) hdom
  | gq i zs _ ih =>
    exact realize_gqDStep Q i hxs hinj.1 _ (fun {m} {ys} _ hys {Y} hY ↦ ih hys hinj.2 _ hY) hdom

/-- Theorem (`quantifiers_by_teams_arxiv.tex`, lines 939–948, `D(Q) ≤ ESO(Q)` for formulas):
every `D(Q)` formula `φ` (with injective quantifier tuples) translates to an `ESO(Q)` formula
`Θ : ESOQFormula L arity n` such that `M, X ⊨_d φ ↔ (M, X.relOf xs) ⊨ Θ` uniformly over all
quantifier families `Q` and nonempty `L`-structures `M`. -/
theorem exists_esoQFormula_dqModels [DecidableEq V] {n : ℕ} {xs : Fin n → V}
    (hxs : Function.Injective xs) (φ : DQFormula L arity V) (hinj : φ.InjQuantifiers)
    (hfv : φ.fv ⊆ tupleFinset xs) :
    ∃ Θ : ESOQFormula L arity n,
      ∀ (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
        (M : Type v) [L.Structure M] [Nonempty M] (X : DomTeam V M),
        X.dom = tupleFinset xs → (DQModels Q X φ ↔ Θ.Realize Q M (X.relOf xs)) :=
  ⟨dqToESOQ xs φ hfv, fun Q _ _ _ _ hdom ↦ dqModels_iff_realize_dqToESOQ Q hxs hinj hfv hdom⟩

/-- Sentence corollary of `exists_esoQFormula_dqModels`: every `D(Q)` sentence translates to an
`ESOQSentence L arity` uniformly over `Q` and nonempty `L`-structures `M`. -/
theorem exists_esoQSentence_dqModels [DecidableEq V] (φ : DQFormula L arity V)
    (hinj : φ.InjQuantifiers) (hfv : φ.fv = ∅) :
    ∃ Θ : ESOQSentence L arity,
      ∀ (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
        (M : Type v) [L.Structure M] [Nonempty M],
        DQModelsSentence Q (M := M) φ ↔ Θ.Realize Q M := by
  have hsub : φ.fv ⊆ tupleFinset (Fin.elim0 : Fin 0 → V) := fun _ hv ↦ by simp [hfv] at hv
  let Θ₀ := dqToESOQ (Fin.elim0 : Fin 0 → V) φ hsub
  refine ⟨esoQSentenceOfZero Θ₀, fun Q M _ _ ↦ ?_⟩
  have hrel : (DomTeam.singletonEmpty : DomTeam V M).relOf Fin.elim0 = Set.univ := by
    ext a
    simp only [DomTeam.mem_relOf_iff, DomTeam.mem_singletonEmpty_iff, Set.mem_univ, iff_true]
    exact ⟨fun _ ↦ none, rfl, fun i ↦ Fin.elim0 i⟩
  have hdom0 : (DomTeam.singletonEmpty : DomTeam V M).dom =
      tupleFinset (Fin.elim0 : Fin 0 → V) := by
    ext v; simp [mem_tupleFinset_iff]
  change DQModels Q (DomTeam.singletonEmpty : DomTeam V M) φ ↔ _
  rw [dqModels_iff_realize_dqToESOQ Q (fun i ↦ Fin.elim0 i) hinj hsub hdom0,
    hrel, realize_esoQSentenceOfZero]

end DQToESOQ

end

end Papers.arxiv_2404_17295
