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
public import Papers.arxiv_2404_17295.Expressiveness
public import Papers.arxiv_2404_17295.GeneralizedQuantifiers
public import Papers.arxiv_2404_17295.ESOQLogic

/-!
# Separation and Closure Theorems for `mt(Q)`, `D(Q)`, and `ESO(Q)`

Formalization of automorphism invariance (`mtQModels_mapEquiv`), interval closure for monotone
increasing quantifiers (`mtQModels_interval_closure`), refutation of the formula-level claim
`D(Q) ≤ mt(Q)` and `ESO(Q) ≤ mt(Q)` (`quantifiers_by_teams_arxiv.tex` Theorem, lines 945–948)
for every monotone increasing quantifier family (`no_mtQFormula_dep_unary`,
`not_dq_le_mtQ_formulas`, `not_esoQ_le_mtQ_formulas`), and counterexamples showing that
non-monotone quantifiers such as `∃≤1` (`GQ.atMostOne`) and `∃!` (`GQ.existsUnique`) do not
satisfy interval closure (`atMostOne_not_interval_closed`, `existsUnique_not_interval_closed`).
-/

namespace Papers.arxiv_2404_17295

open FirstOrder FirstOrder.Language

universe u w uq u' v

public section

variable {L : Language.{u, w}} {ι : Type uq} {arity : ι → ℕ} {V : Type u'} {M : Type v}

/-! ## Section 1: Automorphism Invariance and Interval Closure for `mt(Q)` -/

section EquivAndClosure

private lemma restrictAssign_mapAssign [DecidableEq V] (σ : M ≃ M) (t : V → Option M)
    (A : Finset V) :
    restrictAssign (mapAssign σ t) A = mapAssign σ (restrictAssign t A) := by
  funext v; by_cases hv : v ∈ A <;> simp [restrictAssign_apply, hv]

private lemma DomTeam.fiberTuple_mapEquiv [DecidableEq V] (σ : M ≃ M) (Y : DomTeam V M)
    {n : ℕ} (xs : Fin n → V) (s : V → Option M) :
    (Y.mapEquiv σ).fiberTuple xs s =
      (fun g ↦ σ ∘ g) '' (Y.fiberTuple xs (mapAssign σ.symm s)) := by
  ext a; simp only [Set.mem_image]
  constructor
  · rintro ⟨t, ht, hres, hval⟩
    rw [DomTeam.mapEquiv_dom] at hres
    refine ⟨σ.symm ∘ a, ⟨mapAssign σ.symm t, ht, ?_, fun i ↦ ?_⟩, by ext i; simp⟩
    · rw [restrictAssign_mapAssign, hres]
    · simp only [Function.comp_apply, mapAssign_apply, hval i, Option.map_some]
  · rintro ⟨b, ⟨t', ht', hres, hval⟩, rfl⟩
    refine ⟨mapAssign σ t', ?_, ?_, fun i ↦ by simp [mapAssign_apply, hval i]⟩
    · simp [DomTeam.mem_mapEquiv_iff, ht']
    · rw [DomTeam.mapEquiv_dom, restrictAssign_mapAssign, hres, mapAssign_self_symm]

lemma DomTeam.mapEquiv_teamGQ [DecidableEq V] {n : ℕ} (Q : GeneralizedQuantifier.{v} n)
    (σ : M ≃ M) (xs : Fin n → V) (Y : DomTeam V M) :
    (Y.mapEquiv σ).teamGQ Q xs = (Y.teamGQ Q xs).mapEquiv σ := by
  refine DomTeam.ext rfl fun s ↦ ?_
  simp only [DomTeam.mem_teamGQ_iff, DomTeam.mem_mapEquiv_iff, DomTeam.mapEquiv_dom]
  rw [DomTeam.fiberTuple_mapEquiv, Q.mem_image_equiv_iff σ]
  exact and_congr (hasDom_mapAssign σ.symm).symm Iff.rfl

lemma DomTeam.mapEquiv_teamExList [DecidableEq V] (σ : M ≃ M) (ws : List V)
    (X : DomTeam V M) :
    (X.mapEquiv σ).teamExList ws = (X.teamExList ws).mapEquiv σ := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => simp only [DomTeam.teamExList_cons, ih, DomTeam.mapEquiv_teamEx]

private lemma dom_eq_insert_of_erase_eq' [DecidableEq V] {d₁ d₂ : Finset V} {x : V}
    (hx : x ∈ d₁) (heq : d₁.erase x = d₂.erase x) : d₁ = insert x d₂ := by
  ext v; by_cases hv : v = x
  · subst hv; simp [hx]
  · simpa [hv] using Finset.ext_iff.mp heq v

private lemma fv_subset_insert_of_erase' [DecidableEq V] {A B : Finset V} {x : V}
    (h : A.erase x ⊆ B) : A ⊆ insert x B := fun v hv ↦ by
  by_cases hvx : v = x
  · subst hvx; exact Finset.mem_insert_self v B
  · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨hvx, hv⟩))

private lemma fv_subset_union_of_sdiff' [DecidableEq V] {A B C : Finset V}
    (h : A \ B ⊆ C) : A ⊆ C ∪ B := fun v hv ↦ by
  by_cases hvB : v ∈ B
  · exact Finset.mem_union_right _ hvB
  · exact Finset.mem_union_left _ (h (Finset.mem_sdiff.mpr ⟨hv, hvB⟩))

private lemma literal_realize_comp_equiv' [L.Structure M] (σ : M ≃[L] M) (s : V → M)
    (ℓ : Literal L V) : ℓ.Realize (σ ∘ s) ↔ ℓ.Realize s := by
  have hrel : ∀ {k : ℕ} (R : L.Relations k) (ts : Fin k → L.Term V),
      Atom.Realize (σ ∘ s) (.rel R ts) ↔ Atom.Realize s (.rel R ts) := fun R ts ↦ by
    simp only [Atom.realize_rel]
    have h : (fun i ↦ (ts i).realize (σ ∘ s)) = σ ∘ fun i ↦ (ts i).realize s := by
      funext i; exact HomClass.realize_term σ
    rw [h]; exact StrongHomClass.map_rel σ R _
  cases ℓ with
  | pos a => cases a with
    | eq t₁ t₂ =>
      simp only [Literal.realize_pos, Atom.realize_eq, HomClass.realize_term]
      exact σ.injective.eq_iff
    | rel R ts => exact hrel R ts
  | neg a => cases a with
    | eq t₁ t₂ =>
      simp only [Literal.realize_neg, Atom.realize_eq, HomClass.realize_term]
      exact not_congr σ.injective.eq_iff
    | rel R ts => exact not_congr (hrel R ts)

private lemma toTotal_mapAssign_eq' [Nonempty M] (σ : M ≃ M) {s : V → Option M} {d : Finset V}
    (hs : HasDom s d) {v : V} (hv : v ∈ d) : toTotal (mapAssign σ s) v = σ (toTotal s v) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((hs v).mpr hv)
  simp [toTotal_apply, mapAssign_apply, ha]

private lemma mtQModels_mapEquiv_mp [L.Structure M] [Nonempty M] [DecidableEq V]
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    (σ : M ≃[L] M) {X : DomTeam V M} {φ : MtQFormula L arity V} (hfv : φ.fv ⊆ X.dom)
    (hmod : MtQModels Q X φ) : MtQModels Q (X.mapEquiv σ.toEquiv) φ := by
  induction φ generalizing X with
  | lit ℓ =>
    intro t hdt
    have hds : HasDom (mapAssign σ.toEquiv.symm t) X.dom := (hasDom_mapAssign _).mpr hdt
    rw [DomTeam.mem_mapEquiv_iff, hmod _ hds]
    exact (Literal.realize_congr fun v hv ↦
      toTotal_mapAssign_eq' σ.toEquiv.symm hdt (hfv hv)).trans
        (literal_realize_comp_equiv' σ.symm (toTotal t) ℓ)
  | and _ _ ih₁ ih₂ =>
    rcases hmod with ⟨Y, Z, hYZ, hY, hZ⟩
    exact ⟨Y.mapEquiv σ.toEquiv, Z.mapEquiv σ.toEquiv, DomTeam.isInter_mapEquiv σ.toEquiv hYZ,
      ih₁ (hYZ.1 ▸ Finset.Subset.trans Finset.subset_union_left hfv) hY,
      ih₂ (hYZ.2.1 ▸ Finset.Subset.trans Finset.subset_union_right hfv) hZ⟩
  | or _ _ ih₁ ih₂ =>
    rcases hmod with ⟨Y, Z, hYZ, hY, hZ⟩
    exact ⟨Y.mapEquiv σ.toEquiv, Z.mapEquiv σ.toEquiv, DomTeam.isUnion_mapEquiv σ.toEquiv hYZ,
      ih₁ (hYZ.1 ▸ Finset.Subset.trans Finset.subset_union_left hfv) hY,
      ih₂ (hYZ.2.1 ▸ Finset.Subset.trans Finset.subset_union_right hfv) hZ⟩
  | extAnd _ _ ih₁ ih₂ =>
    exact ⟨ih₁ (Finset.Subset.trans Finset.subset_union_left hfv) hmod.1,
      ih₂ (Finset.Subset.trans Finset.subset_union_right hfv) hmod.2⟩
  | extOr _ _ ih₁ ih₂ =>
    exact hmod.elim (fun h ↦ Or.inl (ih₁ (Finset.Subset.trans Finset.subset_union_left hfv) h))
      (fun h ↦ Or.inr (ih₂ (Finset.Subset.trans Finset.subset_union_right hfv) h))
  | ex x _ ih =>
    rcases hmod with ⟨Y, hxY, hYex, hY⟩
    have hYdom := dom_eq_insert_of_erase_eq' hxY (by simpa using congrArg DomTeam.dom hYex)
    exact ⟨Y.mapEquiv σ.toEquiv, hxY,
      by rw [DomTeam.mapEquiv_teamEx, hYex, ← DomTeam.mapEquiv_teamEx],
      ih (hYdom ▸ fv_subset_insert_of_erase' hfv) hY⟩
  | all x _ ih =>
    rcases hmod with ⟨Y, hxY, hYall, hY⟩
    have hYdom := dom_eq_insert_of_erase_eq' hxY (by simpa using congrArg DomTeam.dom hYall)
    exact ⟨Y.mapEquiv σ.toEquiv, hxY,
      by rw [DomTeam.mapEquiv_teamAll, hYall, ← DomTeam.mapEquiv_teamEx],
      ih (hYdom ▸ fv_subset_insert_of_erase' hfv) hY⟩
  | gq i xs ψ ih =>
    rcases hmod with ⟨Y, hxsY, hYeq, hY⟩
    have hsd : Y.dom \ tupleFinset xs = X.dom \ tupleFinset xs := by
      have h1 := congrArg DomTeam.dom hYeq
      rwa [DomTeam.teamGQ_dom, DomTeam.teamExList_dom_eq, tupleList_toFinset] at h1
    have hYdom : Y.dom = (X.dom \ tupleFinset xs) ∪ tupleFinset xs := by
      rw [← hsd]; exact (Finset.sdiff_union_of_subset
        (Finset.image_subset_iff.mpr fun j _ ↦ hxsY j)).symm
    have hfv' : ψ.fv ⊆ Y.dom := by
      rw [hYdom, Finset.sdiff_union_self_eq_union]
      exact fv_subset_union_of_sdiff' hfv
    refine ⟨Y.mapEquiv σ.toEquiv, hxsY, ?_, ih hfv' hY⟩
    rw [DomTeam.mapEquiv_teamGQ, hYeq, ← DomTeam.mapEquiv_teamExList]

/-- Automorphism invariance of `mt(Q)` satisfaction for arbitrary generalized quantifiers `Q`:
for any `L`-automorphism `σ : M ≃[L] M` and `fv(φ) ⊆ dom(X)`, `X ⊨_mt φ ↔ σ(X) ⊨_mt φ`. -/
theorem mtQModels_mapEquiv [L.Structure M] [Nonempty M] [DecidableEq V]
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    (σ : M ≃[L] M) {X : DomTeam V M} {φ : MtQFormula L arity V} (hfv : φ.fv ⊆ X.dom) :
    MtQModels Q X φ ↔ MtQModels Q (X.mapEquiv σ.toEquiv) φ :=
  ⟨mtQModels_mapEquiv_mp Q σ hfv, fun h ↦ by
    simpa [show σ.symm.toEquiv = σ.toEquiv.symm from rfl] using
      mtQModels_mapEquiv_mp Q σ.symm (X := X.mapEquiv σ.toEquiv) hfv h⟩

private lemma restrictAssign_of_hasDom' [DecidableEq V] {s : V → Option M} {d : Finset V}
    (hs : HasDom s d) : restrictAssign s d = s := by
  funext v; by_cases hv : v ∈ d
  · simp [restrictAssign_apply, hv]
  · simp [restrictAssign_apply, hv, Option.not_isSome_iff_eq_none.mp (mt (hs v).mp hv)]

private lemma mem_teamEx_or_mapEquiv' [DecidableEq V] {σ : M ≃ M} {X U : DomTeam V M}
    (hdom : X.dom = U.dom) (hU : ∀ t ∈ U, t ∈ X ∨ t ∈ X.mapEquiv σ) (x : V) {s : V → Option M}
    (hs : s ∈ U.teamEx x) : s ∈ X.teamEx x ∨ s ∈ (X.mapEquiv σ).teamEx x := by
  by_cases hx : x ∈ X.dom
  · rcases (DomTeam.mem_teamEx_iff_of_mem (hdom ▸ hx)).mp hs with ⟨hds, a, ha⟩
    exact (hU _ ha).elim
      (fun haX ↦ Or.inl ((DomTeam.mem_teamEx_iff_of_mem hx).mpr ⟨hdom.symm ▸ hds, a, haX⟩))
      (fun haσ ↦ Or.inr ((DomTeam.mem_teamEx_iff_of_mem (X := X.mapEquiv σ) hx).mpr
        ⟨hdom.symm ▸ hds, a, haσ⟩))
  · rw [DomTeam.teamEx_of_notMem (hdom ▸ hx)] at hs
    rw [DomTeam.teamEx_of_notMem hx, DomTeam.teamEx_of_notMem (X := X.mapEquiv σ) hx]
    exact hU s hs

private lemma mem_teamExList_or_mapEquiv [DecidableEq V] {σ : M ≃ M} {X U : DomTeam V M}
    (hdom : X.dom = U.dom) (hU : ∀ t ∈ U, t ∈ X ∨ t ∈ X.mapEquiv σ) (ws : List V)
    {s : V → Option M} (hs : s ∈ U.teamExList ws) :
    s ∈ X.teamExList ws ∨ s ∈ (X.mapEquiv σ).teamExList ws := by
  obtain ⟨hds, t, htU, hst⟩ := DomTeam.mem_teamExList_iff.mp hs
  exact (hU t htU).elim
    (fun htX ↦ Or.inl (DomTeam.mem_teamExList_iff.mpr ⟨hdom ▸ hds, t, htX, hdom ▸ hst⟩))
    (fun htσ ↦ Or.inr (DomTeam.mem_teamExList_iff.mpr ⟨hdom ▸ hds, t, htσ, hdom ▸ hst⟩))

private lemma interval_closure_quant_step' [DecidableEq V] (isAll : Bool) (σ : M ≃ M)
    {X U Y : DomTeam V M} {x : V} (hxY : x ∈ Y.dom) (hsub : X ⊆ U)
    (hcov : ∀ s ∈ U, s ∈ X ∨ s ∈ X.mapEquiv σ)
    (hYop : (if isAll then Y.teamAll x else Y.teamEx x) = X.teamEx x) :
    ∃ Y' : DomTeam V M, x ∈ Y'.dom ∧
      (if isAll then Y'.teamAll x else Y'.teamEx x) = U.teamEx x ∧
      Y ⊆ Y' ∧ (∀ t ∈ Y', t ∈ Y ∨ t ∈ Y.mapEquiv σ) := by
  have hYdom : Y.dom = insert x X.dom := dom_eq_insert_of_erase_eq' hxY (by
    cases isAll <;> simpa using congrArg DomTeam.dom hYop)
  let Y' : DomTeam V M :=
    { dom := Y.dom
      carrier := { t | t ∈ Y ∨ (t ∈ Y.mapEquiv σ ∧
        restrictAssign t (Y.dom.erase x) ∈ U.teamEx x) }
      mem_dom := fun t ht ↦ ht.elim (Y.mem_dom t) fun h ↦ (Y.mapEquiv σ).mem_dom t h.1 }
  refine ⟨Y', hxY, ?_, ⟨rfl, fun _ h ↦ Or.inl h⟩, fun _ ht ↦ ht.elim Or.inl (fun h ↦ Or.inr h.1)⟩
  cases isAll
  · simp only [Bool.false_eq_true, ↓reduceIte] at hYop ⊢
    refine DomTeam.ext (by simp [Y', hYdom, hsub.1]) fun s ↦ ?_
    rw [DomTeam.mem_teamEx_iff_of_mem (show x ∈ Y'.dom from hxY)]
    refine ⟨?_, fun hsU ↦ ?_⟩
    · rintro ⟨hds, a, haY | ⟨_, haU⟩⟩
      · exact (DomTeam.teamEx_mono hsub).2 s
          (hYop ▸ (DomTeam.mem_teamEx_iff_of_mem hxY).mpr ⟨hds, a, haY⟩)
      · rwa [restrictAssign_update_erase, restrictAssign_of_hasDom' hds] at haU
    · have hds : HasDom s (Y.dom.erase x) := by
        simpa [hYdom, hsub.1] using (U.teamEx x).mem_dom s hsU
      rcases mem_teamEx_or_mapEquiv' hsub.1 hcov x hsU with hsX | hsσ
      · obtain ⟨_, a, ha⟩ := (DomTeam.mem_teamEx_iff_of_mem hxY).mp (hYop ▸ hsX)
        exact ⟨hds, a, Or.inl ha⟩
      · rw [DomTeam.mapEquiv_teamEx, ← hYop, ← DomTeam.mapEquiv_teamEx] at hsσ
        obtain ⟨_, a, ha⟩ := (DomTeam.mem_teamEx_iff_of_mem (X := Y.mapEquiv σ) hxY).mp hsσ
        exact ⟨hds, a, Or.inr ⟨ha, by
          rwa [restrictAssign_update_erase, restrictAssign_of_hasDom' hds]⟩⟩
  · simp only [↓reduceIte] at hYop ⊢
    refine DomTeam.ext (by simp [Y', hYdom, hsub.1]) fun s ↦ ?_
    rw [DomTeam.mem_teamAll_iff_of_mem (show x ∈ Y'.dom from hxY)]
    refine ⟨?_, fun hsU ↦ ?_⟩
    · rintro ⟨hds, ha⟩
      by_cases hall : ∀ a : M, Function.update s x (some a) ∈ Y
      · exact (DomTeam.teamEx_mono hsub).2 s
          (hYop ▸ (DomTeam.mem_teamAll_iff_of_mem hxY).mpr ⟨hds, hall⟩)
      · push Not at hall; obtain ⟨a, haNotY⟩ := hall
        rcases ha a with haY | ⟨_, haU⟩
        · exact False.elim (haNotY haY)
        · rwa [restrictAssign_update_erase, restrictAssign_of_hasDom' hds] at haU
    · have hds : HasDom s (Y.dom.erase x) := by
        simpa [hYdom, hsub.1] using (U.teamEx x).mem_dom s hsU
      rcases mem_teamEx_or_mapEquiv' hsub.1 hcov x hsU with hsX | hsσ
      · obtain ⟨_, ha⟩ := (DomTeam.mem_teamAll_iff_of_mem hxY).mp (hYop ▸ hsX)
        exact ⟨hds, fun a ↦ Or.inl (ha a)⟩
      · rw [DomTeam.mapEquiv_teamEx, ← hYop, ← DomTeam.mapEquiv_teamAll] at hsσ
        obtain ⟨_, ha⟩ := (DomTeam.mem_teamAll_iff_of_mem (X := Y.mapEquiv σ) hxY).mp hsσ
        exact ⟨hds, fun a ↦ Or.inr ⟨ha a, by
          rwa [restrictAssign_update_erase, restrictAssign_of_hasDom' hds]⟩⟩

private lemma interval_closure_gq_step [DecidableEq V] {n : ℕ}
    {Q : GeneralizedQuantifier.{v} n} (hmono : Q.IsMonotoneIncreasing) (σ : M ≃ M)
    {X U Y : DomTeam V M} {xs : Fin n → V} (hsub : X ⊆ U)
    (hcov : ∀ s ∈ U, s ∈ X ∨ s ∈ X.mapEquiv σ)
    (hYeq : Y.teamGQ Q xs = X.teamExList (tupleList xs)) :
    ∃ Y' : DomTeam V M, Y'.dom = Y.dom ∧
      Y'.teamGQ Q xs = U.teamExList (tupleList xs) ∧
      Y ⊆ Y' ∧ (∀ t ∈ Y', t ∈ Y ∨ t ∈ Y.mapEquiv σ) := by
  let d := Y.dom \ tupleFinset xs
  have hd_eq : d = X.dom \ tupleFinset xs := by
    have h1 := congrArg DomTeam.dom hYeq
    rwa [DomTeam.teamGQ_dom, DomTeam.teamExList_dom_eq, tupleList_toFinset] at h1
  let Y' : DomTeam V M :=
    { dom := Y.dom
      carrier := { t | t ∈ Y ∨
        (t ∈ Y.mapEquiv σ ∧ restrictAssign t d ∈ U.teamExList (tupleList xs)) }
      mem_dom := fun t ht ↦ ht.elim (Y.mem_dom t) fun h ↦ (Y.mapEquiv σ).mem_dom t h.1 }
  refine ⟨Y', rfl, ?_, ⟨rfl, fun _ h ↦ Or.inl h⟩, fun _ ht ↦ ht.elim Or.inl (fun h ↦ Or.inr h.1)⟩
  refine DomTeam.ext (by
    rw [DomTeam.teamGQ_dom, DomTeam.teamExList_dom_eq, tupleList_toFinset, ← hsub.1]; exact hd_eq)
    fun s ↦ ?_
  rw [DomTeam.mem_teamGQ_iff]
  change HasDom s d ∧ Q.mem M (Y'.fiberTuple xs s) ↔ s ∈ U.teamExList (tupleList xs)
  constructor
  · rintro ⟨hds, hQ⟩
    by_contra hsU
    have hfib : Y'.fiberTuple xs s = Y.fiberTuple xs s := by
      ext a; constructor
      · rintro ⟨t, htY | ⟨_, htU⟩, hres, hval⟩
        · exact ⟨t, htY, hres, hval⟩
        · exact False.elim (hsU (hres ▸ htU))
      · rintro ⟨t, htY, hres, hval⟩
        exact ⟨t, Or.inl htY, hres, hval⟩
    rw [hfib] at hQ
    have hsX : s ∈ Y.teamGQ Q xs := ⟨hds, hQ⟩
    rw [hYeq] at hsX
    exact hsU ((DomTeam.teamExList_mono hsub).2 s hsX)
  · intro hsU
    have hds : HasDom s d := by
      have h := (U.teamExList (tupleList xs)).mem_dom s hsU
      rwa [DomTeam.teamExList_dom_eq, tupleList_toFinset, ← hsub.1, ← hd_eq] at h
    refine ⟨hds, ?_⟩
    rcases mem_teamExList_or_mapEquiv hsub.1 hcov (tupleList xs) hsU with hsX | hsσ
    · rw [← hYeq, DomTeam.mem_teamGQ_iff] at hsX
      refine hmono M (fun (a : Fin n → M) (ha : a ∈ Y.fiberTuple xs s) ↦ ?_) hsX.2
      rcases ha with ⟨t, htY, hres, hval⟩
      exact ⟨t, Or.inl htY, hres, hval⟩
    · rw [DomTeam.mapEquiv_teamExList, ← hYeq, ← DomTeam.mapEquiv_teamGQ,
        DomTeam.mem_teamGQ_iff] at hsσ
      refine hmono M
        (fun (a : Fin n → M) (ha : a ∈ (Y.mapEquiv σ).fiberTuple xs s) ↦ ?_) hsσ.2
      rcases ha with ⟨t, htσ, hres, hval⟩
      exact ⟨t, Or.inr ⟨htσ, hres ▸ hsU⟩, hres, hval⟩

/-- Interval Closure Theorem for `mt(Q)` when every quantifier `Q i` is monotone increasing:
if `σ : M ≃[L] M` is an `L`-automorphism, `fv(φ) ⊆ dom(X)`, `X ⊨_mt φ`, and `X ⊆ U ⊆ X ∪ σ(X)`,
then `U ⊨_mt φ`. -/
theorem mtQModels_interval_closure [L.Structure M] [Nonempty M] [DecidableEq V]
    {Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)}
    (hmono : ∀ i : ι, (Q i).IsMonotoneIncreasing)
    (σ : M ≃[L] M) {X U : DomTeam V M} {φ : MtQFormula L arity V}
    (hfv : φ.fv ⊆ X.dom) (hX : MtQModels Q X φ) (hsub : X ⊆ U)
    (hcov : ∀ s ∈ U, s ∈ X ∨ s ∈ X.mapEquiv σ.toEquiv) : MtQModels Q U φ := by
  induction φ generalizing X U with
  | lit _ =>
    have hσ := (mtQModels_mapEquiv Q σ hfv).mp hX
    have hXU : X = U := DomTeam.ext hsub.1 fun s ↦ ⟨hsub.2 s, fun hsU ↦
      (hcov s hsU).elim id fun hsσ ↦ (hX s ((X.mapEquiv σ.toEquiv).mem_dom s hsσ)).mpr
        ((hσ s ((X.mapEquiv σ.toEquiv).mem_dom s hsσ)).mp hsσ)⟩
    exact hXU ▸ hX
  | and _ _ ih₁ ih₂ =>
    rcases hX with ⟨Y, Z, ⟨hYd, hZd, hYZ⟩, hY, hZ⟩
    refine ⟨DomTeam.union Y U (hYd.trans hsub.1), DomTeam.union Z U (hZd.trans hsub.1),
      ⟨hYd.trans hsub.1, hZd.trans hsub.1, fun s ↦ ?_⟩,
      ih₁ (hYd ▸ Finset.Subset.trans Finset.subset_union_left hfv) hY
        ⟨rfl, fun _ h ↦ Or.inl h⟩ fun s hs ↦ hs.elim Or.inl fun hsU ↦ (hcov s hsU).elim
          (fun h ↦ Or.inl ((hYZ s).mp h).1)
          (fun h ↦ Or.inr ((hYZ (mapAssign σ.toEquiv.symm s)).mp h).1),
      ih₂ (hZd ▸ Finset.Subset.trans Finset.subset_union_right hfv) hZ
        ⟨rfl, fun _ h ↦ Or.inl h⟩ fun s hs ↦ hs.elim Or.inl fun hsU ↦ (hcov s hsU).elim
          (fun h ↦ Or.inl ((hYZ s).mp h).2)
          (fun h ↦ Or.inr ((hYZ (mapAssign σ.toEquiv.symm s)).mp h).2)⟩
    simp only [DomTeam.mem_union_iff]
    exact ⟨fun hsU ↦ ⟨Or.inr hsU, Or.inr hsU⟩, fun ⟨h1, h2⟩ ↦
      h1.elim (fun h1Y ↦ h2.elim (fun h2Z ↦ hsub.2 s ((hYZ s).mpr ⟨h1Y, h2Z⟩)) id) id⟩
  | or _ _ ih₁ ih₂ =>
    rcases hX with ⟨Y, Z, ⟨hYd, hZd, hYZ⟩, hY, hZ⟩
    let mk (T : DomTeam V M) : DomTeam V M :=
      { dom := T.dom, carrier := { s | s ∈ T ∨ (s ∈ U ∧ s ∈ T.mapEquiv σ.toEquiv) }
        mem_dom := fun s hs ↦
          hs.elim (T.mem_dom s) fun h ↦ (T.mapEquiv σ.toEquiv).mem_dom s h.2 }
    refine ⟨mk Y, mk Z, ⟨hYd.trans hsub.1, hZd.trans hsub.1, fun s ↦ ⟨fun hsU ↦ ?_, ?_⟩⟩,
      ih₁ (hYd ▸ Finset.Subset.trans Finset.subset_union_left hfv) hY
        ⟨rfl, fun _ h ↦ Or.inl h⟩ fun _ hs ↦ hs.elim Or.inl (fun h ↦ Or.inr h.2),
      ih₂ (hZd ▸ Finset.Subset.trans Finset.subset_union_right hfv) hZ
        ⟨rfl, fun _ h ↦ Or.inl h⟩ fun _ hs ↦ hs.elim Or.inl (fun h ↦ Or.inr h.2)⟩
    · rcases hcov s hsU with hsX | hsσ
      · exact ((hYZ s).mp hsX).elim (fun h ↦ Or.inl (Or.inl h)) (fun h ↦ Or.inr (Or.inl h))
      · exact ((hYZ (mapAssign σ.toEquiv.symm s)).mp hsσ).elim
          (fun h ↦ Or.inl (Or.inr ⟨hsU, h⟩)) (fun h ↦ Or.inr (Or.inr ⟨hsU, h⟩))
    · rintro ((hsY | ⟨hsU, _⟩) | (hsZ | ⟨hsU, _⟩))
      · exact hsub.2 s ((hYZ s).mpr (Or.inl hsY))
      · exact hsU
      · exact hsub.2 s ((hYZ s).mpr (Or.inr hsZ))
      · exact hsU
  | extAnd _ _ ih₁ ih₂ =>
    exact ⟨ih₁ (Finset.Subset.trans Finset.subset_union_left hfv) hX.1 hsub hcov,
      ih₂ (Finset.Subset.trans Finset.subset_union_right hfv) hX.2 hsub hcov⟩
  | extOr _ _ ih₁ ih₂ =>
    exact hX.elim
      (fun h ↦ Or.inl (ih₁ (Finset.Subset.trans Finset.subset_union_left hfv) h hsub hcov))
      (fun h ↦ Or.inr (ih₂ (Finset.Subset.trans Finset.subset_union_right hfv) h hsub hcov))
  | ex x _ ih =>
    rcases hX with ⟨Y, hxY, hYex, hY⟩
    have hYdom := dom_eq_insert_of_erase_eq' hxY (by simpa using congrArg DomTeam.dom hYex)
    obtain ⟨Y', hxY', hY'eq, hYY', hY'cov⟩ :=
      interval_closure_quant_step' false σ.toEquiv hxY hsub hcov hYex
    exact ⟨Y', hxY', hY'eq, ih (hYdom ▸ fv_subset_insert_of_erase' hfv) hY hYY' hY'cov⟩
  | all x _ ih =>
    rcases hX with ⟨Y, hxY, hYall, hY⟩
    have hYdom := dom_eq_insert_of_erase_eq' hxY (by simpa using congrArg DomTeam.dom hYall)
    obtain ⟨Y', hxY', hY'eq, hYY', hY'cov⟩ :=
      interval_closure_quant_step' true σ.toEquiv hxY hsub hcov hYall
    exact ⟨Y', hxY', hY'eq, ih (hYdom ▸ fv_subset_insert_of_erase' hfv) hY hYY' hY'cov⟩
  | gq i xs ψ ih =>
    rcases hX with ⟨Y, hxsY, hYeq, hY⟩
    have hsd : Y.dom \ tupleFinset xs = X.dom \ tupleFinset xs := by
      have h1 := congrArg DomTeam.dom hYeq
      rwa [DomTeam.teamGQ_dom, DomTeam.teamExList_dom_eq, tupleList_toFinset] at h1
    have hYdom : Y.dom = (X.dom \ tupleFinset xs) ∪ tupleFinset xs := by
      rw [← hsd]; exact (Finset.sdiff_union_of_subset
        (Finset.image_subset_iff.mpr fun j _ ↦ hxsY j)).symm
    have hfv' : ψ.fv ⊆ Y.dom := by
      rw [hYdom, Finset.sdiff_union_self_eq_union]
      exact fv_subset_union_of_sdiff' hfv
    obtain ⟨Y', hY'd, hY'eq, hYY', hY'cov⟩ :=
      interval_closure_gq_step (hmono i) σ.toEquiv hsub hcov hYeq
    exact ⟨Y', fun j ↦ hY'd ▸ hxsY j, hY'eq, ih hfv' hY hYY' hY'cov⟩

end EquivAndClosure

/-! ## Section 2: Formula-Level Separation for Monotone Quantifiers & Non-Monotone Examples -/

section SeparationAndCounterexamples

private def emptyLangEquiv' [Language.empty.Structure M] (σ : M ≃ M) :
    M ≃[Language.empty] M where
  toEquiv := σ
  map_fun' f := Empty.elim f
  map_rel' R := Empty.elim R

private def teamOfSet' {d : Finset V} (S : Set (V → Option M))
    (hS : ∀ s ∈ S, HasDom s d) : DomTeam V M where
  dom := d
  carrier := S
  mem_dom := hS

/-- No `mt(Q)` formula with monotone increasing quantifiers `Q` expresses the unary dependence
atom `D(0)` on `ULift.{v} Bool` with domain `{0}`. -/
theorem no_mtQFormula_dep_unary
    {Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)}
    (hmono : ∀ i : ι, (Q i).IsMonotoneIncreasing) :
    ¬ ∃ φ : MtQFormula Language.empty arity (Fin 1),
      ∀ X : DomTeam (Fin 1) (ULift.{v} Bool), X.dom = {0} →
        (@MtQModels _ _ _ _ (ULift.{v} Bool) emptyStructure _ _ Q X φ ↔
          @DepModels _ _ (ULift.{v} Bool) emptyStructure _ _ X (.depAtom Fin.elim0 (.var 0))) := by
  let _ : Language.empty.Structure (ULift.{v} Bool) := emptyStructure
  rintro ⟨φ, hφ⟩
  let s₀ : Fin 1 → Option (ULift.{v} Bool) := fun _ ↦ some (ULift.up false)
  let s₁ : Fin 1 → Option (ULift.{v} Bool) := fun _ ↦ some (ULift.up true)
  let X : DomTeam (Fin 1) (ULift.{v} Bool) := teamOfSet' (d := {0}) {s₀} fun s hs v ↦ by
    rw [Set.mem_singleton_iff.mp hs]; simp [s₀, Fin.eq_zero v]
  let U : DomTeam (Fin 1) (ULift.{v} Bool) := teamOfSet' (d := {0}) {s₀, s₁} fun s hs v ↦ by
    rcases hs with rfl | rfl <;> simp [s₀, s₁, Fin.eq_zero v]
  let sw : ULift.{v} Bool ≃ ULift.{v} Bool := Equiv.swap (ULift.up false) (ULift.up true)
  let σ : ULift.{v} Bool ≃[Language.empty] ULift.{v} Bool := emptyLangEquiv' sw
  have hfv : φ.fv ⊆ X.dom := fun v _ ↦ by rw [Fin.eq_zero v]; exact Finset.mem_singleton_self 0
  have hXdep : DepModels (L := Language.empty) X (.depAtom Fin.elim0 (.var 0)) :=
    fun s hs s' hs' _ ↦ by rw [Set.mem_singleton_iff.mp hs, Set.mem_singleton_iff.mp hs']
  have hUmt : MtQModels (L := Language.empty) Q U φ :=
    mtQModels_interval_closure hmono σ hfv ((hφ X rfl).mpr hXdep)
      ⟨rfl, fun _ hs ↦ Or.inl hs⟩ fun _ hs ↦
        hs.elim (fun h ↦ Or.inl h) fun h ↦ Or.inr (by
          rw [Set.mem_singleton_iff.mp h]; change mapAssign sw.symm s₁ = s₀
          funext v; simp only [mapAssign_apply, sw, s₁, s₀, Option.map_some,
            Equiv.symm_swap, Equiv.swap_apply_right])
  have hEq := ((hφ U rfl).mp hUmt) s₀ (Or.inl rfl) s₁ (Or.inr rfl) (fun i ↦ Fin.elim0 i)
  simp [s₀, s₁, toTotal_apply] at hEq

/-- Refutation of the formula-level `D(Q) ≤ mt(Q)` claim (`quantifiers_by_teams_arxiv.tex`,
lines 945–948): the `D(Q)` formula `D(0)` characterizes `D(0)` over all quantifier families `Q`
and nonempty structures `M`, yet for every monotone increasing quantifier family `Q`, no `mt(Q)`
formula agrees with it even on `ULift.{v} Bool`. -/
theorem not_dq_le_mtQ_formulas (ι : Type uq) (arity : ι → ℕ) :
    ∃ ψ : DQFormula Language.empty arity (Fin 1),
      (∀ (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
        (M : Type v) [Language.empty.Structure M] [Nonempty M] (X : DomTeam (Fin 1) M),
          DQModels Q X ψ ↔ DepModels (L := Language.empty) X (.depAtom Fin.elim0 (.var 0))) ∧
      ∀ (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)),
        (∀ i : ι, (Q i).IsMonotoneIncreasing) →
          ¬ ∃ φ : MtQFormula Language.empty arity (Fin 1),
            ∀ X : DomTeam (Fin 1) (ULift.{v} Bool), X.dom = {0} →
              (@MtQModels _ _ _ _ (ULift.{v} Bool) emptyStructure _ _ Q X φ ↔
                @DQModels _ _ _ _ (ULift.{v} Bool) emptyStructure _ _ Q X ψ) := by
  let _ : Language.empty.Structure (ULift.{v} Bool) := emptyStructure
  refine ⟨.ofDepFormula (.depAtom Fin.elim0 (.var 0)),
    fun Q _ _ _ X ↦ dqModels_ofDepFormula_iff Q X _, fun Q hmono ↦ ?_⟩
  rintro ⟨φ, hφ⟩
  exact no_mtQFormula_dep_unary hmono
    ⟨φ, fun X hdom ↦ (hφ X hdom).trans (dqModels_ofDepFormula_iff Q X _)⟩

/-- `ESO(Q)` formula expressing the unary constancy atom `D(0)`. -/
def depUnaryESOQ (arity : ι → ℕ) : ESOQFormula Language.empty arity 1 where
  arities := []
  body :=
    let r0 : ESOQMatrix Language.empty arity [1] 2 :=
      esoQRelAtom (L := Language.empty) (arity := arity) (as := [1]) 0 rfl (fun _ ↦ 0)
    let r1 : ESOQMatrix Language.empty arity [1] 2 :=
      esoQRelAtom (L := Language.empty) (arity := arity) (as := [1]) 0 rfl (fun _ ↦ 1)
    let eq01 : ESOQMatrix Language.empty arity [1] 2 := .atom (.eq (.var 0) (.var 1))
    esoQAllN (.or (.neg (.and r0 r1)) eq01)

private lemma depUnaryESOQ_realize_iff (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [Language.empty.Structure M] [Nonempty M] (X : DomTeam (Fin 1) M) (hdom : X.dom = {0}) :
    (depUnaryESOQ arity).Realize Q M (X.relOf id) ↔
      DepModels (L := Language.empty) X (.depAtom Fin.elim0 (.var 0)) := by
  rw [ESOQFormula.realize_iff, depModels_depAtom_iff]
  simp only [depUnaryESOQ, realize_esoQAllN, ESOQMatrix.realize_or, ESOQMatrix.realize_neg,
    ESOQMatrix.realize_and, realize_esoQRelAtom, ESOQMatrix.realize_atom, Atom.realize_eq,
    Term.realize_var, esoConsRel_zero]
  constructor
  · rintro ⟨_, hbody⟩ s hs s' hs' _
    have ha := (hbody ![toTotal s 0, toTotal s' 0]).elim
      (fun h ↦ False.elim (h
        ⟨⟨s, hs, fun i ↦ by
          rw [Fin.eq_zero i]
          exact (some_toTotal_of_mem_dom (X.mem_dom s hs) (by simp [hdom])).symm⟩,
         ⟨s', hs', fun i ↦ by
          rw [Fin.eq_zero i]
          exact (some_toTotal_of_mem_dom (X.mem_dom s' hs') (by simp [hdom])).symm⟩⟩))
      id
    simpa using ha
  · intro hdep
    refine ⟨fun i ↦ Fin.elim0 (i.cast rfl), fun a ↦ ?_⟩
    by_cases hmem : (∃ s ∈ X, ∀ i : Fin 1, s 0 = some (a 0)) ∧
        (∃ s' ∈ X, ∀ i : Fin 1, s' 0 = some (a 1))
    · right
      rcases hmem with ⟨⟨s, hs, hsa⟩, ⟨s', hs', hs'a⟩⟩
      have h0 := toTotal_apply_eq_of_eq_some (hsa 0)
      have h1 := toTotal_apply_eq_of_eq_some (hs'a 0)
      rw [← h0, ← h1]
      exact hdep s hs s' hs' fun i ↦ Fin.elim0 i
    · left; simpa using hmem

/-- Refutation of the formula-level `ESO(Q) ≤ mt(Q)` claim (`quantifiers_by_teams_arxiv.tex`,
lines 945–948): the `ESO(Q)` formula `depUnaryESOQ` characterizes `D(0)` over all quantifier
families `Q` and nonempty structures `M`, yet for every monotone increasing quantifier family `Q`,
no `mt(Q)` formula agrees with it even on `ULift.{v} Bool`. -/
theorem not_esoQ_le_mtQ_formulas (ι : Type uq) (arity : ι → ℕ) :
    ∃ Θ : ESOQFormula Language.empty arity 1,
      (∀ (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
        (M : Type v) [Language.empty.Structure M] [Nonempty M] (X : DomTeam (Fin 1) M),
          X.dom = {0} →
            (Θ.Realize Q M (X.relOf id) ↔
              DepModels (L := Language.empty) X (.depAtom Fin.elim0 (.var 0)))) ∧
      ∀ (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)),
        (∀ i : ι, (Q i).IsMonotoneIncreasing) →
          ¬ ∃ φ : MtQFormula Language.empty arity (Fin 1),
            ∀ X : DomTeam (Fin 1) (ULift.{v} Bool), X.dom = {0} →
              (@MtQModels _ _ _ _ (ULift.{v} Bool) emptyStructure _ _ Q X φ ↔
                @ESOQFormula.Realize _ _ _ Q (ULift.{v} Bool) emptyStructure _ (X.relOf id) Θ) := by
  let _ : Language.empty.Structure (ULift.{v} Bool) := emptyStructure
  refine ⟨depUnaryESOQ arity, fun Q _ _ _ X hdom ↦ depUnaryESOQ_realize_iff Q X hdom,
    fun Q hmono ↦ ?_⟩
  rintro ⟨φ, hφ⟩
  exact no_mtQFormula_dep_unary hmono
    ⟨φ, fun X hdom ↦ (hφ X hdom).trans (depUnaryESOQ_realize_iff Q X hdom)⟩

private def HasIntervalClosureCounterexample (Q₀ : GeneralizedQuantifier.{0} 1) : Prop :=
  let _ : Language.empty.Structure Bool := emptyStructure
  ∃ (σ : Bool ≃[Language.empty] Bool) (X U : DomTeam (Fin 2) Bool)
    (φ : MtQFormula Language.empty (fun _ : Unit ↦ 1) (Fin 2)),
    φ.fv ⊆ X.dom ∧
    @MtQModels Language.empty Unit (fun _ ↦ 1) (Fin 2) Bool emptyStructure _ _
      (fun _ ↦ Q₀) X φ ∧
    X ⊆ U ∧ (∀ s ∈ U, s ∈ X ∨ s ∈ X.mapEquiv σ.toEquiv) ∧
    ¬ @MtQModels Language.empty Unit (fun _ ↦ 1) (Fin 2) Bool emptyStructure _ _
      (fun _ ↦ Q₀) U φ

private lemma nonmonotone_not_interval_closed_aux (Q₀ : GeneralizedQuantifier.{0} 1)
    (hsingle : Q₀.mem Bool {fun _ ↦ false}) (hnuniv : ¬ Q₀.mem Bool Set.univ) :
    HasIntervalClosureCounterexample Q₀ := by
  let _ : Language.empty.Structure Bool := emptyStructure
  let Q : ∀ _ : Unit, GeneralizedQuantifier.{0} 1 := fun _ ↦ Q₀
  let sw : Bool ≃ Bool := Equiv.swap false true
  let σ : Bool ≃[Language.empty] Bool := emptyLangEquiv' sw
  let mk0 (a : Bool) : Fin 2 → Option Bool := fun i ↦ if i = 0 then some a else none
  let mk01 (a b : Bool) : Fin 2 → Option Bool := fun i ↦ if i = 0 then some a else some b
  have hmk0 : ∀ a, HasDom (mk0 a) ({0} : Finset (Fin 2)) := fun a i ↦ by
    cases i using Fin.cases with
    | zero => simp [mk0]
    | succ j => rw [Fin.eq_zero j]; simp [mk0]
  have hmk01 : ∀ a b, HasDom (mk01 a b) ({0, 1} : Finset (Fin 2)) := fun a b i ↦ by
    cases i using Fin.cases with
    | zero => simp [mk01]
    | succ j => rw [Fin.eq_zero j]; simp [mk01]
  have hmk01_eq : ∀ a b c d, mk01 a b = mk01 c d ↔ a = c ∧ b = d := fun a b c d ↦ by
    constructor
    · intro h
      have h0 : some a = some c := congrFun h 0
      have h1 : some b = some d := congrFun h 1
      exact ⟨Option.some.inj h0, Option.some.inj h1⟩
    · rintro ⟨rfl, rfl⟩; rfl
  let X : DomTeam (Fin 2) Bool :=
    teamOfSet' (d := {0}) {mk0 false} fun s hs ↦ by
      rw [Set.mem_singleton_iff.mp hs]; exact hmk0 false
  let U : DomTeam (Fin 2) Bool :=
    teamOfSet' (d := {0}) {mk0 false, mk0 true} fun s hs ↦ by
      rcases hs with rfl | rfl <;> exact hmk0 _
  let eq01 : MtQFormula Language.empty (fun _ : Unit ↦ 1) (Fin 2) :=
    .lit (.pos (.eq (.var 0) (.var 1)))
  let neq01 : MtQFormula Language.empty (fun _ : Unit ↦ 1) (Fin 2) :=
    .lit (.neg (.eq (.var 0) (.var 1)))
  let top01 : MtQFormula Language.empty (fun _ : Unit ↦ 1) (Fin 2) :=
    .ofMtFormula (topFormula 0 [0, 1])
  let nonempty01 : MtQFormula Language.empty (fun _ : Unit ↦ 1) (Fin 2) :=
    .ex 0 (.ex 1 (.lit (.pos (.eq (.var 0) (.var 0)))))
  let ψ : MtQFormula Language.empty (fun _ : Unit ↦ 1) (Fin 2) :=
    .or eq01 (.extAnd (.and neq01 top01) nonempty01)
  let φ : MtQFormula Language.empty (fun _ : Unit ↦ 1) (Fin 2) := .gq () ![1] ψ
  have hfv : φ.fv ⊆ X.dom := fun v hv ↦ by
    have hv' : v = 0 ∨ v = 1 := by cases v using Fin.cases with
      | zero => exact Or.inl rfl | succ j => rw [Fin.eq_zero j]; exact Or.inr rfl
    rcases hv' with rfl | rfl
    · simp [X, teamOfSet']
    · exfalso
      have hnot : (1 : Fin 2) ∈ tupleFinset (![1] : Fin 1 → Fin 2) :=
        mem_tupleFinset_iff.mpr ⟨0, rfl⟩
      exact (Finset.mem_sdiff.mp hv).2 hnot
  have hcov : ∀ s ∈ U, s ∈ X ∨ s ∈ X.mapEquiv σ.toEquiv := fun s hs ↦ by
    rcases hs with rfl | rfl
    · exact Or.inl rfl
    · right; change mapAssign sw.symm (mk0 true) = mk0 false
      funext i; cases i using Fin.cases with
      | zero => simp only [mapAssign_apply, sw, mk0, ↓reduceIte, Option.map_some,
          Equiv.symm_swap, Equiv.swap_apply_right]
      | succ j => rw [Fin.eq_zero j]; simp only [mapAssign_apply, mk0]; rfl
  have hYmod : MtQModels Q (teamOfSet' (d := {0, 1})
      {mk01 false false, mk01 true false, mk01 true true} fun s hs ↦ by
        rcases hs with rfl | rfl | rfl <;> exact hmk01 _ _) ψ := by
    let Y := teamOfSet' (d := {0, 1})
      {mk01 false false, mk01 true false, mk01 true true} fun s hs ↦ by
        rcases hs with rfl | rfl | rfl <;> exact hmk01 _ _
    let Z₁ := teamOfSet' (d := {0, 1}) {mk01 false false, mk01 true true} fun s hs ↦ by
      rcases hs with rfl | rfl <;> exact hmk01 _ _
    let Z₂ := teamOfSet' (d := {0, 1}) {mk01 true false} fun s hs ↦ by
      rw [Set.mem_singleton_iff.mp hs]; exact hmk01 _ _
    refine ⟨Z₁, Z₂, ⟨rfl, rfl, fun s ↦ ?_⟩, ?_, ?_, ?_⟩
    · simp only [Z₁, Z₂, teamOfSet', mem_domTeam_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto
    · intro s hds
      have hds' : HasDom s ({0, 1} : Finset (Fin 2)) := hds
      have hs01 : s = mk01 (toTotal s 0) (toTotal s 1) := by
        funext i; cases i using Fin.cases with
        | zero => exact (some_toTotal_of_mem_dom hds' (by simp)).symm
        | succ j => rw [Fin.eq_zero j]; exact (some_toTotal_of_mem_dom hds' (by simp)).symm
      simp only [Z₁, teamOfSet', mem_domTeam_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Literal.realize_pos, Atom.realize_eq, Term.realize_var]
      constructor
      · rintro (rfl | rfl) <;> simp [mk01, toTotal_apply]
      · intro h
        by_cases h0 : toTotal s 0 = false
        · left; rw [hs01, h0, ← h, h0]
        · right; have h0t : toTotal s 0 = true := Bool.eq_true_of_not_eq_false h0
          rw [hs01, h0t, ← h, h0t]
    · let A := teamOfSet' (d := {0, 1}) {mk01 false true, mk01 true false} fun s hs ↦ by
        rcases hs with rfl | rfl <;> exact hmk01 _ _
      refine ⟨A, Z₂, ⟨rfl, rfl, fun s ↦ ?_⟩, ?_, ?_⟩
      · simp only [A, Z₂, teamOfSet', mem_domTeam_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        exact ⟨fun h ↦ ⟨Or.inr h, h⟩, And.right⟩
      · intro s hds
        have hds' : HasDom s ({0, 1} : Finset (Fin 2)) := hds
        have hs01 : s = mk01 (toTotal s 0) (toTotal s 1) := by
          funext i; cases i using Fin.cases with
          | zero => exact (some_toTotal_of_mem_dom hds' (by simp)).symm
          | succ j => rw [Fin.eq_zero j]; exact (some_toTotal_of_mem_dom hds' (by simp)).symm
        simp only [A, teamOfSet', mem_domTeam_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Literal.realize_neg, Atom.realize_eq, Term.realize_var]
        constructor
        · rintro (rfl | rfl) <;> simp [mk01, toTotal_apply]
        · intro h
          by_cases h0 : toTotal s 0 = false
          · left
            have h1 : toTotal s 1 = true := by
              cases hb : toTotal s 1
              · exact absurd (h0.trans hb.symm) h
              · rfl
            rw [hs01, h0, h1]
          · right; have h0t : toTotal s 0 = true := Bool.eq_true_of_not_eq_false h0
            have h1 : toTotal s 1 = false := by
              cases hb : toTotal s 1
              · rfl
              · exact absurd (h0t.trans hb.symm) h
            rw [hs01, h0t, h1]
      · rw [mtQModels_ofMtFormula_iff, mtModels_topFormula_iff]
        right
        have h1Z₂ : (1 : Fin 2) ∈ Z₂.dom := by simp [Z₂, teamOfSet']
        have h0Z₂' : (0 : Fin 2) ∈ (Z₂.teamEx 1).dom := by simp [Z₂, teamOfSet']
        have hd0' : (Z₂.dom.erase 1).erase 0 = ∅ := by dsimp [Z₂, teamOfSet']; decide
        have hd1' : Z₂.dom \ [0, 1].toFinset = ∅ := by dsimp [Z₂, teamOfSet']; decide
        have hd0 : (Z₂.teamExList [0, 1]).dom = ∅ := by
          rw [DomTeam.teamExList_dom_eq, hd1']
        refine DomTeam.ext (by rw [hd0, DomTeam.full_dom, hd1']) fun s ↦ ?_
        rw [DomTeam.teamExList_cons, DomTeam.teamExList_cons, DomTeam.teamExList_nil,
          DomTeam.mem_teamEx_iff_of_mem h0Z₂']
        simp_rw [DomTeam.mem_teamEx_iff_of_mem h1Z₂]
        rw [DomTeam.mem_full_iff, DomTeam.teamEx_dom, hd0', hd1',
          show Z₂.dom.erase 1 = ({0} : Finset (Fin 2)) from by dsimp [Z₂, teamOfSet']; decide]
        constructor
        · rintro ⟨hds, _⟩; exact hds
        · intro hds
          refine ⟨hds, true, ?_, false, ?_⟩
          · intro v; cases v using Fin.cases with
            | zero => simp
            | succ j =>
              rw [Fin.eq_zero j]
              have h1none := Option.not_isSome_iff_eq_none.mp (mt (hds 1).mp (by simp))
              simp [h1none]
          · have hseq : Function.update (Function.update s 0 (some true)) 1 (some false) =
                mk01 true false := by
              funext i; cases i using Fin.cases with
              | zero => simp [mk01]
              | succ j => rw [Fin.eq_zero j]; simp [mk01]
            rw [hseq]; rfl
    · let W₁ := teamOfSet' (d := {0, 1}) {mk01 false false, mk01 true false} fun s hs ↦ by
        rcases hs with rfl | rfl <;> exact hmk01 _ _
      let W₂ : DomTeam (Fin 2) Bool := DomTeam.full {0, 1}
      have h0Z₂ : (0 : Fin 2) ∈ Z₂.dom := by simp [Z₂, teamOfSet']
      have h0W₁ : (0 : Fin 2) ∈ W₁.dom := by simp [W₁, teamOfSet']
      have h1W₁ : (1 : Fin 2) ∈ W₁.dom := by simp [W₁, teamOfSet']
      have h1W₂ : (1 : Fin 2) ∈ W₂.dom := by simp [W₂]
      refine ⟨W₁, h0W₁, DomTeam.ext (by simp [W₁, Z₂, teamOfSet']) fun s ↦ ?_,
        ⟨W₂, h1W₂, DomTeam.ext (by simp [W₁, W₂, teamOfSet']) fun s ↦ ?_,
          fun s hds ↦ ⟨fun _ ↦ rfl, fun _ ↦ hds⟩⟩⟩
      · rw [DomTeam.mem_teamEx_iff_of_mem h0W₁, DomTeam.mem_teamEx_iff_of_mem h0Z₂]
        constructor
        · rintro ⟨hds, a, heq⟩
          refine ⟨hds, true, ?_⟩
          have h1 : Function.update s 0 (some a) 1 = some false := by
            rcases heq with heq | heq <;> rw [heq] <;> rfl
          rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h1
          funext i; cases i using Fin.cases with
          | zero => simp [mk01]
          | succ j => rw [Fin.eq_zero j]; simp [mk01, h1]
        · rintro ⟨hds, a, ha⟩
          refine ⟨hds, false, Or.inl ?_⟩
          have h1 : Function.update s 0 (some a) 1 = some false := by rw [ha]; rfl
          rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h1
          funext i; cases i using Fin.cases with
          | zero => simp [mk01]
          | succ j => rw [Fin.eq_zero j]; simp [mk01, h1]
      · rw [DomTeam.mem_teamEx_iff_of_mem h1W₂, DomTeam.mem_teamEx_iff_of_mem h1W₁]
        constructor
        · rintro ⟨hds, _⟩
          have hs0 : s 0 = some false ∨ s 0 = some true := by
            have h0m : (0 : Fin 2) ∈ W₁.dom.erase 1 := by simp [W₁, teamOfSet']
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((hds 0).mpr (by simp [W₂]))
            cases b <;> simp [hb]
          refine ⟨hds, false, ?_⟩
          rcases hs0 with hs0 | hs0
          · left; funext i; cases i using Fin.cases with
            | zero => simp [mk01, hs0] | succ j => rw [Fin.eq_zero j]; simp [mk01]
          · right; funext i; cases i using Fin.cases with
            | zero => simp [mk01, hs0] | succ j => rw [Fin.eq_zero j]; simp [mk01]
        · rintro ⟨hds, b, hb⟩
          have hs0 : (s 0).isSome := by
            have h0m : (0 : Fin 2) ∈ W₁.dom.erase 1 := by simp [W₁, teamOfSet']
            exact (hds 0).mpr h0m
          refine ⟨hds, b, fun i ↦ ?_⟩
          cases i using Fin.cases with
          | zero => simpa [W₂] using hs0
          | succ j => rw [Fin.eq_zero j]; simp
  have hXmod : MtQModels Q X φ := by
    let Y := teamOfSet' (d := {0, 1})
      {mk01 false false, mk01 true false, mk01 true true} fun s hs ↦ by
        rcases hs with rfl | rfl | rfl <;> exact hmk01 _ _
    have hxsY : ∀ j : Fin 1, (![1] : Fin 1 → Fin 2) j ∈ Y.dom := fun j ↦ by
      rw [Fin.eq_zero j]; simp [Y, teamOfSet']
    have hinj : Function.Injective (![1] : Fin 1 → Fin 2) := fun i j _ ↦ Subsingleton.elim i j
    refine ⟨Y, hxsY, ?_, hYmod⟩
    refine DomTeam.ext (by simp [Y, X, teamOfSet', tupleList_one]) fun s ↦ ?_
    rw [DomTeam.mem_teamGQ_iff, tupleList_one, DomTeam.teamExList_cons, DomTeam.teamExList_nil,
      DomTeam.teamEx_of_notMem (by simp [X, teamOfSet'] : (1 : Fin 2) ∉ X.dom)]
    have hsd : Y.dom \ tupleFinset ![1] = ({0} : Finset (Fin 2)) := by
      ext v; cases v using Fin.cases with
      | zero => simp [Y, teamOfSet']
      | succ j => rw [Fin.eq_zero j]; simp [Y, teamOfSet']
    constructor
    · rintro ⟨hds, hQ⟩
      have hds0 : HasDom s ({0} : Finset (Fin 2)) := hsd ▸ hds
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((hds0 0).mpr (by simp))
      have hs_eq : s = mk0 a := funext fun i ↦ by
        cases i using Fin.cases with
        | zero => simp [mk0, ha]
        | succ j =>
          rw [Fin.eq_zero j]
          exact Option.not_isSome_iff_eq_none.mp (mt (hds0 1).mp (by simp))
      subst hs_eq
      cases a
      · exact rfl
      · exfalso; apply hnuniv
        have hfib : Y.fiberTuple ![1] (mk0 true) = Set.univ := by
          ext g; simp only [Set.mem_univ, iff_true,
            DomTeam.mem_fiberTuple_iff_of_inj hinj hxsY hds, updateTupleOpt_one]
          have hupd : Function.update (mk0 true) 1 (some (g 0)) = mk01 true (g 0) := by
            funext i; cases i using Fin.cases with
            | zero => simp [mk0, mk01]
            | succ j => rw [Fin.eq_zero j]; simp [mk01]
          rw [hupd]; cases hg : g 0
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        rwa [hfib] at hQ
    · intro hsX; rw [Set.mem_singleton_iff.mp hsX]
      have hds : HasDom (mk0 false) (Y.dom \ tupleFinset ![1]) := hsd.symm ▸ hmk0 false
      refine ⟨hds, ?_⟩
      have hfib : Y.fiberTuple ![1] (mk0 false) = {fun _ ↦ false} := by
        ext g; rw [DomTeam.mem_fiberTuple_iff_of_inj hinj hxsY hds, updateTupleOpt_one,
          Set.mem_singleton_iff]
        have hupd : Function.update (mk0 false) 1 (some (g 0)) = mk01 false (g 0) := by
          funext i; cases i using Fin.cases with
          | zero => simp [mk0, mk01]
          | succ j => rw [Fin.eq_zero j]; simp [mk01]
        rw [hupd]
        simp only [Y, teamOfSet', mem_domTeam_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          hmk01_eq]
        constructor
        · rintro (⟨_, hb⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · funext i; rw [Fin.eq_zero i]; exact hb
          · cases h
          · cases h
        · intro hg; left; exact ⟨trivial, congrFun hg 0⟩
      rwa [hfib]
  refine ⟨σ, X, U, φ, hfv, hXmod, ⟨rfl, fun _ hs ↦ Or.inl hs⟩, hcov, ?_⟩
  rintro ⟨Y', hxsY', hY'eq, Z₁, Z₂, ⟨hZ₁d, hZ₂d, hYZ⟩, hZ₁, ⟨hZ₂1, hZ₂ne⟩⟩
  have hY'dom : Y'.dom = {0, 1} := by
    have h1 := congrArg DomTeam.dom hY'eq
    rw [DomTeam.teamGQ_dom, DomTeam.teamExList_dom_eq, tupleList_toFinset, tupleFinset_one] at h1
    have hUdom : U.dom = {0} := rfl
    rw [hUdom] at h1
    have h2 : Y'.dom \ {1} = {0} := by
      rw [h1]; ext v; cases v using Fin.cases <;> simp
    ext v; cases v using Fin.cases with
    | zero =>
      have : (0 : Fin 2) ∈ Y'.dom \ {1} := h2.symm ▸ by simp
      simpa using (Finset.mem_sdiff.mp this).1
    | succ j => rw [Fin.eq_zero j]; simpa using hxsY' 0
  have hff : mk01 false false ∈ Y' := by
    have h1 : mk01 false false ∈ Z₁ := (hZ₁ _ (hZ₁d.trans hY'dom ▸ hmk01 false false)).mpr rfl
    exact (hYZ _).mpr (Or.inl h1)
  have htt : mk01 true true ∈ Y' := by
    have h1 : mk01 true true ∈ Z₁ := (hZ₁ _ (hZ₁d.trans hY'dom ▸ hmk01 true true)).mpr rfl
    exact (hYZ _).mpr (Or.inl h1)
  have hZ₂sub : ∀ s ∈ Z₂, s = mk01 false true ∨ s = mk01 true false := fun s hs ↦ by
    rcases hZ₂1 with ⟨A, B, ⟨hAd, _, hAB⟩, hA, _⟩
    have hds : HasDom s ({0, 1} : Finset (Fin 2)) := by
      have hs' : s ∈ Z₂ := hs
      exact hY'dom ▸ hZ₂d ▸ Z₂.mem_dom s hs'
    have hsA : s ∈ A := ((hAB s).mp hs).1
    have hneq : toTotal s 0 ≠ toTotal s 1 := by
      have hdsA : HasDom s A.dom := hAd.symm ▸ hZ₂d.symm ▸ hY'dom.symm ▸ hds
      exact (hA s hdsA).mp hsA
    have hs01 : s = mk01 (toTotal s 0) (toTotal s 1) := by
      funext i; cases i using Fin.cases with
      | zero => exact (some_toTotal_of_mem_dom hds (by simp)).symm
      | succ j => rw [Fin.eq_zero j]; exact (some_toTotal_of_mem_dom hds (by simp)).symm
    cases hb0 : toTotal s 0 <;> cases hb1 : toTotal s 1
    · exfalso; exact hneq (hb0.trans hb1.symm)
    · left; rw [hb0, hb1] at hs01; exact hs01
    · right; rw [hb0, hb1] at hs01; exact hs01
    · exfalso; exact hneq (hb0.trans hb1.symm)
  have hZ₂_nonempty : ∃ s, s ∈ Z₂ := by
    rcases hZ₂ne with ⟨W₁, h0W₁, hW₁eq, W₂, h1W₂, hW₂eq, hW₂⟩
    have hneW₂ : W₂.carrier.Nonempty := by
      let u : Fin 2 → Option Bool := fun i ↦ if i ∈ W₂.dom then some false else none
      have hdu : HasDom u W₂.dom := fun i ↦ by by_cases hi : i ∈ W₂.dom <;> simp [u, hi]
      exact ⟨u, (hW₂ u hdu).mpr rfl⟩
    obtain ⟨u, hu⟩ := hneW₂
    have hu1m : restrictAssign u (W₂.dom.erase 1) ∈ W₁.teamEx 1 := by
      have hdu : HasDom (restrictAssign u (W₂.dom.erase 1)) (W₂.dom.erase 1) := by
        simpa [Finset.inter_eq_right.mpr (Finset.erase_subset _ _)] using
          hasDom_restrictAssign (W₂.mem_dom u hu) (W₂.dom.erase 1)
      obtain ⟨a, ha⟩ := update_erase_restore (W₂.mem_dom u hu) h1W₂
      rw [← hW₂eq]
      exact (DomTeam.mem_teamEx_iff_of_mem h1W₂).mpr ⟨hdu, a, ha.symm ▸ hu⟩
    have h1W₁ : (1 : Fin 2) ∈ W₁.dom := by
      have hd1 : W₁.dom.erase 0 = Z₂.dom.erase 0 := by simpa using congrArg DomTeam.dom hW₁eq
      have hW₁dom : W₁.dom = {0, 1} := by
        have hZ₂dom : Z₂.dom = {0, 1} := hZ₂d.trans hY'dom
        rw [hZ₂dom] at hd1
        ext v; cases v using Fin.cases with
        | zero => simp [h0W₁]
        | succ j => rw [Fin.eq_zero j]; simpa using congrArg ((1 : Fin 2) ∈ ·) hd1
      simp [hW₁dom]
    have hW₁ne : W₁.carrier.Nonempty := by
      rcases (DomTeam.mem_teamEx_iff_of_mem h1W₁).mp hu1m with ⟨_, a, ha⟩; exact ⟨_, ha⟩
    obtain ⟨w, hw⟩ := hW₁ne
    have hw0m : restrictAssign w (W₁.dom.erase 0) ∈ Z₂.teamEx 0 := by
      have hdw : HasDom (restrictAssign w (W₁.dom.erase 0)) (W₁.dom.erase 0) := by
        simpa [Finset.inter_eq_right.mpr (Finset.erase_subset _ _)] using
          hasDom_restrictAssign (W₁.mem_dom w hw) (W₁.dom.erase 0)
      obtain ⟨a, ha⟩ := update_erase_restore (W₁.mem_dom w hw) h0W₁
      rw [← hW₁eq]
      exact (DomTeam.mem_teamEx_iff_of_mem h0W₁).mpr ⟨hdw, a, ha.symm ▸ hw⟩
    have h0Z₂ : (0 : Fin 2) ∈ Z₂.dom := hZ₂d.trans hY'dom ▸ by simp
    rcases (DomTeam.mem_teamEx_iff_of_mem h0Z₂).mp hw0m with ⟨_, a, ha⟩
    exact ⟨_, ha⟩
  obtain ⟨s, hsZ₂⟩ := hZ₂_nonempty
  have hsY' : s ∈ Y' := (hYZ s).mpr (Or.inr hsZ₂)
  have hinj : Function.Injective (![1] : Fin 1 → Fin 2) := fun i j _ ↦ Subsingleton.elim i j
  rcases hZ₂sub s hsZ₂ with rfl | rfl
  · have hmem : mk0 false ∈ Y'.teamGQ Q₀ ![1] := by
      rw [hY'eq, tupleList_one, DomTeam.teamExList_cons, DomTeam.teamExList_nil,
        DomTeam.teamEx_of_notMem (by simp [U, teamOfSet'] : (1 : Fin 2) ∉ U.dom)]
      exact Or.inl rfl
    rw [DomTeam.mem_teamGQ_iff] at hmem
    have hfib : Y'.fiberTuple ![1] (mk0 false) = Set.univ := by
      ext g; simp only [Set.mem_univ, iff_true,
        DomTeam.mem_fiberTuple_iff_of_inj hinj hxsY' hmem.1, updateTupleOpt_one]
      have hupd : Function.update (mk0 false) 1 (some (g 0)) = mk01 false (g 0) := by
        funext i; cases i using Fin.cases with
        | zero => simp [mk0, mk01]
        | succ j => rw [Fin.eq_zero j]; simp [mk01]
      rw [hupd]; cases hg : g 0 <;> assumption
    exact hnuniv (hfib ▸ hmem.2)
  · have hmem : mk0 true ∈ Y'.teamGQ Q₀ ![1] := by
      rw [hY'eq, tupleList_one, DomTeam.teamExList_cons, DomTeam.teamExList_nil,
        DomTeam.teamEx_of_notMem (by simp [U, teamOfSet'] : (1 : Fin 2) ∉ U.dom)]
      exact Or.inr rfl
    rw [DomTeam.mem_teamGQ_iff] at hmem
    have hfib : Y'.fiberTuple ![1] (mk0 true) = Set.univ := by
      ext g; simp only [Set.mem_univ, iff_true,
        DomTeam.mem_fiberTuple_iff_of_inj hinj hxsY' hmem.1, updateTupleOpt_one]
      have hupd : Function.update (mk0 true) 1 (some (g 0)) = mk01 true (g 0) := by
        funext i; cases i using Fin.cases with
        | zero => simp [mk0, mk01]
        | succ j => rw [Fin.eq_zero j]; simp [mk01]
      rw [hupd]; cases hg : g 0 <;> assumption
    exact hnuniv (hfib ▸ hmem.2)

/-- The non-monotone at-most-one quantifier `∃≤1` (`GQ.atMostOne`) does not satisfy the interval
closure property for `mt(Q)` on `Bool`. -/
theorem atMostOne_not_interval_closed :
    let _ : Language.empty.Structure Bool := emptyStructure
    ∃ (σ : Bool ≃[Language.empty] Bool) (X U : DomTeam (Fin 2) Bool)
      (φ : MtQFormula Language.empty (fun _ : Unit ↦ 1) (Fin 2)),
      φ.fv ⊆ X.dom ∧
      @MtQModels Language.empty Unit (fun _ ↦ 1) (Fin 2) Bool emptyStructure _ _
        (fun _ ↦ GQ.atMostOne) X φ ∧
      X ⊆ U ∧ (∀ s ∈ U, s ∈ X ∨ s ∈ X.mapEquiv σ.toEquiv) ∧
      ¬ @MtQModels Language.empty Unit (fun _ ↦ 1) (Fin 2) Bool emptyStructure _ _
        (fun _ ↦ GQ.atMostOne) U φ :=
  nonmonotone_not_interval_closed_aux GQ.atMostOne Set.subsingleton_singleton fun h ↦ by
    have heq := h (x := fun _ ↦ false) trivial (y := fun _ ↦ true) trivial
    exact Bool.false_ne_true (congrFun heq 0)

/-- The non-monotone unique-existence quantifier `∃!` (`GQ.existsUnique`) does not satisfy the
interval closure property for `mt(Q)` on `Bool`. -/
theorem existsUnique_not_interval_closed :
    let _ : Language.empty.Structure Bool := emptyStructure
    ∃ (σ : Bool ≃[Language.empty] Bool) (X U : DomTeam (Fin 2) Bool)
      (φ : MtQFormula Language.empty (fun _ : Unit ↦ 1) (Fin 2)),
      φ.fv ⊆ X.dom ∧
      @MtQModels Language.empty Unit (fun _ ↦ 1) (Fin 2) Bool emptyStructure _ _
        (fun _ ↦ GQ.existsUnique) X φ ∧
      X ⊆ U ∧ (∀ s ∈ U, s ∈ X ∨ s ∈ X.mapEquiv σ.toEquiv) ∧
      ¬ @MtQModels Language.empty Unit (fun _ ↦ 1) (Fin 2) Bool emptyStructure _ _
        (fun _ ↦ GQ.existsUnique) U φ :=
  nonmonotone_not_interval_closed_aux GQ.existsUnique
    ⟨fun _ ↦ false, rfl, fun _ h ↦ h⟩ fun ⟨g, _, hu⟩ ↦ by
      have h0 := hu (fun _ ↦ false) trivial
      have h1 := hu (fun _ ↦ true) trivial
      exact Bool.false_ne_true (congrFun (h0.trans h1.symm) 0)

end SeparationAndCounterexamples

end

end Papers.arxiv_2404_17295
