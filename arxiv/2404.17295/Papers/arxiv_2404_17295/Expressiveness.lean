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

/-!
# Expressiveness of `mt`-Logic: Automorphism Closure, Impossibility Results, and `depTrans`

Formalization of Section 2.2 expressiveness results for maximal team logic (`mt`-logic)
from Engström's *"Generalized quantifiers using team semantics"*
(`quantifiers_by_teams_arxiv.tex`):

1. Automorphism invariance (`mtModels_mapEquiv`) and the interval closure theorem
   (`mtModels_interval_closure`) for `mt`-logic satisfaction.
2. Impossibility theorems refuting the paper's Section 2.2 expressibility claims for
   dependence atoms (`no_mtFormula_dep_unary`, `no_mtFormula_dep_binary`), conditional
   independence (`no_mtFormula_condIndep`), and the open-formula half of `ESO ≤ mt`
   (`not_eso_le_mt_formulas`, lines 678–737, 819–821).
3. The translation `depTrans` (`f(w̄, φ)`, Definition lines 767–778, correcting the
   typographical duplicates on lines 772–773) and its repaired soundness-and-completeness
   proposition on the first-order fragment (`depModels_iff_mtModels_depTrans_of_isFirstOrder`,
   lines 784–788).

## Source correspondence

- `quantifiers_by_teams_arxiv.tex` Section 2.2 (lines 666–822): independence/dependence
  impossibility results, Definition `f(w̄, φ)`, repaired Proposition for first-order
  formulas, and refutation of the formula-level `ESO ≤ mt` claim.
-/

namespace Papers.arxiv_2404_17295

open FirstOrder FirstOrder.Language

universe u w u' v

public section

variable {L : Language.{u, w}} {V : Type u'} {M : Type v}

/-! ## Section 1: Automorphism Invariance & Interval Closure Theorem for `MtModels` -/

section AutomorphismAndIntervalClosure

/-- Pushforward of a partial assignment `s : V → Option M` along a bijection `σ : M ≃ M`. -/
@[expose] def mapAssign (σ : M ≃ M) (s : V → Option M) : V → Option M := Option.map σ ∘ s

@[simp] lemma mapAssign_apply (σ : M ≃ M) (s : V → Option M) (v : V) :
    mapAssign σ s v = (s v).map σ := rfl

lemma hasDom_mapAssign (σ : M ≃ M) {s : V → Option M} {d : Finset V} :
    HasDom (mapAssign σ s) d ↔ HasDom s d := by simp [hasDom_iff, mapAssign]

@[simp] lemma mapAssign_symm_self (σ : M ≃ M) (s : V → Option M) :
    mapAssign σ.symm (mapAssign σ s) = s := by funext v; cases h : s v <;> simp [mapAssign, h]

@[simp] lemma mapAssign_self_symm (σ : M ≃ M) (s : V → Option M) :
    mapAssign σ (mapAssign σ.symm s) = s := by funext v; cases h : s v <;> simp [mapAssign, h]

lemma mapAssign_update [DecidableEq V] (σ : M ≃ M) (s : V → Option M) (x : V) (a : M) :
    mapAssign σ (Function.update s x (some a)) =
      Function.update (mapAssign σ s) x (some (σ a)) := by
  funext v; by_cases hv : v = x <;> simp [hv]

/-- Pushforward of a domain-tracked team `X` along a bijection `σ : M ≃ M`. -/
@[expose] def DomTeam.mapEquiv (σ : M ≃ M) (X : DomTeam V M) : DomTeam V M where
  dom := X.dom
  carrier := { t | mapAssign σ.symm t ∈ X.carrier }
  mem_dom _ ht := (hasDom_mapAssign σ.symm).mp (X.mem_dom _ ht)

@[simp] lemma DomTeam.mapEquiv_dom (σ : M ≃ M) (X : DomTeam V M) :
    (X.mapEquiv σ).dom = X.dom := rfl

@[simp] lemma DomTeam.mem_mapEquiv_iff (σ : M ≃ M) (X : DomTeam V M) (t : V → Option M) :
    t ∈ X.mapEquiv σ ↔ mapAssign σ.symm t ∈ X := Iff.rfl

@[simp] lemma DomTeam.mapEquiv_symm (σ : M ≃ M) (X : DomTeam V M) :
    (X.mapEquiv σ).mapEquiv σ.symm = X :=
  DomTeam.ext rfl fun s ↦ by simp [DomTeam.mem_mapEquiv_iff]

lemma DomTeam.isInter_mapEquiv (σ : M ≃ M) {X Y Z : DomTeam V M} (h : X.IsInter Y Z) :
    (X.mapEquiv σ).IsInter (Y.mapEquiv σ) (Z.mapEquiv σ) :=
  ⟨h.1, h.2.1, fun s ↦ h.2.2 (mapAssign σ.symm s)⟩

lemma DomTeam.isUnion_mapEquiv (σ : M ≃ M) {X Y Z : DomTeam V M} (h : X.IsUnion Y Z) :
    (X.mapEquiv σ).IsUnion (Y.mapEquiv σ) (Z.mapEquiv σ) :=
  ⟨h.1, h.2.1, fun s ↦ h.2.2 (mapAssign σ.symm s)⟩

lemma DomTeam.mapEquiv_teamEx [DecidableEq V] (σ : M ≃ M) (x : V) (X : DomTeam V M) :
    (X.mapEquiv σ).teamEx x = (X.teamEx x).mapEquiv σ := by
  by_cases hx : x ∈ X.dom
  · refine DomTeam.ext (by simp) fun s ↦ ?_
    rw [DomTeam.mem_teamEx_iff_of_mem (X := X.mapEquiv σ) hx, DomTeam.mem_mapEquiv_iff,
      DomTeam.mem_teamEx_iff_of_mem hx]
    exact and_congr (hasDom_mapAssign σ.symm).symm
      ⟨fun ⟨a, ha⟩ ↦ ⟨σ.symm a, by simpa [DomTeam.mem_mapEquiv_iff, mapAssign_update] using ha⟩,
       fun ⟨a, ha⟩ ↦ ⟨σ a, by simpa [DomTeam.mem_mapEquiv_iff, mapAssign_update] using ha⟩⟩
  · rw [DomTeam.teamEx_of_notMem (X := X.mapEquiv σ) hx, DomTeam.teamEx_of_notMem hx]

lemma DomTeam.mapEquiv_teamAll [DecidableEq V] (σ : M ≃ M) (x : V) (X : DomTeam V M) :
    (X.mapEquiv σ).teamAll x = (X.teamAll x).mapEquiv σ := by
  by_cases hx : x ∈ X.dom
  · refine DomTeam.ext (by simp) fun s ↦ ?_
    rw [DomTeam.mem_teamAll_iff_of_mem (X := X.mapEquiv σ) hx, DomTeam.mem_mapEquiv_iff,
      DomTeam.mem_teamAll_iff_of_mem hx]
    exact and_congr (hasDom_mapAssign σ.symm).symm
      ⟨fun ha a ↦ by simpa [DomTeam.mem_mapEquiv_iff, mapAssign_update] using ha (σ a),
       fun ha a ↦ by simpa [DomTeam.mem_mapEquiv_iff, mapAssign_update] using ha (σ.symm a)⟩
  · rw [DomTeam.teamAll_of_notMem (X := X.mapEquiv σ) hx, DomTeam.teamAll_of_notMem hx]

private lemma fv_subset_insert_of_erase [DecidableEq V] {A B : Finset V} {x : V}
    (h : A.erase x ⊆ B) : A ⊆ insert x B := fun v hv ↦ by
  by_cases hvx : v = x
  · subst hvx; exact Finset.mem_insert_self v B
  · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨hvx, hv⟩))

private lemma dom_eq_insert_of_erase_eq [DecidableEq V] {d₁ d₂ : Finset V} {x : V}
    (hx : x ∈ d₁) (heq : d₁.erase x = d₂.erase x) : d₁ = insert x d₂ := by
  ext v; by_cases hv : v = x
  · subst hv; simp [hx]
  · simpa [hv] using Finset.ext_iff.mp heq v

private lemma literal_realize_comp_equiv [L.Structure M] (σ : M ≃[L] M) (s : V → M)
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

private lemma toTotal_mapAssign_eq [Nonempty M] (σ : M ≃ M) {s : V → Option M} {d : Finset V}
    (hs : HasDom s d) {v : V} (hv : v ∈ d) : toTotal (mapAssign σ s) v = σ (toTotal s v) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((hs v).mpr hv)
  simp [toTotal_apply, mapAssign, ha]

private lemma mtModels_mapEquiv_mp [L.Structure M] [Nonempty M] [DecidableEq V]
    (σ : M ≃[L] M) {X : DomTeam V M} {φ : MtFormula L V} (hfv : φ.fv ⊆ X.dom)
    (hmod : MtModels X φ) : MtModels (X.mapEquiv σ.toEquiv) φ := by
  induction φ generalizing X with
  | lit ℓ =>
    intro t hdt
    have hds : HasDom (mapAssign σ.toEquiv.symm t) X.dom := (hasDom_mapAssign _).mpr hdt
    rw [DomTeam.mem_mapEquiv_iff, hmod _ hds]
    exact (Literal.realize_congr fun v hv ↦
      toTotal_mapAssign_eq σ.toEquiv.symm hdt (hfv hv)).trans
        (literal_realize_comp_equiv σ.symm (toTotal t) ℓ)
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
    have hYdom := dom_eq_insert_of_erase_eq hxY (by simpa using congrArg DomTeam.dom hYex)
    exact ⟨Y.mapEquiv σ.toEquiv, hxY,
      by rw [DomTeam.mapEquiv_teamEx, hYex, ← DomTeam.mapEquiv_teamEx],
      ih (hYdom ▸ fv_subset_insert_of_erase hfv) hY⟩
  | all x _ ih =>
    rcases hmod with ⟨Y, hxY, hYall, hY⟩
    have hYdom := dom_eq_insert_of_erase_eq hxY (by simpa using congrArg DomTeam.dom hYall)
    exact ⟨Y.mapEquiv σ.toEquiv, hxY,
      by rw [DomTeam.mapEquiv_teamAll, hYall, ← DomTeam.mapEquiv_teamEx],
      ih (hYdom ▸ fv_subset_insert_of_erase hfv) hY⟩

/-- Automorphism invariance of `mt`-logic satisfaction: for any `L`-automorphism `σ : M ≃[L] M`
and any formula `φ` with `fv(φ) ⊆ dom(X)`, `X ⊨_mt φ ↔ σ(X) ⊨_mt φ`. -/
theorem mtModels_mapEquiv [L.Structure M] [Nonempty M] [DecidableEq V]
    (σ : M ≃[L] M) {X : DomTeam V M} {φ : MtFormula L V} (hfv : φ.fv ⊆ X.dom) :
    MtModels X φ ↔ MtModels (X.mapEquiv σ.toEquiv) φ :=
  ⟨mtModels_mapEquiv_mp σ hfv, fun h ↦ by
    simpa [show σ.symm.toEquiv = σ.toEquiv.symm from rfl] using
      mtModels_mapEquiv_mp σ.symm (X := X.mapEquiv σ.toEquiv) hfv h⟩

private lemma restrictAssign_of_hasDom [DecidableEq V] {s : V → Option M} {d : Finset V}
    (hs : HasDom s d) : restrictAssign s d = s := by
  funext v; by_cases hv : v ∈ d
  · simp [restrictAssign_apply, hv]
  · simp [restrictAssign_apply, hv, Option.not_isSome_iff_eq_none.mp (mt (hs v).mp hv)]

private lemma mem_teamEx_or_mapEquiv [DecidableEq V] {σ : M ≃ M} {X U : DomTeam V M}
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

private lemma interval_closure_quant_step [DecidableEq V] (isAll : Bool) (σ : M ≃ M)
    {X U Y : DomTeam V M} {x : V} (hxY : x ∈ Y.dom) (hsub : X ⊆ U)
    (hcov : ∀ s ∈ U, s ∈ X ∨ s ∈ X.mapEquiv σ)
    (hYop : (if isAll then Y.teamAll x else Y.teamEx x) = X.teamEx x) :
    ∃ Y' : DomTeam V M, x ∈ Y'.dom ∧
      (if isAll then Y'.teamAll x else Y'.teamEx x) = U.teamEx x ∧
      Y ⊆ Y' ∧ (∀ t ∈ Y', t ∈ Y ∨ t ∈ Y.mapEquiv σ) := by
  have hYdom : Y.dom = insert x X.dom := dom_eq_insert_of_erase_eq hxY (by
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
      · rwa [restrictAssign_update_erase, restrictAssign_of_hasDom hds] at haU
    · have hds : HasDom s (Y.dom.erase x) := by
        simpa [hYdom, hsub.1] using (U.teamEx x).mem_dom s hsU
      rcases mem_teamEx_or_mapEquiv hsub.1 hcov x hsU with hsX | hsσ
      · obtain ⟨_, a, ha⟩ := (DomTeam.mem_teamEx_iff_of_mem hxY).mp (hYop ▸ hsX)
        exact ⟨hds, a, Or.inl ha⟩
      · rw [DomTeam.mapEquiv_teamEx, ← hYop, ← DomTeam.mapEquiv_teamEx] at hsσ
        obtain ⟨_, a, ha⟩ := (DomTeam.mem_teamEx_iff_of_mem (X := Y.mapEquiv σ) hxY).mp hsσ
        exact ⟨hds, a, Or.inr ⟨ha, by
          rwa [restrictAssign_update_erase, restrictAssign_of_hasDom hds]⟩⟩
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
        · rwa [restrictAssign_update_erase, restrictAssign_of_hasDom hds] at haU
    · have hds : HasDom s (Y.dom.erase x) := by
        simpa [hYdom, hsub.1] using (U.teamEx x).mem_dom s hsU
      rcases mem_teamEx_or_mapEquiv hsub.1 hcov x hsU with hsX | hsσ
      · obtain ⟨_, ha⟩ := (DomTeam.mem_teamAll_iff_of_mem hxY).mp (hYop ▸ hsX)
        exact ⟨hds, fun a ↦ Or.inl (ha a)⟩
      · rw [DomTeam.mapEquiv_teamEx, ← hYop, ← DomTeam.mapEquiv_teamAll] at hsσ
        obtain ⟨_, ha⟩ := (DomTeam.mem_teamAll_iff_of_mem (X := Y.mapEquiv σ) hxY).mp hsσ
        exact ⟨hds, fun a ↦ Or.inr ⟨ha a, by
          rwa [restrictAssign_update_erase, restrictAssign_of_hasDom hds]⟩⟩

/-- Interval Closure Theorem for `mt`-logic: if `σ : M ≃[L] M` is an `L`-automorphism,
`fv(φ) ⊆ dom(X)`, `X ⊨_mt φ`, and `X ⊆ U ⊆ X ∪ σ(X)`, then `U ⊨_mt φ`. -/
theorem mtModels_interval_closure [L.Structure M] [Nonempty M] [DecidableEq V]
    (σ : M ≃[L] M) {X U : DomTeam V M} {φ : MtFormula L V}
    (hfv : φ.fv ⊆ X.dom) (hX : MtModels X φ) (hsub : X ⊆ U)
    (hcov : ∀ s ∈ U, s ∈ X ∨ s ∈ X.mapEquiv σ.toEquiv) : MtModels U φ := by
  induction φ generalizing X U with
  | lit _ =>
    have hσ := (mtModels_mapEquiv σ hfv).mp hX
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
    have hYdom := dom_eq_insert_of_erase_eq hxY (by simpa using congrArg DomTeam.dom hYex)
    obtain ⟨Y', hxY', hY'eq, hYY', hY'cov⟩ :=
      interval_closure_quant_step false σ.toEquiv hxY hsub hcov hYex
    exact ⟨Y', hxY', hY'eq, ih (hYdom ▸ fv_subset_insert_of_erase hfv) hY hYY' hY'cov⟩
  | all x _ ih =>
    rcases hX with ⟨Y, hxY, hYall, hY⟩
    have hYdom := dom_eq_insert_of_erase_eq hxY (by simpa using congrArg DomTeam.dom hYall)
    obtain ⟨Y', hxY', hY'eq, hYY', hY'cov⟩ :=
      interval_closure_quant_step true σ.toEquiv hxY hsub hcov hYall
    exact ⟨Y', hxY', hY'eq, ih (hYdom ▸ fv_subset_insert_of_erase hfv) hY hYY' hY'cov⟩

end AutomorphismAndIntervalClosure

/-! ## Section 2: Impossibility Results for Section 2.2 -/

section ImpossibilityResults

private def emptyLangEquiv [Language.empty.Structure M] (σ : M ≃ M) : M ≃[Language.empty] M where
  toEquiv := σ
  map_fun' f := Empty.elim f
  map_rel' R := Empty.elim R

private def teamOfSet {d : Finset V} (S : Set (V → Option M))
    (hS : ∀ s ∈ S, HasDom s d) : DomTeam V M where
  dom := d
  carrier := S
  mem_dom := hS

/-- No `mt`-logic formula over the empty signature expresses the unary constancy/dependence atom
`D(0)` on `Bool` with domain `{0}`. -/
theorem no_mtFormula_dep_unary :
    ¬ ∃ φ : MtFormula Language.empty (Fin 1),
      ∀ X : DomTeam (Fin 1) Bool, X.dom = {0} →
        (@MtModels _ _ _ emptyStructure _ _ X φ ↔
          @DepModels _ _ _ emptyStructure _ _ X (.depAtom Fin.elim0 (.var 0))) := by
  let _ : Language.empty.Structure Bool := emptyStructure
  rintro ⟨φ, hφ⟩
  let s₀ : Fin 1 → Option Bool := fun _ ↦ some false
  let s₁ : Fin 1 → Option Bool := fun _ ↦ some true
  let X : DomTeam (Fin 1) Bool := teamOfSet (d := {0}) {s₀} fun s hs v ↦ by
    rw [Set.mem_singleton_iff.mp hs]; simp [s₀, Fin.eq_zero v]
  let U : DomTeam (Fin 1) Bool := teamOfSet (d := {0}) {s₀, s₁} fun s hs v ↦ by
    rcases hs with rfl | rfl <;> simp [s₀, s₁, Fin.eq_zero v]
  let σ : Bool ≃[Language.empty] Bool := emptyLangEquiv (Equiv.swap false true)
  have hfv : φ.fv ⊆ X.dom := fun v _ ↦ by rw [Fin.eq_zero v]; exact Finset.mem_singleton_self 0
  have hXdep : DepModels (L := Language.empty) X (.depAtom Fin.elim0 (.var 0)) :=
    fun s hs s' hs' _ ↦ by rw [Set.mem_singleton_iff.mp hs, Set.mem_singleton_iff.mp hs']
  have hUmt : MtModels (L := Language.empty) U φ :=
    mtModels_interval_closure σ hfv ((hφ X rfl).mpr hXdep) ⟨rfl, fun _ hs ↦ Or.inl hs⟩ fun _ hs ↦
      hs.elim (fun h ↦ Or.inl h) fun h ↦ Or.inr (by
        rw [Set.mem_singleton_iff.mp h]; change mapAssign (Equiv.swap false true).symm s₁ = s₀
        funext v; simp [mapAssign, s₁, s₀])
  have hEq := ((hφ U rfl).mp hUmt) s₀ (Or.inl rfl) s₁ (Or.inr rfl) (fun i ↦ Fin.elim0 i)
  simp [s₀, s₁, toTotal_apply] at hEq

/-- No `mt`-logic formula over the empty signature expresses the binary dependence atom `D(0, 1)`
on `Bool` with domain `{0, 1}`. -/
theorem no_mtFormula_dep_binary :
    ¬ ∃ φ : MtFormula Language.empty (Fin 2),
      ∀ X : DomTeam (Fin 2) Bool, X.dom = {0, 1} →
        (@MtModels _ _ _ emptyStructure _ _ X φ ↔
          @DepModels _ _ _ emptyStructure _ _ X (.depAtom ![.var 0] (.var 1))) := by
  let _ : Language.empty.Structure Bool := emptyStructure
  rintro ⟨φ, hφ⟩
  let mk (a b : Bool) : Fin 2 → Option Bool := fun i ↦ if i = 0 then some a else some b
  have hmk : ∀ a b, HasDom (mk a b) ({0, 1} : Finset (Fin 2)) := fun a b i ↦ by
    cases i using Fin.cases with
    | zero => simp [mk]
    | succ j => rw [Fin.eq_zero j]; simp [mk]
  let X : DomTeam (Fin 2) Bool :=
    teamOfSet (d := {0, 1}) {mk false false, mk true false} fun s hs ↦ by
      rcases hs with rfl | rfl <;> exact hmk _ _
  let U : DomTeam (Fin 2) Bool :=
    teamOfSet (d := {0, 1}) {mk false false, mk true false, mk false true} fun s hs ↦ by
      rcases hs with rfl | rfl | rfl <;> exact hmk _ _
  let σ : Bool ≃[Language.empty] Bool := emptyLangEquiv (Equiv.swap false true)
  have hfv : φ.fv ⊆ X.dom := fun v _ ↦ by
    cases v using Fin.cases with
    | zero => exact Finset.mem_insert_self 0 {1}
    | succ j => rw [Fin.eq_zero j]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)
  have hXdep : DepModels (L := Language.empty) X (.depAtom ![.var 0] (.var 1)) :=
    fun s hs s' hs' _ ↦ by
      rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp [mk, toTotal_apply]
  have hUmt : MtModels (L := Language.empty) U φ :=
    mtModels_interval_closure σ hfv ((hφ X rfl).mpr hXdep)
      ⟨rfl, fun _ hs ↦ hs.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Or.inl h))⟩
      fun _ hs ↦ by
        rcases hs with rfl | rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · right; change mapAssign (Equiv.swap false true).symm (mk false true) ∈ X
          refine Or.inr (funext fun i ↦ ?_)
          cases i using Fin.cases with
          | zero => simp [mapAssign, mk]
          | succ j => rw [Fin.eq_zero j]; simp [mapAssign, mk]
  have hEq := ((hφ U rfl).mp hUmt) (mk false false) (Or.inl rfl) (mk false true)
    (Or.inr (Or.inr rfl)) fun i ↦ by rw [Fin.eq_zero i]; simp [mk, toTotal_apply]
  simp [mk, toTotal_apply] at hEq

/-- No `mt`-logic formula over the empty signature expresses conditional independence `1 ⊥_0 2`
(`ModelsCondIndep X [0] [1] [2]`) on `Fin 3` with domain `{0, 1, 2}`. -/
theorem no_mtFormula_condIndep :
    ¬ ∃ φ : MtFormula Language.empty (Fin 3),
      ∀ X : DomTeam (Fin 3) (Fin 3), X.dom = {0, 1, 2} →
        (@MtModels _ _ _ emptyStructure _ _ X φ ↔ ModelsCondIndep X [0] [1] [2]) := by
  let _ : Language.empty.Structure (Fin 3) := emptyStructure
  rintro ⟨φ, hφ⟩
  let mk (a b c : Fin 3) : Fin 3 → Option (Fin 3) :=
    fun i ↦ if i = 0 then some a else if i = 1 then some b else some c
  have hmem3 : ∀ i : Fin 3, i ∈ ({0, 1, 2} : Finset (Fin 3)) := by decide
  have hmk : ∀ a b c, HasDom (mk a b c) ({0, 1, 2} : Finset (Fin 3)) := fun a b c i ↦
    iff_of_true (by dsimp [mk]; split_ifs <;> rfl) (hmem3 i)
  let X : DomTeam (Fin 3) (Fin 3) := teamOfSet (d := {0, 1, 2}) {mk 0 1 1} fun s hs ↦ by
    rw [Set.mem_singleton_iff.mp hs]; exact hmk _ _ _
  let U : DomTeam (Fin 3) (Fin 3) :=
    teamOfSet (d := {0, 1, 2}) {mk 0 1 1, mk 0 2 2} fun s hs ↦ by
      rcases hs with rfl | rfl <;> exact hmk _ _ _
  let σ : Fin 3 ≃[Language.empty] Fin 3 := emptyLangEquiv (Equiv.swap (1 : Fin 3) 2)
  have hXci : ModelsCondIndep X [0] [1] [2] := fun s hs s' hs' _ ↦ by
    rw [Set.mem_singleton_iff.mp hs, Set.mem_singleton_iff.mp hs']
    exact ⟨mk 0 1 1, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hUmt : MtModels (L := Language.empty) U φ :=
    mtModels_interval_closure σ (fun v _ ↦ hmem3 v) ((hφ X rfl).mpr hXci)
      ⟨rfl, fun _ hs ↦ Or.inl hs⟩ fun _ hs ↦ by
        rcases hs with rfl | rfl
        · exact Or.inl rfl
        · right; change mapAssign (Equiv.swap (1 : Fin 3) 2).symm (mk 0 2 2) = mk 0 1 1
          refine funext ?_
          simp only [Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
            Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true]
          decide
  obtain ⟨s₀, hs₀, hs₀z, hs₀y⟩ := ((hφ U rfl).mp hUmt) (mk 0 1 1) (Or.inl rfl) (mk 0 2 2)
    (Or.inr rfl) fun v hv ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; subst hv; simp [mk]
  have h2 := hs₀z 2 (by simp)
  have h1 := hs₀y 1 (by simp)
  rcases hs₀ with rfl | rfl <;> simp [mk] at h1 h2

/-- Existential second-order formula expressing the unary constancy atom `D(0)`:
`∀ x ∀ y, R₀(x) ∧ R₀(y) → x = y`. -/
def depUnaryESO : ESOFormula Language.empty 1 where
  arities := []
  body :=
    let r0 : (esoLang Language.empty [1]).BoundedFormula Empty 2 :=
      esoRelAtom (L := Language.empty) (as := [1]) 0 rfl fun _ ↦ Term.var (Sum.inr 0)
    let r1 : (esoLang Language.empty [1]).BoundedFormula Empty 2 :=
      esoRelAtom (L := Language.empty) (as := [1]) 0 rfl fun _ ↦ Term.var (Sum.inr 1)
    let eq01 : (esoLang Language.empty [1]).BoundedFormula Empty 2 :=
      (Term.var (Sum.inr 0)).bdEqual (Term.var (Sum.inr 1))
    ((r0 ⊓ r1) ⟹ eq01).alls

/-- `depUnaryESO` faithfully characterizes the unary dependence atom `D(0)` on every nonempty
structure `M`. -/
theorem depUnaryESO_realize_iff [Language.empty.Structure M] [Nonempty M]
    (X : DomTeam (Fin 1) M) (hdom : X.dom = {0}) :
    depUnaryESO.Realize M (X.relOf id) ↔
      DepModels (L := Language.empty) X (.depAtom Fin.elim0 (.var 0)) := by
  rw [ESOFormula.realize_iff, depModels_depAtom_iff]
  constructor
  · rintro ⟨Rs, hbody⟩ s hs s' hs' _
    have ha := (eso_realize_alls _ _).mp hbody ![toTotal s 0, toTotal s' 0]
    let _ := esoStructure Language.empty [1] (esoConsRel (fun a ↦ a ∈ X.relOf id) Rs)
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr] at ha
    exact ha
      ⟨⟨s, hs, fun i ↦ by
        rw [Fin.eq_zero i]
        exact (some_toTotal_of_mem_dom (X.mem_dom s hs) (by simp [hdom])).symm⟩,
       ⟨s', hs', fun i ↦ by
        rw [Fin.eq_zero i]
        exact (some_toTotal_of_mem_dom (X.mem_dom s' hs') (by simp [hdom])).symm⟩⟩
  · intro hdep
    refine ⟨fun i ↦ Fin.elim0 (i.cast rfl), ?_⟩
    let Rs0 : ∀ i : Fin ([] : List ℕ).length, (Fin ([][i]) → M) → Prop :=
      fun i ↦ Fin.elim0 (i.cast rfl)
    let r0 : (esoLang Language.empty [1]).BoundedFormula Empty 2 :=
      esoRelAtom (L := Language.empty) (as := [1]) 0 rfl fun _ ↦ Term.var (Sum.inr 0)
    let r1 : (esoLang Language.empty [1]).BoundedFormula Empty 2 :=
      esoRelAtom (L := Language.empty) (as := [1]) 0 rfl fun _ ↦ Term.var (Sum.inr 1)
    let eq01 : (esoLang Language.empty [1]).BoundedFormula Empty 2 :=
      (Term.var (Sum.inr 0)).bdEqual (Term.var (Sum.inr 1))
    change @Sentence.Realize _ M
      (esoStructure Language.empty [1] (esoConsRel (fun a ↦ a ∈ X.relOf id) Rs0))
      ((r0 ⊓ r1) ⟹ eq01).alls
    rw [eso_realize_alls]; intro a
    let _ := esoStructure Language.empty [1] (esoConsRel (fun a ↦ a ∈ X.relOf id) Rs0)
    simp only [r0, r1, eq01, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      realize_esoRelAtom, BoundedFormula.realize_bdEqual, esoConsRel_zero, Term.realize_var,
      Sum.elim_inr]
    rintro ⟨⟨s, hs, hsa⟩, ⟨s', hs', hs'a⟩⟩
    have h0 := toTotal_apply_eq_of_eq_some (hsa 0)
    have h1 := toTotal_apply_eq_of_eq_some (hs'a 0)
    simp only [id_eq] at h0 h1
    rw [← h0, ← h1]
    exact hdep s hs s' hs' fun i ↦ Fin.elim0 i

/-- Refutation of the open-formula direction of Theorem L819–821 (`ESO ≤ mt`):
there is an ESO formula `Θ` expressing the unary dependence atom `D(0)` over every nonempty
structure `M`, yet no `mt`-logic formula agrees with `Θ` even on `Bool`. -/
theorem not_eso_le_mt_formulas :
    ∃ Θ : ESOFormula Language.empty 1,
      (∀ (M : Type v) [Language.empty.Structure M] [Nonempty M] (X : DomTeam (Fin 1) M),
        X.dom = {0} →
          (Θ.Realize M (X.relOf id) ↔
            DepModels (L := Language.empty) X (.depAtom Fin.elim0 (.var 0)))) ∧
      ¬ ∃ φ : MtFormula Language.empty (Fin 1),
        ∀ X : DomTeam (Fin 1) Bool, X.dom = {0} →
          (@MtModels _ _ _ emptyStructure _ _ X φ ↔
            @ESOFormula.Realize _ Bool emptyStructure _ (X.relOf id) Θ) := by
  let _ : Language.empty.Structure Bool := emptyStructure
  refine ⟨depUnaryESO, fun M _ _ X hdom ↦ depUnaryESO_realize_iff X hdom, ?_⟩
  rintro ⟨φ, hφ⟩
  exact no_mtFormula_dep_unary
    ⟨φ, fun X hdom ↦ (hφ X hdom).trans (depUnaryESO_realize_iff X hdom)⟩

end ImpossibilityResults

/-! ## Section 3: Translation `depTrans` and Repaired Proposition L784–788 -/

section DependenceTranslation

/-- Translation `f(w̄, φ)` of dependence logic formulas into `mt`-logic
(`quantifiers_by_teams_arxiv.tex` Definition, lines 767–778), correcting the typographical
duplicates in the conjunction and disjunction clauses (lines 772–773) and picking a fresh
variable `z ∉ w` in the dependence-atom clause whenever one exists in `V`. -/
@[expose] noncomputable def depTrans [DecidableEq V] (w₀ : V) :
    Finset V → DepFormula L V → MtFormula L V
  | w, .lit ℓ => (MtFormula.lit ℓ).and (topFormula w₀ w.toList)
  | w, .depAtom ts t =>
      let _ := Classical.dec (∃ z : V, z ∉ w ∪ (DepFormula.depAtom ts t).fv)
      if hz : ∃ z : V, z ∉ w ∪ (DepFormula.depAtom ts t).fv then
        let z := hz.choose
        let xsVars : Finset V := Finset.univ.biUnion fun i ↦ (ts i).varFinset
        let w' : Finset V := w \ (xsVars ∪ t.varFinset ∪ {z})
        .ex z
          ((MtFormula.allList w'.toList
            ((topFormula w₀ (xsVars ∪ t.varFinset).toList).and
              (topFormula w₀ (insert z xsVars).toList))).extAnd
            ((MtFormula.lit (.pos (.eq t (.var z)))).and
              (topFormula w₀ (xsVars ∪ w').toList)))
      else topFormula w₀ w.toList
  | w, .and φ ψ => (depTrans w₀ w φ).and (depTrans w₀ w ψ)
  | w, .or φ ψ => (depTrans w₀ w φ).or (depTrans w₀ w ψ)
  | w, .ex y φ => .ex y (depTrans w₀ (insert y w) φ)
  | w, .all y φ => .all y (depTrans w₀ (insert y w) φ)

@[simp] lemma depTrans_lit [DecidableEq V] (w₀ : V) (w : Finset V) (ℓ : Literal L V) :
    depTrans w₀ w (.lit ℓ) = (MtFormula.lit ℓ).and (topFormula w₀ w.toList) := rfl

@[simp] lemma depTrans_and [DecidableEq V] (w₀ : V) (w : Finset V) (φ ψ : DepFormula L V) :
    depTrans w₀ w (.and φ ψ) = (depTrans w₀ w φ).and (depTrans w₀ w ψ) := rfl

@[simp] lemma depTrans_or [DecidableEq V] (w₀ : V) (w : Finset V) (φ ψ : DepFormula L V) :
    depTrans w₀ w (.or φ ψ) = (depTrans w₀ w φ).or (depTrans w₀ w ψ) := rfl

@[simp] lemma depTrans_ex [DecidableEq V] (w₀ : V) (w : Finset V) (y : V) (φ : DepFormula L V) :
    depTrans w₀ w (.ex y φ) = .ex y (depTrans w₀ (insert y w) φ) := rfl

@[simp] lemma depTrans_all [DecidableEq V] (w₀ : V) (w : Finset V) (y : V) (φ : DepFormula L V) :
    depTrans w₀ w (.all y φ) = .all y (depTrans w₀ (insert y w) φ) := rfl

/-- Repaired Proposition (lines 784–788): for every first-order dependence logic formula `φ`
with `fv(φ) ⊆ dom(X)` and `w₀ ∈ dom(X)`, `X ⊨_d φ ↔ X ⊨_mt depTrans w₀ X.dom φ`.
(The restriction to `IsFirstOrder` is sharp by `no_mtFormula_dep_unary` and
`no_mtFormula_dep_binary`.) -/
theorem depModels_iff_mtModels_depTrans_of_isFirstOrder
    [L.Structure M] [Nonempty M] [DecidableEq V]
    {φ : DepFormula L V} {X : DomTeam V M} {w₀ : V}
    (hfo : φ.IsFirstOrder) (hfv : φ.fv ⊆ X.dom) (hw₀ : w₀ ∈ X.dom) :
    DepModels X φ ↔ MtModels X (depTrans w₀ X.dom φ) := by
  induction φ generalizing X with
  | lit ℓ =>
    have hfv' : (FOFormula.lit ℓ).fv ⊆ X.dom := hfv
    rw [depTrans_lit, show MtFormula.lit ℓ = MtFormula.ofFOFormula (.lit ℓ) from rfl,
      mtModels_ofFOFormula_and_topFormula_iff w₀ hfv' (Finset.toList_toFinset X.dom),
      ← depModels_ofFOFormula_iff]
    rfl
  | depAtom _ _ => exact False.elim hfo
  | and _ _ ih₁ ih₂ =>
    rw [depModels_and_def, depTrans_and, mtModels_and]
    refine exists_congr fun Y ↦ exists_congr fun Z ↦ and_congr_right fun hYZ ↦ ?_
    have h₁ := ih₁ hfo.1 (hYZ.1 ▸ Finset.Subset.trans Finset.subset_union_left hfv) (hYZ.1 ▸ hw₀)
    have h₂ := ih₂ hfo.2 (hYZ.2.1 ▸ Finset.Subset.trans Finset.subset_union_right hfv)
      (hYZ.2.1 ▸ hw₀)
    rw [hYZ.1] at h₁; rw [hYZ.2.1] at h₂; exact and_congr h₁ h₂
  | or _ _ ih₁ ih₂ =>
    rw [depModels_or_iff, depTrans_or, mtModels_or]
    refine exists_congr fun Y ↦ exists_congr fun Z ↦ and_congr_right fun hYZ ↦ ?_
    have h₁ := ih₁ hfo.1 (hYZ.1 ▸ Finset.Subset.trans Finset.subset_union_left hfv) (hYZ.1 ▸ hw₀)
    have h₂ := ih₂ hfo.2 (hYZ.2.1 ▸ Finset.Subset.trans Finset.subset_union_right hfv)
      (hYZ.2.1 ▸ hw₀)
    rw [hYZ.1] at h₁; rw [hYZ.2.1] at h₂; exact and_congr h₁ h₂
  | ex y _ ih =>
    rw [depModels_ex_def, depTrans_ex, mtModels_ex]
    refine exists_congr fun Y ↦ and_congr_right fun hyY ↦ and_congr_right fun hYex ↦ ?_
    have hYdom := dom_eq_insert_of_erase_eq hyY (by simpa using congrArg DomTeam.dom hYex)
    rw [← hYdom]
    exact ih hfo (hYdom ▸ fv_subset_insert_of_erase hfv) (hYdom ▸ Finset.mem_insert_of_mem hw₀)
  | all y _ ih =>
    rw [depModels_all_def, depTrans_all, mtModels_all]
    refine exists_congr fun Y ↦ and_congr_right fun hyY ↦ and_congr_right fun hYall ↦ ?_
    have hYdom := dom_eq_insert_of_erase_eq hyY (by simpa using congrArg DomTeam.dom hYall)
    rw [← hYdom]
    exact ih hfo (hYdom ▸ fv_subset_insert_of_erase hfv) (hYdom ▸ Finset.mem_insert_of_mem hw₀)

/-- Corollary for `dom(X) = fv(φ)` matching `φ⁺ = f(fv(φ), φ)` (lines 777, 784–788). -/
theorem depModels_iff_mtModels_depTrans_fv_of_isFirstOrder
    [L.Structure M] [Nonempty M] [DecidableEq V]
    {φ : DepFormula L V} {X : DomTeam V M} {w₀ : V}
    (hfo : φ.IsFirstOrder) (hdom : X.dom = φ.fv) (hw₀ : w₀ ∈ φ.fv) :
    DepModels X φ ↔ MtModels X (depTrans w₀ φ.fv φ) :=
  hdom ▸ depModels_iff_mtModels_depTrans_of_isFirstOrder hfo (hdom ▸ Finset.Subset.rfl)
    (hdom ▸ hw₀)

end DependenceTranslation

end

end Papers.arxiv_2404_17295
