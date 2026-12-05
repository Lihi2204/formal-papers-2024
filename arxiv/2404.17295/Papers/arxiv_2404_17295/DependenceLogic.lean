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

public import Papers.arxiv_2404_17295.Teams
public import Papers.arxiv_2404_17295.FOFormula

/-!
# Dependence Logic Syntax, Team Semantics, and Bridges

Negation-normal-form dependence logic formulas `DepFormula` (`D[τ]`), compositional team
satisfaction `DepModels`, sentence satisfaction `DepModelsSentence`, equivalence with standard
Skolem-function / universal-extension semantics, free-variable locality, Guideline 1 flatness
for first-order formulas, and bridges to `PaperLib.Logic.TeamSemantics.FirstOrder` including
conditional independence `ModelsCondIndep` and its intersection characterization.

## Main declarations

- `DepFormula`, `DepFormula.fv`, `DepFormula.bv`, `DepFormula.IsFirstOrder`,
  `DepFormula.ofFOFormula`: NNF dependence logic syntax and embedding of `FOFormula`.
- `DepModels`, `DepModelsSentence`: compositional team satisfaction relation and sentence truth.
- `DepModels.anti`, `depModels_and_iff`, `depModels_ex_iff`, `depModels_all_iff`: equivalence
  with standard downward-closed dependence logic semantics.
- `depModels_iff_restrict`, `depModels_iff_restrict_fv`: free-variable locality.
- `depModels_ofFOFormula_iff_forall`, `depModels_ofFOFormula_iff`: Guideline 1 flatness.
- `depModels_depAtom_vars_iff`, `ModelsCondIndep`, `modelsCondIndep_nil_iff`,
  `modelsCondIndep_iff_isInter_extendUniv`, `modelsCondIndep_iff_inter_extendUniv`: bridges to
  `FirstOrder.Team` dependence and independence atoms.

## Source correspondence

- `quantifiers_by_teams_arxiv.tex` Section 1.1 (lines 172–385): `D[τ]`, Definition
  `\label{satdef}`, Proposition `\label{ordsat}`, locality proposition, and sentence satisfaction.
- `quantifiers_by_teams_arxiv.tex` Section 2.2 (lines 671–711): conditional independence atom
  and the intersection characterization inside Proposition `\label{prop_indep}`.
-/

namespace Papers.arxiv_2404_17295

open FirstOrder FirstOrder.Language

universe u w u' v

@[expose] public section

/-- Dependence logic formulas in negation normal form over language `L` and variable type `V`. -/
inductive DepFormula (L : Language.{u, w}) (V : Type u') : Type max u w u' where
  /-- First-order literal (`At` or `¬ At`). -/
  | lit (ℓ : Literal L V) : DepFormula L V
  /-- Dependence atom `D(t₁, ..., tₙ, t)`. -/
  | depAtom {n : ℕ} (ts : Fin n → L.Term V) (t : L.Term V) : DepFormula L V
  /-- Conjunction `φ ⋏ ψ`. -/
  | and (φ ψ : DepFormula L V) : DepFormula L V
  /-- Disjunction `φ ⋎ ψ`. -/
  | or (φ ψ : DepFormula L V) : DepFormula L V
  /-- Existential quantification `∃ x φ`. -/
  | ex (x : V) (φ : DepFormula L V) : DepFormula L V
  /-- Universal quantification `∀ x φ`. -/
  | all (x : V) (φ : DepFormula L V) : DepFormula L V

end

public section

variable {L : Language.{u, w}} {V : Type u'} {M : Type v}

/-- Free variables `fv(φ)` of a dependence logic formula. -/
@[expose] def DepFormula.fv [DecidableEq V] : DepFormula L V → Finset V
  | .lit ℓ => ℓ.fv
  | .depAtom ts t => (Finset.univ.biUnion fun i ↦ (ts i).varFinset) ∪ t.varFinset
  | .and φ ψ | .or φ ψ => φ.fv ∪ ψ.fv
  | .ex x φ | .all x φ => φ.fv.erase x

/-- Bound variables `bv(φ)` of a dependence logic formula. -/
@[expose] def DepFormula.bv [DecidableEq V] : DepFormula L V → Finset V
  | .lit _ | .depAtom _ _ => ∅
  | .and φ ψ | .or φ ψ => φ.bv ∪ ψ.bv
  | .ex x φ | .all x φ => insert x φ.bv

@[simp] lemma DepFormula.fv_lit [DecidableEq V] (ℓ : Literal L V) :
    (DepFormula.lit ℓ).fv = ℓ.fv := rfl
@[simp] lemma DepFormula.fv_depAtom [DecidableEq V] {n : ℕ} (ts : Fin n → L.Term V)
    (t : L.Term V) :
    (DepFormula.depAtom ts t).fv =
      (Finset.univ.biUnion fun i ↦ (ts i).varFinset) ∪ t.varFinset :=
  rfl
@[simp] lemma DepFormula.fv_and [DecidableEq V] (φ ψ : DepFormula L V) :
    (DepFormula.and φ ψ).fv = φ.fv ∪ ψ.fv := rfl
@[simp] lemma DepFormula.fv_or [DecidableEq V] (φ ψ : DepFormula L V) :
    (DepFormula.or φ ψ).fv = φ.fv ∪ ψ.fv := rfl
@[simp] lemma DepFormula.fv_ex [DecidableEq V] (x : V) (φ : DepFormula L V) :
    (DepFormula.ex x φ).fv = φ.fv.erase x := rfl
@[simp] lemma DepFormula.fv_all [DecidableEq V] (x : V) (φ : DepFormula L V) :
    (DepFormula.all x φ).fv = φ.fv.erase x := rfl

@[simp] lemma DepFormula.bv_lit [DecidableEq V] (ℓ : Literal L V) :
    (DepFormula.lit ℓ).bv = ∅ := rfl
@[simp] lemma DepFormula.bv_depAtom [DecidableEq V] {n : ℕ} (ts : Fin n → L.Term V)
    (t : L.Term V) : (DepFormula.depAtom ts t).bv = ∅ := rfl
@[simp] lemma DepFormula.bv_and [DecidableEq V] (φ ψ : DepFormula L V) :
    (DepFormula.and φ ψ).bv = φ.bv ∪ ψ.bv := rfl
@[simp] lemma DepFormula.bv_or [DecidableEq V] (φ ψ : DepFormula L V) :
    (DepFormula.or φ ψ).bv = φ.bv ∪ ψ.bv := rfl
@[simp] lemma DepFormula.bv_ex [DecidableEq V] (x : V) (φ : DepFormula L V) :
    (DepFormula.ex x φ).bv = insert x φ.bv := rfl
@[simp] lemma DepFormula.bv_all [DecidableEq V] (x : V) (φ : DepFormula L V) :
    (DepFormula.all x φ).bv = insert x φ.bv := rfl

/-- A dependence logic formula is first-order if it contains no dependence atoms. -/
@[expose] def DepFormula.IsFirstOrder : DepFormula L V → Prop
  | .lit _ => True
  | .depAtom _ _ => False
  | .and φ ψ | .or φ ψ => φ.IsFirstOrder ∧ ψ.IsFirstOrder
  | .ex _ φ | .all _ φ => φ.IsFirstOrder

@[simp] lemma DepFormula.isFirstOrder_lit (ℓ : Literal L V) :
    (DepFormula.lit ℓ).IsFirstOrder ↔ True := Iff.rfl
@[simp] lemma DepFormula.isFirstOrder_depAtom {n : ℕ} (ts : Fin n → L.Term V) (t : L.Term V) :
    (DepFormula.depAtom ts t).IsFirstOrder ↔ False := Iff.rfl
@[simp] lemma DepFormula.isFirstOrder_and (φ ψ : DepFormula L V) :
    (DepFormula.and φ ψ).IsFirstOrder ↔ φ.IsFirstOrder ∧ ψ.IsFirstOrder := Iff.rfl
@[simp] lemma DepFormula.isFirstOrder_or (φ ψ : DepFormula L V) :
    (DepFormula.or φ ψ).IsFirstOrder ↔ φ.IsFirstOrder ∧ ψ.IsFirstOrder := Iff.rfl
@[simp] lemma DepFormula.isFirstOrder_ex (x : V) (φ : DepFormula L V) :
    (DepFormula.ex x φ).IsFirstOrder ↔ φ.IsFirstOrder := Iff.rfl
@[simp] lemma DepFormula.isFirstOrder_all (x : V) (φ : DepFormula L V) :
    (DepFormula.all x φ).IsFirstOrder ↔ φ.IsFirstOrder := Iff.rfl

/-- Embedding of an NNF first-order formula `FOFormula L V` into `DepFormula L V`. -/
@[expose] def DepFormula.ofFOFormula : FOFormula L V → DepFormula L V
  | .lit ℓ => .lit ℓ
  | .and φ ψ => .and (ofFOFormula φ) (ofFOFormula ψ)
  | .or φ ψ => .or (ofFOFormula φ) (ofFOFormula ψ)
  | .ex x φ => .ex x (ofFOFormula φ)
  | .all x φ => .all x (ofFOFormula φ)

@[simp] lemma DepFormula.ofFOFormula_lit (ℓ : Literal L V) :
    DepFormula.ofFOFormula (.lit ℓ) = .lit ℓ := rfl
@[simp] lemma DepFormula.ofFOFormula_and (φ ψ : FOFormula L V) :
    DepFormula.ofFOFormula (.and φ ψ) = .and (.ofFOFormula φ) (.ofFOFormula ψ) := rfl
@[simp] lemma DepFormula.ofFOFormula_or (φ ψ : FOFormula L V) :
    DepFormula.ofFOFormula (.or φ ψ) = .or (.ofFOFormula φ) (.ofFOFormula ψ) := rfl
@[simp] lemma DepFormula.ofFOFormula_ex (x : V) (φ : FOFormula L V) :
    DepFormula.ofFOFormula (.ex x φ) = .ex x (.ofFOFormula φ) := rfl
@[simp] lemma DepFormula.ofFOFormula_all (x : V) (φ : FOFormula L V) :
    DepFormula.ofFOFormula (.all x φ) = .all x (.ofFOFormula φ) := rfl

@[simp] lemma DepFormula.fv_ofFOFormula [DecidableEq V] (φ : FOFormula L V) :
    (DepFormula.ofFOFormula φ).fv = φ.fv := by
  induction φ with
  | lit _ => rfl
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ex _ _ ih => simp [ih]
  | all _ _ ih => simp [ih]

@[simp] lemma DepFormula.bv_ofFOFormula [DecidableEq V] (φ : FOFormula L V) :
    (DepFormula.ofFOFormula φ).bv = φ.bv := by
  induction φ with
  | lit _ => rfl
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ex _ _ ih => simp [ih]
  | all _ _ ih => simp [ih]

@[simp] lemma DepFormula.isFirstOrder_ofFOFormula (φ : FOFormula L V) :
    (DepFormula.ofFOFormula φ).IsFirstOrder := by
  induction φ with
  | lit _ => trivial
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | ex _ _ ih => exact ih
  | all _ _ ih => exact ih

theorem DepFormula.isFirstOrder_iff_exists_ofFOFormula (φ : DepFormula L V) :
    φ.IsFirstOrder ↔ ∃ ψ : FOFormula L V, φ = .ofFOFormula ψ := by
  constructor
  · induction φ with
    | lit ℓ => intro _; exact ⟨.lit ℓ, rfl⟩
    | depAtom _ _ => intro h; exact False.elim h
    | and φ ψ ih₁ ih₂ =>
      rintro ⟨h₁, h₂⟩
      obtain ⟨φ', rfl⟩ := ih₁ h₁
      obtain ⟨ψ', rfl⟩ := ih₂ h₂
      exact ⟨.and φ' ψ', rfl⟩
    | or φ ψ ih₁ ih₂ =>
      rintro ⟨h₁, h₂⟩
      obtain ⟨φ', rfl⟩ := ih₁ h₁
      obtain ⟨ψ', rfl⟩ := ih₂ h₂
      exact ⟨.or φ' ψ', rfl⟩
    | ex x φ ih => intro h; obtain ⟨φ', rfl⟩ := ih h; exact ⟨.ex x φ', rfl⟩
    | all x φ ih => intro h; obtain ⟨φ', rfl⟩ := ih h; exact ⟨.all x φ', rfl⟩
  · rintro ⟨ψ, rfl⟩; exact DepFormula.isFirstOrder_ofFOFormula ψ

/-- Compositional team satisfaction relation `M, X ⊨_d φ` for dependence logic. -/
@[expose] def DepModels [L.Structure M] [Nonempty M] [DecidableEq V] :
    DomTeam V M → DepFormula L V → Prop
  | X, .lit ℓ => ∀ s ∈ X, ℓ.Realize (toTotal s)
  | X, .depAtom ts t =>
      ∀ s ∈ X, ∀ s' ∈ X,
        (∀ i, (ts i).realize (toTotal s) = (ts i).realize (toTotal s')) →
          t.realize (toTotal s) = t.realize (toTotal s')
  | X, .and φ ψ => ∃ Y Z : DomTeam V M, X.IsInter Y Z ∧ DepModels Y φ ∧ DepModels Z ψ
  | X, .or φ ψ => ∃ Y Z : DomTeam V M, X.IsUnion Y Z ∧ DepModels Y φ ∧ DepModels Z ψ
  | X, .ex x φ => ∃ Y : DomTeam V M, x ∈ Y.dom ∧ Y.teamEx x = X.teamEx x ∧ DepModels Y φ
  | X, .all x φ => ∃ Y : DomTeam V M, x ∈ Y.dom ∧ Y.teamAll x = X.teamEx x ∧ DepModels Y φ

@[simp] lemma depModels_lit_iff [L.Structure M] [Nonempty M] [DecidableEq V]
    (X : DomTeam V M) (ℓ : Literal L V) :
    DepModels X (.lit ℓ) ↔ ∀ s ∈ X, ℓ.Realize (toTotal s) := Iff.rfl

@[simp] lemma depModels_depAtom_iff [L.Structure M] [Nonempty M] [DecidableEq V]
    (X : DomTeam V M) {n : ℕ} (ts : Fin n → L.Term V) (t : L.Term V) :
    DepModels X (.depAtom ts t) ↔
      ∀ s ∈ X, ∀ s' ∈ X,
        (∀ i, (ts i).realize (toTotal s) = (ts i).realize (toTotal s')) →
          t.realize (toTotal s) = t.realize (toTotal s') := Iff.rfl

lemma depModels_and_def [L.Structure M] [Nonempty M] [DecidableEq V]
    (X : DomTeam V M) (φ ψ : DepFormula L V) :
    DepModels X (.and φ ψ) ↔
      ∃ Y Z : DomTeam V M, X.IsInter Y Z ∧ DepModels Y φ ∧ DepModels Z ψ := Iff.rfl

@[simp] lemma depModels_or_iff [L.Structure M] [Nonempty M] [DecidableEq V]
    (X : DomTeam V M) (φ ψ : DepFormula L V) :
    DepModels X (.or φ ψ) ↔
      ∃ Y Z : DomTeam V M, X.IsUnion Y Z ∧ DepModels Y φ ∧ DepModels Z ψ := Iff.rfl

lemma depModels_ex_def [L.Structure M] [Nonempty M] [DecidableEq V]
    (X : DomTeam V M) (x : V) (φ : DepFormula L V) :
    DepModels X (.ex x φ) ↔
      ∃ Y : DomTeam V M, x ∈ Y.dom ∧ Y.teamEx x = X.teamEx x ∧ DepModels Y φ := Iff.rfl

lemma depModels_all_def [L.Structure M] [Nonempty M] [DecidableEq V]
    (X : DomTeam V M) (x : V) (φ : DepFormula L V) :
    DepModels X (.all x φ) ↔
      ∃ Y : DomTeam V M, x ∈ Y.dom ∧ Y.teamAll x = X.teamEx x ∧ DepModels Y φ := Iff.rfl

/-- Sentence truth `M ⊨_d σ` defined as satisfaction by the singleton empty-assignment team. -/
@[expose] def DepModelsSentence [L.Structure M] [Nonempty M] [DecidableEq V]
    (σ : DepFormula L V) : Prop :=
  DepModels (DomTeam.singletonEmpty : DomTeam V M) σ

@[simp] lemma depModelsSentence_iff [L.Structure M] [Nonempty M] [DecidableEq V]
    (σ : DepFormula L V) :
    DepModelsSentence (M := M) σ ↔ DepModels (DomTeam.singletonEmpty : DomTeam V M) σ := Iff.rfl

private lemma none_of_notMem_dom {s : V → Option M} {d : Finset V}
    (hs : HasDom s d) {v : V} (hv : v ∉ d) : s v = none :=
  Option.not_isSome_iff_eq_none.mp (mt (hs v).mp hv)

private lemma eq_of_agree_on_dom {s t : V → Option M} {d : Finset V}
    (hs : HasDom s d) (ht : HasDom t d) (h : ∀ v ∈ d, s v = t v) : s = t := by
  funext v
  by_cases hv : v ∈ d
  · exact h v hv
  · rw [none_of_notMem_dom hs hv, none_of_notMem_dom ht hv]

private lemma some_getD_of_mem_dom {s : V → Option M} {d : Finset V}
    (hs : HasDom s d) {v : V} (hv : v ∈ d) (a : M) : some ((s v).getD a) = s v := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((hs v).mpr hv)
  simp [hb]

private def filterExSubteam [DecidableEq V] (Y X' : DomTeam V M) (d : Finset V) (x : V) :
    DomTeam V M where
  dom := Y.dom
  carrier := { s ∈ Y.carrier | restrictAssign s (d.erase x) ∈ X'.teamEx x }
  mem_dom s hs := Y.mem_dom s hs.1

private lemma filterExSubteam_subset [DecidableEq V] (Y X' : DomTeam V M) (d : Finset V)
    (x : V) : filterExSubteam Y X' d x ⊆ Y :=
  ⟨rfl, fun _ hs ↦ hs.1⟩

private lemma teamEx_filterExSubteam_subset [DecidableEq V] {Y X X' : DomTeam V M} {x : V}
    (hdom : Y.dom.erase x = X.dom.erase x) (hsub : X' ⊆ X) (hxY : x ∈ Y.dom) :
    (filterExSubteam Y X' X.dom x).teamEx x ⊆ X'.teamEx x := by
  refine ⟨by simp [filterExSubteam, hdom, hsub.1], fun s hs ↦ ?_⟩
  have hxY' : x ∈ (filterExSubteam Y X' X.dom x).dom := hxY
  rw [DomTeam.mem_teamEx_iff_of_mem hxY'] at hs
  rcases hs with ⟨hsdom, a, _, ha₂⟩
  have hsdomX : HasDom s (X.dom.erase x) := by
    simpa [filterExSubteam, hdom] using hsdom
  simpa [restrictAssign_update_self hsdomX a] using ha₂

/-- Downward closure of dependence logic satisfaction (`X ⊨_d φ` and `X' ⊆ X` imply
`X' ⊨_d φ`). -/
theorem DepModels.anti [L.Structure M] [Nonempty M] [DecidableEq V]
    {X X' : DomTeam V M} {φ : DepFormula L V} (h : DepModels X φ) (hsub : X' ⊆ X) :
    DepModels X' φ := by
  induction φ generalizing X X' with
  | lit ℓ => exact fun s hs ↦ h s (hsub.2 s hs)
  | depAtom ts t => exact fun s hs s' hs' heq ↦ h s (hsub.2 s hs) s' (hsub.2 s' hs') heq
  | and φ ψ ih₁ ih₂ =>
    rcases h with ⟨Y, Z, ⟨hYd, hZd, hYZ⟩, hY, hZ⟩
    refine ⟨DomTeam.inter Y X' (hYd.trans hsub.1.symm),
      DomTeam.inter Z X' (hZd.trans hsub.1.symm), ⟨by simp [hYd, hsub.1], by simp [hZd, hsub.1],
        fun s ↦ ⟨fun hs ↦ ⟨⟨(hYZ s).mp (hsub.2 s hs) |>.1, hs⟩,
          ⟨(hYZ s).mp (hsub.2 s hs) |>.2, hs⟩⟩, fun hs ↦ hs.1.2⟩⟩, ?_, ?_⟩
    · exact ih₁ hY ⟨rfl, fun _ hs ↦ hs.1⟩
    · exact ih₂ hZ ⟨rfl, fun _ hs ↦ hs.1⟩
  | or φ ψ ih₁ ih₂ =>
    rcases h with ⟨Y, Z, ⟨hYd, hZd, hYZ⟩, hY, hZ⟩
    refine ⟨DomTeam.inter Y X' (hYd.trans hsub.1.symm),
      DomTeam.inter Z X' (hZd.trans hsub.1.symm), ⟨by simp [hYd, hsub.1], by simp [hZd, hsub.1],
        fun s ↦ ⟨fun hs ↦ by
          rcases (hYZ s).mp (hsub.2 s hs) with hYs | hZs
          · exact Or.inl ⟨hYs, hs⟩
          · exact Or.inr ⟨hZs, hs⟩,
          fun hs ↦ by rcases hs with ⟨_, hs⟩ | ⟨_, hs⟩ <;> exact hs⟩⟩, ?_, ?_⟩
    · exact ih₁ hY ⟨rfl, fun _ hs ↦ hs.1⟩
    · exact ih₂ hZ ⟨rfl, fun _ hs ↦ hs.1⟩
  | ex x φ ih =>
    rcases h with ⟨Y, hxY, hEx, hY⟩
    have hdom : Y.dom.erase x = X.dom.erase x := by
      simpa [DomTeam.teamEx_dom] using congrArg DomTeam.dom hEx
    let Y' := filterExSubteam Y X' X.dom x
    refine ⟨Y', hxY, ?_, ih hY (filterExSubteam_subset Y X' X.dom x)⟩
    refine subset_domTeam_antisymm (teamEx_filterExSubteam_subset hdom hsub hxY) ?_
    refine ⟨by simp [Y', filterExSubteam, hdom, hsub.1], fun s hs ↦ ?_⟩
    have hsX : s ∈ Y.teamEx x := hEx ▸ (DomTeam.teamEx_mono hsub).2 s hs
    rcases (DomTeam.mem_teamEx_iff_of_mem hxY).mp hsX with ⟨hsdom, a, haY⟩
    have hsdomX : HasDom s (X.dom.erase x) := hdom ▸ hsdom
    have hxY' : x ∈ Y'.dom := hxY
    rw [DomTeam.mem_teamEx_iff_of_mem hxY']
    exact ⟨hsdom, a, haY, by simpa [restrictAssign_update_self hsdomX a] using hs⟩
  | all x φ ih =>
    rcases h with ⟨Y, hxY, hAll, hY⟩
    have hdom : Y.dom.erase x = X.dom.erase x := by
      simpa [DomTeam.teamAll_dom, DomTeam.teamEx_dom] using congrArg DomTeam.dom hAll
    let Y' := filterExSubteam Y X' X.dom x
    refine ⟨Y', hxY, ?_, ih hY (filterExSubteam_subset Y X' X.dom x)⟩
    refine subset_domTeam_antisymm
      (subset_domTeam_trans (DomTeam.teamAll_subset_teamEx x Y')
        (teamEx_filterExSubteam_subset hdom hsub hxY)) ?_
    refine ⟨by simp [Y', filterExSubteam, hdom, hsub.1], fun s hs ↦ ?_⟩
    have hsY : s ∈ Y.teamAll x := hAll ▸ (DomTeam.teamEx_mono hsub).2 s hs
    rcases (DomTeam.mem_teamAll_iff_of_mem hxY).mp hsY with ⟨hsdom, haY⟩
    have hsdomX : HasDom s (X.dom.erase x) := hdom ▸ hsdom
    have hxY' : x ∈ Y'.dom := hxY
    rw [DomTeam.mem_teamAll_iff_of_mem hxY']
    exact ⟨hsdom, fun a ↦ ⟨haY a, by simpa [restrictAssign_update_self hsdomX a] using hs⟩⟩

@[simp] theorem depModels_and_iff [L.Structure M] [Nonempty M] [DecidableEq V]
    (X : DomTeam V M) (φ ψ : DepFormula L V) :
    DepModels X (.and φ ψ) ↔ DepModels X φ ∧ DepModels X ψ := by
  constructor
  · rintro ⟨Y, Z, ⟨hYd, hZd, hYZ⟩, hY, hZ⟩
    exact ⟨hY.anti ⟨hYd.symm, fun s hs ↦ ((hYZ s).mp hs).1⟩,
      hZ.anti ⟨hZd.symm, fun s hs ↦ ((hYZ s).mp hs).2⟩⟩
  · rintro ⟨hφ, hψ⟩
    exact ⟨X, X, ⟨rfl, rfl, fun _ ↦ ⟨fun h ↦ ⟨h, h⟩, fun h ↦ h.1⟩⟩, hφ, hψ⟩

private lemma restrictAssign_mem_teamEx [DecidableEq V] {X : DomTeam V M} {s : V → Option M}
    (hs : s ∈ X) (x : V) : restrictAssign s (X.dom.erase x) ∈ X.teamEx x := by
  by_cases hx : x ∈ X.dom
  · rw [DomTeam.mem_teamEx_iff_of_mem hx]
    have hdom : HasDom (restrictAssign s (X.dom.erase x)) (X.dom.erase x) := by
      simpa [Finset.inter_eq_right.mpr (Finset.erase_subset _ _)] using
        hasDom_restrictAssign (X.mem_dom s hs) (X.dom.erase x)
    obtain ⟨a, ha⟩ := update_erase_restore (X.mem_dom s hs) hx
    exact ⟨hdom, a, ha.symm ▸ hs⟩
  · rw [DomTeam.teamEx_of_notMem hx, Finset.erase_eq_self.mpr hx]
    have heq : restrictAssign s X.dom = s := by
      ext y
      by_cases hy : y ∈ X.dom
      · simp [hy]
      · simp [hy, none_of_notMem_dom (X.mem_dom s hs) hy]
    simpa [heq] using hs

private lemma update_restrictAssign_erase [DecidableEq V] {s : V → Option M} {d : Finset V}
    (hs : HasDom s d) (x : V) (a : M) :
    Function.update (restrictAssign s (d.erase x)) x (some a) = Function.update s x (some a) := by
  ext y
  by_cases hy : y = x
  · subst hy; simp
  · by_cases hyd : y ∈ d
    · simp [hy, Finset.mem_erase, hyd]
    · simp [hy, Finset.mem_erase, hyd, none_of_notMem_dom hs hyd]

private lemma insert_dom_eq_of_erase_eq [DecidableEq V] {d₁ d₂ : Finset V} {x : V}
    (hx : x ∈ d₁) (her : d₁.erase x = d₂.erase x) : insert x d₂ = d₁ := by
  ext y
  by_cases hy : y = x
  · simp [hy, hx]
  · have := congrArg (y ∈ ·) her
    simpa [Finset.mem_erase, hy] using this.symm

@[simp] theorem depModels_ex_iff [L.Structure M] [Nonempty M] [DecidableEq V]
    (X : DomTeam V M) (x : V) (φ : DepFormula L V) :
    DepModels X (.ex x φ) ↔ ∃ f : (V → Option M) → M, DepModels (X.extendFun x f) φ := by
  constructor
  · rintro ⟨Y, hxY, hEx, hY⟩
    have hdom : Y.dom.erase x = X.dom.erase x := by
      simpa [DomTeam.teamEx_dom] using congrArg DomTeam.dom hEx
    classical
    let f' : (V → Option M) → M := fun t ↦
      if ht : t ∈ Y.teamEx x then
        Classical.choose ((DomTeam.mem_teamEx_iff_of_mem hxY).mp ht).2
      else Classical.arbitrary M
    refine ⟨fun s ↦ f' (restrictAssign s (X.dom.erase x)), hY.anti ⟨?_, ?_⟩⟩
    · simp [insert_dom_eq_of_erase_eq hxY hdom]
    · rintro u ⟨s, hs, rfl⟩
      have ht : restrictAssign s (X.dom.erase x) ∈ Y.teamEx x :=
        hEx ▸ restrictAssign_mem_teamEx hs x
      have hspec :
          Function.update (restrictAssign s (X.dom.erase x)) x (some (f' (restrictAssign s
            (X.dom.erase x)))) ∈ Y := by
        dsimp [f']
        split_ifs
        · exact Classical.choose_spec ((DomTeam.mem_teamEx_iff_of_mem hxY).mp ht).2
        · contradiction
      simpa [update_restrictAssign_erase (X.mem_dom s hs) x] using hspec
  · rintro ⟨f, hf⟩
    exact ⟨X.extendFun x f, by simp, DomTeam.teamEx_extendFun x f X, hf⟩

@[simp] theorem depModels_all_iff [L.Structure M] [Nonempty M] [DecidableEq V]
    (X : DomTeam V M) (x : V) (φ : DepFormula L V) :
    DepModels X (.all x φ) ↔ DepModels (X.extendUniv x) φ := by
  constructor
  · rintro ⟨Y, hxY, hAll, hY⟩
    have hdom : Y.dom.erase x = X.dom.erase x := by
      simpa [DomTeam.teamAll_dom, DomTeam.teamEx_dom] using congrArg DomTeam.dom hAll
    refine hY.anti ⟨by simp [insert_dom_eq_of_erase_eq hxY hdom], ?_⟩
    rintro u ⟨s, hs, a, rfl⟩
    have ht : restrictAssign s (X.dom.erase x) ∈ Y.teamAll x :=
      hAll ▸ restrictAssign_mem_teamEx hs x
    have hspec := ((DomTeam.mem_teamAll_iff_of_mem hxY).mp ht).2 a
    simpa [update_restrictAssign_erase (X.mem_dom s hs) x] using hspec
  · intro h
    exact ⟨X.extendUniv x, by simp, DomTeam.teamAll_extendUniv x X, h⟩

private lemma restrictAssign_update_insert [DecidableEq V] (s : V → Option M) (A : Finset V)
    (x : V) (a : M) :
    restrictAssign (Function.update s x (some a)) (insert x A) =
      Function.update (restrictAssign s A) x (some a) := by
  ext y
  by_cases hy : y = x
  · subst hy; simp
  · simp [hy, Finset.mem_insert]

private lemma insert_inter_insert_self [DecidableEq V] (x : V) (d A : Finset V) :
    insert x d ∩ insert x A = insert x (d ∩ A) := by
  ext y; by_cases hy : y = x <;> simp [hy]

/-- General free-variable locality: team satisfaction depends only on variables in `A ⊇ fv(φ)`. -/
theorem depModels_iff_restrict [L.Structure M] [Nonempty M] [DecidableEq V]
    {φ : DepFormula L V} {X : DomTeam V M} {A : Finset V} (hA : φ.fv ⊆ A) :
    DepModels X φ ↔ DepModels (X.restrict A) φ := by
  induction φ generalizing X A with
  | lit ℓ =>
    simp only [depModels_lit_iff, DomTeam.mem_restrict_iff]
    have hcongr : ∀ s : V → Option M,
        ℓ.Realize (toTotal (restrictAssign s A)) ↔ ℓ.Realize (toTotal s) := fun s ↦
      Literal.realize_congr fun y hy ↦ by simp [restrictAssign_apply, hA hy]
    exact ⟨by rintro h _ ⟨s, hs, rfl⟩; exact (hcongr s).mpr (h s hs),
      by intro h s hs; exact (hcongr s).mp (h _ ⟨s, hs, rfl⟩)⟩
  | depAtom ts t =>
    simp only [depModels_depAtom_iff, DomTeam.mem_restrict_iff]
    have hts : ∀ (s : V → Option M) i, (ts i).realize (toTotal (restrictAssign s A)) =
        (ts i).realize (toTotal s) := fun s i ↦ Term.realize_congr_varSet (L := L) fun y hy ↦ by
      have hyA : y ∈ A := hA (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, Finset.mem_coe.mp (Term.coe_varFinset (ts i) ▸ hy)⟩))
      simp [restrictAssign_apply, hyA]
    have ht : ∀ (s : V → Option M),
        t.realize (toTotal (restrictAssign s A)) = t.realize (toTotal s) := fun s ↦
      Term.realize_congr_varSet (L := L) fun y hy ↦ by
        have hyA : y ∈ A := hA (Finset.mem_union_right _
          (Finset.mem_coe.mp (Term.coe_varFinset t ▸ hy)))
        simp [restrictAssign_apply, hyA]
    exact ⟨by rintro h _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ heq
              rw [ht s, ht s']; exact h s hs s' hs' fun i ↦ by simpa [hts] using heq i,
           by intro h s hs s' hs' heq
              rw [← ht s, ← ht s']
              exact h _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ fun i ↦ by simpa [hts] using heq i⟩
  | and φ ψ ih₁ ih₂ =>
    simp only [depModels_and_iff]
    exact and_congr (ih₁ (Finset.Subset.trans Finset.subset_union_left hA))
      (ih₂ (Finset.Subset.trans Finset.subset_union_right hA))
  | or φ ψ ih₁ ih₂ =>
    have h₁ : φ.fv ⊆ A := Finset.Subset.trans Finset.subset_union_left hA
    have h₂ : ψ.fv ⊆ A := Finset.Subset.trans Finset.subset_union_right hA
    simp only [depModels_or_iff]
    constructor
    · rintro ⟨Y, Z, ⟨hYd, hZd, hYZ⟩, hY, hZ⟩
      refine ⟨Y.restrict A, Z.restrict A, ⟨by simp [hYd], by simp [hZd], fun t ↦ ?_⟩,
        (ih₁ h₁).mp hY, (ih₂ h₂).mp hZ⟩
      simp only [DomTeam.mem_restrict_iff]
      exact ⟨by rintro ⟨s, hs, rfl⟩; rcases (hYZ s).mp hs with h | h
                · exact Or.inl ⟨s, h, rfl⟩
                · exact Or.inr ⟨s, h, rfl⟩,
             by rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
                · exact ⟨s, (hYZ s).mpr (Or.inl hs), rfl⟩
                · exact ⟨s, (hYZ s).mpr (Or.inr hs), rfl⟩⟩
    · rintro ⟨Y', Z', ⟨hY'd, hZ'd, hYZ'⟩, hY', hZ'⟩
      let Y : DomTeam V M :=
        { dom := X.dom, carrier := { s ∈ X.carrier | restrictAssign s A ∈ Y' },
          mem_dom := fun s hs ↦ X.mem_dom s hs.1 }
      let Z : DomTeam V M :=
        { dom := X.dom, carrier := { s ∈ X.carrier | restrictAssign s A ∈ Z' },
          mem_dom := fun s hs ↦ X.mem_dom s hs.1 }
      refine ⟨Y, Z, ⟨rfl, rfl, fun s ↦ ⟨fun hs ↦ ?_, by rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs⟩⟩,
        (ih₁ h₁).mpr (hY'.anti
          ⟨by simpa [Y] using hY'd.symm, by rintro _ ⟨s, ⟨_, h⟩, rfl⟩; exact h⟩),
        (ih₂ h₂).mpr (hZ'.anti
          ⟨by simpa [Z] using hZ'd.symm, by rintro _ ⟨s, ⟨_, h⟩, rfl⟩; exact h⟩)⟩
      rcases (hYZ' (restrictAssign s A)).mp ⟨s, hs, rfl⟩ with h1 | h2
      · exact Or.inl ⟨hs, h1⟩
      · exact Or.inr ⟨hs, h2⟩
  | ex x φ ih =>
    have hφ : φ.fv ⊆ insert x A := fun y hy ↦ by
      by_cases hyx : y = x
      · simp [hyx]
      · exact Finset.mem_insert_of_mem (hA (Finset.mem_erase.mpr ⟨hyx, hy⟩))
    simp only [depModels_ex_iff]
    constructor
    · rintro ⟨f, hf⟩
      have hf' := (ih hφ).mp hf
      classical
      let g : (V → Option M) → M := fun t ↦
        if ht : ∃ s ∈ X, t = restrictAssign s A then f (Classical.choose ht)
        else Classical.arbitrary M
      refine ⟨g, hf'.anti ⟨by
        rw [DomTeam.extendFun_dom, DomTeam.restrict_dom, DomTeam.restrict_dom,
          DomTeam.extendFun_dom, insert_inter_insert_self], ?_⟩⟩
      rintro u ⟨t, ht, rfl⟩
      have ht' : ∃ s ∈ X, t = restrictAssign s A := ht
      obtain ⟨hsX, hteq⟩ := Classical.choose_spec ht'
      refine ⟨Function.update (Classical.choose ht') x (some (f (Classical.choose ht'))),
        ⟨Classical.choose ht', hsX, rfl⟩, ?_⟩
      dsimp [g]
      split_ifs
      exact (congrArg (fun f₀ ↦ Function.update f₀ x _) hteq).trans
        (restrictAssign_update_insert (Classical.choose ht') A x _).symm
    · rintro ⟨g, hg⟩
      refine ⟨fun s ↦ g (restrictAssign s A), (ih hφ).mpr ?_⟩
      have heq : (X.extendFun x fun s ↦ g (restrictAssign s A)).restrict (insert x A) =
          (X.restrict A).extendFun x g := by
        ext t
        · rw [DomTeam.restrict_dom, DomTeam.extendFun_dom, DomTeam.extendFun_dom,
            DomTeam.restrict_dom, insert_inter_insert_self]
        · simp only [DomTeam.mem_restrict_iff, DomTeam.mem_extendFun_iff]
          exact ⟨by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
                    exact ⟨restrictAssign s A, ⟨s, hs, rfl⟩,
                      restrictAssign_update_insert s A x _⟩,
                 by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
                    exact ⟨Function.update s x (some (g (restrictAssign s A))), ⟨s, hs, rfl⟩,
                      (restrictAssign_update_insert s A x _).symm⟩⟩
      simpa [heq] using hg
  | all x φ ih =>
    have hφ : φ.fv ⊆ insert x A := fun y hy ↦ by
      by_cases hyx : y = x
      · simp [hyx]
      · exact Finset.mem_insert_of_mem (hA (Finset.mem_erase.mpr ⟨hyx, hy⟩))
    have heq : (X.extendUniv x).restrict (insert x A) = (X.restrict A).extendUniv x := by
      ext t
      · rw [DomTeam.restrict_dom, DomTeam.extendUniv_dom, DomTeam.extendUniv_dom,
          DomTeam.restrict_dom, insert_inter_insert_self]
      · simp only [DomTeam.mem_restrict_iff, DomTeam.mem_extendUniv_iff]
        exact ⟨by rintro ⟨_, ⟨s, hs, a, rfl⟩, rfl⟩
                  exact ⟨restrictAssign s A, ⟨s, hs, rfl⟩, a,
                    restrictAssign_update_insert s A x a⟩,
               by rintro ⟨_, ⟨s, hs, rfl⟩, a, rfl⟩
                  exact ⟨Function.update s x (some a), ⟨s, hs, a, rfl⟩,
                    (restrictAssign_update_insert s A x a).symm⟩⟩
    simp only [depModels_all_iff]
    rw [ih hφ, heq]

/-- Free-variable locality of dependence logic satisfaction. -/
theorem depModels_iff_restrict_fv [L.Structure M] [Nonempty M] [DecidableEq V]
    (X : DomTeam V M) (φ : DepFormula L V) :
    DepModels X φ ↔ DepModels (X.restrict φ.fv) φ :=
  depModels_iff_restrict Finset.Subset.rfl

/-- First-order formulas in dependence logic satisfy Guideline 1 flatness. -/
theorem depModels_ofFOFormula_iff_forall [L.Structure M] [Nonempty M] [DecidableEq V]
    (X : DomTeam V M) (φ : FOFormula L V) :
    DepModels X (.ofFOFormula φ) ↔ ∀ s ∈ X, φ.Realize (toTotal s) := by
  induction φ generalizing X with
  | lit ℓ => simp
  | and φ ψ ih₁ ih₂ =>
    simp only [DepFormula.ofFOFormula_and, depModels_and_iff, ih₁, ih₂, FOFormula.realize_and]
    exact ⟨fun ⟨h₁, h₂⟩ s hs ↦ ⟨h₁ s hs, h₂ s hs⟩,
      fun h ↦ ⟨fun s hs ↦ (h s hs).1, fun s hs ↦ (h s hs).2⟩⟩
  | or φ ψ ih₁ ih₂ =>
    simp only [DepFormula.ofFOFormula_or, depModels_or_iff, ih₁, ih₂, FOFormula.realize_or]
    constructor
    · rintro ⟨Y, Z, ⟨_, _, hYZ⟩, hY, hZ⟩ s hs
      rcases (hYZ s).mp hs with hYs | hZs
      · exact Or.inl (hY s hYs)
      · exact Or.inr (hZ s hZs)
    · intro h
      let Y : DomTeam V M :=
        { dom := X.dom, carrier := { s ∈ X.carrier | φ.Realize (toTotal s) },
          mem_dom := fun s hs ↦ X.mem_dom s hs.1 }
      let Z : DomTeam V M :=
        { dom := X.dom, carrier := { s ∈ X.carrier | ψ.Realize (toTotal s) },
          mem_dom := fun s hs ↦ X.mem_dom s hs.1 }
      refine ⟨Y, Z, ⟨rfl, rfl, fun s ↦ ⟨fun hs ↦ ?_, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩⟩,
        fun _ hs ↦ hs.2, fun _ hs ↦ hs.2⟩
      rcases h s hs with h₁ | h₂
      · exact Or.inl ⟨hs, h₁⟩
      · exact Or.inr ⟨hs, h₂⟩
  | ex x φ ih =>
    simp only [DepFormula.ofFOFormula_ex, depModels_ex_iff, ih, DomTeam.mem_extendFun_iff,
      FOFormula.realize_ex]
    constructor
    · rintro ⟨f, hf⟩ s hs
      exact ⟨f s, by simpa [toTotal_update] using hf _ ⟨s, hs, rfl⟩⟩
    · intro h
      classical
      refine ⟨fun s ↦ if hs : s ∈ X then Classical.choose (h s hs) else Classical.arbitrary M,
        ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      dsimp only
      split_ifs
      rw [toTotal_update]
      exact Classical.choose_spec (h s hs)
  | all x φ ih =>
    simp only [DepFormula.ofFOFormula_all, depModels_all_iff, ih, DomTeam.mem_extendUniv_iff,
      FOFormula.realize_all]
    constructor
    · intro h s hs a
      simpa [toTotal_update] using h _ ⟨s, hs, a, rfl⟩
    · rintro h _ ⟨s, hs, a, rfl⟩
      simpa [toTotal_update] using h s hs a

/-- Flatness equivalence with semantic denotation `φ.denot X.dom`. -/
theorem depModels_ofFOFormula_iff [L.Structure M] [Nonempty M] [DecidableEq V]
    (X : DomTeam V M) (φ : FOFormula L V) :
    DepModels X (.ofFOFormula φ) ↔ X ⊆ φ.denot X.dom := by
  rw [depModels_ofFOFormula_iff_forall, subset_domTeam_iff]
  simp only [FOFormula.denot_dom, FOFormula.mem_denot_iff, true_and]
  exact ⟨fun h s hs ↦ ⟨X.mem_dom s hs, h s hs⟩, fun h s hs ↦ (h s hs).2⟩

private lemma toTotal_mem_toFirstOrderTeam [Nonempty M] {X : DomTeam V M} {s : V → Option M}
    (hs : s ∈ X) : toTotal s ∈ X.toFirstOrderTeam :=
  ⟨s, hs, fun _ hv ↦ (some_getD_of_mem_dom (X.mem_dom s hs) hv (Classical.arbitrary M)).symm⟩

private lemma toTotal_eq_of_mem_dom [Nonempty M] {s : V → Option M} {f : V → M} {d : Finset V}
    (h : ∀ v ∈ d, s v = some (f v)) {v : V} (hv : v ∈ d) : toTotal s v = f v := by
  simp [h v hv]

/-- Bridge between variable dependence atoms in `DepModels` and `FirstOrder.Team.ModelsDep`. -/
theorem depModels_depAtom_vars_iff [L.Structure M] [Nonempty M] [DecidableEq V]
    {X : DomTeam V M} {n : ℕ} {xs : Fin n → V} {y : V}
    (hxs : ∀ i, xs i ∈ X.dom) (hy : y ∈ X.dom) :
    DepModels (L := L) X (.depAtom (Term.var ∘ xs) (.var y)) ↔
      X.toFirstOrderTeam.ModelsDep (List.ofFn xs) [y] := by
  rw [depModels_depAtom_iff]
  simp only [Function.comp_apply, Term.realize_var]
  constructor
  · intro h f hf f' hf' heq
    rcases hf with ⟨s, hs, hsf⟩
    rcases hf' with ⟨s', hs', hs'f⟩
    rw [evalTuple_eq_iff] at heq ⊢
    intro v hv
    rw [List.mem_singleton.mp hv, ← toTotal_eq_of_mem_dom hsf hy,
      ← toTotal_eq_of_mem_dom hs'f hy]
    refine h s hs s' hs' fun i ↦ ?_
    have h1 := heq (xs i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    rw [toTotal_eq_of_mem_dom hsf (hxs i), toTotal_eq_of_mem_dom hs'f (hxs i)]
    exact h1
  · intro h s hs s' hs' heq
    have hres := h (toTotal s) (toTotal_mem_toFirstOrderTeam hs)
      (toTotal s') (toTotal_mem_toFirstOrderTeam hs')
      (evalTuple_eq_iff.mpr fun v hv ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
        exact heq i)
    exact evalTuple_eq_iff.mp hres y (List.mem_singleton.mpr rfl)

/-- Conditional independence atom satisfaction `X ⊨_d y ⊥_x z`. -/
@[expose] def ModelsCondIndep (X : DomTeam V M) (x y z : List V) : Prop :=
  ∀ s ∈ X, ∀ s' ∈ X, (∀ v ∈ x, s v = s' v) →
    ∃ s₀ ∈ X, (∀ v ∈ x ++ z, s₀ v = s v) ∧ (∀ v ∈ x ++ y, s₀ v = s' v)

lemma modelsCondIndep_def (X : DomTeam V M) (x y z : List V) :
    ModelsCondIndep X x y z ↔
      ∀ s ∈ X, ∀ s' ∈ X, (∀ v ∈ x, s v = s' v) →
        ∃ s₀ ∈ X, (∀ v ∈ x ++ z, s₀ v = s v) ∧ (∀ v ∈ x ++ y, s₀ v = s' v) := Iff.rfl

/-- Bridge between unconditional independence `ModelsCondIndep X [] y z` and
`FirstOrder.Team.ModelsIndep y z`. -/
theorem modelsCondIndep_nil_iff [DecidableEq V] {X : DomTeam V M} {y z : List V}
    (hdom : (y ++ z).toFinset ⊆ X.dom) :
    ModelsCondIndep X [] y z ↔ X.toFirstOrderTeam.ModelsIndep y z := by
  rw [modelsCondIndep_def]
  constructor
  · intro h f hf f' hf'
    rcases hf with ⟨s, hs, hsf⟩
    rcases hf' with ⟨s', hs', hs'f⟩
    obtain ⟨s₀, hs₀, hz, hy⟩ := h s' hs' s hs fun _ hv ↦ False.elim (List.not_mem_nil hv)
    refine ⟨fun v ↦ (s₀ v).getD (f v), ⟨s₀, hs₀, fun v hv ↦
      (some_getD_of_mem_dom (X.mem_dom s₀ hs₀) hv (f v)).symm⟩,
      evalTuple_eq_iff.mpr fun v hvy ↦ ?_, evalTuple_eq_iff.mpr fun v hvz ↦ ?_⟩
    · have hvX : v ∈ X.dom := hdom (List.mem_toFinset.mpr (List.mem_append_left z hvy))
      exact Option.some.inj ((some_getD_of_mem_dom (X.mem_dom s₀ hs₀) hvX (f v)).trans
        ((hy v (by simpa using hvy)).trans (hsf v hvX)))
    · have hvX : v ∈ X.dom := hdom (List.mem_toFinset.mpr (List.mem_append_right y hvz))
      exact Option.some.inj ((some_getD_of_mem_dom (X.mem_dom s₀ hs₀) hvX (f v)).trans
        ((hz v (by simpa using hvz)).trans (hs'f v hvX)))
  · intro h s hs s' hs' _
    by_cases hne : X.dom.Nonempty
    · obtain ⟨w, hw⟩ := hne
      obtain ⟨a, _⟩ := Option.isSome_iff_exists.mp ((X.mem_dom s hs w).mpr hw)
      let f : V → M := fun v ↦ (s v).getD a
      let f' : V → M := fun v ↦ (s' v).getD a
      have hf : f ∈ X.toFirstOrderTeam :=
        ⟨s, hs, fun v hv ↦ (some_getD_of_mem_dom (X.mem_dom s hs) hv a).symm⟩
      have hf' : f' ∈ X.toFirstOrderTeam :=
        ⟨s', hs', fun v hv ↦ (some_getD_of_mem_dom (X.mem_dom s' hs') hv a).symm⟩
      obtain ⟨f'', ⟨s₀, hs₀, hs₀f''⟩, hf''y, hf''z⟩ := h f' hf' f hf
      rw [evalTuple_eq_iff] at hf''y hf''z
      refine ⟨s₀, hs₀, fun v hvz ↦ ?_, fun v hvy ↦ ?_⟩
      · have hvz' : v ∈ z := by simpa using hvz
        have hvX : v ∈ X.dom := hdom (List.mem_toFinset.mpr (List.mem_append_right y hvz'))
        rw [hs₀f'' v hvX, hf''z v hvz']
        exact some_getD_of_mem_dom (X.mem_dom s hs) hvX a
      · have hvy' : v ∈ y := by simpa using hvy
        have hvX : v ∈ X.dom := hdom (List.mem_toFinset.mpr (List.mem_append_left z hvy'))
        rw [hs₀f'' v hvX, hf''y v hvy']
        exact some_getD_of_mem_dom (X.mem_dom s' hs') hvX a
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hyz : (y ++ z).toFinset = ∅ := Finset.subset_empty.mp (hne ▸ hdom)
      have hy_nil : y = [] := List.eq_nil_iff_forall_not_mem.mpr fun v hv ↦ by
        have : v ∈ (y ++ z).toFinset := List.mem_toFinset.mpr (List.mem_append_left z hv)
        simp [hyz] at this
      have hz_nil : z = [] := List.eq_nil_iff_forall_not_mem.mpr fun v hv ↦ by
        have : v ∈ (y ++ z).toFinset := List.mem_toFinset.mpr (List.mem_append_right y hv)
        simp [hyz] at this
      subst hy_nil; subst hz_nil
      exact ⟨s, hs, by simp, by simp⟩

lemma DomTeam.teamExList_dom_eq [DecidableEq V] (xs : List V) (X : DomTeam V M) :
    (X.teamExList xs).dom = X.dom \ xs.toFinset := by
  rw [DomTeam.teamExList_dom]
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, List.toFinset_cons]; rw [ih, Finset.sdiff_insert]

lemma DomTeam.extendUnivList_dom_eq [DecidableEq V] (xs : List V) (X : DomTeam V M) :
    (X.extendUnivList xs).dom = X.dom ∪ xs.toFinset := by
  rw [DomTeam.extendUnivList_dom]
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, List.toFinset_cons]; rw [ih, Finset.union_insert]

lemma DomTeam.mem_teamExList_iff [DecidableEq V] {xs : List V} {X : DomTeam V M}
    {t : V → Option M} :
    t ∈ X.teamExList xs ↔
      HasDom t (X.dom \ xs.toFinset) ∧ ∃ s ∈ X, ∀ v ∈ X.dom \ xs.toFinset, t v = s v := by
  induction xs generalizing t with
  | nil =>
    simp only [DomTeam.teamExList_nil, List.toFinset_nil, Finset.sdiff_empty]
    exact ⟨fun ht ↦ ⟨X.mem_dom t ht, t, ht, fun _ _ ↦ rfl⟩,
      fun ⟨ht, s, hs, hts⟩ ↦ eq_of_agree_on_dom ht (X.mem_dom s hs) hts ▸ hs⟩
  | cons w ws ih =>
    simp only [DomTeam.teamExList_cons, List.toFinset_cons]
    by_cases hw : w ∈ (X.teamExList ws).dom
    · rw [DomTeam.mem_teamEx_iff_of_mem hw, DomTeam.teamExList_dom_eq, Finset.sdiff_insert]
      have hwX : w ∈ X.dom \ ws.toFinset := by rwa [DomTeam.teamExList_dom_eq] at hw
      constructor
      · rintro ⟨htdom, a, ha⟩
        obtain ⟨_, s, hs, hts⟩ := ih.mp ha
        refine ⟨htdom, s, hs, fun v hv ↦ ?_⟩
        rw [Finset.mem_erase] at hv
        simpa [Function.update_of_ne hv.1] using hts v hv.2
      · rintro ⟨htdom, s, hs, hts⟩
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
          ((X.mem_dom s hs w).mpr (Finset.mem_sdiff.mp hwX).1)
        refine ⟨htdom, a, ih.mpr ⟨fun y ↦ ?_, s, hs, fun v hv ↦ ?_⟩⟩
        · by_cases hy : y = w
          · subst hy; simp [hwX]
          · simp [hy, htdom y, Finset.mem_erase]
        · by_cases hvw : v = w
          · subst hvw; simp [ha]
          · rw [Function.update_of_ne hvw]; exact hts v (Finset.mem_erase.mpr ⟨hvw, hv⟩)
    · rw [DomTeam.teamEx_of_notMem hw, ih]
      have hw' : w ∉ X.dom \ ws.toFinset := by rwa [DomTeam.teamExList_dom_eq] at hw
      rw [Finset.sdiff_insert, Finset.erase_eq_self.mpr hw']

lemma DomTeam.mem_extendUnivList_iff [DecidableEq V] {xs : List V} {Y : DomTeam V M}
    {s₁ : V → Option M} :
    s₁ ∈ Y.extendUnivList xs ↔
      HasDom s₁ (Y.dom ∪ xs.toFinset) ∧ ∃ t ∈ Y, ∀ v ∈ Y.dom \ xs.toFinset, s₁ v = t v := by
  induction xs generalizing s₁ with
  | nil =>
    simp only [DomTeam.extendUnivList_nil, List.toFinset_nil, Finset.union_empty,
      Finset.sdiff_empty]
    exact ⟨fun hs₁ ↦ ⟨Y.mem_dom s₁ hs₁, s₁, hs₁, fun _ _ ↦ rfl⟩,
      fun ⟨hs₁, t, ht, heq⟩ ↦ eq_of_agree_on_dom hs₁ (Y.mem_dom t ht) heq ▸ ht⟩
  | cons w ws ih =>
    simp only [DomTeam.extendUnivList_cons, DomTeam.mem_extendUniv_iff, List.toFinset_cons,
      Finset.union_insert, Finset.sdiff_insert]
    constructor
    · rintro ⟨u, hu, a, rfl⟩
      obtain ⟨hudom, t, ht, hut⟩ := ih.mp hu
      refine ⟨fun v ↦ ?_, t, ht, fun v hv ↦ ?_⟩
      · by_cases hvw : v = w <;> simp [hvw, hudom v]
      · rw [Finset.mem_erase] at hv
        rw [Function.update_of_ne hv.1]
        exact hut v hv.2
    · rintro ⟨hs₁, t, ht, heq⟩
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
        ((hs₁ w).mpr (Finset.mem_insert_self w _))
      have hupd : ∀ u : V → Option M, (∀ v ≠ w, u v = s₁ v) →
          s₁ = Function.update u w (some a) := fun u hu ↦ by
        funext v; by_cases hvw : v = w
        · subst hvw; simp [ha]
        · simp [hvw, hu v hvw]
      by_cases hw : w ∈ Y.dom \ ws.toFinset
      · refine ⟨Function.update s₁ w (t w), ih.mpr ⟨fun v ↦ ?_, t, ht, fun v hv ↦ ?_⟩, a,
          hupd _ fun v hv ↦ Function.update_of_ne hv _ _⟩
        · by_cases hvw : v = w
          · rw [hvw]; simp [(Finset.mem_sdiff.mp hw).1,
              (Y.mem_dom t ht w).mpr (Finset.mem_sdiff.mp hw).1]
          · simp [hvw, hs₁ v]
        · by_cases hvw : v = w
          · rw [hvw]; simp
          · rw [Function.update_of_ne hvw]; exact heq v (Finset.mem_erase.mpr ⟨hvw, hv⟩)
      · by_cases hw' : w ∈ Y.dom ∪ ws.toFinset
        · refine ⟨s₁, ih.mpr ⟨fun v ↦ ?_, t, ht, fun v hv ↦ ?_⟩, a, hupd _ fun _ _ ↦ rfl⟩
          · by_cases hvw : v = w
            · rw [hvw]; exact ⟨fun _ ↦ hw', fun _ ↦ (hs₁ w).mpr (Finset.mem_insert_self w _)⟩
            · simp [hvw, hs₁ v]
          · exact heq v (Finset.mem_erase.mpr ⟨fun h ↦ hw (h ▸ hv), hv⟩)
        · refine ⟨Function.update s₁ w none, ih.mpr ⟨fun v ↦ ?_, t, ht, fun v hv ↦ ?_⟩, a,
            hupd _ fun v hv ↦ Function.update_of_ne hv _ _⟩
          · by_cases hvw : v = w
            · rw [hvw]; simp [hw']
            · simp [hvw, hs₁ v]
          · have hvw : v ≠ w := fun h ↦ hw (h ▸ hv)
            rw [Function.update_of_ne hvw]; exact heq v (Finset.mem_erase.mpr ⟨hvw, hv⟩)

lemma DomTeam.mem_extendUnivList_teamExList_iff [DecidableEq V] {xs : List V} {X : DomTeam V M}
    {s₁ : V → Option M} :
    s₁ ∈ (X.teamExList xs).extendUnivList xs ↔
      HasDom s₁ (X.dom ∪ xs.toFinset) ∧ ∃ s ∈ X, ∀ v ∈ X.dom \ xs.toFinset, s₁ v = s v := by
  rw [DomTeam.mem_extendUnivList_iff, DomTeam.teamExList_dom_eq, Finset.sdiff_union_self_eq_union,
    Finset.sdiff_idem]
  constructor
  · rintro ⟨hs₁, t, ht, hst⟩
    obtain ⟨_, s, hs, hts⟩ := DomTeam.mem_teamExList_iff.mp ht
    exact ⟨hs₁, s, hs, fun v hv ↦ (hst v hv).trans (hts v hv)⟩
  · rintro ⟨hs₁, s, hs, hss₁⟩
    refine ⟨hs₁, restrictAssign s (X.dom \ xs.toFinset), DomTeam.mem_teamExList_iff.mpr
      ⟨?_, s, hs, fun v hv ↦ by simp [hv]⟩, fun v hv ↦ by simp [hv, hss₁ v hv]⟩
    simpa [Finset.inter_eq_right.mpr Finset.sdiff_subset] using
      hasDom_restrictAssign (X.mem_dom s hs) (X.dom \ xs.toFinset)

lemma DomTeam.teamExList_extendUnivList_dom_of_subset [DecidableEq V] {xs : List V}
    {X : DomTeam V M} (hsub : xs.toFinset ⊆ X.dom) :
    ((X.teamExList xs).extendUnivList xs).dom = X.dom := by
  rw [DomTeam.extendUnivList_dom_eq, DomTeam.teamExList_dom_eq, Finset.sdiff_union_self_eq_union,
    Finset.union_eq_left.mpr hsub]

private lemma sdiff_eq_union_of_partition [DecidableEq V] {x y z d : Finset V}
    (hxz : Disjoint x z) (hyz : Disjoint y z) (hdom : x ∪ y ∪ z = d) :
    d \ z = x ∪ y := by
  ext v
  simp only [Finset.mem_sdiff, ← hdom, Finset.mem_union]
  constructor
  · rintro ⟨(hvx | hvy) | hvz, hnvz⟩
    · exact Or.inl hvx
    · exact Or.inr hvy
    · exact False.elim (hnvz hvz)
  · rintro (hvx | hvy)
    · exact ⟨Or.inl (Or.inl hvx), Finset.disjoint_left.mp hxz hvx⟩
    · exact ⟨Or.inl (Or.inr hvy), Finset.disjoint_left.mp hyz hvy⟩

/-- Intersection characterization of conditional independence (`X.IsInter X_z X_y`). -/
theorem modelsCondIndep_iff_isInter_extendUniv [DecidableEq V] {X : DomTeam V M}
    {x y z : List V}
    (hxy : Disjoint x.toFinset y.toFinset)
    (hxz : Disjoint x.toFinset z.toFinset)
    (hyz : Disjoint y.toFinset z.toFinset)
    (hdom : x.toFinset ∪ y.toFinset ∪ z.toFinset = X.dom) :
    ModelsCondIndep X x y z ↔
      X.IsInter ((X.teamExList z).extendUnivList z) ((X.teamExList y).extendUnivList y) := by
  have hzsub : z.toFinset ⊆ X.dom := by rw [← hdom]; exact Finset.subset_union_right
  have hysub : y.toFinset ⊆ X.dom := by
    rw [← hdom]; exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hsz : X.dom \ z.toFinset = x.toFinset ∪ y.toFinset :=
    sdiff_eq_union_of_partition hxz hyz hdom
  have hsy : X.dom \ y.toFinset = x.toFinset ∪ z.toFinset :=
    sdiff_eq_union_of_partition hxy hyz.symm (by rw [← hdom]; ext v; simp; tauto)
  have hdomZ := DomTeam.teamExList_extendUnivList_dom_of_subset (X := X) hzsub
  have hdomY := DomTeam.teamExList_extendUnivList_dom_of_subset (X := X) hysub
  rw [DomTeam.isInter_def]
  constructor
  · intro hci
    refine ⟨hdomZ, hdomY, fun s₁ ↦ ⟨fun hs₁ ↦ ⟨?_, ?_⟩, ?_⟩⟩
    · exact DomTeam.mem_extendUnivList_teamExList_iff.mpr
        ⟨by simpa [hzsub] using X.mem_dom s₁ hs₁, s₁, hs₁, fun _ _ ↦ rfl⟩
    · exact DomTeam.mem_extendUnivList_teamExList_iff.mpr
        ⟨by simpa [hysub] using X.mem_dom s₁ hs₁, s₁, hs₁, fun _ _ ↦ rfl⟩
    · rintro ⟨hz₁, hy₁⟩
      rw [DomTeam.mem_extendUnivList_teamExList_iff, Finset.union_eq_left.mpr hzsub, hsz] at hz₁
      rw [DomTeam.mem_extendUnivList_teamExList_iff, Finset.union_eq_left.mpr hysub, hsy] at hy₁
      rcases hz₁ with ⟨hs₁dom, s, hs, hs₁s⟩
      rcases hy₁ with ⟨_, s', hs', hs₁s'⟩
      have hxeq : ∀ v ∈ x, s' v = s v := fun v hv ↦ by
        have hvx : v ∈ x.toFinset := List.mem_toFinset.mpr hv
        rw [← hs₁s' v (Finset.mem_union_left _ hvx), hs₁s v (Finset.mem_union_left _ hvx)]
      obtain ⟨s₀, hs₀, hs₀z, hs₀y⟩ := hci s' hs' s hs hxeq
      have heq : s₁ = s₀ := eq_of_agree_on_dom hs₁dom (X.mem_dom s₀ hs₀) fun v hv ↦ by
        rw [← hdom] at hv
        rcases Finset.mem_union.mp hv with hvxy | hvz
        · rcases Finset.mem_union.mp hvxy with hvx | hvy
          · rw [hs₁s v (Finset.mem_union_left _ hvx),
              hs₀y v (List.mem_append_left _ (List.mem_toFinset.mp hvx))]
          · rw [hs₁s v (Finset.mem_union_right _ hvy),
              hs₀y v (List.mem_append_right _ (List.mem_toFinset.mp hvy))]
        · rw [hs₁s' v (Finset.mem_union_right _ hvz),
            hs₀z v (List.mem_append_right _ (List.mem_toFinset.mp hvz))]
      rwa [heq]
  · rintro ⟨_, _, hinter⟩ s hs s' hs' hxeq
    let s₀ : V → Option M := fun v ↦
      if v ∈ x ++ z then s v else if v ∈ y then s' v else none
    have hs₀dom : HasDom s₀ X.dom := fun v ↦ by
      dsimp [s₀]
      rw [← hdom]
      split_ifs with hvxz hvy
      · have hvX : v ∈ x.toFinset ∪ y.toFinset ∪ z.toFinset := by
          simp only [Finset.mem_union, List.mem_toFinset]
          rcases List.mem_append.mp hvxz with h | h <;> tauto
        exact iff_of_true ((X.mem_dom s hs v).mpr (hdom ▸ hvX)) hvX
      · have hvX : v ∈ x.toFinset ∪ y.toFinset ∪ z.toFinset := by
          simp only [Finset.mem_union, List.mem_toFinset]; tauto
        exact iff_of_true ((X.mem_dom s' hs' v).mpr (hdom ▸ hvX)) hvX
      · simp only [Option.isSome_none, Bool.false_eq_true, Finset.mem_union, List.mem_toFinset,
          false_iff]
        rintro ((h | h) | h)
        · exact hvxz (List.mem_append_left _ h)
        · exact hvy h
        · exact hvxz (List.mem_append_right _ h)
    have hs₀xz : ∀ v ∈ x ++ z, s₀ v = s v := fun v hv ↦ by
      dsimp [s₀]; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hv)
    have hs₀xy : ∀ v ∈ x ++ y, s₀ v = s' v := fun v hv ↦ by
      rcases List.mem_append.mp hv with hvx | hvy
      · dsimp [s₀]
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (List.mem_append_left z hvx))]
        exact hxeq v hvx
      · have hnvx : v ∉ x := fun h ↦ Finset.disjoint_left.mp hxy (List.mem_toFinset.mpr h)
          (List.mem_toFinset.mpr hvy)
        have hnvz : v ∉ z := fun h ↦ Finset.disjoint_left.mp hyz (List.mem_toFinset.mpr hvy)
          (List.mem_toFinset.mpr h)
        have hnvxz : v ∉ x ++ z := fun h ↦ (List.mem_append.mp h).elim hnvx hnvz
        dsimp [s₀]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnvxz h),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hvy)]
    have hs₀Z : s₀ ∈ (X.teamExList z).extendUnivList z := by
      rw [DomTeam.mem_extendUnivList_teamExList_iff, Finset.union_eq_left.mpr hzsub, hsz]
      refine ⟨hs₀dom, s', hs', fun v hv ↦ ?_⟩
      rcases Finset.mem_union.mp hv with hvx | hvy
      · exact hs₀xy v (List.mem_append_left _ (List.mem_toFinset.mp hvx))
      · exact hs₀xy v (List.mem_append_right _ (List.mem_toFinset.mp hvy))
    have hs₀Y : s₀ ∈ (X.teamExList y).extendUnivList y := by
      rw [DomTeam.mem_extendUnivList_teamExList_iff, Finset.union_eq_left.mpr hysub, hsy]
      refine ⟨hs₀dom, s, hs, fun v hv ↦ ?_⟩
      rcases Finset.mem_union.mp hv with hvx | hvz
      · exact hs₀xz v (List.mem_append_left _ (List.mem_toFinset.mp hvx))
      · exact hs₀xz v (List.mem_append_right _ (List.mem_toFinset.mp hvz))
    exact ⟨s₀, (hinter s₀).mpr ⟨hs₀Z, hs₀Y⟩, hs₀xz, hs₀xy⟩

/-- Equation characterization `X = X_{z̄} ∩ X_{ȳ}` of conditional independence. -/
theorem modelsCondIndep_iff_inter_extendUniv [DecidableEq V] {X : DomTeam V M}
    {x y z : List V}
    (hxy : Disjoint x.toFinset y.toFinset)
    (hxz : Disjoint x.toFinset z.toFinset)
    (hyz : Disjoint y.toFinset z.toFinset)
    (hdom : x.toFinset ∪ y.toFinset ∪ z.toFinset = X.dom) :
    ModelsCondIndep X x y z ↔
      X = DomTeam.inter ((X.teamExList z).extendUnivList z)
        ((X.teamExList y).extendUnivList y)
        (by
          have hzsub : z.toFinset ⊆ X.dom := by rw [← hdom]; exact Finset.subset_union_right
          have hysub : y.toFinset ⊆ X.dom := by
            rw [← hdom]
            exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
          exact (DomTeam.teamExList_extendUnivList_dom_of_subset (X := X) hzsub).trans
            (DomTeam.teamExList_extendUnivList_dom_of_subset (X := X) hysub).symm) := by
  have hzsub : z.toFinset ⊆ X.dom := by rw [← hdom]; exact Finset.subset_union_right
  have hysub : y.toFinset ⊆ X.dom := by
    rw [← hdom]; exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hdomZ := DomTeam.teamExList_extendUnivList_dom_of_subset (X := X) hzsub
  have hdomY := DomTeam.teamExList_extendUnivList_dom_of_subset (X := X) hysub
  have hdom_zy : ((X.teamExList z).extendUnivList z).dom =
      ((X.teamExList y).extendUnivList y).dom := hdomZ.trans hdomY.symm
  rw [modelsCondIndep_iff_isInter_extendUniv hxy hxz hyz hdom, DomTeam.isInter_def]
  constructor
  · rintro ⟨hZ, _, hmem⟩
    exact DomTeam.ext hZ.symm fun s ↦ by simp [hmem s]
  · intro h
    have hmem : ∀ s, s ∈ X ↔
        s ∈ DomTeam.inter ((X.teamExList z).extendUnivList z)
          ((X.teamExList y).extendUnivList y) hdom_zy := fun s ↦ by
      conv_lhs => rw [h]
    exact ⟨hdomZ, hdomY, fun s ↦ by simpa [DomTeam.mem_inter_iff] using hmem s⟩

private lemma teamExList_eval_eq_of_notMem [DecidableEq V] {X : DomTeam V M} {w S : List V}
    (hw : Disjoint w.toFinset S.toFinset) :
    ∀ {t s : V → Option M}, HasDom t (X.dom \ w.toFinset) → s ∈ X →
      (∀ v ∈ X.dom \ w.toFinset, t v = s v) → ∀ v ∈ S, t v = s v := by
  intro t s ht hs hts v hv
  by_cases hvX : v ∈ X.dom
  · exact hts v (Finset.mem_sdiff.mpr ⟨hvX,
      Finset.disjoint_right.mp hw (List.mem_toFinset.mpr hv)⟩)
  · rw [none_of_notMem_dom ht fun h ↦ hvX (Finset.sdiff_subset h),
      none_of_notMem_dom (X.mem_dom s hs) hvX]

/-- Eliminating disjoint variables `w` preserves conditional independence. -/
theorem modelsCondIndep_teamExList_iff [DecidableEq V] {X : DomTeam V M} {w x y z : List V}
    (hw : Disjoint w.toFinset (x.toFinset ∪ y.toFinset ∪ z.toFinset)) :
    ModelsCondIndep X x y z ↔ ModelsCondIndep (X.teamExList w) x y z := by
  have hwxyz : Disjoint w.toFinset (x ++ y ++ z).toFinset := by
    simpa [List.toFinset_append, Finset.union_assoc] using hw
  have hagree : ∀ s : V → Option M, s ∈ X → ∀ v ∈ x ++ y ++ z,
      restrictAssign s (X.dom \ w.toFinset) v = s v := fun s hs v hv ↦ by
    have hdom_res : HasDom (restrictAssign s (X.dom \ w.toFinset)) (X.dom \ w.toFinset) := by
      simpa [Finset.inter_eq_right.mpr Finset.sdiff_subset] using
        hasDom_restrictAssign (X.mem_dom s hs) (X.dom \ w.toFinset)
    exact teamExList_eval_eq_of_notMem hwxyz hdom_res hs (fun _ h ↦ by simp [h]) v hv
  have hmem_res : ∀ s ∈ X, restrictAssign s (X.dom \ w.toFinset) ∈ X.teamExList w :=
    fun s hs ↦ DomTeam.mem_teamExList_iff.mpr
      ⟨by simpa [Finset.inter_eq_right.mpr Finset.sdiff_subset] using
        hasDom_restrictAssign (X.mem_dom s hs) (X.dom \ w.toFinset), s, hs,
        fun _ hv ↦ by simp [hv]⟩
  have hmem_xyz_xz : ∀ v ∈ x ++ z, v ∈ x ++ y ++ z := fun v hv ↦ by
    rcases List.mem_append.mp hv with hvx | hvz
    · exact List.mem_append_left _ (List.mem_append_left _ hvx)
    · exact List.mem_append_right _ hvz
  constructor
  · intro hci t ht t' ht' hxeq
    obtain ⟨htdom, s, hs, hts⟩ := DomTeam.mem_teamExList_iff.mp ht
    obtain ⟨ht'dom, s', hs', ht's'⟩ := DomTeam.mem_teamExList_iff.mp ht'
    have hts_xyz := teamExList_eval_eq_of_notMem hwxyz htdom hs hts
    have ht's'_xyz := teamExList_eval_eq_of_notMem hwxyz ht'dom hs' ht's'
    have hseq : ∀ v ∈ x, s v = s' v := fun v hv ↦ by
      have hv1 := List.mem_append_left z (List.mem_append_left y hv)
      rw [← hts_xyz v hv1, ← ht's'_xyz v hv1, hxeq v hv]
    obtain ⟨s₀, hs₀, hs₀z, hs₀y⟩ := hci s hs s' hs' hseq
    refine ⟨restrictAssign s₀ (X.dom \ w.toFinset), hmem_res s₀ hs₀,
      fun v hv ↦ by
        rw [hagree s₀ hs₀ v (hmem_xyz_xz v hv), hs₀z v hv, hts_xyz v (hmem_xyz_xz v hv)],
      fun v hv ↦ by
        rw [hagree s₀ hs₀ v (List.mem_append_left _ hv), hs₀y v hv,
          ht's'_xyz v (List.mem_append_left _ hv)]⟩
  · intro hci s hs s' hs' hxeq
    have hseq : ∀ v ∈ x, restrictAssign s (X.dom \ w.toFinset) v =
        restrictAssign s' (X.dom \ w.toFinset) v := fun v hv ↦ by
      have hv1 := List.mem_append_left z (List.mem_append_left y hv)
      rw [hagree s hs v hv1, hagree s' hs' v hv1, hxeq v hv]
    obtain ⟨t₀, ht₀, ht₀z, ht₀y⟩ := hci _ (hmem_res s hs) _ (hmem_res s' hs') hseq
    obtain ⟨ht₀dom, s₀, hs₀, ht₀s₀⟩ := DomTeam.mem_teamExList_iff.mp ht₀
    have ht₀s₀_xyz := teamExList_eval_eq_of_notMem hwxyz ht₀dom hs₀ ht₀s₀
    refine ⟨s₀, hs₀,
      fun v hv ↦ by
        rw [← ht₀s₀_xyz v (hmem_xyz_xz v hv), ht₀z v hv, hagree s hs v (hmem_xyz_xz v hv)],
      fun v hv ↦ by
        rw [← ht₀s₀_xyz v (List.mem_append_left _ hv), ht₀y v hv,
          hagree s' hs' v (List.mem_append_left _ hv)]⟩

end

end Papers.arxiv_2404_17295
