module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Sabelli, "A topological reading of
   inductive and coinductive definitions in Dependent Type Theory", arXiv:2404.03494,
   https://arxiv.org/abs/2404.03494. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.ZFC.PSet
public import Papers.arxiv_2404_03494.MLTTContainers

/-!
# Foundational Compatibility of (Co)Inductive Definitions and Non-Vacuity Witnesses

This module formalizes Section 2 and Section 5 (`\label{compsec}`, `Corollary 2`) of Pietro
Sabelli, *A topological reading of inductive and coinductive definitions
in Dependent Type Theory* (`arXiv:2404.03494`), establishing compatibility of the Minimalist
Foundation extended with inductive and coinductive predicates across `MLTT_0 + W`, `HoTT`
(h-propositions), `MLTT_0 + W + funext + K`, `CIC`, `T_Topos`, and `CZF` (instantiated on
Aczel's `PSet`), together with concrete non-degenerate witnesses on `ℕ`.

## Main declarations

- `Papers.arxiv_2404_03494.natEquivListUnit`: encoding of `ℕ` via `List Unit` in `\mathbf{eMF}`
  (Section 2, lines 169–176).
- `Papers.arxiv_2404_03494.IMFIndModel`, `Papers.arxiv_2404_03494.IMFCIndModel`,
  `Papers.arxiv_2404_03494.EMFCIndModel`: model structures validating the formation,
  introduction, elimination, and computation rules of `\mathbf{iMF}_{\mathsf{ind}}`,
  `\mathbf{iMF}_{\mathsf{cind}}`, and `\mathbf{eMF}_{\mathsf{cind}}`.
- `Papers.arxiv_2404_03494.iMF_ind_compatible_MLTT_W`,
  `Papers.arxiv_2404_03494.iMF_ind_compatible_HoTT`,
  `Papers.arxiv_2404_03494.iMF_cind_compatible_MLTT_W_funext_K`,
  `Papers.arxiv_2404_03494.iMF_cind_compatible_CIC`,
  `Papers.arxiv_2404_03494.eMF_cind_compatible_Topos`,
  `Papers.arxiv_2404_03494.eMF_cind_compatible_CZF_PSet`: the seven compatibility results of
  `Corollary 2`.
- `Papers.arxiv_2404_03494.evenRuleSet`,
  `Papers.arxiv_2404_03494.two_mem_evenRuleSet_eInd`,
  `Papers.arxiv_2404_03494.one_not_mem_evenRuleSet_eInd`,
  `Papers.arxiv_2404_03494.one_mem_evenRuleSet_eCoInd`: concrete intended-domain witnesses
  confirming non-vacuity and sharpness of the inductive/coinductive constructions.

## Source correspondence

- `main.tex` (Sections 2 and 5):
  - Section 2 (`\label{comp}`, lines 169–176): `natEquivListUnit`.
  - Section 5 (`Corollary 2`, items 1–7):
    - Item 1 (`\mathbf{iMF}_{\mathsf{ind}}` in `\mathbf{MLTT_0} + \mathsf{W}`):
      `iMF_ind_compatible_MLTT_W`.
    - Item 2 (`\mathbf{iMF}_{\mathsf{ind}}` in `\mathbf{HoTT}`): `iMF_ind_compatible_HoTT`.
    - Item 3 (`\mathbf{iMF}_{\mathsf{cind}}` in `\mathbf{MLTT_0} + \mathsf{W} + \mathsf{funext} +
      \mathsf{K}`): `iMF_cind_compatible_MLTT_W_funext_K`.
    - Item 4 (`\mathbf{iMF}_{\mathsf{cind}}` in `\mathbf{CIC}`): `iMF_cind_compatible_CIC`.
    - Item 5 (`\mathbf{eMF}_{\mathsf{cind}}` in `\mathcal{T}_{\mathbf{Topos}}`):
      `eMF_cind_compatible_Topos`.
    - Items 6–7 (`\mathbf{eMF}_{\mathsf{ind}}` in `\mathbf{CZF} + \mathsf{REA}` and
      `\mathbf{eMF}_{\mathsf{cind}}` in `\mathbf{CZF} + \mathsf{RRS}\text{-}\bigcup\mathsf{REA}`):
      `eMF_cind_compatible_CZF`, `eMF_cind_compatible_CZF_PSet`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v w z z'

namespace Papers.arxiv_2404_03494

open PaperLib (DWType)

section PreliminariesNatEncoding

/-- Encoding of the natural numbers `ℕ` via `List Unit` (`Section 2`, lines 169–176): `0` is
represented by `[]` and `n + 1` by `() :: l`. -/
def natEquivListUnit : ℕ ≃ List Unit where
  toFun n := List.replicate n ()
  invFun l := l.length
  left_inv n := List.length_replicate
  right_inv l := by
    induction l with
    | nil => rfl
    | cons u xs ih =>
      cases u
      simp [List.replicate_succ, ih]

@[simp, grind =]
theorem natEquivListUnit_zero : natEquivListUnit 0 = [] :=
  rfl

@[simp, grind =]
theorem natEquivListUnit_succ (n : ℕ) :
    natEquivListUnit (n + 1) = () :: natEquivListUnit n := by
  simp [natEquivListUnit, List.replicate_succ]

end PreliminariesNatEncoding

section CompatibilityModels

/-- Interpretation structure validating the rules `\textsf{F-Ind}`, `\textsf{I-Ind}`,
`\textsf{E-Ind}`, and `\textsf{C-Ind}` of `\mathbf{iMF}_{\mathsf{ind}}` over a carrier `A`. -/
structure IMFIndModel {A : Type u} (R : PRuleSet.{u, v, w} A) where
  /-- Carrier family `Ind(a)` interpreting `\mathsf{Ind}_{I,C}(a)`. -/
  Ind : A → Type z
  /-- Introduction term `\mathsf{ind}(a, i, p)`. -/
  ind : ∀ (a : A) (i : R.I a), (∀ x : A, R.C a i x → Ind x) → Ind a
  /-- Eliminator `\mathsf{El_{Ind}}(a, p, c)` into an admissible motive family `P : A → Type z'`. -/
  el : ∀ (P : A → Type z'), (∀ x : A, Subsingleton (P x)) →
    (∀ (x : A) (y : R.I x), (∀ u : A, R.C x y u → P u) → P x) →
    ∀ a : A, Ind a → P a
  /-- Computation rule `\textsf{C-Ind}` for `el` applied to `ind`. -/
  el_ind : ∀ (P : A → Type z') (hadm : ∀ x : A, Subsingleton (P x))
    (c : ∀ (x : A) (y : R.I x), (∀ u : A, R.C x y u → P u) → P x)
    (a : A) (i : R.I a) (p : ∀ x : A, R.C a i x → Ind x),
    el P hadm c a (ind a i p) = c a i (fun u q ↦ el P hadm c u (p u q))

/-- Interpretation structure validating `\mathbf{iMF}_{\mathsf{cind}}` (both inductive and
coinductive predicates) over a carrier `A`. -/
structure IMFCIndModel {A : Type u} (R : PRuleSet.{u, v, w} A) extends
    IMFIndModel.{u, v, w, z, z'} R where
  /-- Carrier family `CoInd(a)` interpreting `\mathsf{CoInd}_{I,C}(a)`. -/
  CoInd : A → Type z
  /-- Destructor `\mathsf{des}(a, i, p)`. -/
  des : ∀ {a : A} (i : R.I a), CoInd a → Σ x : A, R.C a i x × CoInd x
  /-- Coiterator `\mathsf{coind}(a, m, d)` from an admissible coalgebra `(M, d)`. -/
  coind : ∀ (M : A → Type z'), (∀ x : A, Subsingleton (M x)) →
    (∀ (x : A) (y : R.I x), M x → Σ u : A, R.C x y u × M u) →
    ∀ a : A, M a → CoInd a

/-- Interpretation structure validating `\mathbf{eMF}_{\mathsf{cind}}` (extensional inductive and
coinductive predicates) over a carrier `A`. -/
structure EMFCIndModel {A : Type u} (R : RuleSet.{u, v} A) where
  /-- Subset interpreting `\mathsf{Ind}_{I,C}`. -/
  Ind : Set A
  /-- Subset interpreting `\mathsf{CoInd}_{I,C}`. -/
  CoInd : Set A
  /-- Rule `\textsf{I-Ind}`: `Ind` is closed under `R.derSet`. -/
  ind_closed : R.IsClosed Ind
  /-- Rule `\textsf{E-Ind}`: `Ind` is contained in every closed predicate. -/
  ind_least : ∀ P : Set A, R.IsClosed P → Ind ⊆ P
  /-- Rule `\textsf{E-CoInd}`: `CoInd` is consistent under `R.confSet`. -/
  coind_consistent : R.IsConsistent CoInd
  /-- Rule `\textsf{I-CoInd}`: every consistent predicate is contained in `CoInd`. -/
  coind_greatest : ∀ P : Set A, R.IsConsistent P → P ⊆ CoInd

/-- `Corollary 2` (`\label{coro}`, item 1): `\mathbf{iMF}_{\mathsf{ind}}` is compatible with
`\mathbf{MLTT_0} + \mathsf{W}` via the W-type encoding `Σ w : K.FreeW, K.LegalW a w` of
`R.toIndexedContainer`. -/
def iMF_ind_compatible_MLTT_W {A : Type u} (R : PRuleSet.{u, v, w} A) :
    IMFIndModel.{u, v, w, max u v w, z'} R where
  Ind a := Σ t : R.toIndexedContainer.FreeW, R.toIndexedContainer.LegalW a t
  ind a i p :=
    R.toIndexedContainer.dwEquivSigmaLegalW a
      (DWType.mk a i (fun q ↦ (R.toIndexedContainer.dwEquivSigmaLegalW q.1).symm (p q.1 q.2)))
  el P _ c a s :=
    PInd.el (fun x _ ↦ P x) (fun x y _ ih ↦ c x y ih) a
      ((pIndEquivDW R a).symm ((R.toIndexedContainer.dwEquivSigmaLegalW a).symm s))
  el_ind _ _ _ _ _ _ := by
    rw [Equiv.symm_apply_apply]
    rfl

/-- `Corollary 2` (`\label{coro}`, item 2): `\mathbf{iMF}_{\mathsf{ind}}` is compatible with
`\mathbf{HoTT}` by interpreting propositions as h-propositions (`Subsingleton` types, modeling
Quotient Inductive Types with trivialized identity types). -/
noncomputable def iMF_ind_compatible_HoTT {A : Type u} (R : PRuleSet.{u, v, 0} A) :
    IMFIndModel.{u, v, 0, 0, z'} R where
  Ind a := PLift (a ∈ R.toRuleSet.eInd)
  ind a i p := ⟨RuleSet.EIndMem.intro a i (fun x ⟨q⟩ ↦ (p x q).down)⟩
  el P _ c a ha := by
    rcases ha with ⟨hmem⟩
    have hnonempty : Nonempty (P a) := by
      induction hmem with
      | intro x y _ ih =>
        exact ⟨c x y (fun u q ↦ Classical.choice (ih u ⟨q⟩))⟩
    exact Classical.choice hnonempty
  el_ind _ _ _ _ _ _ :=
    Subsingleton.elim _ _

/-- `Corollary 2` (`\label{coro}`, item 3): `\mathbf{iMF}_{\mathsf{cind}}` is compatible with
`\mathbf{MLTT_0} + \mathsf{W} + \mathsf{funext} + \mathsf{K}` via `WType` and `PFunctor.M`
(`dependentM_encodes_pCoInd`). -/
noncomputable def iMF_cind_compatible_MLTT_W_funext_K {A : Type u} (R : PRuleSet.{u, v, w} A) :
    IMFCIndModel.{u, v, w, max u v w, max u v w} R where
  toIMFIndModel := iMF_ind_compatible_MLTT_W R
  CoInd := (dependentM_encodes_pCoInd R).G
  des i g := (dependentM_encodes_pCoInd R).des i g
  coind M _ d a m := (dependentM_encodes_pCoInd R).coind M d a m

/-- `Corollary 2` (`\label{coro}`, item 4): `\mathbf{iMF}_{\mathsf{cind}}` is compatible with
the Calculus of Inductive Constructions `\mathbf{CIC}` via the impredicative encodings `ccInd`
and `ccCoInd` (`Proposition 1`). -/
noncomputable def iMF_cind_compatible_CIC {A : Type u} (R : PRuleSet.{u, v, 0} A) :
    IMFCIndModel.{u, v, 0, 0, z'} R where
  Ind a := PLift (ccInd R a)
  ind a i p := ⟨ccInd.ind R a i (fun x q ↦ (p x q).down)⟩
  el P _ c a ha :=
    have hnonempty : Nonempty (P a) :=
      ha.down (fun x ↦ Nonempty (P x))
        (fun x y ih ↦ ⟨c x y (fun u q ↦ Classical.choice (ih u q))⟩)
    Classical.choice hnonempty
  el_ind _ _ _ _ _ _ :=
    Subsingleton.elim _ _
  CoInd a := PLift (ccCoInd R a)
  des i g :=
    let h := ccCoInd.des R _ i g.down
    ⟨Classical.choose h, Classical.choice (Classical.choose_spec h).1,
      ⟨(Classical.choose_spec h).2⟩⟩
  coind M _ d a m :=
    ⟨ccCoInd.coind R (fun x ↦ Nonempty (M x))
      (fun x ⟨mx⟩ y ↦
        let ⟨u, c, mu⟩ := d x y mx
        ⟨u, ⟨c⟩, ⟨mu⟩⟩)
      a ⟨m⟩⟩

/-- `Corollary 2` (`\label{coro}`, item 5): `\mathbf{eMF}_{\mathsf{cind}}` is compatible with
the internal logic of a topos `\mathcal{T}_{\mathbf{Topos}}` via the impredicative intersection
of closed predicates and union of consistent predicates (`Remark 1`). -/
def eMF_cind_compatible_Topos {A : Type u} (R : RuleSet.{u, v} A) :
    EMFCIndModel R where
  Ind := {x | ∀ P : Set A, R.IsClosed P → x ∈ P}
  CoInd := {x | ∃ P : Set A, R.IsConsistent P ∧ x ∈ P}
  ind_closed := by
    rw [← R.eInd_eq_sInter_isClosed]
    exact R.eInd_isClosed
  ind_least P hP := by
    rw [← R.eInd_eq_sInter_isClosed]
    exact R.eInd_le_of_isClosed hP
  coind_consistent := by
    rw [← R.eCoInd_eq_sUnion_isConsistent]
    exact R.eCoInd_isConsistent
  coind_greatest P hP := by
    rw [← R.eCoInd_eq_sUnion_isConsistent]
    exact R.le_eCoInd_of_isConsistent hP

/-- `Corollary 2` (`\label{coro}`, items 6–7): `\mathbf{eMF}_{\mathsf{ind}}` and
`\mathbf{eMF}_{\mathsf{cind}}` are compatible with constructive set theory `\mathbf{CZF} +
\mathsf{REA}` and `\mathbf{CZF} + \mathsf{RRS}\text{-}\bigcup\mathsf{REA}` via the least closed
and greatest consistent class fixed points. -/
def eMF_cind_compatible_CZF {A : Type u} (R : RuleSet.{u, v} A) :
    EMFCIndModel R where
  Ind := R.eInd
  CoInd := R.eCoInd
  ind_closed := R.eInd_isClosed
  ind_least _ hP := R.eInd_le_of_isClosed hP
  coind_consistent := R.eCoInd_isConsistent
  coind_greatest _ hP := R.le_eCoInd_of_isConsistent hP

/-- Instantiation of `eMF_cind_compatible_CZF` on Aczel's type-theoretic model of sets `PSet`
(`Mathlib.SetTheory.ZFC.PSet`). -/
def eMF_cind_compatible_CZF_PSet (R : RuleSet.{1, 1} PSet.{0}) :
    EMFCIndModel R :=
  eMF_cind_compatible_CZF R

end CompatibilityModels

section NonVacuityWitnesses

/-- Concrete rule set on `ℕ` generating even numbers inductively (`0` has an axiom rule with no
premises; `n + 2` has a rule with premise `n`; `1` has no rules). -/
def evenRuleSet : RuleSet ℕ where
  I
    | 0 => Unit
    | 1 => Empty
    | _ + 2 => Unit
  C
    | 0, () => ∅
    | 1, i => Empty.elim i
    | n + 2, () => {n}

/-- Witness that `2 ∈ evenRuleSet.eInd`. -/
theorem two_mem_evenRuleSet_eInd : 2 ∈ evenRuleSet.eInd := by
  refine RuleSet.EIndMem.intro 2 () ?_
  intro x hx
  change x = 0 at hx
  subst hx
  exact RuleSet.EIndMem.intro 0 () (fun _ h ↦ False.elim h)

private theorem evenRuleSet_eInd_subset_even :
    evenRuleSet.eInd ⊆ {n : ℕ | n % 2 = 0} := by
  refine evenRuleSet.eInd_le_of_isClosed ?_
  intro n ⟨i, hi⟩
  match n with
  | 0 => rfl
  | 1 => exact Empty.elim i
  | m + 2 =>
    have hm : m % 2 = 0 := hi m rfl
    simp [Nat.add_mod_right, hm]

/-- Witness that `1 ∉ evenRuleSet.eInd`, confirming `evenRuleSet.eInd` is non-trivial. -/
theorem one_not_mem_evenRuleSet_eInd : 1 ∉ evenRuleSet.eInd := by
  intro h
  have hev : 1 % 2 = 0 := evenRuleSet_eInd_subset_even h
  omega

/-- Witness that `1 ∈ evenRuleSet.eCoInd`, illustrating classical duality `(eInd)ᶜ = eCoInd`
and joint non-vacuity of the proof-relevant inductive and coinductive constructors. -/
theorem one_mem_evenRuleSet_eCoInd : 1 ∈ evenRuleSet.eCoInd := by
  rw [← evenRuleSet.compl_eInd]
  exact one_not_mem_evenRuleSet_eInd

end NonVacuityWitnesses

end Papers.arxiv_2404_03494
