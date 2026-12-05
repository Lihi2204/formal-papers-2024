module

/- Source paper attribution (adapted work):
Title: Field Knowledge as a Dual to Distributed Knowledge: A Characterization by Weighted Modal
Logic
Authors: Xiaolong Liang, Yì N. Wáng
Source: arXiv:2407.00687 (v1), https://arxiv.org/abs/2407.00687v1
Published in: Liao et al. (eds.) Fourth International Workshop on Logics for New-Generation
Artificial Intelligence (LNGAI 2024), pp. 9--31, College Publications, 2024.
Copyright: Copyright (c) 2024 Xiaolong Liang, Yì N. Wáng
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2407_00687.Axiomatization

/-!
# Finitary Closures, Closure-Bounded Standard Models, and Literal-Closure Counterexample

Single negation (`~ψ`), formula group extraction, literal finitary closure `cl(θ)` (Definition
3.15), closure-bounded path-based standard models, counterexample to the literal Truth Lemma
(Lemma 3.16) when $|\mathsf{Ag}| \ge 2$, and the repaired group-closed finitary closure
`closedClosure` with language preservation and finiteness.

## Main declarations

* `Papers.arxiv_2407_00687.Formula.singleNeg`, `Papers.arxiv_2407_00687.Formula.groups`,
  `Papers.arxiv_2407_00687.Formula.subformulas`: single-negation operation ${\sim}\psi$, finite
  set of groups occurring in a formula, and finite subformula set.
* `Papers.arxiv_2407_00687.closureELCDF`,
  `Papers.arxiv_2407_00687.MaxConsistentWorldIn`,
  `Papers.arxiv_2407_00687.CanonicalPathELCDFIn`,
  `Papers.arxiv_2407_00687.standardModelELCDFIn`,
  `Papers.arxiv_2407_00687.not_truth_lemma_ELCDF_literal`: literal closure (Definition 3.15)
  and counterexample to literal Lemma 3.16 when $|\mathsf{Ag}| \ge 2$.
* `Papers.arxiv_2407_00687.closedClosure`,
  `Papers.arxiv_2407_00687.closedClosure_inLanguage`,
  `Papers.arxiv_2407_00687.finite_closedClosure`: group-closed finitary closure, language
  preservation, and finiteness over finite agent types.

## Source correspondence

* Section 3.2.5, Definition 3.15 (`\label{def:cl}`, `main.tex` lines 673--686): `Formula.singleNeg`,
  `Formula.groups`, `closureELCDF`, `closedClosure`, `finite_closedClosure`.
* Section 3.2.5 & Appendix E, Lemma 3.16 (`\label{lem:truthcdm}`, lines 694--709, 926--934):
  `CanonicalPathELCDFIn`, `standardModelELCDFIn`, `not_truth_lemma_ELCDF_literal`.
-/

public section

namespace Papers.arxiv_2407_00687

universe u v

/-! ### Single Negation, Formula Groups, and Subformulas -/

/-- Single negation `~ψ`: strips an outer `.neg` if present, otherwise applies `.neg`. -/
@[expose] def Formula.singleNeg {PropVar Ag : Type*} : Formula PropVar Ag → Formula PropVar Ag
  | .neg χ => χ
  | ψ => ψ.neg

@[simp, grind =] theorem Formula.singleNeg_var {PropVar Ag : Type*} (p : PropVar) :
    (Formula.var p : Formula PropVar Ag).singleNeg = .neg (.var p) := rfl
@[simp, grind =] theorem Formula.singleNeg_neg {PropVar Ag : Type*} (ψ : Formula PropVar Ag) :
    ψ.neg.singleNeg = ψ := rfl
@[simp, grind =] theorem Formula.singleNeg_imp {PropVar Ag : Type*} (ψ χ : Formula PropVar Ag) :
    (ψ.imp χ).singleNeg = .neg (ψ.imp χ) := rfl
@[simp, grind =] theorem Formula.singleNeg_know {PropVar Ag : Type*} (a : Ag)
    (ψ : Formula PropVar Ag) : (Formula.know a ψ).singleNeg = .neg (Formula.know a ψ) := rfl
@[simp, grind =] theorem Formula.singleNeg_common {PropVar Ag : Type*} (G : Group Ag)
    (ψ : Formula PropVar Ag) : (Formula.common G ψ).singleNeg = .neg (Formula.common G ψ) := rfl
@[simp, grind =] theorem Formula.singleNeg_dist {PropVar Ag : Type*} (G : Group Ag)
    (ψ : Formula PropVar Ag) : (Formula.dist G ψ).singleNeg = .neg (Formula.dist G ψ) := rfl
@[simp, grind =] theorem Formula.singleNeg_field {PropVar Ag : Type*} (G : Group Ag)
    (ψ : Formula PropVar Ag) : (Formula.field G ψ).singleNeg = .neg (Formula.field G ψ) := rfl

theorem provable_singleNeg_imp_neg {PropVar Ag : Type*} (L : Language)
    (ψ : Formula PropVar Ag) : Provable L (ψ.singleNeg.imp ψ.neg) := by
  cases ψ with | neg χ => exact provable_dni L χ | _ => exact provable_id L _

theorem provable_neg_imp_singleNeg {PropVar Ag : Type*} (L : Language)
    (ψ : Formula PropVar Ag) : Provable L (ψ.neg.imp ψ.singleNeg) := by
  cases ψ with | neg χ => exact provable_dne L χ | _ => exact provable_id L _

theorem provable_singleNeg_imp_imp {PropVar Ag : Type*} (L : Language)
    (ψ χ : Formula PropVar Ag) : Provable L (ψ.singleNeg.imp (ψ.imp χ)) :=
  provable_imp_trans (provable_singleNeg_imp_neg L ψ) (provable_exFalso L ψ χ)

theorem IsMaxConsistentIn.singleNeg_mem_iff {PropVar Ag : Type*} {L : Language}
    {S Φ : Set (Formula PropVar Ag)} {ψ : Formula PropVar Ag}
    (hmcs : IsMaxConsistentIn L S Φ) (hψS : ψ ∈ S) (hsnS : ψ.singleNeg ∈ S) :
    ψ.singleNeg ∈ Φ ↔ ψ ∉ Φ := by
  cases ψ with
  | neg _ => exact iff_not_comm.mp (hmcs.neg_mem_iff hsnS hψS)
  | _ => exact hmcs.neg_mem_iff hψS hsnS

/-- Finite set of all agent groups occurring in `C_G`, `D_G`, or `F_G` inside a formula. -/
@[expose] def Formula.groups {PropVar Ag : Type*} [DecidableEq Ag] :
    Formula PropVar Ag → Finset (Group Ag)
  | .var _ => ∅
  | .neg φ | .know _ φ => φ.groups
  | .imp φ ψ => φ.groups ∪ ψ.groups
  | .common G φ | .dist G φ | .field G φ => insert G φ.groups

@[simp, grind =] theorem Formula.groups_var {PropVar Ag : Type*} [DecidableEq Ag] (p : PropVar) :
    (Formula.var p : Formula PropVar Ag).groups = ∅ := rfl
@[simp, grind =] theorem Formula.groups_neg {PropVar Ag : Type*} [DecidableEq Ag]
    (φ : Formula PropVar Ag) : φ.neg.groups = φ.groups := rfl
@[simp, grind =] theorem Formula.groups_imp {PropVar Ag : Type*} [DecidableEq Ag]
    (φ ψ : Formula PropVar Ag) : (φ.imp ψ).groups = φ.groups ∪ ψ.groups := rfl
@[simp, grind =] theorem Formula.groups_know {PropVar Ag : Type*} [DecidableEq Ag] (a : Ag)
    (φ : Formula PropVar Ag) : (Formula.know a φ).groups = φ.groups := rfl
@[simp, grind =] theorem Formula.groups_common {PropVar Ag : Type*} [DecidableEq Ag]
    (G : Group Ag) (φ : Formula PropVar Ag) :
    (Formula.common G φ).groups = insert G φ.groups := rfl
@[simp, grind =] theorem Formula.groups_dist {PropVar Ag : Type*} [DecidableEq Ag]
    (G : Group Ag) (φ : Formula PropVar Ag) :
    (Formula.dist G φ).groups = insert G φ.groups := rfl
@[simp, grind =] theorem Formula.groups_field {PropVar Ag : Type*} [DecidableEq Ag]
    (G : Group Ag) (φ : Formula PropVar Ag) :
    (Formula.field G φ).groups = insert G φ.groups := rfl

/-- Finite set of all subformulas of an epistemic formula. -/
@[expose] def Formula.subformulas {PropVar Ag : Type*} [DecidableEq PropVar] [DecidableEq Ag] :
    Formula PropVar Ag → Finset (Formula PropVar Ag)
  | .var p => {.var p}
  | .neg φ => insert (.neg φ) φ.subformulas
  | .imp φ ψ => insert (.imp φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .know a φ => insert (.know a φ) φ.subformulas
  | .common G φ => insert (.common G φ) φ.subformulas
  | .dist G φ => insert (.dist G φ) φ.subformulas
  | .field G φ => insert (.field G φ) φ.subformulas

private lemma self_mem_subformulas {PropVar Ag : Type*} [DecidableEq PropVar] [DecidableEq Ag]
    (φ : Formula PropVar Ag) : φ ∈ φ.subformulas := by
  cases φ <;> simp [Formula.subformulas]

private lemma subformulas_neg_mem {PropVar Ag : Type*} [DecidableEq PropVar] [DecidableEq Ag]
    {θ ψ : Formula PropVar Ag} (h : Formula.neg ψ ∈ θ.subformulas) : ψ ∈ θ.subformulas := by
  induction θ with
  | var _ => simp [Formula.subformulas] at h
  | neg φ ih =>
    simp only [Formula.subformulas, Finset.mem_insert, Formula.neg.injEq] at h ⊢
    rcases h with rfl | h
    · exact Or.inr (self_mem_subformulas _)
    · exact Or.inr (ih h)
  | imp φ₁ φ₂ ih1 ih2 =>
    simp only [Formula.subformulas, Finset.mem_insert, Finset.mem_union, reduceCtorEq, false_or]
      at h ⊢
    rcases h with h1 | h2
    · exact Or.inr (Or.inl (ih1 h1))
    · exact Or.inr (Or.inr (ih2 h2))
  | know _ φ ih | common _ φ ih | dist _ φ ih | field _ φ ih =>
    simp only [Formula.subformulas, Finset.mem_insert, reduceCtorEq, false_or] at h ⊢
    exact Or.inr (ih h)

private lemma subformulas_imp_mem {PropVar Ag : Type*} [DecidableEq PropVar] [DecidableEq Ag]
    {θ ψ χ : Formula PropVar Ag} (h : Formula.imp ψ χ ∈ θ.subformulas) :
    ψ ∈ θ.subformulas ∧ χ ∈ θ.subformulas := by
  induction θ with
  | var _ => simp [Formula.subformulas] at h
  | imp φ₁ φ₂ ih1 ih2 =>
    simp only [Formula.subformulas, Finset.mem_insert, Finset.mem_union, Formula.imp.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | h | h
    · exact ⟨Or.inr (Or.inl (self_mem_subformulas _)), Or.inr (Or.inr (self_mem_subformulas _))⟩
    · exact ⟨Or.inr (Or.inl (ih1 h).1), Or.inr (Or.inl (ih1 h).2)⟩
    · exact ⟨Or.inr (Or.inr (ih2 h).1), Or.inr (Or.inr (ih2 h).2)⟩
  | neg φ ih | know _ φ ih | common _ φ ih | dist _ φ ih | field _ φ ih =>
    simp only [Formula.subformulas, Finset.mem_insert, reduceCtorEq, false_or] at h ⊢
    exact ⟨Or.inr (ih h).1, Or.inr (ih h).2⟩

private lemma subformulas_sub_of_mem {PropVar Ag : Type*} [DecidableEq PropVar] [DecidableEq Ag]
    {θ φ ψ : Formula PropVar Ag} (hφ : φ ∈ θ.subformulas) (hψ : ψ ∈ φ.subformulas) :
    ψ ∈ θ.subformulas := by
  induction θ with
  | var _ =>
    simp only [Formula.subformulas, Finset.mem_singleton] at hφ
    subst hφ; exact hψ
  | imp θ₁ θ₂ ih1 ih2 =>
    simp only [Formula.subformulas, Finset.mem_insert, Finset.mem_union] at hφ
    rcases hφ with rfl | h1 | h2
    · exact hψ
    · simp only [Formula.subformulas, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inl (ih1 h1))
    · simp only [Formula.subformulas, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inr (ih2 h2))
  | neg θ₁ ih | know _ θ₁ ih | common _ θ₁ ih | dist _ θ₁ ih | field _ θ₁ ih =>
    simp only [Formula.subformulas, Finset.mem_insert] at hφ
    rcases hφ with rfl | h1
    · exact hψ
    · simp only [Formula.subformulas, Finset.mem_insert]
      exact Or.inr (ih h1)

private lemma subformulas_know_mem {PropVar Ag : Type*} [DecidableEq PropVar] [DecidableEq Ag]
    {θ ψ : Formula PropVar Ag} {a : Ag} (h : Formula.know a ψ ∈ θ.subformulas) :
    ψ ∈ θ.subformulas :=
  subformulas_sub_of_mem h (by simp [Formula.subformulas, self_mem_subformulas])

private lemma subformulas_common_mem {PropVar Ag : Type*} [DecidableEq PropVar] [DecidableEq Ag]
    {θ ψ : Formula PropVar Ag} {G : Group Ag} (h : Formula.common G ψ ∈ θ.subformulas) :
    ψ ∈ θ.subformulas :=
  subformulas_sub_of_mem h (by simp [Formula.subformulas, self_mem_subformulas])

private lemma subformulas_dist_mem {PropVar Ag : Type*} [DecidableEq PropVar] [DecidableEq Ag]
    {θ ψ : Formula PropVar Ag} {G : Group Ag} (h : Formula.dist G ψ ∈ θ.subformulas) :
    ψ ∈ θ.subformulas :=
  subformulas_sub_of_mem h (by simp [Formula.subformulas, self_mem_subformulas])

private lemma subformulas_field_mem {PropVar Ag : Type*} [DecidableEq PropVar] [DecidableEq Ag]
    {θ ψ : Formula PropVar Ag} {G : Group Ag} (h : Formula.field G ψ ∈ θ.subformulas) :
    ψ ∈ θ.subformulas :=
  subformulas_sub_of_mem h (by simp [Formula.subformulas, self_mem_subformulas])

/-! ### Literal Closure, Canonical Paths, Standard Models, and Erratum Witness -/

/-- Literal closure `cl(θ)` of Definition 3.15, restricting clauses 6 and 9
for `D_H ψ` and `F_H ψ` to groups `H ∈ θ.groups`. -/
inductive closureELCDF {PropVar Ag : Type*} [DecidableEq Ag] (θ : Formula PropVar Ag) :
    Formula PropVar Ag → Prop
  | self : closureELCDF θ θ
  | sub_neg {ψ : Formula PropVar Ag} : closureELCDF θ (.neg ψ) → closureELCDF θ ψ
  | sub_imp_left {ψ χ : Formula PropVar Ag} : closureELCDF θ (.imp ψ χ) → closureELCDF θ ψ
  | sub_imp_right {ψ χ : Formula PropVar Ag} : closureELCDF θ (.imp ψ χ) → closureELCDF θ χ
  | sub_know {a : Ag} {ψ : Formula PropVar Ag} : closureELCDF θ (.know a ψ) → closureELCDF θ ψ
  | sub_common {G : Group Ag} {ψ : Formula PropVar Ag} :
      closureELCDF θ (.common G ψ) → closureELCDF θ ψ
  | sub_dist {G : Group Ag} {ψ : Formula PropVar Ag} :
      closureELCDF θ (.dist G ψ) → closureELCDF θ ψ
  | sub_field {G : Group Ag} {ψ : Formula PropVar Ag} :
      closureELCDF θ (.field G ψ) → closureELCDF θ ψ
  | singleNeg {ψ : Formula PropVar Ag} : closureELCDF θ ψ → closureELCDF θ ψ.singleNeg
  | know_dist {a : Ag} {ψ : Formula PropVar Ag} :
      closureELCDF θ (.know a ψ) → closureELCDF θ (.dist (Group.singleton a) ψ)
  | know_field {a : Ag} {ψ : Formula PropVar Ag} :
      closureELCDF θ (.know a ψ) → closureELCDF θ (.field (Group.singleton a) ψ)
  | dist_singleton {a : Ag} {ψ : Formula PropVar Ag} :
      closureELCDF θ (.dist (Group.singleton a) ψ) → closureELCDF θ (.know a ψ)
  | dist_group {G H : Group Ag} {ψ : Formula PropVar Ag} :
      H ∈ θ.groups → closureELCDF θ (.dist G ψ) → closureELCDF θ (.dist H ψ)
  | common_know {G : Group Ag} {ψ : Formula PropVar Ag} {a : Ag} :
      a ∈ G → closureELCDF θ (.common G ψ) → closureELCDF θ (.know a ψ)
  | common_know_common {G : Group Ag} {ψ : Formula PropVar Ag} {a : Ag} :
      a ∈ G → closureELCDF θ (.common G ψ) → closureELCDF θ (.know a (.common G ψ))
  | field_know {G : Group Ag} {ψ : Formula PropVar Ag} {a : Ag} :
      a ∈ G → closureELCDF θ (.field G ψ) → closureELCDF θ (.know a ψ)
  | field_group {G H : Group Ag} {ψ : Formula PropVar Ag} :
      H ∈ θ.groups → closureELCDF θ (.field G ψ) → closureELCDF θ (.field H ψ)

/-- Maximal `L`-consistent subsets of an ambient formula set `S`. -/
abbrev MaxConsistentWorldIn {PropVar Ag : Type*} (L : Language) (S : Set (Formula PropVar Ag)) :=
  {Γ : Set (Formula PropVar Ag) // IsMaxConsistentIn L S Γ}

/-- Canonical path `⟨Φ₀, I₁, Φ₁, …, Iₙ, Φₙ⟩` relative to `S`, where `true` tags `d` (`D_G`) and
`false` tags `m` (`F_G`). -/
structure CanonicalPathELCDFIn {PropVar Ag : Type*} (L : Language)
    (S : Set (Formula PropVar Ag)) where
  /-- Initial maximal consistent set `Φ₀` of the path. -/
  head : MaxConsistentWorldIn L S
  /-- Alternating sequence of tagged groups `(G, isDist)` and maximal consistent sets `Φᵢ`. -/
  steps : List ((Group Ag × Bool) × MaxConsistentWorldIn L S)

/-- Last maximal consistent set `tail(s)` of a canonical path `s`. -/
@[expose] def CanonicalPathELCDFIn.tail {PropVar Ag : Type*} {L : Language}
    {S : Set (Formula PropVar Ag)} (s : CanonicalPathELCDFIn L S) : MaxConsistentWorldIn L S :=
  match s.steps.getLast? with | none => s.head | some (_, Γ) => Γ

/-- One-step extension of a canonical path `s` by `⟨(G, isDist), Γ⟩`. -/
@[expose] def CanonicalPathELCDFIn.extend {PropVar Ag : Type*} {L : Language}
    {S : Set (Formula PropVar Ag)} (s : CanonicalPathELCDFIn L S)
    (step : Group Ag × Bool) (Γ : MaxConsistentWorldIn L S) : CanonicalPathELCDFIn L S :=
  ⟨s.head, s.steps ++ [(step, Γ)]⟩

@[simp] theorem CanonicalPathELCDFIn.tail_nil {PropVar Ag : Type*} {L : Language}
    {S : Set (Formula PropVar Ag)} (w : MaxConsistentWorldIn L S) :
    (⟨w, []⟩ : CanonicalPathELCDFIn L S).tail = w := rfl

@[simp] theorem CanonicalPathELCDFIn.steps_extend {PropVar Ag : Type*} {L : Language}
    {S : Set (Formula PropVar Ag)} (s : CanonicalPathELCDFIn L S)
    (step : Group Ag × Bool) (Γ : MaxConsistentWorldIn L S) :
    (s.extend step Γ).steps = s.steps ++ [(step, Γ)] := rfl

@[simp] theorem CanonicalPathELCDFIn.tail_extend {PropVar Ag : Type*} {L : Language}
    {S : Set (Formula PropVar Ag)} (s : CanonicalPathELCDFIn L S)
    (step : Group Ag × Bool) (Γ : MaxConsistentWorldIn L S) :
    (s.extend step Γ).tail = Γ := by
  simp [CanonicalPathELCDFIn.tail, CanonicalPathELCDFIn.extend]

/-- Step compatibility predicate for `true`-tagged (`D_G` or `K_a`) path extensions. -/
@[expose] def stepMatchTrue {PropVar Ag : Type*} {L : Language} {S : Set (Formula PropVar Ag)}
    (s t : CanonicalPathELCDFIn L S) (G : Group Ag) (Ψ : MaxConsistentWorldIn L S) : Prop :=
  if L.hasD = true then
    t = s.extend (G, true) Ψ ∧
    (∀ χ, Formula.dist G χ ∈ s.tail.1 → χ ∈ Ψ.1) ∧ (∀ χ, Formula.dist G χ ∈ Ψ.1 → χ ∈ s.tail.1)
  else
    ∃ a : Ag, G = Group.singleton a ∧ t = s.extend (Group.singleton a, true) Ψ ∧
    (∀ χ, Formula.know a χ ∈ s.tail.1 → χ ∈ Ψ.1) ∧ (∀ χ, Formula.know a χ ∈ Ψ.1 → χ ∈ s.tail.1)

/-- Directed one-step edge label set from canonical path `s` to `t`. -/
@[expose] noncomputable def directedPathEdge {PropVar Ag : Type*} {L : Language}
    {S : Set (Formula PropVar Ag)} (s t : CanonicalPathELCDFIn L S) : Set (Set Ag) := by
  classical
  exact ⋃ (G : Group Ag) (Ψ : MaxConsistentWorldIn L S),
    (if stepMatchTrue s t G Ψ then ⋃ a ∈ G.carrier, {X : Set Ag | a ∈ X} else ∅) ∪
    (if L.hasF = true ∧ t = s.extend (G, false) Ψ ∧
        (∀ χ, Formula.field G χ ∈ s.tail.1 → χ ∈ Ψ.1) ∧
        (∀ χ, Formula.field G χ ∈ Ψ.1 → χ ∈ s.tail.1) then
      ⋂ a ∈ G.carrier, {X : Set Ag | a ∈ X}
    else ∅)

/-- Path-based standard weighted similarity model for `L` relative to an ambient set `S`
(Definition 3.11 and Section 3.2.5). -/
@[expose] noncomputable def standardModelELCDFIn {PropVar : Type u} {Ag : Type v} (L : Language)
    (S : Set (Formula PropVar Ag)) (w₀ : MaxConsistentWorldIn L S) :
    SimilarityModel.{u, v, max u v, v} PropVar Ag where
  World := CanonicalPathELCDFIn L S
  world_nonempty := ⟨⟨w₀, []⟩⟩
  Ability := Set Ag
  edge s t := directedPathEdge s t ∪ directedPathEdge t s
  cap a := {X : Set Ag | a ∈ X}
  val s := {p : PropVar | Formula.var p ∈ s.tail.1}
  positivity s t h := by
    classical
    have hemp : (∅ : Set Ag) ∈ directedPathEdge s t ∪ directedPathEdge t s := h.symm ▸ trivial
    have hnot : ∀ u v : CanonicalPathELCDFIn L S, (∅ : Set Ag) ∉ directedPathEdge u v := by
      intro u v hmem; simp only [directedPathEdge, Set.mem_iUnion, Set.mem_union] at hmem
      rcases hmem with ⟨G, Ψ, h1 | h2⟩
      · by_cases hc : stepMatchTrue u v G Ψ
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn)] at h1; simp at h1
        · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy hc)] at h1; exact False.elim h1
      · by_cases hc : L.hasF = true ∧ v = u.extend (G, false) Ψ ∧
            (∀ χ, Formula.field G χ ∈ u.tail.1 → χ ∈ Ψ.1) ∧
            (∀ χ, Formula.field G χ ∈ Ψ.1 → χ ∈ u.tail.1)
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn)] at h2
          obtain ⟨a, ha⟩ := G.exists_mem
          exact absurd (Set.mem_iInter₂.mp h2 a ha) (Set.notMem_empty a)
        · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy hc)] at h2; exact False.elim h2
    rcases hemp with h1 | h2
    · exact False.elim (hnot s t h1)
    · exact False.elim (hnot t s h2)
  symm _ _ := Set.union_comm _ _

@[simp] theorem standardModelELCDFIn_world {PropVar : Type u} {Ag : Type v} (L : Language)
    (S : Set (Formula PropVar Ag)) (w₀ : MaxConsistentWorldIn L S) :
    (standardModelELCDFIn L S w₀).World = CanonicalPathELCDFIn L S := rfl

@[simp] theorem standardModelELCDFIn_ability {PropVar : Type u} {Ag : Type v} (L : Language)
    (S : Set (Formula PropVar Ag)) (w₀ : MaxConsistentWorldIn L S) :
    (standardModelELCDFIn L S w₀).Ability = Set Ag := rfl

@[simp] theorem standardModelELCDFIn_cap {PropVar : Type u} {Ag : Type v} (L : Language)
    (S : Set (Formula PropVar Ag)) (w₀ : MaxConsistentWorldIn L S) (a : Ag) :
    (standardModelELCDFIn L S w₀).cap a = {X : Set Ag | a ∈ X} := rfl

@[simp] theorem standardModelELCDFIn_edge {PropVar : Type u} {Ag : Type v} (L : Language)
    (S : Set (Formula PropVar Ag)) (w₀ : MaxConsistentWorldIn L S)
    (s t : CanonicalPathELCDFIn L S) :
    (standardModelELCDFIn L S w₀).edge s t = directedPathEdge s t ∪ directedPathEdge t s := rfl

@[simp] theorem standardModelELCDFIn_val {PropVar : Type u} {Ag : Type v} (L : Language)
    (S : Set (Formula PropVar Ag)) (w₀ : MaxConsistentWorldIn L S)
    (s : CanonicalPathELCDFIn L S) :
    (standardModelELCDFIn L S w₀).val s = {p : PropVar | Formula.var p ∈ s.tail.1} := rfl

theorem distCap_subset_edge_of_extend {PropVar Ag : Type*} {L : Language}
    {S : Set (Formula PropVar Ag)} (w₀ : MaxConsistentWorldIn L S) (hD : L.hasD = true)
    (s : CanonicalPathELCDFIn L S) (G : Group Ag) (Ψ : MaxConsistentWorldIn L S)
    (h1 : ∀ χ, Formula.dist G χ ∈ s.tail.1 → χ ∈ Ψ.1)
    (h2 : ∀ χ, Formula.dist G χ ∈ Ψ.1 → χ ∈ s.tail.1) :
    (standardModelELCDFIn L S w₀).distCap G ⊆
      (standardModelELCDFIn L S w₀).edge s (s.extend (G, true) Ψ) := by
  classical
  intro X hX
  refine Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨G, Ψ, Set.mem_union_left _ ?_⟩)
  have hc : stepMatchTrue s (s.extend (G, true) Ψ) G Ψ := by
    simp only [stepMatchTrue, hD, ↓reduceIte]; exact ⟨trivial, h1, h2⟩
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn)]; exact hX

theorem know_cap_subset_edge_of_extend {PropVar Ag : Type*} {L : Language}
    {S : Set (Formula PropVar Ag)} (w₀ : MaxConsistentWorldIn L S) (hD : L.hasD = false)
    (s : CanonicalPathELCDFIn L S) (a : Ag) (Ψ : MaxConsistentWorldIn L S)
    (h1 : ∀ χ, Formula.know a χ ∈ s.tail.1 → χ ∈ Ψ.1)
    (h2 : ∀ χ, Formula.know a χ ∈ Ψ.1 → χ ∈ s.tail.1) :
    (standardModelELCDFIn L S w₀).cap a ⊆
      (standardModelELCDFIn L S w₀).edge s (s.extend (Group.singleton a, true) Ψ) := by
  classical
  intro X hX
  refine Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨Group.singleton a, Ψ, Set.mem_union_left _ ?_⟩)
  have hc : stepMatchTrue s (s.extend (Group.singleton a, true) Ψ) (Group.singleton a) Ψ := by
    simp only [stepMatchTrue, hD, Bool.false_eq_true, ↓reduceIte]
    exact ⟨a, rfl, rfl, h1, h2⟩
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn)]
  exact Set.mem_iUnion₂.mpr ⟨a, Group.mem_singleton_iff.mpr rfl, hX⟩

theorem fieldCap_subset_edge_of_extend {PropVar Ag : Type*} {L : Language}
    {S : Set (Formula PropVar Ag)} (w₀ : MaxConsistentWorldIn L S) (hF : L.hasF = true)
    (s : CanonicalPathELCDFIn L S) (G : Group Ag) (Ψ : MaxConsistentWorldIn L S)
    (h1 : ∀ χ, Formula.field G χ ∈ s.tail.1 → χ ∈ Ψ.1)
    (h2 : ∀ χ, Formula.field G χ ∈ Ψ.1 → χ ∈ s.tail.1) :
    (standardModelELCDFIn L S w₀).fieldCap G ⊆
      (standardModelELCDFIn L S w₀).edge s (s.extend (G, false) Ψ) := by
  classical
  intro X hX
  refine Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨G, Ψ, Set.mem_union_right _ ?_⟩)
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hF, rfl, h1, h2⟩ hn)]; exact hX

theorem directedPathEdge_witness {PropVar Ag : Type*} {L : Language}
    {S : Set (Formula PropVar Ag)} (w₀ : MaxConsistentWorldIn L S)
    {u v : CanonicalPathELCDFIn L S} {X : Set Ag} (hX : X ∈ directedPathEdge u v) :
    (∃ (H : Group Ag) (Ψ : MaxConsistentWorldIn L S),
      L.hasD = true ∧ v = u.extend (H, true) Ψ ∧
      (∀ χ, Formula.dist H χ ∈ u.tail.1 → χ ∈ v.tail.1) ∧
      (∀ χ, Formula.dist H χ ∈ v.tail.1 → χ ∈ u.tail.1) ∧
      X ∈ (standardModelELCDFIn L S w₀).distCap H) ∨
    (∃ (a : Ag) (Ψ : MaxConsistentWorldIn L S),
      L.hasD = false ∧ v = u.extend (Group.singleton a, true) Ψ ∧
      (∀ χ, Formula.know a χ ∈ u.tail.1 → χ ∈ v.tail.1) ∧
      (∀ χ, Formula.know a χ ∈ v.tail.1 → χ ∈ u.tail.1) ∧
      X ∈ (standardModelELCDFIn L S w₀).cap a) ∨
    (∃ (H : Group Ag) (Ψ : MaxConsistentWorldIn L S),
      L.hasF = true ∧ v = u.extend (H, false) Ψ ∧
      (∀ χ, Formula.field H χ ∈ u.tail.1 → χ ∈ v.tail.1) ∧
      (∀ χ, Formula.field H χ ∈ v.tail.1 → χ ∈ u.tail.1) ∧
      X ∈ (standardModelELCDFIn L S w₀).fieldCap H) := by
  classical
  simp only [directedPathEdge, Set.mem_iUnion, Set.mem_union] at hX
  rcases hX with ⟨G, Ψ, h1 | h2⟩
  · by_cases hc : stepMatchTrue u v G Ψ
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn)] at h1
      cases hD : L.hasD
      · simp only [stepMatchTrue, hD, Bool.false_eq_true, ↓reduceIte] at hc
        rcases hc with ⟨a, rfl, rfl, h1a, h2a⟩
        rcases Set.mem_iUnion₂.mp h1 with ⟨b, hb, hbX⟩
        have hb' : b ∈ Group.singleton a := hb
        rw [Group.mem_singleton_iff] at hb'; rw [hb'] at hbX
        rw [CanonicalPathELCDFIn.tail_extend]
        exact Or.inr (Or.inl ⟨a, Ψ, rfl, rfl, h1a, h2a, hbX⟩)
      · simp only [stepMatchTrue, hD, ↓reduceIte] at hc
        rcases hc with ⟨rfl, h1d, h2d⟩
        rw [CanonicalPathELCDFIn.tail_extend]
        exact Or.inl ⟨G, Ψ, rfl, rfl, h1d, h2d, h1⟩
    · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy hc)] at h1; exact False.elim h1
  · by_cases hc : L.hasF = true ∧ v = u.extend (G, false) Ψ ∧
        (∀ χ, Formula.field G χ ∈ u.tail.1 → χ ∈ Ψ.1) ∧
        (∀ χ, Formula.field G χ ∈ Ψ.1 → χ ∈ u.tail.1)
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn)] at h2
      rcases hc with ⟨hF, rfl, h1f, h2f⟩
      rw [CanonicalPathELCDFIn.tail_extend]
      exact Or.inr (Or.inr ⟨G, Ψ, hF, rfl, h1f, h2f, h2⟩)
    · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy hc)] at h2; exact False.elim h2

theorem directedEdge_cases {PropVar Ag : Type*} {L : Language}
    {S : Set (Formula PropVar Ag)} (w₀ : MaxConsistentWorldIn L S)
    {u v : CanonicalPathELCDFIn L S} {X : Set Ag} (hX : X ∈ directedPathEdge u v) :
    (∃ G : Group Ag, L.hasD = true ∧
      (∀ χ, Formula.dist G χ ∈ u.tail.1 → χ ∈ v.tail.1) ∧
      (∀ χ, Formula.dist G χ ∈ v.tail.1 → χ ∈ u.tail.1) ∧
      X ∈ (standardModelELCDFIn L S w₀).distCap G) ∨
    (∃ a : Ag, L.hasD = false ∧
      (∀ χ, Formula.know a χ ∈ u.tail.1 → χ ∈ v.tail.1) ∧
      (∀ χ, Formula.know a χ ∈ v.tail.1 → χ ∈ u.tail.1) ∧
      X ∈ (standardModelELCDFIn L S w₀).cap a) ∨
    (∃ G : Group Ag, L.hasF = true ∧
      (∀ χ, Formula.field G χ ∈ u.tail.1 → χ ∈ v.tail.1) ∧
      (∀ χ, Formula.field G χ ∈ v.tail.1 → χ ∈ u.tail.1) ∧
      X ∈ (standardModelELCDFIn L S w₀).fieldCap G) := by
  rcases directedPathEdge_witness w₀ hX with
    ⟨G, _, hD, _, h1d, h2d, hG⟩ | ⟨a, _, hD, _, h1k, h2k, ha⟩ | ⟨G, _, hF, _, h1f, h2f, hG⟩
  · exact Or.inl ⟨G, hD, h1d, h2d, hG⟩
  · exact Or.inr (Or.inl ⟨a, hD, h1k, h2k, ha⟩)
  · exact Or.inr (Or.inr ⟨G, hF, h1f, h2f, hG⟩)

private def onlySingletonOrIn {PropVar Ag : Type*} [DecidableEq Ag] (θ : Formula PropVar Ag) :
    Formula PropVar Ag → Prop
  | .var _ => True
  | .neg ψ | .know _ ψ => onlySingletonOrIn θ ψ
  | .imp ψ χ => onlySingletonOrIn θ ψ ∧ onlySingletonOrIn θ χ
  | .common G ψ | .dist G ψ | .field G ψ =>
    (G ∈ θ.groups ∨ ∃ c : Ag, G = Group.singleton c) ∧ onlySingletonOrIn θ ψ

private lemma onlySingletonOrIn_sub {PropVar Ag : Type*} [DecidableEq Ag]
    {θ₁ θ₂ : Formula PropVar Ag} (hsub : θ₁.groups ⊆ θ₂.groups) :
    onlySingletonOrIn θ₂ θ₁ := by
  induction θ₁ generalizing θ₂ with
  | var _ => trivial
  | neg _ ih | know _ _ ih => exact ih hsub
  | imp _ _ ih1 ih2 =>
    exact ⟨ih1 (Finset.Subset.trans Finset.subset_union_left hsub),
      ih2 (Finset.Subset.trans Finset.subset_union_right hsub)⟩
  | common G _ ih | dist G _ ih | field G _ ih =>
    exact ⟨Or.inl (hsub (Finset.mem_insert_self G _)),
      ih (Finset.Subset.trans (Finset.subset_insert G _) hsub)⟩

private lemma closureELCDF_onlySingletonOrIn {PropVar Ag : Type*} [DecidableEq Ag]
    {θ φ : Formula PropVar Ag} (hφ : closureELCDF θ φ) : onlySingletonOrIn θ φ := by
  induction hφ with
  | self => exact onlySingletonOrIn_sub (Finset.Subset.refl _)
  | sub_neg _ ih | sub_know _ ih => exact ih
  | sub_imp_left _ ih => exact ih.1
  | sub_imp_right _ ih => exact ih.2
  | sub_common _ ih | sub_dist _ ih | sub_field _ ih => exact ih.2
  | singleNeg _ ih => cases ‹Formula PropVar Ag› <;> exact ih
  | know_dist _ ih | know_field _ ih => exact ⟨Or.inr ⟨_, rfl⟩, ih⟩
  | dist_singleton _ ih => exact ih.2
  | dist_group hH _ ih => exact ⟨Or.inl hH, ih.2⟩
  | common_know _ _ ih | field_know _ _ ih => exact ih.2
  | common_know_common _ _ ih => exact ih
  | field_group hH _ ih => exact ⟨Or.inl hH, ih.2⟩

private abbrev oneWorldModel {PropVar : Type u} {Ag : Type v} (V : Set PropVar) :
    SimilarityModel.{u, v, 0, 0} PropVar Ag where
  World := Unit; world_nonempty := ⟨()⟩; Ability := Unit
  edge _ _ := Set.univ; cap _ := Set.univ; val _ := V
  positivity _ _ _ := rfl; symm _ _ := rfl

/-- Counterexample to the literal Truth Lemma (Lemma 3.16 / `lem:truthcdm`) when `2 ≤ |Ag|`:
for `θ = C_{a} p` and `a ≠ b`, `{a, b} ∉ θ.groups`, so `D_{a,b}` projection sets are empty and
`C_{a} p` holds in `s₀.tail` while failing semantically at `s₀`. -/
theorem not_truth_lemma_ELCDF_literal {PropVar Ag : Type*} [Fintype Ag] [DecidableEq Ag]
    (hcard : 2 ≤ Fintype.card Ag) (p : PropVar) :
    ∃ (a b : Ag), a ≠ b ∧
      let θ : Formula PropVar Ag := Formula.common (Group.singleton a) (.var p)
      Group.pair a b ∉ θ.groups ∧
      ∃ (w₀ : MaxConsistentWorldIn langELCDF {χ | closureELCDF θ χ})
        (s₀ : CanonicalPathELCDFIn langELCDF {χ | closureELCDF θ χ})
        (φ : Formula PropVar Ag),
        closureELCDF θ φ ∧ φ ∈ s₀.tail.1 ∧
        ¬ (standardModelELCDFIn langELCDF {χ | closureELCDF θ χ} w₀).Satisfies s₀ φ := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hcard)
  let θ : Formula PropVar Ag := Formula.common (Group.singleton a) (.var p)
  have hnotgrp : Group.pair a b ∉ θ.groups := by
    simp only [θ, Formula.groups_common, Formula.groups_var, Finset.mem_insert,
      Finset.notMem_empty, or_false]
    intro heq
    exact hab (Group.mem_singleton_iff.mp
      (heq ▸ (Group.mem_pair_iff.mpr (Or.inr rfl)))).symm
  have hcon0 : IsConsistent langELCDF {θ} := by
    intro ⟨α, hα1, hα2⟩
    have hsatθ : (oneWorldModel (Ag := Ag) {p}).Satisfies () θ := by
      rw [SimilarityModel.satisfies_common]; intro n hn
      induction n with
      | zero => exact absurd hn (Nat.lt_irrefl 0)
      | succ n ih =>
        cases n with
        | zero =>
          rw [Formula.iterEveryone_one, Formula.everyone_singleton, SimilarityModel.satisfies_know]
          intro _ _; rw [SimilarityModel.satisfies_var]; exact Set.mem_singleton p
        | succ m =>
          rw [Formula.iterEveryone_succ, Formula.everyone_singleton, SimilarityModel.satisfies_know]
          exact fun _ _ ↦ ih (Nat.succ_pos m)
    have ha1 := set_soundness.{_, _, 0, 0} hα1 (oneWorldModel {p}) () (by simp [hsatθ])
    have ha2 := set_soundness.{_, _, 0, 0} hα2 (oneWorldModel {p}) () (by simp [hsatθ])
    rw [SimilarityModel.satisfies_neg] at ha2
    exact ha2 ha1
  obtain ⟨Γ₀, hΓ₀sub, hΓ₀mcs⟩ :=
    exists_maxConsistentIn
      (Set.singleton_subset_iff.mpr (show θ ∈ {χ | closureELCDF θ χ} from closureELCDF.self)) hcon0
  have hcon1 :
      IsConsistent langELCDF ({Formula.neg (Formula.var p)} : Set (Formula PropVar Ag)) := by
    intro ⟨α, hα1, hα2⟩
    have ha1 := set_soundness.{_, _, 0, 0} hα1 (oneWorldModel (Ag := Ag) ∅) () (by simp)
    have ha2 := set_soundness.{_, _, 0, 0} hα2 (oneWorldModel (Ag := Ag) ∅) () (by simp)
    rw [SimilarityModel.satisfies_neg] at ha2
    exact ha2 ha1
  have hnegp_cl : (Formula.var p).neg ∈ {χ | closureELCDF θ χ} :=
    closureELCDF.singleNeg (closureELCDF.sub_common closureELCDF.self)
  obtain ⟨Γ₁, hΓ₁sub, hΓ₁mcs⟩ :=
    exists_maxConsistentIn (Set.singleton_subset_iff.mpr hnegp_cl) hcon1
  let w₀ : MaxConsistentWorldIn langELCDF {χ | closureELCDF θ χ} := ⟨Γ₀, hΓ₀mcs⟩
  let w₁ : MaxConsistentWorldIn langELCDF {χ | closureELCDF θ χ} := ⟨Γ₁, hΓ₁mcs⟩
  let M := standardModelELCDFIn langELCDF {χ | closureELCDF θ χ} w₀
  let s₀ : M.World := ⟨w₀, []⟩
  refine ⟨a, b, hab, ?_⟩
  dsimp only
  refine ⟨hnotgrp, w₀, s₀, θ, closureELCDF.self, hΓ₀sub rfl, fun hsat ↦ ?_⟩
  have hno_dist : ∀ (Ψ : Set (Formula PropVar Ag)), Ψ ⊆ {χ | closureELCDF θ χ} →
      ∀ χ : Formula PropVar Ag, Formula.dist (Group.pair a b) χ ∉ Ψ := by
    intro Ψ hΨ χ hmem
    rcases (closureELCDF_onlySingletonOrIn (hΨ hmem)).1 with hgrp | ⟨c, hc⟩
    · exact hnotgrp hgrp
    · exact hab ((Group.mem_singleton_iff.mp (hc ▸ Group.mem_pair_iff.mpr (Or.inl rfl))).trans
        (Group.mem_singleton_iff.mp (hc ▸ Group.mem_pair_iff.mpr (Or.inr rfl))).symm)
  let t₁ : M.World := s₀.extend (Group.pair a b, true) w₁
  have hcap : M.cap a ⊆ M.edge s₀ t₁ := by
    have hdist_sub := distCap_subset_edge_of_extend w₀ langELCDF_hasD s₀ (Group.pair a b) w₁
      (fun χ h ↦ False.elim (hno_dist Γ₀ hΓ₀mcs.1 χ h))
      (fun χ h ↦ False.elim (hno_dist Γ₁ hΓ₁mcs.1 χ h))
    exact fun X hX ↦ hdist_sub
      ((M.mem_distCap_iff (Group.pair a b) X).mpr ⟨a, Group.mem_pair_iff.mpr (Or.inl rfl), hX⟩)
  have hsat_know : M.Satisfies s₀ (.know a (.var p)) := by
    change M.Satisfies s₀ (Formula.common (Group.singleton a) (.var p)) at hsat
    rw [SimilarityModel.satisfies_common] at hsat
    have h1 := hsat 1 Nat.zero_lt_one
    rwa [Formula.iterEveryone_one, Formula.everyone_singleton] at h1
  rw [SimilarityModel.satisfies_know] at hsat_know
  have hpΓ₁ : Formula.var p ∈ Γ₁ :=
    (SimilarityModel.satisfies_var _ _ _).mp (hsat_know t₁ hcap)
  exact hΓ₁mcs.2.1 ⟨.var p, setProvable_mem hpΓ₁, setProvable_mem (hΓ₁sub rfl)⟩

/-! ### Repaired Group-Closed Finitary Closure, Language Preservation, and Finiteness -/

/-- Repaired group-closed finitary closure `cl_L(θ)`, closing `D_G` and `F_G` over all groups
`H : Group Ag` when `L.hasD = true` and `L.hasF = true` respectively. -/
inductive closedClosure {PropVar Ag : Type*} (L : Language) (θ : Formula PropVar Ag) :
    Formula PropVar Ag → Prop
  | self : closedClosure L θ θ
  | sub_neg {ψ : Formula PropVar Ag} : closedClosure L θ (.neg ψ) → closedClosure L θ ψ
  | sub_imp_left {ψ χ : Formula PropVar Ag} : closedClosure L θ (.imp ψ χ) → closedClosure L θ ψ
  | sub_imp_right {ψ χ : Formula PropVar Ag} : closedClosure L θ (.imp ψ χ) → closedClosure L θ χ
  | sub_know {a : Ag} {ψ : Formula PropVar Ag} : closedClosure L θ (.know a ψ) → closedClosure L θ ψ
  | sub_common {G : Group Ag} {ψ : Formula PropVar Ag} :
      closedClosure L θ (.common G ψ) → closedClosure L θ ψ
  | sub_dist {G : Group Ag} {ψ : Formula PropVar Ag} :
      closedClosure L θ (.dist G ψ) → closedClosure L θ ψ
  | sub_field {G : Group Ag} {ψ : Formula PropVar Ag} :
      closedClosure L θ (.field G ψ) → closedClosure L θ ψ
  | singleNeg {ψ : Formula PropVar Ag} : closedClosure L θ ψ → closedClosure L θ ψ.singleNeg
  | know_dist (hD : L.hasD = true) {a : Ag} {ψ : Formula PropVar Ag} :
      closedClosure L θ (.know a ψ) → closedClosure L θ (.dist (Group.singleton a) ψ)
  | know_field (hF : L.hasF = true) {a : Ag} {ψ : Formula PropVar Ag} :
      closedClosure L θ (.know a ψ) → closedClosure L θ (.field (Group.singleton a) ψ)
  | dist_singleton {a : Ag} {ψ : Formula PropVar Ag} :
      closedClosure L θ (.dist (Group.singleton a) ψ) → closedClosure L θ (.know a ψ)
  | dist_group (hD : L.hasD = true) {G H : Group Ag} {ψ : Formula PropVar Ag} :
      closedClosure L θ (.dist G ψ) → closedClosure L θ (.dist H ψ)
  | common_know {G : Group Ag} {ψ : Formula PropVar Ag} {a : Ag} :
      a ∈ G → closedClosure L θ (.common G ψ) → closedClosure L θ (.know a ψ)
  | common_know_common {G : Group Ag} {ψ : Formula PropVar Ag} {a : Ag} :
      a ∈ G → closedClosure L θ (.common G ψ) → closedClosure L θ (.know a (.common G ψ))
  | field_know {G : Group Ag} {ψ : Formula PropVar Ag} {a : Ag} :
      a ∈ G → closedClosure L θ (.field G ψ) → closedClosure L θ (.know a ψ)
  | field_group (hF : L.hasF = true) {G H : Group Ag} {ψ : Formula PropVar Ag} :
      closedClosure L θ (.field G ψ) → closedClosure L θ (.field H ψ)

/-- Every formula in `closedClosure L θ` belongs to `L` whenever `θ` does. -/
theorem closedClosure_inLanguage {PropVar Ag : Type*} {L : Language} {θ : Formula PropVar Ag}
    (hθ : θ.inLanguage L = true) {φ : Formula PropVar Ag} (hφ : closedClosure L θ φ) :
    φ.inLanguage L = true := by
  induction hφ with
  | self => exact hθ
  | sub_neg _ ih | sub_know _ ih | common_know_common _ _ ih => simpa using ih
  | sub_imp_left _ ih =>
    simp only [Formula.inLanguage_imp, Bool.and_eq_true] at ih; exact ih.1
  | sub_imp_right _ ih =>
    simp only [Formula.inLanguage_imp, Bool.and_eq_true] at ih; exact ih.2
  | sub_common _ ih | common_know _ _ ih =>
    simp only [Formula.inLanguage_common, Bool.and_eq_true] at ih; exact ih.2
  | sub_dist _ ih | dist_singleton _ ih =>
    simp only [Formula.inLanguage_dist, Bool.and_eq_true] at ih; exact ih.2
  | sub_field _ ih | field_know _ _ ih =>
    simp only [Formula.inLanguage_field, Bool.and_eq_true] at ih; exact ih.2
  | singleNeg _ ih =>
    cases ‹Formula PropVar Ag› <;>
      simp only [Formula.singleNeg_var, Formula.singleNeg_neg, Formula.singleNeg_imp,
        Formula.singleNeg_know, Formula.singleNeg_common, Formula.singleNeg_dist,
        Formula.singleNeg_field, Formula.inLanguage_neg] at ih ⊢ <;> exact ih
  | know_dist hD _ ih =>
    simp only [Formula.inLanguage_dist, Bool.and_eq_true]; exact ⟨hD, by simpa using ih⟩
  | know_field hF _ ih =>
    simp only [Formula.inLanguage_field, Bool.and_eq_true]; exact ⟨hF, by simpa using ih⟩
  | dist_group hD _ ih =>
    simp only [Formula.inLanguage_dist, Bool.and_eq_true] at ih ⊢; exact ⟨hD, ih.2⟩
  | field_group hF _ ih =>
    simp only [Formula.inLanguage_field, Bool.and_eq_true] at ih ⊢; exact ⟨hF, ih.2⟩

/-- Over a finite agent type, `{φ | closedClosure L θ φ}` is finite for every formula `θ`. -/
theorem finite_closedClosure {PropVar Ag : Type*} [Finite Ag] (L : Language)
    (θ : Formula PropVar Ag) : {φ | closedClosure L θ φ}.Finite := by
  classical
  let _ : Fintype Ag := Fintype.ofFinite Ag
  let B₀ : Finset (Formula PropVar Ag) := θ.subformulas
  let M₁ : Finset (Formula PropVar Ag) :=
    B₀ ∪ (Finset.univ.biUnion fun a : Ag ↦ B₀.image (.know a)) ∪
      (Finset.univ.biUnion fun G : Group Ag ↦ B₀.image (.dist G)) ∪
      (Finset.univ.biUnion fun G : Group Ag ↦ B₀.image (.field G))
  let B : Finset (Formula PropVar Ag) := M₁ ∪ M₁.image Formula.neg
  have hM₁ : ∀ {η}, η ∈ M₁ ↔ η ∈ B₀ ∨ (∃ a ψ, ψ ∈ B₀ ∧ η = .know a ψ) ∨
      (∃ G ψ, ψ ∈ B₀ ∧ η = .dist G ψ) ∨ (∃ G ψ, ψ ∈ B₀ ∧ η = .field G ψ) := by
    intro η; simp only [M₁, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, or_assoc, eq_comm]
  have hB₀ : ∀ {χ}, χ ∈ B₀ → χ ∈ B := fun h ↦ Finset.mem_union_left _ (hM₁.mpr (Or.inl h))
  have hknow : ∀ {a ψ}, ψ ∈ B₀ → Formula.know a ψ ∈ B :=
    fun h ↦ Finset.mem_union_left _ (hM₁.mpr (Or.inr (Or.inl ⟨_, _, h, rfl⟩)))
  have hdist : ∀ {G ψ}, ψ ∈ B₀ → Formula.dist G ψ ∈ B :=
    fun h ↦ Finset.mem_union_left _ (hM₁.mpr (Or.inr (Or.inr (Or.inl ⟨_, _, h, rfl⟩))))
  have hfield : ∀ {G ψ}, ψ ∈ B₀ → Formula.field G ψ ∈ B :=
    fun h ↦ Finset.mem_union_left _ (hM₁.mpr (Or.inr (Or.inr (Or.inr ⟨_, _, h, rfl⟩))))
  have hsub_neg : ∀ {ψ}, Formula.neg ψ ∈ B → ψ ∈ B := by
    intro ψ h; rcases Finset.mem_union.mp h with hM | hNeg
    · rcases hM₁.mp hM with h0 | ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩
      · exact hB₀ (subformulas_neg_mem h0)
      · cases hc
      · cases hc
      · cases hc
    · rcases Finset.mem_image.mp hNeg with ⟨η, hη, hc⟩
      injection hc with hEq; exact hEq ▸ Finset.mem_union_left _ hη
  have hsub_M₁ : ∀ {χ}, χ ∈ B → (∀ η, χ ≠ .neg η) → χ ∈ M₁ := fun h hne ↦
    (Finset.mem_union.mp h).resolve_right fun hNeg ↦ by
      rcases Finset.mem_image.mp hNeg with ⟨η, _, hc⟩; exact hne η hc.symm
  have hsub_know : ∀ {a ψ}, Formula.know a ψ ∈ B → ψ ∈ B₀ := fun {a ψ} h ↦ by
    rcases hM₁.mp (hsub_M₁ h (by simp)) with h0 | ⟨_, _, hψ, hc⟩ | ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩
    · exact subformulas_know_mem h0
    · injection hc with _ h2; exact h2 ▸ hψ
    · cases hc
    · cases hc
  have hsub_dist : ∀ {G ψ}, Formula.dist G ψ ∈ B → ψ ∈ B₀ := fun {G ψ} h ↦ by
    rcases hM₁.mp (hsub_M₁ h (by simp)) with h0 | ⟨_, _, _, hc⟩ | ⟨_, _, hψ, hc⟩ | ⟨_, _, _, hc⟩
    · exact subformulas_dist_mem h0
    · cases hc
    · injection hc with _ h2; exact h2 ▸ hψ
    · cases hc
  have hsub_field : ∀ {G ψ}, Formula.field G ψ ∈ B → ψ ∈ B₀ := fun {G ψ} h ↦ by
    rcases hM₁.mp (hsub_M₁ h (by simp)) with h0 | ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩ | ⟨_, _, hψ, hc⟩
    · exact subformulas_field_mem h0
    · cases hc
    · cases hc
    · injection hc with _ h2; exact h2 ▸ hψ
  have hsub_com : ∀ {G ψ}, Formula.common G ψ ∈ B → Formula.common G ψ ∈ B₀ := fun {G ψ} h ↦ by
    rcases hM₁.mp (hsub_M₁ h (by simp)) with h0 | ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩
    · exact h0
    · cases hc
    · cases hc
    · cases hc
  have hsubB : ∀ {φ}, closedClosure L θ φ → φ ∈ B := by
    intro φ hφ
    induction hφ with
  | self => exact hB₀ (self_mem_subformulas θ)
  | sub_neg _ ih => exact hsub_neg ih
  | sub_imp_left _ ih =>
    rcases hM₁.mp (hsub_M₁ ih (by simp)) with h0 | ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩
    · exact hB₀ (subformulas_imp_mem h0).1
    · cases hc
    · cases hc
    · cases hc
  | sub_imp_right _ ih =>
    rcases hM₁.mp (hsub_M₁ ih (by simp)) with h0 | ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩
    · exact hB₀ (subformulas_imp_mem h0).2
    · cases hc
    · cases hc
    · cases hc
  | sub_know _ ih => exact hB₀ (hsub_know ih)
  | sub_common _ ih => exact hB₀ (subformulas_common_mem (hsub_com ih))
  | sub_dist _ ih => exact hB₀ (hsub_dist ih)
  | sub_field _ ih => exact hB₀ (hsub_field ih)
  | singleNeg _ ih =>
    rename_i ψ _
    cases ψ with
    | neg _ => exact hsub_neg ih
    | _ => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hsub_M₁ ih (by simp)))
  | know_dist _ _ ih => exact hdist (hsub_know ih)
  | know_field _ _ ih => exact hfield (hsub_know ih)
  | dist_singleton _ ih => exact hknow (hsub_dist ih)
  | dist_group _ _ ih => exact hdist (hsub_dist ih)
  | common_know _ _ ih => exact hknow (subformulas_common_mem (hsub_com ih))
  | common_know_common _ _ ih => exact hknow (hsub_com ih)
  | field_know _ _ ih => exact hknow (hsub_field ih)
  | field_group _ _ ih => exact hfield (hsub_field ih)
  exact Finite.of_injective (fun x : {φ | closedClosure L θ φ} ↦ (⟨x.1, hsubB x.2⟩ : B))
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

end Papers.arxiv_2407_00687
