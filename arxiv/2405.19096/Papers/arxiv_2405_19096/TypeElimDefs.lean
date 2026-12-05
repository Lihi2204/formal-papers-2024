module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Filippo De Bortoli,
   Patrick Koopmann, "The Precise Complexity of Reasoning in $\mathcal{ALC}$ with
   $\omega$-Admissible Concrete Domains (Extended Version)", arXiv:2405.19096,
   https://arxiv.org/abs/2405.19096. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19096.Encoding

import Mathlib.Data.List.Dedup

/-!
# Types, Local Systems, Augmented Types, and Type Elimination

This module formalizes Section 3 definitions (`dfn:type`, `dfn:local-system`, `dfn:augmented-type`,
`dfn:abox-type`) and the type elimination algorithm (`alg:elimination`) of Borgwardt, De Bortoli,
and Koopmann (`arXiv:2405.19096`, `main.tex:358-509`), together with the literal unguarded
variants used to certify the formalization notes in `Witness.lean`.

## Main definitions

* `Concept.subconcepts`, `Ontology.subconcepts`, `Ontology.closureM`: subconcept closure
  $\mathcal{M}$ closed under single negation (`main.tex:361`).
* `Ontology.roles`, `Ontology.feats`, `Ontology.aboxInds`: role, feature, and ABox individual
  signatures of an ontology.
* `Ontology.nEx`, `Ontology.nCD`, `Ontology.nAr`, `Ontology.nO`: successor bound
  $n_{\mathcal{O}} = n_{\mathsf{ex}} + n_{\mathsf{cd}} \cdot n_{\mathsf{ar}}$ (`main.tex:388-390`).
* `IsType`, `typeOf`: types w.r.t. $\mathcal{O}$ (`dfn:type`, `main.tex:365-382`).
* `LocalVar`, `SuccFun`, `IsLocalSystem`, `mergeLocal`: local constraint systems and merged
  systems $\mathfrak{C} \vartriangleleft_i \mathfrak{C}'$ (`dfn:local-system`, `main.tex:402-435`).
* `AugmentedType`, `IsAugmentedType`, `IsLocallyRealizable`, `Patches`, `SetPatches`: augmented
  types, local realizability, and patching (`dfn:augmented-type`, `main.tex:436-454`).
* `ABoxVar`, `ABoxType`, `IsABoxType`: ABox types (`dfn:abox-type`, `main.tex:468-484`).
* `elimResult`, `TypeElimAccepts`: greatest fixed point of the type elimination algorithm
  (`alg:elimination`, `main.tex:492-509`).
* `PatchesLiteral`, `IsABoxTypeLiteral`, `TypeElimAcceptsLiteral`: literal versions matching
  the unguarded text of `main.tex` for Case-1 counterexamples.
-/

open FirstOrder FirstOrder.Language Cslib.Logic

public section

namespace Papers.arxiv_2405_19096

/-! ### Subconcepts, Closure $\mathcal{M}$, and Signatures -/

/-- List of all subconcepts of a concept `C`. -/
def Concept.subconcepts {L : Language.{0, 0}} : Concept L → List (Concept L)
  | .top => [.top]
  | .atom A => [.atom A]
  | .neg C => .neg C :: C.subconcepts
  | .and C₁ C₂ => .and C₁ C₂ :: (C₁.subconcepts ++ C₂.subconcepts)
  | .or C₁ C₂ => .or C₁ C₂ :: (C₁.subconcepts ++ C₂.subconcepts)
  | .existsRole r C => .existsRole r C :: C.subconcepts
  | .forallRole r C => .forallRole r C :: C.subconcepts
  | .existsCD k P ps => [.existsCD k P ps]
  | .forallCD k P ps => [.forallCD k P ps]

@[simp]
theorem Concept.subconcepts_top {L : Language.{0, 0}} :
    (Concept.top (L := L)).subconcepts = [.top] := by rfl

@[simp]
theorem Concept.subconcepts_atom {L : Language.{0, 0}} (A : ℕ) :
    (Concept.atom (L := L) A).subconcepts = [.atom A] := by rfl

@[simp]
theorem Concept.subconcepts_neg {L : Language.{0, 0}} (C : Concept L) :
    (Concept.neg C).subconcepts = .neg C :: C.subconcepts := by rfl

@[simp]
theorem Concept.subconcepts_and {L : Language.{0, 0}} (C₁ C₂ : Concept L) :
    (Concept.and C₁ C₂).subconcepts = .and C₁ C₂ :: (C₁.subconcepts ++ C₂.subconcepts) := by rfl

@[simp]
theorem Concept.subconcepts_or {L : Language.{0, 0}} (C₁ C₂ : Concept L) :
    (Concept.or C₁ C₂).subconcepts = .or C₁ C₂ :: (C₁.subconcepts ++ C₂.subconcepts) := by rfl

@[simp]
theorem Concept.subconcepts_existsRole {L : Language.{0, 0}} (r : ℕ) (C : Concept L) :
    (Concept.existsRole r C).subconcepts = .existsRole r C :: C.subconcepts := by rfl

@[simp]
theorem Concept.subconcepts_forallRole {L : Language.{0, 0}} (r : ℕ) (C : Concept L) :
    (Concept.forallRole r C).subconcepts = .forallRole r C :: C.subconcepts := by rfl

@[simp]
theorem Concept.subconcepts_existsCD {L : Language.{0, 0}} (k : ℕ) (P : L.Relations k)
    (ps : Fin k → FeaturePath) :
    (Concept.existsCD k P ps).subconcepts = [.existsCD k P ps] := by rfl

@[simp]
theorem Concept.subconcepts_forallCD {L : Language.{0, 0}} (k : ℕ) (P : L.Relations k)
    (ps : Fin k → FeaturePath) :
    (Concept.forallCD k P ps).subconcepts = [.forallCD k P ps] := by rfl

theorem Concept.self_mem_subconcepts {L : Language.{0, 0}} (C : Concept L) :
    C ∈ C.subconcepts := by
  cases C <;> simp [Concept.subconcepts]

theorem Concept.subconcepts_trans {L : Language.{0, 0}} {C D E : Concept L}
    (hDE : E ∈ D.subconcepts) (hCD : D ∈ C.subconcepts) : E ∈ C.subconcepts := by
  induction C with
  | top | atom _ | existsCD _ _ _ | forallCD _ _ _ =>
    simp only [Concept.subconcepts, List.mem_singleton] at hCD
    rwa [hCD] at hDE
  | neg C' ih =>
    simp only [Concept.subconcepts, List.mem_cons] at hCD ⊢
    rcases hCD with rfl | hmem
    · simp only [Concept.subconcepts, List.mem_cons] at hDE
      exact hDE
    · exact Or.inr (ih hmem)
  | and C₁ C₂ ih₁ ih₂ =>
    simp only [Concept.subconcepts, List.mem_cons, List.mem_append] at hCD ⊢
    rcases hCD with rfl | h₁ | h₂
    · simp only [Concept.subconcepts, List.mem_cons, List.mem_append] at hDE
      exact hDE
    · exact Or.inr (Or.inl (ih₁ h₁))
    · exact Or.inr (Or.inr (ih₂ h₂))
  | or C₁ C₂ ih₁ ih₂ =>
    simp only [Concept.subconcepts, List.mem_cons, List.mem_append] at hCD ⊢
    rcases hCD with rfl | h₁ | h₂
    · simp only [Concept.subconcepts, List.mem_cons, List.mem_append] at hDE
      exact hDE
    · exact Or.inr (Or.inl (ih₁ h₁))
    · exact Or.inr (Or.inr (ih₂ h₂))
  | existsRole r C' ih =>
    simp only [Concept.subconcepts, List.mem_cons] at hCD ⊢
    rcases hCD with rfl | hmem
    · simp only [Concept.subconcepts, List.mem_cons] at hDE
      exact hDE
    · exact Or.inr (ih hmem)
  | forallRole r C' ih =>
    simp only [Concept.subconcepts, List.mem_cons] at hCD ⊢
    rcases hCD with rfl | hmem
    · simp only [Concept.subconcepts, List.mem_cons] at hDE
      exact hDE
    · exact Or.inr (ih hmem)

theorem Concept.isNormalized_of_mem_subconcepts {L : Language.{0, 0}} {C D : Concept L}
    (hC : C.IsNormalized) (hD : D ∈ C.subconcepts) : D.IsNormalized := by
  induction C with
  | top | atom _ | existsCD _ _ _ =>
    simp only [Concept.subconcepts, List.mem_singleton] at hD
    rwa [hD]
  | or _ _ => exact False.elim (Concept.not_isNormalized_or _ _ hC)
  | forallRole _ _ => exact False.elim (Concept.not_isNormalized_forallRole _ _ hC)
  | forallCD _ _ _ => exact False.elim (Concept.not_isNormalized_forallCD _ _ hC)
  | neg C' ih =>
    simp only [Concept.subconcepts, List.mem_cons] at hD
    rcases hD with rfl | hmem
    · exact hC
    · exact ih ((Concept.isNormalized_neg C').mp hC) hmem
  | and C₁ C₂ ih₁ ih₂ =>
    simp only [Concept.subconcepts, List.mem_cons, List.mem_append] at hD
    have ⟨h₁, h₂⟩ := (Concept.isNormalized_and C₁ C₂).mp hC
    rcases hD with rfl | hm₁ | hm₂
    · exact hC
    · exact ih₁ h₁ hm₁
    · exact ih₂ h₂ hm₂
  | existsRole r C' ih =>
    simp only [Concept.subconcepts, List.mem_cons] at hD
    rcases hD with rfl | hmem
    · exact hC
    · exact ih ((Concept.isNormalized_existsRole r C').mp hC) hmem

/-- List of all subconcepts occurring in an ontology `O`. -/
def Ontology.subconcepts {L : Language.{0, 0}} (O : Ontology L) : List (Concept L) :=
  (O.abox.flatMap fun
    | .concept C _ => C.subconcepts
    | .role _ _ _ => []) ++
  (O.tbox.flatMap fun g => g.lhs.subconcepts ++ g.rhs.subconcepts)

theorem Ontology.mem_subconcepts_iff {L : Language.{0, 0}} {O : Ontology L} {C : Concept L} :
    C ∈ O.subconcepts ↔
      (∃ E a, .concept E a ∈ O.abox ∧ C ∈ E.subconcepts) ∨
      (∃ g ∈ O.tbox, C ∈ g.lhs.subconcepts ∨ C ∈ g.rhs.subconcepts) := by
  simp only [Ontology.subconcepts, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (⟨α, hα, hmem⟩ | ⟨g, hg, hmem⟩)
    · cases α with
      | concept E a => exact Or.inl ⟨E, a, hα, hmem⟩
      | role _ _ _ => simp at hmem
    · exact Or.inr ⟨g, hg, hmem⟩
  · rintro (⟨E, a, hα, hmem⟩ | ⟨g, hg, hmem⟩)
    · exact Or.inl ⟨.concept E a, hα, hmem⟩
    · exact Or.inr ⟨g, hg, hmem⟩

/-- List representation of $\mathcal{M}$: all subconcepts of `O` and their negations
(`main.tex:361`). -/
def Ontology.closureMList {L : Language.{0, 0}} (O : Ontology L) : List (Concept L) :=
  O.subconcepts ++ O.subconcepts.map Concept.neg

/-- The set $\mathcal{M}$ of all subconcepts appearing in `O` and their negations
(`main.tex:361`). -/
def Ontology.closureM {L : Language.{0, 0}} (O : Ontology L) : Set (Concept L) :=
  {C | C ∈ O.closureMList}

theorem Ontology.mem_closureM_iff {L : Language.{0, 0}} {O : Ontology L} {C : Concept L} :
    C ∈ O.closureM ↔ C ∈ O.subconcepts ∨ ∃ D ∈ O.subconcepts, .neg D = C := by
  simp only [Ontology.closureM, Set.mem_ofPred_eq, Ontology.closureMList, List.mem_append,
    List.mem_map]

theorem Ontology.mem_subconcepts_of_abox {L : Language.{0, 0}} {O : Ontology L} {C : Concept L}
    {a : ℕ} (h : .concept C a ∈ O.abox) : C ∈ O.subconcepts := by
  simp only [Ontology.subconcepts, List.mem_append, List.mem_flatMap]
  exact Or.inl ⟨.concept C a, h, C.self_mem_subconcepts⟩

theorem Ontology.lhs_mem_subconcepts_of_tbox {L : Language.{0, 0}} {O : Ontology L} {g : GCI L}
    (h : g ∈ O.tbox) : g.lhs ∈ O.subconcepts := by
  simp only [Ontology.subconcepts, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨g, h, Or.inl g.lhs.self_mem_subconcepts⟩

theorem Ontology.rhs_mem_subconcepts_of_tbox {L : Language.{0, 0}} {O : Ontology L} {g : GCI L}
    (h : g ∈ O.tbox) : g.rhs ∈ O.subconcepts := by
  simp only [Ontology.subconcepts, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨g, h, Or.inr g.rhs.self_mem_subconcepts⟩

theorem Ontology.subconcepts_closed {L : Language.{0, 0}} {O : Ontology L} {C D : Concept L}
    (hC : C ∈ O.subconcepts) (hDC : D ∈ C.subconcepts) : D ∈ O.subconcepts := by
  simp only [Ontology.subconcepts, List.mem_append, List.mem_flatMap] at hC ⊢
  rcases hC with ⟨α, hα, hmem⟩ | ⟨g, hg, hmem⟩
  · refine Or.inl ⟨α, hα, ?_⟩
    cases α with
    | concept E a => exact Concept.subconcepts_trans hDC hmem
    | role r a b => simp at hmem
  · refine Or.inr ⟨g, hg, ?_⟩
    rcases hmem with h₁ | h₂
    · exact Or.inl (Concept.subconcepts_trans hDC h₁)
    · exact Or.inr (Concept.subconcepts_trans hDC h₂)

theorem Ontology.mem_closureM_of_neg {L : Language.{0, 0}} {O : Ontology L} {D : Concept L}
    (h : .neg D ∈ O.closureM) : D ∈ O.closureM := by
  rw [Ontology.mem_closureM_iff] at h ⊢
  rcases h with hsub | ⟨E, hE, hEq⟩
  · exact Or.inl (O.subconcepts_closed hsub (by simp [Concept.subconcepts, D.self_mem_subconcepts]))
  · cases hEq
    exact Or.inl hE

theorem Ontology.mem_closureM_of_and_left {L : Language.{0, 0}} {O : Ontology L}
    {C₁ C₂ : Concept L} (h : .and C₁ C₂ ∈ O.closureM) : C₁ ∈ O.closureM := by
  rw [Ontology.mem_closureM_iff] at h ⊢
  rcases h with hsub | ⟨_, _, hEq⟩
  · exact Or.inl (O.subconcepts_closed hsub
      (by simp [Concept.subconcepts, C₁.self_mem_subconcepts]))
  · cases hEq

theorem Ontology.mem_closureM_of_and_right {L : Language.{0, 0}} {O : Ontology L}
    {C₁ C₂ : Concept L} (h : .and C₁ C₂ ∈ O.closureM) : C₂ ∈ O.closureM := by
  rw [Ontology.mem_closureM_iff] at h ⊢
  rcases h with hsub | ⟨_, _, hEq⟩
  · exact Or.inl (O.subconcepts_closed hsub
      (by simp [Concept.subconcepts, C₂.self_mem_subconcepts]))
  · cases hEq

theorem Ontology.mem_closureM_of_existsRole {L : Language.{0, 0}} {O : Ontology L} {r : ℕ}
    {D : Concept L} (h : .existsRole r D ∈ O.closureM) : D ∈ O.closureM := by
  rw [Ontology.mem_closureM_iff] at h ⊢
  rcases h with hsub | ⟨_, _, hEq⟩
  · exact Or.inl (O.subconcepts_closed hsub
      (by simp [Concept.subconcepts, D.self_mem_subconcepts]))
  · cases hEq

theorem Ontology.neg_existsRole_mem_closureM {L : Language.{0, 0}} {O : Ontology L} {r : ℕ}
    {D : Concept L} (h : .existsRole r D ∈ O.closureM) : .neg (.existsRole r D) ∈ O.closureM := by
  rw [Ontology.mem_closureM_iff] at h ⊢
  rcases h with hsub | ⟨_, _, hEq⟩
  · exact Or.inr ⟨.existsRole r D, hsub, rfl⟩
  · cases hEq

theorem Ontology.neg_existsCD_mem_closureM {L : Language.{0, 0}} {O : Ontology L} {k : ℕ}
    {P : L.Relations k} {ps : Fin k → FeaturePath} (h : .existsCD k P ps ∈ O.closureM) :
    .neg (.existsCD k P ps) ∈ O.closureM := by
  rw [Ontology.mem_closureM_iff] at h ⊢
  rcases h with hsub | ⟨_, _, hEq⟩
  · exact Or.inr ⟨.existsCD k P ps, hsub, rfl⟩
  · cases hEq

theorem Ontology.isNormalized_of_mem_closureM {L : Language.{0, 0}} {O : Ontology L}
    (hO : O.IsNormalized) {C : Concept L} (hC : C ∈ O.closureM) : C.IsNormalized := by
  have hsubNorm : ∀ E ∈ O.subconcepts, E.IsNormalized := by
    intro E hE
    simp only [Ontology.subconcepts, List.mem_append, List.mem_flatMap] at hE
    rcases hE with ⟨α, hα, hmem⟩ | ⟨g, hg, hmem⟩
    · have := hO.abox_norm α hα
      cases α with
      | concept F a => exact Concept.isNormalized_of_mem_subconcepts this hmem
      | role r a b => simp at hmem
    · have := hO.tbox_norm g hg
      rcases hmem with h₁ | h₂
      · exact Concept.isNormalized_of_mem_subconcepts this.1 h₁
      · exact Concept.isNormalized_of_mem_subconcepts this.2 h₂
  rw [Ontology.mem_closureM_iff] at hC
  rcases hC with hsub | ⟨D, hD, rfl⟩
  · exact hsubNorm C hsub
  · exact (Concept.isNormalized_neg D).mpr (hsubNorm D hD)

/-- Role names occurring in a `FeaturePath`. -/
def FeaturePath.roles : FeaturePath → List ℕ
  | .feat _ => []
  | .roleFeat r _ => [r]

@[simp]
theorem FeaturePath.roles_feat (f : ℕ) : (FeaturePath.feat f).roles = [] := by rfl

@[simp]
theorem FeaturePath.roles_roleFeat (r f : ℕ) : (FeaturePath.roleFeat r f).roles = [r] := by rfl

/-- Feature name occurring in a `FeaturePath`. -/
def FeaturePath.featName : FeaturePath → ℕ
  | .feat f => f
  | .roleFeat _ f => f

@[simp]
theorem FeaturePath.featName_feat (f : ℕ) : (FeaturePath.feat f).featName = f := by
  rfl

@[simp]
theorem FeaturePath.featName_roleFeat (r f : ℕ) : (FeaturePath.roleFeat r f).featName = f := by
  rfl

/-- List of all role names occurring in a concept. -/
def Concept.roles {L : Language.{0, 0}} : Concept L → List ℕ
  | .top | .atom _ => []
  | .neg C => C.roles
  | .and C₁ C₂ | .or C₁ C₂ => C₁.roles ++ C₂.roles
  | .existsRole r C | .forallRole r C => r :: C.roles
  | .existsCD _ _ ps | .forallCD _ _ ps => (List.ofFn ps).flatMap FeaturePath.roles

@[simp]
theorem Concept.roles_top {L : Language.{0, 0}} : (Concept.top (L := L)).roles = [] := by rfl

@[simp]
theorem Concept.roles_atom {L : Language.{0, 0}} (A : ℕ) :
    (Concept.atom (L := L) A).roles = [] := by rfl

@[simp]
theorem Concept.roles_neg {L : Language.{0, 0}} (C : Concept L) :
    (Concept.neg C).roles = C.roles := by rfl

@[simp]
theorem Concept.roles_and {L : Language.{0, 0}} (C₁ C₂ : Concept L) :
    (Concept.and C₁ C₂).roles = C₁.roles ++ C₂.roles := by rfl

@[simp]
theorem Concept.roles_or {L : Language.{0, 0}} (C₁ C₂ : Concept L) :
    (Concept.or C₁ C₂).roles = C₁.roles ++ C₂.roles := by rfl

@[simp]
theorem Concept.roles_existsRole {L : Language.{0, 0}} (r : ℕ) (C : Concept L) :
    (Concept.existsRole r C).roles = r :: C.roles := by rfl

@[simp]
theorem Concept.roles_forallRole {L : Language.{0, 0}} (r : ℕ) (C : Concept L) :
    (Concept.forallRole r C).roles = r :: C.roles := by rfl

@[simp]
theorem Concept.roles_existsCD {L : Language.{0, 0}} (k : ℕ) (P : L.Relations k)
    (ps : Fin k → FeaturePath) :
    (Concept.existsCD k P ps).roles = (List.ofFn ps).flatMap FeaturePath.roles := by rfl

@[simp]
theorem Concept.roles_forallCD {L : Language.{0, 0}} (k : ℕ) (P : L.Relations k)
    (ps : Fin k → FeaturePath) :
    (Concept.forallCD k P ps).roles = (List.ofFn ps).flatMap FeaturePath.roles := by rfl

/-- List of all concrete feature names occurring in a concept. -/
def Concept.feats {L : Language.{0, 0}} : Concept L → List ℕ
  | .top | .atom _ => []
  | .neg C => C.feats
  | .and C₁ C₂ | .or C₁ C₂ => C₁.feats ++ C₂.feats
  | .existsRole _ C | .forallRole _ C => C.feats
  | .existsCD _ _ ps | .forallCD _ _ ps => (List.ofFn ps).map FeaturePath.featName

@[simp]
theorem Concept.feats_top {L : Language.{0, 0}} : (Concept.top (L := L)).feats = [] := by rfl

@[simp]
theorem Concept.feats_atom {L : Language.{0, 0}} (A : ℕ) :
    (Concept.atom (L := L) A).feats = [] := by rfl

@[simp]
theorem Concept.feats_neg {L : Language.{0, 0}} (C : Concept L) :
    (Concept.neg C).feats = C.feats := by rfl

@[simp]
theorem Concept.feats_and {L : Language.{0, 0}} (C₁ C₂ : Concept L) :
    (Concept.and C₁ C₂).feats = C₁.feats ++ C₂.feats := by rfl

@[simp]
theorem Concept.feats_or {L : Language.{0, 0}} (C₁ C₂ : Concept L) :
    (Concept.or C₁ C₂).feats = C₁.feats ++ C₂.feats := by rfl

@[simp]
theorem Concept.feats_existsRole {L : Language.{0, 0}} (r : ℕ) (C : Concept L) :
    (Concept.existsRole r C).feats = C.feats := by rfl

@[simp]
theorem Concept.feats_forallRole {L : Language.{0, 0}} (r : ℕ) (C : Concept L) :
    (Concept.forallRole r C).feats = C.feats := by rfl

@[simp]
theorem Concept.feats_existsCD {L : Language.{0, 0}} (k : ℕ) (P : L.Relations k)
    (ps : Fin k → FeaturePath) :
    (Concept.existsCD k P ps).feats = (List.ofFn ps).map FeaturePath.featName := by rfl

@[simp]
theorem Concept.feats_forallCD {L : Language.{0, 0}} (k : ℕ) (P : L.Relations k)
    (ps : Fin k → FeaturePath) :
    (Concept.forallCD k P ps).feats = (List.ofFn ps).map FeaturePath.featName := by rfl

/-- List of all role names occurring in an ontology `O` ($\mathsf{N_R}(\mathcal{O})$). -/
def Ontology.rolesList {L : Language.{0, 0}} (O : Ontology L) : List ℕ :=
  (O.abox.flatMap fun
    | .concept C _ => C.roles
    | .role r _ _ => [r]) ++
  (O.tbox.flatMap fun g => g.lhs.roles ++ g.rhs.roles)

/-- Set $\mathsf{N_R}(\mathcal{O})$ of role names occurring in `O`. -/
def Ontology.roles {L : Language.{0, 0}} (O : Ontology L) : Set ℕ :=
  {r | r ∈ O.rolesList}

/-- List of all feature names occurring in an ontology `O` ($\mathsf{N_F}(\mathcal{O})$). -/
def Ontology.featsList {L : Language.{0, 0}} (O : Ontology L) : List ℕ :=
  (O.abox.flatMap fun
    | .concept C _ => C.feats
    | .role _ _ _ => []) ++
  (O.tbox.flatMap fun g => g.lhs.feats ++ g.rhs.feats)

/-- Set $\mathsf{N_F}(\mathcal{O})$ of feature names occurring in `O`. -/
def Ontology.feats {L : Language.{0, 0}} (O : Ontology L) : Set ℕ :=
  {f | f ∈ O.featsList}

/-- List of all individual names occurring in the ABox of `O` ($\mathsf{N_I}(\mathcal{A})$). -/
def Ontology.aboxIndsList {L : Language.{0, 0}} (O : Ontology L) : List ℕ :=
  O.abox.flatMap fun
    | .concept _ a => [a]
    | .role _ a b => [a, b]

/-- Set $\mathsf{N_I}(\mathcal{A})$ of individual names occurring in the ABox of `O`. -/
def Ontology.aboxInds {L : Language.{0, 0}} (O : Ontology L) : Set ℕ :=
  {a | a ∈ O.aboxIndsList}

@[simp]
theorem Ontology.mem_roles_iff {L : Language.{0, 0}} {O : Ontology L} {r : ℕ} :
    r ∈ O.roles ↔ r ∈ O.rolesList := by
  rfl

@[simp]
theorem Ontology.mem_feats_iff {L : Language.{0, 0}} {O : Ontology L} {f : ℕ} :
    f ∈ O.feats ↔ f ∈ O.featsList := by
  rfl

@[simp]
theorem Ontology.mem_aboxInds_iff {L : Language.{0, 0}} {O : Ontology L} {a : ℕ} :
    a ∈ O.aboxInds ↔ a ∈ O.aboxIndsList := by
  rfl

theorem Ontology.mem_rolesList_iff {L : Language.{0, 0}} {O : Ontology L} {r : ℕ} :
    r ∈ O.rolesList ↔
      (∃ C a, .concept C a ∈ O.abox ∧ r ∈ C.roles) ∨
      (∃ a b, .role r a b ∈ O.abox) ∨
      (∃ g ∈ O.tbox, r ∈ g.lhs.roles ∨ r ∈ g.rhs.roles) := by
  simp only [Ontology.rolesList, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (⟨α, hα, hmem⟩ | ⟨g, hg, hmem⟩)
    · cases α with
      | concept C a => exact Or.inl ⟨C, a, hα, hmem⟩
      | role s a b =>
        simp only [List.mem_singleton] at hmem
        subst hmem
        exact Or.inr (Or.inl ⟨a, b, hα⟩)
    · exact Or.inr (Or.inr ⟨g, hg, hmem⟩)
  · rintro (⟨C, a, hα, hmem⟩ | ⟨a, b, hα⟩ | ⟨g, hg, hmem⟩)
    · exact Or.inl ⟨.concept C a, hα, hmem⟩
    · exact Or.inl ⟨.role r a b, hα, by simp⟩
    · exact Or.inr ⟨g, hg, hmem⟩

theorem Ontology.mem_featsList_iff {L : Language.{0, 0}} {O : Ontology L} {f : ℕ} :
    f ∈ O.featsList ↔
      (∃ C a, .concept C a ∈ O.abox ∧ f ∈ C.feats) ∨
      (∃ g ∈ O.tbox, f ∈ g.lhs.feats ∨ f ∈ g.rhs.feats) := by
  simp only [Ontology.featsList, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (⟨α, hα, hmem⟩ | ⟨g, hg, hmem⟩)
    · cases α with
      | concept C a => exact Or.inl ⟨C, a, hα, hmem⟩
      | role _ _ _ => simp at hmem
    · exact Or.inr ⟨g, hg, hmem⟩
  · rintro (⟨C, a, hα, hmem⟩ | ⟨g, hg, hmem⟩)
    · exact Or.inl ⟨.concept C a, hα, hmem⟩
    · exact Or.inr ⟨g, hg, hmem⟩

theorem Ontology.mem_aboxIndsList_iff {L : Language.{0, 0}} {O : Ontology L} {a : ℕ} :
    a ∈ O.aboxIndsList ↔
      (∃ C, .concept C a ∈ O.abox) ∨
      (∃ r b, .role r a b ∈ O.abox ∨ .role r b a ∈ O.abox) := by
  simp only [Ontology.aboxIndsList, List.mem_flatMap]
  constructor
  · rintro ⟨α, hα, hmem⟩
    cases α with
    | concept C b =>
      simp only [List.mem_singleton] at hmem
      subst hmem
      exact Or.inl ⟨C, hα⟩
    | role r b c =>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact Or.inr ⟨r, c, Or.inl hα⟩
      · exact Or.inr ⟨r, b, Or.inr hα⟩
  · rintro (⟨C, hα⟩ | ⟨r, b, hα | hα⟩)
    · exact ⟨.concept C a, hα, by simp⟩
    · exact ⟨.role r a b, hα, by simp⟩
    · exact ⟨.role r b a, hα, by simp⟩

theorem Ontology.mem_roles_of_abox_role {L : Language.{0, 0}} {O : Ontology L} {r a b : ℕ}
    (h : .role r a b ∈ O.abox) : r ∈ O.roles := by
  simp only [Ontology.roles, Set.mem_ofPred_eq, Ontology.rolesList, List.mem_append,
    List.mem_flatMap]
  exact Or.inl ⟨.role r a b, h, by simp⟩

theorem Ontology.mem_aboxInds_of_concept {L : Language.{0, 0}} {O : Ontology L} {C : Concept L}
    {a : ℕ} (h : .concept C a ∈ O.abox) : a ∈ O.aboxInds := by
  simp only [Ontology.aboxInds, Set.mem_ofPred_eq, Ontology.aboxIndsList, List.mem_flatMap]
  exact ⟨.concept C a, h, by simp⟩

theorem Ontology.mem_aboxInds_of_role_left {L : Language.{0, 0}} {O : Ontology L} {r a b : ℕ}
    (h : .role r a b ∈ O.abox) : a ∈ O.aboxInds := by
  simp only [Ontology.aboxInds, Set.mem_ofPred_eq, Ontology.aboxIndsList, List.mem_flatMap]
  exact ⟨.role r a b, h, by simp⟩

theorem Ontology.mem_aboxInds_of_role_right {L : Language.{0, 0}} {O : Ontology L} {r a b : ℕ}
    (h : .role r a b ∈ O.abox) : b ∈ O.aboxInds := by
  simp only [Ontology.aboxInds, Set.mem_ofPred_eq, Ontology.aboxIndsList, List.mem_flatMap]
  exact ⟨.role r a b, h, by simp⟩

theorem Concept.roles_of_subconcept {L : Language.{0, 0}} {C D : Concept L}
    (h : D ∈ C.subconcepts) : ∀ r ∈ D.roles, r ∈ C.roles := by
  induction C with
  | top | atom _ | existsCD _ _ _ | forallCD _ _ _ =>
    simp only [Concept.subconcepts, List.mem_singleton] at h
    subst h
    exact fun _ hr => hr
  | neg C' ih =>
    simp only [Concept.subconcepts, List.mem_cons] at h
    rcases h with rfl | hmem
    · exact fun _ hr => hr
    · exact ih hmem
  | and C₁ C₂ ih₁ ih₂ =>
    simp only [Concept.subconcepts, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h₁ | h₂
    · exact fun _ hr => hr
    · intro r hr; exact List.mem_append_left _ (ih₁ h₁ r hr)
    · intro r hr; exact List.mem_append_right _ (ih₂ h₂ r hr)
  | or C₁ C₂ ih₁ ih₂ =>
    simp only [Concept.subconcepts, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h₁ | h₂
    · exact fun _ hr => hr
    · intro r hr; exact List.mem_append_left _ (ih₁ h₁ r hr)
    · intro r hr; exact List.mem_append_right _ (ih₂ h₂ r hr)
  | existsRole s C' ih =>
    simp only [Concept.subconcepts, List.mem_cons] at h
    rcases h with rfl | hmem
    · exact fun _ hr => hr
    · intro r hr; exact List.mem_cons_of_mem s (ih hmem r hr)
  | forallRole s C' ih =>
    simp only [Concept.subconcepts, List.mem_cons] at h
    rcases h with rfl | hmem
    · exact fun _ hr => hr
    · intro r hr; exact List.mem_cons_of_mem s (ih hmem r hr)

theorem Concept.feats_of_subconcept {L : Language.{0, 0}} {C D : Concept L}
    (h : D ∈ C.subconcepts) : ∀ f ∈ D.feats, f ∈ C.feats := by
  induction C with
  | top | atom _ | existsCD _ _ _ | forallCD _ _ _ =>
    simp only [Concept.subconcepts, List.mem_singleton] at h
    subst h
    exact fun _ hf => hf
  | neg C' ih =>
    simp only [Concept.subconcepts, List.mem_cons] at h
    rcases h with rfl | hmem
    · exact fun _ hf => hf
    · exact ih hmem
  | and C₁ C₂ ih₁ ih₂ =>
    simp only [Concept.subconcepts, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h₁ | h₂
    · exact fun _ hf => hf
    · intro f hf; exact List.mem_append_left _ (ih₁ h₁ f hf)
    · intro f hf; exact List.mem_append_right _ (ih₂ h₂ f hf)
  | or C₁ C₂ ih₁ ih₂ =>
    simp only [Concept.subconcepts, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h₁ | h₂
    · exact fun _ hf => hf
    · intro f hf; exact List.mem_append_left _ (ih₁ h₁ f hf)
    · intro f hf; exact List.mem_append_right _ (ih₂ h₂ f hf)
  | existsRole _ C' ih =>
    simp only [Concept.subconcepts, List.mem_cons] at h
    rcases h with rfl | hmem
    · exact fun _ hf => hf
    · exact ih hmem
  | forallRole _ C' ih =>
    simp only [Concept.subconcepts, List.mem_cons] at h
    rcases h with rfl | hmem
    · exact fun _ hf => hf
    · exact ih hmem

theorem Ontology.role_mem_of_existsRole {L : Language.{0, 0}} {O : Ontology L} {r : ℕ}
    {C : Concept L} (h : .existsRole r C ∈ O.closureM) : r ∈ O.roles := by
  rw [Ontology.mem_closureM_iff] at h
  rcases h with hsub | ⟨_, _, hEq⟩
  · simp only [Ontology.subconcepts, List.mem_append, List.mem_flatMap] at hsub
    simp only [Ontology.roles, Set.mem_ofPred_eq, Ontology.rolesList, List.mem_append,
      List.mem_flatMap]
    rcases hsub with ⟨α, hα, hmem⟩ | ⟨g, hg, hmem⟩
    · refine Or.inl ⟨α, hα, ?_⟩
      cases α with
      | concept E a => exact Concept.roles_of_subconcept hmem r (by simp [Concept.roles])
      | role _ _ _ => simp at hmem
    · refine Or.inr ⟨g, hg, ?_⟩
      rcases hmem with h₁ | h₂
      · exact Or.inl (Concept.roles_of_subconcept h₁ r (by simp [Concept.roles]))
      · exact Or.inr (Concept.roles_of_subconcept h₂ r (by simp [Concept.roles]))
  · cases hEq

theorem Ontology.role_mem_of_existsCD {L : Language.{0, 0}} {O : Ontology L} {k : ℕ}
    {P : L.Relations k} {ps : Fin k → FeaturePath} (h : .existsCD k P ps ∈ O.closureM)
    {i : Fin k} {r f : ℕ} (hi : ps i = .roleFeat r f) : r ∈ O.roles := by
  rw [Ontology.mem_closureM_iff] at h
  rcases h with hsub | ⟨_, _, hEq⟩
  · have hr : r ∈ (Concept.existsCD k P ps).roles := by
      simp only [Concept.roles, List.mem_flatMap]
      exact ⟨ps i, by rw [List.mem_ofFn]; exact ⟨i, rfl⟩, by simp [hi, FeaturePath.roles]⟩
    simp only [Ontology.subconcepts, List.mem_append, List.mem_flatMap] at hsub
    simp only [Ontology.roles, Set.mem_ofPred_eq, Ontology.rolesList, List.mem_append,
      List.mem_flatMap]
    rcases hsub with ⟨α, hα, hmem⟩ | ⟨g, hg, hmem⟩
    · refine Or.inl ⟨α, hα, ?_⟩
      cases α with
      | concept E a => exact Concept.roles_of_subconcept hmem r hr
      | role _ _ _ => simp at hmem
    · refine Or.inr ⟨g, hg, ?_⟩
      rcases hmem with h₁ | h₂
      · exact Or.inl (Concept.roles_of_subconcept h₁ r hr)
      · exact Or.inr (Concept.roles_of_subconcept h₂ r hr)
  · cases hEq

theorem Ontology.feat_mem_of_existsCD {L : Language.{0, 0}} {O : Ontology L} {k : ℕ}
    {P : L.Relations k} {ps : Fin k → FeaturePath} (h : .existsCD k P ps ∈ O.closureM)
    (i : Fin k) : (ps i).featName ∈ O.feats := by
  rw [Ontology.mem_closureM_iff] at h
  rcases h with hsub | ⟨_, _, hEq⟩
  · have hf : (ps i).featName ∈ (Concept.existsCD k P ps).feats := by
      simp only [Concept.feats, List.mem_map]
      exact ⟨ps i, by rw [List.mem_ofFn]; exact ⟨i, rfl⟩, rfl⟩
    simp only [Ontology.subconcepts, List.mem_append, List.mem_flatMap] at hsub
    simp only [Ontology.feats, Set.mem_ofPred_eq, Ontology.featsList, List.mem_append,
      List.mem_flatMap]
    rcases hsub with ⟨α, hα, hmem⟩ | ⟨g, hg, hmem⟩
    · refine Or.inl ⟨α, hα, ?_⟩
      cases α with
      | concept E a => exact Concept.feats_of_subconcept hmem _ hf
      | role _ _ _ => simp at hmem
    · refine Or.inr ⟨g, hg, ?_⟩
      rcases hmem with h₁ | h₂
      · exact Or.inl (Concept.feats_of_subconcept h₁ _ hf)
      · exact Or.inr (Concept.feats_of_subconcept h₂ _ hf)
  · cases hEq

/-! ### Successor Bound $n_{\mathcal{O}}$ (`main.tex:388-390`) -/

/-- Decidable equality on `Concept L` derived from a finite vocabulary `v` via `Concept.toRPN`. -/
def conceptDecEq {L : Language.{0, 0}} (v : Vocabulary L) : DecidableEq (Concept L) :=
  fun C₁ C₂ => decidable_of_iff (C₁.toRPN v = C₂.toRPN v) (Concept.toRPN_injective v).eq_iff

/-- Deduplicated list of all existential role restrictions $\exists r.C \in \mathcal{M}$. -/
def Ontology.exList {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    List (Concept L) :=
  let _ := conceptDecEq v
  (O.closureMList.filter fun | .existsRole _ _ => true | _ => false).dedup

/-- Deduplicated list of all existential CD-restrictions in $\mathcal{M}$. -/
def Ontology.cdList {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    List (Concept L) :=
  let _ := conceptDecEq v
  (O.closureMList.filter fun | .existsCD _ _ _ => true | _ => false).dedup

/-- Number $n_{\mathsf{ex}}$ of existential restrictions $\exists r.C \in \mathcal{M}$
(`main.tex:388`). -/
def Ontology.nEx {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) : ℕ :=
  (O.exList v).length

/-- Number $n_{\mathsf{cd}}$ of existential CD-restrictions in $\mathcal{M}$ (`main.tex:388`). -/
def Ontology.nCD {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) : ℕ :=
  (O.cdList v).length

/-- Maximal arity $n_{\mathsf{ar}}$ of predicates occurring in existential CD-restrictions of
$\mathcal{M}$ (`main.tex:390`). -/
def Ontology.nAr {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) : ℕ :=
  (O.cdList v).foldl
    (fun acc C => max acc (match C with | .existsCD k _ _ => k | _ => 0)) 0

/-- Upper bound $n_{\mathcal{O}} := n_{\mathsf{ex}} + n_{\mathsf{cd}} \cdot n_{\mathsf{ar}}$
on the number of role successors needed per type (`main.tex:390`). -/
def Ontology.nO {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) : ℕ :=
  O.nEx v + O.nCD v * O.nAr v

theorem Ontology.nEx_eq {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    O.nEx v = (O.exList v).length := by
  rfl

theorem Ontology.nCD_eq {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    O.nCD v = (O.cdList v).length := by
  rfl

theorem Ontology.nO_eq {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    O.nO v = O.nEx v + O.nCD v * O.nAr v := by
  rfl

theorem Ontology.nAr_eq {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    O.nAr v = (O.cdList v).foldl
      (fun acc C => max acc (match C with | .existsCD k _ _ => k | _ => 0)) 0 := by
  rfl

theorem Ontology.exList_nodup {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    (O.exList v).Nodup := by
  let _ := conceptDecEq v
  exact List.nodup_dedup _

theorem Ontology.cdList_nodup {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    (O.cdList v).Nodup := by
  let _ := conceptDecEq v
  exact List.nodup_dedup _

theorem Ontology.mem_exList_exists {L : Language.{0, 0}} (v : Vocabulary L) {O : Ontology L}
    {C : Concept L} (h : C ∈ O.exList v) :
    ∃ r D, C = .existsRole r D ∧ C ∈ O.closureM := by
  let _ := conceptDecEq v
  unfold Ontology.exList at h
  rw [List.mem_dedup, List.mem_filter] at h
  rcases h with ⟨hmem, hflt⟩
  cases C with
  | existsRole r D => exact ⟨r, D, rfl, hmem⟩
  | top | atom _ | neg _ | and _ _ | or _ _ | forallRole _ _ | existsCD _ _ _ | forallCD _ _ _ =>
    cases hflt

theorem Ontology.mem_cdList_exists {L : Language.{0, 0}} (v : Vocabulary L) {O : Ontology L}
    {C : Concept L} (h : C ∈ O.cdList v) :
    ∃ (k : ℕ) (P : L.Relations k) (ps : Fin k → FeaturePath),
      C = .existsCD k P ps ∧ C ∈ O.closureM := by
  let _ := conceptDecEq v
  unfold Ontology.cdList at h
  rw [List.mem_dedup, List.mem_filter] at h
  rcases h with ⟨hmem, hflt⟩
  cases C with
  | existsCD k P ps => exact ⟨k, P, ps, rfl, hmem⟩
  | top | atom _ | neg _ | and _ _ | or _ _ | existsRole _ _ | forallRole _ _ | forallCD _ _ _ =>
    cases hflt

theorem Ontology.mem_exList_iff {L : Language.{0, 0}} (v : Vocabulary L) {O : Ontology L}
    {r : ℕ} {C : Concept L} :
    .existsRole r C ∈ O.exList v ↔ .existsRole r C ∈ O.closureM := by
  let _ := conceptDecEq v
  simp [Ontology.exList, Ontology.closureM]

theorem Ontology.mem_cdList_iff {L : Language.{0, 0}} (v : Vocabulary L) {O : Ontology L}
    {k : ℕ} {P : L.Relations k} {ps : Fin k → FeaturePath} :
    .existsCD k P ps ∈ O.cdList v ↔ .existsCD k P ps ∈ O.closureM := by
  let _ := conceptDecEq v
  simp [Ontology.cdList, Ontology.closureM]

private theorem foldl_max_ge {α : Type*} (f : α → ℕ) (l : List α) (a : ℕ) :
    a ≤ l.foldl (fun acc x => max acc (f x)) a ∧
    ∀ x ∈ l, f x ≤ l.foldl (fun acc x => max acc (f x)) a := by
  induction l generalizing a with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨h1, h2⟩ := ih (max a (f y))
    refine ⟨(le_max_left a (f y)).trans h1, fun x hx => ?_⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact (le_max_right a (f x)).trans h1
    · exact h2 x hmem

theorem Ontology.arity_le_nAr {L : Language.{0, 0}} (v : Vocabulary L) {O : Ontology L}
    {k : ℕ} {P : L.Relations k} {ps : Fin k → FeaturePath}
    (h : .existsCD k P ps ∈ O.closureM) : k ≤ O.nAr v := by
  have hmem : .existsCD k P ps ∈ O.cdList v := (O.mem_cdList_iff v).mpr h
  have hle := (foldl_max_ge (fun | Concept.existsCD m _ _ => m | _ => 0) (O.cdList v) 0).2 _ hmem
  simpa only [Ontology.nAr] using hle

/-! ### Types (`dfn:type`, `main.tex:365-382`) -/

/-- A set $t \subseteq \mathcal{M}$ is a *type* w.r.t. $\mathcal{O}$ (`dfn:type`,
`main.tex:365-374`). -/
structure IsType {L : Language.{0, 0}} (O : Ontology L) (t : Set (Concept L)) : Prop where
  /-- Every element of $t$ belongs to $\mathcal{M}$. -/
  subset_closure : t ⊆ O.closureM
  /-- Closure under TBox GCIs. -/
  gci_closed : ∀ g ∈ O.tbox, g.lhs ∈ t → g.rhs ∈ t
  /-- $\top \in t$ whenever $\top \in \mathcal{M}$. -/
  top_mem : .top ∈ O.closureM → .top ∈ t
  /-- Consistency and completeness under negation. -/
  neg_iff : ∀ D, .neg D ∈ O.closureM → (D ∈ t ↔ .neg D ∉ t)
  /-- Consistency under conjunction. -/
  and_iff : ∀ D₁ D₂, .and D₁ D₂ ∈ O.closureM → (.and D₁ D₂ ∈ t ↔ D₁ ∈ t ∧ D₂ ∈ t)

/-- The type $t_{\mathcal{I}}(d) := \{C \in \mathcal{M} \mid d \in C^{\mathcal{I}}\}$ of an
element $d \in \Delta^{\mathcal{I}}$ (`dfn:type`, `main.tex:379`). -/
def typeOf {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (O : Ontology L) (I : Interpretation D) (d : I.Dom) : Set (Concept L) :=
  {C | C ∈ O.closureM ∧ d ∈ evalConcept I C}

@[simp]
theorem mem_typeOf {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    {O : Ontology L} {I : Interpretation D} {d : I.Dom} {C : Concept L} :
    C ∈ typeOf O I d ↔ C ∈ O.closureM ∧ d ∈ evalConcept I C := by
  rfl

theorem isType_typeOf {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    {O : Ontology L} {I : Interpretation D} (hmod : ModelsOntology I O) (d : I.Dom) :
    IsType O (typeOf O I d) where
  subset_closure _ h := h.1
  gci_closed g hg hlhs :=
    ⟨Ontology.mem_closureM_iff.mpr (Or.inl (O.rhs_mem_subconcepts_of_tbox hg)),
      (modelsGCI_iff.mp (hmod.tbox_models g hg)) hlhs.2⟩
  top_mem htop := ⟨htop, by simp⟩
  neg_iff C hneg := by
    have hC : C ∈ O.closureM := O.mem_closureM_of_neg hneg
    simp [hC, hneg]
  and_iff C₁ C₂ hand := by
    have h₁ : C₁ ∈ O.closureM := O.mem_closureM_of_and_left hand
    have h₂ : C₂ ∈ O.closureM := O.mem_closureM_of_and_right hand
    simp [h₁, h₂, hand]

/-! ### Local Systems and Merged Systems (`dfn:local-system`, `main.tex:402-435`) -/

/-- Variable $f^j$ of a local system, where `f : ℕ` is a feature name and `j : Fin (n + 1)` is
`0` for the root element and `i.succ` for the `i`-th successor (`main.tex:398`). -/
abbrev LocalVar (n : ℕ) : Type :=
  ℕ × Fin (n + 1)

/-- Successor function $\mathsf{succ} : \mathsf{N_R}(\mathcal{O}) \to
\mathcal{P}(\{1, \dots, n\})$ (`dfn:local-system`, `main.tex:405`). -/
abbrev SuccFun (n : ℕ) : Type :=
  ℕ → Set (Fin n)

/-- A *local system* for a type $t_0$ w.r.t. a successor function $\mathsf{succ}$
(`dfn:local-system`, `main.tex:402-419`). -/
structure IsLocalSystem {L : Language.{0, 0}} (O : Ontology L) (n : ℕ)
    (t₀ : Set (Concept L)) (cs : ConstraintSystem L (LocalVar n)) (succ : SuccFun n) : Prop where
  /-- The constraint system is complete (`main.tex:405`). -/
  complete : cs.IsComplete
  /-- Every variable $f^j$ occurring in `cs` uses a feature from $\mathsf{N_F}(\mathcal{O})$. -/
  feats_subset : ∀ v ∈ cs.vars, v.1 ∈ O.feats
  /-- Successors are only assigned for role names occurring in $\mathcal{O}$. -/
  roles_subset : ∀ r, r ∉ O.roles → succ r = ∅
  /-- Exact correspondence between existential CD-restrictions in $t_0$ and constraints in `cs`
  (`main.tex:408-416`). -/
  cd_iff : ∀ (k : ℕ) (P : L.Relations k) (ps : Fin k → FeaturePath),
    .existsCD k P ps ∈ O.closureM →
    (.existsCD k P ps ∈ t₀ ↔
      ∃ vs : Fin k → LocalVar n,
        ⟨k, P, vs⟩ ∈ cs ∧
        ∀ m : Fin k, match ps m with
          | .feat f => vs m = (f, 0)
          | .roleFeat r f => ∃ j : Fin n, j ∈ succ r ∧ vs m = (f, j.succ))

/-- Variable renaming for the right operand of $\mathfrak{C} \vartriangleleft_i \mathfrak{C}'$:
identifies $f^{0'}$ with $f^i$ on the left and keeps all other variables separate
(`main.tex:432-434`). -/
def mergeRightMap {n : ℕ} (i : Fin n) : LocalVar n → LocalVar n ⊕ LocalVar n
  | (f, j) => if j = 0 then .inl (f, i.succ) else .inr (f, j)

@[simp]
theorem mergeRightMap_zero {n : ℕ} (i : Fin n) (f : ℕ) :
    mergeRightMap i (f, 0) = .inl (f, i.succ) := by
  simp [mergeRightMap]

@[simp]
theorem mergeRightMap_succ {n : ℕ} (i : Fin n) (f : ℕ) (j : Fin n) :
    mergeRightMap i (f, j.succ) = .inr (f, j.succ) := by
  simp [mergeRightMap]

theorem mergeRightMap_injective {n : ℕ} (i : Fin n) :
    Function.Injective (mergeRightMap i) := by
  rintro ⟨f₁, j₁⟩ ⟨f₂, j₂⟩ h
  simp only [mergeRightMap] at h
  by_cases h1 : j₁ = 0 <;> by_cases h2 : j₂ = 0 <;> simp only [h1, h2, ↓reduceIte] at h
  · simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    exact Prod.ext h.1 (h1.trans h2.symm)
  · cases h
  · cases h
  · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2

/-- The *merged system* $\mathfrak{C} \vartriangleleft_i \mathfrak{C}'$ (`main.tex:432-434`). -/
def mergeLocal {L : Language.{0, 0}} {n : ℕ}
    (cs cs' : ConstraintSystem L (LocalVar n)) (i : Fin n) :
    ConstraintSystem L (LocalVar n ⊕ LocalVar n) :=
  cs.mapVars Sum.inl ∪ cs'.mapVars (mergeRightMap i)

theorem mergeLocal_eq {L : Language.{0, 0}} {n : ℕ}
    (cs cs' : ConstraintSystem L (LocalVar n)) (i : Fin n) :
    mergeLocal cs cs' i = cs.mapVars Sum.inl ∪ cs'.mapVars (mergeRightMap i) := by
  rfl

/-! ### Augmented Types and Patching (`dfn:augmented-type`, `main.tex:436-454`) -/

/-- An *augmented type* $\mathfrak{t} = (t_0, \dots, t_{n}, \mathfrak{C}_{\mathfrak{t}},
\mathsf{succ}_{\mathfrak{t}})$ (`dfn:augmented-type`, `main.tex:436-454`). -/
@[ext]
structure AugmentedType (L : Language.{0, 0}) (n : ℕ) where
  /-- The root type $\mathsf{root}(\mathfrak{t}) = t_0$. -/
  root : Set (Concept L)
  /-- The successor types $t_1, \dots, t_n$. -/
  succTypes : Fin n → Set (Concept L)
  /-- The local constraint system $\mathfrak{C}_{\mathfrak{t}}$. -/
  cs : ConstraintSystem L (LocalVar n)
  /-- The successor function $\mathsf{succ}_{\mathfrak{t}}$. -/
  succ : SuccFun n

/-- Well-formedness of an augmented type for `O` (`dfn:augmented-type`, `main.tex:438`). -/
structure IsAugmentedType {L : Language.{0, 0}} (O : Ontology L) (n : ℕ)
    (t : AugmentedType L n) : Prop where
  /-- $t_0$ is a type for `O`. -/
  root_isType : IsType O t.root
  /-- Each $t_i$ ($1 \le i \le n$) is a type for `O`. -/
  succ_isType : ∀ i : Fin n, IsType O (t.succTypes i)
  /-- `t.cs` is a local system for $t_0$ with successor function `t.succ`. -/
  localSystem : IsLocalSystem O n t.root t.cs t.succ

/-- An augmented type is *locally realizable* (`dfn:augmented-type`, `main.tex:442-448`). -/
structure IsLocallyRealizable {L : Language.{0, 0}} (O : Ontology L) (D : Type*) [L.Structure D]
    {n : ℕ} (t : AugmentedType L n) : Prop where
  /-- $\mathfrak{C}_{\mathfrak{t}}$ has a solution in `D`. -/
  cs_sat : t.cs.Satisfiable D
  /-- Existential role restrictions match successor types via $\mathsf{succ}_{\mathfrak{t}}$. -/
  existsRole_iff : ∀ r C, .existsRole r C ∈ O.closureM →
    (.existsRole r C ∈ t.root ↔ ∃ i ∈ t.succ r, C ∈ t.succTypes i)

/-- Literal patching relation from `dfn:augmented-type` (`main.tex:450-451`) without variable-domain
agreement (used for the Case-1 counterexample in `Witness.lean`). -/
def PatchesLiteral {L : Language.{0, 0}} (D : Type*) [L.Structure D] {n : ℕ}
    (t t' : AugmentedType L n) (i : Fin n) : Prop :=
  t'.root = t.succTypes i ∧ (mergeLocal t.cs t'.cs i).Satisfiable D

/-- Repaired patching relation (`dfn:augmented-type`, `main.tex:450-451`): requires $\mathsf{root}
(\mathfrak{t}') = t_i$, satisfiability of $\mathfrak{C}_{\mathfrak{t}} \vartriangleleft_i
\mathfrak{C}_{\mathfrak{t}'}$, and feature-domain agreement $f^i \in V(\mathfrak{C}_{\mathfrak{t}})
\leftrightarrow f^0 \in V(\mathfrak{C}_{\mathfrak{t}'})$. -/
def Patches {L : Language.{0, 0}} (D : Type*) [L.Structure D] {n : ℕ}
    (t t' : AugmentedType L n) (i : Fin n) : Prop :=
  t'.root = t.succTypes i ∧
  (mergeLocal t.cs t'.cs i).Satisfiable D ∧
  (∀ f : ℕ, (f, i.succ) ∈ t.cs.vars ↔ (f, 0) ∈ t'.cs.vars)

theorem patches_iff {L : Language.{0, 0}} {D : Type*} [L.Structure D] {n : ℕ}
    {t t' : AugmentedType L n} {i : Fin n} :
    Patches D t t' i ↔
      t'.root = t.succTypes i ∧
      (mergeLocal t.cs t'.cs i).Satisfiable D ∧
      (∀ f : ℕ, (f, i.succ) ∈ t.cs.vars ↔ (f, 0) ∈ t'.cs.vars) := by
  rfl

/-- A set $\mathbb{T}$ of augmented types *patches* `t` (`dfn:augmented-type`, `main.tex:453`). -/
def SetPatches {L : Language.{0, 0}} (D : Type*) [L.Structure D] (O : Ontology L) {n : ℕ}
    (T : Set (AugmentedType L n)) (t : AugmentedType L n) : Prop :=
  ∀ r ∈ O.roles, ∀ i ∈ t.succ r, ∃ t' ∈ T, Patches D t t' i

theorem setPatches_iff {L : Language.{0, 0}} {D : Type*} [L.Structure D] {O : Ontology L} {n : ℕ}
    {T : Set (AugmentedType L n)} {t : AugmentedType L n} :
    SetPatches D O T t ↔ ∀ r ∈ O.roles, ∀ i ∈ t.succ r, ∃ t' ∈ T, Patches D t t' i := by
  rfl

/-- Literal version of `SetPatches` using `PatchesLiteral`. -/
def SetPatchesLiteral {L : Language.{0, 0}} (D : Type*) [L.Structure D] (O : Ontology L) {n : ℕ}
    (T : Set (AugmentedType L n)) (t : AugmentedType L n) : Prop :=
  ∀ r ∈ O.roles, ∀ i ∈ t.succ r, ∃ t' ∈ T, PatchesLiteral D t t' i

/-! ### ABox Types (`dfn:abox-type`, `main.tex:468-484`) -/

/-- Variable $f^{a, j}$ of an ABox constraint system $\mathfrak{C}_{\mathcal{A}}$
(`main.tex:466`). -/
abbrev ABoxVar (n : ℕ) : Type :=
  ℕ × ℕ × Fin (n + 1)

/-- An *ABox type* $\mathfrak{t}_{\mathcal{A}} = ((\mathfrak{t}_a)_a, \mathcal{A}_R,
\mathfrak{C}_{\mathcal{A}})$ (`dfn:abox-type`, `main.tex:468-484`). -/
@[ext]
structure ABoxType (L : Language.{0, 0}) (n : ℕ) where
  /-- Augmented type $\mathfrak{t}_a$ assigned to each individual name $a$. -/
  aug : ℕ → AugmentedType L n
  /-- Extended set of role assertions $\mathcal{A}_R$ (triples `(r, a, b)`). -/
  roleAssertions : Set (ℕ × ℕ × ℕ)
  /-- Complete satisfiable constraint system $\mathfrak{C}_{\mathcal{A}}$. -/
  cs : ConstraintSystem L (ABoxVar n)

/-- Literal ABox type validity conditions matching `dfn:abox-type` (`main.tex:469-484`) without
variable-domain agreement (used for the Case-1 counterexample in `Witness.lean`). -/
structure IsABoxTypeLiteral {L : Language.{0, 0}} (O : Ontology L) (D : Type*) [L.Structure D]
    (n : ℕ) (tA : ABoxType L n) : Prop where
  /-- Each $\mathfrak{t}_a$ ($a \in \mathsf{N_I}(\mathcal{A})$) is an augmented type. -/
  aug_valid : ∀ a ∈ O.aboxInds, IsAugmentedType O n (tA.aug a)
  /-- Every role assertion in $\mathcal{A}_R$ uses names from $\mathsf{N_R}(\mathcal{O})$ and
  $\mathsf{N_I}(\mathcal{A})$. -/
  roleAssertions_sig : ∀ r a b, (r, a, b) ∈ tA.roleAssertions →
    r ∈ O.roles ∧ a ∈ O.aboxInds ∧ b ∈ O.aboxInds
  /-- $\mathfrak{C}_{\mathcal{A}}$ is complete. -/
  cs_complete : tA.cs.IsComplete
  /-- $\mathfrak{C}_{\mathcal{A}}$ is satisfiable in `D`. -/
  cs_sat : tA.cs.Satisfiable D
  /-- Bullet 1: concept assertions in $\mathcal{A}$ belong to $\mathsf{root}(\mathfrak{t}_a)$. -/
  concept_assertions : ∀ C a, .concept C a ∈ O.abox → C ∈ (tA.aug a).root
  /-- Bullet 2: role assertions in $\mathcal{A}$ belong to $\mathcal{A}_R$. -/
  role_assertions : ∀ r a b, .role r a b ∈ O.abox → (r, a, b) ∈ tA.roleAssertions
  /-- Bullet 3: negated existential role restrictions respected along $\mathcal{A}_R$. -/
  neg_existsRole : ∀ a ∈ O.aboxInds, ∀ r C b,
    .neg (.existsRole r C) ∈ (tA.aug a).root → (r, a, b) ∈ tA.roleAssertions →
    C ∉ (tA.aug b).root
  /-- Bullet 4: every constraint of $\mathfrak{C}_{\mathfrak{t}_a}$ embeds in
  $\mathfrak{C}_{\mathcal{A}}$. -/
  embed_local : ∀ a ∈ O.aboxInds, ∀ (k : ℕ) (P : L.Relations k) (vs : Fin k → LocalVar n),
    ⟨k, P, vs⟩ ∈ (tA.aug a).cs →
    ⟨k, P, fun m => (a, (vs m).1, (vs m).2)⟩ ∈ tA.cs
  /-- Bullet 5: negated existential CD-restrictions respected across ABox and tree successors. -/
  neg_existsCD : ∀ a ∈ O.aboxInds, ∀ (k : ℕ) (P : L.Relations k) (ps : Fin k → FeaturePath),
    .neg (.existsCD k P ps) ∈ (tA.aug a).root →
    ∀ vs : Fin k → ABoxVar n,
      (∀ m : Fin k, match ps m with
        | .feat f => vs m = (a, f, 0)
        | .roleFeat r f =>
            (∃ b, (r, a, b) ∈ tA.roleAssertions ∧ vs m = (b, f, 0)) ∨
            (∃ j : Fin n, j ∈ (tA.aug a).succ r ∧ vs m = (a, f, j.succ))) →
      ⟨k, P, vs⟩ ∉ tA.cs

/-- Repaired ABox type validity (`dfn:abox-type`, `main.tex:469-484`) with exact variable-domain
agreement $f^{a, j} \in V(\mathfrak{C}_{\mathcal{A}}) \leftrightarrow
f^j \in V(\mathfrak{C}_{\mathfrak{t}_a})$. -/
structure IsABoxType {L : Language.{0, 0}} (O : Ontology L) (D : Type*) [L.Structure D]
    (n : ℕ) (tA : ABoxType L n) : Prop extends IsABoxTypeLiteral O D n tA where
  /-- Every variable in $\mathfrak{C}_{\mathcal{A}}$ belongs to an ABox individual. -/
  vars_inds : ∀ v ∈ tA.cs.vars, v.1 ∈ O.aboxInds
  /-- Exact variable-domain agreement with each local system $\mathfrak{C}_{\mathfrak{t}_a}$. -/
  vars_agree : ∀ a ∈ O.aboxInds, ∀ (f : ℕ) (j : Fin (n + 1)),
    (a, f, j) ∈ tA.cs.vars ↔ (f, j) ∈ (tA.aug a).cs.vars

/-! ### Type Elimination Fixed Point (`alg:elimination`, `main.tex:492-509`) -/

/-- One elimination pass of Algorithm 1 (`main.tex:500-502`). -/
def elimStep {L : Language.{0, 0}} (O : Ontology L) (D : Type*) [L.Structure D] {n : ℕ}
    (T : Set (AugmentedType L n)) : Set (AugmentedType L n) :=
  {t ∈ T | IsLocallyRealizable O D t ∧ SetPatches D O T t}

/-- Greatest fixed point $\mathbb{T}$ of the type elimination loop (`alg:elimination`,
`main.tex:499-502`). -/
def elimResult {L : Language.{0, 0}} (O : Ontology L) (D : Type*) [L.Structure D] (n : ℕ) :
    Set (AugmentedType L n) :=
  ⋃₀ {S : Set (AugmentedType L n) |
    (∀ t ∈ S, IsAugmentedType O n t) ∧
    (∀ t ∈ S, IsLocallyRealizable O D t ∧ SetPatches D O S t)}

theorem elimResult_subset_valid {L : Language.{0, 0}} {O : Ontology L} {D : Type*} [L.Structure D]
    {n : ℕ} {t : AugmentedType L n} (ht : t ∈ elimResult O D n) :
    IsAugmentedType O n t := by
  rcases ht with ⟨S, hS, htS⟩
  exact hS.1 t htS

theorem elimResult_locallyRealizable {L : Language.{0, 0}} {O : Ontology L} {D : Type*}
    [L.Structure D] {n : ℕ} {t : AugmentedType L n} (ht : t ∈ elimResult O D n) :
    IsLocallyRealizable O D t := by
  rcases ht with ⟨S, hS, htS⟩
  exact (hS.2 t htS).1

theorem elimResult_patched {L : Language.{0, 0}} {O : Ontology L} {D : Type*} [L.Structure D]
    {n : ℕ} {t : AugmentedType L n} (ht : t ∈ elimResult O D n) :
    SetPatches D O (elimResult O D n) t := by
  rcases ht with ⟨S, hS, htS⟩
  intro r hr i hi
  obtain ⟨t', ht'S, hpatch⟩ := (hS.2 t htS).2 r hr i hi
  exact ⟨t', ⟨S, hS, ht'S⟩, hpatch⟩

theorem subset_elimResult {L : Language.{0, 0}} {O : Ontology L} {D : Type*} [L.Structure D]
    {n : ℕ} {S : Set (AugmentedType L n)}
    (hvalid : ∀ t ∈ S, IsAugmentedType O n t)
    (hclosed : ∀ t ∈ S, IsLocallyRealizable O D t ∧ SetPatches D O S t) :
    S ⊆ elimResult O D n :=
  fun _ ht => ⟨S, ⟨hvalid, hclosed⟩, ht⟩

/-- Acceptance condition of the repaired type elimination algorithm (`alg:elimination`,
`main.tex:503-507`, with the non-emptiness guard $\mathbb{T} \ne \emptyset$ for empty ABoxes). -/
def TypeElimAccepts {L : Language.{0, 0}} (O : Ontology L) (D : Type*) [L.Structure D]
    (n : ℕ) : Prop :=
  (elimResult O D n).Nonempty ∧
  ∃ tA : ABoxType L n, IsABoxType O D n tA ∧ ∀ a ∈ O.aboxInds, tA.aug a ∈ elimResult O D n

theorem typeElimAccepts_iff {L : Language.{0, 0}} {O : Ontology L} {D : Type*} [L.Structure D]
    {n : ℕ} :
    TypeElimAccepts O D n ↔
      (elimResult O D n).Nonempty ∧
      ∃ tA : ABoxType L n, IsABoxType O D n tA ∧
        ∀ a ∈ O.aboxInds, tA.aug a ∈ elimResult O D n := by
  rfl

/-- Greatest fixed point for the literal unguarded patching relation
(`main.tex:450-453, 500-502`). -/
def elimResultLiteral {L : Language.{0, 0}} (O : Ontology L) (D : Type*) [L.Structure D] (n : ℕ) :
    Set (AugmentedType L n) :=
  ⋃₀ {S : Set (AugmentedType L n) |
    (∀ t ∈ S, IsAugmentedType O n t) ∧
    (∀ t ∈ S, IsLocallyRealizable O D t ∧ SetPatchesLiteral D O S t)}

theorem subset_elimResultLiteral {L : Language.{0, 0}} {O : Ontology L} {D : Type*} [L.Structure D]
    {n : ℕ} {S : Set (AugmentedType L n)}
    (hvalid : ∀ t ∈ S, IsAugmentedType O n t)
    (hclosed : ∀ t ∈ S, IsLocallyRealizable O D t ∧ SetPatchesLiteral D O S t) :
    S ⊆ elimResultLiteral O D n :=
  fun _ ht => ⟨S, ⟨hvalid, hclosed⟩, ht⟩

theorem patchesLiteral_iff {L : Language.{0, 0}} {D : Type*} [L.Structure D] {n : ℕ}
    {t t' : AugmentedType L n} {i : Fin n} :
    PatchesLiteral D t t' i ↔
      t'.root = t.succTypes i ∧ (mergeLocal t.cs t'.cs i).Satisfiable D := by
  rfl

theorem setPatchesLiteral_iff {L : Language.{0, 0}} {D : Type*} [L.Structure D] {O : Ontology L}
    {n : ℕ} {T : Set (AugmentedType L n)} {t : AugmentedType L n} :
    SetPatchesLiteral D O T t ↔
      ∀ r ∈ O.roles, ∀ i ∈ t.succ r, ∃ t' ∈ T, PatchesLiteral D t t' i := by
  rfl

/-- Literal acceptance condition of Algorithm 1 (`main.tex:503-507`) without the $\mathbb{T} \ne
\emptyset$ guard and using literal patching/ABox types (refuted in `Witness.lean`). -/
def TypeElimAcceptsLiteral {L : Language.{0, 0}} (O : Ontology L) (D : Type*) [L.Structure D]
    (n : ℕ) : Prop :=
  ∃ tA : ABoxType L n, IsABoxTypeLiteral O D n tA ∧
    ∀ a ∈ O.aboxInds, tA.aug a ∈ elimResultLiteral O D n

theorem typeElimAcceptsLiteral_iff {L : Language.{0, 0}} {O : Ontology L} {D : Type*}
    [L.Structure D] {n : ℕ} :
    TypeElimAcceptsLiteral O D n ↔
      ∃ tA : ABoxType L n, IsABoxTypeLiteral O D n tA ∧
        ∀ a ∈ O.aboxInds, tA.aug a ∈ elimResultLiteral O D n := by
  rfl

end Papers.arxiv_2405_19096
