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

public import Papers.arxiv_2405_19096.TypeElimDefs

import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Finset.Insert

/-!
# Soundness of Type Elimination for $\mathcal{ALC}(\mathfrak{D})$

This module formalizes the forest-shaped model construction and soundness proof of Algorithm 1
from Section 3 (`lem:soundness`, `claim:patchwork`, `claim:soundness`, `main.tex:511-589, 876-994`)
of Borgwardt, De Bortoli, and Koopmann (`arXiv:2405.19096`).

## Main definitions

* `TreeVar`, `locVarMap`, `aboxVarMap`: variable indexing for the forest constraint system
  $\mathfrak{C}^{\mathcal{I}}$.
* `forestCSLevel`, `forestInterp`, `forestNodeAug`: the depth-`m` constraint system
  $\mathfrak{C}^m$, the constructed forest-shaped interpretation $\mathcal{I}$, and the augmented
  type $\mathsf{end}(w)$ associated to each domain element.

## Main results

* `claim_patchwork`: every finite depth truncation $\mathfrak{C}^m$ of the forest constraint system
  is satisfiable (`claim:patchwork`, `main.tex:559-562, 876-909`).
* `claim_soundness`: every concept $C \in \mathcal{M}$ holds at a tree node $(a, w)$ iff
  $C \in \mathsf{root}(\mathsf{end}(w))$ (`claim:soundness`, `main.tex:576-580, 911-994`).
* `lemma_soundness`: if `TypeElimAccepts O D n` holds for a normalized ontology `O` over an
  $\omega$-admissible concrete domain `D`, then `O` is consistent (`lem:soundness`,
  `main.tex:511-514`).
-/

open FirstOrder FirstOrder.Language Cslib.Logic

public section

namespace Papers.arxiv_2405_19096

/-! ### Constraint-System Transport and Completion Helpers -/

private theorem ConstraintSystem.isComplete_mapVars_of_injective {L : Language.{0, 0}}
    {V W : Type*} {f : V → W} (hf : Function.Injective f) {cs : ConstraintSystem L V}
    (hcomp : cs.IsComplete) : (cs.mapVars f).IsComplete := by
  rw [ConstraintSystem.isComplete_iff] at hcomp ⊢
  intro k
  rcases hcomp k with hempty | huniq
  · exact Or.inl hempty
  · right
    intro args hargs
    have hex : ∀ i : Fin k, ∃ v ∈ cs.vars, f v = args i := by
      intro i
      have hi := hargs i
      rw [ConstraintSystem.vars_mapVars] at hi
      exact hi
    choose vs hvs_mem hvs_eq using hex
    obtain ⟨P, hP_mem, hP_uniq⟩ := huniq vs hvs_mem
    refine ⟨P, (ConstraintSystem.mem_mapVars_iff).mpr ⟨⟨k, P, vs⟩, hP_mem, ?_⟩, ?_⟩
    · congr 1
      funext i
      exact hvs_eq i
    · intro P' hP'
      rw [ConstraintSystem.mem_mapVars_iff] at hP'
      rcases hP' with ⟨⟨k', P'', vs'⟩, hc', hEq⟩
      simp only [Constraint.mk.injEq] at hEq
      obtain ⟨rfl, hPeq, hveq⟩ := hEq
      have hPeq' : P'' = P' := eq_of_heq hPeq
      subst hPeq'
      have hveq' : f ∘ vs' = args := eq_of_heq hveq
      have hvs' : vs' = vs := by
        funext i
        exact hf ((congrFun hveq' i).trans (hvs_eq i).symm)
      subst hvs'
      exact hP_uniq P'' hc'

private theorem ConstraintSystem.agreesOnShared_mapVars_of_injective {L : Language.{0, 0}}
    {V W : Type*} {f : V → W} (hf : Function.Injective f) {cs₁ cs₂ : ConstraintSystem L V}
    (hagree : cs₁.AgreesOnShared cs₂) :
    (cs₁.mapVars f).AgreesOnShared (cs₂.mapVars f) := by
  rw [ConstraintSystem.agreesOnShared_iff] at hagree ⊢
  intro k P args hargs
  have hex : ∀ i : Fin k, ∃ v, v ∈ cs₁.vars ∩ cs₂.vars ∧ f v = args i := by
    intro i
    obtain ⟨h1, h2⟩ := hargs i
    rw [ConstraintSystem.vars_mapVars] at h1 h2
    rcases h1 with ⟨v₁, hv₁, hv₁eq⟩
    rcases h2 with ⟨v₂, hv₂, hv₂eq⟩
    have hveq : v₁ = v₂ := hf (hv₁eq.trans hv₂eq.symm)
    subst hveq
    exact ⟨v₁, ⟨hv₁, hv₂⟩, hv₁eq⟩
  choose vs hvs_mem hvs_eq using hex
  have hargs_eq : f ∘ vs = args := funext hvs_eq
  have hiff : ∀ cs : ConstraintSystem L V,
      ⟨k, P, args⟩ ∈ cs.mapVars f ↔ ⟨k, P, vs⟩ ∈ cs := by
    intro cs
    rw [ConstraintSystem.mem_mapVars_iff]
    constructor
    · rintro ⟨⟨k', P', vs'⟩, hc, hEq⟩
      simp only [Constraint.mk.injEq] at hEq
      obtain ⟨rfl, hPeq, hveq⟩ := hEq
      have hPeq' : P' = P := eq_of_heq hPeq
      subst hPeq'
      have hveq' : f ∘ vs' = args := eq_of_heq hveq
      have hvs' : vs' = vs := by
        funext i
        exact hf ((congrFun hveq' i).trans (hvs_eq i).symm)
      subst hvs'
      exact hc
    · intro hc
      exact ⟨⟨k, P, vs⟩, hc, by simp [hargs_eq]⟩
  rw [hiff cs₁, hiff cs₂]
  exact hagree k P vs hvs_mem

private theorem ConstraintSystem.satisfiable_union_of_ap {L : Language.{0, 0}} {V : Type*}
    [Countable V] {D : Type*} [L.Structure D] [Nonempty D] (hap : HasAP L D)
    {cs₁ cs₂ : ConstraintSystem L V} (hcomp₁ : cs₁.IsComplete) (hcomp₂ : cs₂.IsComplete)
    (hagree : cs₁.AgreesOnShared cs₂) (h₁ : cs₁.Satisfiable D) (h₂ : cs₂.Satisfiable D) :
    (cs₁ ∪ cs₂).Satisfiable D := by
  obtain ⟨e, he⟩ := exists_injective_nat V
  have h₁' : (cs₁.mapVars e).Satisfiable D :=
    (ConstraintSystem.satisfiable_mapVars_of_injective he).mpr h₁
  have h₂' : (cs₂.mapVars e).Satisfiable D :=
    (ConstraintSystem.satisfiable_mapVars_of_injective he).mpr h₂
  have hc₁' : (cs₁.mapVars e).IsComplete :=
    ConstraintSystem.isComplete_mapVars_of_injective he hcomp₁
  have hc₂' : (cs₂.mapVars e).IsComplete :=
    ConstraintSystem.isComplete_mapVars_of_injective he hcomp₂
  have hag' : (cs₁.mapVars e).AgreesOnShared (cs₂.mapVars e) :=
    ConstraintSystem.agreesOnShared_mapVars_of_injective he hagree
  have hunion' : (cs₁.mapVars e ∪ cs₂.mapVars e).Satisfiable D :=
    ((hasAP_iff.mp hap) _ _ hc₁' hc₂' hag').mp ⟨h₁', h₂'⟩
  rw [← ConstraintSystem.mapVars_union] at hunion'
  exact (ConstraintSystem.satisfiable_mapVars_of_injective he).mp hunion'

/-- Extend a constraint system `cs` solved by `h` to a complete constraint system on the exact
same variable set `cs.vars` (`main.tex:886-888`). -/
private def completeWith {L : Language.{0, 0}} {V D : Type*} [L.Structure D]
    (cs : ConstraintSystem L V) (h : V → D) : ConstraintSystem L V :=
  {c | (∀ i, c.args i ∈ cs.vars) ∧ Structure.RelMap c.pred (h ∘ c.args)}

private theorem subset_completeWith {L : Language.{0, 0}} {V D : Type*} [L.Structure D]
    {cs : ConstraintSystem L V} {h : V → D} (hsol : cs.IsSolution D h) :
    cs ⊆ completeWith cs h := by
  intro c hc
  exact ⟨fun i => ConstraintSystem.mem_vars_iff.mpr ⟨c, hc, i, rfl⟩,
    (ConstraintSystem.isSolution_iff.mp hsol) c hc⟩

private theorem completeWith_isSolution {L : Language.{0, 0}} {V D : Type*} [L.Structure D]
    (cs : ConstraintSystem L V) (h : V → D) :
    (completeWith cs h).IsSolution D h := by
  rw [ConstraintSystem.isSolution_iff]
  intro _ hc
  exact hc.2

private theorem completeWith_vars {L : Language.{0, 0}} {V D : Type*} [L.Structure D]
    {cs : ConstraintSystem L V} {h : V → D} (hsol : cs.IsSolution D h) :
    (completeWith cs h).vars = cs.vars := by
  ext v
  rw [ConstraintSystem.mem_vars_iff, ConstraintSystem.mem_vars_iff]
  constructor
  · rintro ⟨c, hc, i, rfl⟩
    exact ConstraintSystem.mem_vars_iff.mp (hc.1 i)
  · rintro ⟨c, hc, i, rfl⟩
    exact ⟨c, subset_completeWith hsol hc, i, rfl⟩

private theorem completeWith_isComplete {L : Language.{0, 0}} {V D : Type*} [L.Structure D]
    (hsig : IsConcreteDomainSig L D) (hjepd : IsJEPD L D)
    {cs : ConstraintSystem L V} {h : V → D} (hsol : cs.IsSolution D h) :
    (completeWith cs h).IsComplete := by
  rw [ConstraintSystem.isComplete_iff]
  intro k
  by_cases hk : k = 0
  · subst hk
    exact Or.inl hsig.noNullary
  · rcases (isJEPD_iff.mp hjepd) k (Nat.pos_of_ne_zero hk) with hempty | hpart
    · exact Or.inl hempty
    · right
      intro args hargs
      have hargs' : ∀ i, args i ∈ cs.vars := by
        intro i
        rw [← completeWith_vars hsol]
        exact hargs i
      obtain ⟨P, hP, hPuniq⟩ := hpart (h ∘ args)
      exact ⟨P, ⟨hargs', hP⟩, fun P' hP' => hPuniq P' hP'.2⟩

/-! ### Effective ABox Data (Unified Treatment of Empty and Nonempty ABoxes) -/

/-- Unified root data extracted from `TypeElimAccepts O D n`, seeding a single dummy root `0`
from `elimResult O D n` when `O.aboxIndsList` is empty (`main.tex:524`). -/
private structure EffABoxData {L : Language.{0, 0}} (O : Ontology L) (D : Type*) [L.Structure D]
    (n : ℕ) where
  roots : List ℕ
  roots_nonempty : roots ≠ []
  aug : ℕ → AugmentedType L n
  aug_mem : ∀ a ∈ roots, aug a ∈ elimResult O D n
  aboxInds_sub : ∀ a ∈ O.aboxInds, a ∈ roots
  roleAssertions : Set (ℕ × ℕ × ℕ)
  roleAssertions_sig : ∀ r a b, (r, a, b) ∈ roleAssertions →
    r ∈ O.roles ∧ a ∈ roots ∧ b ∈ roots
  cs : ConstraintSystem L (ABoxVar n)
  cs_complete : cs.IsComplete
  cs_sat : cs.Satisfiable D
  concept_assertions : ∀ C a, .concept C a ∈ O.abox → C ∈ (aug a).root
  role_assertions : ∀ r a b, .role r a b ∈ O.abox → (r, a, b) ∈ roleAssertions
  neg_existsRole : ∀ a ∈ roots, ∀ r C b,
    .neg (.existsRole r C) ∈ (aug a).root → (r, a, b) ∈ roleAssertions → C ∉ (aug b).root
  embed_local : ∀ a ∈ roots, ∀ (k : ℕ) (P : L.Relations k) (vs : Fin k → LocalVar n),
    ⟨k, P, vs⟩ ∈ (aug a).cs → ⟨k, P, fun m => (a, (vs m).1, (vs m).2)⟩ ∈ cs
  neg_existsCD : ∀ a ∈ roots, ∀ (k : ℕ) (P : L.Relations k) (ps : Fin k → FeaturePath),
    .neg (.existsCD k P ps) ∈ (aug a).root →
    ∀ vs : Fin k → ABoxVar n,
      (∀ m : Fin k, match ps m with
        | .feat f => vs m = (a, f, 0)
        | .roleFeat r f =>
            (∃ b, (r, a, b) ∈ roleAssertions ∧ vs m = (b, f, 0)) ∨
            (∃ j : Fin n, j ∈ (aug a).succ r ∧ vs m = (a, f, j.succ))) →
      ⟨k, P, vs⟩ ∉ cs
  vars_inds : ∀ v ∈ cs.vars, v.1 ∈ roots
  vars_agree : ∀ a ∈ roots, ∀ (f : ℕ) (j : Fin (n + 1)),
    (a, f, j) ∈ cs.vars ↔ (f, j) ∈ (aug a).cs.vars

private noncomputable def mkEffABoxData {L : Language.{0, 0}} {O : Ontology L} {D : Type*}
    [L.Structure D] [Nonempty D] {n : ℕ} (hacc : TypeElimAccepts O D n) :
    EffABoxData O D n := by
  classical
  have hacc' := typeElimAccepts_iff.mp hacc
  by_cases hne : O.aboxIndsList = []
  · let t₀ := hacc'.1.choose
    have ht₀ := hacc'.1.choose_spec
    have hval := elimResult_subset_valid ht₀
    have hloc := elimResult_locallyRealizable ht₀
    let emb : LocalVar n → ABoxVar n := fun v => (0, v.1, v.2)
    have hemb : Function.Injective emb := by
      rintro ⟨f₁, j₁⟩ ⟨f₂, j₂⟩ h
      simp only [emb, Prod.mk.injEq] at h
      exact Prod.ext h.2.1 h.2.2
    have hno_abox : ∀ α ∈ O.abox, False := by
      intro α hα
      cases α with
      | concept C a =>
        have ha : a ∈ O.aboxIndsList := O.mem_aboxInds_iff.mp (O.mem_aboxInds_of_concept hα)
        rw [hne] at ha
        exact List.not_mem_nil ha
      | role r a b =>
        have ha : a ∈ O.aboxIndsList := O.mem_aboxInds_iff.mp (O.mem_aboxInds_of_role_left hα)
        rw [hne] at ha
        exact List.not_mem_nil ha
    refine
      { roots := [0]
        roots_nonempty := by simp
        aug := fun _ => t₀
        aug_mem := fun a ha => by
          simp only [List.mem_singleton] at ha
          exact ht₀
        aboxInds_sub := fun a ha => by
          have ha' : a ∈ O.aboxIndsList := O.mem_aboxInds_iff.mp ha
          rw [hne] at ha'
          exact False.elim (List.not_mem_nil ha')
        roleAssertions := ∅
        roleAssertions_sig := fun _ _ _ h => False.elim h
        cs := t₀.cs.mapVars emb
        cs_complete :=
          ConstraintSystem.isComplete_mapVars_of_injective hemb hval.localSystem.complete
        cs_sat := (ConstraintSystem.satisfiable_mapVars_of_injective hemb).mpr hloc.cs_sat
        concept_assertions := fun C a h => False.elim (hno_abox _ h)
        role_assertions := fun r a b h => False.elim (hno_abox _ h)
        neg_existsRole := fun _ _ _ _ _ _ h => False.elim h
        embed_local := fun a ha k P vs hmem => by
          simp only [List.mem_singleton] at ha
          subst ha
          exact ConstraintSystem.mem_mapVars_iff.mpr ⟨⟨k, P, vs⟩, hmem, rfl⟩
        neg_existsCD := fun a ha k P ps hneg vs hvs hmem => by
          simp only [List.mem_singleton] at ha
          subst ha
          rw [ConstraintSystem.mem_mapVars_iff] at hmem
          rcases hmem with ⟨⟨k', P', vs'⟩, hcs', hEq⟩
          simp only [Constraint.mk.injEq] at hEq
          rcases hEq with ⟨hk', hPeq, hveq⟩
          subst k'
          have hPeq' : P' = P := eq_of_heq hPeq
          subst P'
          have hveq' : emb ∘ vs' = vs := eq_of_heq hveq
          have hcl_neg : .neg (.existsCD k P ps) ∈ O.closureM :=
            hval.root_isType.subset_closure hneg
          have hcl : .existsCD k P ps ∈ O.closureM := O.mem_closureM_of_neg hcl_neg
          have hmatch : ∀ m : Fin k, match ps m with
              | .feat f => vs' m = (f, 0)
              | .roleFeat r f => ∃ j : Fin n, j ∈ t₀.succ r ∧ vs' m = (f, j.succ) := by
            intro m
            have hm := hvs m
            have heqm := congrFun hveq' m
            simp only [Function.comp_apply, emb] at heqm
            cases hpm : ps m with
            | feat f =>
              rw [hpm] at hm
              rw [hm] at heqm
              simp only [Prod.mk.injEq] at heqm
              exact Prod.ext heqm.2.1 heqm.2.2
            | roleFeat r f =>
              rw [hpm] at hm
              rcases hm with ⟨b, hb, _⟩ | ⟨j, hj, hjeq⟩
              · exact False.elim hb
              · rw [hjeq] at heqm
                simp only [Prod.mk.injEq] at heqm
                exact ⟨j, hj, Prod.ext heqm.2.1 heqm.2.2⟩
          have hpos : .existsCD k P ps ∈ t₀.root :=
            (hval.localSystem.cd_iff k P ps hcl).mpr ⟨vs', hcs', hmatch⟩
          exact ((hval.root_isType.neg_iff _ hcl_neg).mp hpos) hneg
        vars_inds := fun v hv => by
          rw [ConstraintSystem.vars_mapVars] at hv
          rcases hv with ⟨u, _, rfl⟩
          simp [emb]
        vars_agree := fun a ha f j => by
          simp only [List.mem_singleton] at ha
          subst ha
          rw [ConstraintSystem.vars_mapVars]
          constructor
          · rintro ⟨u, hu, heq⟩
            have : u = (f, j) := hemb heq
            subst this
            exact hu
          · intro hfj
            exact ⟨(f, j), hfj, rfl⟩ }
  · let tA := hacc'.2.choose
    have htA := hacc'.2.choose_spec.1
    have htA_mem := hacc'.2.choose_spec.2
    exact
      { roots := O.aboxIndsList
        roots_nonempty := hne
        aug := tA.aug
        aug_mem := fun a ha => htA_mem a (O.mem_aboxInds_iff.mpr ha)
        aboxInds_sub := fun _ ha => O.mem_aboxInds_iff.mp ha
        roleAssertions := tA.roleAssertions
        roleAssertions_sig := fun r a b h => by
          have ⟨h1, h2, h3⟩ := htA.roleAssertions_sig r a b h
          exact ⟨h1, O.mem_aboxInds_iff.mp h2, O.mem_aboxInds_iff.mp h3⟩
        cs := tA.cs
        cs_complete := htA.cs_complete
        cs_sat := htA.cs_sat
        concept_assertions := htA.concept_assertions
        role_assertions := htA.role_assertions
        neg_existsRole := fun a ha r C b => htA.neg_existsRole a (O.mem_aboxInds_iff.mpr ha) r C b
        embed_local := fun a ha => htA.embed_local a (O.mem_aboxInds_iff.mpr ha)
        neg_existsCD := fun a ha => htA.neg_existsCD a (O.mem_aboxInds_iff.mpr ha)
        vars_inds := fun v hv => O.mem_aboxInds_iff.mp (htA.vars_inds v hv)
        vars_agree := fun a ha => htA.vars_agree a (O.mem_aboxInds_iff.mpr ha) }

/-! ### Forest-Shaped Model Construction (`lem:soundness`, `main.tex:518-589`) -/

/-- A variable $f^{a, w}$ in the forest constraint system $\mathfrak{C}^{\mathcal{I}}$, indexed
by root individual `a : ℕ`, reversed successor path `w : List (Fin n)`, and feature `f : ℕ`. -/
abbrev TreeVar (n : ℕ) : Type :=
  ℕ × List (Fin n) × ℕ

/-- Map local variables $f^j$ of a node `(a, w)` into `TreeVar n`: $f^0 \mapsto f^{a, w}$ and
$f^{i+1} \mapsto f^{a, i :: w}$ (`main.tex:551`). -/
def locVarMap {n : ℕ} (a : ℕ) (w : List (Fin n)) : LocalVar n → TreeVar n
  | (f, j) => Fin.cases (a, w, f) (fun i => (a, i :: w, f)) j

private theorem locVarMap_zero {n : ℕ} (a : ℕ) (w : List (Fin n)) (f : ℕ) :
    locVarMap a w (f, 0) = (a, w, f) := by
  rfl

private theorem locVarMap_succ {n : ℕ} (a : ℕ) (w : List (Fin n)) (f : ℕ) (i : Fin n) :
    locVarMap a w (f, i.succ) = (a, i :: w, f) := by
  rfl

private theorem locVarMap_injective {n : ℕ} (a : ℕ) (w : List (Fin n)) :
    Function.Injective (locVarMap a w) := by
  rintro ⟨f₁, j₁⟩ ⟨f₂, j₂⟩ h
  revert h
  refine Fin.cases ?_ ?_ j₁ <;> refine Fin.cases ?_ ?_ j₂
  · intro h
    simp only [locVarMap_zero, Prod.mk.injEq] at h
    exact Prod.ext h.2.2 rfl
  · intro i₂ h
    simp only [locVarMap_zero, locVarMap_succ, Prod.mk.injEq] at h
    have hlen := congrArg List.length h.2.1
    simp at hlen
  · intro i₁ h
    simp only [locVarMap_zero, locVarMap_succ, Prod.mk.injEq] at h
    have hlen := congrArg List.length h.2.1
    simp at hlen
  · intro i₁ i₂ h
    simp only [locVarMap_succ, Prod.mk.injEq, List.cons.injEq] at h
    exact Prod.ext h.2.2 (congrArg Fin.succ h.2.1.1)

/-- Map ABox variables $f^{a, j}$ into `TreeVar n` (`main.tex:553`). -/
def aboxVarMap {n : ℕ} : ABoxVar n → TreeVar n
  | (a, f, j) => locVarMap a [] (f, j)

private theorem aboxVarMap_injective {n : ℕ} : Function.Injective (aboxVarMap (n := n)) := by
  rintro ⟨a₁, f₁, j₁⟩ ⟨a₂, f₂, j₂⟩ h
  revert h
  refine Fin.cases ?_ ?_ j₁ <;> refine Fin.cases ?_ ?_ j₂
  · intro h
    simp only [aboxVarMap, locVarMap_zero, Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.2 rfl)
  · intro i₂ h
    simp only [aboxVarMap, locVarMap_zero, locVarMap_succ, Prod.mk.injEq] at h
    cases h.2.1
  · intro i₁ h
    simp only [aboxVarMap, locVarMap_zero, locVarMap_succ, Prod.mk.injEq] at h
    cases h.2.1
  · intro i₁ i₂ h
    simp only [aboxVarMap, locVarMap_succ, Prod.mk.injEq, List.cons.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.2 (congrArg Fin.succ h.2.1.1))

/-- Choose a canonical patching child in `elimResult O D n` for `(t, i)` (independent of role
name), defaulting to `t₀` outside the patched domain. -/
private noncomputable def patchChild {L : Language.{0, 0}} (O : Ontology L) (D : Type*)
    [L.Structure D] {n : ℕ} (t₀ : AugmentedType L n) (t : AugmentedType L n) (i : Fin n) :
    AugmentedType L n := by
  classical
  exact if h : ∃ t' ∈ elimResult O D n, Patches D t t' i then h.choose else t₀

section ForestModel

variable {L : Language.{0, 0}} {v : Vocabulary L} {O : Ontology L} {D : Type*} [L.Structure D]
  {n : ℕ}

private theorem patchChild_spec {t₀ t : AugmentedType L n} {i : Fin n}
    (ht : t ∈ elimResult O D n) {r : ℕ} (hi : i ∈ t.succ r) :
    patchChild O D t₀ t i ∈ elimResult O D n ∧ Patches D t (patchChild O D t₀ t i) i := by
  classical
  have hr : r ∈ O.roles := by
    by_contra hnr
    have hemp := (elimResult_subset_valid ht).localSystem.roles_subset r hnr
    rw [hemp] at hi
    exact hi
  have hex : ∃ t' ∈ elimResult O D n, Patches D t t' i :=
    (setPatches_iff.mp (elimResult_patched ht)) r hr i hi
  simp only [patchChild, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- The augmented type $\mathsf{end}(w)$ at node `(a, w)` in the forest model. -/
private noncomputable def nodeAug (eff : EffABoxData O D n) (t₀ : AugmentedType L n)
    (a : ℕ) : List (Fin n) → AugmentedType L n
  | [] => eff.aug a
  | i :: w => patchChild O D t₀ (nodeAug eff t₀ a w) i

/-- Membership predicate $(a, w) \in \Delta^{\mathcal{I}}$ for the forest domain. -/
private def InForestDom (eff : EffABoxData O D n) (t₀ : AugmentedType L n)
    (a : ℕ) : List (Fin n) → Prop
  | [] => a ∈ eff.roots
  | i :: w => InForestDom eff t₀ a w ∧ ∃ r, i ∈ (nodeAug eff t₀ a w).succ r

private theorem nodeAug_mem_elimResult (eff : EffABoxData O D n) (t₀ : AugmentedType L n)
    {a : ℕ} {w : List (Fin n)} (hdom : InForestDom eff t₀ a w) :
    nodeAug eff t₀ a w ∈ elimResult O D n := by
  induction w with
  | nil => exact eff.aug_mem a hdom
  | cons i w ih =>
    obtain ⟨hw, r, hr⟩ := hdom
    exact (patchChild_spec (ih hw) hr).1

private theorem nodeAug_patches (eff : EffABoxData O D n) (t₀ : AugmentedType L n)
    {a : ℕ} {w : List (Fin n)} {i : Fin n} (hdom : InForestDom eff t₀ a (i :: w)) :
    Patches D (nodeAug eff t₀ a w) (nodeAug eff t₀ a (i :: w)) i := by
  obtain ⟨hw, r, hr⟩ := hdom
  exact (patchChild_spec (nodeAug_mem_elimResult eff t₀ hw) hr).2

/-- The local constraint system $\mathfrak{C}_{a, w}$ placed at node `(a, w)` (`main.tex:551`). -/
private noncomputable def csNode (eff : EffABoxData O D n) (t₀ : AugmentedType L n)
    (a : ℕ) (w : List (Fin n)) : ConstraintSystem L (TreeVar n) :=
  (nodeAug eff t₀ a w).cs.mapVars (locVarMap a w)

/-- The root ABox constraint system $\mathfrak{C}_{\mathcal{A}}^0$ (`main.tex:553`). -/
private def csA0 (eff : EffABoxData O D n) : ConstraintSystem L (TreeVar n) :=
  eff.cs.mapVars aboxVarMap

/-- The depth-`m` truncation $\mathfrak{C}^m$ (`main.tex:555`). -/
private noncomputable def csLevel (eff : EffABoxData O D n) (t₀ : AugmentedType L n) (m : ℕ) :
    ConstraintSystem L (TreeVar n) :=
  csA0 eff ∪ ⋃ (p : ℕ × List (Fin n)) (_ : InForestDom eff t₀ p.1 p.2 ∧ p.2.length ≤ m),
    csNode eff t₀ p.1 p.2

/-- The full forest constraint system $\mathfrak{C}^{\mathcal{I}} = \bigcup_m \mathfrak{C}^m$
(`main.tex:566`). -/
private noncomputable def csForest (eff : EffABoxData O D n) (t₀ : AugmentedType L n) :
    ConstraintSystem L (TreeVar n) :=
  ⋃ m : ℕ, csLevel eff t₀ m

private theorem csNode_root_subset_csA0 (eff : EffABoxData O D n) (t₀ : AugmentedType L n)
    {a : ℕ} (ha : a ∈ eff.roots) :
    csNode eff t₀ a [] ⊆ csA0 eff := by
  intro c hc
  rw [csNode, ConstraintSystem.mem_mapVars_iff] at hc
  rcases hc with ⟨⟨k, P, vs⟩, hc', rfl⟩
  rw [csA0, ConstraintSystem.mem_mapVars_iff]
  exact ⟨⟨k, P, fun m => (a, (vs m).1, (vs m).2)⟩, eff.embed_local a ha k P vs hc', rfl⟩

private theorem csLevel_zero_eq (eff : EffABoxData O D n) (t₀ : AugmentedType L n) :
    csLevel eff t₀ 0 = csA0 eff := by
  ext c
  constructor
  · rintro (hc | hc)
    · exact hc
    · simp only [Set.mem_iUnion] at hc
      rcases hc with ⟨⟨a, w⟩, ⟨hdom, hlen⟩, hc'⟩
      have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hw
      exact csNode_root_subset_csA0 eff t₀ hdom hc'
  · intro hc
    exact Or.inl hc

private theorem csLevel_mono (eff : EffABoxData O D n) (t₀ : AugmentedType L n)
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    csLevel eff t₀ m₁ ⊆ csLevel eff t₀ m₂ := by
  rintro c (hc | hc)
  · exact Or.inl hc
  · right
    simp only [Set.mem_iUnion] at hc ⊢
    rcases hc with ⟨p, ⟨hdom, hp⟩, hc'⟩
    exact ⟨p, ⟨hdom, hp.trans hle⟩, hc'⟩

private theorem csNode_subset_csForest (eff : EffABoxData O D n) (t₀ : AugmentedType L n)
    {a : ℕ} {w : List (Fin n)} (hdom : InForestDom eff t₀ a w) :
    csNode eff t₀ a w ⊆ csForest eff t₀ := by
  intro c hc
  rw [csForest, Set.mem_iUnion]
  refine ⟨w.length, Or.inr ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨(a, w), ⟨hdom, le_rfl⟩, hc⟩

private theorem csA0_subset_csForest (eff : EffABoxData O D n) (t₀ : AugmentedType L n) :
    csA0 eff ⊆ csForest eff t₀ := by
  intro c hc
  rw [csForest, Set.mem_iUnion]
  exact ⟨0, Or.inl hc⟩

private theorem pair_satisfiable_of_patches [Nonempty D]
    (eff : EffABoxData O D n) (t₀ : AugmentedType L n)
    {a : ℕ} {w : List (Fin n)} {i : Fin n} (hdom : InForestDom eff t₀ a (i :: w)) :
    (csNode eff t₀ a w ∪ csNode eff t₀ a (i :: w)).Satisfiable D := by
  classical
  have hpatch := patches_iff.mp (nodeAug_patches eff t₀ hdom)
  obtain ⟨hm, hmsol⟩ := ConstraintSystem.satisfiable_iff.mp hpatch.2.1
  let d₀ : D := Classical.arbitrary D
  let h : TreeVar n → D := fun (_, u, f) =>
    if u = w then hm (.inl (f, 0))
    else if h1 : ∃ j : Fin n, u = j :: w then hm (.inl (f, h1.choose.succ))
    else if h2 : ∃ j : Fin n, u = j :: i :: w then hm (.inr (f, h2.choose.succ))
    else d₀
  rw [ConstraintSystem.satisfiable_iff]
  refine ⟨h, ConstraintSystem.isSolution_iff.mpr fun c hc => ?_⟩
  rcases hc with hcL | hcR
  · rw [csNode, ConstraintSystem.mem_mapVars_iff] at hcL
    rcases hcL with ⟨c', hc', rfl⟩
    have hcomp : h ∘ (locVarMap a w ∘ c'.args) = hm ∘ (Sum.inl ∘ c'.args) := by
      funext m
      simp only [Function.comp_apply]
      rcases c'.args m with ⟨f, j⟩
      refine Fin.cases ?_ ?_ j
      · simp [locVarMap_zero, h]
      · intro j'
        have hne : j' :: w ≠ w := fun heq => by
          have := congrArg List.length heq
          simp at this
        have hex : ∃ j₀ : Fin n, j' :: w = j₀ :: w := ⟨j', rfl⟩
        have hch : hex.choose = j' := (List.cons.inj hex.choose_spec).1.symm
        simp only [locVarMap_succ, h, hne, ↓reduceIte, hex, ↓reduceDIte, hch]
    rw [hcomp]
    have hmem : ⟨c'.arity, c'.pred, Sum.inl ∘ c'.args⟩ ∈
        mergeLocal (nodeAug eff t₀ a w).cs (nodeAug eff t₀ a (i :: w)).cs i := by
      rw [mergeLocal_eq]
      exact Or.inl (ConstraintSystem.mem_mapVars_iff.mpr ⟨c', hc', rfl⟩)
    exact (ConstraintSystem.isSolution_iff.mp hmsol) _ hmem
  · rw [csNode, ConstraintSystem.mem_mapVars_iff] at hcR
    rcases hcR with ⟨c', hc', rfl⟩
    have hcomp : h ∘ (locVarMap a (i :: w) ∘ c'.args) = hm ∘ (mergeRightMap i ∘ c'.args) := by
      funext m
      simp only [Function.comp_apply]
      rcases c'.args m with ⟨f, j⟩
      refine Fin.cases ?_ ?_ j
      · have hne : i :: w ≠ w := fun heq => by
          have := congrArg List.length heq
          simp at this
        have hex : ∃ j₀ : Fin n, i :: w = j₀ :: w := ⟨i, rfl⟩
        have hch : hex.choose = i := (List.cons.inj hex.choose_spec).1.symm
        simp only [locVarMap_zero, mergeRightMap_zero, h, hne, ↓reduceIte, hex, ↓reduceDIte, hch]
      · intro j'
        have hne1 : j' :: i :: w ≠ w := fun heq => by
          have := congrArg List.length heq
          simp at this
          omega
        have hne2 : ¬ ∃ j₀ : Fin n, j' :: i :: w = j₀ :: w := by
          rintro ⟨j₀, heq⟩
          have := congrArg List.length heq
          simp at this
        have hex : ∃ j₀ : Fin n, j' :: i :: w = j₀ :: i :: w := ⟨j', rfl⟩
        have hch : hex.choose = j' := (List.cons.inj hex.choose_spec).1.symm
        simp only [locVarMap_succ, mergeRightMap_succ, h, hne1, hne2, ↓reduceIte,
          ↓reduceDIte, hex, hch]
    rw [hcomp]
    have hmem : ⟨c'.arity, c'.pred, mergeRightMap i ∘ c'.args⟩ ∈
        mergeLocal (nodeAug eff t₀ a w).cs (nodeAug eff t₀ a (i :: w)).cs i := by
      rw [mergeLocal_eq]
      exact Or.inr (ConstraintSystem.mem_mapVars_iff.mpr ⟨c', hc', rfl⟩)
    exact (ConstraintSystem.isSolution_iff.mp hmsol) _ hmem

/-- Finite list covering all candidate nodes `(a, w)` of exact depth `m`. -/
private def levelNodesList (roots : List ℕ) (n : ℕ) : ℕ → List (ℕ × List (Fin n))
  | 0 => roots.map (·, [])
  | m + 1 => (levelNodesList roots n m).flatMap fun (a, w) =>
      (List.finRange n).map fun i => (a, i :: w)

private theorem length_of_mem_levelNodesList {roots : List ℕ} {n : ℕ} :
    ∀ {k : ℕ} {q : ℕ × List (Fin n)}, q ∈ levelNodesList roots n k → q.2.length = k
  | 0, q, hq => by
    simp only [levelNodesList, List.mem_map] at hq
    rcases hq with ⟨a, _, rfl⟩
    rfl
  | k + 1, q, hq => by
    simp only [levelNodesList, List.mem_flatMap, List.mem_map] at hq
    rcases hq with ⟨q', hq', i, _, rfl⟩
    simp [length_of_mem_levelNodesList hq']

private theorem mem_levelNodesList (eff : EffABoxData O D n) (t₀ : AugmentedType L n)
    {a : ℕ} {w : List (Fin n)} (hdom : InForestDom eff t₀ a w) :
    (a, w) ∈ levelNodesList eff.roots n w.length := by
  induction w with
  | nil =>
    simp only [List.length_nil, levelNodesList, List.mem_map]
    exact ⟨a, hdom, rfl⟩
  | cons i w ih =>
    simp only [List.length_cons, levelNodesList, List.mem_flatMap, List.mem_map]
    exact ⟨(a, w), ih hdom.1, i, List.mem_finRange i, rfl⟩

/-- Every variable in `(csLevel eff t₀ m).vars` has path length `≤ m + 1`. -/
private theorem csLevel_vars_length_le (eff : EffABoxData O D n) (t₀ : AugmentedType L n)
    {m : ℕ} {v : TreeVar n} (hv : v ∈ (csLevel eff t₀ m).vars) :
    v.2.1.length ≤ m + 1 := by
  rw [ConstraintSystem.mem_vars_iff] at hv
  rcases hv with ⟨c, hc, l, rfl⟩
  rcases hc with hcA | hcN
  · rw [csA0, ConstraintSystem.mem_mapVars_iff] at hcA
    rcases hcA with ⟨c', _, rfl⟩
    simp only [Function.comp_apply]
    rcases c'.args l with ⟨a, f, j⟩
    refine Fin.cases ?_ ?_ j
    · simp [aboxVarMap, locVarMap_zero]
    · intro i
      simp [aboxVarMap, locVarMap_succ]
  · simp only [Set.mem_iUnion] at hcN
    rcases hcN with ⟨⟨a, w⟩, ⟨_, hlen⟩, hcN'⟩
    rw [csNode, ConstraintSystem.mem_mapVars_iff] at hcN'
    rcases hcN' with ⟨c', _, rfl⟩
    simp only [Function.comp_apply]
    rcases c'.args l with ⟨f, j⟩
    simp only at hlen
    refine Fin.cases ?_ ?_ j
    · simp only [locVarMap_zero]
      omega
    · intro i
      simp only [locVarMap_succ, List.length_cons]
      omega

/-- Every variable of `(csNode eff t₀ a (i :: w)).vars` that already appears in `csLevel m`
or any distinct sibling node at depth `m + 1` must be a root variable `(a, i :: w, f)` of
`(a, i :: w)`, and therefore also occurs in `(csNode eff t₀ a w).vars`. -/
private theorem shared_var_mem_parent (eff : EffABoxData O D n) (t₀ : AugmentedType L n)
    {m : ℕ} {done : Finset (ℕ × List (Fin n))}
    (hdone : ∀ p ∈ done, InForestDom eff t₀ p.1 p.2 ∧ p.2.length = m + 1)
    {a : ℕ} {w : List (Fin n)} {i : Fin n}
    (hdom : InForestDom eff t₀ a (i :: w)) (hwlen : w.length = m)
    (hnot : (a, i :: w) ∉ done) {v : TreeVar n}
    (hv_old : v ∈ (csLevel eff t₀ m ∪ ⋃ p ∈ done, csNode eff t₀ p.1 p.2).vars)
    (hv_new : v ∈ (csNode eff t₀ a (i :: w)).vars) :
    v ∈ (csNode eff t₀ a w).vars := by
  rw [csNode, ConstraintSystem.vars_mapVars] at hv_new
  rcases hv_new with ⟨⟨f, j⟩, hfj, rfl⟩
  revert hfj hv_old
  refine Fin.cases ?_ ?_ j
  · intro hfj _
    simp only [locVarMap_zero]
    have hpatch := patches_iff.mp (nodeAug_patches eff t₀ hdom)
    have hpar : (f, i.succ) ∈ (nodeAug eff t₀ a w).cs.vars := (hpatch.2.2 f).mpr hfj
    rw [csNode, ConstraintSystem.vars_mapVars]
    exact ⟨(f, i.succ), hpar, rfl⟩
  · intro j' _ hv_old
    exfalso
    rw [ConstraintSystem.mem_vars_iff] at hv_old
    rcases hv_old with ⟨c, hc, l, hcl⟩
    rcases hc with hcL | hcD
    · have hle := csLevel_vars_length_le eff t₀
        (ConstraintSystem.mem_vars_iff.mpr ⟨c, hcL, l, hcl⟩)
      simp only [locVarMap_succ, List.length_cons] at hle
      omega
    · simp only [Set.mem_iUnion] at hcD
      rcases hcD with ⟨⟨a', w'⟩, hp_mem, hcD'⟩
      rw [csNode, ConstraintSystem.mem_mapVars_iff] at hcD'
      rcases hcD' with ⟨c', _, rfl⟩
      have hcl' : locVarMap a' w' (c'.args l) = locVarMap a (i :: w) (f, j'.succ) := hcl
      have hplen := (hdone (a', w') hp_mem).2
      simp only at hplen
      rcases harg' : c'.args l with ⟨f', k'⟩
      rw [harg'] at hcl'
      cases k' using Fin.cases with
      | zero =>
        have hlen' := congrArg (fun x : TreeVar n => x.2.1.length) hcl'
        simp only [locVarMap_zero, locVarMap_succ, List.length_cons] at hlen'
        omega
      | succ k'' =>
        simp only [locVarMap_succ, Prod.mk.injEq, List.cons.injEq] at hcl'
        have heq : (a', w') = (a, i :: w) := Prod.ext hcl'.1 hcl'.2.1.2
        rw [heq] at hp_mem
        exact hnot hp_mem

/-- **Claim 1** (`claim:patchwork`, `main.tex:559-562, 876-909`): every depth truncation
$\mathfrak{C}^m$ of the forest constraint system is satisfiable in `D`. -/
private theorem claim_patchwork_aux (hom : IsOmegaAdmissible v D)
    (eff : EffABoxData O D n) (t₀ : AugmentedType L n) (m : ℕ) :
    (csLevel eff t₀ m).Satisfiable D := by
  classical
  have _ : Nonempty D := hom.sig.nonemptyDomain
  induction m with
  | zero =>
    rw [csLevel_zero_eq]
    exact (ConstraintSystem.satisfiable_mapVars_of_injective aboxVarMap_injective).mpr eff.cs_sat
  | succ m ih =>
    let S : Finset (ℕ × List (Fin n)) :=
      (levelNodesList eff.roots n (m + 1)).toFinset.filter fun p => InForestDom eff t₀ p.1 p.2
    have hS_sub : ∀ p ∈ S, InForestDom eff t₀ p.1 p.2 ∧ p.2.length = m + 1 := by
      intro p hp
      simp only [S, Finset.mem_filter, List.mem_toFinset] at hp
      exact ⟨hp.2, length_of_mem_levelNodesList hp.1⟩
    have hstep : ∀ T : Finset (ℕ × List (Fin n)),
        (∀ p ∈ T, InForestDom eff t₀ p.1 p.2 ∧ p.2.length = m + 1) →
        ∃ csbar : ConstraintSystem L (TreeVar n),
          csbar.IsComplete ∧ csbar.Satisfiable D ∧
          (csLevel eff t₀ m ∪ ⋃ p ∈ T, csNode eff t₀ p.1 p.2) ⊆ csbar ∧
          csbar.vars = (csLevel eff t₀ m ∪ ⋃ p ∈ T, csNode eff t₀ p.1 p.2).vars := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        obtain ⟨h, hh⟩ := ConstraintSystem.satisfiable_iff.mp ih
        refine ⟨completeWith (csLevel eff t₀ m) h,
          completeWith_isComplete hom.sig hom.patchwork.jepd hh,
          ConstraintSystem.satisfiable_iff.mpr ⟨h, completeWith_isSolution _ _⟩, ?_, ?_⟩
        · simpa using subset_completeWith hh
        · simpa using completeWith_vars hh
      | @insert p T' hp_not ihT =>
        intro hT
        have hT' : ∀ q ∈ T', InForestDom eff t₀ q.1 q.2 ∧ q.2.length = m + 1 :=
          fun q hq => hT q (Finset.mem_insert_of_mem hq)
        obtain ⟨csbar, hcomp, hsat, hsub, hvars⟩ := ihT hT'
        obtain ⟨hp_dom, hp_len⟩ := hT p (Finset.mem_insert_self p T')
        rcases p with ⟨a, u⟩
        cases u with
        | nil => simp at hp_len
        | cons i w =>
          have hwlen : w.length = m := by simpa using hp_len
          have hpar_dom : InForestDom eff t₀ a w := hp_dom.1
          have hpar_sub : csNode eff t₀ a w ⊆ csbar := by
            intro c hc
            apply hsub
            left
            right
            simp only [Set.mem_iUnion]
            exact ⟨(a, w), ⟨hpar_dom, le_of_eq hwlen⟩, hc⟩
          have hnew_aug := nodeAug_mem_elimResult eff t₀ hp_dom
          have hpar_aug := nodeAug_mem_elimResult eff t₀ hpar_dom
          have hnew_sat : (csNode eff t₀ a (i :: w)).Satisfiable D :=
            (ConstraintSystem.satisfiable_mapVars_of_injective (locVarMap_injective a (i :: w))).mpr
              (elimResult_locallyRealizable hnew_aug).cs_sat
          have hnew_comp : (csNode eff t₀ a (i :: w)).IsComplete :=
            ConstraintSystem.isComplete_mapVars_of_injective (locVarMap_injective a (i :: w))
              (elimResult_subset_valid hnew_aug).localSystem.complete
          have hpar_comp : (csNode eff t₀ a w).IsComplete :=
            ConstraintSystem.isComplete_mapVars_of_injective (locVarMap_injective a w)
              (elimResult_subset_valid hpar_aug).localSystem.complete
          have hagree : csbar.AgreesOnShared (csNode eff t₀ a (i :: w)) := by
            rw [ConstraintSystem.agreesOnShared_iff]
            intro k P args hargs
            by_cases hk : k = 0
            · subst hk
              exact False.elim (hom.sig.noNullary.false P)
            · have hargs_par : ∀ l, args l ∈ (csNode eff t₀ a w).vars := by
                intro l
                have ⟨h1, h2⟩ := hargs l
                rw [hvars] at h1
                exact shared_var_mem_parent eff t₀ hT' hp_dom hwlen hp_not h1 h2
              have hargs_new : ∀ l, args l ∈ (csNode eff t₀ a (i :: w)).vars :=
                fun l => (hargs l).2
              have hargs_bar : ∀ l, args l ∈ csbar.vars := fun l => (hargs l).1
              have hne_rel : ¬ IsEmpty (L.Relations k) := not_isEmpty_iff.mpr ⟨P⟩
              rcases (ConstraintSystem.isComplete_iff.mp hpar_comp) k with hempty | hpar_u
              · exact False.elim (hne_rel hempty)
              rcases (ConstraintSystem.isComplete_iff.mp hnew_comp) k with hempty | hnew_u
              · exact False.elim (hne_rel hempty)
              rcases (ConstraintSystem.isComplete_iff.mp hcomp) k with hempty | hbar_u
              · exact False.elim (hne_rel hempty)
              obtain ⟨P₁, hP₁_mem, _⟩ := hpar_u args hargs_par
              obtain ⟨P₂, hP₂_mem, hP₂_uniq⟩ := hnew_u args hargs_new
              obtain ⟨P₃, _, hP₃_uniq⟩ := hbar_u args hargs_bar
              obtain ⟨hpair, hpair_sol⟩ :=
                ConstraintSystem.satisfiable_iff.mp (pair_satisfiable_of_patches eff t₀ hp_dom)
              have hrel₁ : Structure.RelMap P₁ (hpair ∘ args) :=
                (ConstraintSystem.isSolution_iff.mp hpair_sol) ⟨k, P₁, args⟩ (Or.inl hP₁_mem)
              have hrel₂ : Structure.RelMap P₂ (hpair ∘ args) :=
                (ConstraintSystem.isSolution_iff.mp hpair_sol) ⟨k, P₂, args⟩ (Or.inr hP₂_mem)
              rcases (isJEPD_iff.mp hom.patchwork.jepd) k (Nat.pos_of_ne_zero hk) with
                hempty | hpart
              · exact False.elim (hne_rel hempty)
              obtain ⟨Q, _, hQuniq⟩ := hpart (hpair ∘ args)
              have hP₁₂ : P₁ = P₂ := (hQuniq P₁ hrel₁).trans (hQuniq P₂ hrel₂).symm
              subst hP₁₂
              have hP₁_bar : ⟨k, P₁, args⟩ ∈ csbar := hpar_sub hP₁_mem
              have hP₁₃ : P₁ = P₃ := hP₃_uniq P₁ hP₁_bar
              constructor
              · intro hP_bar
                have hPP₁ : P = P₁ := (hP₃_uniq P hP_bar).trans hP₁₃.symm
                subst hPP₁
                exact hP₂_mem
              · intro hP_new
                have hPP₁ : P = P₁ := hP₂_uniq P hP_new
                subst hPP₁
                exact hP₁_bar
          have hunion_sat : (csbar ∪ csNode eff t₀ a (i :: w)).Satisfiable D :=
            ConstraintSystem.satisfiable_union_of_ap hom.patchwork.ap hcomp hnew_comp hagree
              hsat hnew_sat
          obtain ⟨h', hh'⟩ := ConstraintSystem.satisfiable_iff.mp hunion_sat
          refine ⟨completeWith (csbar ∪ csNode eff t₀ a (i :: w)) h',
            completeWith_isComplete hom.sig hom.patchwork.jepd hh',
            ConstraintSystem.satisfiable_iff.mpr ⟨h', completeWith_isSolution _ _⟩, ?_, ?_⟩
          · intro c hc
            apply subset_completeWith hh'
            rcases hc with hcL | hcU
            · exact Or.inl (hsub (Or.inl hcL))
            · simp only [Set.mem_iUnion, Finset.mem_insert] at hcU
              rcases hcU with ⟨q, rfl | hq', hcq⟩
              · exact Or.inr hcq
              · refine Or.inl (hsub (Or.inr ?_))
                simp only [Set.mem_iUnion]
                exact ⟨q, hq', hcq⟩
          · rw [completeWith_vars hh']
            ext x
            rw [ConstraintSystem.mem_vars_iff, ConstraintSystem.mem_vars_iff]
            simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert]
            constructor
            · rintro ⟨c, hcBar | hcNew, l, rfl⟩
              · have hvbar : c.args l ∈ csbar.vars :=
                  ConstraintSystem.mem_vars_iff.mpr ⟨c, hcBar, l, rfl⟩
                rw [hvars, ConstraintSystem.mem_vars_iff] at hvbar
                rcases hvbar with ⟨c', hcL | hcU, l', heq⟩
                · exact ⟨c', Or.inl hcL, l', heq⟩
                · simp only [Set.mem_iUnion] at hcU
                  rcases hcU with ⟨q, hq', hcq⟩
                  exact ⟨c', Or.inr ⟨q, Or.inr hq', hcq⟩, l', heq⟩
              · exact ⟨c, Or.inr ⟨(a, i :: w), Or.inl rfl, hcNew⟩, l, rfl⟩
            · rintro ⟨c, hcL | ⟨q, rfl | hq', hcq⟩, l, rfl⟩
              · have hvbar : c.args l ∈ csbar.vars := by
                  rw [hvars, ConstraintSystem.mem_vars_iff]
                  exact ⟨c, Or.inl hcL, l, rfl⟩
                rw [ConstraintSystem.mem_vars_iff] at hvbar
                rcases hvbar with ⟨c', hc', l', heq⟩
                exact ⟨c', Or.inl hc', l', heq⟩
              · exact ⟨c, Or.inr hcq, l, rfl⟩
              · have hvbar : c.args l ∈ csbar.vars := by
                  rw [hvars, ConstraintSystem.mem_vars_iff]
                  refine ⟨c, Or.inr ?_, l, rfl⟩
                  simp only [Set.mem_iUnion]
                  exact ⟨q, hq', hcq⟩
                rw [ConstraintSystem.mem_vars_iff] at hvbar
                rcases hvbar with ⟨c', hc', l', heq⟩
                exact ⟨c', Or.inl hc', l', heq⟩
    obtain ⟨csbar, _, hsat, hsub, _⟩ := hstep S hS_sub
    apply hsat.mono
    intro c hc
    apply hsub
    rcases hc with hcA | hcN
    · exact Or.inl (Or.inl hcA)
    · simp only [Set.mem_iUnion] at hcN
      rcases hcN with ⟨p, ⟨hdom, hlen⟩, hcp⟩
      by_cases hle : p.2.length ≤ m
      · refine Or.inl (Or.inr ?_)
        simp only [Set.mem_iUnion]
        exact ⟨p, ⟨hdom, hle⟩, hcp⟩
      · have heq : p.2.length = m + 1 := by omega
        refine Or.inr ?_
        simp only [Set.mem_iUnion]
        refine ⟨p, ?_, hcp⟩
        simp only [S, Finset.mem_filter, List.mem_toFinset]
        refine ⟨?_, hdom⟩
        rw [← heq]
        exact mem_levelNodesList eff t₀ hdom

private theorem csForest_satisfiable (hom : IsOmegaAdmissible v D)
    (eff : EffABoxData O D n) (t₀ : AugmentedType L n) :
    (csForest eff t₀).Satisfiable D := by
  have _ : Nonempty D := hom.sig.nonemptyDomain
  obtain ⟨e, he⟩ := exists_injective_nat (TreeVar n)
  rw [← ConstraintSystem.satisfiable_mapVars_of_injective he]
  apply isHomOmegaCompact_iff.mp hom.omegaCompact
  intro cs' hsub
  have hcover : ∀ l : FinConstraintSystem L, l.toSet ⊆ (csForest eff t₀).mapVars e →
      ∃ M : ℕ, l.toSet ⊆ (csLevel eff t₀ M).mapVars e := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨0, fun _ h => False.elim (List.not_mem_nil (FinConstraintSystem.mem_toSet.mp h))⟩
    | cons c rest ih =>
      intro hsub'
      have hc : c ∈ (csForest eff t₀).mapVars e :=
        hsub' (FinConstraintSystem.mem_toSet.mpr List.mem_cons_self)
      have hrest : FinConstraintSystem.toSet rest ⊆ (csForest eff t₀).mapVars e := fun x hx =>
        hsub' (FinConstraintSystem.mem_toSet.mpr
          (List.mem_cons_of_mem c (FinConstraintSystem.mem_toSet.mp hx)))
      obtain ⟨M₂, hM₂⟩ := ih hrest
      rw [ConstraintSystem.mem_mapVars_iff] at hc
      rcases hc with ⟨c₀, hc₀, rfl⟩
      rw [csForest, Set.mem_iUnion] at hc₀
      obtain ⟨M₁, hM₁⟩ := hc₀
      refine ⟨max M₁ M₂, fun x hx => ?_⟩
      simp only [FinConstraintSystem.mem_toSet, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ConstraintSystem.mem_mapVars_iff.mpr
          ⟨c₀, csLevel_mono eff t₀ (le_max_left M₁ M₂) hM₁, rfl⟩
      · have hxm := hM₂ (FinConstraintSystem.mem_toSet.mpr hx')
        rw [ConstraintSystem.mem_mapVars_iff] at hxm
        rcases hxm with ⟨c₁, hc₁, rfl⟩
        exact ConstraintSystem.mem_mapVars_iff.mpr
          ⟨c₁, csLevel_mono eff t₀ (le_max_right M₁ M₂) hc₁, rfl⟩
  obtain ⟨M, hM⟩ := hcover cs' hsub
  have hMsat : ((csLevel eff t₀ M).mapVars e).Satisfiable D :=
    (ConstraintSystem.satisfiable_mapVars_of_injective he).mpr
      (claim_patchwork_aux hom eff t₀ M)
  exact hMsat.mono hM

/-- Variable-origin characterization: for every node `(a, u) ∈ Δ^I`, a variable `(a, u, f)`
occurs in `csForest` iff `(f, 0)` occurs in `(nodeAug a u).cs.vars`. -/
private theorem mem_csForest_vars_iff (eff : EffABoxData O D n) (t₀ : AugmentedType L n)
    {a : ℕ} {u : List (Fin n)} (hdom : InForestDom eff t₀ a u) (f : ℕ) :
    (a, u, f) ∈ (csForest eff t₀).vars ↔ (f, 0) ∈ (nodeAug eff t₀ a u).cs.vars := by
  constructor
  · intro hv
    rw [ConstraintSystem.mem_vars_iff] at hv
    rcases hv with ⟨c, hc, l, hcl⟩
    rw [csForest, Set.mem_iUnion] at hc
    rcases hc with ⟨m, hcA | hcN⟩
    · rw [csA0, ConstraintSystem.mem_mapVars_iff] at hcA
      rcases hcA with ⟨c', hc', rfl⟩
      have hcl' : aboxVarMap (c'.args l) = (a, u, f) := hcl
      have hvar : c'.args l ∈ eff.cs.vars :=
        ConstraintSystem.mem_vars_iff.mpr ⟨c', hc', l, rfl⟩
      rcases harg : c'.args l with ⟨a', f', j'⟩
      rw [harg] at hcl' hvar
      cases j' using Fin.cases with
      | zero =>
        simp only [aboxVarMap, locVarMap_zero, Prod.mk.injEq] at hcl'
        obtain ⟨rfl, rfl, rfl⟩ := hcl'
        have ha' : a' ∈ eff.roots := eff.vars_inds _ hvar
        exact (eff.vars_agree a' ha' f' 0).mp hvar
      | succ i =>
        simp only [aboxVarMap, locVarMap_succ, Prod.mk.injEq] at hcl'
        obtain ⟨rfl, rfl, rfl⟩ := hcl'
        have ha' : a' ∈ eff.roots := eff.vars_inds _ hvar
        have hpar : (f', i.succ) ∈ (eff.aug a').cs.vars :=
          (eff.vars_agree a' ha' f' i.succ).mp hvar
        have hpatch := patches_iff.mp (nodeAug_patches eff t₀ hdom)
        exact (hpatch.2.2 f').mp hpar
    · simp only [Set.mem_iUnion] at hcN
      rcases hcN with ⟨⟨a', w'⟩, ⟨_, _⟩, hcN'⟩
      rw [csNode, ConstraintSystem.mem_mapVars_iff] at hcN'
      rcases hcN' with ⟨c', hc', rfl⟩
      have hcl' : locVarMap a' w' (c'.args l) = (a, u, f) := hcl
      have hvar : c'.args l ∈ (nodeAug eff t₀ a' w').cs.vars :=
        ConstraintSystem.mem_vars_iff.mpr ⟨c', hc', l, rfl⟩
      rcases harg : c'.args l with ⟨f', j'⟩
      rw [harg] at hcl' hvar
      cases j' using Fin.cases with
      | zero =>
        simp only [locVarMap_zero, Prod.mk.injEq] at hcl'
        obtain ⟨rfl, rfl, rfl⟩ := hcl'
        exact hvar
      | succ i =>
        simp only [locVarMap_succ, Prod.mk.injEq] at hcl'
        obtain ⟨rfl, rfl, rfl⟩ := hcl'
        have hpatch := patches_iff.mp (nodeAug_patches eff t₀ hdom)
        exact (hpatch.2.2 f').mp hvar
  · intro hfj
    have hvar : (a, u, f) ∈ (csNode eff t₀ a u).vars := by
      rw [csNode, ConstraintSystem.vars_mapVars]
      exact ⟨(f, 0), hfj, rfl⟩
    rw [ConstraintSystem.mem_vars_iff] at hvar ⊢
    rcases hvar with ⟨c, hc, l, hcl⟩
    exact ⟨c, csNode_subset_csForest eff t₀ hdom hc, l, hcl⟩

/-- Construct the forest-shaped interpretation from `eff`, `t₀`, and a solution `hI` of
`csForest` (`main.tex:540-575`). -/
private noncomputable def mkForestInterp (eff : EffABoxData O D n) (t₀ : AugmentedType L n)
    (hI : TreeVar n → D) : Interpretation D := by
  classical
  let a₀ : ℕ := eff.roots.head eff.roots_nonempty
  have ha₀ : a₀ ∈ eff.roots := List.head_mem eff.roots_nonempty
  exact
    { Dom := {p : ℕ × List (Fin n) // InForestDom eff t₀ p.1 p.2}
      nonemptyDom := ⟨⟨(a₀, []), ha₀⟩⟩
      interpConcept := fun A => {d | Concept.atom A ∈ (nodeAug eff t₀ d.1.1 d.1.2).root}
      interpRole := fun r d e =>
        (d.1.2 = [] ∧ e.1.2 = [] ∧ (r, d.1.1, e.1.1) ∈ eff.roleAssertions) ∨
        (∃ i : Fin n, e.1 = (d.1.1, i :: d.1.2) ∧ i ∈ (nodeAug eff t₀ d.1.1 d.1.2).succ r)
      interpFeat := fun f d =>
        if (d.1.1, d.1.2, f) ∈ (csForest eff t₀).vars then some (hI (d.1.1, d.1.2, f)) else none
      interpInd := fun a =>
        if ha : a ∈ eff.roots then ⟨(a, []), ha⟩ else ⟨(a₀, []), ha₀⟩ }

/-- **Claim 2** (`claim:soundness`, `main.tex:576-580, 911-994`): for every concept
$C \in \mathcal{M}$ and every node $d = (a, w) \in \Delta^{\mathcal{I}}$,
$C \in \mathsf{root}(\mathsf{end}(w)) \iff d \in C^{\mathcal{I}}$. -/
private theorem claim_soundness_aux (hnorm : O.IsNormalized) (hsig : IsConcreteDomainSig L D)
    (hjepd : IsJEPD L D) (eff : EffABoxData O D n) (t₀ : AugmentedType L n)
    {hI : TreeVar n → D} (hhI : (csForest eff t₀).IsSolution D hI) :
    ∀ C ∈ O.closureM, ∀ d : (mkForestInterp eff t₀ hI).Dom,
      C ∈ (nodeAug eff t₀ d.1.1 d.1.2).root ↔ d ∈ evalConcept (mkForestInterp eff t₀ hI) C := by
  classical
  intro C
  induction C with
  | top =>
    intro hC d
    have hval := elimResult_subset_valid (nodeAug_mem_elimResult eff t₀ d.2)
    simp [hval.root_isType.top_mem hC]
  | atom A =>
    intro _ d
    rw [evalConcept_atom]
    rfl
  | neg C' ih =>
    intro hC d
    have hC' : C' ∈ O.closureM := O.mem_closureM_of_neg hC
    have hval := elimResult_subset_valid (nodeAug_mem_elimResult eff t₀ d.2)
    have hneg := hval.root_isType.neg_iff C' hC
    rw [evalConcept_neg, Set.mem_compl_iff, ← ih hC' d]
    tauto
  | and C₁ C₂ ih₁ ih₂ =>
    intro hC d
    have h₁ : C₁ ∈ O.closureM := O.mem_closureM_of_and_left hC
    have h₂ : C₂ ∈ O.closureM := O.mem_closureM_of_and_right hC
    have hval := elimResult_subset_valid (nodeAug_mem_elimResult eff t₀ d.2)
    rw [hval.root_isType.and_iff C₁ C₂ hC, evalConcept_and, Set.mem_inter_iff,
      ih₁ h₁ d, ih₂ h₂ d]
  | or _ _ _ _ =>
    intro hC
    exact False.elim (Concept.not_isNormalized_or _ _ (O.isNormalized_of_mem_closureM hnorm hC))
  | existsRole r C' ih =>
    intro hC d
    rw [mem_evalConcept_existsRole]
    rcases d with ⟨⟨a, w⟩, hdom⟩
    have hC' : C' ∈ O.closureM := O.mem_closureM_of_existsRole hC
    have haug_mem := nodeAug_mem_elimResult eff t₀ hdom
    have hval := elimResult_subset_valid haug_mem
    have hloc := elimResult_locallyRealizable haug_mem
    constructor
    · intro hmem
      obtain ⟨i, hi_succ, hi_C'⟩ := (hloc.existsRole_iff r C' hC).mp hmem
      have hchild_dom : InForestDom eff t₀ a (i :: w) := ⟨hdom, r, hi_succ⟩
      have hpatch := patches_iff.mp (nodeAug_patches eff t₀ hchild_dom)
      refine ⟨⟨(a, i :: w), hchild_dom⟩, Or.inr ⟨i, rfl, hi_succ⟩, ?_⟩
      rw [← ih hC' ⟨(a, i :: w), hchild_dom⟩, hpatch.1]
      exact hi_C'
    · rintro ⟨⟨⟨b, u⟩, hdom_e⟩, hrole, heC'⟩
      by_contra hnot
      have hneg_cl : .neg (.existsRole r C') ∈ O.closureM :=
        O.neg_existsRole_mem_closureM hC
      have hneg_mem : .neg (.existsRole r C') ∈ (nodeAug eff t₀ a w).root := by
        have := hval.root_isType.neg_iff (.existsRole r C') hneg_cl
        tauto
      have he_mem : C' ∈ (nodeAug eff t₀ b u).root := (ih hC' ⟨(b, u), hdom_e⟩).mpr heC'
      rcases hrole with ⟨hw, hu, hrab⟩ | ⟨i, hEq, hi_succ⟩
      · simp only at hw hu hrab
        subst hw
        subst hu
        exact eff.neg_existsRole a hdom r C' b hneg_mem hrab he_mem
      · simp only [Prod.mk.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        have hpatch := patches_iff.mp (nodeAug_patches eff t₀ hdom_e)
        rw [hpatch.1] at he_mem
        exact hnot ((hloc.existsRole_iff r C' hC).mpr ⟨i, hi_succ, he_mem⟩)
  | forallRole _ _ _ =>
    intro hC
    exact False.elim
      (Concept.not_isNormalized_forallRole _ _ (O.isNormalized_of_mem_closureM hnorm hC))
  | existsCD k P ps =>
    intro hC d
    rw [mem_evalConcept_existsCD]
    have hdom : InForestDom eff t₀ d.1.1 d.1.2 := d.2
    have haug_mem := nodeAug_mem_elimResult eff t₀ hdom
    have hval := elimResult_subset_valid haug_mem
    constructor
    · intro hmem
      obtain ⟨vs, hvs_cs, hvs_match⟩ := (hval.localSystem.cd_iff k P ps hC).mp hmem
      let c_for : Constraint L (TreeVar n) := ⟨k, P, locVarMap d.1.1 d.1.2 ∘ vs⟩
      have hc_for : c_for ∈ csForest eff t₀ :=
        csNode_subset_csForest eff t₀ hdom
          (ConstraintSystem.mem_mapVars_iff.mpr ⟨⟨k, P, vs⟩, hvs_cs, rfl⟩)
      refine ⟨hI ∘ locVarMap d.1.1 d.1.2 ∘ vs, ?_,
        (ConstraintSystem.isSolution_iff.mp hhI) c_for hc_for⟩
      intro m
      have hvar_for : locVarMap d.1.1 d.1.2 (vs m) ∈ (csForest eff t₀).vars :=
        ConstraintSystem.mem_vars_iff.mpr ⟨c_for, hc_for, m, rfl⟩
      have hm := hvs_match m
      cases hpm : ps m with
      | feat f =>
        rw [hpm] at hm
        rw [mem_evalPath_feat]
        simp only [Function.comp_apply, hm, locVarMap_zero, mkForestInterp]
        rw [hm, locVarMap_zero] at hvar_for
        simp [hvar_for]
      | roleFeat r f =>
        rw [hpm] at hm
        rcases hm with ⟨j, hj_succ, hvs_eq⟩
        have hchild_dom : InForestDom eff t₀ d.1.1 (j :: d.1.2) := ⟨hdom, r, hj_succ⟩
        rw [mem_evalPath_roleFeat]
        refine ⟨⟨(d.1.1, j :: d.1.2), hchild_dom⟩, Or.inr ⟨j, rfl, hj_succ⟩, ?_⟩
        simp only [Function.comp_apply, hvs_eq, locVarMap_succ, mkForestInterp]
        rw [hvs_eq, locVarMap_succ] at hvar_for
        simp [hvar_for]
    · rintro ⟨cs_vals, hcs_paths, hrelP⟩
      by_contra hnot
      by_cases hk : k = 0
      · subst hk
        exact hsig.noNullary.false P
      cases hw : d.1.2 with
      | nil =>
        -- Root case `d.1.2 = []`: use completeness of `eff.cs` and `eff.neg_existsCD`.
        have hdom0 : InForestDom eff t₀ d.1.1 [] := by simpa only [hw] using hdom
        have hneg_cl : .neg (.existsCD k P ps) ∈ O.closureM :=
          O.neg_existsCD_mem_closureM hC
        have hneg_mem : .neg (.existsCD k P ps) ∈ (eff.aug d.1.1).root := by
          have h1 := hval.root_isType.neg_iff (.existsCD k P ps) hneg_cl
          rw [hw] at h1 hnot
          change (.existsCD k P ps ∈ (eff.aug d.1.1).root ↔ _) at h1
          tauto
        have hex_arg : ∀ m : Fin k, ∃ v : ABoxVar n,
            v ∈ eff.cs.vars ∧ hI (aboxVarMap v) = cs_vals m ∧
            match ps m with
            | .feat f => v = (d.1.1, f, 0)
            | .roleFeat r f =>
                (∃ b, (r, d.1.1, b) ∈ eff.roleAssertions ∧ v = (b, f, 0)) ∨
                (∃ j : Fin n, j ∈ (eff.aug d.1.1).succ r ∧ v = (d.1.1, f, j.succ)) := by
          intro m
          have hpm_val := hcs_paths m
          cases hpm : ps m with
          | feat f =>
            rw [hpm, mem_evalPath_feat] at hpm_val
            simp only [mkForestInterp, hw] at hpm_val
            split_ifs at hpm_val with hvar
            simp only [Option.some.injEq] at hpm_val
            have hloc_var : (f, 0) ∈ (eff.aug d.1.1).cs.vars :=
              (mem_csForest_vars_iff eff t₀ hdom0 f).mp hvar
            have heff_var : (d.1.1, f, 0) ∈ eff.cs.vars :=
              (eff.vars_agree d.1.1 hdom0 f 0).mpr hloc_var
            exact ⟨(d.1.1, f, 0), heff_var, hpm_val, rfl⟩
          | roleFeat r f =>
            rw [hpm, mem_evalPath_roleFeat] at hpm_val
            rcases hpm_val with ⟨⟨⟨b, u⟩, hdom_e⟩, hrole, hfeat⟩
            simp only [mkForestInterp] at hfeat
            split_ifs at hfeat with hvar
            simp only [Option.some.injEq] at hfeat
            rcases hrole with ⟨_, hu, hrab⟩ | ⟨j, hEq, hj_succ⟩
            · simp only at hu hrab
              subst hu
              have hb_root : b ∈ eff.roots := (eff.roleAssertions_sig r d.1.1 b hrab).2.2
              have hloc_var : (f, 0) ∈ (eff.aug b).cs.vars :=
                (mem_csForest_vars_iff eff t₀ hdom_e f).mp hvar
              have heff_var : (b, f, 0) ∈ eff.cs.vars :=
                (eff.vars_agree b hb_root f 0).mpr hloc_var
              exact ⟨(b, f, 0), heff_var, hfeat, Or.inl ⟨b, hrab, rfl⟩⟩
            · simp only [Prod.mk.injEq, hw] at hEq hj_succ
              obtain ⟨rfl, rfl⟩ := hEq
              have hchild_var : (f, 0) ∈ (nodeAug eff t₀ d.1.1 [j]).cs.vars :=
                (mem_csForest_vars_iff eff t₀ hdom_e f).mp hvar
              have hpatch := patches_iff.mp (nodeAug_patches eff t₀ hdom_e)
              have hloc_var : (f, j.succ) ∈ (eff.aug d.1.1).cs.vars :=
                (hpatch.2.2 f).mpr hchild_var
              have heff_var : (d.1.1, f, j.succ) ∈ eff.cs.vars :=
                (eff.vars_agree d.1.1 hdom0 f j.succ).mpr hloc_var
              exact ⟨(d.1.1, f, j.succ), heff_var, hfeat, Or.inr ⟨j, hj_succ, rfl⟩⟩
        choose vs hvs_var hvs_val hvs_match using hex_arg
        rcases (ConstraintSystem.isComplete_iff.mp eff.cs_complete) k with hempty | huniq
        · exact hempty.false P
        obtain ⟨P', hP'_mem, _⟩ := huniq vs hvs_var
        have hc_for : ⟨k, P', aboxVarMap ∘ vs⟩ ∈ csForest eff t₀ :=
          csA0_subset_csForest eff t₀
            (ConstraintSystem.mem_mapVars_iff.mpr ⟨⟨k, P', vs⟩, hP'_mem, rfl⟩)
        have hrelP' : Structure.RelMap P' cs_vals := by
          have hsol := (ConstraintSystem.isSolution_iff.mp hhI) _ hc_for
          have heq : hI ∘ (aboxVarMap ∘ vs) = cs_vals := funext hvs_val
          simpa only [heq] using hsol
        rcases (isJEPD_iff.mp hjepd) k (Nat.pos_of_ne_zero hk) with hempty | hpart
        · exact hempty.false P
        obtain ⟨Q, _, hQuniq⟩ := hpart cs_vals
        have hPP' : P = P' := (hQuniq P hrelP).trans (hQuniq P' hrelP').symm
        subst hPP'
        exact eff.neg_existsCD d.1.1 hdom0 k P ps hneg_mem vs hvs_match hP'_mem
      | cons i₀ w₀ =>
        -- Non-root case `d.1.2 = i₀ :: w₀`: use completeness of `(nodeAug d.1.1 w).cs`.
        have hdom1 : InForestDom eff t₀ d.1.1 (i₀ :: w₀) := by simpa only [hw] using hdom
        have hex_arg : ∀ m : Fin k, ∃ v : LocalVar n,
            v ∈ (nodeAug eff t₀ d.1.1 (i₀ :: w₀)).cs.vars ∧
            hI (locVarMap d.1.1 (i₀ :: w₀) v) = cs_vals m ∧
            match ps m with
            | .feat f => v = (f, 0)
            | .roleFeat r f => ∃ j : Fin n, j ∈ (nodeAug eff t₀ d.1.1 (i₀ :: w₀)).succ r ∧
                v = (f, j.succ) := by
          intro m
          have hpm_val := hcs_paths m
          cases hpm : ps m with
          | feat f =>
            rw [hpm, mem_evalPath_feat] at hpm_val
            simp only [mkForestInterp, hw] at hpm_val
            split_ifs at hpm_val with hvar
            simp only [Option.some.injEq] at hpm_val
            have hloc_var : (f, 0) ∈ (nodeAug eff t₀ d.1.1 (i₀ :: w₀)).cs.vars :=
              (mem_csForest_vars_iff eff t₀ hdom1 f).mp hvar
            exact ⟨(f, 0), hloc_var, hpm_val, rfl⟩
          | roleFeat r f =>
            rw [hpm, mem_evalPath_roleFeat] at hpm_val
            rcases hpm_val with ⟨⟨⟨b, u⟩, hdom_e⟩, hrole, hfeat⟩
            simp only [mkForestInterp] at hfeat
            split_ifs at hfeat with hvar
            simp only [Option.some.injEq] at hfeat
            rcases hrole with ⟨hw_nil, _, _⟩ | ⟨j, hEq, hj_succ⟩
            · simp [hw] at hw_nil
            · simp only [Prod.mk.injEq, hw] at hEq hj_succ
              obtain ⟨rfl, rfl⟩ := hEq
              have hchild_var : (f, 0) ∈ (nodeAug eff t₀ d.1.1 (j :: i₀ :: w₀)).cs.vars :=
                (mem_csForest_vars_iff eff t₀ hdom_e f).mp hvar
              have hpatch := patches_iff.mp (nodeAug_patches eff t₀ hdom_e)
              have hloc_var : (f, j.succ) ∈ (nodeAug eff t₀ d.1.1 (i₀ :: w₀)).cs.vars :=
                (hpatch.2.2 f).mpr hchild_var
              exact ⟨(f, j.succ), hloc_var, hfeat, ⟨j, hj_succ, rfl⟩⟩
        choose vs hvs_var hvs_val hvs_match using hex_arg
        have hcomp1 : (nodeAug eff t₀ d.1.1 (i₀ :: w₀)).cs.IsComplete := by
          simpa only [hw] using hval.localSystem.complete
        rcases (ConstraintSystem.isComplete_iff.mp hcomp1) k with hempty | huniq
        · exact hempty.false P
        obtain ⟨P', hP'_mem, _⟩ := huniq vs hvs_var
        have hc_for : ⟨k, P', locVarMap d.1.1 (i₀ :: w₀) ∘ vs⟩ ∈ csForest eff t₀ :=
          csNode_subset_csForest eff t₀ hdom1
            (ConstraintSystem.mem_mapVars_iff.mpr ⟨⟨k, P', vs⟩, hP'_mem, rfl⟩)
        have hrelP' : Structure.RelMap P' cs_vals := by
          have hsol := (ConstraintSystem.isSolution_iff.mp hhI) _ hc_for
          have heq : hI ∘ (locVarMap d.1.1 (i₀ :: w₀) ∘ vs) = cs_vals := funext hvs_val
          simpa only [heq] using hsol
        rcases (isJEPD_iff.mp hjepd) k (Nat.pos_of_ne_zero hk) with hempty | hpart
        · exact hempty.false P
        obtain ⟨Q, _, hQuniq⟩ := hpart cs_vals
        have hPP' : P = P' := (hQuniq P hrelP).trans (hQuniq P' hrelP').symm
        subst hPP'
        have hcd1 := hval.localSystem.cd_iff k P ps hC
        rw [hw] at hcd1 hnot
        exact hnot (hcd1.mpr ⟨vs, hP'_mem, hvs_match⟩)
  | forallCD _ _ _ =>
    intro hC
    exact False.elim
      (Concept.not_isNormalized_forallCD _ _ (O.isNormalized_of_mem_closureM hnorm hC))

end ForestModel

/-! ### Public Soundness Results (`claim:patchwork`, `claim:soundness`, `lem:soundness`) -/

/-- The depth-`m` constraint system $\mathfrak{C}^m$ built from a successful run of Algorithm 1
(`main.tex:555`). -/
noncomputable def forestCSLevel {L : Language.{0, 0}} {v : Vocabulary L} {O : Ontology L}
    {D : Type*} [L.Structure D] {n : ℕ} (hom : IsOmegaAdmissible v D)
    (hacc : TypeElimAccepts O D n) (m : ℕ) :
    ConstraintSystem L (TreeVar n) :=
  let _ : Nonempty D := hom.sig.nonemptyDomain
  csLevel (mkEffABoxData hacc) (typeElimAccepts_iff.mp hacc).1.choose m

/-- **Claim 1** (`claim:patchwork`, `main.tex:559-562, 876-909`): for every depth
$m \in \mathbb{N}$, the constraint system $\mathfrak{C}^m$ has a solution in `D`. -/
theorem claim_patchwork {L : Language.{0, 0}} {v : Vocabulary L} {O : Ontology L} {D : Type*}
    [L.Structure D] {n : ℕ} (hom : IsOmegaAdmissible v D)
    (hacc : TypeElimAccepts O D n) (m : ℕ) :
    (forestCSLevel hom hacc m).Satisfiable D := by
  let _ : Nonempty D := hom.sig.nonemptyDomain
  exact claim_patchwork_aux hom (mkEffABoxData hacc) (typeElimAccepts_iff.mp hacc).1.choose m

/-- The forest-shaped interpretation $\mathcal{I}$ built from a successful run of Algorithm 1
(`main.tex:518-575`). -/
noncomputable def forestInterp {L : Language.{0, 0}} {v : Vocabulary L} {O : Ontology L}
    {D : Type*} [L.Structure D] {n : ℕ} (hom : IsOmegaAdmissible v D)
    (hacc : TypeElimAccepts O D n) : Interpretation D :=
  let _ : Nonempty D := hom.sig.nonemptyDomain
  let eff := mkEffABoxData hacc
  let t₀ := (typeElimAccepts_iff.mp hacc).1.choose
  mkForestInterp eff t₀
    (ConstraintSystem.satisfiable_iff.mp (csForest_satisfiable hom eff t₀)).choose

/-- The augmented type $\mathsf{end}(w)$ associated with each domain element `d` of
`forestInterp` (`main.tex:522`). -/
noncomputable def forestNodeAug {L : Language.{0, 0}} {v : Vocabulary L} {O : Ontology L}
    {D : Type*} [L.Structure D] {n : ℕ} (hom : IsOmegaAdmissible v D)
    (hacc : TypeElimAccepts O D n) (d : (forestInterp hom hacc).Dom) :
    AugmentedType L n :=
  let _ : Nonempty D := hom.sig.nonemptyDomain
  nodeAug (mkEffABoxData hacc) (typeElimAccepts_iff.mp hacc).1.choose d.1.1 d.1.2

/-- **Claim 2** (`claim:soundness`, `main.tex:576-580, 911-994`): for every concept
$C \in \mathcal{M}$ and every domain element $d \in \Delta^{\mathcal{I}}$ of the forest model,
$C \in \mathsf{root}(\mathsf{end}(d))$ iff $d \in C^{\mathcal{I}}$. -/
theorem claim_soundness {L : Language.{0, 0}} {v : Vocabulary L} {O : Ontology L} {D : Type*}
    [L.Structure D] {n : ℕ} (hnorm : O.IsNormalized) (hom : IsOmegaAdmissible v D)
    (hacc : TypeElimAccepts O D n) {C : Concept L} (hC : C ∈ O.closureM)
    (d : (forestInterp hom hacc).Dom) :
    C ∈ (forestNodeAug hom hacc d).root ↔ d ∈ evalConcept (forestInterp hom hacc) C := by
  let _ : Nonempty D := hom.sig.nonemptyDomain
  exact claim_soundness_aux hnorm hom.sig hom.patchwork.jepd
    (mkEffABoxData hacc) (typeElimAccepts_iff.mp hacc).1.choose
    (ConstraintSystem.satisfiable_iff.mp
      (csForest_satisfiable hom (mkEffABoxData hacc)
        (typeElimAccepts_iff.mp hacc).1.choose)).choose_spec C hC d

/-- **Lemma 1 (Soundness)** (`lem:soundness`, `main.tex:511-514`): if Algorithm 1 accepts a
normalized ontology `O` over an $\omega$-admissible concrete domain `D`, then `O` is consistent. -/
theorem lemma_soundness {L : Language.{0, 0}} {v : Vocabulary L} {O : Ontology L} {D : Type*}
    [L.Structure D] {n : ℕ} (hnorm : O.IsNormalized) (hom : IsOmegaAdmissible v D)
    (hacc : TypeElimAccepts O D n) :
    O ∈ Consistent D := by
  let _ : Nonempty D := hom.sig.nonemptyDomain
  let eff := mkEffABoxData hacc
  let t₀ := (typeElimAccepts_iff.mp hacc).1.choose
  have hhI := (ConstraintSystem.satisfiable_iff.mp (csForest_satisfiable hom eff t₀)).choose_spec
  rw [mem_consistent_iff]
  refine ⟨forestInterp hom hacc, ?_, ?_⟩
  · intro α hα
    cases α with
    | concept C a =>
      rw [modelsABoxAssertion_concept]
      have ha_root : a ∈ eff.roots := eff.aboxInds_sub a (O.mem_aboxInds_of_concept hα)
      have hC_cl : C ∈ O.closureM :=
        Ontology.mem_closureM_iff.mpr (Or.inl (O.mem_subconcepts_of_abox hα))
      have hC_root : C ∈ (eff.aug a).root := eff.concept_assertions C a hα
      have hind : (forestInterp hom hacc).interpInd a = ⟨(a, []), ha_root⟩ := by
        simp only [forestInterp, mkForestInterp, eff, ha_root, ↓reduceDIte]
      rw [hind]
      exact (claim_soundness_aux hnorm hom.sig hom.patchwork.jepd eff t₀ hhI C hC_cl
        ⟨(a, []), ha_root⟩).mp hC_root
    | role r a b =>
      rw [modelsABoxAssertion_role]
      have ha_root : a ∈ eff.roots := eff.aboxInds_sub a (O.mem_aboxInds_of_role_left hα)
      have hb_root : b ∈ eff.roots := eff.aboxInds_sub b (O.mem_aboxInds_of_role_right hα)
      have hrab : (r, a, b) ∈ eff.roleAssertions := eff.role_assertions r a b hα
      simp only [forestInterp, mkForestInterp, eff, ha_root, hb_root, ↓reduceDIte]
      exact Or.inl ⟨trivial, trivial, hrab⟩
  · intro g hg
    rw [modelsGCI_iff]
    intro d hd
    have hlhs_cl : g.lhs ∈ O.closureM :=
      Ontology.mem_closureM_iff.mpr (Or.inl (O.lhs_mem_subconcepts_of_tbox hg))
    have hrhs_cl : g.rhs ∈ O.closureM :=
      Ontology.mem_closureM_iff.mpr (Or.inl (O.rhs_mem_subconcepts_of_tbox hg))
    have hlhs_mem : g.lhs ∈ (forestNodeAug hom hacc d).root :=
      (claim_soundness hnorm hom hacc hlhs_cl d).mpr hd
    have hval := elimResult_subset_valid (nodeAug_mem_elimResult eff t₀ d.2)
    have hrhs_mem : g.rhs ∈ (forestNodeAug hom hacc d).root :=
      hval.root_isType.gci_closed g hg hlhs_mem
    exact (claim_soundness hnorm hom hacc hrhs_cl d).mp hrhs_mem

end Papers.arxiv_2405_19096
