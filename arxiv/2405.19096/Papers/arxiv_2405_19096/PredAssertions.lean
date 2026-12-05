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

public import Papers.arxiv_2405_19096.Hardness

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Concrete Domain Predicate Assertions (`thm:cd-assertions`)

This module formalizes **Theorem 2** (`thm:cd-assertions`, `main.tex:680-701`): for any
$\textsc{ExpTime}$-$\omega$-admissible concrete domain $\mathfrak{D}$, ontology consistency in
$\mathcal{ALC}(\mathfrak{D})$ with predicate assertions $P(f_1(a_1), \dots, f_k(a_k))$ is
`EXP`-complete.

Following `main.tex:684-700`, we simulate $\exists f.\top_{\mathfrak{D}}$ via a finite disjunction
over all $k_0$-ary predicates of $\mathfrak{D}$ (using `JEPD` and the non-empty positive-arity
signature), introduce a fresh individual $a^*$ and fresh roles $r_a$ with $r_a(a^*, a)$, and
replace each predicate assertion $P(f_1(a_1), \dots, f_k(a_k))$ by
$(\exists f_i.\top_{\mathfrak{D}})(a_i)$ and $(\forall r_{a_1}f_1, \dots, r_{a_k}f_k.P)(a^*)$.

## Main definitions

* `predsOfArity`: the finite list of $k$-ary predicates in a finite relational vocabulary `v`.
* `existsFeatTop`: $\exists f.\top_{\mathfrak{D}}$ simulated via `JEPD` over $k_0$-ary predicates.
* `predToOntology`: polynomial-time reduction eliminating predicate assertions (`main.tex:692-696`).

## Main results

* `mem_evalConcept_existsFeatTop`: semantic characterization of `existsFeatTop`.
* `predToOntology_equiv`: equi-consistency of `predToOntology v k₀ O` with `O`.
* `predOntology_polyTimeReducible`: polynomial-time reduction from `ConsistentPred D` to
  `Consistent D`.
* `theorem_cd_assertions`: **Theorem 2** (`thm:cd-assertions`, `main.tex:680-682`),
  `PolyTimeComplete @EXP (encPredOntology v) (ConsistentPred D)`.
-/

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Complexity Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

public section

namespace Papers.arxiv_2405_19096

/-! ### Finite Disjunction and $\exists f.\top_{\mathfrak{D}}$ Simulation -/

/-- Membership in the interpretation of `bigOr cs`. -/
theorem mem_evalConcept_bigOr {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (cs : List (Concept L)) (d : I.Dom) :
    d ∈ evalConcept I (bigOr cs) ↔ ∃ C ∈ cs, d ∈ evalConcept I C := by
  induction cs with
  | nil => simp [evalConcept_neg, evalConcept_top]
  | cons C rest ih =>
    cases rest with
    | nil => simp
    | cons C₂ rest' =>
      rw [bigOr_cons_cons, evalConcept_or, Set.mem_union, ih]
      simp

/-- The finite list of all $k$-ary predicates in vocabulary `v`. -/
def predsOfArity {L : Language.{0, 0}} (v : Vocabulary L) (k : ℕ) : List (L.Relations k) :=
  (List.finRange v.count).filterMap fun idx =>
    if h : (v.symbol idx).1 = k then some (h ▸ (v.symbol idx).2) else none

/-- Every $k$-ary relation of `L` appears in `predsOfArity v k`. -/
theorem mem_predsOfArity {L : Language.{0, 0}} (v : Vocabulary L) {k : ℕ} (P : L.Relations k) :
    P ∈ predsOfArity v k := by
  unfold predsOfArity
  rw [List.mem_filterMap]
  refine ⟨v.symbol.symm ⟨k, P⟩, List.mem_finRange _, ?_⟩
  have hs : v.symbol (v.symbol.symm ⟨k, P⟩) = ⟨k, P⟩ := v.symbol.apply_symm_apply _
  have hk : (v.symbol (v.symbol.symm ⟨k, P⟩)).1 = k := congrArg Sigma.fst hs
  simp only [hk, ↓reduceDIte, Option.some.injEq]
  have hdep : HEq (hk ▸ (v.symbol (v.symbol.symm ⟨k, P⟩)).2) P := by
    have h1 : HEq (hk ▸ (v.symbol (v.symbol.symm ⟨k, P⟩)).2)
        (v.symbol (v.symbol.symm ⟨k, P⟩)).2 := eqRec_heq hk _
    have h2 : HEq (v.symbol (v.symbol.symm ⟨k, P⟩)).2 P := by
      have : ∀ x : Σ n, L.Relations n, x = ⟨k, P⟩ → HEq x.2 P := by
        rintro _ rfl; exact HEq.rfl
      exact this _ hs
    exact h1.trans h2
  exact eq_of_heq hdep

/-- Simulation of $\exists f.\top_{\mathfrak{D}}$ as $\bigsqcup_{P \in \Sigma_{k_0}}
\exists f, \dots, f. P$ (`main.tex:684-690`). -/
def existsFeatTop {L : Language.{0, 0}} (v : Vocabulary L) (k₀ : ℕ) (f : ℕ) : Concept L :=
  bigOr ((predsOfArity v k₀).map fun P => Concept.existsCD k₀ P (fun _ => .feat f))

/-- Under `IsJEPD`, `existsFeatTop v k₀ f` describes exactly those domain elements at which
feature `f` is defined (`main.tex:686-690`). -/
theorem mem_evalConcept_existsFeatTop {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    [L.Structure D] {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hne : Nonempty (L.Relations k₀))
    (hjepd : IsJEPD L D) (I : Interpretation D) (f : ℕ) (d : I.Dom) :
    d ∈ evalConcept I (existsFeatTop v k₀ f) ↔ ∃ c : D, I.interpFeat f d = some c := by
  unfold existsFeatTop
  rw [mem_evalConcept_bigOr]
  constructor
  · rintro ⟨C, hC, hd⟩
    rw [List.mem_map] at hC
    rcases hC with ⟨P, _, rfl⟩
    rw [mem_evalConcept_existsCD] at hd
    rcases hd with ⟨cs, hcs, _⟩
    exact ⟨cs ⟨0, by omega⟩, (mem_evalPath_feat I f d _).mp (hcs ⟨0, by omega⟩)⟩
  · rintro ⟨c, hc⟩
    rcases isJEPD_iff.mp hjepd k₀ hk₀ with hemp | hex
    · exact False.elim (hemp.false hne.some)
    · obtain ⟨P, hP, _⟩ := hex (fun _ => c)
      refine ⟨Concept.existsCD k₀ P (fun _ => .feat f),
        List.mem_map.mpr ⟨P, mem_predsOfArity v P, rfl⟩, ?_⟩
      rw [mem_evalConcept_existsCD]
      exact ⟨fun _ => c, fun _ => (mem_evalPath_feat I f d c).mpr hc, hP⟩

/-- Computing `existsFeatTop v k₀ f` from `f` is polynomial-time. -/
theorem computableInPolyTime_existsFeatTop {L : Language.{0, 0}} (v : Vocabulary L) (k₀ : ℕ) :
    ComputableInPolyTime (existsFeatTop v k₀) encNat (encConcept v) := by
  have haux : ∀ ps : List (L.Relations k₀),
      ComputableInPolyTime
        (fun f : ℕ => bigOr (ps.map fun P => Concept.existsCD k₀ P (fun _ => .feat f)))
        encNat (encConcept v) := by
    intro ps
    induction ps with
    | nil =>
      exact (const (encIn := encNat) (encOut := encConcept v) (Concept.neg (L := L) .top)).of_enc_eq
        fun _ => by simp
    | cons P rest ih =>
      have hP : ComputableInPolyTime
          (fun f : ℕ => Concept.existsCD k₀ P (fun _ => .feat f)) encNat (encConcept v) := by
        refine computableInPolyTime_concept_existsCD_fixed v P ?_
        have hmap : ComputableInPolyTime
            (fun f : ℕ => (List.finRange k₀).map fun _ => FeaturePath.feat f)
            encNat (encList encFeaturePath) :=
          mapConst (List.finRange k₀) fun _ _ => computableInPolyTime_featurePath_feat
        exact hmap.of_enc_eq fun f => by
          have hl : List.ofFn (fun _ : Fin k₀ => FeaturePath.feat f) =
              (List.finRange k₀).map fun _ => FeaturePath.feat f := by
            apply List.ext_getElem
            · simp
            · intro i h1 h2; simp
          rw [hl]
      cases rest with
      | nil => exact hP.of_enc_eq fun f => by simp
      | cons P₂ rest' =>
        exact ((computableInPolyTime_concept_or v).comp (hP.prod ih)).of_enc_eq fun f => by simp
  exact haux (predsOfArity v k₀)

/-! ### Reduction from Predicate Assertions to $\mathcal{ALC}(\mathfrak{D})$ Consistency -/

/-- Polynomial-time reduction eliminating predicate assertions (`main.tex:692-696`). -/
def predToOntology {L : Language.{0, 0}} (v : Vocabulary L) (k₀ : ℕ)
    (O : PredOntology L) : Ontology L :=
  let inds := ontInds O.base ++ O.preds.flatMap fun p => List.ofFn p.inds
  let aStar := inds.sum + 1
  let rBase := (ontRoles v O.base).sum + 1
  let roleAsserts : List (ABoxAssertion L) :=
    inds.map fun a => ABoxAssertion.role (rBase + a) aStar a
  let predAsserts : List (ABoxAssertion L) :=
    O.preds.flatMap fun p =>
      ((List.ofFn p.feats).zip (List.ofFn p.inds)).map
        (fun q => ABoxAssertion.concept (existsFeatTop v k₀ q.1) q.2) ++
      [ABoxAssertion.concept
        (.forallCD p.arity p.pred (fun i => .roleFeat (rBase + p.inds i) (p.feats i))) aStar]
  { abox := O.base.abox ++ roleAsserts ++ predAsserts
    tbox := O.base.tbox }

private theorem evalConcept_eq_of_roles_lt {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (interpRole' : ℕ → I.Dom → I.Dom → Prop) (rBase : ℕ)
    (hR : ∀ r < rBase, ∀ d e, interpRole' r d e ↔ I.interpRole r d e)
    (C : Concept L) (hroles : ∀ r ∈ C.roles, r < rBase) (d : I.Dom) :
    d ∈ evalConcept { I with interpRole := interpRole' } C ↔ d ∈ evalConcept I C := by
  let I' : Interpretation D := { I with interpRole := interpRole' }
  induction C generalizing d with
  | top => simp [evalConcept_top]
  | atom A => simp [evalConcept_atom]
  | neg C ih =>
    simp only [Concept.roles_neg] at hroles
    simp only [evalConcept_neg, Set.mem_compl_iff]
    exact not_congr (ih hroles d)
  | and C₁ C₂ ih₁ ih₂ =>
    simp only [Concept.roles_and, List.mem_append] at hroles
    simp only [evalConcept_and, Set.mem_inter_iff]
    exact and_congr (ih₁ (fun r hr => hroles r (Or.inl hr)) d)
      (ih₂ (fun r hr => hroles r (Or.inr hr)) d)
  | or C₁ C₂ ih₁ ih₂ =>
    simp only [Concept.roles_or, List.mem_append] at hroles
    simp only [evalConcept_or, Set.mem_union]
    exact or_congr (ih₁ (fun r hr => hroles r (Or.inl hr)) d)
      (ih₂ (fun r hr => hroles r (Or.inr hr)) d)
  | existsRole r C ih =>
    simp only [Concept.roles_existsRole, List.mem_cons] at hroles
    simp only [mem_evalConcept_existsRole]
    exact exists_congr fun e => and_congr (hR r (hroles r (Or.inl rfl)) d e)
      (ih (fun r' hr' => hroles r' (Or.inr hr')) e)
  | forallRole r C ih =>
    simp only [Concept.roles_forallRole, List.mem_cons] at hroles
    simp only [mem_evalConcept_forallRole]
    exact forall_congr' fun e => imp_congr (hR r (hroles r (Or.inl rfl)) d e)
      (ih (fun r' hr' => hroles r' (Or.inr hr')) e)
  | existsCD k P ps =>
    have hpath : ∀ i c, c ∈ evalPath I' (ps i) d ↔ c ∈ evalPath I (ps i) d := by
      intro i c
      cases hp : ps i with
      | feat f => simp [mem_evalPath_feat, I']
      | roleFeat r f =>
        have hr : r < rBase := hroles r (by
          simp only [Concept.roles_existsCD, List.mem_flatMap]
          exact ⟨.roleFeat r f, by rw [← hp]; exact List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩)
        simp only [mem_evalPath_roleFeat]
        exact exists_congr fun e => and_congr (hR r hr d e) Iff.rfl
    simp only [mem_evalConcept_existsCD]
    exact exists_congr fun cs => and_congr (forall_congr' fun i => hpath i (cs i)) Iff.rfl
  | forallCD k P ps =>
    have hpath : ∀ i c, c ∈ evalPath I' (ps i) d ↔ c ∈ evalPath I (ps i) d := by
      intro i c
      cases hp : ps i with
      | feat f => simp [mem_evalPath_feat, I']
      | roleFeat r f =>
        have hr : r < rBase := hroles r (by
          simp only [Concept.roles_forallCD, List.mem_flatMap]
          exact ⟨.roleFeat r f, by rw [← hp]; exact List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩)
        simp only [mem_evalPath_roleFeat]
        exact exists_congr fun e => and_congr (hR r hr d e) Iff.rfl
    simp only [mem_evalConcept_forallCD]
    exact forall_congr' fun cs => imp_congr (forall_congr' fun i => hpath i (cs i)) Iff.rfl

private theorem list_le_sum_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · simp
    · have := ih hmem; simp; omega

/-- Equi-consistency of `predToOntology v k₀ O` and `O` (`main.tex:698-700`). -/
theorem predToOntology_equiv {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*} [L.Structure D]
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hne : Nonempty (L.Relations k₀)) (hjepd : IsJEPD L D)
    (O : PredOntology L) :
    O ∈ ConsistentPred D ↔ predToOntology v k₀ O ∈ Consistent D := by
  let inds := ontInds O.base ++ O.preds.flatMap fun p => List.ofFn p.inds
  let aStar := inds.sum + 1
  let rBase := (ontRoles v O.base).sum + 1
  rw [mem_consistentPred_iff, mem_consistent_iff]
  constructor
  · rintro ⟨I, hBase, hPreds⟩
    let interpRole' : ℕ → I.Dom → I.Dom → Prop := fun r x y =>
      if r < rBase then I.interpRole r x y
      else x = I.interpInd aStar ∧ y = I.interpInd (r - rBase)
    let I' : Interpretation D := { I with interpRole := interpRole' }
    have hRoleLt : ∀ r ∈ O.base.roles, r < rBase := by
      intro r hr
      have hmem : r ∈ ontRoles v O.base := (mem_ontRoles_iff v).mpr hr
      have hle := list_le_sum_of_mem hmem
      omega
    have hEvalEq : ∀ (C : Concept L), (∀ r ∈ C.roles, r < rBase) →
        ∀ d : I.Dom, d ∈ evalConcept I' C ↔ d ∈ evalConcept I C := by
      intro C hC d
      exact evalConcept_eq_of_roles_lt I interpRole' rBase
        (fun r hr x y => by simp [interpRole', hr]) C hC d
    refine ⟨I', ?_, ?_⟩
    · intro α hα
      simp only [predToOntology, List.mem_append] at hα
      rcases hα with (hα | hα) | hα
      · have hbaseA := hBase.abox_models α hα
        cases α with
        | concept C a =>
          rw [modelsABoxAssertion_concept] at hbaseA ⊢
          exact (hEvalEq C (fun r hr => hRoleLt r (Ontology.mem_roles_iff.mpr
            (Ontology.mem_rolesList_iff.mpr (Or.inl ⟨C, a, hα, hr⟩)))) _).mpr hbaseA
        | role r a b =>
          rw [modelsABoxAssertion_role] at hbaseA ⊢
          have hr : r < rBase := hRoleLt r (Ontology.mem_roles_iff.mpr
            (Ontology.mem_rolesList_iff.mpr (Or.inr (Or.inl ⟨a, b, hα⟩))))
          simpa [I', interpRole', hr] using hbaseA
      · rw [List.mem_map] at hα
        rcases hα with ⟨a, _, rfl⟩
        rw [modelsABoxAssertion_role]
        have hnotlt : ¬ ((ontRoles v O.base).sum + 1 + a < (ontRoles v O.base).sum + 1) := by omega
        dsimp only [I', interpRole', rBase, aStar, inds]
        simp only [hnotlt, ↓reduceIte, Nat.add_sub_cancel_left, and_self]
      · rw [List.mem_flatMap] at hα
        rcases hα with ⟨p, hp, hmem⟩
        obtain ⟨cs₀, hcs₀, hrel₀⟩ := modelsPredAssertion_iff.mp (hPreds p hp)
        rw [List.mem_append, List.mem_map, List.mem_singleton] at hmem
        rcases hmem with ⟨⟨f, a⟩, hzip, rfl⟩ | rfl
        · rw [modelsABoxAssertion_concept, mem_evalConcept_existsFeatTop v hk₀ hne hjepd]
          obtain ⟨i, hi1, hEq⟩ := List.mem_iff_getElem.mp hzip
          have hi : i < p.arity := by simpa using hi1
          simp only [List.getElem_zip, List.getElem_ofFn, Prod.mk.injEq] at hEq
          rw [← hEq.1, ← hEq.2]
          exact ⟨cs₀ ⟨i, hi⟩, hcs₀ ⟨i, hi⟩⟩
        · rw [modelsABoxAssertion_concept, mem_evalConcept_forallCD]
          intro cs hcs
          have hEq : cs = cs₀ := by
            funext i
            obtain ⟨e, hre, hfe⟩ := (mem_evalPath_roleFeat I' _ _ _ _).mp (hcs i)
            have hnotlt :
                ¬ ((ontRoles v O.base).sum + 1 + p.inds i < (ontRoles v O.base).sum + 1) := by
              omega
            dsimp only [I', interpRole', rBase, aStar, inds] at hre
            simp only [hnotlt, ↓reduceIte, Nat.add_sub_cancel_left] at hre
            rw [hre.2] at hfe
            have hfe' : I.interpFeat (p.feats i) (I.interpInd (p.inds i)) = some (cs i) := hfe
            rw [hcs₀ i] at hfe'
            exact Option.some.inj hfe'.symm
          rw [hEq]
          exact hrel₀
    · intro g hg
      rw [modelsGCI_iff]
      intro d hd
      have hgt := modelsGCI_iff.mp (hBase.tbox_models g hg)
      have hL := hEvalEq g.lhs (fun r hr => hRoleLt r (Ontology.mem_roles_iff.mpr
        (Ontology.mem_rolesList_iff.mpr (Or.inr (Or.inr ⟨g, hg, Or.inl hr⟩))))) d
      have hR := hEvalEq g.rhs (fun r hr => hRoleLt r (Ontology.mem_roles_iff.mpr
        (Ontology.mem_rolesList_iff.mpr (Or.inr (Or.inr ⟨g, hg, Or.inr hr⟩))))) d
      exact hR.mpr (hgt (hL.mp hd))
  · rintro ⟨I, hABox, hTBox⟩
    refine ⟨I, ⟨fun α hα => hABox α (by simp [predToOntology, hα]), hTBox⟩, ?_⟩
    intro p hp
    have hex : ∀ i : Fin p.arity,
        ∃ c : D, I.interpFeat (p.feats i) (I.interpInd (p.inds i)) = some c := by
      intro i
      have hzip : (p.feats i, p.inds i) ∈ (List.ofFn p.feats).zip (List.ofFn p.inds) := by
        rw [List.mem_iff_getElem]
        refine ⟨i.val, by simp, ?_⟩
        simp
      have hmem : ABoxAssertion.concept (existsFeatTop v k₀ (p.feats i)) (p.inds i) ∈
          (predToOntology v k₀ O).abox := by
        simp only [predToOntology, List.mem_append, List.mem_flatMap, List.mem_map]
        exact Or.inr ⟨p, hp, Or.inl ⟨(p.feats i, p.inds i), hzip, rfl⟩⟩
      have hsat := hABox _ hmem
      rw [modelsABoxAssertion_concept, mem_evalConcept_existsFeatTop v hk₀ hne hjepd] at hsat
      exact hsat
    choose cs hcs using hex
    refine modelsPredAssertion_iff.mpr ⟨cs, hcs, ?_⟩
    have hmemF : ABoxAssertion.concept
        (.forallCD p.arity p.pred (fun i => .roleFeat (rBase + p.inds i) (p.feats i))) aStar ∈
        (predToOntology v k₀ O).abox := by
      simp only [predToOntology, List.mem_append, List.mem_flatMap, List.mem_singleton]
      exact Or.inr ⟨p, hp, Or.inr rfl⟩
    have hsatF := hABox _ hmemF
    rw [modelsABoxAssertion_concept, mem_evalConcept_forallCD] at hsatF
    apply hsatF
    intro i
    rw [mem_evalPath_roleFeat]
    refine ⟨I.interpInd (p.inds i), ?_, hcs i⟩
    have hindMem : p.inds i ∈ inds := by
      simp only [inds, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨p, hp, List.mem_ofFn.mpr ⟨i, rfl⟩⟩
    have hmemR : ABoxAssertion.role (L := L) (rBase + p.inds i) aStar (p.inds i) ∈
        (predToOntology v k₀ O).abox := by
      simp only [predToOntology, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨p.inds i, List.mem_append.mp hindMem, rfl⟩)
    exact (modelsABoxAssertion_role I (rBase + p.inds i) aStar (p.inds i)).mp (hABox _ hmemR)

/-- Polynomial-time computability of `predToOntology`. -/
theorem computableInPolyTime_predToOntology {L : Language.{0, 0}} (v : Vocabulary L) (k₀ : ℕ) :
    ComputableInPolyTime (predToOntology v k₀) (encPredOntology v) (encOntology v) := by
  have hPair : ComputableInPolyTime (fun O : PredOntology L => (O.base, O.preds))
      (encPredOntology v) (encPair (encOntology v) (encList (encPredAssertion v))) :=
    id'.of_enc_eq fun O => by rw [encPredOntology_apply]
  have hBase : ComputableInPolyTime (fun O : PredOntology L => O.base)
      (encPredOntology v) (encOntology v) :=
    (fst (encOntology v) (encList (encPredAssertion v))).comp hPair
  have hPreds : ComputableInPolyTime (fun O : PredOntology L => O.preds)
      (encPredOntology v) (encList (encPredAssertion v)) :=
    (snd (encOntology v) (encList (encPredAssertion v))).comp hPair
  have hPredDecomp : ComputableInPolyTime
      (fun p : PredAssertion L =>
        (v.index ⟨p.arity, p.pred⟩, (List.ofFn p.feats, List.ofFn p.inds)))
      (encPredAssertion v) (encPair encNat (encPair (encList encNat) (encList encNat))) :=
    id'.of_enc_eq fun p => by rw [encPredAssertion_apply]
  have hPredIdx : ComputableInPolyTime (fun p : PredAssertion L => v.index ⟨p.arity, p.pred⟩)
      (encPredAssertion v) encNat :=
    (fst encNat (encPair (encList encNat) (encList encNat))).comp hPredDecomp
  have hPredFeats : ComputableInPolyTime (fun p : PredAssertion L => List.ofFn p.feats)
      (encPredAssertion v) (encList encNat) :=
    (fst (encList encNat) (encList encNat)).comp
      ((snd encNat (encPair (encList encNat) (encList encNat))).comp hPredDecomp)
  have hPredInds : ComputableInPolyTime (fun p : PredAssertion L => List.ofFn p.inds)
      (encPredAssertion v) (encList encNat) :=
    (snd (encList encNat) (encList encNat)).comp
      ((snd encNat (encPair (encList encNat) (encList encNat))).comp hPredDecomp)
  have hInds : ComputableInPolyTime
      (fun O : PredOntology L => ontInds O.base ++ O.preds.flatMap fun p => List.ofFn p.inds)
      (encPredOntology v) (encList encNat) :=
    (listAppend encNat).comp
      (((computableInPolyTime_ontInds v).comp hBase).prod
        ((flatten encNat).comp ((map hPredInds).comp hPreds)))
  have hAStar : ComputableInPolyTime
      (fun O : PredOntology L =>
        (ontInds O.base ++ O.preds.flatMap fun p => List.ofFn p.inds).sum + 1)
      (encPredOntology v) encNat :=
    binary_add' (binary_sum.comp hInds) (const 1)
  have hRBase : ComputableInPolyTime
      (fun O : PredOntology L => (ontRoles v O.base).sum + 1)
      (encPredOntology v) encNat :=
    binary_add' (binary_sum.comp ((computableInPolyTime_ontRoles v).comp hBase)) (const 1)
  have hRoleAsserts : ComputableInPolyTime
      (fun O : PredOntology L =>
        let inds := ontInds O.base ++ O.preds.flatMap fun p => List.ofFn p.inds
        let aStar := inds.sum + 1
        let rBase := (ontRoles v O.base).sum + 1
        inds.map fun a => ABoxAssertion.role (L := L) (rBase + a) aStar a)
      (encPredOntology v) (encList (encABoxAssertion v)) := by
    refine mapWithInput hInds ?_
    have hO := fst (encPredOntology v) encNat
    have ha := snd (encPredOntology v) encNat
    exact (computableInPolyTime_aboxRole_mk v).comp
      ((binary_add' (hRBase.comp hO) ha).prod ((hAStar.comp hO).prod ha))
  have hPredAsserts : ComputableInPolyTime
      (fun O : PredOntology L =>
        let inds := ontInds O.base ++ O.preds.flatMap fun p => List.ofFn p.inds
        let aStar := inds.sum + 1
        let rBase := (ontRoles v O.base).sum + 1
        O.preds.flatMap fun p =>
          ((List.ofFn p.feats).zip (List.ofFn p.inds)).map
            (fun q => ABoxAssertion.concept (existsFeatTop v k₀ q.1) q.2) ++
          [ABoxAssertion.concept
            (.forallCD p.arity p.pred (fun i => .roleFeat (rBase + p.inds i) (p.feats i))) aStar])
      (encPredOntology v) (encList (encABoxAssertion v)) := by
    refine flatMapWithInput hPreds ?_
    have hO := fst (encPredOntology v) (encPredAssertion v)
    have hp := snd (encPredOntology v) (encPredAssertion v)
    have hZip : ComputableInPolyTime
        (fun q : PredOntology L × PredAssertion L => (List.ofFn q.2.feats).zip (List.ofFn q.2.inds))
        (encPair (encPredOntology v) (encPredAssertion v)) (encList (encPair encNat encNat)) :=
      (zip encNat encNat).comp ((hPredFeats.comp hp).prod (hPredInds.comp hp))
    have hPart1 : ComputableInPolyTime
        (fun q : PredOntology L × PredAssertion L =>
          ((List.ofFn q.2.feats).zip (List.ofFn q.2.inds)).map fun fa =>
            ABoxAssertion.concept (existsFeatTop v k₀ fa.1) fa.2)
        (encPair (encPredOntology v) (encPredAssertion v)) (encList (encABoxAssertion v)) :=
      (map ((computableInPolyTime_aboxConcept_mk v).comp
        (((computableInPolyTime_existsFeatTop v k₀).comp (fst encNat encNat)).prod
          (snd encNat encNat)))).comp hZip
    have hPaths : ComputableInPolyTime
        (fun q : PredOntology L × PredAssertion L =>
          let rBase := (ontRoles v q.1.base).sum + 1
          List.ofFn fun i => FeaturePath.roleFeat (rBase + q.2.inds i) (q.2.feats i))
        (encPair (encPredOntology v) (encPredAssertion v)) (encList encFeaturePath) := by
      have hmap : ComputableInPolyTime
          (fun q : PredOntology L × PredAssertion L =>
            let rBase := (ontRoles v q.1.base).sum + 1
            ((List.ofFn q.2.feats).zip (List.ofFn q.2.inds)).map fun fa =>
              FeaturePath.roleFeat (rBase + fa.2) fa.1)
          (encPair (encPredOntology v) (encPredAssertion v)) (encList encFeaturePath) := by
        refine mapWithInput hZip ?_
        have hq := fst (encPair (encPredOntology v) (encPredAssertion v)) (encPair encNat encNat)
        have hfa := snd (encPair (encPredOntology v) (encPredAssertion v)) (encPair encNat encNat)
        exact computableInPolyTime_featurePath_roleFeat.comp
          ((binary_add' (hRBase.comp (hO.comp hq)) ((snd encNat encNat).comp hfa)).prod
            ((fst encNat encNat).comp hfa))
      exact hmap.of_enc_eq fun q => by
        congr 1
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp
    have hForallC : ComputableInPolyTime
        (fun q : PredOntology L × PredAssertion L =>
          let rBase := (ontRoles v q.1.base).sum + 1
          Concept.forallCD q.2.arity q.2.pred fun i => .roleFeat (rBase + q.2.inds i) (q.2.feats i))
        (encPair (encPredOntology v) (encPredAssertion v)) (encConcept v) := by
      have htok : ComputableInPolyTime
          (fun q : PredOntology L × PredAssertion L =>
            let rBase := (ontRoles v q.1.base).sum + 1
            [ConceptToken.forallCD (v.index ⟨q.2.arity, q.2.pred⟩)
              (List.ofFn fun i => FeaturePath.roleFeat (rBase + q.2.inds i) (q.2.feats i))])
          (encPair (encPredOntology v) (encPredAssertion v)) (encList encConceptToken) :=
        (ComputableInPolyTime.cons encConceptToken).comp
          ((computableInPolyTime_mkToken_forallCD.comp
            ((hPredIdx.comp hp).prod hPaths)).prod (const []))
      exact htok.of_enc_eq fun q => by rw [encConcept_apply]; simp
    have hPart2 : ComputableInPolyTime
        (fun q : PredOntology L × PredAssertion L =>
          let inds := ontInds q.1.base ++ q.1.preds.flatMap fun p => List.ofFn p.inds
          let aStar := inds.sum + 1
          let rBase := (ontRoles v q.1.base).sum + 1
          [ABoxAssertion.concept
            (.forallCD q.2.arity q.2.pred (fun i => .roleFeat (rBase + q.2.inds i) (q.2.feats i)))
            aStar])
        (encPair (encPredOntology v) (encPredAssertion v)) (encList (encABoxAssertion v)) :=
      (ComputableInPolyTime.cons (encABoxAssertion v)).comp
        (((computableInPolyTime_aboxConcept_mk v).comp (hForallC.prod (hAStar.comp hO))).prod
          (const []))
    exact (listAppend (encABoxAssertion v)).comp (hPart1.prod hPart2)
  have hBaseABox := (fst (encList (encABoxAssertion v)) (encList (encGCI v))).comp
    ((computableInPolyTime_ontologyToPair v).comp hBase)
  have hBaseTBox := (snd (encList (encABoxAssertion v)) (encList (encGCI v))).comp
    ((computableInPolyTime_ontologyToPair v).comp hBase)
  have hABoxAll := (listAppend (encABoxAssertion v)).comp
    (((listAppend (encABoxAssertion v)).comp (hBaseABox.prod hRoleAsserts)).prod hPredAsserts)
  exact (computableInPolyTime_ontology_mk v).comp (hABoxAll.prod hBaseTBox)

/-- Polynomial-time many-one reduction from `ConsistentPred D` to `Consistent D`
(`main.tex:684-700`). -/
theorem predOntology_polyTimeReducible {L : Language.{0, 0}} (v : Vocabulary L) (D : Type*)
    [L.Structure D] (hsig : IsConcreteDomainSig L D) (hjepd : IsJEPD L D) :
    PolyTimeReducible (encPredOntology v) (encOntology v) (ConsistentPred D) (Consistent D) := by
  obtain ⟨k₀, P₀⟩ := hsig.nonemptySig.some
  have hk₀ : 1 ≤ k₀ := by
    by_contra hlt
    have hk0 : k₀ = 0 := by omega
    subst hk0
    exact hsig.noNullary.false P₀
  exact ⟨predToOntology v k₀, computableInPolyTime_predToOntology v k₀,
    predToOntology_equiv v hk₀ ⟨P₀⟩ hjepd⟩

/-- **Theorem 2 (`thm:cd-assertions`, `main.tex:680-682`)**: for every
$\textsc{ExpTime}$-$\omega$-admissible concrete domain $\mathfrak{D}$, ontology consistency in
$\mathcal{ALC}(\mathfrak{D})$ with predicate assertions is `EXP`-complete. -/
theorem theorem_cd_assertions {L : Language.{0, 0}} (v : Vocabulary L) (D : Type*)
    [L.Structure D] (hdom : IsExpTimeOmegaAdmissible v D) :
    PolyTimeComplete @EXP (encPredOntology v) (ConsistentPred D) := by
  refine ⟨?_, ?_⟩
  · exact (predOntology_polyTimeReducible v D hdom.sig hdom.patchwork.jepd).mem_EXP
      (consistent_mem_EXP v D hdom)
  · intro α encA A hA
    have hred : PolyTimeReducible (encOntology v) (encPredOntology v)
        (Consistent D) (ConsistentPred D) := by
      refine ⟨fun O => ⟨O, []⟩,
        (computableInPolyTime_predOntology_mk v).comp (id'.prod (const [])),
        fun O => ?_⟩
      rw [mem_consistent_iff, mem_consistentPred_iff]
      constructor
      · rintro ⟨I, hI⟩; exact ⟨I, hI, by simp⟩
      · rintro ⟨I, hI, _⟩; exact ⟨I, hI⟩
    exact (consistent_polyTimeHard_EXP v D encA A hA).trans hred

end Papers.arxiv_2405_19096
