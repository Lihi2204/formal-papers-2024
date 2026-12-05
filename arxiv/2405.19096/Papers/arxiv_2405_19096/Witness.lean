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


public import Papers.arxiv_2405_19096.RatDomain

import Mathlib.Tactic.Linarith

/-!
# Unconditional Joint Non-Vacuity Witnesses and Case-1 Counterexamples

This module instantiates all four headline theorems (Theorems 1–4) and the singleton-predicate
corollary of `arXiv:2405.19096` unconditionally on the flagship homogeneous
$\textsc{ExpTime}$-$\omega$-admissible concrete domain $\mathfrak{Q} = (\mathbb{Q}, <, =, >)$
from `RatDomain.lean`, provides concrete consistent and inconsistent ontology witnesses over
$\mathfrak{Q}$, and proves three compiling Case-1 counterexamples under standard Lean axioms for
literal unguarded formulations in `main.tex`.

## Main results

* `witness_theorem1_consistency_exptime`, `witness_theorem2_cd_assertions`,
  `witness_theorem3_feature_assertions`, `witness_featToPred_polyTimeReducible`,
  `witness_theorem4_homogeneous`, `witness_corollary_singleton_exptime`: unconditional joint
  non-vacuity witnesses on $\mathfrak{Q}$ for Theorems 1–4 and the Corollary.
* `witness_rat_consistent_example`, `witness_rat_inconsistent_example`: concrete positive and
  negative ontology instances over $\mathfrak{Q}$.
* `counterexample_rat_not_hasAPLiteral`: $\mathfrak{Q}$ refutes literal unguarded `AP`
  (`main.tex:297, 323`) without the completeness precondition.
* `counterexample_literal_empty_abox_unsound`: Algorithm 1 without $\mathbb{T} \ne \emptyset$
  (`main.tex:503-507`) accepts an inconsistent empty-ABox normalized ontology over $\mathfrak{Q}$.
* `counterexample_literal_patching_unsound`: literal patching (`main.tex:450-453`) without
  feature-domain agreement accepts an inconsistent normalized ontology over $\mathfrak{Q}$.
-/

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Complexity Turing.MultiTapeTM

public section

namespace Papers.arxiv_2405_19096

/-! ### Unconditional Joint Non-Vacuity Witnesses for Theorems 1–4 and the Corollary -/

/-- Unconditional joint witness for **Theorem 1** (`theorem_consistency_exptime`) on $\mathfrak{Q}$.
-/
theorem witness_theorem1_consistency_exptime :
    PolyTimeComplete @EXP (encOntology ratVocab) (Consistent (L := ratLang) ℚ) :=
  theorem_consistency_exptime ratVocab ℚ ratDomain_isExpTimeOmegaAdmissible

/-- Unconditional joint witness for **Theorem 2** (`theorem_cd_assertions`) on $\mathfrak{Q}$. -/
theorem witness_theorem2_cd_assertions :
    PolyTimeComplete @EXP (encPredOntology ratVocab) (ConsistentPred (L := ratLang) ℚ) :=
  theorem_cd_assertions ratVocab ℚ ratDomain_isExpTimeOmegaAdmissible

/-- Unconditional joint witness for **Theorem 3** (`theorem_feature_assertions`) on $\mathfrak{Q}$.
-/
theorem witness_theorem3_feature_assertions :
    PolyTimeReducible (encSingOntology ratVocab encRat) (encFeatOntology ratVocab encRat)
      (ConsistentSing (L := ratLang) ℚ) (ConsistentFeat (L := ratLang) ℚ) :=
  theorem_feature_assertions ratVocab encRat ratDomain_isOmegaAdmissible

/-- Unconditional joint witness for `featToPredOntology_polyTimeReducible` on $\mathfrak{Q}$. -/
theorem witness_featToPred_polyTimeReducible :
    PolyTimeReducible (encFeatOntology ratVocab encRat) (encPredOntology ratVocab)
      (ConsistentFeat (L := ratLang) ℚ) (ConsistentPred (L := ratLang) ℚ) :=
  featToPredOntology_polyTimeReducible ratVocab encRat ratDomain_sig ratDomain_isPatchwork
    ratDomain_isUltrahomogeneous ratDomain_relMemP

/-- Unconditional joint witness for **Theorem 4** (`theorem_homogeneous`) on $\mathfrak{Q}$. -/
theorem witness_theorem4_homogeneous :
    PolyTimeComplete @EXP (encFeatOntology ratVocab encRat) (ConsistentFeat (L := ratLang) ℚ) :=
  theorem_homogeneous ratVocab encRat ratDomain_isExpTimeOmegaAdmissible
    ratDomain_isUltrahomogeneous ratDomain_relMemEXP

/-- Unconditional joint witness for the **Corollary** (`corollary_singleton_exptime`) on
$\mathfrak{Q}$. -/
theorem witness_corollary_singleton_exptime :
    PolyTimeComplete @EXP (encSingOntology ratVocab encRat) (ConsistentSing (L := ratLang) ℚ) :=
  corollary_singleton_exptime ratVocab encRat ratDomain_isExpTimeOmegaAdmissible
    ratDomain_isUltrahomogeneous ratDomain_relMemEXP

/-- Concrete positive witness: an ontology requiring $f_0 < f_1$ at individual $0$ is consistent
over $\mathfrak{Q}$. -/
theorem witness_rat_consistent_example :
    ({ abox := [.concept (.existsCD 2 (RatRel.lt : ratLang.Relations 2) ![.feat 0, .feat 1]) 0]
       tbox := [] } : Ontology ratLang) ∈ Consistent ℚ := by
  rw [mem_consistent_iff]
  let I : Interpretation ℚ :=
    { Dom := Unit
      nonemptyDom := ⟨()⟩
      interpInd := fun _ => ()
      interpConcept := fun _ => ∅
      interpRole := fun _ _ _ => False
      interpFeat := fun f _ => if f = 0 then some (0 : ℚ) else some (1 : ℚ) }
  refine ⟨I, fun α hα => ?_, fun _ hg => by simp at hg⟩
  simp only [List.mem_singleton] at hα
  subst hα
  rw [modelsABoxAssertion_concept]
  let ltRel : ratLang.Relations 2 := RatRel.lt
  refine (mem_evalConcept_existsCD (L := ratLang) I ltRel
    ![.feat 0, .feat 1] (I.interpInd 0)).mpr ?_
  refine ⟨![(0 : ℚ), (1 : ℚ)], fun i => ?_, by norm_num [Structure.RelMap, ltRel]⟩
  fin_cases i <;> simp [mem_evalPath_feat, I]

/-- Concrete negative witness: an ontology asserting a 3-cycle $f_0 < f_1 < f_2 < f_0$ at
individual $0$ is inconsistent over $\mathfrak{Q}$ (`main.tex:288`). -/
theorem witness_rat_inconsistent_example :
    ({ abox :=
         [.concept (.existsCD 2 (RatRel.lt : ratLang.Relations 2) ![.feat 0, .feat 1]) 0,
          .concept (.existsCD 2 (RatRel.lt : ratLang.Relations 2) ![.feat 1, .feat 2]) 0,
          .concept (.existsCD 2 (RatRel.lt : ratLang.Relations 2) ![.feat 2, .feat 0]) 0]
       tbox := [] } : Ontology ratLang) ∉ Consistent ℚ := by
  rw [mem_consistent_iff]
  rintro ⟨I, hABox, _⟩
  let ltRel : ratLang.Relations 2 := RatRel.lt
  have h01 := hABox (.concept (.existsCD 2 ltRel ![.feat 0, .feat 1]) 0) (by simp [ltRel])
  have h12 := hABox (.concept (.existsCD 2 ltRel ![.feat 1, .feat 2]) 0) (by simp [ltRel])
  have h20 := hABox (.concept (.existsCD 2 ltRel ![.feat 2, .feat 0]) 0) (by simp [ltRel])
  rw [modelsABoxAssertion_concept, mem_evalConcept_existsCD] at h01 h12 h20
  rcases h01 with ⟨c01, hc01, hr01⟩
  rcases h12 with ⟨c12, hc12, hr12⟩
  rcases h20 with ⟨c20, hc20, hr20⟩
  have hf0a := (mem_evalPath_feat I 0 (I.interpInd 0) (c01 0)).mp (hc01 0)
  have hf1a := (mem_evalPath_feat I 1 (I.interpInd 0) (c01 1)).mp (hc01 1)
  have hf1b := (mem_evalPath_feat I 1 (I.interpInd 0) (c12 0)).mp (hc12 0)
  have hf2a := (mem_evalPath_feat I 2 (I.interpInd 0) (c12 1)).mp (hc12 1)
  have hf2b := (mem_evalPath_feat I 2 (I.interpInd 0) (c20 0)).mp (hc20 0)
  have hf0b := (mem_evalPath_feat I 0 (I.interpInd 0) (c20 1)).mp (hc20 1)
  have e1 : c01 1 = c12 0 := Option.some.inj (hf1a.symm.trans hf1b)
  have e2 : c12 1 = c20 0 := Option.some.inj (hf2a.symm.trans hf2b)
  have e0 : c20 1 = c01 0 := Option.some.inj (hf0b.symm.trans hf0a)
  have l1 : c01 0 < c01 1 := hr01
  have l2 : c12 0 < c12 1 := hr12
  have l3 : c20 0 < c20 1 := hr20
  linarith

/-! ### Compiling Case-1 Counterexamples for Literal Unguarded Source Formulations -/

/-- **Case-1 Counterexample 1 (`main.tex:297, 323`)**: without the completeness precondition on
$\mathcal{C}_1, \mathcal{C}_2$ (used in `main.tex:886-905`), the literal amalgamation property
`HasAPLiteral` fails on $\mathfrak{Q} = (\mathbb{Q}, <, =, >)$ via
$\mathcal{C}_1 = \{v_0 < v_1, v_1 < v_2\}$ and $\mathcal{C}_2 = \{v_2 < v_3, v_3 < v_0\}$. -/
theorem counterexample_rat_not_hasAPLiteral : ¬ HasAPLiteral ratLang ℚ := by
  rw [hasAPLiteral_iff]
  intro hap
  let ltRel : ratLang.Relations 2 := RatRel.lt
  let cs₁ : ConstraintSystem ratLang ℕ := {⟨2, ltRel, ![0, 1]⟩, ⟨2, ltRel, ![1, 2]⟩}
  let cs₂ : ConstraintSystem ratLang ℕ := {⟨2, ltRel, ![2, 3]⟩, ⟨2, ltRel, ![3, 0]⟩}
  have hvars₁ : ∀ v, v ∈ cs₁.vars → v = 0 ∨ v = 1 ∨ v = 2 := by
    intro v hv
    rw [ConstraintSystem.mem_vars_iff] at hv
    rcases hv with ⟨c, rfl | rfl, i, rfl⟩ <;> fin_cases i <;> simp
  have hvars₂ : ∀ v, v ∈ cs₂.vars → v = 2 ∨ v = 3 ∨ v = 0 := by
    intro v hv
    rw [ConstraintSystem.mem_vars_iff] at hv
    rcases hv with ⟨c, rfl | rfl, i, rfl⟩ <;> fin_cases i <;> simp
  have hag : cs₁.AgreesOnShared cs₂ := by
    rw [ConstraintSystem.agreesOnShared_iff]
    intro k P args hargs
    match k, P with
    | 2, P =>
      have ha0 : args 0 = 0 ∨ args 0 = 2 := by
        have h1 := hvars₁ (args 0) (hargs 0).1
        have h2 := hvars₂ (args 0) (hargs 0).2
        omega
      have ha1 : args 1 = 0 ∨ args 1 = 2 := by
        have h1 := hvars₁ (args 1) (hargs 1).1
        have h2 := hvars₂ (args 1) (hargs 1).2
        omega
      constructor
      · intro hmem
        rcases hmem with hEq | hEq
        · have h1 : args 1 = 1 := by
            have hc := congrArg (fun c : Constraint ratLang ℕ => (List.ofFn c.args)[1]?) hEq
            simpa using hc
          omega
        · have h0 : args 0 = 1 := by
            have hc := congrArg (fun c : Constraint ratLang ℕ => (List.ofFn c.args)[0]?) hEq
            simpa using hc
          omega
      · intro hmem
        rcases hmem with hEq | hEq
        · have h1 : args 1 = 3 := by
            have hc := congrArg (fun c : Constraint ratLang ℕ => (List.ofFn c.args)[1]?) hEq
            simpa using hc
          omega
        · have h0 : args 0 = 3 := by
            have hc := congrArg (fun c : Constraint ratLang ℕ => (List.ofFn c.args)[0]?) hEq
            simpa using hc
          omega
  have hsat₁ : cs₁.Satisfiable ℚ := by
    rw [ConstraintSystem.satisfiable_iff]
    refine ⟨fun n => (n : ℚ), ConstraintSystem.isSolution_iff.mpr fun c hc => ?_⟩
    rcases hc with rfl | rfl <;> norm_num [Structure.RelMap, ltRel]
  have hsat₂ : cs₂.Satisfiable ℚ := by
    rw [ConstraintSystem.satisfiable_iff]
    refine ⟨fun n => if n = 0 then (4 : ℚ) else (n : ℚ),
      ConstraintSystem.isSolution_iff.mpr fun c hc => ?_⟩
    rcases hc with rfl | rfl <;> norm_num [Structure.RelMap, ltRel]
  have hunion := (hap cs₁ cs₂ hag).mp ⟨hsat₁, hsat₂⟩
  obtain ⟨h, hh⟩ := ConstraintSystem.satisfiable_iff.mp hunion
  rw [ConstraintSystem.isSolution_iff] at hh
  have l01 : h 0 < h 1 := hh ⟨2, ltRel, ![0, 1]⟩ (Or.inl (Or.inl rfl))
  have l12 : h 1 < h 2 := hh ⟨2, ltRel, ![1, 2]⟩ (Or.inl (Or.inr rfl))
  have l23 : h 2 < h 3 := hh ⟨2, ltRel, ![2, 3]⟩ (Or.inr (Or.inl rfl))
  have l30 : h 3 < h 0 := hh ⟨2, ltRel, ![3, 0]⟩ (Or.inr (Or.inr rfl))
  linarith

/-- **Case-1 Counterexample 2 (`alg:elimination`, `main.tex:503-507`)**: omitting the non-emptiness
guard $\mathbb{T} \ne \emptyset$ makes Algorithm 1 accept the inconsistent empty-ABox normalized
ontology $\mathcal{O} = (\emptyset, \{\top \sqsubseteq \neg \top\})$ over $\mathfrak{Q}$. -/
theorem counterexample_literal_empty_abox_unsound :
    ∃ O : Ontology ratLang, O.IsNormalized ∧ O ∉ Consistent ℚ ∧
      TypeElimAcceptsLiteral O ℚ (O.nO ratVocab) := by
  let O : Ontology ratLang := { abox := [], tbox := [⟨.top, .neg .top⟩] }
  refine ⟨O, ?_, ?_, ?_⟩
  · exact ⟨fun _ h => by simp [O] at h, fun g hg => by
      simp only [O, List.mem_singleton] at hg
      subst hg
      simp⟩
  · rw [mem_consistent_iff]
    rintro ⟨I, _, hTBox⟩
    have hsat := modelsGCI_iff.mp (hTBox ⟨.top, .neg .top⟩ (by simp [O]))
      (by simp [evalConcept_top] : I.nonemptyDom.some ∈ evalConcept I .top)
    simp [evalConcept_neg, evalConcept_top] at hsat
  · rw [typeElimAcceptsLiteral_iff]
    let n := O.nO ratVocab
    let dummyAug : AugmentedType ratLang n :=
      { root := ∅, succTypes := fun _ => ∅, succ := fun _ => ∅, cs := ∅ }
    let tA : ABoxType ratLang n :=
      { aug := fun _ => dummyAug, roleAssertions := ∅, cs := ∅ }
    have hnoInd : ∀ a, a ∉ O.aboxInds := fun a ha => by
      simp [O, Ontology.mem_aboxInds_iff, Ontology.mem_aboxIndsList_iff] at ha
    refine ⟨tA, ?_, fun a ha => False.elim (hnoInd a ha)⟩
    refine
      { aug_valid := fun a ha => False.elim (hnoInd a ha)
        roleAssertions_sig := fun _ _ _ h => by simp [tA] at h
        cs_complete := by
          rw [ConstraintSystem.isComplete_iff]
          intro k
          match k with
          | 0 => exact Or.inl ⟨Empty.elim⟩
          | k + 1 =>
            right
            intro args hargs
            have h0 := hargs 0
            rw [ConstraintSystem.mem_vars_iff] at h0
            rcases h0 with ⟨_, hmem, _⟩
            exact False.elim hmem
        cs_sat := by
          rw [ConstraintSystem.satisfiable_iff]
          exact ⟨fun _ => 0, ConstraintSystem.isSolution_iff.mpr fun _ h => False.elim h⟩
        concept_assertions := fun _ _ h => by simp [O] at h
        role_assertions := fun _ _ _ h => by simp [O] at h
        neg_existsRole := fun a ha => False.elim (hnoInd a ha)
        embed_local := fun a ha => False.elim (hnoInd a ha)
        neg_existsCD := fun a ha => False.elim (hnoInd a ha) }

/-- **Case-1 Counterexample 3 (`dfn:augmented-type`, `main.tex:450-453`)**: without the
feature-domain agreement condition $f^i \in V(\mathfrak{C}_{\mathfrak{t}}) \leftrightarrow
f^0 \in V(\mathfrak{C}_{\mathfrak{t}'})$ in patching, the literal patching algorithm accepts the
inconsistent normalized ontology
$\mathcal{O} = (\{(\exists r.\top \sqcap \neg \exists r f, r f. {=})(a)\}, \{\top \sqsubseteq
\exists f, f. {=}\})$ over $\mathfrak{Q}$, even with non-empty `elimResultLiteral` and a repaired
ABox type `IsABoxType`. -/
theorem counterexample_literal_patching_unsound :
    ∃ O : Ontology ratLang, O.IsNormalized ∧ O ∉ Consistent ℚ ∧
      (elimResultLiteral O ℚ (O.nO ratVocab)).Nonempty ∧
      ∃ tA : ABoxType ratLang (O.nO ratVocab),
        IsABoxType O ℚ (O.nO ratVocab) tA ∧
        ∀ a ∈ O.aboxInds, tA.aug a ∈ elimResultLiteral O ℚ (O.nO ratVocab) := by
  let eqRel : ratLang.Relations 2 := RatRel.eq
  let C_rf : Concept ratLang := .existsCD 2 eqRel ![.roleFeat 0 0, .roleFeat 0 0]
  let C_f : Concept ratLang := .existsCD 2 eqRel ![.feat 0, .feat 0]
  let C_ex : Concept ratLang := .existsRole 0 .top
  let O : Ontology ratLang :=
    { abox := [.concept (.and C_ex (.neg C_rf)) 0]
      tbox := [⟨.top, C_f⟩] }
  have hNorm : O.IsNormalized := by
    refine ⟨fun α hα => ?_, fun g hg => ?_⟩
    · simp only [O, List.mem_singleton] at hα
      subst hα
      simp [C_ex, C_rf]
    · simp only [O, List.mem_singleton] at hg
      subst hg
      simp [C_f]
  have hIncons : O ∉ Consistent ℚ := by
    rw [mem_consistent_iff]
    rintro ⟨I, hABox, hTBox⟩
    have ha := hABox (.concept (.and C_ex (.neg C_rf)) 0) (by simp [O])
    rw [modelsABoxAssertion_concept, evalConcept_and, Set.mem_inter_iff,
      mem_evalConcept_existsRole, evalConcept_neg, Set.mem_compl_iff] at ha
    obtain ⟨⟨e, hre, _⟩, hnotrf⟩ := ha
    have he := modelsGCI_iff.mp (hTBox ⟨.top, C_f⟩ (by simp [O]))
      (by simp [evalConcept_top] : e ∈ evalConcept I .top)
    rw [mem_evalConcept_existsCD] at he
    rcases he with ⟨cs, hcs, _⟩
    have hf0 : I.interpFeat 0 e = some (cs 0) :=
      (mem_evalPath_feat I 0 e (cs 0)).mp (hcs 0)
    apply hnotrf
    rw [mem_evalConcept_existsCD]
    refine ⟨fun _ => cs 0, fun i => ?_, rfl⟩
    fin_cases i <;> exact (mem_evalPath_roleFeat I 0 0 (I.interpInd 0) (cs 0)).mpr ⟨e, hre, hf0⟩
  let n := O.nO ratVocab
  have hCexM : C_ex ∈ O.closureM := by
    rw [Ontology.mem_closureM_iff]
    left
    rw [Ontology.mem_subconcepts_iff]
    exact Or.inl ⟨.and C_ex (.neg C_rf), 0, by simp [O], by simp [C_ex, C_rf]⟩
  have hCfM : C_f ∈ O.closureM :=
    Ontology.mem_closureM_iff.mpr
      (Or.inl (O.rhs_mem_subconcepts_of_tbox (g := ⟨.top, C_f⟩) (by simp [O])))
  have hnPos : 0 < n := by
    have hmem : C_ex ∈ O.exList ratVocab := (O.mem_exList_iff ratVocab).mpr hCexM
    have h1 : 0 < O.nEx ratVocab := by
      rw [Ontology.nEx_eq]
      exact List.length_pos_of_mem hmem
    rw [show n = O.nO ratVocab from rfl, Ontology.nO_eq]
    omega
  let i₀ : Fin n := ⟨0, hnPos⟩
  -- Build two concrete interpretations whose types at `false` and `()` realize the two types.
  let I_root : Interpretation ℚ :=
    { Dom := Bool
      nonemptyDom := ⟨false⟩
      interpInd := fun _ => false
      interpConcept := fun _ => ∅
      interpRole := fun r x y => r = 0 ∧ x = false ∧ y = true
      interpFeat := fun f x => if f = 0 ∧ x = false then some (0 : ℚ) else none }
  let I_succ : Interpretation ℚ :=
    { Dom := Unit
      nonemptyDom := ⟨()⟩
      interpInd := fun _ => ()
      interpConcept := fun _ => ∅
      interpRole := fun _ _ _ => False
      interpFeat := fun f _ => if f = 0 then some (0 : ℚ) else none }
  let rootType : Set (Concept ratLang) := {C ∈ O.closureM | false ∈ evalConcept I_root C}
  let succType : Set (Concept ratLang) := {C ∈ O.closureM | () ∈ evalConcept I_succ C}
  have hRootCf : false ∈ evalConcept I_root C_f := by
    rw [show C_f = .existsCD 2 eqRel ![.feat 0, .feat 0] from rfl, mem_evalConcept_existsCD]
    refine ⟨fun _ => (0 : ℚ), fun i => ?_, rfl⟩
    fin_cases i <;> simp [mem_evalPath_feat, I_root]
  have hSuccCf : () ∈ evalConcept I_succ C_f := by
    rw [show C_f = .existsCD 2 eqRel ![.feat 0, .feat 0] from rfl, mem_evalConcept_existsCD]
    refine ⟨fun _ => (0 : ℚ), fun i => ?_, rfl⟩
    fin_cases i <;> simp [mem_evalPath_feat, I_succ]
  have hRootNotCrf : false ∉ evalConcept I_root C_rf := by
    rw [show C_rf = .existsCD 2 eqRel ![.roleFeat 0 0, .roleFeat 0 0] from rfl,
      mem_evalConcept_existsCD]
    rintro ⟨cs, hcs, _⟩
    have h0 := hcs 0
    simp only [Matrix.cons_val_zero, mem_evalPath_roleFeat, I_root] at h0
    rcases h0 with ⟨e, ⟨_, _, rfl⟩, hfe⟩
    simp at hfe
  have hSuccNotCrf : () ∉ evalConcept I_succ C_rf := by
    rw [show C_rf = .existsCD 2 eqRel ![.roleFeat 0 0, .roleFeat 0 0] from rfl,
      mem_evalConcept_existsCD]
    rintro ⟨cs, hcs, _⟩
    have h0 := hcs 0
    simp only [Matrix.cons_val_zero, mem_evalPath_roleFeat, I_succ] at h0
    rcases h0 with ⟨_, hfalse, _⟩
    exact hfalse
  have hIsTypeRoot : IsType O rootType :=
    { subset_closure := fun _ h => h.1
      gci_closed := fun g hg _ => by
        simp only [O, List.mem_singleton] at hg
        subst hg
        exact ⟨hCfM, hRootCf⟩
      top_mem := fun htop => ⟨htop, by simp [evalConcept_top]⟩
      neg_iff := fun D hneg => by
        have hD := O.mem_closureM_of_neg hneg
        simp [rootType, hD, hneg, evalConcept_neg]
      and_iff := fun D₁ D₂ hand => by
        have h1 := O.mem_closureM_of_and_left hand
        have h2 := O.mem_closureM_of_and_right hand
        simp [rootType, h1, h2, hand, evalConcept_and] }
  have hIsTypeSucc : IsType O succType :=
    { subset_closure := fun _ h => h.1
      gci_closed := fun g hg _ => by
        simp only [O, List.mem_singleton] at hg
        subst hg
        exact ⟨hCfM, hSuccCf⟩
      top_mem := fun htop => ⟨htop, by simp [evalConcept_top]⟩
      neg_iff := fun D hneg => by
        have hD := O.mem_closureM_of_neg hneg
        simp [succType, hD, hneg, evalConcept_neg]
      and_iff := fun D₁ D₂ hand => by
        have h1 := O.mem_closureM_of_and_left hand
        have h2 := O.mem_closureM_of_and_right hand
        simp [succType, h1, h2, hand, evalConcept_and] }
  let cs0 : ConstraintSystem ratLang (LocalVar n) :=
    {⟨2, eqRel, ![(0, (0 : Fin (n + 1))), (0, (0 : Fin (n + 1)))]⟩}
  have hcs0_vars : ∀ v, v ∈ cs0.vars ↔ v = (0, (0 : Fin (n + 1))) := by
    intro v
    rw [ConstraintSystem.mem_vars_iff]
    constructor
    · rintro ⟨c, rfl, i, rfl⟩; fin_cases i <;> rfl
    · rintro rfl; exact ⟨_, rfl, 0, rfl⟩
  have hcs0_comp : cs0.IsComplete := by
    rw [ConstraintSystem.isComplete_iff]
    intro k
    match k with
    | 2 =>
      right
      intro args hargs
      have hargEq : args = ![(0, (0 : Fin (n + 1))), (0, (0 : Fin (n + 1)))] := by
        funext i
        have hi := (hcs0_vars (args i)).mp (hargs i)
        fin_cases i <;> simpa using hi
      subst hargEq
      refine ⟨eqRel, rfl, fun Q hQ => ?_⟩
      have hEq : (⟨2, Q, ![(0, (0 : Fin (n + 1))), (0, (0 : Fin (n + 1)))]⟩ :
          Constraint ratLang (LocalVar n)) =
          ⟨2, eqRel, ![(0, (0 : Fin (n + 1))), (0, (0 : Fin (n + 1)))]⟩ := hQ
      cases hEq
      rfl
    | 0 => exact Or.inl ⟨Empty.elim⟩
    | 1 => exact Or.inl ⟨Empty.elim⟩
    | k + 3 => exact Or.inl ⟨Empty.elim⟩
  have hcs0_sat : cs0.Satisfiable ℚ := by
    rw [ConstraintSystem.satisfiable_iff]
    refine ⟨fun _ => (0 : ℚ), ConstraintSystem.isSolution_iff.mpr fun c hc => ?_⟩
    rcases hc with rfl
    rfl
  let tRoot : AugmentedType ratLang n :=
    { root := rootType
      succTypes := fun _ => succType
      succ := fun r => if r = 0 then {i₀} else ∅
      cs := cs0 }
  let tSucc : AugmentedType ratLang n :=
    { root := succType
      succTypes := fun _ => succType
      succ := fun _ => ∅
      cs := cs0 }
  have hCD_only : ∀ (k : ℕ) (P : ratLang.Relations k) (ps : Fin k → FeaturePath),
      .existsCD k P ps ∈ O.closureM →
      (.existsCD k P ps = C_rf) ∨ (.existsCD k P ps = C_f) := by
    intro k P ps hmem
    rw [Ontology.mem_closureM_iff] at hmem
    rcases hmem with hsub | ⟨_, _, hEq⟩
    · rw [Ontology.mem_subconcepts_iff] at hsub
      rcases hsub with ⟨E, a, hα, h⟩ | ⟨g, hg, h | h⟩
      · simp only [O, List.mem_singleton, ABoxAssertion.concept.injEq] at hα
        obtain ⟨rfl, rfl⟩ := hα
        simp only [Concept.subconcepts_and, Concept.subconcepts_existsRole,
          Concept.subconcepts_top, Concept.subconcepts_neg, Concept.subconcepts_existsCD,
          List.mem_cons, List.mem_append, List.not_mem_nil, or_false, C_ex, C_rf, or_assoc] at h
        rcases h with h | h | h | h | h
        · cases h
        · cases h
        · cases h
        · cases h
        · exact Or.inl h
      · simp only [O, List.mem_singleton] at hg
        subst hg
        simp only [Concept.subconcepts_top, List.mem_singleton] at h
        cases h
      · simp only [O, List.mem_singleton] at hg
        subst hg
        simp only [C_f, Concept.subconcepts_existsCD, List.mem_singleton] at h
        exact Or.inr h
    · cases hEq
  have hEx_only : ∀ (r : ℕ) (C : Concept ratLang),
      .existsRole r C ∈ O.closureM → r = 0 ∧ C = .top := by
    intro r C hmem
    rw [Ontology.mem_closureM_iff] at hmem
    rcases hmem with hsub | ⟨_, _, hEq⟩
    · rw [Ontology.mem_subconcepts_iff] at hsub
      rcases hsub with ⟨E, a, hα, h⟩ | ⟨g, hg, h | h⟩
      · simp only [O, List.mem_singleton, ABoxAssertion.concept.injEq] at hα
        obtain ⟨rfl, rfl⟩ := hα
        simp only [Concept.subconcepts_and, Concept.subconcepts_existsRole,
          Concept.subconcepts_top, Concept.subconcepts_neg, Concept.subconcepts_existsCD,
          List.mem_cons, List.mem_append, List.not_mem_nil, or_false, C_ex, C_rf, or_assoc] at h
        rcases h with h | h | h | h | h
        · cases h
        · cases h; exact ⟨rfl, rfl⟩
        · cases h
        · cases h
        · cases h
      · simp only [O, List.mem_singleton] at hg
        subst hg
        simp only [Concept.subconcepts_top, List.mem_singleton] at h; cases h
      · simp only [O, List.mem_singleton] at hg
        subst hg
        simp only [C_f, Concept.subconcepts_existsCD, List.mem_singleton] at h; cases h
    · cases hEq
  have hZeroRole : 0 ∈ O.roles := O.role_mem_of_existsRole hCexM
  have hLocalCheck : ∀ (T : Set (Concept ratLang)) (succ : ℕ → Set (Fin n)),
      (∀ r, r ∉ O.roles → succ r = ∅) →
      (C_f ∈ T) → (C_rf ∉ T) →
      IsLocalSystem O n T cs0 succ := by
    intro T succ hroles hCf hNotCrf
    refine ⟨hcs0_comp, fun v hv => ?_, hroles, fun k P ps hmem => ?_⟩
    · rw [hcs0_vars] at hv
      subst hv
      simpa using O.feat_mem_of_existsCD hCfM 0
    · rcases hCD_only k P ps hmem with hEq | hEq
      · rw [hEq]
        simp only [hNotCrf, false_iff, not_exists, not_and]
        dsimp only [C_rf] at hEq
        cases hEq
        intro vs hcs hvs
        have h0 := (hcs0_vars (vs 0)).mp
          (ConstraintSystem.mem_vars_iff.mpr ⟨_, hcs, 0, rfl⟩)
        have hvs0 := hvs 0
        simp only [Matrix.cons_val_zero] at hvs0
        rcases hvs0 with ⟨j, _, hEq0⟩
        rw [h0] at hEq0
        have := congrArg Prod.snd hEq0
        exact Fin.succ_ne_zero j this.symm
      · rw [hEq]
        simp only [hCf, true_iff]
        dsimp only [C_f] at hEq
        cases hEq
        refine ⟨![(0, (0 : Fin (n + 1))), (0, (0 : Fin (n + 1)))], rfl, fun i => ?_⟩
        fin_cases i <;> rfl
  have hAugRoot : IsAugmentedType O n tRoot :=
    { root_isType := hIsTypeRoot
      succ_isType := fun _ => hIsTypeSucc
      localSystem := hLocalCheck rootType tRoot.succ
        (fun r hr => by
          have hr0 : r ≠ 0 := fun h => hr (h ▸ hZeroRole)
          simp [tRoot, hr0])
        ⟨hCfM, hRootCf⟩
        (fun h => hRootNotCrf h.2) }
  have hAugSucc : IsAugmentedType O n tSucc :=
    { root_isType := hIsTypeSucc
      succ_isType := fun _ => hIsTypeSucc
      localSystem := hLocalCheck succType tSucc.succ
        (fun _ _ => rfl)
        ⟨hCfM, hSuccCf⟩
        (fun h => hSuccNotCrf h.2) }
  have hLocRoot : IsLocallyRealizable O ℚ tRoot :=
    { cs_sat := hcs0_sat
      existsRole_iff := fun r C hmem => by
        obtain ⟨rfl, rfl⟩ := hEx_only r C hmem
        constructor
        · intro _
          refine ⟨i₀, by simp [tRoot], ?_⟩
          exact ⟨O.mem_closureM_of_existsRole hmem, by simp [evalConcept_top]⟩
        · intro _
          refine ⟨hmem, ?_⟩
          rw [mem_evalConcept_existsRole]
          exact ⟨true, ⟨rfl, rfl, rfl⟩, by simp [evalConcept_top]⟩ }
  have hLocSucc : IsLocallyRealizable O ℚ tSucc :=
    { cs_sat := hcs0_sat
      existsRole_iff := fun r C hmem => by
        obtain ⟨rfl, rfl⟩ := hEx_only r C hmem
        constructor
        · intro h
          rcases h with ⟨_, hsat⟩
          rw [mem_evalConcept_existsRole] at hsat
          rcases hsat with ⟨_, hfalse, _⟩
          exact False.elim hfalse
        · rintro ⟨_, hfalse, _⟩
          exact False.elim hfalse }
  have hPatchLit : PatchesLiteral ℚ tRoot tSucc i₀ := by
    rw [patchesLiteral_iff]
    refine ⟨rfl, ?_⟩
    rw [ConstraintSystem.satisfiable_iff]
    refine ⟨fun _ => (0 : ℚ), ConstraintSystem.isSolution_iff.mpr fun c hc => ?_⟩
    rw [mergeLocal_eq] at hc
    rcases hc with hL | hR
    · rw [ConstraintSystem.mem_mapVars_iff] at hL
      rcases hL with ⟨c₀, rfl, rfl⟩
      rfl
    · rw [ConstraintSystem.mem_mapVars_iff] at hR
      rcases hR with ⟨c₀, rfl, rfl⟩
      rfl
  let S : Set (AugmentedType ratLang n) := {tRoot, tSucc}
  have hSsub : S ⊆ elimResultLiteral O ℚ n := by
    apply subset_elimResultLiteral
    · rintro t (rfl | rfl)
      · exact hAugRoot
      · exact hAugSucc
    · rintro t (rfl | rfl)
      · refine ⟨hLocRoot, ?_⟩
        rw [setPatchesLiteral_iff]
        intro r _ i hi
        simp only [tRoot] at hi
        split_ifs at hi with hr
        · subst hr
          simp only [Set.mem_singleton_iff] at hi
          subst hi
          exact ⟨tSucc, Or.inr rfl, hPatchLit⟩
        · exact False.elim hi
      · refine ⟨hLocSucc, ?_⟩
        rw [setPatchesLiteral_iff]
        intro _ _ _ hi
        exact False.elim hi
  have hRootMem : tRoot ∈ elimResultLiteral O ℚ n := hSsub (Or.inl rfl)
  let csA : ConstraintSystem ratLang (ABoxVar n) :=
    {⟨2, eqRel, ![(0, 0, (0 : Fin (n + 1))), (0, 0, (0 : Fin (n + 1)))]⟩}
  let tA : ABoxType ratLang n :=
    { aug := fun _ => tRoot, roleAssertions := ∅, cs := csA }
  have hcsA_vars : ∀ v, v ∈ csA.vars ↔ v = (0, 0, (0 : Fin (n + 1))) := by
    intro v
    rw [ConstraintSystem.mem_vars_iff]
    constructor
    · rintro ⟨c, rfl, i, rfl⟩; fin_cases i <;> rfl
    · rintro rfl; exact ⟨_, rfl, 0, rfl⟩
  have hInd0 : ∀ a, a ∈ O.aboxInds ↔ a = 0 := fun a => by
    simp [O, Ontology.mem_aboxInds_iff, Ontology.mem_aboxIndsList_iff]
  have hIsABox : IsABoxType O ℚ n tA :=
    { aug_valid := fun _ _ => hAugRoot
      roleAssertions_sig := fun _ _ _ h => False.elim h
      cs_complete := by
        rw [ConstraintSystem.isComplete_iff]
        intro k
        match k with
        | 2 =>
          right
          intro args hargs
          have hargEq : args = ![(0, 0, (0 : Fin (n + 1))), (0, 0, (0 : Fin (n + 1)))] := by
            funext i
            have hi := (hcsA_vars (args i)).mp (hargs i)
            fin_cases i <;> simpa using hi
          subst hargEq
          refine ⟨eqRel, rfl, fun Q hQ => ?_⟩
          have hEq : (⟨2, Q, ![(0, 0, (0 : Fin (n + 1))), (0, 0, (0 : Fin (n + 1)))]⟩ :
              Constraint ratLang (ABoxVar n)) =
              ⟨2, eqRel, ![(0, 0, (0 : Fin (n + 1))), (0, 0, (0 : Fin (n + 1)))]⟩ := hQ
          cases hEq
          rfl
        | 0 => exact Or.inl ⟨Empty.elim⟩
        | 1 => exact Or.inl ⟨Empty.elim⟩
        | k + 3 => exact Or.inl ⟨Empty.elim⟩
      cs_sat := by
        rw [ConstraintSystem.satisfiable_iff]
        refine ⟨fun _ => (0 : ℚ), ConstraintSystem.isSolution_iff.mpr fun c hc => ?_⟩
        rcases hc with rfl
        rfl
      concept_assertions := fun C a hmem => by
        simp only [O, List.mem_singleton, ABoxAssertion.concept.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        refine ⟨Ontology.mem_closureM_iff.mpr
          (Or.inl (O.mem_subconcepts_of_abox (C := .and C_ex (.neg C_rf)) (a := 0)
            (by simp [O]))), ?_⟩
        rw [evalConcept_and, Set.mem_inter_iff, mem_evalConcept_existsRole, evalConcept_neg,
          Set.mem_compl_iff]
        exact ⟨⟨true, ⟨rfl, rfl, rfl⟩, by simp [evalConcept_top]⟩, hRootNotCrf⟩
      role_assertions := fun _ _ _ h => by simp [O] at h
      neg_existsRole := fun _ _ _ _ _ _ h => False.elim h
      embed_local := fun a ha k P vs hmem => by
        have ha0 := (hInd0 a).mp ha
        subst ha0
        have hEq : (⟨k, P, vs⟩ : Constraint ratLang (LocalVar n)) =
            ⟨2, eqRel, ![(0, (0 : Fin (n + 1))), (0, (0 : Fin (n + 1)))]⟩ := hmem
        cases hEq
        change (⟨2, eqRel, fun m => (0, (![(0, (0 : Fin (n + 1))),
          (0, (0 : Fin (n + 1)))] m).1, (![(0, (0 : Fin (n + 1))),
          (0, (0 : Fin (n + 1)))] m).2)⟩ : Constraint ratLang (ABoxVar n)) ∈ csA
        have hArgEq : (fun m : Fin 2 => (0, (![(0, (0 : Fin (n + 1))),
            (0, (0 : Fin (n + 1)))] m).1, (![(0, (0 : Fin (n + 1))),
            (0, (0 : Fin (n + 1)))] m).2)) =
            ![(0, 0, (0 : Fin (n + 1))), (0, 0, (0 : Fin (n + 1)))] := by
          funext m; fin_cases m <;> rfl
        rw [hArgEq]
        rfl
      neg_existsCD := fun a ha k P ps hneg vs hvs hmem => by
        have hmemCD := O.mem_closureM_of_neg hneg.1
        rcases hCD_only k P ps hmemCD with hEq | hEq
        · dsimp only [C_rf] at hEq
          cases hEq
          have h0 := (hcsA_vars (vs 0)).mp
            (ConstraintSystem.mem_vars_iff.mpr ⟨_, hmem, 0, rfl⟩)
          have hvs0 := hvs 0
          simp only [Matrix.cons_val_zero] at hvs0
          rcases hvs0 with ⟨_, hfalse, _⟩ | ⟨j, _, hEq0⟩
          · exact False.elim hfalse
          · rw [h0] at hEq0
            have := congrArg (fun x : ABoxVar n => x.2.2) hEq0
            exact Fin.succ_ne_zero j this.symm
        · rw [hEq] at hneg
          have hnot : false ∉ evalConcept I_root C_f := by
            simpa [evalConcept_neg] using hneg.2
          exact hnot hRootCf
      vars_inds := fun v hv => by
        rw [hcsA_vars] at hv
        subst hv
        exact (hInd0 0).mpr rfl
      vars_agree := fun a ha f j => by
        have ha0 := (hInd0 a).mp ha
        subst ha0
        rw [hcsA_vars, hcs0_vars]
        simp }
  exact ⟨O, hNorm, hIncons, ⟨tRoot, hRootMem⟩, tA, hIsABox, fun _ _ => hRootMem⟩

end Papers.arxiv_2405_19096
