module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liang, Yì N. Wáng, "Epistemic
   Skills: Logical Dynamics of Knowing and Forgetting", arXiv:2410.22763,
   https://arxiv.org/abs/2410.22763, DOI: https://doi.org/10.4204/EPTCS.409.12. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22763.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

/-!
# Exemplary Model and Epistemic De Re / De Dicto Distinction

Formalizes Section 2.3 (the 5-world exemplary model `M` and its 14 logical truths,
`example.tex:326-437`) and Section 2.4 (Proposition `prop:de-re-de-dicto`, `example.tex:458-484`)
of Xiaolong Liang and Yì N. Wáng, *Epistemic Skills: Logical Dynamics of Knowing and Forgetting*
(`arXiv:2410.22763`, EPTCS 409, 2024).

## Main definitions

* `Papers.arxiv_2410_22763.ExampleWorld`, `ExampleAtom`, `ExampleAgent`, `ExampleSkill`,
  `exampleModel`: the 5-world model of Section 2.3 (`example.tex:327-357`).
* `Papers.arxiv_2410_22763.KnowingDeDicto`, `ExplicitKnowingDeRe`, `ImplicitKnowingDeRe`:
  the three epistemic modalities of Section 2.4 (`example.tex:444-453`).

## Main results

* `Papers.arxiv_2410_22763.exampleTruth_1` through `exampleTruth_14`: the 14 logical truths
  in `exampleModel` (`example.tex:409-437`).
* `Papers.arxiv_2410_22763.deDicto_iff_satisfies`,
  `Papers.arxiv_2410_22763.explicitDeRe_iff_satisfies`,
  `Papers.arxiv_2410_22763.implicitDeRe_iff_satisfies`: Proposition `prop:de-re-de-dicto`
  (`example.tex:458-464`).
* `Papers.arxiv_2410_22763.explicitDeRe_counterexample_eq`: counterexample showing that the
  side condition `c ≠ a` is required in clause 2 of Proposition `prop:de-re-de-dicto`.
-/

public section

namespace Papers.arxiv_2410_22763

/-! ### Section 2.3: Exemplary 5-World Model and 14 Logical Truths -/

/-- The 5 worlds `w₁, …, w₅` of the exemplary model (`example.tex:331`). -/
inductive ExampleWorld : Type
  | w1 | w2 | w3 | w4 | w5
  deriving DecidableEq, Repr, Inhabited

/-- The 4 atomic propositions `p₁, …, p₄` of the exemplary model (`example.tex:349-356`). -/
inductive ExampleAtom : Type
  | p1 | p2 | p3 | p4
  deriving DecidableEq, Repr, Inhabited

/-- The 3 agents `a, b, c` of the exemplary model (`example.tex:343-348`). -/
inductive ExampleAgent : Type
  | a | b | c
  deriving DecidableEq, Repr, Inhabited

/-- The 5 epistemic skills `s₁, …, s₅` of the exemplary model (`example.tex:327`). -/
inductive ExampleSkill : Type
  | s1 | s2 | s3 | s4 | s5
  deriving DecidableEq, Repr, Inhabited

/-- Edge skill sets of the exemplary model `exampleModel`. -/
@[expose]
def exampleEdgeAux : ExampleWorld → ExampleWorld → Set ExampleSkill
  | .w1, .w1 | .w2, .w2 | .w3, .w3 | .w4, .w4 | .w5, .w5 => {.s1, .s2, .s3, .s4}
  | .w1, .w2 | .w2, .w1 | .w3, .w5 | .w5, .w3 => {.s1, .s4}
  | .w1, .w3 | .w3, .w1 | .w2, .w5 | .w5, .w2 => {.s1, .s2, .s3}
  | .w1, .w4 | .w4, .w1 => ∅
  | .w1, .w5 | .w5, .w1 | .w2, .w3 | .w3, .w2 => {.s1}
  | .w2, .w4 | .w4, .w2 => {.s2, .s3}
  | .w3, .w4 | .w4, .w3 => {.s4}
  | .w4, .w5 | .w5, .w4 => {.s2, .s3, .s4}

/-- Initial capabilities of the exemplary model `exampleModel`. -/
@[expose]
def exampleCap : ExampleAgent → Set ExampleSkill
  | .a => {.s1, .s2, .s3}
  | .b => {.s2, .s3, .s4}
  | .c => {.s4}

/-- Valuation of the exemplary model `exampleModel`. -/
@[expose]
def exampleVal : ExampleWorld → Set ExampleAtom
  | .w1 => {.p1, .p2}
  | .w2 => {.p1, .p3}
  | .w3 => {.p1, .p2, .p4}
  | .w4 => {.p3, .p4}
  | .w5 => {.p1, .p3, .p4}

/-- The exemplary 5-world model `M` of Section 2.3 (`example.tex:327-357`). -/
@[expose]
def exampleModel : Model ExampleWorld ExampleAtom ExampleAgent ExampleSkill where
  nonempty := ⟨.w1⟩
  edge := exampleEdgeAux
  cap := exampleCap
  val := exampleVal
  positivity := by
    intro w u h
    have hs5 : ExampleSkill.s5 ∈ exampleEdgeAux w u := by rw [h]; trivial
    cases w <;> cases u <;> simp [exampleEdgeAux] at hs5
  symmetry := by
    intro w u
    cases w <;> cases u <;> rfl

private theorem exampleEdge_s123_iff (w u : ExampleWorld) :
    ({.s1, .s2, .s3} : Set ExampleSkill) ⊆ exampleModel.edge w u ↔
      (w = .w1 ∧ (u = .w1 ∨ u = .w3)) ∨
      (w = .w2 ∧ (u = .w2 ∨ u = .w5)) ∨
      (w = .w3 ∧ (u = .w1 ∨ u = .w3)) ∨
      (w = .w4 ∧ u = .w4) ∨
      (w = .w5 ∧ (u = .w2 ∨ u = .w5)) := by
  cases w <;> cases u <;>
    (first
      | (simp [exampleModel, exampleEdgeAux, Set.subset_def]; done)
      | exact iff_of_false
          (fun h => by
            have := h (show ExampleSkill.s1 ∈ _ by simp)
            simp [exampleModel, exampleEdgeAux] at this)
          (by simp))

private theorem exampleEdge_s234_iff (w u : ExampleWorld) :
    ({.s2, .s3, .s4} : Set ExampleSkill) ⊆ exampleModel.edge w u ↔
      (w = .w1 ∧ u = .w1) ∨
      (w = .w2 ∧ u = .w2) ∨
      (w = .w3 ∧ u = .w3) ∨
      (w = .w4 ∧ (u = .w4 ∨ u = .w5)) ∨
      (w = .w5 ∧ (u = .w4 ∨ u = .w5)) := by
  cases w <;> cases u <;>
    (first
      | (simp [exampleModel, exampleEdgeAux, Set.subset_def]; done)
      | exact iff_of_false
          (fun h => by
            have := h (show ExampleSkill.s2 ∈ _ by simp)
            simp [exampleModel, exampleEdgeAux] at this)
          (by simp))

private theorem exampleEdge_s4_iff (w u : ExampleWorld) :
    ({.s4} : Set ExampleSkill) ⊆ exampleModel.edge w u ↔
      (w = .w1 ∧ (u = .w1 ∨ u = .w2)) ∨
      (w = .w2 ∧ (u = .w1 ∨ u = .w2)) ∨
      (w = .w3 ∧ (u = .w3 ∨ u = .w4 ∨ u = .w5)) ∨
      (w = .w4 ∧ (u = .w3 ∨ u = .w4 ∨ u = .w5)) ∨
      (w = .w5 ∧ (u = .w3 ∨ u = .w4 ∨ u = .w5)) := by
  cases w <;> cases u <;>
    simp [exampleModel, exampleEdgeAux, Set.subset_def]

/-- Atomic formula `p₁` in the running example. -/
abbrev p1F : Formula ExampleAtom ExampleAgent ExampleSkill := .atom .p1

/-- Atomic formula `p₂` in the running example. -/
abbrev p2F : Formula ExampleAtom ExampleAgent ExampleSkill := .atom .p2

/-- Atomic formula `p₃` in the running example. -/
abbrev p3F : Formula ExampleAtom ExampleAgent ExampleSkill := .atom .p3

/-- Atomic formula `p₄` in the running example. -/
abbrev p4F : Formula ExampleAtom ExampleAgent ExampleSkill := .atom .p4

/-- Section 2.3, item 1 (`example.tex:410`): `M, w₂ ⊨ K_a p₃`. -/
theorem exampleTruth_1 : Satisfies exampleModel .w2 (.know .a p3F) := by
  intro u hu
  have h := (exampleEdge_s123_iff .w2 u).1 hu
  rcases h with ⟨h, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
    simp_all [exampleModel, exampleVal, satisfies_atom]

/-- Section 2.3, item 2 (`example.tex:412`): `M, w₄ ⊨ ¬K_b p₁ ∧ ¬K_b ¬p₁`. -/
theorem exampleTruth_2 :
    Satisfies exampleModel .w4
      ((Formula.know .b p1F).neg.and (Formula.know .b p1F.neg).neg) := by
  rw [satisfies_and]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h4 : ExampleAtom.p1 ∈ exampleVal .w4 :=
    h .w4 (by simp [exampleModel, exampleEdgeAux, exampleCap])
    simp [exampleVal] at h4
  · have h5 : ExampleAtom.p1 ∉ exampleVal .w5 := h .w5 (by
      simp [exampleModel, exampleEdgeAux, exampleCap])
    simp [exampleVal] at h5

/-- Section 2.3, item 3 (`example.tex:414`): `M, w₃ ⊨ K_c (K_a p₃ ∨ K_a ¬p₃)`. -/
theorem exampleTruth_3 :
    Satisfies exampleModel .w3
      (.know .c ((Formula.know .a p3F).or (Formula.know .a p3F.neg))) := by
  intro u hu
  rw [satisfies_or]
  have h := (exampleEdge_s4_iff .w3 u).1 hu
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl | rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · simp at h
  · simp at h
  · right
    intro v hv
    have hv' := (exampleEdge_s123_iff .w3 v).1 hv
    rcases hv' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      simp_all [exampleModel, exampleVal, satisfies_neg, satisfies_atom]
  · left
    intro v hv
    have hv' := (exampleEdge_s123_iff .w4 v).1 hv
    rcases hv' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ <;>
      simp_all [exampleModel, exampleVal, satisfies_atom]
  · left
    intro v hv
    have hv' := (exampleEdge_s123_iff .w5 v).1 hv
    rcases hv' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl | rfl⟩ <;>
      simp_all [exampleModel, exampleVal, satisfies_atom]
  · simp at h
  · simp at h

/-- Section 2.3, item 4 (`example.tex:416`): `M, w₄ ⊨ E_{a,b} (p₃ ∧ p₄)`. -/
theorem exampleTruth_4 :
    Satisfies exampleModel .w4 (.everybody {.a, .b} (by simp) (p3F.and p4F)) := by
  intro ag hag u hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hag
  rcases hag with rfl | rfl
  · have h := (exampleEdge_s123_iff .w4 u).1 hu
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ <;>
      simp_all [exampleModel, exampleVal, satisfies_atom]
  · have h := (exampleEdge_s234_iff .w4 u).1 hu
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h, _⟩ <;>
      simp_all [exampleModel, exampleVal, satisfies_atom]

/-- Section 2.3, item 5 (`example.tex:418`):
`M, w₅ ⊨ (¬C_{a,c} p₁ ∧ ¬C_{a,c} ¬p₁) ∧ (¬C_{a,c} p₂ ∧ ¬C_{a,c} ¬p₂)`. -/
theorem exampleTruth_5 :
    Satisfies exampleModel .w5
      (((Formula.common {.a, .c} (by simp) p1F).neg.and
        (Formula.common {.a, .c} (by simp) p1F.neg).neg).and
       ((Formula.common {.a, .c} (by simp) p2F).neg.and
        (Formula.common {.a, .c} (by simp) p2F.neg).neg)) := by
  have h54 : ∃ ag ∈ ({.a, .c} : Finset ExampleAgent),
      exampleModel.cap ag ⊆ exampleModel.edge .w5 .w4 :=
    ⟨.c, by simp, by simp [exampleModel, exampleEdgeAux, exampleCap]⟩
  have h55 : ∃ ag ∈ ({.a, .c} : Finset ExampleAgent),
      exampleModel.cap ag ⊆ exampleModel.edge .w5 .w5 :=
    ⟨.c, by simp, by simp [exampleModel, exampleEdgeAux, exampleCap]⟩
  have h53 : ∃ ag ∈ ({.a, .c} : Finset ExampleAgent),
      exampleModel.cap ag ⊆ exampleModel.edge .w5 .w3 :=
    ⟨.c, by simp, by simp [exampleModel, exampleEdgeAux, exampleCap]⟩
  simp only [satisfies_and, satisfies_neg, satisfies_common, satisfies_atom]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := h .w4 (.single h54); simp [exampleModel, exampleVal] at this
  · have := h .w5 (.single h55); simp [exampleModel, exampleVal] at this
  · have := h .w5 (.single h55); simp [exampleModel, exampleVal] at this
  · have := h .w3 (.single h53); simp [exampleModel, exampleVal] at this

/-- Section 2.3, item 6 (`example.tex:420`): `M, w₄ ⊨ D_{a,b} (¬p₁ ∧ p₄)`. -/
theorem exampleTruth_6 :
    Satisfies exampleModel .w4 (.distrib {.a, .b} (by simp) (p1F.neg.and p4F)) := by
  intro u hu
  have hsub : ({.s1, .s2, .s3, .s4} : Set ExampleSkill) ⊆ exampleModel.edge .w4 u := by
    intro s hs
    apply hu
    simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton]
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨.a, Or.inl rfl, by simp [exampleModel, exampleCap]⟩
    · exact ⟨.a, Or.inl rfl, by simp [exampleModel, exampleCap]⟩
    · exact ⟨.a, Or.inl rfl, by simp [exampleModel, exampleCap]⟩
    · exact ⟨.b, Or.inr rfl, by simp [exampleModel, exampleCap]⟩
  cases u
  · exfalso; have := hsub (show ExampleSkill.s1 ∈ ({.s1, .s2, .s3, .s4} : Set ExampleSkill) by simp)
    simp [exampleModel, exampleEdgeAux] at this
  · exfalso; have := hsub (show ExampleSkill.s1 ∈ ({.s1, .s2, .s3, .s4} : Set ExampleSkill) by simp)
    simp [exampleModel, exampleEdgeAux] at this
  · exfalso; have := hsub (show ExampleSkill.s1 ∈ ({.s1, .s2, .s3, .s4} : Set ExampleSkill) by simp)
    simp [exampleModel, exampleEdgeAux] at this
  · rw [satisfies_and]; simp [exampleModel, exampleVal, satisfies_neg, satisfies_atom]
  · exfalso; have := hsub (show ExampleSkill.s1 ∈ ({.s1, .s2, .s3, .s4} : Set ExampleSkill) by simp)
    simp [exampleModel, exampleEdgeAux] at this

/-- Section 2.3, item 7 (`example.tex:422`): `M, w₄ ⊨ ¬F_{a,b} ¬p₁ ∧ ¬F_{a,b} p₄`. -/
theorem exampleTruth_7 :
    Satisfies exampleModel .w4
      ((Formula.field {.a, .b} (by simp) p1F.neg).neg.and
       (Formula.field {.a, .b} (by simp) p4F).neg) := by
  have h42 : (⋂ ag ∈ ({.a, .b} : Finset ExampleAgent), exampleModel.cap ag) ⊆
      exampleModel.edge .w4 .w2 := by
    intro s hs
    simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton] at hs
    have ha := hs .a (Or.inl rfl)
    have hb := hs .b (Or.inr rfl)
    cases s <;> simp_all [exampleModel, exampleCap, exampleEdgeAux]
  simp only [satisfies_and, satisfies_neg, satisfies_field, satisfies_atom]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact h .w2 h42 (by simp [exampleModel, exampleVal])
  · have := h .w2 h42; simp [exampleModel, exampleVal] at this

/-- Section 2.3, item 8 (`example.tex:424`): `M, w₅ ⊨ ¬K_a p₄ ∧ (+_{s₄})_a K_a p₄`. -/
theorem exampleTruth_8 :
    Satisfies exampleModel .w5
      ((Formula.know .a p4F).neg.and
       (.upskill {.s4} (by simp) .a (.know .a p4F))) := by
  rw [satisfies_and]
  refine ⟨fun h => ?_, fun u hu => ?_⟩
  · have := h .w2 (by simp [exampleModel, exampleCap, exampleEdgeAux])
    simp [exampleModel, exampleVal, satisfies_atom] at this
  · have hsub : ({.s1, .s2, .s3, .s4} : Set ExampleSkill) ⊆ exampleModel.edge .w5 u := by
      intro s hs
      apply hu
      simp only [Model.updateAdd_eq, capAdd_apply, ↓reduceIte, Set.mem_union, Finset.mem_coe,
        Finset.mem_singleton]
      rcases hs with rfl | rfl | rfl | rfl <;> simp [exampleModel, exampleCap]
    cases u <;> simp [exampleModel, exampleEdgeAux, Set.subset_def] at hsub
    simp [exampleModel, exampleVal, satisfies_atom]

/-- Section 2.3, item 9 (`example.tex:426`): `M, w₂ ⊨ K_a p₃ ∧ (-_{s₂, s₃})_a ¬K_a p₃`. -/
theorem exampleTruth_9 :
    Satisfies exampleModel .w2
      ((Formula.know .a p3F).and
       (.downskill {.s2, .s3} (by simp) .a (Formula.know .a p3F).neg)) := by
  rw [satisfies_and]
  refine ⟨exampleTruth_1, fun h => ?_⟩
  have := h .w1 (by
    intro s hs
    simp only [Model.updateSub_eq, capSub_apply, ↓reduceIte, Set.mem_sdiff, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton] at hs
    cases s <;> simp_all [exampleModel, exampleCap, exampleEdgeAux])
  simp [exampleModel, exampleVal, satisfies_atom] at this

/-- Section 2.3, item 10 (`example.tex:428`): `M, w₁ ⊨ E_{a,b} (¬K_c p₂ ∧ (=_{s₂})_c K_c p₂)`. -/
theorem exampleTruth_10 :
    Satisfies exampleModel .w1
      (.everybody {.a, .b} (by simp)
        ((Formula.know .c p2F).neg.and (.reskill {.s2} (by simp) .c (.know .c p2F)))) := by
  intro ag hag u hu
  rw [satisfies_and]
  have hu13 : u = .w1 ∨ u = .w3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hag
    rcases hag with rfl | rfl
    · have h := (exampleEdge_s123_iff .w1 u).1 hu
      rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all
    · have h := (exampleEdge_s234_iff .w1 u).1 hu
      rcases h with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all
  rcases hu13 with rfl | rfl
  · refine ⟨fun h => ?_, fun v hv => ?_⟩
    · have := h .w2 (by simp [exampleModel, exampleCap, exampleEdgeAux])
      simp [exampleModel, exampleVal, satisfies_atom] at this
    · have hs2 : ExampleSkill.s2 ∈ exampleModel.edge .w1 v :=
        hv (by simp [Model.updateAssign_eq, capAssign_apply])
      cases v <;> simp [exampleModel, exampleEdgeAux] at hs2 <;>
        simp [exampleModel, exampleVal, satisfies_atom]
  · refine ⟨fun h => ?_, fun v hv => ?_⟩
    · have := h .w4 (by simp [exampleModel, exampleCap, exampleEdgeAux])
      simp [exampleModel, exampleVal, satisfies_atom] at this
    · have hs2 : ExampleSkill.s2 ∈ exampleModel.edge .w3 v :=
        hv (by simp [Model.updateAssign_eq, capAssign_apply])
      cases v <;> simp [exampleModel, exampleEdgeAux] at hs2 <;>
        simp [exampleModel, exampleVal, satisfies_atom]

/-- Section 2.3, item 11 (`example.tex:430`):
`M, w₁ ⊨ (≡_c)_b ⋀_{p ∈ {p₁,…,p₄}} (F_{b,c} p ↔ K_b p)`. -/
theorem exampleTruth_11 :
    Satisfies exampleModel .w1
      (.learn .c .b
        (Formula.conj .p1 ([p1F, p2F, p3F, p4F].map fun p =>
          (Formula.field {.b, .c} (by simp) p).iff (.know .b p)))) := by
  change Satisfies (exampleModel.updateLearn .b .c) .w1 _
  rw [satisfies_conj_iff]
  intro φ hφ
  simp only [List.mem_map] at hφ
  obtain ⟨p, -, rfl⟩ := hφ
  rw [satisfies_iff]
  have hcap_eq : (⋂ ag ∈ ({.b, .c} : Finset ExampleAgent),
    (exampleModel.updateLearn .b .c).cap ag) =
      (exampleModel.updateLearn .b .c).cap .b := by
    ext s
    simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton, Model.updateLearn_eq,
      capLearn_apply, ↓reduceIte]
    constructor
    · intro h; exact h .b (Or.inl rfl)
    · rintro h ag (rfl | rfl) <;> simpa using h
  simp only [satisfies_field, satisfies_know, hcap_eq]

/-- Section 2.3, item 12 (`example.tex:432`): `M, w₅ ⊨ ◇+_a K_a p₄`. -/
theorem exampleTruth_12 :
    Satisfies exampleModel .w5 (Formula.diamondplus .a (.know .a p4F)) := by
  rw [satisfies_diamondplus]
  refine ⟨{.s4}, by simp, ?_⟩
  exact ((satisfies_and exampleModel .w5 _ _).1 exampleTruth_8).2

/-- Section 2.3, item 13 (`example.tex:434`):
`M, w₃ ⊨ ◇-_b ⋀_{p ∈ {p₁,…,p₄}} (¬C_{a,b} p ∧ ¬C_{a,b} ¬p)`. -/
theorem exampleTruth_13 :
    Satisfies exampleModel .w3
      (Formula.diamondminus .b
        (Formula.conj .p1 ([p1F, p2F, p3F, p4F].map fun p =>
          (Formula.common {.a, .b} (by simp) p).neg.and
          (Formula.common {.a, .b} (by simp) p.neg).neg))) := by
  rw [satisfies_diamondminus]
  refine ⟨{.s2, .s3, .s4}, by simp, ?_⟩
  rw [satisfies_conj_iff]
  let M' := exampleModel.updateSub .b (({.s2, .s3, .s4} : Finset ExampleSkill) : Set ExampleSkill)
  have hcap_b : M'.cap .b = ∅ := by
    ext s
    simp only [M', Model.updateSub_eq, capSub_apply, ↓reduceIte, Set.mem_sdiff,
      Set.mem_empty_iff_false,
      iff_false, not_and, not_not, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    intro hs
    cases s <;> simp_all [exampleModel, exampleCap]
  have hall : ∀ u : ExampleWorld,
      Relation.TransGen (fun x y => ∃ ag ∈ ({.a, .b} : Finset ExampleAgent),
        M'.cap ag ⊆ M'.edge x y) .w3 u := fun u =>
    .single ⟨.b, by simp, by rw [hcap_b]; exact Set.empty_subset _⟩
  intro φ hφ
  simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with ⟨_, rfl | rfl | rfl | rfl, rfl⟩
  · simp only [satisfies_and, satisfies_neg, satisfies_common, satisfies_atom]
    exact ⟨fun h => by have := h .w4 (hall .w4); simp [exampleModel, exampleVal] at this,
      fun h => by have := h .w3 (hall .w3); simp [exampleModel, exampleVal] at this⟩
  · simp only [satisfies_and, satisfies_neg, satisfies_common, satisfies_atom]
    exact ⟨fun h => by have := h .w2 (hall .w2); simp [exampleModel, exampleVal] at this,
      fun h => by have := h .w1 (hall .w1); simp [exampleModel, exampleVal] at this⟩
  · simp only [satisfies_and, satisfies_neg, satisfies_common, satisfies_atom]
    exact ⟨fun h => by have := h .w1 (hall .w1); simp [exampleModel, exampleVal] at this,
      fun h => by have := h .w2 (hall .w2); simp [exampleModel, exampleVal] at this⟩
  · simp only [satisfies_and, satisfies_neg, satisfies_common, satisfies_atom]
    exact ⟨fun h => by have := h .w1 (hall .w1); simp [exampleModel, exampleVal] at this,
      fun h => by have := h .w3 (hall .w3); simp [exampleModel, exampleVal] at this⟩

/-- Section 2.3, item 14 (`example.tex:436`):
`M, w₂ ⊨ K_c p₁ ∧ ¬K_c p₃ ∧ ◇_c (¬K_c p₁ ∧ K_c p₃)`. -/
theorem exampleTruth_14 :
    Satisfies exampleModel .w2
      ((Formula.know .c p1F).and
        ((Formula.know .c p3F).neg.and
          (Formula.diamond .c ((Formula.know .c p1F).neg.and (.know .c p3F))))) := by
  simp only [satisfies_and, satisfies_diamond]
  refine ⟨?_, fun h => ?_, {.s2}, by simp, fun h => ?_, fun u hu => ?_⟩
  · intro u hu
    have h := (exampleEdge_s4_iff .w2 u).1 hu
    rcases h with ⟨h, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      simp_all [exampleModel, exampleVal, satisfies_atom]
  · have := h .w1 (by simp [exampleModel, exampleCap, exampleEdgeAux])
    simp [exampleModel, exampleVal, satisfies_atom] at this
  · have := h .w4 (by simp [Model.updateAssign_eq, capAssign_apply, exampleModel, exampleEdgeAux])
    simp [exampleModel, exampleVal, satisfies_atom] at this
  · have hs2 : ExampleSkill.s2 ∈ exampleModel.edge .w2 u :=
      hu (by simp [Model.updateAssign_eq, capAssign_apply])
    cases u <;> simp [exampleModel, exampleEdgeAux] at hs2 <;>
      simp [exampleModel, exampleVal, satisfies_atom]

/-! ### Section 2.4: Epistemic De Re and De Dicto (Proposition `prop:de-re-de-dicto`) -/

section DeReDeDicto

variable {World Atom Agent Skill : Type*} [DecidableEq Agent]

/-- **Knowing de dicto** (`example.tex:445-446`):
`∀ u, C(a) ⊆ E(w, u) → ∃ S (finite nonempty), (W, E, C^{a+S}, β), u ⊨ φ`. -/
@[expose]
def KnowingDeDicto (M : Model World Atom Agent Skill) (w : World) (a : Agent)
    (φ : Formula Atom Agent Skill) : Prop :=
  ∀ u, M.cap a ⊆ M.edge w u →
    ∃ S : Finset Skill, S.Nonempty ∧ Satisfies (M.updateAdd a (S : Set Skill)) u φ

/-- **Explicitly knowing de re** (`example.tex:448-449`):
`∃ S (finite nonempty), ∀ u, C(a) ⊆ E(w, u) → (W, E, C^{a+S}, β), u ⊨ φ`. -/
@[expose]
def ExplicitKnowingDeRe (M : Model World Atom Agent Skill) (w : World) (a : Agent)
    (φ : Formula Atom Agent Skill) : Prop :=
  ∃ S : Finset Skill, S.Nonempty ∧
    ∀ u, M.cap a ⊆ M.edge w u → Satisfies (M.updateAdd a (S : Set Skill)) u φ

/-- **Implicitly knowing de re** (`example.tex:451-452`):
`∃ S (finite nonempty), ∀ u, (C(a) ∪ S) ⊆ E(w, u) → (W, E, C^{a+S}, β), u ⊨ φ`. -/
@[expose]
def ImplicitKnowingDeRe (M : Model World Atom Agent Skill) (w : World) (a : Agent)
    (φ : Formula Atom Agent Skill) : Prop :=
  ∃ S : Finset Skill, S.Nonempty ∧
    ∀ u, (M.cap a ∪ (S : Set Skill)) ⊆ M.edge w u →
      Satisfies (M.updateAdd a (S : Set Skill)) u φ

/-- **Proposition `prop:de-re-de-dicto`, clause 1 (`example.tex:460`)**:
knowledge de dicto is expressed by `K_a ◇+_a φ`. -/
theorem deDicto_iff_satisfies (M : Model World Atom Agent Skill) (w : World) (a : Agent)
    (φ : Formula Atom Agent Skill) :
    KnowingDeDicto M w a φ ↔ Satisfies M w (.know a (Formula.diamondplus a φ)) := by
  simp [KnowingDeDicto, satisfies_know]

/-- **Proposition `prop:de-re-de-dicto`, clause 2 (`example.tex:461`)**:
explicit knowledge de re is expressed by `(≡_a)_c ◇+_c K_a (≡_c)_a φ`, when `c ≠ a` and `c` does
not occur in `φ`. (See `explicitDeRe_counterexample_eq` for why `c ≠ a` is necessary.) -/
theorem explicitDeRe_iff_satisfies (M : Model World Atom Agent Skill) (w : World)
    (a c : Agent) (φ : Formula Atom Agent Skill)
    (hca : c ≠ a) (hc : ¬φ.agentOccurs c) :
    ExplicitKnowingDeRe M w a φ ↔
      Satisfies M w (.learn a c (Formula.diamondplus c (.know a (.learn c a φ)))) := by
  simp only [ExplicitKnowingDeRe, satisfies_learn, satisfies_diamondplus, satisfies_know]
  refine exists_congr fun S => and_congr_right fun _ => ?_
  have hcap_a : ((M.updateLearn c a).updateAdd c (S : Set Skill)).cap a = M.cap a := by
    simp [Model.updateLearn_eq, Model.updateAdd_eq, capLearn_apply, capAdd_apply, hca.symm]
  simp only [hcap_a]
  refine forall_congr' fun u => imp_congr_right fun _ => ?_
  refine satisfies_congr_cap
    (M₁ := M.updateAdd a (S : Set Skill))
    (M₂ := ((M.updateLearn c a).updateAdd c (S : Set Skill)).updateLearn a c)
    rfl rfl (fun b hb => ?_) u
  simp only [Model.updateAdd_eq, Model.updateLearn_eq, capAdd_apply, capLearn_apply]
  by_cases hba : b = a
  · subst hba
    simp
  · have hbc : b ≠ c := fun h => hc (h ▸ hb)
    simp [hba, hbc]

/-- **Proposition `prop:de-re-de-dicto`, clause 3 (`example.tex:462`)**:
implicit knowledge de re is expressed by `◇+_a K_a φ`. -/
theorem implicitDeRe_iff_satisfies (M : Model World Atom Agent Skill) (w : World) (a : Agent)
    (φ : Formula Atom Agent Skill) :
    ImplicitKnowingDeRe M w a φ ↔ Satisfies M w (Formula.diamondplus a (.know a φ)) := by
  simp [ImplicitKnowingDeRe, satisfies_know, Model.updateAdd_eq, capAdd_apply]

/-- **Counterexample for `c = a` in Proposition `prop:de-re-de-dicto`, clause 2
(`example.tex:461`)**: taking `c = a` with `φ = p` (so `c` does not occur in `φ`) makes
`(≡_a)_a ◇+_a K_a (≡_a)_a p` reduce to implicit knowledge de re, which holds at `(M, w)` even
though explicit knowledge de re fails. -/
theorem explicitDeRe_counterexample_eq :
    ∃ (M : Model Bool Unit Unit Unit) (w : Bool) (a : Unit) (φ : Formula Unit Unit Unit),
      ¬φ.agentOccurs a ∧
      ¬ExplicitKnowingDeRe M w a φ ∧
      Satisfies M w (.learn a a (Formula.diamondplus a (.know a (.learn a a φ)))) := by
  let M : Model Bool Unit Unit Unit :=
    { nonempty := ⟨true⟩
      edge := fun w u => if w = u then Set.univ else ∅
      cap := fun _ => ∅
      val := fun w => if w then Set.univ else ∅
      positivity := by
        intro w u h
        by_contra hne
        have h' : (∅ : Set Unit) = Set.univ := by simpa [hne] using h
        have : () ∈ (∅ : Set Unit) := by rw [h']; trivial
        exact this
      symmetry := by
        intro w u
        by_cases h : w = u
        · subst h; rfl
        · have h' : u ≠ w := fun h' => h h'.symm
          simp [h, h'] }
  refine ⟨M, true, (), .atom (), by simp [Formula.agentOccurs_atom], ?_, ?_⟩
  · rintro ⟨S, -, h⟩
    have hfalse := h false (by simp [M])
    simp [M, satisfies_atom] at hfalse
  · simp only [satisfies_learn, satisfies_diamondplus, satisfies_know, satisfies_atom]
    refine ⟨{()}, by simp, ?_⟩
    intro u hu
    have htrue : u = true := by
      cases u
      · have hmem : () ∈ M.edge true false :=
          hu (by simp [Model.updateAdd_eq, Model.updateLearn_eq, capAdd_apply, capLearn_apply])
        simp [M] at hmem
      · rfl
    subst htrue
    simp [M]

end DeReDeDicto

end Papers.arxiv_2410_22763
