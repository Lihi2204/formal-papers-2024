module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatemeh Shirmohammadzadeh Maleki, "Natural
   Deduction systems for some weak Subintuitionistic Logics", arXiv:2412.00459,
   https://arxiv.org/abs/2412.00459. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00459.Hilbert
public import Papers.arxiv_2412_00459.NatDed

/-!
# Equivalence of Hilbert and Natural Deduction Systems for Weak Subintuitionistic Logics

Formalizes Section 3 of Fatemeh Shirmohammadzadeh Maleki, *Natural Deduction systems for some
weak Subintuitionistic Logics* (`arXiv:2412.00459v1`), in Lean with standard Lean axioms over an
arbitrary universe-polymorphic propositional variable carrier `P : Type u`.

We map each `L : SubintLogic` to its Hilbert extension set `L.extSet : Set ExtPrinciple`,
derive all Hilbert axioms and inference rules inside `NatDedClosed` / `NatDedProves`, prove the
unified equivalence `natDedProves_iff_hilbertProves` (and its closed-theorem counterpart
`natDedClosed_iff_hilbertClosed`), and export all 17 explicit Section 3 equivalence theorems for
`WF`, `WF_N`, `WF_{N_2}`, `WF\widehat{C}`, `WF\widehat{D}`, `WFC`, `WFD`, `WFI`, and `F`.

## Main declarations

- `Papers.arxiv_2412_00459.SubintLogic.extSet` and its API (`extSet_def`,
  `extSet_WF`..`extSet_F`, `mem_extSet_I_iff`..`mem_extSet_N2_iff`, `mem_extSet_iff`).
- Derived `NatDedClosed` rules: `NatDedClosed.axOrLeft`, `NatDedClosed.axOrRight`,
  `NatDedClosed.axAndLeft`, `NatDedClosed.axAndRight`, `NatDedClosed.axDistrib`,
  `NatDedClosed.axId`, `NatDedClosed.axBot`, `NatDedClosed.af`, `NatDedClosed.impTrans`,
  `NatDedClosed.impAnd`, `NatDedClosed.orImp`, `NatDedClosed.impCongr_of_hasImpCongr`,
  `NatDedClosed.impCongr_of_hasImpTr`, `NatDedClosed.impCongr_of_hasImpN`,
  `NatDedClosed.impCongr_of_hasImpN2`, `NatDedClosed.impCongr`, `NatDedClosed.axI_of_hasImpTr`,
  `NatDedClosed.axC_of_hasImpAnd`, `NatDedClosed.axD_of_hasImpOr`,
  `NatDedClosed.axHatC_of_hasImpHatC`, `NatDedClosed.axHatD_of_hasImpHatD`,
  `NatDedClosed.ruleN_of_hasImpN`, `NatDedClosed.ruleN2_of_hasImpN2`.
- Unified equivalences: `hilbertProves_to_natDedProves`, `natDedProves_to_hilbertProves`,
  `natDedProves_iff_hilbertProves`, `natDedClosed_iff_hilbertClosed`.
- Explicit Section 3 theorems: `hilbertProves_WF_to_natDedProves`,
  `natDedProves_WF_to_hilbertProves`, `hilbertProves_WFN_to_natDedProves`,
  `natDedProves_WFN_to_hilbertProves`, `hilbertProves_WFN2_to_natDedProves`,
  `natDedProves_WFN2_to_hilbertProves`, `hilbertProves_WFHatC_to_natDedProves`,
  `natDedProves_WFHatC_to_hilbertProves`, `hilbertProves_WFHatD_to_natDedProves`,
  `natDedProves_WFHatD_to_hilbertProves`, `hilbertProves_WFC_to_natDedProves`,
  `natDedProves_WFC_to_hilbertProves`, `hilbertProves_WFD_to_natDedProves`,
  `natDedProves_WFD_to_hilbertProves`, `hilbertProves_WFI_to_natDedProves`,
  `natDedProves_WFI_to_hilbertProves`, `natDedProves_F_iff_hilbertProves`.

## Source correspondence

- `Final-natural_deduction.tex` (Section 3, lines 328–778):
  - Subsection 3.1, Theorems 3.3 and 3.4 (lines 328–482):
    `hilbertProves_WF_to_natDedProves`, `natDedProves_WF_to_hilbertProves`.
  - Subsection 3.2, Theorems 3.5 and 3.6 (lines 516–538):
    `hilbertProves_WFN_to_natDedProves`, `natDedProves_WFN_to_hilbertProves`.
  - Subsection 3.3, Theorems 3.7 and 3.8 (lines 564–577):
    `hilbertProves_WFN2_to_natDedProves`, `natDedProves_WFN2_to_hilbertProves`.
  - Subsection 3.4, Theorems 3.9 and 3.10 (lines 594–628):
    `hilbertProves_WFHatC_to_natDedProves`, `natDedProves_WFHatC_to_hilbertProves`.
  - Subsection 3.5, Theorems 3.11 and 3.12 (lines 644–657):
    `hilbertProves_WFHatD_to_natDedProves`, `natDedProves_WFHatD_to_hilbertProves`.
  - Subsection 3.6, Theorems 3.13 and 3.14 (lines 681–697):
    `hilbertProves_WFC_to_natDedProves`, `natDedProves_WFC_to_hilbertProves`.
  - Subsection 3.7, Theorems 3.15 and 3.16 (lines 719–731):
    `hilbertProves_WFD_to_natDedProves`, `natDedProves_WFD_to_hilbertProves`.
  - Subsection 3.8, Theorems 3.17 and 3.18 (lines 752–764):
    `hilbertProves_WFI_to_natDedProves`, `natDedProves_WFI_to_hilbertProves`.
  - Subsection 3.9, Theorem 3.19 (lines 771–777): `natDedProves_F_iff_hilbertProves`.

## Mathematical notes

- In Subsection 3.1 (`Final-natural_deduction.tex`, line 435), the derivation of Rule 13 labels
  `(A → C) → (B → C)` as `(\to I_1)` and `(B → C) → (B → D)` as `(\to I_2)`, reversing the
  subscript convention of Figure 2 (lines 273–298); `NatDedClosed.impCongr_of_hasImpCongr`
  applies `impIntro2` followed by `impIntro1`.
- In Subsections 3.2, 3.3, 3.8, and 3.9, `(\to I_1)` and `(\to I_2)` are replaced by
  `(\to_N I)`, `(\to_{N_2} I)`, and `(\to_{tr} I)` respectively; Rule 13 (`impCongr`) is
  verified directly for those logics in `NatDedClosed.impCongr_of_hasImpN`,
  `NatDedClosed.impCongr_of_hasImpN2`, and `NatDedClosed.impCongr_of_hasImpTr`.
- In Subsection 3.3 (Theorem 3.8, line 573), the converse equivalence prints `\vdash_{H WF_N}`
  in the conclusion instead of `\vdash_{H WF_{N_2}}` (which is separated by
  `exists_natDedClosed_WFN2_not_hilbertClosed_WFN`); `natDedProves_WFN2_to_hilbertProves`
  establishes soundness into the intended target `extWFN2`.
- In Subsection 3.7 (Theorem 3.16, line 727), the converse equivalence prints `\vdash_{N WFC}`
  in the premise instead of `\vdash_{N WFD}` (which is separated by
  `exists_natDedClosed_WFC_not_hilbertClosed_WFD`); `natDedProves_WFD_to_hilbertProves`
  establishes soundness from the intended premise `.WFD`.
-/

public section

namespace Papers.arxiv_2412_00459

universe u

/-! ### Hilbert Extension Sets for `SubintLogic` -/

namespace SubintLogic

/-- The Hilbert extension set `ext ⊆ ExtPrinciple` corresponding to a logic `L : SubintLogic`. -/
def extSet : SubintLogic → Set ExtPrinciple
  | .WF => extWF
  | .WFN => extWFN
  | .WFN2 => extWFN2
  | .WFHatC => extWFHatC
  | .WFHatD => extWFHatD
  | .WFC => extWFC
  | .WFD => extWFD
  | .WFI => extWFI
  | .F => extF

/-- Definitional unfolding of `SubintLogic.extSet`. -/
lemma extSet_def (L : SubintLogic) :
    L.extSet = match L with
      | .WF => extWF | .WFN => extWFN | .WFN2 => extWFN2 | .WFHatC => extWFHatC
      | .WFHatD => extWFHatD | .WFC => extWFC | .WFD => extWFD | .WFI => extWFI
      | .F => extF := by
  cases L <;> rfl

/-- Extension set for `SubintLogic.WF`. -/
@[simp, grind =] lemma extSet_WF : WF.extSet = extWF := by rfl
/-- Extension set for `SubintLogic.WFN`. -/
@[simp, grind =] lemma extSet_WFN : WFN.extSet = extWFN := by rfl
/-- Extension set for `SubintLogic.WFN2`. -/
@[simp, grind =] lemma extSet_WFN2 : WFN2.extSet = extWFN2 := by rfl
/-- Extension set for `SubintLogic.WFHatC`. -/
@[simp, grind =] lemma extSet_WFHatC : WFHatC.extSet = extWFHatC := by rfl
/-- Extension set for `SubintLogic.WFHatD`. -/
@[simp, grind =] lemma extSet_WFHatD : WFHatD.extSet = extWFHatD := by rfl
/-- Extension set for `SubintLogic.WFC`. -/
@[simp, grind =] lemma extSet_WFC : WFC.extSet = extWFC := by rfl
/-- Extension set for `SubintLogic.WFD`. -/
@[simp, grind =] lemma extSet_WFD : WFD.extSet = extWFD := by rfl
/-- Extension set for `SubintLogic.WFI`. -/
@[simp, grind =] lemma extSet_WFI : WFI.extSet = extWFI := by rfl
/-- Extension set for `SubintLogic.F`. -/
@[simp, grind =] lemma extSet_F : F.extSet = extF := by rfl

/-- Membership of `.I` in `L.extSet` coincides with `L.hasImpTr = true`. -/
@[simp, grind =] lemma mem_extSet_I_iff (L : SubintLogic) :
    .I ∈ L.extSet ↔ L.hasImpTr = true := by
  cases L <;> simp

/-- Membership of `.C` in `L.extSet` coincides with `L.hasImpAnd = true`. -/
@[simp, grind =] lemma mem_extSet_C_iff (L : SubintLogic) :
    .C ∈ L.extSet ↔ L.hasImpAnd = true := by
  cases L <;> simp

/-- Membership of `.D` in `L.extSet` coincides with `L.hasImpOr = true`. -/
@[simp, grind =] lemma mem_extSet_D_iff (L : SubintLogic) :
    .D ∈ L.extSet ↔ L.hasImpOr = true := by
  cases L <;> simp

/-- Membership of `.hatC` in `L.extSet` coincides with `L.hasImpHatC = true`. -/
@[simp, grind =] lemma mem_extSet_hatC_iff (L : SubintLogic) :
    .hatC ∈ L.extSet ↔ L.hasImpHatC = true := by
  cases L <;> simp

/-- Membership of `.hatD` in `L.extSet` coincides with `L.hasImpHatD = true`. -/
@[simp, grind =] lemma mem_extSet_hatD_iff (L : SubintLogic) :
    .hatD ∈ L.extSet ↔ L.hasImpHatD = true := by
  cases L <;> simp

/-- Membership of `.N` in `L.extSet` coincides with `L.hasImpN = true`. -/
@[simp, grind =] lemma mem_extSet_N_iff (L : SubintLogic) :
    .N ∈ L.extSet ↔ L.hasImpN = true := by
  cases L <;> simp

/-- Membership of `.N2` in `L.extSet` coincides with `L.hasImpN2 = true`. -/
@[simp, grind =] lemma mem_extSet_N2_iff (L : SubintLogic) :
    .N2 ∈ L.extSet ↔ L.hasImpN2 = true := by
  cases L <;> simp

/-- Full membership characterization for `SubintLogic.extSet` via rule-availability flags. -/
lemma mem_extSet_iff (L : SubintLogic) (e : ExtPrinciple) :
    e ∈ L.extSet ↔
      (e = .I ∧ L.hasImpTr = true) ∨ (e = .C ∧ L.hasImpAnd = true) ∨
      (e = .D ∧ L.hasImpOr = true) ∨ (e = .hatC ∧ L.hasImpHatC = true) ∨
      (e = .hatD ∧ L.hasImpHatD = true) ∨ (e = .N ∧ L.hasImpN = true) ∨
      (e = .N2 ∧ L.hasImpN2 = true) := by
  cases e <;> simp

end SubintLogic

/-! ### Derived Natural Deduction Rules for Hilbert Axioms and Rules -/

namespace NatDedClosed
section DerivedRules
variable {P : Type u} {L : SubintLogic} {A B C D : IntFormula P}

/-- Disjunction left introduction theorem `A → A ∨ B` in `NatDedClosed`. -/
theorem axOrLeft (A B : IntFormula P) : NatDedClosed L (A.imp (A.or B)) :=
  NatDedProves.impIntro ((NatDedProves.hyp (Set.mem_singleton A)).orIntroLeft B)

/-- Disjunction right introduction theorem `B → A ∨ B` in `NatDedClosed`. -/
theorem axOrRight (A B : IntFormula P) : NatDedClosed L (B.imp (A.or B)) :=
  NatDedProves.impIntro ((NatDedProves.hyp (Set.mem_singleton B)).orIntroRight A)

/-- Conjunction left projection theorem `(A ∧ B) → A` in `NatDedClosed`. -/
theorem axAndLeft (A B : IntFormula P) : NatDedClosed L ((A.and B).imp A) :=
  NatDedProves.impIntro (NatDedProves.hyp (Set.mem_singleton (A.and B))).andElimLeft

/-- Conjunction right projection theorem `(A ∧ B) → B` in `NatDedClosed`. -/
theorem axAndRight (A B : IntFormula P) : NatDedClosed L ((A.and B).imp B) :=
  NatDedProves.impIntro (NatDedProves.hyp (Set.mem_singleton (A.and B))).andElimRight

/-- Conjunction-over-disjunction distributivity `A ∧ (B ∨ C) → (A ∧ B) ∨ (A ∧ C)` in
`NatDedClosed`. -/
theorem axDistrib (A B C : IntFormula P) :
    NatDedClosed L ((A.and (B.or C)).imp ((A.and B).or (A.and C))) := by
  refine NatDedProves.impIntro ?_
  have h : NatDedProves L {A.and (B.or C)} (A.and (B.or C)) :=
    NatDedProves.hyp (Set.mem_singleton _)
  refine NatDedProves.orElim h.andElimRight ?_ ?_
  · exact ((h.andElimLeft.mono (Set.subset_insert B _)).andIntro
      (NatDedProves.hyp (Set.mem_insert B _))).orIntroLeft (A.and C)
  · exact ((h.andElimLeft.mono (Set.subset_insert C _)).andIntro
      (NatDedProves.hyp (Set.mem_insert C _))).orIntroRight (A.and B)

/-- Reflexivity of implication `A → A` in `NatDedClosed`. -/
theorem axId (A : IntFormula P) : NatDedClosed L (A.imp A) :=
  natDedClosed_imp_refl L A

/-- Ex falso quodlibet `⊥ → A` in `NatDedClosed`. -/
theorem axBot (A : IntFormula P) : NatDedClosed L (IntFormula.bot.imp A) :=
  NatDedProves.impIntro ((NatDedProves.hyp (Set.mem_singleton IntFormula.bot)).botElim A)

/-- A fortiori rule (`AF`) in `NatDedClosed`: `⊢ A` implies `⊢ B → A`. -/
theorem af (B : IntFormula P) (h : NatDedClosed L A) : NatDedClosed L (B.imp A) :=
  NatDedProves.impIntro (h.mono (Set.empty_subset {B}))

/-- Implication transitivity rule in `NatDedClosed`. -/
theorem impTrans (h₁ : NatDedClosed L (A.imp B)) (h₂ : NatDedClosed L (B.imp C)) :
    NatDedClosed L (A.imp C) :=
  NatDedProves.impIntro
    (NatDedProves.impElim h₂ (NatDedProves.impElim h₁ (NatDedProves.hyp (Set.mem_singleton A))))

/-- Conjunctive consequent rule under a shared antecedent in `NatDedClosed`. -/
theorem impAnd (h₁ : NatDedClosed L (A.imp B)) (h₂ : NatDedClosed L (A.imp C)) :
    NatDedClosed L (A.imp (B.and C)) :=
  NatDedProves.impIntro
    ((NatDedProves.impElim h₁ (NatDedProves.hyp (Set.mem_singleton A))).andIntro
      (NatDedProves.impElim h₂ (NatDedProves.hyp (Set.mem_singleton A))))

/-- Disjunctive antecedent rule with a shared consequent in `NatDedClosed`. -/
theorem orImp (h₁ : NatDedClosed L (A.imp C)) (h₂ : NatDedClosed L (B.imp C)) :
    NatDedClosed L ((A.or B).imp C) :=
  NatDedProves.impIntro (NatDedProves.orElim (NatDedProves.hyp (Set.mem_singleton (A.or B)))
    (NatDedProves.impElim h₁ (NatDedProves.hyp (Set.mem_insert A _)))
    (NatDedProves.impElim h₂ (NatDedProves.hyp (Set.mem_insert B _))))

private lemma impCongr_imp_of_hasImpCongr (hL : L.hasImpCongr = true)
    (h₁ : NatDedClosed L (A.biimp B)) (h₂ : NatDedClosed L (C.biimp D)) :
    NatDedClosed L ((A.imp C).imp (B.imp D)) := by
  have hAB : NatDedProves L {A} B :=
    NatDedProves.impElim (NatDedProves.andElimLeft h₁) (NatDedProves.hyp (Set.mem_singleton A))
  have hBA : NatDedProves L {B} A :=
    NatDedProves.impElim (NatDedProves.andElimRight h₁) (NatDedProves.hyp (Set.mem_singleton B))
  have hCD : NatDedProves L {C} D :=
    NatDedProves.impElim (NatDedProves.andElimLeft h₂) (NatDedProves.hyp (Set.mem_singleton C))
  have hDC : NatDedProves L {D} C :=
    NatDedProves.impElim (NatDedProves.andElimRight h₂) (NatDedProves.hyp (Set.mem_singleton D))
  have s₁ : NatDedClosed L ((A.imp C).imp (B.imp C)) := NatDedProves.impIntro2 hL C hAB hBA
  have s₂ : NatDedClosed L ((B.imp C).imp (B.imp D)) := NatDedProves.impIntro1 hL B hCD hDC
  exact NatDedProves.impIntro
    (NatDedProves.impElim s₂
      (NatDedProves.impElim s₁ (NatDedProves.hyp (Set.mem_singleton (A.imp C)))))

/-- Bi-implication congruence for `→` in logics with `hasImpCongr = true`. -/
theorem impCongr_of_hasImpCongr (hL : L.hasImpCongr = true) (h₁ : NatDedClosed L (A.biimp B))
    (h₂ : NatDedClosed L (C.biimp D)) : NatDedClosed L ((A.imp C).biimp (B.imp D)) :=
  NatDedProves.andIntro (impCongr_imp_of_hasImpCongr hL h₁ h₂)
    (impCongr_imp_of_hasImpCongr hL
      (NatDedProves.andIntro (NatDedProves.andElimRight h₁) (NatDedProves.andElimLeft h₁))
      (NatDedProves.andIntro (NatDedProves.andElimRight h₂) (NatDedProves.andElimLeft h₂)))

private lemma impCongr_imp_of_hasImpTr (hL : L.hasImpTr = true)
    (h₁ : NatDedClosed L (A.biimp B)) (h₂ : NatDedClosed L (C.biimp D)) :
    NatDedClosed L ((A.imp C).imp (B.imp D)) := by
  have hBA : NatDedProves L {A.imp C} (B.imp A) :=
    (NatDedProves.andElimRight h₁).mono (Set.empty_subset _)
  have hCD : NatDedProves L {A.imp C} (C.imp D) :=
    (NatDedProves.andElimLeft h₂).mono (Set.empty_subset _)
  exact NatDedProves.impIntro
    (NatDedProves.impTrIntro hL
      (NatDedProves.impTrIntro hL hBA (NatDedProves.hyp (Set.mem_singleton (A.imp C)))) hCD)

/-- Bi-implication congruence for `→` in logics with `hasImpTr = true` (`WFI`, `F`). -/
theorem impCongr_of_hasImpTr (hL : L.hasImpTr = true) (h₁ : NatDedClosed L (A.biimp B))
    (h₂ : NatDedClosed L (C.biimp D)) : NatDedClosed L ((A.imp C).biimp (B.imp D)) :=
  NatDedProves.andIntro (impCongr_imp_of_hasImpTr hL h₁ h₂)
    (impCongr_imp_of_hasImpTr hL
      (NatDedProves.andIntro (NatDedProves.andElimRight h₁) (NatDedProves.andElimLeft h₁))
      (NatDedProves.andIntro (NatDedProves.andElimRight h₂) (NatDedProves.andElimLeft h₂)))

private lemma impCongr_imp_of_hasImpN (hL : L.hasImpN = true)
    (h₁ : NatDedClosed L (A.biimp B)) (h₂ : NatDedClosed L (C.biimp D)) :
    NatDedClosed L ((A.imp C).imp (B.imp D)) := by
  have hAB : NatDedClosed L (A.imp B) := NatDedProves.andElimLeft h₁
  have hBA : NatDedClosed L (B.imp A) := NatDedProves.andElimRight h₁
  have hCD : NatDedClosed L (C.imp D) := NatDedProves.andElimLeft h₂
  have hDC : NatDedClosed L (D.imp C) := NatDedProves.andElimRight h₂
  exact NatDedProves.impIntroN hL
    ((NatDedProves.impElim hAB (NatDedProves.hyp (Set.mem_singleton A))).orIntroLeft C)
    (NatDedProves.impElim hDC (NatDedProves.hyp (by simp)))
    ((NatDedProves.impElim hBA (NatDedProves.hyp (Set.mem_singleton B))).orIntroLeft D)
    (NatDedProves.impElim hCD (NatDedProves.hyp (by simp)))

/-- Bi-implication congruence for `→` in logics with `hasImpN = true` (`WF_N`). -/
theorem impCongr_of_hasImpN (hL : L.hasImpN = true) (h₁ : NatDedClosed L (A.biimp B))
    (h₂ : NatDedClosed L (C.biimp D)) : NatDedClosed L ((A.imp C).biimp (B.imp D)) :=
  NatDedProves.andIntro (impCongr_imp_of_hasImpN hL h₁ h₂)
    (impCongr_imp_of_hasImpN hL
      (NatDedProves.andIntro (NatDedProves.andElimRight h₁) (NatDedProves.andElimLeft h₁))
      (NatDedProves.andIntro (NatDedProves.andElimRight h₂) (NatDedProves.andElimLeft h₂)))

private lemma impCongr_imp_of_hasImpN2 (hL : L.hasImpN2 = true)
    (h₁ : NatDedClosed L (A.biimp B)) (h₂ : NatDedClosed L (C.biimp D)) :
    NatDedClosed L ((A.imp C).imp (B.imp D)) := by
  have hBA : NatDedClosed L (B.imp A) := NatDedProves.andElimRight h₁
  have hCD : NatDedClosed L (C.imp D) := NatDedProves.andElimLeft h₂
  exact NatDedProves.impIntroN2 hL
    ((NatDedProves.impElim hBA (NatDedProves.hyp (Set.mem_singleton B))).orIntroLeft D)
    (NatDedProves.impElim hCD (NatDedProves.hyp (by simp)))

/-- Bi-implication congruence for `→` in logics with `hasImpN2 = true` (`WF_{N_2}`). -/
theorem impCongr_of_hasImpN2 (hL : L.hasImpN2 = true) (h₁ : NatDedClosed L (A.biimp B))
    (h₂ : NatDedClosed L (C.biimp D)) : NatDedClosed L ((A.imp C).biimp (B.imp D)) :=
  NatDedProves.andIntro (impCongr_imp_of_hasImpN2 hL h₁ h₂)
    (impCongr_imp_of_hasImpN2 hL
      (NatDedProves.andIntro (NatDedProves.andElimRight h₁) (NatDedProves.andElimLeft h₁))
      (NatDedProves.andIntro (NatDedProves.andElimRight h₂) (NatDedProves.andElimLeft h₂)))

/-- Bi-implication congruence for `→` across every `L : SubintLogic`. -/
theorem impCongr (h₁ : NatDedClosed L (A.biimp B)) (h₂ : NatDedClosed L (C.biimp D)) :
    NatDedClosed L ((A.imp C).biimp (B.imp D)) := by
  cases L
  · exact impCongr_of_hasImpCongr rfl h₁ h₂
  · exact impCongr_of_hasImpN rfl h₁ h₂
  · exact impCongr_of_hasImpN2 rfl h₁ h₂
  · exact impCongr_of_hasImpCongr rfl h₁ h₂
  · exact impCongr_of_hasImpCongr rfl h₁ h₂
  · exact impCongr_of_hasImpCongr rfl h₁ h₂
  · exact impCongr_of_hasImpCongr rfl h₁ h₂
  · exact impCongr_of_hasImpTr rfl h₁ h₂
  · exact impCongr_of_hasImpTr rfl h₁ h₂

/-- Axiom `I` derived in `NatDedClosed` when `L.hasImpTr = true`. -/
theorem axI_of_hasImpTr (hL : L.hasImpTr = true) (A B C : IntFormula P) :
    NatDedClosed L (axiomISchema A B C) := by
  have h : NatDedProves L {(A.imp B).and (B.imp C)} ((A.imp B).and (B.imp C)) :=
    NatDedProves.hyp (Set.mem_singleton _)
  exact NatDedProves.impIntro (NatDedProves.impTrIntro hL h.andElimLeft h.andElimRight)

/-- Axiom `C` derived in `NatDedClosed` when `L.hasImpAnd = true`. -/
theorem axC_of_hasImpAnd (hL : L.hasImpAnd = true) (A B C : IntFormula P) :
    NatDedClosed L (axiomCSchema A B C) := by
  have h : NatDedProves L {(A.imp B).and (A.imp C)} ((A.imp B).and (A.imp C)) :=
    NatDedProves.hyp (Set.mem_singleton _)
  exact NatDedProves.impIntro (NatDedProves.impAndIntro hL h.andElimLeft h.andElimRight)

/-- Axiom `D` derived in `NatDedClosed` when `L.hasImpOr = true`. -/
theorem axD_of_hasImpOr (hL : L.hasImpOr = true) (A B C : IntFormula P) :
    NatDedClosed L (axiomDSchema A B C) := by
  have h : NatDedProves L {(A.imp C).and (B.imp C)} ((A.imp C).and (B.imp C)) :=
    NatDedProves.hyp (Set.mem_singleton _)
  exact NatDedProves.impIntro (NatDedProves.impOrIntro hL h.andElimLeft h.andElimRight)

/-- Axiom `\widehat{C}` derived in `NatDedClosed` when `L.hasImpHatC = true`. -/
theorem axHatC_of_hasImpHatC (hL : L.hasImpHatC = true) (A B C : IntFormula P) :
    NatDedClosed L (axiomHatCSchema A B C) := by
  have hAB : NatDedClosed L ((A.imp (B.and C)).imp (A.imp B)) :=
    NatDedProves.impIntroHatC hL A (NatDedProves.hyp (Set.mem_singleton (B.and C))).andElimLeft
  have hAC : NatDedClosed L ((A.imp (B.and C)).imp (A.imp C)) :=
    NatDedProves.impIntroHatC hL A (NatDedProves.hyp (Set.mem_singleton (B.and C))).andElimRight
  exact impAnd hAB hAC

/-- Axiom `\widehat{D}` derived in `NatDedClosed` when `L.hasImpHatD = true`. -/
theorem axHatD_of_hasImpHatD (hL : L.hasImpHatD = true) (A B C : IntFormula P) :
    NatDedClosed L (axiomHatDSchema A B C) := by
  have hAC : NatDedClosed L (((A.or B).imp C).imp (A.imp C)) :=
    NatDedProves.impIntroHatD hL C ((NatDedProves.hyp (Set.mem_singleton A)).orIntroLeft B)
  have hBC : NatDedClosed L (((A.or B).imp C).imp (B.imp C)) :=
    NatDedProves.impIntroHatD hL C ((NatDedProves.hyp (Set.mem_singleton B)).orIntroRight A)
  exact impAnd hAC hBC

/-- Rule `N` derived in `NatDedClosed` when `L.hasImpN = true`. -/
theorem ruleN_of_hasImpN (hL : L.hasImpN = true) (h₁ : NatDedClosed L (A.imp (B.or C)))
    (h₂ : NatDedClosed L (C.imp (A.or D))) (h₃ : NatDedClosed L ((A.and D).imp B))
    (h₄ : NatDedClosed L ((C.and B).imp D)) : NatDedClosed L ((A.imp B).biimp (C.imp D)) := by
  have hBC : NatDedProves L {A} (C.or B) :=
    NatDedProves.orElim (NatDedProves.impElim h₁ (NatDedProves.hyp (Set.mem_singleton A)))
      ((NatDedProves.hyp (Set.mem_insert B _)).orIntroRight C)
      ((NatDedProves.hyp (Set.mem_insert C _)).orIntroLeft B)
  have hAD : NatDedProves L {A, D} B :=
    NatDedProves.impElim h₃
      ((NatDedProves.hyp (by simp)).andIntro (NatDedProves.hyp (by simp)))
  have hAD' : NatDedProves L {C} (A.or D) :=
    NatDedProves.impElim h₂ (NatDedProves.hyp (Set.mem_singleton C))
  have hCB : NatDedProves L {C, B} D :=
    NatDedProves.impElim h₄
      ((NatDedProves.hyp (by simp)).andIntro (NatDedProves.hyp (by simp)))
  exact NatDedProves.andIntro
    (NatDedProves.impIntroN hL hBC hAD hAD' hCB)
    (NatDedProves.impIntroN hL hAD' hCB hBC hAD)

/-- Rule `N_2` derived in `NatDedClosed` when `L.hasImpN2 = true`. -/
theorem ruleN2_of_hasImpN2 (hL : L.hasImpN2 = true) (h₁ : NatDedClosed L (C.imp (A.or D)))
    (h₂ : NatDedClosed L ((C.and B).imp D)) : NatDedClosed L ((A.imp B).imp (C.imp D)) :=
  NatDedProves.impIntroN2 hL
    (NatDedProves.impElim h₁ (NatDedProves.hyp (Set.mem_singleton C)))
    (NatDedProves.impElim h₂
      ((NatDedProves.hyp (by simp)).andIntro (NatDedProves.hyp (by simp))))

end DerivedRules
end NatDedClosed

/-! ### Unified Hilbert–Natural Deduction Equivalence -/

private theorem hilbertDeriv_to_natDedProves {P : Type u} {L : SubintLogic}
    {Δ : Set (IntFormula P)} {A : IntFormula P} (d : HilbertDeriv L.extSet Δ A) :
    NatDedProves L Δ A := by
  induction d with
  | hyp A => exact NatDedProves.hyp (Set.mem_singleton A)
  | axOrLeft A B => exact NatDedClosed.axOrLeft A B
  | axOrRight A B => exact NatDedClosed.axOrRight A B
  | axAndLeft A B => exact NatDedClosed.axAndLeft A B
  | axAndRight A B => exact NatDedClosed.axAndRight A B
  | axDistrib A B C => exact NatDedClosed.axDistrib A B C
  | axId A => exact NatDedClosed.axId A
  | axBot A => exact NatDedClosed.axBot A
  | axI h A B C => exact NatDedClosed.axI_of_hasImpTr ((L.mem_extSet_I_iff).mp h) A B C
  | axC h A B C => exact NatDedClosed.axC_of_hasImpAnd ((L.mem_extSet_C_iff).mp h) A B C
  | axD h A B C => exact NatDedClosed.axD_of_hasImpOr ((L.mem_extSet_D_iff).mp h) A B C
  | axHatC h A B C =>
    exact NatDedClosed.axHatC_of_hasImpHatC ((L.mem_extSet_hatC_iff).mp h) A B C
  | axHatD h A B C =>
    exact NatDedClosed.axHatD_of_hasImpHatD ((L.mem_extSet_hatD_iff).mp h) A B C
  | mp _ _ ih₁ ih₂ => exact NatDedProves.impElim ih₂ ih₁
  | af B _ ih => exact NatDedClosed.af B ih
  | impTrans _ _ ih₁ ih₂ => exact NatDedClosed.impTrans ih₁ ih₂
  | impAnd _ _ ih₁ ih₂ => exact NatDedClosed.impAnd ih₁ ih₂
  | orImp _ _ ih₁ ih₂ => exact NatDedClosed.orImp ih₁ ih₂
  | andIntro _ _ ih₁ ih₂ =>
    exact (ih₁.mono Set.subset_union_left).andIntro (ih₂.mono Set.subset_union_right)
  | impCongr _ _ ih₁ ih₂ => exact NatDedClosed.impCongr ih₁ ih₂
  | ruleN h _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    exact NatDedClosed.ruleN_of_hasImpN ((L.mem_extSet_N_iff).mp h) ih₁ ih₂ ih₃ ih₄
  | ruleN2 h _ _ ih₁ ih₂ =>
    exact NatDedClosed.ruleN2_of_hasImpN2 ((L.mem_extSet_N2_iff).mp h) ih₁ ih₂

/-- Soundness of the Hilbert system `HilbertProves L.extSet` relative to `NatDedProves L`. -/
theorem hilbertProves_to_natDedProves {P : Type u} {L : SubintLogic}
    {Γ : Set (IntFormula P)} {A : IntFormula P} (h : HilbertProves L.extSet Γ A) :
    NatDedProves L Γ A :=
  let ⟨_, hΔ, ⟨d⟩⟩ := h; (hilbertDeriv_to_natDedProves d).mono hΔ

private theorem natDedDeriv_to_hilbertProves {P : Type u} {L : SubintLogic}
    {Δ : Set (IntFormula P)} {A : IntFormula P} (d : NatDedDeriv L Δ A) :
    HilbertProves L.extSet Δ A := by
  classical
  induction d with
  | hyp A => exact HilbertProves.hyp (Set.mem_singleton A)
  | andIntro _ _ ih₁ ih₂ =>
    exact (ih₁.mono Set.subset_union_left).andIntro (ih₂.mono Set.subset_union_right)
  | andElimLeft _ ih => exact ih.andElimLeft
  | andElimRight _ ih => exact ih.andElimRight
  | orIntroLeft B _ ih => exact ih.orIntroLeft B
  | orIntroRight A _ ih => exact ih.orIntroRight A
  | @orElim _ _ _ U V _ _ _ _ ih₀ ih₁ ih₂ =>
    refine HilbertProves.orElim
      (ih₀.mono (Set.subset_union_left.trans Set.subset_union_left)) ?_ ?_
    · refine ih₁.mono fun x hx ↦ ?_
      by_cases hxU : x = U
      · subst hxU; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨hx, hxU⟩))
    · refine ih₂.mono fun x hx ↦ ?_
      by_cases hxV : x = V
      · subst hxV; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_union_right _ ⟨hx, hxV⟩)
  | botElim A _ ih => exact ih.botElim A
  | impIntro _ _ hsub ih => exact (hilbertProves_singleton_iff L.extSet _ _).mp (ih.mono hsub)
  | impElim _ _ ihMaj ihMin => exact ihMin.mp ihMaj
  | impIntro1 _ A _ _ h₁ h₂ ih₁ ih₂ =>
    have hBD : HilbertClosed L.extSet (IntFormula.imp _ _) :=
      (hilbertProves_singleton_iff L.extSet _ _).mp (ih₁.mono h₁)
    have hDB : HilbertClosed L.extSet (IntFormula.imp _ _) :=
      (hilbertProves_singleton_iff L.extSet _ _).mp (ih₂.mono h₂)
    exact HilbertClosed.impCongrRight A (hilbertClosed_biimp_iff.mpr ⟨hBD, hDB⟩)
  | impIntro2 _ A _ _ h₁ h₂ ih₁ ih₂ =>
    have hBD : HilbertClosed L.extSet (IntFormula.imp _ _) :=
      (hilbertProves_singleton_iff L.extSet _ _).mp (ih₁.mono h₁)
    have hDB : HilbertClosed L.extSet (IntFormula.imp _ _) :=
      (hilbertProves_singleton_iff L.extSet _ _).mp (ih₂.mono h₂)
    exact HilbertClosed.impCongrLeft A (hilbertClosed_biimp_iff.mpr ⟨hBD, hDB⟩)
  | impIntroN hL _ _ _ _ h₀ h₁ h₂ h₃ ih₀ ih₁ ih₂ ih₃ =>
    have h0' : HilbertClosed L.extSet (IntFormula.imp _ (IntFormula.or _ _)) :=
      ((hilbertProves_singleton_iff L.extSet _ _).mp (ih₀.mono h₀)).impTrans (.or_comm_imp _ _)
    have h1' : HilbertClosed L.extSet ((IntFormula.and _ _).imp _) :=
      (hilbertProves_pair_iff L.extSet _ _ _).mp (ih₁.mono h₁)
    have h2' : HilbertClosed L.extSet (IntFormula.imp _ (IntFormula.or _ _)) :=
      (hilbertProves_singleton_iff L.extSet _ _).mp (ih₂.mono h₂)
    have h3' : HilbertClosed L.extSet ((IntFormula.and _ _).imp _) :=
      (hilbertProves_pair_iff L.extSet _ _ _).mp (ih₃.mono h₃)
    exact (HilbertClosed.ruleN ((L.mem_extSet_N_iff).mpr hL) h0' h2' h1' h3').andElimLeft
  | impIntroN2 hL _ _ h₀ h₁ ih₀ ih₁ =>
    have h0' : HilbertClosed L.extSet (IntFormula.imp _ (IntFormula.or _ _)) :=
      (hilbertProves_singleton_iff L.extSet _ _).mp (ih₀.mono h₀)
    have h1' : HilbertClosed L.extSet ((IntFormula.and _ _).imp _) :=
      (hilbertProves_pair_iff L.extSet _ _ _).mp (ih₁.mono h₁)
    exact HilbertClosed.ruleN2 ((L.mem_extSet_N2_iff).mpr hL) h0' h1'
  | impIntroHatC hL C _ hsub ih =>
    have hAB : HilbertClosed L.extSet (IntFormula.imp _ _) :=
      (hilbertProves_singleton_iff L.extSet _ _).mp (ih.mono hsub)
    exact HilbertClosed.imp_mono_right_of_hatC ((L.mem_extSet_hatC_iff).mpr hL) C hAB
  | impIntroHatD hL C _ hsub ih =>
    have hAB : HilbertClosed L.extSet (IntFormula.imp _ _) :=
      (hilbertProves_singleton_iff L.extSet _ _).mp (ih.mono hsub)
    exact HilbertClosed.imp_anti_left_of_hatD ((L.mem_extSet_hatD_iff).mpr hL) C hAB
  | impAndIntro hL _ _ ih₀ ih₁ =>
    exact ((ih₀.mono Set.subset_union_left).andIntro
      (ih₁.mono Set.subset_union_right)).mp
      (.axC ((L.mem_extSet_C_iff).mpr hL) _ _ _)
  | impOrIntro hL _ _ ih₀ ih₁ =>
    exact ((ih₀.mono Set.subset_union_left).andIntro
      (ih₁.mono Set.subset_union_right)).mp
      (.axD ((L.mem_extSet_D_iff).mpr hL) _ _ _)
  | impTrIntro hL _ _ ih₀ ih₁ =>
    exact ((ih₀.mono Set.subset_union_left).andIntro
      (ih₁.mono Set.subset_union_right)).mp
      (.axI ((L.mem_extSet_I_iff).mpr hL) _ _ _)

/-- Soundness of the natural deduction system `NatDedProves L` relative to
`HilbertProves L.extSet`. -/
theorem natDedProves_to_hilbertProves {P : Type u} {L : SubintLogic}
    {Γ : Set (IntFormula P)} {A : IntFormula P} (h : NatDedProves L Γ A) :
    HilbertProves L.extSet Γ A :=
  let ⟨_, hΔ, ⟨d⟩⟩ := h; (natDedDeriv_to_hilbertProves d).mono hΔ

/-- Unified local equivalence between natural deduction `NatDedProves L` and the Hilbert calculus
`HilbertProves L.extSet` for every subintuitionistic logic `L : SubintLogic`. -/
theorem natDedProves_iff_hilbertProves {P : Type u} (L : SubintLogic)
    (Γ : Set (IntFormula P)) (A : IntFormula P) :
    NatDedProves L Γ A ↔ HilbertProves L.extSet Γ A :=
  ⟨natDedProves_to_hilbertProves, hilbertProves_to_natDedProves⟩

/-- Unified theorem equivalence between `NatDedClosed L` and `HilbertClosed L.extSet` for every
`L : SubintLogic`. -/
theorem natDedClosed_iff_hilbertClosed {P : Type u} (L : SubintLogic) (A : IntFormula P) :
    NatDedClosed L A ↔ HilbertClosed L.extSet A :=
  natDedProves_iff_hilbertProves L ∅ A

/-! ### Explicit Section 3 Equivalence Theorems for Each Logic -/

section Section3Theorems
variable {P : Type u}

/-- Hilbert-to-natural-deduction soundness for `WF`: `Γ ⊢_{H WF} A` implies `Γ ⊢_{N WF} A`. -/
theorem hilbertProves_WF_to_natDedProves {Γ : Set (IntFormula P)} {A : IntFormula P}
    (h : HilbertProves extWF Γ A) : NatDedProves .WF Γ A :=
  hilbertProves_to_natDedProves h

/-- Natural-deduction-to-Hilbert soundness for `WF`: `Γ ⊢_{N WF} A` implies `Γ ⊢_{H WF} A`. -/
theorem natDedProves_WF_to_hilbertProves {Γ : Set (IntFormula P)} {A : IntFormula P}
    (h : NatDedProves .WF Γ A) : HilbertProves extWF Γ A :=
  natDedProves_to_hilbertProves h

/-- Hilbert-to-natural-deduction soundness for `WF_N`: `Γ ⊢_{H WF_N} A` implies
`Γ ⊢_{N WF_N} A`. -/
theorem hilbertProves_WFN_to_natDedProves {Γ : Set (IntFormula P)} {A : IntFormula P}
    (h : HilbertProves extWFN Γ A) : NatDedProves .WFN Γ A :=
  hilbertProves_to_natDedProves h

/-- Natural-deduction-to-Hilbert soundness for `WF_N`: `Γ ⊢_{N WF_N} A` implies
`Γ ⊢_{H WF_N} A`. -/
theorem natDedProves_WFN_to_hilbertProves {Γ : Set (IntFormula P)} {A : IntFormula P}
    (h : NatDedProves .WFN Γ A) : HilbertProves extWFN Γ A :=
  natDedProves_to_hilbertProves h

/-- Hilbert-to-natural-deduction soundness for `WF_{N_2}`: `Γ ⊢_{H WF_{N_2}} A` implies
`Γ ⊢_{N WF_{N_2}} A`. -/
theorem hilbertProves_WFN2_to_natDedProves {Γ : Set (IntFormula P)} {A : IntFormula P}
    (h : HilbertProves extWFN2 Γ A) : NatDedProves .WFN2 Γ A :=
  hilbertProves_to_natDedProves h

/-- Natural-deduction-to-Hilbert soundness for `WF_{N_2}`: `Γ ⊢_{N WF_{N_2}} A` implies
`Γ ⊢_{H WF_{N_2}} A`. -/
theorem natDedProves_WFN2_to_hilbertProves {Γ : Set (IntFormula P)} {A : IntFormula P}
    (h : NatDedProves .WFN2 Γ A) : HilbertProves extWFN2 Γ A :=
  natDedProves_to_hilbertProves h

/-- Hilbert-to-natural-deduction soundness for `WF\widehat{C}`: `Γ ⊢_{H WF\widehat{C}} A` implies
`Γ ⊢_{N WF\widehat{C}} A`. -/
theorem hilbertProves_WFHatC_to_natDedProves {Γ : Set (IntFormula P)} {A : IntFormula P}
    (h : HilbertProves extWFHatC Γ A) : NatDedProves .WFHatC Γ A :=
  hilbertProves_to_natDedProves h

/-- Natural-deduction-to-Hilbert soundness for `WF\widehat{C}`: `Γ ⊢_{N WF\widehat{C}} A` implies
`Γ ⊢_{H WF\widehat{C}} A`. -/
theorem natDedProves_WFHatC_to_hilbertProves {Γ : Set (IntFormula P)} {A : IntFormula P}
    (h : NatDedProves .WFHatC Γ A) : HilbertProves extWFHatC Γ A :=
  natDedProves_to_hilbertProves h

/-- Hilbert-to-natural-deduction soundness for `WF\widehat{D}`: `Γ ⊢_{H WF\widehat{D}} A` implies
`Γ ⊢_{N WF\widehat{D}} A`. -/
theorem hilbertProves_WFHatD_to_natDedProves {Γ : Set (IntFormula P)} {A : IntFormula P}
    (h : HilbertProves extWFHatD Γ A) : NatDedProves .WFHatD Γ A :=
  hilbertProves_to_natDedProves h

/-- Natural-deduction-to-Hilbert soundness for `WF\widehat{D}`: `Γ ⊢_{N WF\widehat{D}} A` implies
`Γ ⊢_{H WF\widehat{D}} A`. -/
theorem natDedProves_WFHatD_to_hilbertProves {Γ : Set (IntFormula P)} {A : IntFormula P}
    (h : NatDedProves .WFHatD Γ A) : HilbertProves extWFHatD Γ A :=
  natDedProves_to_hilbertProves h

/-- Hilbert-to-natural-deduction soundness for `WFC`: `Γ ⊢_{H WFC} A` implies
`Γ ⊢_{N WFC} A`. -/
theorem hilbertProves_WFC_to_natDedProves {Γ : Set (IntFormula P)} {A : IntFormula P}
    (h : HilbertProves extWFC Γ A) : NatDedProves .WFC Γ A :=
  hilbertProves_to_natDedProves h

/-- Natural-deduction-to-Hilbert soundness for `WFC`: `Γ ⊢_{N WFC} A` implies
`Γ ⊢_{H WFC} A`. -/
theorem natDedProves_WFC_to_hilbertProves {Γ : Set (IntFormula P)} {A : IntFormula P}
    (h : NatDedProves .WFC Γ A) : HilbertProves extWFC Γ A :=
  natDedProves_to_hilbertProves h

/-- Hilbert-to-natural-deduction soundness for `WFD`: `Γ ⊢_{H WFD} A` implies
`Γ ⊢_{N WFD} A`. -/
theorem hilbertProves_WFD_to_natDedProves {Γ : Set (IntFormula P)} {A : IntFormula P}
    (h : HilbertProves extWFD Γ A) : NatDedProves .WFD Γ A :=
  hilbertProves_to_natDedProves h

/-- Natural-deduction-to-Hilbert soundness for `WFD`: `Γ ⊢_{N WFD} A` implies
`Γ ⊢_{H WFD} A`. -/
theorem natDedProves_WFD_to_hilbertProves {Γ : Set (IntFormula P)} {A : IntFormula P}
    (h : NatDedProves .WFD Γ A) : HilbertProves extWFD Γ A :=
  natDedProves_to_hilbertProves h

/-- Hilbert-to-natural-deduction soundness for `WFI`: `Γ ⊢_{H WFI} A` implies
`Γ ⊢_{N WFI} A`. -/
theorem hilbertProves_WFI_to_natDedProves {Γ : Set (IntFormula P)} {A : IntFormula P}
    (h : HilbertProves extWFI Γ A) : NatDedProves .WFI Γ A :=
  hilbertProves_to_natDedProves h

/-- Natural-deduction-to-Hilbert soundness for `WFI`: `Γ ⊢_{N WFI} A` implies
`Γ ⊢_{H WFI} A`. -/
theorem natDedProves_WFI_to_hilbertProves {Γ : Set (IntFormula P)} {A : IntFormula P}
    (h : NatDedProves .WFI Γ A) : HilbertProves extWFI Γ A :=
  natDedProves_to_hilbertProves h

/-- Equivalence of natural deduction and Hilbert provability for Corsi's logic `F`:
`Γ ⊢_{N F} E` if and only if `Γ ⊢_{H F} E`. -/
theorem natDedProves_F_iff_hilbertProves (Γ : Set (IntFormula P)) (E : IntFormula P) :
    NatDedProves .F Γ E ↔ HilbertProves extF Γ E :=
  natDedProves_iff_hilbertProves .F Γ E

/-! ### Counterexamples Separating `WF_{N_2}` from `WF_N` and `WFC` from `WFD` -/

/-- Counterexample showing `NatDedClosed .WFN2` strictly exceeds `HilbertClosed extWFN`: for
pairwise distinct `p, q, r : P`, `(var p → var q) → (var p ∧ var r → var q)` is provable in
`NatDedClosed .WFN2` but not in `HilbertClosed extWFN`. -/
theorem exists_natDedClosed_WFN2_not_hilbertClosed_WFN {p q r : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ A : IntFormula P, NatDedClosed .WFN2 A ∧ ¬ HilbertClosed extWFN A :=
  ⟨((IntFormula.var p).imp (.var q)).imp (((IntFormula.var p).and (.var r)).imp (.var q)),
    hilbertProves_WFN2_to_natDedProves
      (hilbertClosed_extWFN2_imp_and_left (.var p) (.var q) (.var r)),
    not_hilbertClosed_extWFN_imp_and_left hpq hpr hqr⟩

/-- Counterexample showing `NatDedClosed .WFC` is not contained in `HilbertClosed extWFD`: for
`p ≠ q`, `axiomCSchema (var p) (var p) (var q)` is provable in `NatDedClosed .WFC` but not in
`HilbertClosed extWFD`. -/
theorem exists_natDedClosed_WFC_not_hilbertClosed_WFD {p q : P} (hpq : p ≠ q) :
    ∃ A : IntFormula P, NatDedClosed .WFC A ∧ ¬ HilbertClosed extWFD A :=
  ⟨axiomCSchema (.var p) (.var p) (.var q),
    hilbertProves_WFC_to_natDedProves (HilbertClosed.axC rfl (.var p) (.var p) (.var q)),
    not_hilbertClosed_extWFD_axiomC hpq⟩

end Section3Theorems

end Papers.arxiv_2412_00459
