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

public import PaperLib.Logic.Intuitionistic.Lindenbaum

import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic

/-!
# Natural Deduction Systems and Syntactic Proof Theory for Weak Subintuitionistic Logics

Natural deduction proof systems, capture-avoiding assumption substitution, classical Boolean
soundness and consistency, and proof-theoretic normalization invariants (normality, cut formulas,
logical depth, formula rank, and cut rank) for the nine weak subintuitionistic logics
`WF`, `WF_N`, `WF_{N_2}`, `WF\widehat{C}`, `WF\widehat{D}`, `WFC`, `WFD`, `WFI`, and `F` over an
arbitrary universe-polymorphic propositional variable carrier `P : Type u`, formalized under
standard Lean axioms (see `Papers.arxiv_2412_00459.Segments` for Definition 4.4 segments).

## Main declarations

- `Papers.arxiv_2412_00459.SubintLogic` and rule-availability predicates
  `SubintLogic.hasImpCongr`, `SubintLogic.hasImpN`, `SubintLogic.hasImpN2`,
  `SubintLogic.hasImpHatC`, `SubintLogic.hasImpHatD`, `SubintLogic.hasImpAnd`,
  `SubintLogic.hasImpOr`, `SubintLogic.hasImpTr`.
- `Papers.arxiv_2412_00459.NatDedDeriv`, `Papers.arxiv_2412_00459.NatDedTree`,
  `Papers.arxiv_2412_00459.NatDedProves`, `Papers.arxiv_2412_00459.NatDedClosed`,
  `Papers.arxiv_2412_00459.NatDedDeriv.subst`,
  `Papers.arxiv_2412_00459.NatDedProves.iff_exists_finset_subset`.
- `Papers.arxiv_2412_00459.boolEval`, `Papers.arxiv_2412_00459.NatDedDeriv.boolEval_eq_true`,
  `Papers.arxiv_2412_00459.not_natDedClosed_bot`,
  `Papers.arxiv_2412_00459.instIsEmptyNatDedDerivBot`.
- `Papers.arxiv_2412_00459.NatDedDeriv.IsAssumptionOrNonOrElim`,
  `Papers.arxiv_2412_00459.NatDedDeriv.IsNormal`,
  `Papers.arxiv_2412_00459.NatDedDeriv.IsIntroOrOrElim`,
  `Papers.arxiv_2412_00459.NatDedDeriv.cutFormulas`,
  `Papers.arxiv_2412_00459.logicalDepth`, `Papers.arxiv_2412_00459.formulaRank`,
  `Papers.arxiv_2412_00459.NatDedDeriv.cutRank`.

## Source correspondence

- `Final-natural_deduction.tex` (Section 3, Definition 3.1,
  lines 182–193): `NatDedProves`, `NatDedClosed`, `natDedClosed_iff_nonempty`.
- `Final-natural_deduction.tex` (Subsections 3.1–3.9,
  Definition 3.2 and Figure 2, lines 194–325 and 484–778): `SubintLogic`, `NatDedDeriv`, and rule
  predicates `SubintLogic.hasImpCongr`, `SubintLogic.hasImpN`, `SubintLogic.hasImpN2`,
  `SubintLogic.hasImpHatC`, `SubintLogic.hasImpHatD`, `SubintLogic.hasImpAnd`,
  `SubintLogic.hasImpOr`, `SubintLogic.hasImpTr`.
- `Final-natural_deduction.tex` (Section 4, Definitions 4.1–4.3,
  lines 786–804): `NatDedDeriv.IsAssumptionOrNonOrElim`, `NatDedDeriv.IsNormal`,
  `NatDedDeriv.IsIntroOrOrElim`, `NatDedDeriv.cutFormulas`, `logicalDepth`, `formulaRank`,
  `NatDedDeriv.cutRank`. (Definition 4.4 segments are formalized in `Segments.lean`.)

## Formalization Notes

- In `arXiv:2412.00459v1`, Figure 2 (line 222), the disjunction introduction rule schema
  `(\vee I)_i` (`i \in \{1, 2\}`) prints `A_1 \wedge A_2` below the inference line; `orIntroLeft`
  and `orIntroRight` use the intended disjunction `A.or B`.
- In `arXiv:2412.00459v1`, Subsection 3.2 (lines 486–512), the rule display for `(\to_N I)` lists
  only `[D]` above `\mathcal{D}_1` and `[B]` above `\mathcal{D}_3`, whereas the derivation of
  rule `N` in the proof of Theorem 3.5 (lines 521–523) discharges both `[A]` and `[D]` in
  `\mathcal{D}_1` and discharges both `[C]` and `[B]` in `\mathcal{D}_3`. Analogously, in
  Subsection 3.3 (lines 543–560), deriving rule `N_2` via `(\to_{N_2} I)` discharges both `[C]`
  and `[B]` in `\mathcal{D}_1`. Accordingly, `impIntroN` permits `Δ₁ ⊆ {A, D}` and `Δ₃ ⊆ {C, B}`,
  and `impIntroN2` permits `Δ₁ ⊆ {C, B}`.
- In `arXiv:2412.00459v1`, Section 4, Definitions 4.1 and 4.2 (lines 788–794), an elimination rule
  whose major premise is derived by `(\bot)` (`botElim`) is neither normal nor counted as a cut
  formula when `(\bot)` is permitted at compound conclusions; `IsNormal.cutFormulas_eq_nil` holds
  unconditionally and its converse is characterized via `NatDedDeriv.NoMajorBotElim`.
-/

@[expose] public section

namespace Papers.arxiv_2412_00459

universe u v

/-! ### The Nine Weak Subintuitionistic Logics and Rule-Availability Predicates -/

/-- Enumeration of the nine weak subintuitionistic logics admitting natural deduction calculi:
`WF`, `WF_N`, `WF_{N_2}`, `WF\widehat{C}`, `WF\widehat{D}`, `WFC`, `WFD`, `WFI`, and `F`. -/
inductive SubintLogic : Type where
  /-- Basic weak subintuitionistic logic `\mathsf{WF}`. -/
  | WF : SubintLogic
  /-- Extension `\mathsf{WF_N}` replacing congruence implication rules by `(\to_N I)`. -/
  | WFN : SubintLogic
  /-- Extension `\mathsf{WF_{N_2}}` replacing congruence implication rules by `(\to_{N_2} I)`. -/
  | WFN2 : SubintLogic
  /-- Extension `\mathsf{WF\widehat{C}}` adding `(\to_{\hat{\wedge}} I)` to `\mathsf{WF}`. -/
  | WFHatC : SubintLogic
  /-- Extension `\mathsf{WF\widehat{D}}` adding `(\to_{\hat{\vee}} I)` to `\mathsf{WF}`. -/
  | WFHatD : SubintLogic
  /-- Extension `\mathsf{WFC}` adding `(\to_{\wedge} I)` to `\mathsf{WF}`. -/
  | WFC : SubintLogic
  /-- Extension `\mathsf{WFD}` adding `(\to_{\vee} I)` to `\mathsf{WF}`. -/
  | WFD : SubintLogic
  /-- Extension `\mathsf{WFI}` replacing congruence implication rules by `(\to_{tr} I)`. -/
  | WFI : SubintLogic
  /-- Corsi's subintuitionistic logic `\mathsf{F}` combining `\mathsf{WFI}` with
  `(\to_{\wedge} I)` and `(\to_{\vee} I)`. -/
  | F : SubintLogic
  deriving DecidableEq

namespace SubintLogic
/-- Default inhabitant `SubintLogic.WF`. -/
instance instInhabited : Inhabited SubintLogic := ⟨.WF⟩
/-- `SubintLogic` has distinct logics `WF` and `F`. -/
instance instNontrivial : Nontrivial SubintLogic := ⟨⟨.WF, .F, nofun⟩⟩
/-- Availability of congruence implication rules `(\to I_1)` and `(\to I_2)`: active in `WF`,
`WFHatC`, `WFHatD`, `WFC`, `WFD`, and `false` in `WFN`, `WFN2`, `WFI`, `F`. -/
def hasImpCongr : SubintLogic → Bool
  | .WF | .WFHatC | .WFHatD | .WFC | .WFD => true
  | .WFN | .WFN2 | .WFI | .F => false
/-- Availability of the four-premise neighborhood implication rule `(\to_N I)`. -/
def hasImpN (L : SubintLogic) : Bool := L == .WFN
/-- Availability of the two-premise neighborhood implication rule `(\to_{N_2} I)`. -/
def hasImpN2 (L : SubintLogic) : Bool := L == .WFN2
/-- Availability of the right-monotone implication rule `(\to_{\hat{\wedge}} I)`. -/
def hasImpHatC (L : SubintLogic) : Bool := L == .WFHatC
/-- Availability of the left-antitone implication rule `(\to_{\hat{\vee}} I)`. -/
def hasImpHatD (L : SubintLogic) : Bool := L == .WFHatD
/-- Availability of the conjunctive consequent rule `(\to_{\wedge} I)`. -/
def hasImpAnd (L : SubintLogic) : Bool := L == .WFC || L == .F
/-- Availability of the disjunctive antecedent rule `(\to_{\vee} I)`. -/
def hasImpOr (L : SubintLogic) : Bool := L == .WFD || L == .F
/-- Availability of the transitive implication rule `(\to_{tr} I)`. -/
def hasImpTr (L : SubintLogic) : Bool := L == .WFI || L == .F
/-- Evaluation of `hasImpCongr` on `WF`. -/
@[simp, grind =] lemma hasImpCongr_WF : WF.hasImpCongr = true := rfl
/-- Evaluation of `hasImpCongr` on `WFN`. -/
@[simp, grind =] lemma hasImpCongr_WFN : WFN.hasImpCongr = false := rfl
/-- Evaluation of `hasImpCongr` on `WFN2`. -/
@[simp, grind =] lemma hasImpCongr_WFN2 : WFN2.hasImpCongr = false := rfl
/-- Evaluation of `hasImpCongr` on `WFHatC`. -/
@[simp, grind =] lemma hasImpCongr_WFHatC : WFHatC.hasImpCongr = true := rfl
/-- Evaluation of `hasImpCongr` on `WFHatD`. -/
@[simp, grind =] lemma hasImpCongr_WFHatD : WFHatD.hasImpCongr = true := rfl
/-- Evaluation of `hasImpCongr` on `WFC`. -/
@[simp, grind =] lemma hasImpCongr_WFC : WFC.hasImpCongr = true := rfl
/-- Evaluation of `hasImpCongr` on `WFD`. -/
@[simp, grind =] lemma hasImpCongr_WFD : WFD.hasImpCongr = true := rfl
/-- Evaluation of `hasImpCongr` on `WFI`. -/
@[simp, grind =] lemma hasImpCongr_WFI : WFI.hasImpCongr = false := rfl
/-- Evaluation of `hasImpCongr` on `F`. -/
@[simp, grind =] lemma hasImpCongr_F : F.hasImpCongr = false := rfl
/-- Evaluation of `hasImpN` on `WF`. -/
@[simp, grind =] lemma hasImpN_WF : WF.hasImpN = false := rfl
/-- Evaluation of `hasImpN` on `WFN`. -/
@[simp, grind =] lemma hasImpN_WFN : WFN.hasImpN = true := rfl
/-- Evaluation of `hasImpN` on `WFN2`. -/
@[simp, grind =] lemma hasImpN_WFN2 : WFN2.hasImpN = false := rfl
/-- Evaluation of `hasImpN` on `WFHatC`. -/
@[simp, grind =] lemma hasImpN_WFHatC : WFHatC.hasImpN = false := rfl
/-- Evaluation of `hasImpN` on `WFHatD`. -/
@[simp, grind =] lemma hasImpN_WFHatD : WFHatD.hasImpN = false := rfl
/-- Evaluation of `hasImpN` on `WFC`. -/
@[simp, grind =] lemma hasImpN_WFC : WFC.hasImpN = false := rfl
/-- Evaluation of `hasImpN` on `WFD`. -/
@[simp, grind =] lemma hasImpN_WFD : WFD.hasImpN = false := rfl
/-- Evaluation of `hasImpN` on `WFI`. -/
@[simp, grind =] lemma hasImpN_WFI : WFI.hasImpN = false := rfl
/-- Evaluation of `hasImpN` on `F`. -/
@[simp, grind =] lemma hasImpN_F : F.hasImpN = false := rfl
/-- Evaluation of `hasImpN2` on `WF`. -/
@[simp, grind =] lemma hasImpN2_WF : WF.hasImpN2 = false := rfl
/-- Evaluation of `hasImpN2` on `WFN`. -/
@[simp, grind =] lemma hasImpN2_WFN : WFN.hasImpN2 = false := rfl
/-- Evaluation of `hasImpN2` on `WFN2`. -/
@[simp, grind =] lemma hasImpN2_WFN2 : WFN2.hasImpN2 = true := rfl
/-- Evaluation of `hasImpN2` on `WFHatC`. -/
@[simp, grind =] lemma hasImpN2_WFHatC : WFHatC.hasImpN2 = false := rfl
/-- Evaluation of `hasImpN2` on `WFHatD`. -/
@[simp, grind =] lemma hasImpN2_WFHatD : WFHatD.hasImpN2 = false := rfl
/-- Evaluation of `hasImpN2` on `WFC`. -/
@[simp, grind =] lemma hasImpN2_WFC : WFC.hasImpN2 = false := rfl
/-- Evaluation of `hasImpN2` on `WFD`. -/
@[simp, grind =] lemma hasImpN2_WFD : WFD.hasImpN2 = false := rfl
/-- Evaluation of `hasImpN2` on `WFI`. -/
@[simp, grind =] lemma hasImpN2_WFI : WFI.hasImpN2 = false := rfl
/-- Evaluation of `hasImpN2` on `F`. -/
@[simp, grind =] lemma hasImpN2_F : F.hasImpN2 = false := rfl
/-- Evaluation of `hasImpHatC` on `WF`. -/
@[simp, grind =] lemma hasImpHatC_WF : WF.hasImpHatC = false := rfl
/-- Evaluation of `hasImpHatC` on `WFN`. -/
@[simp, grind =] lemma hasImpHatC_WFN : WFN.hasImpHatC = false := rfl
/-- Evaluation of `hasImpHatC` on `WFN2`. -/
@[simp, grind =] lemma hasImpHatC_WFN2 : WFN2.hasImpHatC = false := rfl
/-- Evaluation of `hasImpHatC` on `WFHatC`. -/
@[simp, grind =] lemma hasImpHatC_WFHatC : WFHatC.hasImpHatC = true := rfl
/-- Evaluation of `hasImpHatC` on `WFHatD`. -/
@[simp, grind =] lemma hasImpHatC_WFHatD : WFHatD.hasImpHatC = false := rfl
/-- Evaluation of `hasImpHatC` on `WFC`. -/
@[simp, grind =] lemma hasImpHatC_WFC : WFC.hasImpHatC = false := rfl
/-- Evaluation of `hasImpHatC` on `WFD`. -/
@[simp, grind =] lemma hasImpHatC_WFD : WFD.hasImpHatC = false := rfl
/-- Evaluation of `hasImpHatC` on `WFI`. -/
@[simp, grind =] lemma hasImpHatC_WFI : WFI.hasImpHatC = false := rfl
/-- Evaluation of `hasImpHatC` on `F`. -/
@[simp, grind =] lemma hasImpHatC_F : F.hasImpHatC = false := rfl
/-- Evaluation of `hasImpHatD` on `WF`. -/
@[simp, grind =] lemma hasImpHatD_WF : WF.hasImpHatD = false := rfl
/-- Evaluation of `hasImpHatD` on `WFN`. -/
@[simp, grind =] lemma hasImpHatD_WFN : WFN.hasImpHatD = false := rfl
/-- Evaluation of `hasImpHatD` on `WFN2`. -/
@[simp, grind =] lemma hasImpHatD_WFN2 : WFN2.hasImpHatD = false := rfl
/-- Evaluation of `hasImpHatD` on `WFHatC`. -/
@[simp, grind =] lemma hasImpHatD_WFHatC : WFHatC.hasImpHatD = false := rfl
/-- Evaluation of `hasImpHatD` on `WFHatD`. -/
@[simp, grind =] lemma hasImpHatD_WFHatD : WFHatD.hasImpHatD = true := rfl
/-- Evaluation of `hasImpHatD` on `WFC`. -/
@[simp, grind =] lemma hasImpHatD_WFC : WFC.hasImpHatD = false := rfl
/-- Evaluation of `hasImpHatD` on `WFD`. -/
@[simp, grind =] lemma hasImpHatD_WFD : WFD.hasImpHatD = false := rfl
/-- Evaluation of `hasImpHatD` on `WFI`. -/
@[simp, grind =] lemma hasImpHatD_WFI : WFI.hasImpHatD = false := rfl
/-- Evaluation of `hasImpHatD` on `F`. -/
@[simp, grind =] lemma hasImpHatD_F : F.hasImpHatD = false := rfl
/-- Evaluation of `hasImpAnd` on `WF`. -/
@[simp, grind =] lemma hasImpAnd_WF : WF.hasImpAnd = false := rfl
/-- Evaluation of `hasImpAnd` on `WFN`. -/
@[simp, grind =] lemma hasImpAnd_WFN : WFN.hasImpAnd = false := rfl
/-- Evaluation of `hasImpAnd` on `WFN2`. -/
@[simp, grind =] lemma hasImpAnd_WFN2 : WFN2.hasImpAnd = false := rfl
/-- Evaluation of `hasImpAnd` on `WFHatC`. -/
@[simp, grind =] lemma hasImpAnd_WFHatC : WFHatC.hasImpAnd = false := rfl
/-- Evaluation of `hasImpAnd` on `WFHatD`. -/
@[simp, grind =] lemma hasImpAnd_WFHatD : WFHatD.hasImpAnd = false := rfl
/-- Evaluation of `hasImpAnd` on `WFC`. -/
@[simp, grind =] lemma hasImpAnd_WFC : WFC.hasImpAnd = true := rfl
/-- Evaluation of `hasImpAnd` on `WFD`. -/
@[simp, grind =] lemma hasImpAnd_WFD : WFD.hasImpAnd = false := rfl
/-- Evaluation of `hasImpAnd` on `WFI`. -/
@[simp, grind =] lemma hasImpAnd_WFI : WFI.hasImpAnd = false := rfl
/-- Evaluation of `hasImpAnd` on `F`. -/
@[simp, grind =] lemma hasImpAnd_F : F.hasImpAnd = true := rfl
/-- Evaluation of `hasImpOr` on `WF`. -/
@[simp, grind =] lemma hasImpOr_WF : WF.hasImpOr = false := rfl
/-- Evaluation of `hasImpOr` on `WFN`. -/
@[simp, grind =] lemma hasImpOr_WFN : WFN.hasImpOr = false := rfl
/-- Evaluation of `hasImpOr` on `WFN2`. -/
@[simp, grind =] lemma hasImpOr_WFN2 : WFN2.hasImpOr = false := rfl
/-- Evaluation of `hasImpOr` on `WFHatC`. -/
@[simp, grind =] lemma hasImpOr_WFHatC : WFHatC.hasImpOr = false := rfl
/-- Evaluation of `hasImpOr` on `WFHatD`. -/
@[simp, grind =] lemma hasImpOr_WFHatD : WFHatD.hasImpOr = false := rfl
/-- Evaluation of `hasImpOr` on `WFC`. -/
@[simp, grind =] lemma hasImpOr_WFC : WFC.hasImpOr = false := rfl
/-- Evaluation of `hasImpOr` on `WFD`. -/
@[simp, grind =] lemma hasImpOr_WFD : WFD.hasImpOr = true := rfl
/-- Evaluation of `hasImpOr` on `WFI`. -/
@[simp, grind =] lemma hasImpOr_WFI : WFI.hasImpOr = false := rfl
/-- Evaluation of `hasImpOr` on `F`. -/
@[simp, grind =] lemma hasImpOr_F : F.hasImpOr = true := rfl
/-- Evaluation of `hasImpTr` on `WF`. -/
@[simp, grind =] lemma hasImpTr_WF : WF.hasImpTr = false := rfl
/-- Evaluation of `hasImpTr` on `WFN`. -/
@[simp, grind =] lemma hasImpTr_WFN : WFN.hasImpTr = false := rfl
/-- Evaluation of `hasImpTr` on `WFN2`. -/
@[simp, grind =] lemma hasImpTr_WFN2 : WFN2.hasImpTr = false := rfl
/-- Evaluation of `hasImpTr` on `WFHatC`. -/
@[simp, grind =] lemma hasImpTr_WFHatC : WFHatC.hasImpTr = false := rfl
/-- Evaluation of `hasImpTr` on `WFHatD`. -/
@[simp, grind =] lemma hasImpTr_WFHatD : WFHatD.hasImpTr = false := rfl
/-- Evaluation of `hasImpTr` on `WFC`. -/
@[simp, grind =] lemma hasImpTr_WFC : WFC.hasImpTr = false := rfl
/-- Evaluation of `hasImpTr` on `WFD`. -/
@[simp, grind =] lemma hasImpTr_WFD : WFD.hasImpTr = false := rfl
/-- Evaluation of `hasImpTr` on `WFI`. -/
@[simp, grind =] lemma hasImpTr_WFI : WFI.hasImpTr = true := rfl
/-- Evaluation of `hasImpTr` on `F`. -/
@[simp, grind =] lemma hasImpTr_F : F.hasImpTr = true := rfl
end SubintLogic

/-! ### Natural Deduction Derivation Trees, Provability, and Substitution -/

/-- Natural deduction derivation trees `NatDedDeriv L Δ A` for subintuitionistic logic `L`,
indexed by the exact set `Δ : Set (IntFormula P)` of uncancelled (open) assumptions and conclusion
formula `A : IntFormula P`. -/
inductive NatDedDeriv {P : Type u} (L : SubintLogic) :
    Set (IntFormula P) → IntFormula P → Type u where
  /-- Uncancelled single-formula assumption `A`. -/
  | hyp (A : IntFormula P) : NatDedDeriv L {A} A
  /-- Conjunction introduction `(\wedge I)`. -/
  | andIntro {Δ₁ Δ₂ : Set (IntFormula P)} {A B : IntFormula P} :
      NatDedDeriv L Δ₁ A → NatDedDeriv L Δ₂ B → NatDedDeriv L (Δ₁ ∪ Δ₂) (A.and B)
  /-- Left conjunction elimination `(\wedge E)_1`. -/
  | andElimLeft {Δ : Set (IntFormula P)} {A B : IntFormula P}
      (maj : NatDedDeriv L Δ (A.and B)) : NatDedDeriv L Δ A
  /-- Right conjunction elimination `(\wedge E)_2`. -/
  | andElimRight {Δ : Set (IntFormula P)} {A B : IntFormula P}
      (maj : NatDedDeriv L Δ (A.and B)) : NatDedDeriv L Δ B
  /-- Left disjunction introduction `(\vee I)_1`. -/
  | orIntroLeft {Δ : Set (IntFormula P)} {A : IntFormula P} (B : IntFormula P) :
      NatDedDeriv L Δ A → NatDedDeriv L Δ (A.or B)
  /-- Right disjunction introduction `(\vee I)_2`. -/
  | orIntroRight {Δ : Set (IntFormula P)} (A : IntFormula P) {B : IntFormula P} :
      NatDedDeriv L Δ B → NatDedDeriv L Δ (A.or B)
  /-- Disjunction elimination `(\vee E)`, discharging `A` in `min₁` and `B` in `min₂`. -/
  | orElim {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)} {A B C : IntFormula P}
      (maj : NatDedDeriv L Δ₀ (A.or B)) (min₁ : NatDedDeriv L Δ₁ C)
      (min₂ : NatDedDeriv L Δ₂ C) : NatDedDeriv L (Δ₀ ∪ (Δ₁ \ {A}) ∪ (Δ₂ \ {B})) C
  /-- Ex falso quodlibet `(\bot)`. -/
  | botElim {Δ : Set (IntFormula P)} (A : IntFormula P) :
      NatDedDeriv L Δ .bot → NatDedDeriv L Δ A
  /-- Restricted implication introduction `(\to I)` discharging sole assumption `A`. -/
  | impIntro {Δ : Set (IntFormula P)} (A : IntFormula P) {B : IntFormula P}
      (d : NatDedDeriv L Δ B) (h : Δ ⊆ {A}) : NatDedDeriv L ∅ (A.imp B)
  /-- Restricted implication elimination `(\to E)` with closed major premise `A \to B`. -/
  | impElim {Δ : Set (IntFormula P)} {A B : IntFormula P}
      (maj : NatDedDeriv L ∅ (A.imp B)) (min : NatDedDeriv L Δ A) : NatDedDeriv L Δ B
  /-- Right-congruence implication introduction `(\to I_1)` discharging `B` and `D`. -/
  | impIntro1 (hL : L.hasImpCongr = true) (A : IntFormula P) {B D : IntFormula P}
      {Δ₁ Δ₂ : Set (IntFormula P)} (d₁ : NatDedDeriv L Δ₁ D) (d₂ : NatDedDeriv L Δ₂ B)
      (h₁ : Δ₁ ⊆ {B}) (h₂ : Δ₂ ⊆ {D}) : NatDedDeriv L ∅ ((A.imp B).imp (A.imp D))
  /-- Left-congruence implication introduction `(\to I_2)` discharging `B` and `D`. -/
  | impIntro2 (hL : L.hasImpCongr = true) (A : IntFormula P) {B D : IntFormula P}
      {Δ₁ Δ₂ : Set (IntFormula P)} (d₁ : NatDedDeriv L Δ₁ D) (d₂ : NatDedDeriv L Δ₂ B)
      (h₁ : Δ₁ ⊆ {B}) (h₂ : Δ₂ ⊆ {D}) : NatDedDeriv L ∅ ((B.imp A).imp (D.imp A))
  /-- Four-premise neighborhood implication introduction `(\to_N I)` for `\mathsf{WF_N}`. -/
  | impIntroN (hL : L.hasImpN = true) {A B C D : IntFormula P}
      {Δ₀ Δ₁ Δ₂ Δ₃ : Set (IntFormula P)} (d₀ : NatDedDeriv L Δ₀ (C.or B))
      (d₁ : NatDedDeriv L Δ₁ B) (d₂ : NatDedDeriv L Δ₂ (A.or D)) (d₃ : NatDedDeriv L Δ₃ D)
      (h₀ : Δ₀ ⊆ {A}) (h₁ : Δ₁ ⊆ {A, D}) (h₂ : Δ₂ ⊆ {C}) (h₃ : Δ₃ ⊆ {C, B}) :
      NatDedDeriv L ∅ ((A.imp B).imp (C.imp D))
  /-- Two-premise neighborhood implication introduction `(\to_{N_2} I)` for `\mathsf{WF_{N_2}}`. -/
  | impIntroN2 (hL : L.hasImpN2 = true) {A B C D : IntFormula P}
      {Δ₀ Δ₁ : Set (IntFormula P)} (d₀ : NatDedDeriv L Δ₀ (A.or D))
      (d₁ : NatDedDeriv L Δ₁ D) (h₀ : Δ₀ ⊆ {C}) (h₁ : Δ₁ ⊆ {C, B}) :
      NatDedDeriv L ∅ ((A.imp B).imp (C.imp D))
  /-- Right-monotone implication introduction `(\to_{\hat{\wedge}} I)`. -/
  | impIntroHatC (hL : L.hasImpHatC = true) (C : IntFormula P) {A B : IntFormula P}
      {Δ : Set (IntFormula P)} (d : NatDedDeriv L Δ B) (h : Δ ⊆ {A}) :
      NatDedDeriv L ∅ ((C.imp A).imp (C.imp B))
  /-- Left-antitone implication introduction `(\to_{\hat{\vee}} I)` for `\mathsf{WF\widehat{D}}`. -/
  | impIntroHatD (hL : L.hasImpHatD = true) (C : IntFormula P) {A B : IntFormula P}
      {Δ : Set (IntFormula P)} (d : NatDedDeriv L Δ B) (h : Δ ⊆ {A}) :
      NatDedDeriv L ∅ ((B.imp C).imp (A.imp C))
  /-- Conjunctive consequent implication introduction `(\to_{\wedge} I)`. -/
  | impAndIntro (hL : L.hasImpAnd = true) {Δ₀ Δ₁ : Set (IntFormula P)} {A B C : IntFormula P} :
      NatDedDeriv L Δ₀ (A.imp B) → NatDedDeriv L Δ₁ (A.imp C) →
      NatDedDeriv L (Δ₀ ∪ Δ₁) (A.imp (B.and C))
  /-- Disjunctive antecedent implication introduction `(\to_{\vee} I)`. -/
  | impOrIntro (hL : L.hasImpOr = true) {Δ₀ Δ₁ : Set (IntFormula P)} {A B C : IntFormula P} :
      NatDedDeriv L Δ₀ (A.imp C) → NatDedDeriv L Δ₁ (B.imp C) →
      NatDedDeriv L (Δ₀ ∪ Δ₁) ((A.or B).imp C)
  /-- Transitive implication introduction `(\to_{tr} I)`. -/
  | impTrIntro (hL : L.hasImpTr = true) {Δ₀ Δ₁ : Set (IntFormula P)} {A B C : IntFormula P} :
      NatDedDeriv L Δ₀ (A.imp B) → NatDedDeriv L Δ₁ (B.imp C) →
      NatDedDeriv L (Δ₀ ∪ Δ₁) (A.imp C)

/-- Sigma-bundled natural deduction derivation tree `Σ Δ, NatDedDeriv L Δ A` with conclusion `A`. -/
abbrev NatDedTree {P : Type u} (L : SubintLogic) (A : IntFormula P) : Type u :=
  Σ Δ : Set (IntFormula P), NatDedDeriv L Δ A
/-- Natural deduction derivability `Γ ⊢_{NL} A`: existence of a derivation tree of `A` in logic `L`
whose uncancelled assumptions lie in `Γ`. -/
def NatDedProves {P : Type u} (L : SubintLogic) (Γ : Set (IntFormula P)) (A : IntFormula P) :
    Prop :=
  ∃ Δ ⊆ Γ, Nonempty (NatDedDeriv L Δ A)
/-- Definitional unfolding of `NatDedProves`. -/
lemma natDedProves_def {P : Type u} (L : SubintLogic) (Γ : Set (IntFormula P))
    (A : IntFormula P) : NatDedProves L Γ A = (∃ Δ ⊆ Γ, Nonempty (NatDedDeriv L Δ A)) := rfl
/-- Characterization of `NatDedProves L Γ A` via an open-assumption subset `Δ ⊆ Γ`. -/
@[grind =] theorem natDedProves_iff {P : Type u} {L : SubintLogic} {Γ : Set (IntFormula P)}
    {A : IntFormula P} : NatDedProves L Γ A ↔ ∃ Δ ⊆ Γ, Nonempty (NatDedDeriv L Δ A) := Iff.rfl
/-- Natural deduction theoremhood `⊢_{NL} A`, defined as derivability from `∅`. -/
def NatDedClosed {P : Type u} (L : SubintLogic) (A : IntFormula P) : Prop :=
  NatDedProves L ∅ A
/-- Definitional unfolding of `NatDedClosed`. -/
lemma natDedClosed_def {P : Type u} (L : SubintLogic) (A : IntFormula P) :
    NatDedClosed L A = NatDedProves L ∅ A := rfl
/-- Unfolding characterization of `NatDedClosed L A` as `NatDedProves L ∅ A`. -/
theorem natDedClosed_iff {P : Type u} {L : SubintLogic} {A : IntFormula P} :
    NatDedClosed L A ↔ NatDedProves L ∅ A := Iff.rfl
/-- `A` is a theorem of `NL` if and only if `NatDedDeriv L ∅ A` is nonempty. -/
@[simp, grind =] theorem natDedClosed_iff_nonempty {P : Type u} {L : SubintLogic}
    {A : IntFormula P} : NatDedClosed L A ↔ Nonempty (NatDedDeriv L ∅ A) := by
  refine ⟨fun ⟨Δ, hΔ, ⟨d⟩⟩ ↦ ?_, fun h ↦ ⟨∅, Set.Subset.rfl, h⟩⟩
  rw [Set.subset_empty_iff.mp hΔ] at d; exact ⟨d⟩

namespace NatDedDeriv
variable {P : Type u} {L : SubintLogic}
/-- Every derivation `d : NatDedDeriv L Δ A` with `Δ ⊆ Γ` witnesses `NatDedProves L Γ A`. -/
theorem toProves {Δ Γ : Set (IntFormula P)} {A : IntFormula P} (d : NatDedDeriv L Δ A)
    (h : Δ ⊆ Γ) : NatDedProves L Γ A := ⟨Δ, h, ⟨d⟩⟩
/-- Closed derivation witness for `NatDedClosed L A`. -/
theorem toTheorem {A : IntFormula P} (d : NatDedDeriv L ∅ A) : NatDedClosed L A :=
  natDedClosed_iff_nonempty.mpr ⟨d⟩
/-- Every natural deduction derivation tree has a finite set of uncancelled assumptions. -/
theorem exists_finset_eq {Δ : Set (IntFormula P)} {A : IntFormula P} (d : NatDedDeriv L Δ A) :
    ∃ Γ₀ : Finset (IntFormula P), Δ = (↑Γ₀ : Set (IntFormula P)) := by
  classical
  induction d with
  | hyp B => exact ⟨{B}, by simp⟩
  | andIntro _ _ ih₁ ih₂ | impAndIntro _ _ _ ih₁ ih₂
  | impOrIntro _ _ _ ih₁ ih₂ | impTrIntro _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, rfl⟩; rcases ih₂ with ⟨Γ₂, rfl⟩
    exact ⟨Γ₁ ∪ Γ₂, (Finset.coe_union Γ₁ Γ₂).symm⟩
  | andElimLeft _ ih | andElimRight _ ih | orIntroLeft _ _ ih
  | orIntroRight _ _ ih | botElim _ _ ih | impElim _ _ _ ih => exact ih
  | @orElim _ _ _ U V _ _ _ _ ih₀ ih₁ ih₂ =>
    rcases ih₀ with ⟨Γ₀, rfl⟩; rcases ih₁ with ⟨Γ₁, rfl⟩; rcases ih₂ with ⟨Γ₂, rfl⟩
    exact ⟨Γ₀ ∪ Γ₁.erase U ∪ Γ₂.erase V,
      by simp [Finset.coe_union, Finset.coe_erase, Set.union_assoc]⟩
  | impIntro _ _ _ | impIntro1 _ _ _ _ _ _ | impIntro2 _ _ _ _ _ _
  | impIntroN _ _ _ _ _ _ _ _ _ | impIntroN2 _ _ _ _ _
  | impIntroHatC _ _ _ _ | impIntroHatD _ _ _ _ => exact ⟨∅, Finset.coe_empty.symm⟩

private lemma subst_union_sub {Δ₁ Δ₂ Δ₁' Δ₂' Δ_sub : Set (IntFormula P)} {A : IntFormula P}
    (h₁ : Δ₁' ⊆ (Δ₁ \ {A}) ∪ Δ_sub) (h₂ : Δ₂' ⊆ (Δ₂ \ {A}) ∪ Δ_sub) :
    Δ₁' ∪ Δ₂' ⊆ ((Δ₁ ∪ Δ₂) \ {A}) ∪ Δ_sub := by
  rintro x (hx | hx)
  · rcases h₁ hx with ⟨hΔ, hA⟩ | hS
    · exact Set.mem_union_left _ ⟨Set.mem_union_left _ hΔ, hA⟩
    · exact Set.mem_union_right _ hS
  · rcases h₂ hx with ⟨hΔ, hA⟩ | hS
    · exact Set.mem_union_left _ ⟨Set.mem_union_right _ hΔ, hA⟩
    · exact Set.mem_union_right _ hS

/-- Capture-avoiding substitution of a derivation `dSub : NatDedDeriv L Δ_sub A` for open
occurrences of `A` inside `d : NatDedDeriv L Δ B`, leaving closed implication rules and the closed
major premise of `impElim` untouched, and respecting bound assumptions in `orElim`. -/
noncomputable def subst (A : IntFormula P) {Δ_sub : Set (IntFormula P)}
    (dSub : NatDedDeriv L Δ_sub A) {Δ : Set (IntFormula P)} {B : IntFormula P}
    (d : NatDedDeriv L Δ B) :
    Σ Δ' : Set (IntFormula P), PLift (Δ' ⊆ (Δ \ {A}) ∪ Δ_sub) × NatDedDeriv L Δ' B :=
  match d with
  | .hyp X =>
    @dite _ (X = A) (Classical.propDecidable (X = A))
      (fun h ↦ ⟨Δ_sub, ⟨by exact Set.subset_union_right⟩,
        Eq.ndrec (motive := fun Y ↦ NatDedDeriv L Δ_sub Y) dSub h.symm⟩)
      (fun h ↦ ⟨{X}, ⟨by
          intro x hx; rw [Set.mem_singleton_iff.mp hx]
          exact Set.mem_union_left _ ⟨Set.mem_singleton X, h⟩⟩, .hyp X⟩)
  | .andIntro d₁ d₂ =>
    let r₁ := subst A dSub d₁; let r₂ := subst A dSub d₂
    ⟨r₁.1 ∪ r₂.1, ⟨by exact subst_union_sub r₁.2.1.down r₂.2.1.down⟩, .andIntro r₁.2.2 r₂.2.2⟩
  | .andElimLeft maj =>
    let r := subst A dSub maj; ⟨r.1, r.2.1, .andElimLeft r.2.2⟩
  | .andElimRight maj =>
    let r := subst A dSub maj; ⟨r.1, r.2.1, .andElimRight r.2.2⟩
  | .orIntroLeft C d₁ =>
    let r := subst A dSub d₁; ⟨r.1, r.2.1, .orIntroLeft C r.2.2⟩
  | .orIntroRight C d₁ =>
    let r := subst A dSub d₁; ⟨r.1, r.2.1, .orIntroRight C r.2.2⟩
  | @NatDedDeriv.orElim _ _ Δ₀ Δ₁ Δ₂ U V C maj min₁ min₂ =>
    let r₀ := subst A dSub maj
    let r₁ : Σ Δ₁' : Set (IntFormula P),
        PLift (Δ₁' \ {U} ⊆ ((Δ₁ \ {U}) \ {A}) ∪ Δ_sub) × NatDedDeriv L Δ₁' C :=
      @dite _ (U = A) (Classical.propDecidable (U = A))
        (fun hU ↦ ⟨Δ₁, ⟨by subst hU; exact fun x hx ↦ Set.mem_union_left _ ⟨hx, hx.2⟩⟩, min₁⟩)
        (fun _ ↦
          let s₁ := subst A dSub min₁
          ⟨s₁.1, ⟨by
            intro x ⟨hx₁, hxU⟩
            exact (s₁.2.1.down hx₁).elim (fun ⟨hΔ₁, hA⟩ ↦ Set.mem_union_left _ ⟨⟨hΔ₁, hxU⟩, hA⟩)
              (Set.mem_union_right _)⟩, s₁.2.2⟩)
    let r₂ : Σ Δ₂' : Set (IntFormula P),
        PLift (Δ₂' \ {V} ⊆ ((Δ₂ \ {V}) \ {A}) ∪ Δ_sub) × NatDedDeriv L Δ₂' C :=
      @dite _ (V = A) (Classical.propDecidable (V = A))
        (fun hV ↦ ⟨Δ₂, ⟨by subst hV; exact fun x hx ↦ Set.mem_union_left _ ⟨hx, hx.2⟩⟩, min₂⟩)
        (fun _ ↦
          let s₂ := subst A dSub min₂
          ⟨s₂.1, ⟨by
            intro x ⟨hx₂, hxV⟩
            exact (s₂.2.1.down hx₂).elim (fun ⟨hΔ₂, hA⟩ ↦ Set.mem_union_left _ ⟨⟨hΔ₂, hxV⟩, hA⟩)
              (Set.mem_union_right _)⟩, s₂.2.2⟩)
    ⟨r₀.1 ∪ (r₁.1 \ {U}) ∪ (r₂.1 \ {V}),
      ⟨by exact subst_union_sub (subst_union_sub r₀.2.1.down r₁.2.1.down) r₂.2.1.down⟩,
      .orElim r₀.2.2 r₁.2.2 r₂.2.2⟩
  | .botElim C d₁ =>
    let r := subst A dSub d₁; ⟨r.1, r.2.1, .botElim C r.2.2⟩
  | d@(.impIntro _ _ _) => ⟨∅, ⟨by exact Set.empty_subset _⟩, d⟩
  | .impElim maj min =>
    let r := subst A dSub min; ⟨r.1, r.2.1, .impElim maj r.2.2⟩
  | d@(.impIntro1 _ _ _ _ _ _) => ⟨∅, ⟨by exact Set.empty_subset _⟩, d⟩
  | d@(.impIntro2 _ _ _ _ _ _) => ⟨∅, ⟨by exact Set.empty_subset _⟩, d⟩
  | d@(.impIntroN _ _ _ _ _ _ _ _ _) => ⟨∅, ⟨by exact Set.empty_subset _⟩, d⟩
  | d@(.impIntroN2 _ _ _ _ _) => ⟨∅, ⟨by exact Set.empty_subset _⟩, d⟩
  | d@(.impIntroHatC _ _ _ _) => ⟨∅, ⟨by exact Set.empty_subset _⟩, d⟩
  | d@(.impIntroHatD _ _ _ _) => ⟨∅, ⟨by exact Set.empty_subset _⟩, d⟩
  | .impAndIntro hL d₀ d₁ =>
    let r₀ := subst A dSub d₀; let r₁ := subst A dSub d₁
    ⟨r₀.1 ∪ r₁.1, ⟨by exact subst_union_sub r₀.2.1.down r₁.2.1.down⟩,
      .impAndIntro hL r₀.2.2 r₁.2.2⟩
  | .impOrIntro hL d₀ d₁ =>
    let r₀ := subst A dSub d₀; let r₁ := subst A dSub d₁
    ⟨r₀.1 ∪ r₁.1, ⟨by exact subst_union_sub r₀.2.1.down r₁.2.1.down⟩,
      .impOrIntro hL r₀.2.2 r₁.2.2⟩
  | .impTrIntro hL d₀ d₁ =>
    let r₀ := subst A dSub d₀; let r₁ := subst A dSub d₁
    ⟨r₀.1 ∪ r₁.1, ⟨by exact subst_union_sub r₀.2.1.down r₁.2.1.down⟩,
      .impTrIntro hL r₀.2.2 r₁.2.2⟩
end NatDedDeriv

namespace NatDedProves
variable {P : Type u} {L : SubintLogic} {Γ Γ₁ Γ₂ : Set (IntFormula P)} {A B C D : IntFormula P}
/-- Context monotonicity of `NatDedProves` along `Γ₁ ⊆ Γ₂`. -/
theorem mono (hsub : Γ₁ ⊆ Γ₂) (h : NatDedProves L Γ₁ A) : NatDedProves L Γ₂ A :=
  let ⟨Δ, hΔ, hd⟩ := h; ⟨Δ, hΔ.trans hsub, hd⟩
/-- Every theorem `⊢_{NL} A` is derivable from any assumption set `Γ`. -/
theorem of_theorem (h : NatDedClosed L A) : NatDedProves L Γ A := h.mono (Set.empty_subset Γ)
/-- Hypothesis rule for `NatDedProves`: `A ∈ Γ` implies `Γ ⊢_{NL} A`. -/
theorem hyp (h : A ∈ Γ) : NatDedProves L Γ A := ⟨{A}, Set.singleton_subset_iff.mpr h, ⟨.hyp A⟩⟩
/-- Conjunction introduction for `NatDedProves`. -/
theorem andIntro (hA : NatDedProves L Γ A) (hB : NatDedProves L Γ B) :
    NatDedProves L Γ (A.and B) := by
  rcases hA with ⟨Δ₁, h₁, ⟨d₁⟩⟩; rcases hB with ⟨Δ₂, h₂, ⟨d₂⟩⟩
  exact ⟨Δ₁ ∪ Δ₂, Set.union_subset h₁ h₂, ⟨.andIntro d₁ d₂⟩⟩
/-- Left conjunction elimination for `NatDedProves`. -/
theorem andElimLeft (h : NatDedProves L Γ (A.and B)) : NatDedProves L Γ A :=
  let ⟨Δ, hΔ, ⟨d⟩⟩ := h; ⟨Δ, hΔ, ⟨.andElimLeft d⟩⟩
/-- Right conjunction elimination for `NatDedProves`. -/
theorem andElimRight (h : NatDedProves L Γ (A.and B)) : NatDedProves L Γ B :=
  let ⟨Δ, hΔ, ⟨d⟩⟩ := h; ⟨Δ, hΔ, ⟨.andElimRight d⟩⟩
/-- Left disjunction introduction for `NatDedProves`. -/
theorem orIntroLeft (B : IntFormula P) (h : NatDedProves L Γ A) : NatDedProves L Γ (A.or B) :=
  let ⟨Δ, hΔ, ⟨d⟩⟩ := h; ⟨Δ, hΔ, ⟨.orIntroLeft B d⟩⟩
/-- Right disjunction introduction for `NatDedProves`. -/
theorem orIntroRight (A : IntFormula P) (h : NatDedProves L Γ B) : NatDedProves L Γ (A.or B) :=
  let ⟨Δ, hΔ, ⟨d⟩⟩ := h; ⟨Δ, hΔ, ⟨.orIntroRight A d⟩⟩
/-- Disjunction elimination for `NatDedProves`. -/
theorem orElim (hmaj : NatDedProves L Γ (A.or B)) (hmin₁ : NatDedProves L (insert A Γ) C)
    (hmin₂ : NatDedProves L (insert B Γ) C) : NatDedProves L Γ C := by
  rcases hmaj with ⟨Δ₀, h₀, ⟨d₀⟩⟩; rcases hmin₁ with ⟨Δ₁, h₁, ⟨d₁⟩⟩
  rcases hmin₂ with ⟨Δ₂, h₂, ⟨d₂⟩⟩
  refine ⟨Δ₀ ∪ (Δ₁ \ {A}) ∪ (Δ₂ \ {B}), Set.union_subset (Set.union_subset h₀ ?_) ?_,
    ⟨.orElim d₀ d₁ d₂⟩⟩
  · exact fun x ⟨hx, hxA⟩ ↦ (Set.mem_insert_iff.mp (h₁ hx)).resolve_left hxA
  · exact fun x ⟨hx, hxB⟩ ↦ (Set.mem_insert_iff.mp (h₂ hx)).resolve_left hxB
/-- Ex falso quodlibet for `NatDedProves`. -/
theorem botElim (A : IntFormula P) (h : NatDedProves L Γ .bot) : NatDedProves L Γ A :=
  let ⟨Δ, hΔ, ⟨d⟩⟩ := h; ⟨Δ, hΔ, ⟨.botElim A d⟩⟩
/-- Restricted implication introduction yielding `NatDedClosed L (A.imp B)` from `{A} ⊢_{NL} B`. -/
theorem impIntro (h : NatDedProves L {A} B) : NatDedClosed L (A.imp B) :=
  let ⟨_, hΔ, ⟨d⟩⟩ := h; ⟨∅, Set.Subset.rfl, ⟨.impIntro A d hΔ⟩⟩
/-- Restricted implication elimination: from `⊢_{NL} A → B` and `Γ ⊢_{NL} A`, infer `Γ ⊢_{NL} B`. -/
theorem impElim (hmaj : NatDedClosed L (A.imp B)) (hmin : NatDedProves L Γ A) :
    NatDedProves L Γ B := by
  rcases natDedClosed_iff_nonempty.mp hmaj with ⟨dmaj⟩; rcases hmin with ⟨Δ, hΔ, ⟨dmin⟩⟩
  exact ⟨Δ, hΔ, ⟨.impElim dmaj dmin⟩⟩
/-- Right-congruence implication introduction for `NatDedClosed`. -/
theorem impIntro1 (hL : L.hasImpCongr = true) (A : IntFormula P) (h₁ : NatDedProves L {B} D)
    (h₂ : NatDedProves L {D} B) : NatDedClosed L ((A.imp B).imp (A.imp D)) := by
  rcases h₁ with ⟨Δ₁, hΔ₁, ⟨d₁⟩⟩; rcases h₂ with ⟨Δ₂, hΔ₂, ⟨d₂⟩⟩
  exact natDedClosed_iff_nonempty.mpr ⟨.impIntro1 hL A d₁ d₂ hΔ₁ hΔ₂⟩
/-- Left-congruence implication introduction for `NatDedClosed`. -/
theorem impIntro2 (hL : L.hasImpCongr = true) (A : IntFormula P) (h₁ : NatDedProves L {B} D)
    (h₂ : NatDedProves L {D} B) : NatDedClosed L ((B.imp A).imp (D.imp A)) := by
  rcases h₁ with ⟨Δ₁, hΔ₁, ⟨d₁⟩⟩; rcases h₂ with ⟨Δ₂, hΔ₂, ⟨d₂⟩⟩
  exact natDedClosed_iff_nonempty.mpr ⟨.impIntro2 hL A d₁ d₂ hΔ₁ hΔ₂⟩
/-- Four-premise neighborhood implication introduction for `NatDedClosed`. -/
theorem impIntroN (hL : L.hasImpN = true) (h₀ : NatDedProves L {A} (C.or B))
    (h₁ : NatDedProves L {A, D} B) (h₂ : NatDedProves L {C} (A.or D))
    (h₃ : NatDedProves L {C, B} D) : NatDedClosed L ((A.imp B).imp (C.imp D)) := by
  rcases h₀ with ⟨Δ₀, hΔ₀, ⟨d₀⟩⟩; rcases h₁ with ⟨Δ₁, hΔ₁, ⟨d₁⟩⟩
  rcases h₂ with ⟨Δ₂, hΔ₂, ⟨d₂⟩⟩; rcases h₃ with ⟨Δ₃, hΔ₃, ⟨d₃⟩⟩
  exact natDedClosed_iff_nonempty.mpr ⟨.impIntroN hL d₀ d₁ d₂ d₃ hΔ₀ hΔ₁ hΔ₂ hΔ₃⟩
/-- Two-premise neighborhood implication introduction for `NatDedClosed`. -/
theorem impIntroN2 (hL : L.hasImpN2 = true) (h₀ : NatDedProves L {C} (A.or D))
    (h₁ : NatDedProves L {C, B} D) : NatDedClosed L ((A.imp B).imp (C.imp D)) := by
  rcases h₀ with ⟨Δ₀, hΔ₀, ⟨d₀⟩⟩; rcases h₁ with ⟨Δ₁, hΔ₁, ⟨d₁⟩⟩
  exact natDedClosed_iff_nonempty.mpr ⟨.impIntroN2 hL d₀ d₁ hΔ₀ hΔ₁⟩
/-- Right-monotone implication introduction for `NatDedClosed`. -/
theorem impIntroHatC (hL : L.hasImpHatC = true) (C : IntFormula P) (h : NatDedProves L {A} B) :
    NatDedClosed L ((C.imp A).imp (C.imp B)) :=
  let ⟨_, hΔ, ⟨d⟩⟩ := h; natDedClosed_iff_nonempty.mpr ⟨.impIntroHatC hL C d hΔ⟩
/-- Left-antitone implication introduction for `NatDedClosed`. -/
theorem impIntroHatD (hL : L.hasImpHatD = true) (C : IntFormula P) (h : NatDedProves L {A} B) :
    NatDedClosed L ((B.imp C).imp (A.imp C)) :=
  let ⟨_, hΔ, ⟨d⟩⟩ := h; natDedClosed_iff_nonempty.mpr ⟨.impIntroHatD hL C d hΔ⟩
/-- Conjunctive consequent implication introduction for `NatDedProves`. -/
theorem impAndIntro (hL : L.hasImpAnd = true) (h₀ : NatDedProves L Γ (A.imp B))
    (h₁ : NatDedProves L Γ (A.imp C)) : NatDedProves L Γ (A.imp (B.and C)) := by
  rcases h₀ with ⟨Δ₀, hΔ₀, ⟨d₀⟩⟩; rcases h₁ with ⟨Δ₁, hΔ₁, ⟨d₁⟩⟩
  exact ⟨Δ₀ ∪ Δ₁, Set.union_subset hΔ₀ hΔ₁, ⟨.impAndIntro hL d₀ d₁⟩⟩
/-- Disjunctive antecedent implication introduction for `NatDedProves`. -/
theorem impOrIntro (hL : L.hasImpOr = true) (h₀ : NatDedProves L Γ (A.imp C))
    (h₁ : NatDedProves L Γ (B.imp C)) : NatDedProves L Γ ((A.or B).imp C) := by
  rcases h₀ with ⟨Δ₀, hΔ₀, ⟨d₀⟩⟩; rcases h₁ with ⟨Δ₁, hΔ₁, ⟨d₁⟩⟩
  exact ⟨Δ₀ ∪ Δ₁, Set.union_subset hΔ₀ hΔ₁, ⟨.impOrIntro hL d₀ d₁⟩⟩
/-- Transitive implication introduction for `NatDedProves`. -/
theorem impTrIntro (hL : L.hasImpTr = true) (h₀ : NatDedProves L Γ (A.imp B))
    (h₁ : NatDedProves L Γ (B.imp C)) : NatDedProves L Γ (A.imp C) := by
  rcases h₀ with ⟨Δ₀, hΔ₀, ⟨d₀⟩⟩; rcases h₁ with ⟨Δ₁, hΔ₁, ⟨d₁⟩⟩
  exact ⟨Δ₀ ∪ Δ₁, Set.union_subset hΔ₀ hΔ₁, ⟨.impTrIntro hL d₀ d₁⟩⟩
/-- Cut (assumption substitution) for `NatDedProves`. -/
theorem cut (hA : NatDedProves L Γ A) (hB : NatDedProves L (insert A Γ) B) :
    NatDedProves L Γ B := by
  rcases hA with ⟨Δ_sub, hSub, ⟨dSub⟩⟩; rcases hB with ⟨Δ, hΔ, ⟨d⟩⟩
  let r := NatDedDeriv.subst A dSub d
  refine ⟨r.1, fun x hx ↦ ?_, ⟨r.2.2⟩⟩
  rcases r.2.1.down hx with ⟨hxΔ, hxA⟩ | hxSub
  · exact (Set.mem_insert_iff.mp (hΔ hxΔ)).resolve_left hxA
  · exact hSub hxSub
/-- Syntactic compactness of `NatDedProves`. -/
theorem iff_exists_finset_subset :
    NatDedProves L Γ A ↔
      ∃ Γ₀ : Finset (IntFormula P), (↑Γ₀ : Set (IntFormula P)) ⊆ Γ ∧ NatDedProves L (↑Γ₀) A := by
  refine ⟨fun ⟨Δ, hΔ, ⟨d⟩⟩ ↦ ?_, fun ⟨Γ₀, hsub, h₀⟩ ↦ h₀.mono hsub⟩
  rcases d.exists_finset_eq with ⟨Γ₀, rfl⟩
  exact ⟨Γ₀, hΔ, ⟨↑Γ₀, Set.Subset.rfl, ⟨d⟩⟩⟩
end NatDedProves

/-- Single-assumption weak deduction equivalence for `NatDedClosed` and `NatDedProves`. -/
theorem natDedClosed_imp_iff {P : Type u} {L : SubintLogic} {A B : IntFormula P} :
    NatDedClosed L (A.imp B) ↔ NatDedProves L {A} B :=
  ⟨fun h ↦ NatDedProves.impElim h (NatDedProves.hyp (Set.mem_singleton A)),
    NatDedProves.impIntro⟩
/-- Reflexivity of implication `⊢_{NL} A → A` in every subintuitionistic natural deduction logic. -/
theorem natDedClosed_imp_refl {P : Type u} (L : SubintLogic) (A : IntFormula P) :
    NatDedClosed L (A.imp A) :=
  natDedClosed_iff_nonempty.mpr ⟨.impIntro A (.hyp A) Set.Subset.rfl⟩
/-- Syntactic verum `⊤` is a theorem of every subintuitionistic natural deduction logic `L`. -/
theorem natDedClosed_top {P : Type u} (L : SubintLogic) :
    NatDedClosed L (IntFormula.top : IntFormula P) := natDedClosed_imp_refl L .bot

/-! ### Classical Boolean Evaluation, Soundness, and Syntactic Consistency -/

/-- Classical two-valued Boolean evaluation of `IntFormula P` under `v : P → Bool`. -/
def boolEval {P : Type u} (v : P → Bool) : IntFormula P → Bool
  | .var p => v p | .bot => false | .and A B => boolEval v A && boolEval v B
  | .or A B => boolEval v A || boolEval v B | .imp A B => !boolEval v A || boolEval v B
/-- Definitional unfolding of `boolEval`. -/
lemma boolEval_def {P : Type u} (v : P → Bool) (A : IntFormula P) :
    boolEval v A =
      match A with
      | .var p => v p | .bot => false | .and B C => boolEval v B && boolEval v C
      | .or B C => boolEval v B || boolEval v C | .imp B C => !boolEval v B || boolEval v C := by
  cases A <;> rfl
/-- Boolean evaluation on an atomic variable `var p`. -/
@[simp, grind =] lemma boolEval_var {P : Type u} (v : P → Bool) (p : P) :
    boolEval v (.var p) = v p := rfl
/-- Boolean evaluation on falsum `bot`. -/
@[simp, grind =] lemma boolEval_bot {P : Type u} (v : P → Bool) :
    boolEval v (.bot : IntFormula P) = false := rfl
/-- Boolean evaluation on conjunction `A.and B`. -/
@[simp, grind =] lemma boolEval_and {P : Type u} (v : P → Bool) (A B : IntFormula P) :
    boolEval v (A.and B) = (boolEval v A && boolEval v B) := rfl
/-- Boolean evaluation on disjunction `A.or B`. -/
@[simp, grind =] lemma boolEval_or {P : Type u} (v : P → Bool) (A B : IntFormula P) :
    boolEval v (A.or B) = (boolEval v A || boolEval v B) := rfl
/-- Boolean evaluation on implication `A.imp B`. -/
@[simp, grind =] lemma boolEval_imp {P : Type u} (v : P → Bool) (A B : IntFormula P) :
    boolEval v (A.imp B) = (!boolEval v A || boolEval v B) := rfl

private lemma boolEval_imp_eq_true_iff {P : Type u} {v : P → Bool} {A B : IntFormula P} :
    boolEval v (A.imp B) = true ↔ (boolEval v A = true → boolEval v B = true) := by
  simp only [boolEval_imp]; cases boolEval v A <;> cases boolEval v B <;> decide

/-- Classical Boolean soundness for all nine subintuitionistic natural deduction systems: if every
open assumption in `Δ` evaluates to `true` under `v`, then `A` evaluates to `true`. -/
theorem NatDedDeriv.boolEval_eq_true {P : Type u} {L : SubintLogic} {Δ : Set (IntFormula P)}
    {A : IntFormula P} (d : NatDedDeriv L Δ A) (v : P → Bool)
    (hv : ∀ C ∈ Δ, boolEval v C = true) : boolEval v A = true := by
  classical
  induction d with
  | hyp B => exact hv B (Set.mem_singleton B)
  | andIntro _ _ ih₁ ih₂ =>
    simp [ih₁ (fun C hC ↦ hv C (Set.mem_union_left _ hC)),
      ih₂ (fun C hC ↦ hv C (Set.mem_union_right _ hC))]
  | andElimLeft _ ih => exact (Bool.and_eq_true _ _).mp (ih hv) |>.1
  | andElimRight _ ih => exact (Bool.and_eq_true _ _).mp (ih hv) |>.2
  | orIntroLeft _ _ ih => simp [ih hv]
  | orIntroRight _ _ ih => simp [ih hv]
  | @orElim _ _ _ U V _ _ _ _ ih₀ ih₁ ih₂ =>
    rcases (Bool.or_eq_true _ _).mp
        (ih₀ fun X hX ↦ hv X (Set.mem_union_left _ (Set.mem_union_left _ hX))) with hU | hV
    · exact ih₁ fun X hX ↦ if hXU : X = U then hXU ▸ hU
        else hv X (Set.mem_union_left _ (Set.mem_union_right _ ⟨hX, hXU⟩))
    · exact ih₂ fun X hX ↦ if hXV : X = V then hXV ▸ hV
        else hv X (Set.mem_union_right _ ⟨hX, hXV⟩)
  | botElim _ _ ih => exact False.elim (Bool.false_ne_true (ih hv))
  | impIntro _ _ hsub ih =>
    rw [boolEval_imp_eq_true_iff]; intro hU
    exact ih fun X hX ↦ by rw [Set.mem_singleton_iff.mp (hsub hX)]; exact hU
  | impElim _ _ ihmaj ihmin =>
    exact (boolEval_imp_eq_true_iff.mp (ihmaj fun _ h ↦ h.elim)) (ihmin hv)
  | impIntro1 _ _ _ _ h₁ _ ih₁ _ =>
    rw [boolEval_imp_eq_true_iff, boolEval_imp_eq_true_iff, boolEval_imp_eq_true_iff]
    exact fun hAB hA ↦ ih₁ fun X hX ↦ by rw [Set.mem_singleton_iff.mp (h₁ hX)]; exact hAB hA
  | impIntro2 _ _ _ _ _ h₂ _ ih₂ =>
    rw [boolEval_imp_eq_true_iff, boolEval_imp_eq_true_iff, boolEval_imp_eq_true_iff]
    exact fun hBA hD ↦ hBA (ih₂ fun X hX ↦ by rw [Set.mem_singleton_iff.mp (h₂ hX)]; exact hD)
  | impIntroN _ _ _ _ _ _ _ h₂ h₃ _ _ ih₂ ih₃ =>
    rw [boolEval_imp_eq_true_iff, boolEval_imp_eq_true_iff, boolEval_imp_eq_true_iff]
    intro hUV hW
    rcases (Bool.or_eq_true _ _).mp
        (ih₂ fun X hX ↦ by rw [Set.mem_singleton_iff.mp (h₂ hX)]; exact hW) with hU | hY
    · refine ih₃ fun X hX ↦ ?_
      rcases h₃ hX with rfl | hXV
      · exact hW
      · rw [Set.mem_singleton_iff.mp hXV]; exact hUV hU
    · exact hY
  | impIntroN2 _ _ _ h₀ h₁ ih₀ ih₁ =>
    rw [boolEval_imp_eq_true_iff, boolEval_imp_eq_true_iff, boolEval_imp_eq_true_iff]
    intro hUV hW
    rcases (Bool.or_eq_true _ _).mp
        (ih₀ fun X hX ↦ by rw [Set.mem_singleton_iff.mp (h₀ hX)]; exact hW) with hU | hY
    · refine ih₁ fun X hX ↦ ?_
      rcases h₁ hX with rfl | hXV
      · exact hW
      · rw [Set.mem_singleton_iff.mp hXV]; exact hUV hU
    · exact hY
  | impIntroHatC _ _ _ hsub ih =>
    rw [boolEval_imp_eq_true_iff, boolEval_imp_eq_true_iff, boolEval_imp_eq_true_iff]
    exact fun hCA hC ↦ ih fun X hX ↦ by rw [Set.mem_singleton_iff.mp (hsub hX)]; exact hCA hC
  | impIntroHatD _ _ _ hsub ih =>
    rw [boolEval_imp_eq_true_iff, boolEval_imp_eq_true_iff, boolEval_imp_eq_true_iff]
    exact fun hBC hA ↦ hBC (ih fun X hX ↦ by rw [Set.mem_singleton_iff.mp (hsub hX)]; exact hA)
  | impAndIntro _ _ _ ih₀ ih₁ =>
    have h₀ := boolEval_imp_eq_true_iff.mp (ih₀ fun X hX ↦ hv X (Set.mem_union_left _ hX))
    have h₁ := boolEval_imp_eq_true_iff.mp (ih₁ fun X hX ↦ hv X (Set.mem_union_right _ hX))
    rw [boolEval_imp_eq_true_iff]; intro hA; simp [h₀ hA, h₁ hA]
  | impOrIntro _ _ _ ih₀ ih₁ =>
    have h₀ := boolEval_imp_eq_true_iff.mp (ih₀ fun X hX ↦ hv X (Set.mem_union_left _ hX))
    have h₁ := boolEval_imp_eq_true_iff.mp (ih₁ fun X hX ↦ hv X (Set.mem_union_right _ hX))
    rw [boolEval_imp_eq_true_iff]; simp only [boolEval_or, Bool.or_eq_true]
    rintro (hA | hB); exacts [h₀ hA, h₁ hB]
  | impTrIntro _ _ _ ih₀ ih₁ =>
    have h₀ := boolEval_imp_eq_true_iff.mp (ih₀ fun X hX ↦ hv X (Set.mem_union_left _ hX))
    have h₁ := boolEval_imp_eq_true_iff.mp (ih₁ fun X hX ↦ hv X (Set.mem_union_right _ hX))
    rw [boolEval_imp_eq_true_iff]; exact fun hA ↦ h₁ (h₀ hA)

/-- Classical Boolean soundness for `NatDedProves`. -/
theorem NatDedProves.boolEval_eq_true {P : Type u} {L : SubintLogic} {Γ : Set (IntFormula P)}
    {A : IntFormula P} (h : NatDedProves L Γ A) (v : P → Bool)
    (hv : ∀ C ∈ Γ, boolEval v C = true) : boolEval v A = true :=
  let ⟨_, hΔ, ⟨d⟩⟩ := h; d.boolEval_eq_true v fun C hC ↦ hv C (hΔ hC)
/-- Every natural deduction theorem `⊢_{NL} A` is a classical Boolean tautology. -/
theorem NatDedClosed.boolEval_eq_true {P : Type u} {L : SubintLogic} {A : IntFormula P}
    (h : NatDedClosed L A) (v : P → Bool) : boolEval v A = true :=
  NatDedProves.boolEval_eq_true h v fun _ hmem ↦ hmem.elim
/-- Syntactic consistency of all nine subintuitionistic natural deduction systems: `⊬_{NL} ⊥`. -/
theorem not_natDedClosed_bot {P : Type u} (L : SubintLogic) :
    ¬ NatDedClosed L (IntFormula.bot : IntFormula P) := fun h ↦
  Bool.false_ne_true (h.boolEval_eq_true fun _ ↦ false)
/-- There is no closed natural deduction derivation of `⊥` in any logic `L : SubintLogic`. -/
instance instIsEmptyNatDedDerivBot {P : Type u} (L : SubintLogic) :
    IsEmpty (NatDedDeriv L (∅ : Set (IntFormula P)) .bot) :=
  ⟨fun d ↦ not_natDedClosed_bot L d.toTheorem⟩

/-! ### Normal Derivations, Cut Formulas, Logical Depth, Formula Rank, and Cut Rank -/

namespace NatDedDeriv
section Normal
variable {P : Type u} {L : SubintLogic} {Δ Δ₀ Δ₁ Δ₂ Δ₃ : Set (IntFormula P)}
  {A B C D : IntFormula P}

/-- Predicate asserting that the root rule of `d` is either an assumption (`hyp`) or an elimination
rule different from `(\vee E)` (`andElimLeft`, `andElimRight`, or `impElim`). -/
def IsAssumptionOrNonOrElim : {Δ : Set (IntFormula P)} → {A : IntFormula P} →
    NatDedDeriv L Δ A → Prop
  | _, _, .hyp _ | _, _, .andElimLeft _ | _, _, .andElimRight _ | _, _, .impElim _ _ => True
  | _, _, .andIntro _ _ | _, _, .orIntroLeft _ _ | _, _, .orIntroRight _ _
  | _, _, .orElim _ _ _ | _, _, .botElim _ _ | _, _, .impIntro _ _ _
  | _, _, .impIntro1 _ _ _ _ _ _ | _, _, .impIntro2 _ _ _ _ _ _
  | _, _, .impIntroN _ _ _ _ _ _ _ _ _ | _, _, .impIntroN2 _ _ _ _ _
  | _, _, .impIntroHatC _ _ _ _ | _, _, .impIntroHatD _ _ _ _
  | _, _, .impAndIntro _ _ _ | _, _, .impOrIntro _ _ _ | _, _, .impTrIntro _ _ _ => False

/-- `hyp` satisfies `IsAssumptionOrNonOrElim`. -/
@[simp, grind =] lemma isAssumptionOrNonOrElim_hyp (A : IntFormula P) :
    (NatDedDeriv.hyp (L := L) A).IsAssumptionOrNonOrElim ↔ True := Iff.rfl
/-- `andIntro` does not satisfy `IsAssumptionOrNonOrElim`. -/
@[simp, grind =] lemma isAssumptionOrNonOrElim_andIntro (d₁ : NatDedDeriv L Δ₁ A)
    (d₂ : NatDedDeriv L Δ₂ B) : (d₁.andIntro d₂).IsAssumptionOrNonOrElim ↔ False := Iff.rfl
/-- `andElimLeft` satisfies `IsAssumptionOrNonOrElim`. -/
@[simp, grind =] lemma isAssumptionOrNonOrElim_andElimLeft (maj : NatDedDeriv L Δ (A.and B)) :
    maj.andElimLeft.IsAssumptionOrNonOrElim ↔ True := Iff.rfl
/-- `andElimRight` satisfies `IsAssumptionOrNonOrElim`. -/
@[simp, grind =] lemma isAssumptionOrNonOrElim_andElimRight (maj : NatDedDeriv L Δ (A.and B)) :
    maj.andElimRight.IsAssumptionOrNonOrElim ↔ True := Iff.rfl
/-- `orIntroLeft` does not satisfy `IsAssumptionOrNonOrElim`. -/
@[simp, grind =] lemma isAssumptionOrNonOrElim_orIntroLeft (B : IntFormula P)
    (d : NatDedDeriv L Δ A) : (d.orIntroLeft B).IsAssumptionOrNonOrElim ↔ False := Iff.rfl
/-- `orIntroRight` does not satisfy `IsAssumptionOrNonOrElim`. -/
@[simp, grind =] lemma isAssumptionOrNonOrElim_orIntroRight (A : IntFormula P)
    (d : NatDedDeriv L Δ B) : (d.orIntroRight A).IsAssumptionOrNonOrElim ↔ False := Iff.rfl
/-- `orElim` does not satisfy `IsAssumptionOrNonOrElim`. -/
@[simp, grind =] lemma isAssumptionOrNonOrElim_orElim (maj : NatDedDeriv L Δ₀ (A.or B))
    (min₁ : NatDedDeriv L Δ₁ C) (min₂ : NatDedDeriv L Δ₂ C) :
    (maj.orElim min₁ min₂).IsAssumptionOrNonOrElim ↔ False := Iff.rfl
/-- `botElim` does not satisfy `IsAssumptionOrNonOrElim`. -/
@[simp, grind =] lemma isAssumptionOrNonOrElim_botElim (A : IntFormula P)
    (d : NatDedDeriv L Δ .bot) : (d.botElim A).IsAssumptionOrNonOrElim ↔ False := Iff.rfl
/-- `impIntro` does not satisfy `IsAssumptionOrNonOrElim`. -/
@[simp, grind =] lemma isAssumptionOrNonOrElim_impIntro (A : IntFormula P)
    (d : NatDedDeriv L Δ B) (h : Δ ⊆ {A}) :
    (NatDedDeriv.impIntro A d h).IsAssumptionOrNonOrElim ↔ False := Iff.rfl
/-- `impElim` satisfies `IsAssumptionOrNonOrElim`. -/
@[simp, grind =] lemma isAssumptionOrNonOrElim_impElim (maj : NatDedDeriv L ∅ (A.imp B))
    (min : NatDedDeriv L Δ A) : (maj.impElim min).IsAssumptionOrNonOrElim ↔ True := Iff.rfl
/-- `impIntro1` does not satisfy `IsAssumptionOrNonOrElim`. -/
@[simp, grind =] lemma isAssumptionOrNonOrElim_impIntro1 (hL : L.hasImpCongr = true)
    (A : IntFormula P) (d₁ : NatDedDeriv L Δ₁ D) (d₂ : NatDedDeriv L Δ₂ B)
    (h₁ : Δ₁ ⊆ {B}) (h₂ : Δ₂ ⊆ {D}) :
    (NatDedDeriv.impIntro1 hL A d₁ d₂ h₁ h₂).IsAssumptionOrNonOrElim ↔ False := Iff.rfl
/-- `impIntro2` does not satisfy `IsAssumptionOrNonOrElim`. -/
@[simp, grind =] lemma isAssumptionOrNonOrElim_impIntro2 (hL : L.hasImpCongr = true)
    (A : IntFormula P) (d₁ : NatDedDeriv L Δ₁ D) (d₂ : NatDedDeriv L Δ₂ B)
    (h₁ : Δ₁ ⊆ {B}) (h₂ : Δ₂ ⊆ {D}) :
    (NatDedDeriv.impIntro2 hL A d₁ d₂ h₁ h₂).IsAssumptionOrNonOrElim ↔ False := Iff.rfl
/-- `impIntroN` does not satisfy `IsAssumptionOrNonOrElim`. -/
@[simp, grind =] lemma isAssumptionOrNonOrElim_impIntroN (hL : L.hasImpN = true)
    (d₀ : NatDedDeriv L Δ₀ (C.or B)) (d₁ : NatDedDeriv L Δ₁ B)
    (d₂ : NatDedDeriv L Δ₂ (A.or D)) (d₃ : NatDedDeriv L Δ₃ D)
    (h₀ : Δ₀ ⊆ {A}) (h₁ : Δ₁ ⊆ {A, D}) (h₂ : Δ₂ ⊆ {C}) (h₃ : Δ₃ ⊆ {C, B}) :
    (NatDedDeriv.impIntroN hL d₀ d₁ d₂ d₃ h₀ h₁ h₂ h₃).IsAssumptionOrNonOrElim ↔ False := Iff.rfl
/-- `impIntroN2` does not satisfy `IsAssumptionOrNonOrElim`. -/
@[simp, grind =] lemma isAssumptionOrNonOrElim_impIntroN2 (hL : L.hasImpN2 = true)
    (d₀ : NatDedDeriv L Δ₀ (A.or D)) (d₁ : NatDedDeriv L Δ₁ D)
    (h₀ : Δ₀ ⊆ {C}) (h₁ : Δ₁ ⊆ {C, B}) :
    (NatDedDeriv.impIntroN2 hL d₀ d₁ h₀ h₁).IsAssumptionOrNonOrElim ↔ False := Iff.rfl
/-- `impIntroHatC` does not satisfy `IsAssumptionOrNonOrElim`. -/
@[simp, grind =] lemma isAssumptionOrNonOrElim_impIntroHatC (hL : L.hasImpHatC = true)
    (C : IntFormula P) (d : NatDedDeriv L Δ B) (h : Δ ⊆ {A}) :
    (NatDedDeriv.impIntroHatC hL C d h).IsAssumptionOrNonOrElim ↔ False := Iff.rfl
/-- `impIntroHatD` does not satisfy `IsAssumptionOrNonOrElim`. -/
@[simp, grind =] lemma isAssumptionOrNonOrElim_impIntroHatD (hL : L.hasImpHatD = true)
    (C : IntFormula P) (d : NatDedDeriv L Δ B) (h : Δ ⊆ {A}) :
    (NatDedDeriv.impIntroHatD hL C d h).IsAssumptionOrNonOrElim ↔ False := Iff.rfl
/-- `impAndIntro` does not satisfy `IsAssumptionOrNonOrElim`. -/
@[simp, grind =] lemma isAssumptionOrNonOrElim_impAndIntro (hL : L.hasImpAnd = true)
    (d₀ : NatDedDeriv L Δ₀ (A.imp B)) (d₁ : NatDedDeriv L Δ₁ (A.imp C)) :
    (NatDedDeriv.impAndIntro hL d₀ d₁).IsAssumptionOrNonOrElim ↔ False := Iff.rfl
/-- `impOrIntro` does not satisfy `IsAssumptionOrNonOrElim`. -/
@[simp, grind =] lemma isAssumptionOrNonOrElim_impOrIntro (hL : L.hasImpOr = true)
    (d₀ : NatDedDeriv L Δ₀ (A.imp C)) (d₁ : NatDedDeriv L Δ₁ (B.imp C)) :
    (NatDedDeriv.impOrIntro hL d₀ d₁).IsAssumptionOrNonOrElim ↔ False := Iff.rfl
/-- `impTrIntro` does not satisfy `IsAssumptionOrNonOrElim`. -/
@[simp, grind =] lemma isAssumptionOrNonOrElim_impTrIntro (hL : L.hasImpTr = true)
    (d₀ : NatDedDeriv L Δ₀ (A.imp B)) (d₁ : NatDedDeriv L Δ₁ (B.imp C)) :
    (NatDedDeriv.impTrIntro hL d₀ d₁).IsAssumptionOrNonOrElim ↔ False := Iff.rfl

/-- Normality of a natural deduction derivation tree: every major premise of an elimination rule
(`andElimLeft`, `andElimRight`, `impElim`, `orElim`) satisfies `IsAssumptionOrNonOrElim`,
recursively across all subderivations. -/
def IsNormal : {Δ : Set (IntFormula P)} → {A : IntFormula P} → NatDedDeriv L Δ A → Prop
  | _, _, .hyp _ => True
  | _, _, .andIntro d₁ d₂ => d₁.IsNormal ∧ d₂.IsNormal
  | _, _, .andElimLeft maj | _, _, .andElimRight maj => maj.IsAssumptionOrNonOrElim ∧ maj.IsNormal
  | _, _, .orIntroLeft _ d | _, _, .orIntroRight _ d | _, _, .botElim _ d
  | _, _, .impIntro _ d _ | _, _, .impIntroHatC _ _ d _ | _, _, .impIntroHatD _ _ d _ => d.IsNormal
  | _, _, .orElim maj min₁ min₂ =>
      maj.IsAssumptionOrNonOrElim ∧ maj.IsNormal ∧ min₁.IsNormal ∧ min₂.IsNormal
  | _, _, .impElim maj min => maj.IsAssumptionOrNonOrElim ∧ maj.IsNormal ∧ min.IsNormal
  | _, _, .impIntro1 _ _ d₁ d₂ _ _ | _, _, .impIntro2 _ _ d₁ d₂ _ _
  | _, _, .impIntroN2 _ d₁ d₂ _ _ | _, _, .impAndIntro _ d₁ d₂
  | _, _, .impOrIntro _ d₁ d₂ | _, _, .impTrIntro _ d₁ d₂ => d₁.IsNormal ∧ d₂.IsNormal
  | _, _, .impIntroN _ d₀ d₁ d₂ d₃ _ _ _ _ =>
      d₀.IsNormal ∧ d₁.IsNormal ∧ d₂.IsNormal ∧ d₃.IsNormal

/-- Every single-formula hypothesis `hyp A` is normal. -/
@[simp, grind =] lemma isNormal_hyp (A : IntFormula P) :
    (NatDedDeriv.hyp (L := L) A).IsNormal ↔ True := Iff.rfl
/-- Normality unfolding for `andIntro`. -/
@[simp, grind =] lemma isNormal_andIntro (d₁ : NatDedDeriv L Δ₁ A) (d₂ : NatDedDeriv L Δ₂ B) :
    (d₁.andIntro d₂).IsNormal ↔ d₁.IsNormal ∧ d₂.IsNormal := Iff.rfl
/-- Normality unfolding for `andElimLeft`. -/
@[simp, grind =] lemma isNormal_andElimLeft (maj : NatDedDeriv L Δ (A.and B)) :
    maj.andElimLeft.IsNormal ↔ maj.IsAssumptionOrNonOrElim ∧ maj.IsNormal := Iff.rfl
/-- Normality unfolding for `andElimRight`. -/
@[simp, grind =] lemma isNormal_andElimRight (maj : NatDedDeriv L Δ (A.and B)) :
    maj.andElimRight.IsNormal ↔ maj.IsAssumptionOrNonOrElim ∧ maj.IsNormal := Iff.rfl
/-- Normality unfolding for `orIntroLeft`. -/
@[simp, grind =] lemma isNormal_orIntroLeft (B : IntFormula P) (d : NatDedDeriv L Δ A) :
    (d.orIntroLeft B).IsNormal ↔ d.IsNormal := Iff.rfl
/-- Normality unfolding for `orIntroRight`. -/
@[simp, grind =] lemma isNormal_orIntroRight (A : IntFormula P) (d : NatDedDeriv L Δ B) :
    (d.orIntroRight A).IsNormal ↔ d.IsNormal := Iff.rfl
/-- Normality unfolding for `orElim`. -/
@[simp, grind =] lemma isNormal_orElim (maj : NatDedDeriv L Δ₀ (A.or B))
    (min₁ : NatDedDeriv L Δ₁ C) (min₂ : NatDedDeriv L Δ₂ C) :
    (maj.orElim min₁ min₂).IsNormal ↔
      maj.IsAssumptionOrNonOrElim ∧ maj.IsNormal ∧ min₁.IsNormal ∧ min₂.IsNormal := Iff.rfl
/-- Normality unfolding for `botElim`. -/
@[simp, grind =] lemma isNormal_botElim (A : IntFormula P) (d : NatDedDeriv L Δ .bot) :
    (d.botElim A).IsNormal ↔ d.IsNormal := Iff.rfl
/-- Normality unfolding for `impIntro`. -/
@[simp, grind =] lemma isNormal_impIntro (A : IntFormula P) (d : NatDedDeriv L Δ B)
    (h : Δ ⊆ {A}) : (NatDedDeriv.impIntro A d h).IsNormal ↔ d.IsNormal := Iff.rfl
/-- Normality unfolding for `impElim`. -/
@[simp, grind =] lemma isNormal_impElim (maj : NatDedDeriv L ∅ (A.imp B))
    (min : NatDedDeriv L Δ A) :
    (maj.impElim min).IsNormal ↔ maj.IsAssumptionOrNonOrElim ∧ maj.IsNormal ∧ min.IsNormal :=
  Iff.rfl
/-- Normality unfolding for `impIntro1`. -/
@[simp, grind =] lemma isNormal_impIntro1 (hL : L.hasImpCongr = true) (A : IntFormula P)
    (d₁ : NatDedDeriv L Δ₁ D) (d₂ : NatDedDeriv L Δ₂ B) (h₁ : Δ₁ ⊆ {B}) (h₂ : Δ₂ ⊆ {D}) :
    (NatDedDeriv.impIntro1 hL A d₁ d₂ h₁ h₂).IsNormal ↔ d₁.IsNormal ∧ d₂.IsNormal := Iff.rfl
/-- Normality unfolding for `impIntro2`. -/
@[simp, grind =] lemma isNormal_impIntro2 (hL : L.hasImpCongr = true) (A : IntFormula P)
    (d₁ : NatDedDeriv L Δ₁ D) (d₂ : NatDedDeriv L Δ₂ B) (h₁ : Δ₁ ⊆ {B}) (h₂ : Δ₂ ⊆ {D}) :
    (NatDedDeriv.impIntro2 hL A d₁ d₂ h₁ h₂).IsNormal ↔ d₁.IsNormal ∧ d₂.IsNormal := Iff.rfl
/-- Normality unfolding for `impIntroN`. -/
@[simp, grind =] lemma isNormal_impIntroN (hL : L.hasImpN = true)
    (d₀ : NatDedDeriv L Δ₀ (C.or B)) (d₁ : NatDedDeriv L Δ₁ B)
    (d₂ : NatDedDeriv L Δ₂ (A.or D)) (d₃ : NatDedDeriv L Δ₃ D)
    (h₀ : Δ₀ ⊆ {A}) (h₁ : Δ₁ ⊆ {A, D}) (h₂ : Δ₂ ⊆ {C}) (h₃ : Δ₃ ⊆ {C, B}) :
    (NatDedDeriv.impIntroN hL d₀ d₁ d₂ d₃ h₀ h₁ h₂ h₃).IsNormal ↔
      d₀.IsNormal ∧ d₁.IsNormal ∧ d₂.IsNormal ∧ d₃.IsNormal := Iff.rfl
/-- Normality unfolding for `impIntroN2`. -/
@[simp, grind =] lemma isNormal_impIntroN2 (hL : L.hasImpN2 = true)
    (d₀ : NatDedDeriv L Δ₀ (A.or D)) (d₁ : NatDedDeriv L Δ₁ D)
    (h₀ : Δ₀ ⊆ {C}) (h₁ : Δ₁ ⊆ {C, B}) :
    (NatDedDeriv.impIntroN2 hL d₀ d₁ h₀ h₁).IsNormal ↔ d₀.IsNormal ∧ d₁.IsNormal := Iff.rfl
/-- Normality unfolding for `impIntroHatC`. -/
@[simp, grind =] lemma isNormal_impIntroHatC (hL : L.hasImpHatC = true) (C : IntFormula P)
    (d : NatDedDeriv L Δ B) (h : Δ ⊆ {A}) :
    (NatDedDeriv.impIntroHatC hL C d h).IsNormal ↔ d.IsNormal := Iff.rfl
/-- Normality unfolding for `impIntroHatD`. -/
@[simp, grind =] lemma isNormal_impIntroHatD (hL : L.hasImpHatD = true) (C : IntFormula P)
    (d : NatDedDeriv L Δ B) (h : Δ ⊆ {A}) :
    (NatDedDeriv.impIntroHatD hL C d h).IsNormal ↔ d.IsNormal := Iff.rfl
/-- Normality unfolding for `impAndIntro`. -/
@[simp, grind =] lemma isNormal_impAndIntro (hL : L.hasImpAnd = true)
    (d₀ : NatDedDeriv L Δ₀ (A.imp B)) (d₁ : NatDedDeriv L Δ₁ (A.imp C)) :
    (NatDedDeriv.impAndIntro hL d₀ d₁).IsNormal ↔ d₀.IsNormal ∧ d₁.IsNormal := Iff.rfl
/-- Normality unfolding for `impOrIntro`. -/
@[simp, grind =] lemma isNormal_impOrIntro (hL : L.hasImpOr = true)
    (d₀ : NatDedDeriv L Δ₀ (A.imp C)) (d₁ : NatDedDeriv L Δ₁ (B.imp C)) :
    (NatDedDeriv.impOrIntro hL d₀ d₁).IsNormal ↔ d₀.IsNormal ∧ d₁.IsNormal := Iff.rfl
/-- Normality unfolding for `impTrIntro`. -/
@[simp, grind =] lemma isNormal_impTrIntro (hL : L.hasImpTr = true)
    (d₀ : NatDedDeriv L Δ₀ (A.imp B)) (d₁ : NatDedDeriv L Δ₁ (B.imp C)) :
    (NatDedDeriv.impTrIntro hL d₀ d₁).IsNormal ↔ d₀.IsNormal ∧ d₁.IsNormal := Iff.rfl

/-- Predicate asserting that the root rule of `d` is `(\vee E)` or an introduction rule. -/
def IsIntroOrOrElim : {Δ : Set (IntFormula P)} → {A : IntFormula P} →
    NatDedDeriv L Δ A → Prop
  | _, _, .hyp _ | _, _, .andElimLeft _ | _, _, .andElimRight _
  | _, _, .impElim _ _ | _, _, .botElim _ _ => False
  | _, _, .andIntro _ _ | _, _, .orIntroLeft _ _ | _, _, .orIntroRight _ _
  | _, _, .orElim _ _ _ | _, _, .impIntro _ _ _
  | _, _, .impIntro1 _ _ _ _ _ _ | _, _, .impIntro2 _ _ _ _ _ _
  | _, _, .impIntroN _ _ _ _ _ _ _ _ _ | _, _, .impIntroN2 _ _ _ _ _
  | _, _, .impIntroHatC _ _ _ _ | _, _, .impIntroHatD _ _ _ _
  | _, _, .impAndIntro _ _ _ | _, _, .impOrIntro _ _ _ | _, _, .impTrIntro _ _ _ => True

/-- Constructive decidability of `IsIntroOrOrElim` by inspecting the root inference rule. -/
instance instDecidableIsIntroOrOrElim (d : NatDedDeriv L Δ A) : Decidable d.IsIntroOrOrElim :=
  match d with
  | .hyp _ | .andElimLeft _ | .andElimRight _ | .impElim _ _ | .botElim _ _ => isFalse not_false
  | .andIntro _ _ | .orIntroLeft _ _ | .orIntroRight _ _ | .orElim _ _ _ | .impIntro _ _ _
  | .impIntro1 _ _ _ _ _ _ | .impIntro2 _ _ _ _ _ _ | .impIntroN _ _ _ _ _ _ _ _ _
  | .impIntroN2 _ _ _ _ _ | .impIntroHatC _ _ _ _ | .impIntroHatD _ _ _ _
  | .impAndIntro _ _ _ | .impOrIntro _ _ _ | .impTrIntro _ _ _ => isTrue trivial

/-- Predicate asserting that the root rule of `d` is `(\bot)` (`botElim`). -/
def IsBotElim : {Δ : Set (IntFormula P)} → {A : IntFormula P} → NatDedDeriv L Δ A → Prop
  | _, _, .botElim _ _ => True
  | _, _, .hyp _ | _, _, .andIntro _ _ | _, _, .andElimLeft _ | _, _, .andElimRight _
  | _, _, .orIntroLeft _ _ | _, _, .orIntroRight _ _ | _, _, .orElim _ _ _
  | _, _, .impIntro _ _ _ | _, _, .impElim _ _
  | _, _, .impIntro1 _ _ _ _ _ _ | _, _, .impIntro2 _ _ _ _ _ _
  | _, _, .impIntroN _ _ _ _ _ _ _ _ _ | _, _, .impIntroN2 _ _ _ _ _
  | _, _, .impIntroHatC _ _ _ _ | _, _, .impIntroHatD _ _ _ _
  | _, _, .impAndIntro _ _ _ | _, _, .impOrIntro _ _ _ | _, _, .impTrIntro _ _ _ => False

/-- Recursive predicate asserting that no major premise of an elimination rule in `d` is a
`botElim` application. -/
def NoMajorBotElim : {Δ : Set (IntFormula P)} → {A : IntFormula P} →
    NatDedDeriv L Δ A → Prop
  | _, _, .hyp _ => True
  | _, _, .andIntro d₁ d₂ | _, _, .impIntro1 _ _ d₁ d₂ _ _ | _, _, .impIntro2 _ _ d₁ d₂ _ _
  | _, _, .impIntroN2 _ d₁ d₂ _ _ | _, _, .impAndIntro _ d₁ d₂
  | _, _, .impOrIntro _ d₁ d₂ | _, _, .impTrIntro _ d₁ d₂ =>
      d₁.NoMajorBotElim ∧ d₂.NoMajorBotElim
  | _, _, .andElimLeft maj | _, _, .andElimRight maj => ¬ maj.IsBotElim ∧ maj.NoMajorBotElim
  | _, _, .orIntroLeft _ d | _, _, .orIntroRight _ d | _, _, .botElim _ d
  | _, _, .impIntro _ d _ | _, _, .impIntroHatC _ _ d _ | _, _, .impIntroHatD _ _ d _ =>
      d.NoMajorBotElim
  | _, _, .orElim maj min₁ min₂ =>
      ¬ maj.IsBotElim ∧ maj.NoMajorBotElim ∧ min₁.NoMajorBotElim ∧ min₂.NoMajorBotElim
  | _, _, .impElim maj min => ¬ maj.IsBotElim ∧ maj.NoMajorBotElim ∧ min.NoMajorBotElim
  | _, _, .impIntroN _ d₀ d₁ d₂ d₃ _ _ _ _ =>
      d₀.NoMajorBotElim ∧ d₁.NoMajorBotElim ∧ d₂.NoMajorBotElim ∧ d₃.NoMajorBotElim

/-- Partition of root rules into `IsAssumptionOrNonOrElim`, `IsIntroOrOrElim`, and `IsBotElim`. -/
theorem isAssumptionOrNonOrElim_iff (d : NatDedDeriv L Δ A) :
    d.IsAssumptionOrNonOrElim ↔ ¬ d.IsIntroOrOrElim ∧ ¬ d.IsBotElim := by
  cases d <;> simp [IsIntroOrOrElim, IsBotElim]

/-- List of all cut formula occurrences in `d : NatDedDeriv L Δ A`: at each elimination rule, the
major premise formula is prepended iff its derivation satisfies `IsIntroOrOrElim`, concatenated
with the cut formulas of all immediate subderivations. -/
noncomputable def cutFormulas : {Δ : Set (IntFormula P)} → {A : IntFormula P} →
    NatDedDeriv L Δ A → List (IntFormula P)
  | _, _, .hyp _ => []
  | _, _, .andIntro d₁ d₂ | _, _, .impIntro1 _ _ d₁ d₂ _ _ | _, _, .impIntro2 _ _ d₁ d₂ _ _
  | _, _, .impIntroN2 _ d₁ d₂ _ _ | _, _, .impAndIntro _ d₁ d₂
  | _, _, .impOrIntro _ d₁ d₂ | _, _, .impTrIntro _ d₁ d₂ => d₁.cutFormulas ++ d₂.cutFormulas
  | _, _, @NatDedDeriv.andElimLeft _ _ _ A B maj | _, _, @NatDedDeriv.andElimRight _ _ _ A B maj =>
      if maj.IsIntroOrOrElim then (A.and B) :: maj.cutFormulas else maj.cutFormulas
  | _, _, .orIntroLeft _ d | _, _, .orIntroRight _ d | _, _, .botElim _ d
  | _, _, .impIntro _ d _ | _, _, .impIntroHatC _ _ d _ | _, _, .impIntroHatD _ _ d _ =>
      d.cutFormulas
  | _, _, @NatDedDeriv.orElim _ _ _ _ _ A B _ maj min₁ min₂ =>
      (if maj.IsIntroOrOrElim then [A.or B] else []) ++
        maj.cutFormulas ++ min₁.cutFormulas ++ min₂.cutFormulas
  | _, _, @NatDedDeriv.impElim _ _ _ A B maj min =>
      (if maj.IsIntroOrOrElim then [A.imp B] else []) ++ maj.cutFormulas ++ min.cutFormulas
  | _, _, .impIntroN _ d₀ d₁ d₂ d₃ _ _ _ _ =>
      d₀.cutFormulas ++ d₁.cutFormulas ++ d₂.cutFormulas ++ d₃.cutFormulas

/-- Normality is equivalent to having no cut formulas and no `botElim` major premise. -/
theorem isNormal_iff_cutFormulas_eq_nil_and_noMajorBotElim (d : NatDedDeriv L Δ A) :
    d.IsNormal ↔ d.cutFormulas = [] ∧ d.NoMajorBotElim := by
  induction d with
  | hyp _ => simp [cutFormulas, NoMajorBotElim]
  | andIntro _ _ ih₁ ih₂ | impIntro1 _ _ _ _ _ _ ih₁ ih₂ | impIntro2 _ _ _ _ _ _ ih₁ ih₂
  | impIntroN2 _ _ _ _ _ ih₁ ih₂ | impAndIntro _ _ _ ih₁ ih₂
  | impOrIntro _ _ _ ih₁ ih₂ | impTrIntro _ _ _ ih₁ ih₂ =>
    simp only [IsNormal, cutFormulas, NoMajorBotElim, List.append_eq_nil_iff, ih₁, ih₂]
    exact ⟨fun ⟨⟨c₁, b₁⟩, c₂, b₂⟩ ↦ ⟨⟨c₁, c₂⟩, b₁, b₂⟩,
      fun ⟨⟨c₁, c₂⟩, b₁, b₂⟩ ↦ ⟨⟨c₁, b₁⟩, c₂, b₂⟩⟩
  | orIntroLeft _ _ ih | orIntroRight _ _ ih | botElim _ _ ih
  | impIntro _ _ _ ih | impIntroHatC _ _ _ _ ih | impIntroHatD _ _ _ _ ih => exact ih
  | impIntroN _ _ _ _ _ _ _ _ _ ih₀ ih₁ ih₂ ih₃ =>
    simp only [IsNormal, cutFormulas, NoMajorBotElim, List.append_eq_nil_iff, ih₀, ih₁, ih₂, ih₃]
    exact ⟨fun ⟨⟨c₀, b₀⟩, ⟨c₁, b₁⟩, ⟨c₂, b₂⟩, c₃, b₃⟩ ↦ ⟨⟨⟨⟨c₀, c₁⟩, c₂⟩, c₃⟩, b₀, b₁, b₂, b₃⟩,
      fun ⟨⟨⟨⟨c₀, c₁⟩, c₂⟩, c₃⟩, b₀, b₁, b₂, b₃⟩ ↦ ⟨⟨c₀, b₀⟩, ⟨c₁, b₁⟩, ⟨c₂, b₂⟩, c₃, b₃⟩⟩
  | andElimLeft maj ih | andElimRight maj ih =>
    simp only [IsNormal, isAssumptionOrNonOrElim_iff, cutFormulas, NoMajorBotElim, ih]
    by_cases h : maj.IsIntroOrOrElim
    · simp [h]
    · simp only [h, not_false_eq_true, ↓reduceIte, true_and]
      exact and_left_comm
  | impElim maj min ihmaj ihmin =>
    simp only [isNormal_impElim, isAssumptionOrNonOrElim_iff, cutFormulas, NoMajorBotElim,
      List.append_eq_nil_iff, ihmaj, ihmin]
    by_cases h : maj.IsIntroOrOrElim
    · simp [h]
    · simp only [h, not_false_eq_true, ↓reduceIte, true_and]
      exact ⟨fun ⟨nb, ⟨cm, bm⟩, cn, bn⟩ ↦ ⟨⟨cm, cn⟩, nb, bm, bn⟩,
        fun ⟨⟨cm, cn⟩, nb, bm, bn⟩ ↦ ⟨nb, ⟨cm, bm⟩, cn, bn⟩⟩
  | orElim maj min₁ min₂ ihmaj ih₁ ih₂ =>
    simp only [isNormal_orElim, isAssumptionOrNonOrElim_iff, cutFormulas, NoMajorBotElim,
      List.append_eq_nil_iff, ihmaj, ih₁, ih₂]
    by_cases h : maj.IsIntroOrOrElim
    · simp [h]
    · simp only [h, not_false_eq_true, ↓reduceIte, true_and]
      exact ⟨fun ⟨nb, ⟨cm, bm⟩, ⟨c₁, b₁⟩, c₂, b₂⟩ ↦ ⟨⟨⟨cm, c₁⟩, c₂⟩, nb, bm, b₁, b₂⟩,
        fun ⟨⟨⟨cm, c₁⟩, c₂⟩, nb, bm, b₁, b₂⟩ ↦ ⟨nb, ⟨cm, bm⟩, ⟨c₁, b₁⟩, c₂, b₂⟩⟩

/-- Every normal derivation has no cut formulas (`d.cutFormulas = []`). -/
theorem IsNormal.cutFormulas_eq_nil {d : NatDedDeriv L Δ A} (hd : d.IsNormal) :
    d.cutFormulas = [] :=
  ((isNormal_iff_cutFormulas_eq_nil_and_noMajorBotElim d).mp hd).1

/-- Converse characterization: a cut-free derivation with no `botElim` major premise is normal. -/
theorem isNormal_of_cutFormulas_eq_nil {d : NatDedDeriv L Δ A} (hcut : d.cutFormulas = [])
    (hbot : d.NoMajorBotElim) : d.IsNormal :=
  (isNormal_iff_cutFormulas_eq_nil_and_noMajorBotElim d).mpr ⟨hcut, hbot⟩

/-- Substituting `dSub` at a matching hypothesis `hyp A` yields `dSub`. -/
@[simp] theorem subst_hyp_self {Δ_sub : Set (IntFormula P)} (dSub : NatDedDeriv L Δ_sub A) :
    subst A dSub (.hyp A) = ⟨Δ_sub, ⟨Set.subset_union_right⟩, dSub⟩ := by
  simp [subst]

/-- Substituting `dSub` for `A` at a distinct hypothesis `hyp B` (`B ≠ A`) leaves `hyp B` intact. -/
theorem subst_hyp_of_ne {Δ_sub : Set (IntFormula P)} (dSub : NatDedDeriv L Δ_sub A)
    (hBA : B ≠ A) :
    subst A dSub (.hyp B) =
      ⟨{B}, ⟨by
        intro x hx; rw [Set.mem_singleton_iff.mp hx]
        exact Set.mem_union_left _ ⟨Set.mem_singleton B, hBA⟩⟩, .hyp B⟩ := by
  simp only [subst]
  exact dite_eq_right_of_eq_false (eq_false hBA)

/-- Behavior of `IsIntroOrOrElim` under `NatDedDeriv.subst`. -/
theorem isIntroOrOrElim_subst {Δ_sub : Set (IntFormula P)} (dSub : NatDedDeriv L Δ_sub A)
    (d : NatDedDeriv L Δ B) (h : (subst A dSub d).2.2.IsIntroOrOrElim) :
    d.IsIntroOrOrElim ∨ (B = A ∧ dSub.IsIntroOrOrElim) := by
  cases d with
  | hyp =>
    by_cases hBA : B = A
    · subst hBA
      rw [subst_hyp_self] at h
      exact Or.inr ⟨rfl, h⟩
    · rw [subst_hyp_of_ne dSub hBA] at h
      exact False.elim h
  | andElimLeft _ | andElimRight _ | impElim _ _ | botElim _ _ =>
    exact False.elim h
  | _ => exact Or.inl trivial

/-- Every cut formula of `(subst A dSub d).2.2` belongs to `d.cutFormulas`, belongs to
`dSub.cutFormulas`, or equals `A`. -/
theorem mem_cutFormulas_subst {Δ_sub : Set (IntFormula P)} (dSub : NatDedDeriv L Δ_sub A)
    (d : NatDedDeriv L Δ B) (hC : C ∈ (subst A dSub d).2.2.cutFormulas) :
    C ∈ d.cutFormulas ∨ C ∈ dSub.cutFormulas ∨ C = A := by
  induction d with
  | hyp X =>
    by_cases hXA : X = A
    · subst hXA
      rw [subst_hyp_self] at hC
      exact Or.inr (Or.inl hC)
    · rw [subst_hyp_of_ne dSub hXA] at hC
      exact False.elim (List.not_mem_nil hC)
  | andIntro _ _ ih₁ ih₂ | impAndIntro _ _ _ ih₁ ih₂
  | impOrIntro _ _ _ ih₁ ih₂ | impTrIntro _ _ _ ih₁ ih₂ =>
    simp only [subst, cutFormulas, List.mem_append] at hC ⊢
    rcases hC with hC | hC
    · exact (ih₁ hC).imp Or.inl id
    · exact (ih₂ hC).imp Or.inr id
  | orIntroLeft _ _ ih | orIntroRight _ _ ih | botElim _ _ ih => exact ih hC
  | impIntro _ _ _ | impIntro1 _ _ _ _ _ _ | impIntro2 _ _ _ _ _ _
  | impIntroN _ _ _ _ _ _ _ _ _ | impIntroN2 _ _ _ _ _
  | impIntroHatC _ _ _ _ | impIntroHatD _ _ _ _ => exact Or.inl hC
  | andElimLeft maj ih | andElimRight maj ih =>
    simp only [subst, cutFormulas] at hC ⊢
    split_ifs at hC with h'
    · rcases List.mem_cons.mp hC with rfl | hmem
      · rcases isIntroOrOrElim_subst dSub maj h' with hm | ⟨hEq, _⟩
        · exact Or.inl (by simp [hm])
        · exact Or.inr (Or.inr hEq)
      · exact (ih hmem).imp (fun hm ↦ by split_ifs <;> simp [hm]) id
    · exact (ih hC).imp (fun hm ↦ by split_ifs <;> simp [hm]) id
  | impElim _ _ _ ihmin =>
    simp only [subst, cutFormulas, List.mem_append] at hC ⊢
    rcases hC with (hhead | hmaj) | hmin
    · exact Or.inl (Or.inl (Or.inl hhead))
    · exact Or.inl (Or.inl (Or.inr hmaj))
    · exact (ihmin hmin).imp Or.inr id
  | @orElim _ _ _ U V _ maj _ _ ihmaj ih₁ ih₂ =>
    simp only [subst, cutFormulas, List.mem_append] at hC ⊢
    rcases hC with ((hhead | hmaj) | hmin₁) | hmin₂
    · split_ifs at hhead with h'
      · rw [List.mem_singleton.mp hhead]
        rcases isIntroOrOrElim_subst dSub maj h' with hm | ⟨hEq, _⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl (by simp [hm]))))
        · exact Or.inr (Or.inr hEq)
      · simp at hhead
    · exact (ihmaj hmaj).imp (fun hm ↦ Or.inl (Or.inl (Or.inr hm))) id
    · by_cases hU : U = A
      · subst hU
        rw [dite_eq_left_of_eq_true (eq_true rfl)] at hmin₁
        exact Or.inl (Or.inl (Or.inr hmin₁))
      · rw [dite_eq_right_of_eq_false (eq_false hU)] at hmin₁
        exact (ih₁ hmin₁).imp (fun hm ↦ Or.inl (Or.inr hm)) id
    · by_cases hV : V = A
      · subst hV
        rw [dite_eq_left_of_eq_true (eq_true rfl)] at hmin₂
        exact Or.inl (Or.inr hmin₂)
      · rw [dite_eq_right_of_eq_false (eq_false hV)] at hmin₂
        exact (ih₂ hmin₂).imp Or.inr id
end Normal
end NatDedDeriv

/-- Logical depth `dp(A)` of a propositional formula (`0` on variables and `⊥`, and
`max (dp A) (dp B) + 1` on binary connectives). -/
def logicalDepth {P : Type u} : IntFormula P → ℕ
  | .var _ | .bot => 0
  | .and A B | .or A B | .imp A B => max (logicalDepth A) (logicalDepth B) + 1
/-- Definitional unfolding of `logicalDepth`. -/
lemma logicalDepth_def {P : Type u} (A : IntFormula P) :
    logicalDepth A =
      match A with
      | .var _ | .bot => 0
      | .and B C | .or B C | .imp B C => max (logicalDepth B) (logicalDepth C) + 1 := by
  cases A <;> rfl
/-- Atomic variables have logical depth `0`. -/
@[simp, grind =] lemma logicalDepth_var {P : Type u} (p : P) : logicalDepth (.var p) = 0 := rfl
/-- Falsum `⊥` has logical depth `0`. -/
@[simp, grind =] lemma logicalDepth_bot {P : Type u} : logicalDepth (.bot : IntFormula P) = 0 := rfl
/-- Logical depth of `A.and B`. -/
@[simp, grind =] lemma logicalDepth_and {P : Type u} (A B : IntFormula P) :
    logicalDepth (A.and B) = max (logicalDepth A) (logicalDepth B) + 1 := rfl
/-- Logical depth of `A.or B`. -/
@[simp, grind =] lemma logicalDepth_or {P : Type u} (A B : IntFormula P) :
    logicalDepth (A.or B) = max (logicalDepth A) (logicalDepth B) + 1 := rfl
/-- Logical depth of `A.imp B`. -/
@[simp, grind =] lemma logicalDepth_imp {P : Type u} (A B : IntFormula P) :
    logicalDepth (A.imp B) = max (logicalDepth A) (logicalDepth B) + 1 := rfl
/-- Logical depth of `A.biimp B`. -/
@[simp, grind =] lemma logicalDepth_biimp {P : Type u} (A B : IntFormula P) :
    logicalDepth (A.biimp B) = max (logicalDepth A) (logicalDepth B) + 2 := by
  simp [IntFormula.biimp_def, Nat.max_comm]

/-- Formula rank `rk(A) := dp(A) + 1`, strictly positive on every formula. -/
def formulaRank {P : Type u} (A : IntFormula P) : ℕ := logicalDepth A + 1
/-- Definitional unfolding of `formulaRank`. -/
lemma formulaRank_def {P : Type u} (A : IntFormula P) : formulaRank A = logicalDepth A + 1 := rfl
/-- Every formula has strictly positive rank `0 < formulaRank A`. -/
@[simp] lemma formulaRank_pos {P : Type u} (A : IntFormula P) : 0 < formulaRank A :=
  Nat.succ_pos (logicalDepth A)
/-- Formula rank on an atomic variable is `1`. -/
@[simp, grind =] lemma formulaRank_var {P : Type u} (p : P) : formulaRank (.var p) = 1 := rfl
/-- Formula rank on falsum `⊥` is `1`. -/
@[simp, grind =] lemma formulaRank_bot {P : Type u} : formulaRank (.bot : IntFormula P) = 1 := rfl
/-- Formula rank of `A.and B` is `max (formulaRank A) (formulaRank B) + 1`. -/
@[simp, grind =] lemma formulaRank_and {P : Type u} (A B : IntFormula P) :
    formulaRank (A.and B) = max (formulaRank A) (formulaRank B) + 1 := by
  simp [formulaRank_def, Nat.succ_max_succ]
/-- Formula rank of `A.or B` is `max (formulaRank A) (formulaRank B) + 1`. -/
@[simp, grind =] lemma formulaRank_or {P : Type u} (A B : IntFormula P) :
    formulaRank (A.or B) = max (formulaRank A) (formulaRank B) + 1 := by
  simp [formulaRank_def, Nat.succ_max_succ]
/-- Formula rank of `A.imp B` is `max (formulaRank A) (formulaRank B) + 1`. -/
@[simp, grind =] lemma formulaRank_imp {P : Type u} (A B : IntFormula P) :
    formulaRank (A.imp B) = max (formulaRank A) (formulaRank B) + 1 := by
  simp [formulaRank_def, Nat.succ_max_succ]

namespace NatDedDeriv
variable {P : Type u} {L : SubintLogic}
/-- Cut rank of `d : NatDedDeriv L Δ A`: `0` if `d` is cut-free, else the maximum of
`formulaRank C` over `C ∈ d.cutFormulas`. -/
noncomputable def cutRank {Δ : Set (IntFormula P)} {A : IntFormula P} (d : NatDedDeriv L Δ A) :
    ℕ :=
  (d.cutFormulas.map formulaRank).foldr max 0
/-- Definitional unfolding of `NatDedDeriv.cutRank`. -/
lemma cutRank_def {Δ : Set (IntFormula P)} {A : IntFormula P} (d : NatDedDeriv L Δ A) :
    d.cutRank = (d.cutFormulas.map formulaRank).foldr max 0 := rfl

private lemma foldr_max_le_iff : ∀ (ns : List ℕ) (k : ℕ),
    ns.foldr max 0 ≤ k ↔ ∀ m ∈ ns, m ≤ k
  | [], _ => by simp
  | n :: ns, k => by simp [foldr_max_le_iff ns k]

private lemma exists_mem_foldr_max_eq : ∀ {ns : List ℕ}, ns ≠ [] → ∃ m ∈ ns, ns.foldr max 0 = m
  | [], h => (h rfl).elim
  | [n], _ => ⟨n, List.mem_singleton.mpr rfl, Nat.max_zero n⟩
  | n :: m :: ns, _ => by
    rcases exists_mem_foldr_max_eq (ns := m :: ns) (List.cons_ne_nil m ns) with ⟨r, hr, hreq⟩
    change ∃ x ∈ n :: m :: ns, max n ((m :: ns).foldr max 0) = x
    rw [hreq]
    rcases le_total n r with hnr | hrn
    · exact ⟨r, List.mem_cons_of_mem n hr, max_eq_right hnr⟩
    · exact ⟨n, List.mem_cons_self, max_eq_left hrn⟩

/-- Upper-bound characterization of `d.cutRank`: `d.cutRank ≤ k` iff every cut formula of `d` has
rank at most `k`. -/
theorem cutRank_le_iff {Δ : Set (IntFormula P)} {A : IntFormula P} (d : NatDedDeriv L Δ A)
    {k : ℕ} : d.cutRank ≤ k ↔ ∀ C ∈ d.cutFormulas, formulaRank C ≤ k := by
  simp [cutRank_def, foldr_max_le_iff]
/-- Every cut formula `C ∈ d.cutFormulas` has `formulaRank C ≤ d.cutRank`. -/
theorem formulaRank_le_cutRank_of_mem {Δ : Set (IntFormula P)} {A C : IntFormula P}
    (d : NatDedDeriv L Δ A) (hC : C ∈ d.cutFormulas) : formulaRank C ≤ d.cutRank :=
  (d.cutRank_le_iff.mp le_rfl) C hC
/-- `d.cutRank = 0` if and only if `d` has no cut formulas (`d.cutFormulas = []`). -/
@[simp, grind =] theorem cutRank_eq_zero_iff_cutFormulas_eq_nil {Δ : Set (IntFormula P)}
    {A : IntFormula P} (d : NatDedDeriv L Δ A) : d.cutRank = 0 ↔ d.cutFormulas = [] := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [cutRank_def, h]⟩
  cases hcs : d.cutFormulas with
  | nil => rfl
  | cons C cs =>
    have hle : formulaRank C ≤ 0 := h ▸ d.formulaRank_le_cutRank_of_mem (by simp [hcs])
    exact absurd hle (Nat.not_le_of_gt (formulaRank_pos C))
/-- Every normal derivation has cut rank `0`. -/
theorem IsNormal.cutRank_eq_zero {Δ : Set (IntFormula P)} {A : IntFormula P}
    {d : NatDedDeriv L Δ A} (hd : d.IsNormal) : d.cutRank = 0 :=
  (d.cutRank_eq_zero_iff_cutFormulas_eq_nil).mpr hd.cutFormulas_eq_nil
/-- When `d.cutFormulas ≠ []`, `d.cutRank` is attained by `formulaRank C` for some cut formula
`C ∈ d.cutFormulas` and bounds the rank of every cut formula in `d`. -/
theorem exists_mem_cutFormulas_cutRank_eq {Δ : Set (IntFormula P)} {A : IntFormula P}
    (d : NatDedDeriv L Δ A) (hne : d.cutFormulas ≠ []) :
    ∃ C ∈ d.cutFormulas,
      d.cutRank = formulaRank C ∧ ∀ C' ∈ d.cutFormulas, formulaRank C' ≤ d.cutRank := by
  rcases exists_mem_foldr_max_eq (by simpa using hne : d.cutFormulas.map formulaRank ≠ []) with
    ⟨m, hm, hmeq⟩
  rcases List.mem_map.mp hm with ⟨C, hC, rfl⟩
  exact ⟨C, hC, hmeq, fun C' hC' ↦ d.formulaRank_le_cutRank_of_mem hC'⟩
/-- Cut-rank bound under assumption substitution `NatDedDeriv.subst`. -/
theorem cutRank_subst_le {Δ Δ_sub : Set (IntFormula P)} {A B : IntFormula P}
    (dSub : NatDedDeriv L Δ_sub A) (d : NatDedDeriv L Δ B) :
    (subst A dSub d).2.2.cutRank ≤ max d.cutRank (max dSub.cutRank (formulaRank A)) := by
  rw [cutRank_le_iff]; intro C hC
  rcases mem_cutFormulas_subst dSub d hC with hd | hsub | rfl
  · exact (d.formulaRank_le_cutRank_of_mem hd).trans (le_max_left _ _)
  · exact (dSub.formulaRank_le_cutRank_of_mem hsub).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- Predicate asserting that the root rule of `d` is `(\vee E)` (`orElim`). -/
def IsOrElim : {Δ : Set (IntFormula P)} → {C : IntFormula P} → NatDedDeriv L Δ C → Prop
  | _, _, .orElim _ _ _ => True
  | _, _, .hyp _ | _, _, .andIntro _ _ | _, _, .andElimLeft _ | _, _, .andElimRight _
  | _, _, .orIntroLeft _ _ | _, _, .orIntroRight _ _ | _, _, .botElim _ _
  | _, _, .impIntro _ _ _ | _, _, .impElim _ _
  | _, _, .impIntro1 _ _ _ _ _ _ | _, _, .impIntro2 _ _ _ _ _ _
  | _, _, .impIntroN _ _ _ _ _ _ _ _ _ | _, _, .impIntroN2 _ _ _ _ _
  | _, _, .impIntroHatC _ _ _ _ | _, _, .impIntroHatD _ _ _ _
  | _, _, .impAndIntro _ _ _ | _, _, .impOrIntro _ _ _ | _, _, .impTrIntro _ _ _ => False

end NatDedDeriv

end Papers.arxiv_2412_00459
