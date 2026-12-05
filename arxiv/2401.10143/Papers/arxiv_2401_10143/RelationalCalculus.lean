module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ineke van der Berg, Andrea De Domenico, Giuseppe Greco, Krishna B. Manoorkar, Alessandra
Palmigiano, and Mattia Panettiere, "Labelled calculi for the logics of rough concepts",
arXiv:2401.10143 (v1), https://arxiv.org/abs/2401.10143v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2401_10143.LabelledSyntax

/-!
# Relational Labelled Calculi $\mathbf{R.L}$ and $\mathbf{R.L}\Sigma$

Proof system definitions for the relational labelled sequent calculus $\mathbf{R.L}$ and its
axiomatic extensions $\mathbf{R.L}\Sigma$ over multiset sequents.

## Main declarations

- `Papers.arxiv_2401_10143.RLDerives`: inductive derivability relation $\mathbf{R.L}\Sigma$
  for any set `S : Set ExtensionAxiom` of Table 1 extension axiom schemas, comprising initial,
  structural weakening, homogeneous cut, modal/polarity switch, approximation, pure-structure
  switch, adjunction, invertible propositional/modal logical, and extension rules.
- `Papers.arxiv_2401_10143.RLBasicDerives`: the basic calculus $\mathbf{R.L}$ with empty
  extension schema set (`RLDerives ∅`).
- `Papers.arxiv_2401_10143.RLDerives.mono`: monotonicity of `RLDerives S` in the schema set `S`.

## Source correspondence

- `main.tex`, `arXiv:2401.10143v1`:
  `RLDerives`, `RLBasicDerives`, `RLDerives.mono`.

## Formalization Notes

- In `main.tex`, the second rule labelled
  $S_{a\Box x}$ prints premise $\Gamma, a : A \vdash a R_\Box x, \Delta$ (duplicating the first
  $S_{a\Box x}$ premise) above $\Gamma, y :: A \vdash b R_\Box x \Rightarrow b I y, \Delta$;
  `RLDerives.switchBox2` uses the converse premise $\Gamma, a R_\Box x \vdash a : A, \Delta$ dual
  to $S_{x\Box a}$ (and the printed orientation is refuted in `PrintedRuleCounterexamples.lean`).
- In `main.tex`, the switch-rule footnote
  states only that premise formula labels do not occur in $\Gamma, \Delta$; following the general
  eigenvariable convention in `kent_calculus.tex`, `RLDerives`
  requires each premise eigenvariable not to occur anywhere in the conclusion sequent (including
  parametric active labels in the conclusion, such as `b ≠ a` in `switchDia1`).
- In `main.tex`, Table 1 prints
  $\Diamond p \vdash \Diamond\Diamond p$ in the row for the $\Diamond$-transitivity rule; `S`
  indexes `ExtensionAxiom.diaTrans` ($\Diamond\Diamond p \vdash \Diamond p$) matching Proposition 1
  and the preliminary axiom table (`RLDerives.extDiaTrans` is sound for
  $\Diamond\Diamond p \vdash \Diamond p$, whereas $\Diamond p \vdash \Diamond\Diamond p$ fails).
-/

@[expose] public section

namespace Papers.arxiv_2401_10143

universe u w

/-- Derivability in the relational labelled sequent calculus $\mathbf{R.L}\Sigma$ extending
$\mathbf{R.L}$ with the Table 1 structural rules for extension schemas in `S`. -/
inductive RLDerives {ObjLbl FeatLbl : Type u} {PropVar : Type w} (S : Set ExtensionAxiom) :
    Multiset (SeqItem ObjLbl FeatLbl PropVar) → Multiset (SeqItem ObjLbl FeatLbl PropVar) → Prop
  /-- Atomic object identity rule $\mathrm{Id}_{a:p}$. -/
  | idObj (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) (a : ObjLbl) (p : PropVar) :
      RLDerives S (.objForm a (.var p) ::ₘ Γ) (.objForm a (.var p) ::ₘ Δ)
  /-- Atomic feature identity rule $\mathrm{Id}_{x::p}$. -/
  | idFeat (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) (x : FeatLbl) (p : PropVar) :
      RLDerives S (.featForm x (.var p) ::ₘ Γ) (.featForm x (.var p) ::ₘ Δ)
  /-- Right $\bot$ axiom $\Gamma \vdash x :: \bot, \Delta$. -/
  | botR (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) (x : FeatLbl) :
      RLDerives S Γ (.featForm x .bot ::ₘ Δ)
  /-- Right $\top$ axiom $\Gamma \vdash a : \top, \Delta$. -/
  | topR (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) (a : ObjLbl) :
      RLDerives S Γ (.objForm a .top ::ₘ Δ)
  /-- Left structural weakening rule $W_L$. -/
  | wkL {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (γ : SeqItem ObjLbl FeatLbl PropVar) :
      RLDerives S Γ Δ → RLDerives S (γ ::ₘ Γ) Δ
  /-- Right structural weakening rule $W_R$. -/
  | wkR {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (δ : SeqItem ObjLbl FeatLbl PropVar) :
      RLDerives S Γ Δ → RLDerives S Γ (δ ::ₘ Δ)
  /-- Homogeneous object cut rule $\mathrm{Cut}_{aa}$. -/
  | cutObj {Γ Δ Γ' Δ' : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (a : ObjLbl)
      (φ : Formula PropVar) :
      RLDerives S Γ (.objForm a φ ::ₘ Δ) →
      RLDerives S (.objForm a φ ::ₘ Γ') Δ' →
      RLDerives S (Γ + Γ') (Δ + Δ')
  /-- Homogeneous feature cut rule $\mathrm{Cut}_{xx}$. -/
  | cutFeat {Γ Δ Γ' Δ' : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (x : FeatLbl)
      (φ : Formula PropVar) :
      RLDerives S Γ (.featForm x φ ::ₘ Δ) →
      RLDerives S (.featForm x φ ::ₘ Γ') Δ' →
      RLDerives S (Γ + Γ') (Δ + Δ')
  /-- Polarity switch rule $S_{xa}$. -/
  | switchXA {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (x : FeatLbl) (a : ObjLbl)
      (φ ψ : Formula PropVar) (hFresh : Sequent.FeatFresh x Γ Δ) :
      RLDerives S (.featForm x ψ ::ₘ Γ) (.featForm x φ ::ₘ Δ) →
      RLDerives S (.objForm a φ ::ₘ Γ) (.objForm a ψ ::ₘ Δ)
  /-- Polarity switch rule $S_{ax}$. -/
  | switchAX {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (a : ObjLbl) (x : FeatLbl)
      (φ ψ : Formula PropVar) (hFresh : Sequent.ObjFresh a Γ Δ) :
      RLDerives S (.objForm a φ ::ₘ Γ) (.objForm a ψ ::ₘ Δ) →
      RLDerives S (.featForm x ψ ::ₘ Γ) (.featForm x φ ::ₘ Δ)
  /-- First $\Diamond$-type modal switch rule $S_{a\Diamond x}$ (for $R \in \{R_\Diamond,
  R_\Diamondblack\}$). -/
  | switchDia1 {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {R : RelExpr .feat .obj}
      (hR : R.IsSwitchXA) (b a : ObjLbl) (x : FeatLbl) (φ : Formula PropVar)
      (hFresh : Sequent.ObjFresh b Γ Δ) (hne : b ≠ a) :
      RLDerives S (SeqItem.impRelXA R b a ::ₘ Γ) (.objForm b φ ::ₘ Δ) →
      RLDerives S (.featForm x φ ::ₘ Γ) (.rel R x a ::ₘ Δ)
  /-- Inverse of the first $\Diamond$-type modal switch rule $S_{x\Diamond a}$. -/
  | switchDia1Inv {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {R : RelExpr .feat .obj}
      (hR : R.IsSwitchXA) (x : FeatLbl) (b a : ObjLbl) (φ : Formula PropVar)
      (hFresh : Sequent.FeatFresh x Γ Δ) :
      RLDerives S (.featForm x φ ::ₘ Γ) (.rel R x a ::ₘ Δ) →
      RLDerives S (SeqItem.impRelXA R b a ::ₘ Γ) (.objForm b φ ::ₘ Δ)
  /-- Second $\Diamond$-type modal switch rule $S_{a\Diamond x}$ (for $R \in \{R_\Diamond,
  R_\Diamondblack\}$). -/
  | switchDia2 {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {R : RelExpr .feat .obj}
      (hR : R.IsSwitchXA) (b a : ObjLbl) (x : FeatLbl) (φ : Formula PropVar)
      (hFresh : Sequent.ObjFresh b Γ Δ) (hne : b ≠ a) :
      RLDerives S (.objForm b φ ::ₘ Γ) (SeqItem.impRelXA R b a ::ₘ Δ) →
      RLDerives S (.rel R x a ::ₘ Γ) (.featForm x φ ::ₘ Δ)
  /-- Inverse of the second $\Diamond$-type modal switch rule $S_{x\Diamond a}$. -/
  | switchDia2Inv {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {R : RelExpr .feat .obj}
      (hR : R.IsSwitchXA) (x : FeatLbl) (b a : ObjLbl) (φ : Formula PropVar)
      (hFresh : Sequent.FeatFresh x Γ Δ) :
      RLDerives S (.rel R x a ::ₘ Γ) (.featForm x φ ::ₘ Δ) →
      RLDerives S (.objForm b φ ::ₘ Γ) (SeqItem.impRelXA R b a ::ₘ Δ)
  /-- First $\Box$-type modal switch rule $S_{a\Box x}$ (for $R \in \{R_\Box, R_\blacksquare\}$). -/
  | switchBox1 {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {R : RelExpr .obj .feat}
      (hR : R.IsSwitchAX) (a : ObjLbl) (y x : FeatLbl) (φ : Formula PropVar)
      (hFresh : Sequent.ObjFresh a Γ Δ) :
      RLDerives S (.objForm a φ ::ₘ Γ) (.rel R a x ::ₘ Δ) →
      RLDerives S (SeqItem.impRelAX R y x ::ₘ Γ) (.featForm y φ ::ₘ Δ)
  /-- Inverse of the first $\Box$-type modal switch rule $S_{x\Box a}$. -/
  | switchBox1Inv {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {R : RelExpr .obj .feat}
      (hR : R.IsSwitchAX) (y x : FeatLbl) (a : ObjLbl) (φ : Formula PropVar)
      (hFresh : Sequent.FeatFresh y Γ Δ) (hne : y ≠ x) :
      RLDerives S (SeqItem.impRelAX R y x ::ₘ Γ) (.featForm y φ ::ₘ Δ) →
      RLDerives S (.objForm a φ ::ₘ Γ) (.rel R a x ::ₘ Δ)
  /-- Second $\Box$-type modal switch rule $S_{a\Box x}$ (repaired premise $\Gamma, a R x \vdash
  a : \varphi, \Delta$, for $R \in \{R_\Box, R_\blacksquare\}$). -/
  | switchBox2 {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {R : RelExpr .obj .feat}
      (hR : R.IsSwitchAX) (a : ObjLbl) (y x : FeatLbl) (φ : Formula PropVar)
      (hFresh : Sequent.ObjFresh a Γ Δ) :
      RLDerives S (.rel R a x ::ₘ Γ) (.objForm a φ ::ₘ Δ) →
      RLDerives S (.featForm y φ ::ₘ Γ) (SeqItem.impRelAX R y x ::ₘ Δ)
  /-- Inverse of the second $\Box$-type modal switch rule $S_{x\Box a}$. -/
  | switchBox2Inv {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {R : RelExpr .obj .feat}
      (hR : R.IsSwitchAX) (y x : FeatLbl) (a : ObjLbl) (φ : Formula PropVar)
      (hFresh : Sequent.FeatFresh y Γ Δ) (hne : y ≠ x) :
      RLDerives S (.featForm y φ ::ₘ Γ) (SeqItem.impRelAX R y x ::ₘ Δ) →
      RLDerives S (.rel R a x ::ₘ Γ) (.objForm a φ ::ₘ Δ)
  /-- First ${\rhd}$-type modal switch rule $S_{x{\rhd}a}$ (for $R \in \{R_{\rhd},
  R_\blacktriangleright\}$). -/
  | switchRhd1 {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {R : RelExpr .obj .obj}
      (hR : R.IsSwitchAA) (y : FeatLbl) (c a : ObjLbl) (φ : Formula PropVar)
      (hFresh : Sequent.FeatFresh y Γ Δ) :
      RLDerives S (SeqItem.impRelAA R y a ::ₘ Γ) (.featForm y φ ::ₘ Δ) →
      RLDerives S (.objForm c φ ::ₘ Γ) (.rel R c a ::ₘ Δ)
  /-- Inverse of the first ${\rhd}$-type modal switch rule $S_{a{\rhd}x}$. -/
  | switchRhd1Inv {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {R : RelExpr .obj .obj}
      (hR : R.IsSwitchAA) (c a : ObjLbl) (y : FeatLbl) (φ : Formula PropVar)
      (hFresh : Sequent.ObjFresh c Γ Δ) (hne : c ≠ a) :
      RLDerives S (.objForm c φ ::ₘ Γ) (.rel R c a ::ₘ Δ) →
      RLDerives S (SeqItem.impRelAA R y a ::ₘ Γ) (.featForm y φ ::ₘ Δ)
  /-- Second ${\rhd}$-type modal switch rule $S_{x{\rhd}a}$ (for $R \in \{R_{\rhd},
  R_\blacktriangleright\}$). -/
  | switchRhd2 {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {R : RelExpr .obj .obj}
      (hR : R.IsSwitchAA) (y : FeatLbl) (c a : ObjLbl) (φ : Formula PropVar)
      (hFresh : Sequent.FeatFresh y Γ Δ) :
      RLDerives S (.featForm y φ ::ₘ Γ) (SeqItem.impRelAA R y a ::ₘ Δ) →
      RLDerives S (.rel R c a ::ₘ Γ) (.objForm c φ ::ₘ Δ)
  /-- Inverse of the second ${\rhd}$-type modal switch rule $S_{a{\rhd}x}$. -/
  | switchRhd2Inv {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {R : RelExpr .obj .obj}
      (hR : R.IsSwitchAA) (c a : ObjLbl) (y : FeatLbl) (φ : Formula PropVar)
      (hFresh : Sequent.ObjFresh c Γ Δ) (hne : c ≠ a) :
      RLDerives S (.rel R c a ::ₘ Γ) (.objForm c φ ::ₘ Δ) →
      RLDerives S (.featForm y φ ::ₘ Γ) (SeqItem.impRelAA R y a ::ₘ Δ)
  /-- Feature approximation rule $\mathrm{approx}_x$. -/
  | approxX {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (x : FeatLbl) (a : ObjLbl)
      (φ : Formula PropVar) (hFresh : Sequent.FeatFresh x Γ Δ) :
      RLDerives S (.featForm x φ ::ₘ Γ) (.rel .iRel a x ::ₘ Δ) →
      RLDerives S Γ (.objForm a φ ::ₘ Δ)
  /-- Object approximation rule $\mathrm{approx}_a$. -/
  | approxA {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (a : ObjLbl) (x : FeatLbl)
      (φ : Formula PropVar) (hFresh : Sequent.ObjFresh a Γ Δ) :
      RLDerives S (.objForm a φ ::ₘ Γ) (.rel .iRel a x ::ₘ Δ) →
      RLDerives S Γ (.featForm x φ ::ₘ Δ)
  /-- Pure-structure switch rule $S(I;S)$. -/
  | pureSwitchIS {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {s₁ s₂ : PolaritySort}
      {T : RelExpr .feat s₁} {T' : RelExpr .feat s₂} (hT : T.IsPureT) (hT' : T'.IsPureT)
      (x : FeatLbl) (a : ObjLbl) (u : s₁.Label ObjLbl FeatLbl) (v : s₂.Label ObjLbl FeatLbl)
      (hFresh : Sequent.FeatFresh x Γ Δ) (hu : ¬ PolaritySort.hasFeatLbl x u)
      (hv : ¬ PolaritySort.hasFeatLbl x v) :
      RLDerives S (.rel T x u ::ₘ Γ) (.rel T' x v ::ₘ Δ) →
      RLDerives S (.rel (.comp .iRel T') a v ::ₘ Γ) (.rel (.comp .iRel T) a u ::ₘ Δ)
  /-- Inverse pure-structure switch rule $-S(I;S)$. -/
  | pureSwitchISInv {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {s₁ s₂ : PolaritySort}
      {T : RelExpr .feat s₁} {T' : RelExpr .feat s₂} (hT : T.IsPureT) (hT' : T'.IsPureT)
      (a : ObjLbl) (x : FeatLbl) (u : s₁.Label ObjLbl FeatLbl) (v : s₂.Label ObjLbl FeatLbl)
      (hFresh : Sequent.ObjFresh a Γ Δ) (hu : ¬ PolaritySort.hasObjLbl a u)
      (hv : ¬ PolaritySort.hasObjLbl a v) :
      RLDerives S (.rel (.comp .iRel T') a v ::ₘ Γ) (.rel (.comp .iRel T) a u ::ₘ Δ) →
      RLDerives S (.rel T x u ::ₘ Γ) (.rel T' x v ::ₘ Δ)
  /-- Pure-structure switch rule $S(J;T)$. -/
  | pureSwitchJT {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {s₁ s₂ : PolaritySort}
      {S₁ : RelExpr .obj s₁} {S₂ : RelExpr .obj s₂} (hS₁ : S₁.IsPureS) (hS₂ : S₂.IsPureS)
      (a : ObjLbl) (x : FeatLbl) (u : s₁.Label ObjLbl FeatLbl) (v : s₂.Label ObjLbl FeatLbl)
      (hFresh : Sequent.ObjFresh a Γ Δ) (hu : ¬ PolaritySort.hasObjLbl a u)
      (hv : ¬ PolaritySort.hasObjLbl a v) :
      RLDerives S (.rel S₁ a u ::ₘ Γ) (.rel S₂ a v ::ₘ Δ) →
      RLDerives S (.rel (.comp .jRel S₂) x v ::ₘ Γ) (.rel (.comp .jRel S₁) x u ::ₘ Δ)
  /-- Inverse pure-structure switch rule $-S(J;T)$. -/
  | pureSwitchJTInv {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {s₁ s₂ : PolaritySort}
      {S₁ : RelExpr .obj s₁} {S₂ : RelExpr .obj s₂} (hS₁ : S₁.IsPureS) (hS₂ : S₂.IsPureS)
      (x : FeatLbl) (a : ObjLbl) (u : s₁.Label ObjLbl FeatLbl) (v : s₂.Label ObjLbl FeatLbl)
      (hFresh : Sequent.FeatFresh x Γ Δ) (hu : ¬ PolaritySort.hasFeatLbl x u)
      (hv : ¬ PolaritySort.hasFeatLbl x v) :
      RLDerives S (.rel (.comp .jRel S₂) x v ::ₘ Γ) (.rel (.comp .jRel S₁) x u ::ₘ Δ) →
      RLDerives S (.rel S₁ a u ::ₘ Γ) (.rel S₂ a v ::ₘ Δ)
  /-- Pure-structure Galois closure right rule $\mathrm{Id}(I;J)_R$. -/
  | idIJR {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {s : PolaritySort}
      {S₁ : RelExpr .obj s} (hS₁ : S₁.IsPureS) (a : ObjLbl) (u : s.Label ObjLbl FeatLbl) :
      RLDerives S Γ (.rel S₁ a u ::ₘ Δ) →
      RLDerives S Γ (.rel (.comp .iRel (.comp .jRel S₁)) a u ::ₘ Δ)
  /-- Pure-structure Galois closure right rule $\mathrm{Id}(J;I)_R$. -/
  | idJIR {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {s : PolaritySort}
      {T : RelExpr .feat s} (hT : T.IsPureT) (x : FeatLbl) (u : s.Label ObjLbl FeatLbl) :
      RLDerives S Γ (.rel T x u ::ₘ Δ) →
      RLDerives S Γ (.rel (.comp .jRel (.comp .iRel T)) x u ::ₘ Δ)
  /-- Pure-structure Galois closure left rule $\mathrm{Id}(I;J)_L$. -/
  | idIJL {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {s : PolaritySort}
      {S₁ : RelExpr .obj s} (hS₁ : S₁.IsPureS) (a : ObjLbl) (u : s.Label ObjLbl FeatLbl) :
      RLDerives S (.rel S₁ a u ::ₘ Γ) Δ →
      RLDerives S (.rel (.comp .iRel (.comp .jRel S₁)) a u ::ₘ Γ) Δ
  /-- Pure-structure Galois closure left rule $\mathrm{Id}(J;I)_L$. -/
  | idJIL {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {s : PolaritySort}
      {T : RelExpr .feat s} (hT : T.IsPureT) (x : FeatLbl) (u : s.Label ObjLbl FeatLbl) :
      RLDerives S (.rel T x u ::ₘ Γ) Δ →
      RLDerives S (.rel (.comp .jRel (.comp .iRel T)) x u ::ₘ Γ) Δ
  /-- Adjunction rule ${\Diamond} \dashv {\blacksquare}$. -/
  | adjDiaBlackBox {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (x : FeatLbl) (a : ObjLbl) :
      RLDerives S Γ (.rel .rDia x a ::ₘ Δ) → RLDerives S Γ (.rel .rBlackBox a x ::ₘ Δ)
  /-- Inverse adjunction rule $({\Diamond} \dashv {\blacksquare})^{-1}$. -/
  | adjDiaBlackBoxInv {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (a : ObjLbl)
      (x : FeatLbl) :
      RLDerives S Γ (.rel .rBlackBox a x ::ₘ Δ) → RLDerives S Γ (.rel .rDia x a ::ₘ Δ)
  /-- Adjunction rule ${\Diamondblack} \dashv {\Box}$. -/
  | adjBlackDiaBox {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (a : ObjLbl) (x : FeatLbl) :
      RLDerives S Γ (.rel .rBox a x ::ₘ Δ) → RLDerives S Γ (.rel .rBlackDia x a ::ₘ Δ)
  /-- Inverse adjunction rule $({\Diamondblack} \dashv {\Box})^{-1}$. -/
  | adjBlackDiaBoxInv {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (x : FeatLbl)
      (a : ObjLbl) :
      RLDerives S Γ (.rel .rBlackDia x a ::ₘ Δ) → RLDerives S Γ (.rel .rBox a x ::ₘ Δ)
  /-- Adjunction rule ${\rhd} \dashv {\blacktriangleright}$. -/
  | adjRhdBlackRhd {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (a b : ObjLbl) :
      RLDerives S Γ (.rel .rRhd a b ::ₘ Δ) → RLDerives S Γ (.rel .rBlackRhd b a ::ₘ Δ)
  /-- Inverse adjunction rule $({\blacktriangleright} \dashv {\rhd})$. -/
  | adjRhdBlackRhdInv {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (a b : ObjLbl) :
      RLDerives S Γ (.rel .rBlackRhd a b ::ₘ Δ) → RLDerives S Γ (.rel .rRhd b a ::ₘ Δ)
  /-- Invertible left conjunction rule $\wedge_L$. -/
  | andL {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (a : ObjLbl) (φ ψ : Formula PropVar) :
      RLDerives S (.objForm a φ ::ₘ .objForm a ψ ::ₘ Γ) Δ →
      RLDerives S (.objForm a (.and φ ψ) ::ₘ Γ) Δ
  /-- Invertible right conjunction rule $\wedge_R$. -/
  | andR {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (a : ObjLbl) (φ ψ : Formula PropVar) :
      RLDerives S Γ (.objForm a φ ::ₘ Δ) → RLDerives S Γ (.objForm a ψ ::ₘ Δ) →
      RLDerives S Γ (.objForm a (.and φ ψ) ::ₘ Δ)
  /-- Invertible two-premise feature disjunction rule $\vee_L$ (introducing $x :: \varphi \vee \psi$
  on the right). -/
  | orL {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (x : FeatLbl) (φ ψ : Formula PropVar) :
      RLDerives S Γ (.featForm x φ ::ₘ Δ) → RLDerives S Γ (.featForm x ψ ::ₘ Δ) →
      RLDerives S Γ (.featForm x (.or φ ψ) ::ₘ Δ)
  /-- Invertible one-premise feature disjunction rule $\vee_R$ (introducing $x :: \varphi \vee \psi$
  on the left). -/
  | orR {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (x : FeatLbl) (φ ψ : Formula PropVar) :
      RLDerives S (.featForm x φ ::ₘ .featForm x ψ ::ₘ Γ) Δ →
      RLDerives S (.featForm x (.or φ ψ) ::ₘ Γ) Δ
  /-- Invertible left $\Box$ rule $\Box_L$. -/
  | boxL {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (a : ObjLbl) (x : FeatLbl)
      (φ : Formula PropVar) :
      RLDerives S (.objForm a (.box φ) ::ₘ Γ) (.featForm x φ ::ₘ .rel .rBox a x ::ₘ Δ) →
      RLDerives S (.objForm a (.box φ) ::ₘ Γ) (.rel .rBox a x ::ₘ Δ)
  /-- Invertible right $\Box$ rule $\Box_R$. -/
  | boxR {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (x : FeatLbl) (a : ObjLbl)
      (φ : Formula PropVar) (hFresh : Sequent.FeatFresh x Γ Δ) :
      RLDerives S (.featForm x φ ::ₘ Γ) (.rel .rBox a x ::ₘ Δ) →
      RLDerives S Γ (.objForm a (.box φ) ::ₘ Δ)
  /-- Invertible feature $\Diamond$ introduction rule $\Diamond_L$ (introducing $x :: \Diamond
  \varphi$ on the right). -/
  | diaL {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (a : ObjLbl) (x : FeatLbl)
      (φ : Formula PropVar) (hFresh : Sequent.ObjFresh a Γ Δ) :
      RLDerives S (.objForm a φ ::ₘ Γ) (.rel .rDia x a ::ₘ Δ) →
      RLDerives S Γ (.featForm x (.dia φ) ::ₘ Δ)
  /-- Invertible feature $\Diamond$ elimination rule $\Diamond_R$. -/
  | diaR {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (x : FeatLbl) (a : ObjLbl)
      (φ : Formula PropVar) :
      RLDerives S (.featForm x (.dia φ) ::ₘ Γ) (.objForm a φ ::ₘ .rel .rDia x a ::ₘ Δ) →
      RLDerives S (.featForm x (.dia φ) ::ₘ Γ) (.rel .rDia x a ::ₘ Δ)
  /-- Invertible left ${\rhd}$ rule ${\rhd}_L$. -/
  | rhdL {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (a b : ObjLbl) (φ : Formula PropVar) :
      RLDerives S (.objForm a (.rhd φ) ::ₘ Γ) (.objForm b φ ::ₘ .rel .rRhd a b ::ₘ Δ) →
      RLDerives S (.objForm a (.rhd φ) ::ₘ Γ) (.rel .rRhd a b ::ₘ Δ)
  /-- Invertible right ${\rhd}$ rule ${\rhd}_R$. -/
  | rhdR {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (b a : ObjLbl) (φ : Formula PropVar)
      (hFresh : Sequent.ObjFresh b Γ Δ) (hne : b ≠ a) :
      RLDerives S (.objForm b φ ::ₘ Γ) (.rel .rRhd a b ::ₘ Δ) →
      RLDerives S Γ (.objForm a (.rhd φ) ::ₘ Δ)
  /-- Extension structural rule for $\Box$-reflexivity ($\Box p \vdash p$). -/
  | extBoxRefl {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (h : .boxRefl ∈ S)
      (a : ObjLbl) (x : FeatLbl) :
      RLDerives S Γ (.rel .rBox a x ::ₘ Δ) → RLDerives S Γ (.rel .iRel a x ::ₘ Δ)
  /-- Extension structural rule for $\Diamond$-reflexivity ($p \vdash \Diamond p$). -/
  | extDiaRefl {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (h : .diaRefl ∈ S)
      (x : FeatLbl) (a : ObjLbl) :
      RLDerives S Γ (.rel .rDia x a ::ₘ Δ) → RLDerives S Γ (.rel .iRel a x ::ₘ Δ)
  /-- Extension structural rule for $\Box\Diamond$-symmetry ($p \vdash \Box\Diamond p$). -/
  | extBoxDiaSymm {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (h : .boxDiaSymm ∈ S)
      (x : FeatLbl) (a : ObjLbl) :
      RLDerives S Γ (.rel .rDia x a ::ₘ Δ) → RLDerives S Γ (.rel .rBlackDia x a ::ₘ Δ)
  /-- Extension structural rule for $\Diamond\Box$-symmetry ($\Diamond\Box p \vdash p$). -/
  | extDiaBoxSymm {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (h : .diaBoxSymm ∈ S)
      (x : FeatLbl) (a : ObjLbl) :
      RLDerives S Γ (.rel .rBlackDia x a ::ₘ Δ) → RLDerives S Γ (.rel .rDia x a ::ₘ Δ)
  /-- Extension structural rule for $\Box$-transitivity ($\Box p \vdash \Box\Box p$). -/
  | extBoxTrans {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (h : .boxTrans ∈ S)
      (a : ObjLbl) (z x : FeatLbl) :
      RLDerives S Γ (.rel .rBox a x ::ₘ Δ) →
      RLDerives S (SeqItem.impBox z x ::ₘ Γ) (.rel .rBox a z ::ₘ Δ)
  /-- Extension structural rule for $\Diamond$-transitivity ($\Diamond\Diamond p \vdash \Diamond
  p$). -/
  | extDiaTrans {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (h : .diaTrans ∈ S)
      (x : FeatLbl) (b a : ObjLbl) :
      RLDerives S Γ (.rel .rDia x a ::ₘ Δ) →
      RLDerives S (SeqItem.impDia b a ::ₘ Γ) (.rel .rDia x b ::ₘ Δ)
  /-- Extension structural rule for ${\rhd}$-symmetry ($p \vdash {\rhd}{\rhd} p$). -/
  | extRhdSymm {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (h : .rhdSymm ∈ S)
      (a b : ObjLbl) :
      RLDerives S Γ (.rel .rRhd a b ::ₘ Δ) → RLDerives S Γ (.rel .rRhd b a ::ₘ Δ)

/-- Derivability in the basic relational labelled sequent calculus $\mathbf{R.L}$ (with no
extension structural rules). -/
abbrev RLBasicDerives {ObjLbl FeatLbl : Type u} {PropVar : Type w} :
    Multiset (SeqItem ObjLbl FeatLbl PropVar) → Multiset (SeqItem ObjLbl FeatLbl PropVar) → Prop :=
  RLDerives (∅ : Set ExtensionAxiom)

namespace RLDerives

variable {ObjLbl FeatLbl : Type u} {PropVar : Type w}

/-- Derivability `RLDerives S` is monotone in the extension schema set `S`. -/
theorem mono {S₁ S₂ : Set ExtensionAxiom} (hsub : S₁ ⊆ S₂)
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (h : RLDerives S₁ Γ Δ) :
    RLDerives S₂ Γ Δ := by
  induction h with
  | idObj Γ Δ a p => exact .idObj Γ Δ a p
  | idFeat Γ Δ x p => exact .idFeat Γ Δ x p
  | botR Γ Δ x => exact .botR Γ Δ x
  | topR Γ Δ a => exact .topR Γ Δ a
  | wkL γ _ ih => exact .wkL γ ih
  | wkR δ _ ih => exact .wkR δ ih
  | cutObj a φ _ _ ih₁ ih₂ => exact .cutObj a φ ih₁ ih₂
  | cutFeat x φ _ _ ih₁ ih₂ => exact .cutFeat x φ ih₁ ih₂
  | switchXA x a φ ψ hFresh _ ih => exact .switchXA x a φ ψ hFresh ih
  | switchAX a x φ ψ hFresh _ ih => exact .switchAX a x φ ψ hFresh ih
  | switchDia1 hR b a x φ hFresh hne _ ih => exact .switchDia1 hR b a x φ hFresh hne ih
  | switchDia1Inv hR x b a φ hFresh _ ih => exact .switchDia1Inv hR x b a φ hFresh ih
  | switchDia2 hR b a x φ hFresh hne _ ih => exact .switchDia2 hR b a x φ hFresh hne ih
  | switchDia2Inv hR x b a φ hFresh _ ih => exact .switchDia2Inv hR x b a φ hFresh ih
  | switchBox1 hR a y x φ hFresh _ ih => exact .switchBox1 hR a y x φ hFresh ih
  | switchBox1Inv hR y x a φ hFresh hne _ ih => exact .switchBox1Inv hR y x a φ hFresh hne ih
  | switchBox2 hR a y x φ hFresh _ ih => exact .switchBox2 hR a y x φ hFresh ih
  | switchBox2Inv hR y x a φ hFresh hne _ ih => exact .switchBox2Inv hR y x a φ hFresh hne ih
  | switchRhd1 hR y c a φ hFresh _ ih => exact .switchRhd1 hR y c a φ hFresh ih
  | switchRhd1Inv hR c a y φ hFresh hne _ ih => exact .switchRhd1Inv hR c a y φ hFresh hne ih
  | switchRhd2 hR y c a φ hFresh _ ih => exact .switchRhd2 hR y c a φ hFresh ih
  | switchRhd2Inv hR c a y φ hFresh hne _ ih => exact .switchRhd2Inv hR c a y φ hFresh hne ih
  | approxX x a φ hFresh _ ih => exact .approxX x a φ hFresh ih
  | approxA a x φ hFresh _ ih => exact .approxA a x φ hFresh ih
  | pureSwitchIS hT hT' x a u v hFresh hu hv _ ih =>
    exact .pureSwitchIS hT hT' x a u v hFresh hu hv ih
  | pureSwitchISInv hT hT' a x u v hFresh hu hv _ ih =>
    exact .pureSwitchISInv hT hT' a x u v hFresh hu hv ih
  | pureSwitchJT hS₁ hS₂ a x u v hFresh hu hv _ ih =>
    exact .pureSwitchJT hS₁ hS₂ a x u v hFresh hu hv ih
  | pureSwitchJTInv hS₁ hS₂ x a u v hFresh hu hv _ ih =>
    exact .pureSwitchJTInv hS₁ hS₂ x a u v hFresh hu hv ih
  | idIJR hS₁ a u _ ih => exact .idIJR hS₁ a u ih
  | idJIR hT x u _ ih => exact .idJIR hT x u ih
  | idIJL hS₁ a u _ ih => exact .idIJL hS₁ a u ih
  | idJIL hT x u _ ih => exact .idJIL hT x u ih
  | adjDiaBlackBox x a _ ih => exact .adjDiaBlackBox x a ih
  | adjDiaBlackBoxInv a x _ ih => exact .adjDiaBlackBoxInv a x ih
  | adjBlackDiaBox a x _ ih => exact .adjBlackDiaBox a x ih
  | adjBlackDiaBoxInv x a _ ih => exact .adjBlackDiaBoxInv x a ih
  | adjRhdBlackRhd a b _ ih => exact .adjRhdBlackRhd a b ih
  | adjRhdBlackRhdInv a b _ ih => exact .adjRhdBlackRhdInv a b ih
  | andL a φ ψ _ ih => exact .andL a φ ψ ih
  | andR a φ ψ _ _ ih₁ ih₂ => exact .andR a φ ψ ih₁ ih₂
  | orL x φ ψ _ _ ih₁ ih₂ => exact .orL x φ ψ ih₁ ih₂
  | orR x φ ψ _ ih => exact .orR x φ ψ ih
  | boxL a x φ _ ih => exact .boxL a x φ ih
  | boxR x a φ hFresh _ ih => exact .boxR x a φ hFresh ih
  | diaL a x φ hFresh _ ih => exact .diaL a x φ hFresh ih
  | diaR x a φ _ ih => exact .diaR x a φ ih
  | rhdL a b φ _ ih => exact .rhdL a b φ ih
  | rhdR b a φ hFresh hne _ ih => exact .rhdR b a φ hFresh hne ih
  | extBoxRefl h a x _ ih => exact .extBoxRefl (hsub h) a x ih
  | extDiaRefl h x a _ ih => exact .extDiaRefl (hsub h) x a ih
  | extBoxDiaSymm h x a _ ih => exact .extBoxDiaSymm (hsub h) x a ih
  | extDiaBoxSymm h x a _ ih => exact .extDiaBoxSymm (hsub h) x a ih
  | extBoxTrans h a z x _ ih => exact .extBoxTrans (hsub h) a z x ih
  | extDiaTrans h x b a _ ih => exact .extDiaTrans (hsub h) x b a ih
  | extRhdSymm h a b _ ih => exact .extRhdSymm (hsub h) a b ih

end RLDerives

end Papers.arxiv_2401_10143
