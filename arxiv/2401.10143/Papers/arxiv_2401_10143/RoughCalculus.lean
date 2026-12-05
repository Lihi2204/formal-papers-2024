module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ineke van der Berg, Andrea De Domenico, Giuseppe Greco, Krishna B. Manoorkar, Alessandra
Palmigiano, and Mattia Panettiere, "Labelled calculi for the logics of rough concepts",
arXiv:2401.10143 (v1), https://arxiv.org/abs/2401.10143v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2401_10143.RoughContext
public import Papers.arxiv_2401_10143.RelationalCalculus
public import Papers.arxiv_2401_10143.SequentValidity

/-!
# Relational Labelled Calculus $\mathbf{R.L}\rho$ for Rough Formal Contexts

Proof system definition, rough relational sequent atoms, multiset monotonicity, and embedding of the
basic relational calculus $\mathbf{R.L}$ into $\mathbf{R.L}\rho$.

## Main declarations

- `Papers.arxiv_2401_10143.CompatibleRoughContext.toEnrichedContext_rBlackBox`,
  `Papers.arxiv_2401_10143.CompatibleRoughContext.toEnrichedContext_rBlackRhd`: relational
  identities $R_\blacksquare = S_\Box$ and $R_\blacktriangleright = E$ on `G.toEnrichedContext`.
- `Papers.arxiv_2401_10143.SeqItem.sBoxAtom`, `Papers.arxiv_2401_10143.SeqItem.sBlackDiaAtom`,
  `Papers.arxiv_2401_10143.SeqItem.eAtom`, `Papers.arxiv_2401_10143.SeqItem.impSBox`:
  rough sequent atoms $a S_\Box x$, $x S_{\Diamondblack} a$, $a E b$, and
  $(b S_\Box x \Rightarrow b I y)$ with their `Sat` characterizations.
- `Papers.arxiv_2401_10143.RLRhoDerives`: inductive derivability relation $\mathbf{R.L}\rho$
  extending the basic calculus $\mathbf{R.L}$ with the eight interdefinability rules
  (`swSf`, `swSfi`, `swSdf`, `swSdfi`, `swES`, `swESi`, `curryS`, `uncurryS`) and three
  equivalence-relation rules (`reflE`, `symE`, `transE`).
- `Papers.arxiv_2401_10143.RLRhoDerives.mono`, `Papers.arxiv_2401_10143.RLRhoDerives.ofBasic`:
  multiset monotonicity and conservative embedding of `RLBasicDerives` into `RLRhoDerives`.

## Source correspondence

- `main.tex`,
  `arXiv:2401.10143v1`: `SeqItem.sBoxAtom`, `SeqItem.sBlackDiaAtom`, `SeqItem.eAtom`,
  `SeqItem.impSBox`, `RLRhoDerives`, `RLRhoDerives.mono`, `RLRhoDerives.ofBasic`.

## Formalization Notes

- In `main.tex`, the
  displayed rules `swES` and `swESi` print $y S_{\Diamondblack} a$ in place of
  $y S_{\Diamondblack} c$ alongside the premise/conclusion atom $a E c$; `RLRhoDerives.swES` and
  `RLRhoDerives.swESi` use $y S_{\Diamondblack} c$.
- In `main.tex`, `curryS`
  carries side condition `**` ($b$ not occurring in $\Gamma, \Delta$), whereas `kent_calculus.tex`
  instantiates `curry` with `b = a` already in $\Gamma$; `RLRhoDerives.curryS` omits this
  unnecessary restriction, while `RLRhoDerives.uncurryS` includes `b ≠ a` alongside
  `Sequent.ObjFresh b Γ Δ`.
- In `main.tex`, `trans`
  is printed on the right of the turnstile ($\Gamma \vdash a E b, b E c, \Delta \implies
  \Gamma \vdash a E c, \Delta$), whereas `kent_calculus.tex` applies left-hand transitivity
  $\Gamma, b E a \vdash \Delta \implies \Gamma, b E c, c E a \vdash \Delta$; `RLRhoDerives.transE`
  formalizes this left-hand rule.
- In `main.tex`, the second $S_{a \Box x}$
  switch rule prints premise $\Gamma, a : A \vdash a R_\Box x, \Delta$; `RLRhoDerives.swBox4`
  uses the repaired converse premise $\Gamma, a R_\Box x \vdash a : A, \Delta$.
-/

@[expose] public section

namespace Papers.arxiv_2401_10143

universe u v w

section RoughSequentAtoms

namespace CompatibleRoughContext

variable {A : Type u} {X : Type v}

/-- In `G.toEnrichedContext`, the converse relation `RBlackBox` coincides with `G.strictBox`. -/
@[simp, grind =]
theorem toEnrichedContext_rBlackBox (G : CompatibleRoughContext A X) :
    G.toEnrichedContext.RBlackBox = G.strictBox := by
  funext a x
  exact propext EnrichedContext.rBlackBox_iff

/-- In `G.toEnrichedContext`, the converse relation `RBlackRhd` coincides with `G.E` by symmetry
of the equivalence relation `G.E`. -/
@[simp, grind =]
theorem toEnrichedContext_rBlackRhd (G : CompatibleRoughContext A X) :
    G.toEnrichedContext.RBlackRhd = G.E := by
  funext a b
  exact propext ⟨fun h ↦ G.equivE.symm (EnrichedContext.rBlackRhd_iff.mp h),
    fun h ↦ EnrichedContext.rBlackRhd_iff.mpr (G.equivE.symm h)⟩

end CompatibleRoughContext

namespace SeqItem

variable {ObjLbl FeatLbl : Type u} {A X : Type v} {PropVar : Type w}

/-- Relational sequent atom $a S_\Box x$ in $\mathbf{R.L}\rho$, represented by `RelExpr.rBox`. -/
abbrev sBoxAtom (a : ObjLbl) (x : FeatLbl) : SeqItem ObjLbl FeatLbl PropVar :=
  .rel .rBox a x

/-- Relational sequent atom $x S_{\Diamondblack} a$ in $\mathbf{R.L}\rho$, represented by
`RelExpr.rBlackDia`. -/
abbrev sBlackDiaAtom (x : FeatLbl) (a : ObjLbl) : SeqItem ObjLbl FeatLbl PropVar :=
  .rel .rBlackDia x a

/-- Indiscernibility sequent atom $a E b$ in $\mathbf{R.L}\rho$, represented by `RelExpr.rRhd`. -/
abbrev eAtom (a b : ObjLbl) : SeqItem ObjLbl FeatLbl PropVar :=
  .rel .rRhd a b

/-- Relational implication atom $(b S_\Box x \Rightarrow b I y)$ in $\mathbf{R.L}\rho$,
represented by `SeqItem.impBox y x`. -/
abbrev impSBox (y x : FeatLbl) : SeqItem ObjLbl FeatLbl PropVar :=
  impBox y x

/-- On `G.toEnrichedContext`, `sBoxAtom a x` is satisfied iff `G.strictBox (α a) (χ x)`. -/
theorem sat_sBoxAtom_iff (G : CompatibleRoughContext A X)
    (V : PropVar → Concept A X G.toEnrichedContext.I) (α : ObjLbl → A) (χ : FeatLbl → X)
    (a : ObjLbl) (x : FeatLbl) :
    (sBoxAtom a x).Sat G.toEnrichedContext V α χ ↔ G.strictBox (α a) (χ x) :=
  Iff.rfl

/-- On `G.toEnrichedContext`, `sBlackDiaAtom x a` is satisfied iff
`G.strictBlackDia (χ x) (α a)`. -/
theorem sat_sBlackDiaAtom_iff (G : CompatibleRoughContext A X)
    (V : PropVar → Concept A X G.toEnrichedContext.I) (α : ObjLbl → A) (χ : FeatLbl → X)
    (x : FeatLbl) (a : ObjLbl) :
    (sBlackDiaAtom x a).Sat G.toEnrichedContext V α χ ↔ G.strictBlackDia (χ x) (α a) := by
  simp only [sat_rel, RelExpr.eval_rBlackDia, PolaritySort.interpLbl_feat,
    PolaritySort.interpLbl_obj, G.toEnrichedContext_rBlackDia]

/-- On `G.toEnrichedContext`, `eAtom a b` is satisfied iff `G.E (α a) (α b)`. -/
theorem sat_eAtom_iff (G : CompatibleRoughContext A X)
    (V : PropVar → Concept A X G.toEnrichedContext.I) (α : ObjLbl → A) (χ : FeatLbl → X)
    (a b : ObjLbl) :
    (eAtom a b).Sat G.toEnrichedContext V α χ ↔ G.E (α a) (α b) :=
  Iff.rfl

/-- On `G.toEnrichedContext`, `impSBox y x` is satisfied iff
`∀ b : A, G.strictBox b (χ x) → G.I b (χ y)`. -/
theorem sat_impSBox_iff (G : CompatibleRoughContext A X)
    (V : PropVar → Concept A X G.toEnrichedContext.I) (α : ObjLbl → A) (χ : FeatLbl → X)
    (y x : FeatLbl) :
    (impSBox y x).Sat G.toEnrichedContext V α χ ↔ ∀ b : A, G.strictBox b (χ x) → G.I b (χ y) :=
  sat_impRelAX_iff

end SeqItem

end RoughSequentAtoms

section RoughLabelledCalculus

/-- Derivability relation $\Gamma \vdash_{\mathbf{R.L}\rho} \Delta$ of the relational labelled
sequent calculus $\mathbf{R.L}\rho$ for the non-distributive modal logic of compatible rough formal
contexts, extending the base calculus $\mathbf{R.L}$ with the eight interdefinability rules (`swSf`,
`swSfi`, `swSdf`, `swSdfi`, `swES`, `swESi`, `curryS`, `uncurryS`) and three equivalence-relation
rules (`reflE`, `symE`, `transE`). -/
inductive RLRhoDerives {ObjLbl FeatLbl : Type u} {PropVar : Type w} :
    Multiset (SeqItem ObjLbl FeatLbl PropVar) →
      Multiset (SeqItem ObjLbl FeatLbl PropVar) → Prop
  /-- Atomic object identity rule $\mathrm{Id}_{a:p}$. -/
  | axObj (Γ Δ) (a : ObjLbl) (p : PropVar) :
      RLRhoDerives (.objForm a (.var p) ::ₘ Γ) (.objForm a (.var p) ::ₘ Δ)
  /-- Atomic feature identity rule $\mathrm{Id}_{x::p}$. -/
  | axFeat (Γ Δ) (x : FeatLbl) (p : PropVar) :
      RLRhoDerives (.featForm x (.var p) ::ₘ Γ) (.featForm x (.var p) ::ₘ Δ)
  /-- Right $\bot$ axiom $\Gamma \vdash x :: \bot, \Delta$. -/
  | botR (Γ Δ) (x : FeatLbl) : RLRhoDerives Γ (.featForm x .bot ::ₘ Δ)
  /-- Right $\top$ axiom $\Gamma \vdash a : \top, \Delta$. -/
  | topR (Γ Δ) (a : ObjLbl) : RLRhoDerives Γ (.objForm a .top ::ₘ Δ)
  /-- Left structural weakening rule $W_L$. -/
  | wkLeft {Γ Δ} (γ) : RLRhoDerives Γ Δ → RLRhoDerives (γ ::ₘ Γ) Δ
  /-- Right structural weakening rule $W_R$. -/
  | wkRight {Γ Δ} (δ) : RLRhoDerives Γ Δ → RLRhoDerives Γ (δ ::ₘ Δ)
  /-- Homogeneous object cut rule $\mathrm{Cut}_{aa}$. -/
  | cutObj {Γ Δ Γ' Δ'} (a : ObjLbl) (φ : Formula PropVar) :
      RLRhoDerives Γ (.objForm a φ ::ₘ Δ) → RLRhoDerives (.objForm a φ ::ₘ Γ') Δ' →
      RLRhoDerives (Γ + Γ') (Δ + Δ')
  /-- Homogeneous feature cut rule $\mathrm{Cut}_{xx}$. -/
  | cutFeat {Γ Δ Γ' Δ'} (x : FeatLbl) (φ : Formula PropVar) :
      RLRhoDerives Γ (.featForm x φ ::ₘ Δ) → RLRhoDerives (.featForm x φ ::ₘ Γ') Δ' →
      RLRhoDerives (Γ + Γ') (Δ + Δ')
  /-- Polarity switch rule $S_{xa}$. -/
  | swFeatObj {Γ Δ} (x : FeatLbl) (a : ObjLbl) (φ ψ : Formula PropVar) :
      Sequent.FeatFresh x Γ Δ → RLRhoDerives (.featForm x ψ ::ₘ Γ) (.featForm x φ ::ₘ Δ) →
      RLRhoDerives (.objForm a φ ::ₘ Γ) (.objForm a ψ ::ₘ Δ)
  /-- Polarity switch rule $S_{ax}$. -/
  | swObjFeat {Γ Δ} (a : ObjLbl) (x : FeatLbl) (φ ψ : Formula PropVar) :
      Sequent.ObjFresh a Γ Δ → RLRhoDerives (.objForm a φ ::ₘ Γ) (.objForm a ψ ::ₘ Δ) →
      RLRhoDerives (.featForm x ψ ::ₘ Γ) (.featForm x φ ::ₘ Δ)
  /-- First $\Box$-type modal switch rule $S_{a\Box x}$. -/
  | swBox1 {Γ Δ} {R : RelExpr .obj .feat} (hR : R.IsSwitchAX) (a : ObjLbl) (y x : FeatLbl)
      (φ : Formula PropVar) : Sequent.ObjFresh a Γ Δ →
      RLRhoDerives (.objForm a φ ::ₘ Γ) (.rel R a x ::ₘ Δ) →
      RLRhoDerives (SeqItem.impRelAX R y x ::ₘ Γ) (.featForm y φ ::ₘ Δ)
  /-- Inverse of the first $\Box$-type modal switch rule $S_{x\Box a}$. -/
  | swBox2 {Γ Δ} {R : RelExpr .obj .feat} (hR : R.IsSwitchAX) (y x : FeatLbl) (a : ObjLbl)
      (φ : Formula PropVar) : Sequent.FeatFresh y Γ Δ → y ≠ x →
      RLRhoDerives (SeqItem.impRelAX R y x ::ₘ Γ) (.featForm y φ ::ₘ Δ) →
      RLRhoDerives (.objForm a φ ::ₘ Γ) (.rel R a x ::ₘ Δ)
  /-- Inverse of the second $\Box$-type modal switch rule $S_{x\Box a}$. -/
  | swBox3 {Γ Δ} {R : RelExpr .obj .feat} (hR : R.IsSwitchAX) (y x : FeatLbl) (a : ObjLbl)
      (φ : Formula PropVar) : Sequent.FeatFresh y Γ Δ → y ≠ x →
      RLRhoDerives (.featForm y φ ::ₘ Γ) (SeqItem.impRelAX R y x ::ₘ Δ) →
      RLRhoDerives (.rel R a x ::ₘ Γ) (.objForm a φ ::ₘ Δ)
  /-- Repaired second $\Box$-type modal switch rule $S_{a\Box x}$. -/
  | swBox4 {Γ Δ} {R : RelExpr .obj .feat} (hR : R.IsSwitchAX) (a : ObjLbl) (y x : FeatLbl)
      (φ : Formula PropVar) : Sequent.ObjFresh a Γ Δ →
      RLRhoDerives (.rel R a x ::ₘ Γ) (.objForm a φ ::ₘ Δ) →
      RLRhoDerives (.featForm y φ ::ₘ Γ) (SeqItem.impRelAX R y x ::ₘ Δ)
  /-- First $\Diamond$-type modal switch rule $S_{a\Diamond x}$. -/
  | swDia1 {Γ Δ} {R : RelExpr .feat .obj} (hR : R.IsSwitchXA) (b a : ObjLbl) (x : FeatLbl)
      (φ : Formula PropVar) : Sequent.ObjFresh b Γ Δ → b ≠ a →
      RLRhoDerives (SeqItem.impRelXA R b a ::ₘ Γ) (.objForm b φ ::ₘ Δ) →
      RLRhoDerives (.featForm x φ ::ₘ Γ) (.rel R x a ::ₘ Δ)
  /-- Inverse of the first $\Diamond$-type modal switch rule $S_{x\Diamond a}$. -/
  | swDia2 {Γ Δ} {R : RelExpr .feat .obj} (hR : R.IsSwitchXA) (x : FeatLbl) (b a : ObjLbl)
      (φ : Formula PropVar) : Sequent.FeatFresh x Γ Δ →
      RLRhoDerives (.featForm x φ ::ₘ Γ) (.rel R x a ::ₘ Δ) →
      RLRhoDerives (SeqItem.impRelXA R b a ::ₘ Γ) (.objForm b φ ::ₘ Δ)
  /-- Second $\Diamond$-type modal switch rule $S_{a\Diamond x}$. -/
  | swDia3 {Γ Δ} {R : RelExpr .feat .obj} (hR : R.IsSwitchXA) (b a : ObjLbl) (x : FeatLbl)
      (φ : Formula PropVar) : Sequent.ObjFresh b Γ Δ → b ≠ a →
      RLRhoDerives (.objForm b φ ::ₘ Γ) (SeqItem.impRelXA R b a ::ₘ Δ) →
      RLRhoDerives (.rel R x a ::ₘ Γ) (.featForm x φ ::ₘ Δ)
  /-- Inverse of the second $\Diamond$-type modal switch rule $S_{x\Diamond a}$. -/
  | swDia4 {Γ Δ} {R : RelExpr .feat .obj} (hR : R.IsSwitchXA) (x : FeatLbl) (b a : ObjLbl)
      (φ : Formula PropVar) : Sequent.FeatFresh x Γ Δ →
      RLRhoDerives (.rel R x a ::ₘ Γ) (.featForm x φ ::ₘ Δ) →
      RLRhoDerives (.objForm b φ ::ₘ Γ) (SeqItem.impRelXA R b a ::ₘ Δ)
  /-- First ${\rhd}$-type modal switch rule $S_{x{\rhd}a}$. -/
  | swRhd1 {Γ Δ} {R : RelExpr .obj .obj} (hR : R.IsSwitchAA) (y : FeatLbl) (c a : ObjLbl)
      (φ : Formula PropVar) : Sequent.FeatFresh y Γ Δ →
      RLRhoDerives (SeqItem.impRelAA R y a ::ₘ Γ) (.featForm y φ ::ₘ Δ) →
      RLRhoDerives (.objForm c φ ::ₘ Γ) (.rel R c a ::ₘ Δ)
  /-- Inverse of the first ${\rhd}$-type modal switch rule $S_{a{\rhd}x}$. -/
  | swRhd2 {Γ Δ} {R : RelExpr .obj .obj} (hR : R.IsSwitchAA) (c a : ObjLbl) (y : FeatLbl)
      (φ : Formula PropVar) : Sequent.ObjFresh c Γ Δ → c ≠ a →
      RLRhoDerives (.objForm c φ ::ₘ Γ) (.rel R c a ::ₘ Δ) →
      RLRhoDerives (SeqItem.impRelAA R y a ::ₘ Γ) (.featForm y φ ::ₘ Δ)
  /-- Second ${\rhd}$-type modal switch rule $S_{x{\rhd}a}$. -/
  | swRhd3 {Γ Δ} {R : RelExpr .obj .obj} (hR : R.IsSwitchAA) (y : FeatLbl) (c a : ObjLbl)
      (φ : Formula PropVar) : Sequent.FeatFresh y Γ Δ →
      RLRhoDerives (.featForm y φ ::ₘ Γ) (SeqItem.impRelAA R y a ::ₘ Δ) →
      RLRhoDerives (.rel R c a ::ₘ Γ) (.objForm c φ ::ₘ Δ)
  /-- Inverse of the second ${\rhd}$-type modal switch rule $S_{a{\rhd}x}$. -/
  | swRhd4 {Γ Δ} {R : RelExpr .obj .obj} (hR : R.IsSwitchAA) (c a : ObjLbl) (y : FeatLbl)
      (φ : Formula PropVar) : Sequent.ObjFresh c Γ Δ → c ≠ a →
      RLRhoDerives (.rel R c a ::ₘ Γ) (.objForm c φ ::ₘ Δ) →
      RLRhoDerives (.featForm y φ ::ₘ Γ) (SeqItem.impRelAA R y a ::ₘ Δ)
  /-- Feature approximation rule $\mathrm{approx}_x$. -/
  | approxX {Γ Δ} (x : FeatLbl) (a : ObjLbl) (φ : Formula PropVar) :
      Sequent.FeatFresh x Γ Δ → RLRhoDerives (.featForm x φ ::ₘ Γ) (.rel .iRel a x ::ₘ Δ) →
      RLRhoDerives Γ (.objForm a φ ::ₘ Δ)
  /-- Object approximation rule $\mathrm{approx}_a$. -/
  | approxA {Γ Δ} (a : ObjLbl) (x : FeatLbl) (φ : Formula PropVar) :
      Sequent.ObjFresh a Γ Δ → RLRhoDerives (.objForm a φ ::ₘ Γ) (.rel .iRel a x ::ₘ Δ) →
      RLRhoDerives Γ (.featForm x φ ::ₘ Δ)
  /-- Pure-structure switch rule $S(I;S)$. -/
  | psCompI {Γ Δ} {s₁ s₂ : PolaritySort} {T : RelExpr .feat s₁} {T' : RelExpr .feat s₂}
      (hT : T.IsPureT) (hT' : T'.IsPureT) (x : FeatLbl) (a : ObjLbl)
      (u : s₁.Label ObjLbl FeatLbl) (v : s₂.Label ObjLbl FeatLbl) :
      Sequent.FeatFresh x Γ Δ → ¬ PolaritySort.hasFeatLbl x u → ¬ PolaritySort.hasFeatLbl x v →
      RLRhoDerives (.rel T x u ::ₘ Γ) (.rel T' x v ::ₘ Δ) →
      RLRhoDerives (.rel (.comp .iRel T') a v ::ₘ Γ) (.rel (.comp .iRel T) a u ::ₘ Δ)
  /-- Inverse pure-structure switch rule $-S(I;S)$. -/
  | psCompIInv {Γ Δ} {s₁ s₂ : PolaritySort} {T : RelExpr .feat s₁} {T' : RelExpr .feat s₂}
      (hT : T.IsPureT) (hT' : T'.IsPureT) (a : ObjLbl) (x : FeatLbl)
      (u : s₁.Label ObjLbl FeatLbl) (v : s₂.Label ObjLbl FeatLbl) :
      Sequent.ObjFresh a Γ Δ → ¬ PolaritySort.hasObjLbl a u → ¬ PolaritySort.hasObjLbl a v →
      RLRhoDerives (.rel (.comp .iRel T') a v ::ₘ Γ) (.rel (.comp .iRel T) a u ::ₘ Δ) →
      RLRhoDerives (.rel T x u ::ₘ Γ) (.rel T' x v ::ₘ Δ)
  /-- Pure-structure switch rule $S(J;T)$. -/
  | psCompJ {Γ Δ} {s₁ s₂ : PolaritySort} {S : RelExpr .obj s₁} {S' : RelExpr .obj s₂}
      (hS : S.IsPureS) (hS' : S'.IsPureS) (a : ObjLbl) (x : FeatLbl)
      (u : s₁.Label ObjLbl FeatLbl) (v : s₂.Label ObjLbl FeatLbl) :
      Sequent.ObjFresh a Γ Δ → ¬ PolaritySort.hasObjLbl a u → ¬ PolaritySort.hasObjLbl a v →
      RLRhoDerives (.rel S a u ::ₘ Γ) (.rel S' a v ::ₘ Δ) →
      RLRhoDerives (.rel (.comp .jRel S') x v ::ₘ Γ) (.rel (.comp .jRel S) x u ::ₘ Δ)
  /-- Inverse pure-structure switch rule $-S(J;T)$. -/
  | psCompJInv {Γ Δ} {s₁ s₂ : PolaritySort} {S : RelExpr .obj s₁} {S' : RelExpr .obj s₂}
      (hS : S.IsPureS) (hS' : S'.IsPureS) (x : FeatLbl) (a : ObjLbl)
      (u : s₁.Label ObjLbl FeatLbl) (v : s₂.Label ObjLbl FeatLbl) :
      Sequent.FeatFresh x Γ Δ → ¬ PolaritySort.hasFeatLbl x u → ¬ PolaritySort.hasFeatLbl x v →
      RLRhoDerives (.rel (.comp .jRel S') x v ::ₘ Γ) (.rel (.comp .jRel S) x u ::ₘ Δ) →
      RLRhoDerives (.rel S a u ::ₘ Γ) (.rel S' a v ::ₘ Δ)
  /-- Pure-structure Galois closure right rule $\mathrm{Id}(I;J)_R$. -/
  | idCompIJR {Γ Δ} {s : PolaritySort} {S : RelExpr .obj s} (hS : S.IsPureS) (a : ObjLbl)
      (u : s.Label ObjLbl FeatLbl) : RLRhoDerives Γ (.rel S a u ::ₘ Δ) →
      RLRhoDerives Γ (.rel (.comp .iRel (.comp .jRel S)) a u ::ₘ Δ)
  /-- Pure-structure Galois closure right rule $\mathrm{Id}(J;I)_R$. -/
  | idCompJIR {Γ Δ} {s : PolaritySort} {T : RelExpr .feat s} (hT : T.IsPureT) (x : FeatLbl)
      (u : s.Label ObjLbl FeatLbl) : RLRhoDerives Γ (.rel T x u ::ₘ Δ) →
      RLRhoDerives Γ (.rel (.comp .jRel (.comp .iRel T)) x u ::ₘ Δ)
  /-- Pure-structure Galois closure left rule $\mathrm{Id}(I;J)_L$. -/
  | idCompIJL {Γ Δ} {s : PolaritySort} {S : RelExpr .obj s} (hS : S.IsPureS) (a : ObjLbl)
      (u : s.Label ObjLbl FeatLbl) : RLRhoDerives (.rel S a u ::ₘ Γ) Δ →
      RLRhoDerives (.rel (.comp .iRel (.comp .jRel S)) a u ::ₘ Γ) Δ
  /-- Pure-structure Galois closure left rule $\mathrm{Id}(J;I)_L$. -/
  | idCompJIL {Γ Δ} {s : PolaritySort} {T : RelExpr .feat s} (hT : T.IsPureT) (x : FeatLbl)
      (u : s.Label ObjLbl FeatLbl) : RLRhoDerives (.rel T x u ::ₘ Γ) Δ →
      RLRhoDerives (.rel (.comp .jRel (.comp .iRel T)) x u ::ₘ Γ) Δ
  /-- Adjunction rule ${\Diamond} \dashv {\blacksquare}$. -/
  | adjDiaBlackBox {Γ Δ} (x : FeatLbl) (a : ObjLbl) :
      RLRhoDerives Γ (.rel .rDia x a ::ₘ Δ) → RLRhoDerives Γ (.rel .rBlackBox a x ::ₘ Δ)
  /-- Inverse adjunction rule $({\Diamond} \dashv {\blacksquare})^{-1}$. -/
  | adjDiaBlackBoxInv {Γ Δ} (a : ObjLbl) (x : FeatLbl) :
      RLRhoDerives Γ (.rel .rBlackBox a x ::ₘ Δ) → RLRhoDerives Γ (.rel .rDia x a ::ₘ Δ)
  /-- Adjunction rule ${\Diamondblack} \dashv {\Box}$. -/
  | adjBlackDiaBox {Γ Δ} (a : ObjLbl) (x : FeatLbl) :
      RLRhoDerives Γ (.rel .rBox a x ::ₘ Δ) → RLRhoDerives Γ (.rel .rBlackDia x a ::ₘ Δ)
  /-- Inverse adjunction rule $({\Diamondblack} \dashv {\Box})^{-1}$. -/
  | adjBlackDiaBoxInv {Γ Δ} (x : FeatLbl) (a : ObjLbl) :
      RLRhoDerives Γ (.rel .rBlackDia x a ::ₘ Δ) → RLRhoDerives Γ (.rel .rBox a x ::ₘ Δ)
  /-- Adjunction rule ${\rhd} \dashv {\blacktriangleright}$. -/
  | adjRhdBlackRhd {Γ Δ} (a b : ObjLbl) :
      RLRhoDerives Γ (.rel .rRhd a b ::ₘ Δ) → RLRhoDerives Γ (.rel .rBlackRhd b a ::ₘ Δ)
  /-- Inverse adjunction rule $({\blacktriangleright} \dashv {\rhd})$. -/
  | adjRhdBlackRhdInv {Γ Δ} (a b : ObjLbl) :
      RLRhoDerives Γ (.rel .rBlackRhd a b ::ₘ Δ) → RLRhoDerives Γ (.rel .rRhd b a ::ₘ Δ)
  /-- Invertible left conjunction rule $\wedge_L$. -/
  | andL {Γ Δ} (a : ObjLbl) (φ ψ : Formula PropVar) :
      RLRhoDerives (.objForm a φ ::ₘ .objForm a ψ ::ₘ Γ) Δ →
      RLRhoDerives (.objForm a (φ.and ψ) ::ₘ Γ) Δ
  /-- Invertible right conjunction rule $\wedge_R$. -/
  | andR {Γ Δ} (a : ObjLbl) (φ ψ : Formula PropVar) :
      RLRhoDerives Γ (.objForm a φ ::ₘ Δ) → RLRhoDerives Γ (.objForm a ψ ::ₘ Δ) →
      RLRhoDerives Γ (.objForm a (φ.and ψ) ::ₘ Δ)
  /-- Invertible two-premise feature disjunction rule $\vee_L$. -/
  | orL {Γ Δ} (x : FeatLbl) (φ ψ : Formula PropVar) :
      RLRhoDerives Γ (.featForm x φ ::ₘ Δ) → RLRhoDerives Γ (.featForm x ψ ::ₘ Δ) →
      RLRhoDerives Γ (.featForm x (φ.or ψ) ::ₘ Δ)
  /-- Invertible one-premise feature disjunction rule $\vee_R$. -/
  | orR {Γ Δ} (x : FeatLbl) (φ ψ : Formula PropVar) :
      RLRhoDerives (.featForm x φ ::ₘ .featForm x ψ ::ₘ Γ) Δ →
      RLRhoDerives (.featForm x (φ.or ψ) ::ₘ Γ) Δ
  /-- Invertible left $\Box$ rule $\Box_L$. -/
  | boxL {Γ Δ} (a : ObjLbl) (x : FeatLbl) (φ : Formula PropVar) :
      RLRhoDerives (.objForm a φ.box ::ₘ Γ) (.featForm x φ ::ₘ .rel .rBox a x ::ₘ Δ) →
      RLRhoDerives (.objForm a φ.box ::ₘ Γ) (.rel .rBox a x ::ₘ Δ)
  /-- Invertible right $\Box$ rule $\Box_R$. -/
  | boxR {Γ Δ} (x : FeatLbl) (a : ObjLbl) (φ : Formula PropVar) : Sequent.FeatFresh x Γ Δ →
      RLRhoDerives (.featForm x φ ::ₘ Γ) (.rel .rBox a x ::ₘ Δ) →
      RLRhoDerives Γ (.objForm a φ.box ::ₘ Δ)
  /-- Invertible feature $\Diamond$ introduction rule $\Diamond_L$. -/
  | diaL {Γ Δ} (a : ObjLbl) (x : FeatLbl) (φ : Formula PropVar) : Sequent.ObjFresh a Γ Δ →
      RLRhoDerives (.objForm a φ ::ₘ Γ) (.rel .rDia x a ::ₘ Δ) →
      RLRhoDerives Γ (.featForm x φ.dia ::ₘ Δ)
  /-- Invertible feature $\Diamond$ elimination rule $\Diamond_R$. -/
  | diaR {Γ Δ} (x : FeatLbl) (a : ObjLbl) (φ : Formula PropVar) :
      RLRhoDerives (.featForm x φ.dia ::ₘ Γ) (.objForm a φ ::ₘ .rel .rDia x a ::ₘ Δ) →
      RLRhoDerives (.featForm x φ.dia ::ₘ Γ) (.rel .rDia x a ::ₘ Δ)
  /-- Invertible left ${\rhd}$ rule ${\rhd}_L$. -/
  | rhdL {Γ Δ} (a b : ObjLbl) (φ : Formula PropVar) :
      RLRhoDerives (.objForm a φ.rhd ::ₘ Γ) (.objForm b φ ::ₘ .rel .rRhd a b ::ₘ Δ) →
      RLRhoDerives (.objForm a φ.rhd ::ₘ Γ) (.rel .rRhd a b ::ₘ Δ)
  /-- Invertible right ${\rhd}$ rule ${\rhd}_R$. -/
  | rhdR {Γ Δ} (b a : ObjLbl) (φ : Formula PropVar) : Sequent.ObjFresh b Γ Δ → b ≠ a →
      RLRhoDerives (.objForm b φ ::ₘ Γ) (.rel .rRhd a b ::ₘ Δ) →
      RLRhoDerives Γ (.objForm a φ.rhd ::ₘ Δ)
  /-- Interdefinability switch rule $\mathrm{swSf}$. -/
  | swSf {Γ Δ} (y x : FeatLbl) (a : ObjLbl) (φ : Formula PropVar) :
      Sequent.FeatFresh y Γ Δ → y ≠ x →
      RLRhoDerives (SeqItem.impSBox y x ::ₘ Γ) (.featForm y φ ::ₘ Δ) →
      RLRhoDerives (.objForm a φ ::ₘ Γ) (SeqItem.sBoxAtom a x ::ₘ Δ)
  /-- Interdefinability switch rule $\mathrm{swSfi}$. -/
  | swSfi {Γ Δ} (a : ObjLbl) (y x : FeatLbl) (φ : Formula PropVar) :
      Sequent.ObjFresh a Γ Δ → RLRhoDerives (.objForm a φ ::ₘ Γ) (SeqItem.sBoxAtom a x ::ₘ Δ) →
      RLRhoDerives (SeqItem.impSBox y x ::ₘ Γ) (.featForm y φ ::ₘ Δ)
  /-- Interdefinability switch rule $\mathrm{swSdf}$. -/
  | swSdf {Γ Δ} (x : FeatLbl) (b a : ObjLbl) (φ : Formula PropVar) :
      Sequent.FeatFresh x Γ Δ →
      RLRhoDerives (.featForm x φ ::ₘ Γ) (SeqItem.sBlackDiaAtom x a ::ₘ Δ) →
      RLRhoDerives (SeqItem.eAtom b a ::ₘ Γ) (.objForm b φ ::ₘ Δ)
  /-- Interdefinability switch rule $\mathrm{swSdfi}$. -/
  | swSdfi {Γ Δ} (b a : ObjLbl) (x : FeatLbl) (φ : Formula PropVar) :
      Sequent.ObjFresh b Γ Δ → b ≠ a →
      RLRhoDerives (SeqItem.eAtom b a ::ₘ Γ) (.objForm b φ ::ₘ Δ) →
      RLRhoDerives (.featForm x φ ::ₘ Γ) (SeqItem.sBlackDiaAtom x a ::ₘ Δ)
  /-- Repaired interdefinability rule $\mathrm{swES}$ (with $y S_{\Diamondblack} c$). -/
  | swES {Γ Δ} (a c : ObjLbl) (y x : FeatLbl) : Sequent.ObjFresh a Γ Δ → a ≠ c →
      RLRhoDerives (SeqItem.eAtom a c ::ₘ Γ) (SeqItem.sBoxAtom a x ::ₘ Δ) →
      RLRhoDerives (SeqItem.impSBox y x ::ₘ Γ) (SeqItem.sBlackDiaAtom y c ::ₘ Δ)
  /-- Repaired interdefinability rule $\mathrm{swESi}$ (with $y S_{\Diamondblack} c$). -/
  | swESi {Γ Δ} (y x : FeatLbl) (a c : ObjLbl) : Sequent.FeatFresh y Γ Δ → y ≠ x →
      RLRhoDerives (SeqItem.impSBox y x ::ₘ Γ) (SeqItem.sBlackDiaAtom y c ::ₘ Δ) →
      RLRhoDerives (SeqItem.eAtom a c ::ₘ Γ) (SeqItem.sBoxAtom a x ::ₘ Δ)
  /-- Currying rule $\mathrm{curry}$ (omitting the unnecessary restriction on `b`). -/
  | curryS {Γ Δ} (b a : ObjLbl) (x : FeatLbl) :
      RLRhoDerives Γ (SeqItem.sBoxAtom a x ::ₘ Δ) →
      RLRhoDerives (SeqItem.eAtom b a ::ₘ Γ) (.rel .iRel b x ::ₘ Δ)
  /-- Uncurrying rule $\mathrm{uncurry}$ (requiring `b` fresh in `Γ, Δ` and `b ≠ a`). -/
  | uncurryS {Γ Δ} (b a : ObjLbl) (x : FeatLbl) : Sequent.ObjFresh b Γ Δ → b ≠ a →
      RLRhoDerives (SeqItem.eAtom b a ::ₘ Γ) (.rel .iRel b x ::ₘ Δ) →
      RLRhoDerives Γ (SeqItem.sBoxAtom a x ::ₘ Δ)
  /-- Equivalence-relation reflexivity rule $\mathrm{refl}$ for $E$. -/
  | reflE {Γ Δ} (a : ObjLbl) : RLRhoDerives (SeqItem.eAtom a a ::ₘ Γ) Δ → RLRhoDerives Γ Δ
  /-- Equivalence-relation symmetry rule $\mathrm{sym}$ for $E$. -/
  | symE {Γ Δ} (a b : ObjLbl) :
      RLRhoDerives Γ (SeqItem.eAtom a b ::ₘ Δ) → RLRhoDerives Γ (SeqItem.eAtom b a ::ₘ Δ)
  /-- Equivalence-relation left-hand transitivity rule $\mathrm{trans}$ for $E$. -/
  | transE {Γ Δ} (b c a : ObjLbl) :
      RLRhoDerives (SeqItem.eAtom b a ::ₘ Γ) Δ →
      RLRhoDerives (SeqItem.eAtom b c ::ₘ SeqItem.eAtom c a ::ₘ Γ) Δ

namespace RLRhoDerives

variable {ObjLbl FeatLbl : Type u} {PropVar : Type w}

/-- Monotonicity (iterated weakening) of `RLRhoDerives` in both antecedent and succedent multisets.
-/
theorem mono {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (SeqItem ObjLbl FeatLbl PropVar)}
    (hΓ : Γ₁ ≤ Γ₂) (hΔ : Δ₁ ≤ Δ₂) (h : RLRhoDerives Γ₁ Δ₁) : RLRhoDerives Γ₂ Δ₂ := by
  obtain ⟨Γ', hΓ'⟩ := Multiset.le_iff_exists_add.mp hΓ
  obtain ⟨Δ', hΔ'⟩ := Multiset.le_iff_exists_add.mp hΔ
  subst hΓ' hΔ'
  have hL : RLRhoDerives (Γ₁ + Γ') Δ₁ := by
    induction Γ' using Multiset.induction_on with
    | empty => simpa using h
    | cons γ s ih => rw [Multiset.add_cons]; exact .wkLeft γ (ih (Multiset.le_add_right _ _))
  induction Δ' using Multiset.induction_on with
  | empty => simpa using hL
  | cons δ s ih => rw [Multiset.add_cons]; exact .wkRight δ (ih (Multiset.le_add_right _ _))

/-- Conservative embedding of the basic calculus $\mathbf{R.L}$ (`RLBasicDerives`) into
$\mathbf{R.L}\rho$ (`RLRhoDerives`). -/
theorem ofBasic {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (h : RLBasicDerives Γ Δ) :
    RLRhoDerives Γ Δ := by
  induction h with
  | idObj Γ Δ a p => exact .axObj Γ Δ a p
  | idFeat Γ Δ x p => exact .axFeat Γ Δ x p
  | botR Γ Δ x => exact .botR Γ Δ x
  | topR Γ Δ a => exact .topR Γ Δ a
  | wkL γ _ ih => exact .wkLeft γ ih
  | wkR δ _ ih => exact .wkRight δ ih
  | cutObj a φ _ _ ih₁ ih₂ => exact .cutObj a φ ih₁ ih₂
  | cutFeat x φ _ _ ih₁ ih₂ => exact .cutFeat x φ ih₁ ih₂
  | switchXA x a φ ψ hf _ ih => exact .swFeatObj x a φ ψ hf ih
  | switchAX a x φ ψ hf _ ih => exact .swObjFeat a x φ ψ hf ih
  | switchDia1 hR b a x φ hf hne _ ih => exact .swDia1 hR b a x φ hf hne ih
  | switchDia1Inv hR x b a φ hf _ ih => exact .swDia2 hR x b a φ hf ih
  | switchDia2 hR b a x φ hf hne _ ih => exact .swDia3 hR b a x φ hf hne ih
  | switchDia2Inv hR x b a φ hf _ ih => exact .swDia4 hR x b a φ hf ih
  | switchBox1 hR a y x φ hf _ ih => exact .swBox1 hR a y x φ hf ih
  | switchBox1Inv hR y x a φ hf hne _ ih => exact .swBox2 hR y x a φ hf hne ih
  | switchBox2 hR a y x φ hf _ ih => exact .swBox4 hR a y x φ hf ih
  | switchBox2Inv hR y x a φ hf hne _ ih => exact .swBox3 hR y x a φ hf hne ih
  | switchRhd1 hR y c a φ hf _ ih => exact .swRhd1 hR y c a φ hf ih
  | switchRhd1Inv hR c a y φ hf hne _ ih => exact .swRhd2 hR c a y φ hf hne ih
  | switchRhd2 hR y c a φ hf _ ih => exact .swRhd3 hR y c a φ hf ih
  | switchRhd2Inv hR c a y φ hf hne _ ih => exact .swRhd4 hR c a y φ hf hne ih
  | approxX x a φ hf _ ih => exact .approxX x a φ hf ih
  | approxA a x φ hf _ ih => exact .approxA a x φ hf ih
  | pureSwitchIS hT hT' x a u v hf hu hv _ ih => exact .psCompI hT hT' x a u v hf hu hv ih
  | pureSwitchISInv hT hT' a x u v hf hu hv _ ih =>
    exact .psCompIInv hT hT' a x u v hf hu hv ih
  | pureSwitchJT hS₁ hS₂ a x u v hf hu hv _ ih => exact .psCompJ hS₁ hS₂ a x u v hf hu hv ih
  | pureSwitchJTInv hS₁ hS₂ x a u v hf hu hv _ ih =>
    exact .psCompJInv hS₁ hS₂ x a u v hf hu hv ih
  | idIJR hS a u _ ih => exact .idCompIJR hS a u ih
  | idJIR hT x u _ ih => exact .idCompJIR hT x u ih
  | idIJL hS a u _ ih => exact .idCompIJL hS a u ih
  | idJIL hT x u _ ih => exact .idCompJIL hT x u ih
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
  | boxR x a φ hf _ ih => exact .boxR x a φ hf ih
  | diaL a x φ hf _ ih => exact .diaL a x φ hf ih
  | diaR x a φ _ ih => exact .diaR x a φ ih
  | rhdL a b φ _ ih => exact .rhdL a b φ ih
  | rhdR b a φ hf hne _ ih => exact .rhdR b a φ hf hne ih
  | extBoxRefl h | extDiaRefl h | extBoxDiaSymm h | extDiaBoxSymm h | extBoxTrans h
  | extDiaTrans h | extRhdSymm h => exact False.elim h

end RLRhoDerives

end RoughLabelledCalculus

end Papers.arxiv_2401_10143
