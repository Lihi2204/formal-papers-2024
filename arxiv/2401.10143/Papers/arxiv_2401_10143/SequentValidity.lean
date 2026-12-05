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
public import Papers.arxiv_2401_10143.EnrichedContext

/-!
# Labelled Sequent Relational Semantics and Frame Bridges

Relational evaluation of `RelExpr`, semantic interpretation $\iota_{(V,\alpha,\chi)}$ of sequent
items, sequent validity, eigenvariable extraction principles, and singleton-sequent frame bridges.

## Main declarations

- `Papers.arxiv_2401_10143.RelExpr.eval`, `RelExpr.IsSwitchAX.isICompatAX`,
  `RelExpr.IsSwitchXA.isICompatXA`, `RelExpr.IsSwitchAA.isICompatAA`,
  `RelExpr.IsPureS.isExtent_lowerPolar`, `RelExpr.IsPureT.isIntent_lowerPolar`, and pure-structure
  Galois closure and switch lemmas.
- `Papers.arxiv_2401_10143.SeqItem.Sat`: semantic interpretation $\iota_{(V, \alpha, \chi)}$,
  substitution lemmas (`SeqItem.sat_substAll`, `SeqItem.sat_subst`), coincidence lemma
  (`SeqItem.sat_congr`), and label-update invariance.
- `Papers.arxiv_2401_10143.Sequent.ValidOn`: multiset sequent validity with weakening, cut,
  substitution, eigenvariable extraction (`Sequent.ValidOn.forall_obj_imp`,
  `Sequent.ValidOn.forall_feat_imp`), and frame-validity bridges
  (`Sequent.validOn_singleton_objForm_iff`, `Sequent.validOn_singleton_featForm_iff`).

## Source correspondence

- `kent_calculus.tex`,
  `arXiv:2401.10143v1`: `RelExpr.eval`, `SeqItem.Sat`, `Sequent.ValidOn`,
  `Sequent.validOn_singleton_objForm_iff`, `Sequent.validOn_singleton_featForm_iff`.
- `main.tex`, `arXiv:2401.10143v1`:
  `RelExpr.IsPureS.eval_imp_of_forall_comp_jRel`, `RelExpr.IsPureT.eval_imp_of_forall_comp_iRel`,
  `Sequent.ValidOn.forall_obj_imp`, `Sequent.ValidOn.forall_feat_imp`.

## Formalization Notes

- In `kent_calculus.tex`, the semantic
  interpretation table for $\iota_{(V, \alpha, \chi)}$ prints $\alpha(a) R_\Diamond \alpha(b)$ and
  $\alpha(a) R_\Diamondblack \alpha(b)$ (whose relations have domain $X \times A$) in the rows for
  $a R_{\rhd} b$ and $a R_\blacktriangleright b$; `RelExpr.eval` and `SeqItem.Sat` evaluate these
  terms via the object relations $\alpha(a) R_{\rhd} \alpha(b)$ and
  $\alpha(a) R_\blacktriangleright \alpha(b)$ on $A \times A$.
-/

@[expose] public section

namespace Papers.arxiv_2401_10143

universe u v w

namespace RelExpr

section Semantics

variable {A X : Type v}

/-- Evaluates a sorted relational expression `R : RelExpr s₁ s₂` on an enriched formal context
`F : EnrichedContext A X` as a binary relation `s₁.Label A X → s₂.Label A X → Prop`. -/
def eval (F : EnrichedContext A X) :
    ∀ {s₁ s₂ : PolaritySort}, RelExpr s₁ s₂ → s₁.Label A X → s₂.Label A X → Prop
  | _, _, .iRel => F.I
  | _, _, .jRel => F.J
  | _, _, .rBox => F.RBox
  | _, _, .rBlackBox => F.RBlackBox
  | _, _, .rDia => F.RDia
  | _, _, .rBlackDia => F.RBlackDia
  | _, _, .rRhd => F.RRhd
  | _, _, .rBlackRhd => F.RBlackRhd
  | _, _, .comp R S => relComp (R.eval F) (S.eval F)

/-- Structural match expansion of `RelExpr.eval`. -/
lemma eval_def (F : EnrichedContext A X) {s₁ s₂ : PolaritySort} (R : RelExpr s₁ s₂) :
    R.eval F = match R with
      | .iRel => F.I
      | .jRel => F.J
      | .rBox => F.RBox
      | .rBlackBox => F.RBlackBox
      | .rDia => F.RDia
      | .rBlackDia => F.RBlackDia
      | .rRhd => F.RRhd
      | .rBlackRhd => F.RBlackRhd
      | .comp R₁ R₂ => relComp (R₁.eval F) (R₂.eval F) := by
  cases R <;> rfl

@[simp, grind =]
theorem eval_iRel (F : EnrichedContext A X) : RelExpr.iRel.eval F = F.I := rfl

@[simp, grind =]
theorem eval_jRel (F : EnrichedContext A X) : RelExpr.jRel.eval F = F.J := rfl

@[simp, grind =]
theorem eval_rBox (F : EnrichedContext A X) : RelExpr.rBox.eval F = F.RBox := rfl

@[simp, grind =]
theorem eval_rBlackBox (F : EnrichedContext A X) : RelExpr.rBlackBox.eval F = F.RBlackBox := rfl

@[simp, grind =]
theorem eval_rDia (F : EnrichedContext A X) : RelExpr.rDia.eval F = F.RDia := rfl

@[simp, grind =]
theorem eval_rBlackDia (F : EnrichedContext A X) : RelExpr.rBlackDia.eval F = F.RBlackDia := rfl

@[simp, grind =]
theorem eval_rRhd (F : EnrichedContext A X) : RelExpr.rRhd.eval F = F.RRhd := rfl

@[simp, grind =]
theorem eval_rBlackRhd (F : EnrichedContext A X) : RelExpr.rBlackRhd.eval F = F.RBlackRhd := rfl

@[simp, grind =]
theorem eval_comp (F : EnrichedContext A X) {s₁ s₂ s₃ : PolaritySort}
    (R : RelExpr s₁ s₂) (S : RelExpr s₂ s₃) :
    (RelExpr.comp R S).eval F = relComp (R.eval F) (S.eval F) := rfl

/-- Every `IsSwitchAX` relation evaluates on `F` to an $I$-compatible relation on $A \times X$. -/
theorem IsSwitchAX.isICompatAX {R : RelExpr .obj .feat} (hR : R.IsSwitchAX)
    (F : EnrichedContext A X) : IsICompatAX F.I (R.eval F) := by
  cases R with
  | rBox => exact F.rBox_compat
  | rBlackBox => exact F.rBlackBox_compat
  | iRel | comp _ _ => exact False.elim hR

/-- Every `IsSwitchXA` relation evaluates on `F` to an $I$-compatible relation on $X \times A$. -/
theorem IsSwitchXA.isICompatXA {R : RelExpr .feat .obj} (hR : R.IsSwitchXA)
    (F : EnrichedContext A X) : IsICompatXA F.I (R.eval F) := by
  cases R with
  | rDia => exact F.rDia_compat
  | rBlackDia => exact F.rBlackDia_compat
  | jRel | comp _ _ => exact False.elim hR

/-- Every `IsSwitchAA` relation evaluates on `F` to an $I$-compatible relation on $A \times A$. -/
theorem IsSwitchAA.isICompatAA {R : RelExpr .obj .obj} (hR : R.IsSwitchAA)
    (F : EnrichedContext A X) : IsICompatAA F.I (R.eval F) := by
  cases R with
  | rRhd => exact F.rRhd_compat
  | rBlackRhd => exact F.rBlackRhd_compat
  | comp _ _ => exact False.elim hR

/-- Singleton lower polar of `(.comp .iRel T).eval F` equals `lowerPolar F.I` of the singleton
lower polar of `T.eval F`. -/
theorem lowerPolar_comp_iRel_eq (F : EnrichedContext A X) {s : PolaritySort}
    (T : RelExpr .feat s) (u : s.Label A X) :
    lowerPolar ((RelExpr.comp .iRel T).eval F) {u} =
      lowerPolar F.I (lowerPolar (T.eval F) {u}) := by
  ext a
  simp [mem_lowerPolar_iff]

/-- Singleton lower polar of `(.comp .jRel S).eval F` equals `upperPolar F.I` of the singleton
lower polar of `S.eval F`. -/
theorem lowerPolar_comp_jRel_eq (F : EnrichedContext A X) {s : PolaritySort}
    (S : RelExpr .obj s) (u : s.Label A X) :
    lowerPolar ((RelExpr.comp .jRel S).eval F) {u} =
      upperPolar F.I (lowerPolar (S.eval F) {u}) := by
  ext x
  simp [mem_lowerPolar_iff, mem_upperPolar_iff]

/-- Every pure object-source relation `S` (`S.IsPureS`) has Galois-stable $I$-extent singleton
lower polars in every enriched formal context `F`. -/
theorem IsPureS.isExtent_lowerPolar {s : PolaritySort} {S : RelExpr .obj s} (hS : S.IsPureS)
    (F : EnrichedContext A X) (u : s.Label A X) :
    Order.IsExtent F.I (lowerPolar (S.eval F) {u}) := by
  refine hS.cases_on (motive := fun {s} S ↦
      ∀ u : s.Label A X, Order.IsExtent F.I (lowerPolar (S.eval F) {u}))
    (fun u ↦ F.rBox_compat.1 u)
    (fun _ ↦ Order.isExtent_lowerPolar)
    (fun u ↦ F.rBlackBox_compat.1 u)
    (fun T _ u ↦ ?_) u
  rw [lowerPolar_comp_iRel_eq]
  exact Order.isExtent_lowerPolar

/-- Every pure feature-source relation `T` (`T.IsPureT`) has Galois-stable $I$-intent singleton
lower polars in every enriched formal context `F`. -/
theorem IsPureT.isIntent_lowerPolar {s : PolaritySort} {T : RelExpr .feat s} (hT : T.IsPureT)
    (F : EnrichedContext A X) (u : s.Label A X) :
    Order.IsIntent F.I (lowerPolar (T.eval F) {u}) := by
  refine hT.cases_on (motive := fun {s} T ↦
      ∀ u : s.Label A X, Order.IsIntent F.I (lowerPolar (T.eval F) {u}))
    (fun u ↦ F.rDia_compat.1 u)
    (fun u ↦ ?_)
    (fun u ↦ F.rBlackDia_compat.1 u)
    (fun S _ u ↦ ?_) u
  · have hEq : lowerPolar (RelExpr.jRel.eval F) {u} = upperPolar F.I {u} := by
      ext x
      simp [mem_lowerPolar_iff, mem_upperPolar_iff]
    rw [hEq]
    exact Order.isIntent_upperPolar
  · rw [lowerPolar_comp_jRel_eq]
    exact Order.isIntent_upperPolar

/-- Galois closure identity `(I ; (J ; S)) = S` on any enriched formal context `F` when
`S.IsPureS`. -/
theorem IsPureS.eval_comp_iRel_jRel_iff {s : PolaritySort} {S : RelExpr .obj s} (hS : S.IsPureS)
    (F : EnrichedContext A X) (a : A) (u : s.Label A X) :
    (RelExpr.comp .iRel (.comp .jRel S)).eval F a u ↔ S.eval F a u := by
  have hmem : (RelExpr.comp .iRel (.comp .jRel S)).eval F a u ↔
      a ∈ lowerPolar F.I (upperPolar F.I (lowerPolar (S.eval F) {u})) := by
    simp [mem_lowerPolar_iff, mem_upperPolar_iff]
  rw [hmem, (hS.isExtent_lowerPolar F u).eq, mem_lowerPolar_singleton]

/-- Galois closure identity `(J ; (I ; T)) = T` on any enriched formal context `F` when
`T.IsPureT`. -/
theorem IsPureT.eval_comp_jRel_iRel_iff {s : PolaritySort} {T : RelExpr .feat s} (hT : T.IsPureT)
    (F : EnrichedContext A X) (x : X) (u : s.Label A X) :
    (RelExpr.comp .jRel (.comp .iRel T)).eval F x u ↔ T.eval F x u := by
  have hmem : (RelExpr.comp .jRel (.comp .iRel T)).eval F x u ↔
      x ∈ upperPolar F.I (lowerPolar F.I (lowerPolar (T.eval F) {u})) := by
    simp [mem_lowerPolar_iff, mem_upperPolar_iff]
  rw [hmem, (hT.isIntent_lowerPolar F u).eq, mem_lowerPolar_singleton]

/-- Forward pure-structure switch (`S(I;S)`): inclusion of feature lower polars reverses under left
composition with $I$. -/
theorem eval_comp_iRel_imp_of_forall (F : EnrichedContext A X) {s₁ s₂ : PolaritySort}
    (T : RelExpr .feat s₁) (T' : RelExpr .feat s₂) (u : s₁.Label A X) (v : s₂.Label A X)
    (h : ∀ x : X, T.eval F x u → T'.eval F x v) (a : A) :
    (RelExpr.comp .iRel T').eval F a v → (RelExpr.comp .iRel T).eval F a u :=
  fun ha x hx ↦ ha x (h x hx)

/-- Inverse pure-structure switch (`-S(I;S)`): if `T'.IsPureT`, inclusion of `(I ; T')` into
`(I ; T)` implies inclusion of `T` into `T'`. -/
theorem IsPureT.eval_imp_of_forall_comp_iRel {s₁ s₂ : PolaritySort} {T : RelExpr .feat s₁}
    {T' : RelExpr .feat s₂} (hT' : T'.IsPureT) (F : EnrichedContext A X)
    (u : s₁.Label A X) (v : s₂.Label A X)
    (h : ∀ a : A, (RelExpr.comp .iRel T').eval F a v → (RelExpr.comp .iRel T).eval F a u)
    (x : X) (hx : T.eval F x u) : T'.eval F x v := by
  have hsub : lowerPolar F.I (lowerPolar (T'.eval F) {v}) ⊆
      lowerPolar F.I (lowerPolar (T.eval F) {u}) := by
    intro a ha
    rw [← lowerPolar_comp_iRel_eq, mem_lowerPolar_singleton] at ha ⊢
    exact h a ha
  have hup := upperPolar_anti F.I hsub
  rw [(hT'.isIntent_lowerPolar F v).eq] at hup
  have hx' : x ∈ lowerPolar (T.eval F) {u} := (mem_lowerPolar_singleton _).mpr hx
  exact (mem_lowerPolar_singleton _).mp (hup (subset_upperPolar_lowerPolar F.I _ hx'))

/-- Forward pure-structure switch (`S(J;T)`): inclusion of object lower polars reverses under left
composition with $J$. -/
theorem eval_comp_jRel_imp_of_forall (F : EnrichedContext A X) {s₁ s₂ : PolaritySort}
    (S : RelExpr .obj s₁) (S' : RelExpr .obj s₂) (u : s₁.Label A X) (v : s₂.Label A X)
    (h : ∀ a : A, S.eval F a u → S'.eval F a v) (x : X) :
    (RelExpr.comp .jRel S').eval F x v → (RelExpr.comp .jRel S).eval F x u :=
  fun hx a ha ↦ hx a (h a ha)

/-- Inverse pure-structure switch (`-S(J;T)`): if `S'.IsPureS`, inclusion of `(J ; S')` into
`(J ; S)` implies inclusion of `S` into `S'`. -/
theorem IsPureS.eval_imp_of_forall_comp_jRel {s₁ s₂ : PolaritySort} {S : RelExpr .obj s₁}
    {S' : RelExpr .obj s₂} (hS' : S'.IsPureS) (F : EnrichedContext A X)
    (u : s₁.Label A X) (v : s₂.Label A X)
    (h : ∀ x : X, (RelExpr.comp .jRel S').eval F x v → (RelExpr.comp .jRel S).eval F x u)
    (a : A) (ha : S.eval F a u) : S'.eval F a v := by
  have hsub : upperPolar F.I (lowerPolar (S'.eval F) {v}) ⊆
      upperPolar F.I (lowerPolar (S.eval F) {u}) := by
    intro x hx
    rw [← lowerPolar_comp_jRel_eq, mem_lowerPolar_singleton] at hx ⊢
    exact h x hx
  have hlow := lowerPolar_anti F.I hsub
  rw [(hS'.isExtent_lowerPolar F v).eq] at hlow
  have ha' : a ∈ lowerPolar (S.eval F) {u} := (mem_lowerPolar_singleton _).mpr ha
  exact (mem_lowerPolar_singleton _).mp (hlow (subset_lowerPolar_upperPolar F.I _ ha'))

end Semantics

end RelExpr

namespace SeqItem

section Semantics

variable {ObjLbl FeatLbl : Type u} {A X : Type v} {PropVar : Type w}

/-- Semantic interpretation $\iota_{(V, \alpha, \chi)}(\gamma)$ of a sequent item `γ` in an
enriched formal context `F : EnrichedContext A X` under concept valuation `V`, object assignment
`α : ObjLbl → A`, and feature assignment `χ : FeatLbl → X`. -/
def Sat (F : EnrichedContext A X) (V : PropVar → Concept A X F.I) (α : ObjLbl → A)
    (χ : FeatLbl → X) : SeqItem ObjLbl FeatLbl PropVar → Prop
  | .objForm a φ => F.Forces V (α a) φ
  | .featForm x φ => F.CoForces V (χ x) φ
  | .rel R u v => R.eval F (PolaritySort.interpLbl α χ u) (PolaritySort.interpLbl α χ v)

/-- Structural match expansion of `SeqItem.Sat`. -/
lemma sat_def (F : EnrichedContext A X) (V : PropVar → Concept A X F.I) (α : ObjLbl → A)
    (χ : FeatLbl → X) (γ : SeqItem ObjLbl FeatLbl PropVar) :
    γ.Sat F V α χ = match γ with
      | .objForm a φ => F.Forces V (α a) φ
      | .featForm x φ => F.CoForces V (χ x) φ
      | .rel R u v => R.eval F (PolaritySort.interpLbl α χ u) (PolaritySort.interpLbl α χ v) := by
  cases γ <;> rfl

@[simp, grind =]
theorem sat_objForm (F : EnrichedContext A X) (V : PropVar → Concept A X F.I)
    (α : ObjLbl → A) (χ : FeatLbl → X) (a : ObjLbl) (φ : Formula PropVar) :
    (SeqItem.objForm a φ).Sat F V α χ ↔ F.Forces V (α a) φ := Iff.rfl

@[simp, grind =]
theorem sat_featForm (F : EnrichedContext A X) (V : PropVar → Concept A X F.I)
    (α : ObjLbl → A) (χ : FeatLbl → X) (x : FeatLbl) (φ : Formula PropVar) :
    (SeqItem.featForm x φ).Sat F V α χ ↔ F.CoForces V (χ x) φ := Iff.rfl

@[simp, grind =]
theorem sat_rel (F : EnrichedContext A X) (V : PropVar → Concept A X F.I)
    (α : ObjLbl → A) (χ : FeatLbl → X) {s₁ s₂ : PolaritySort} (R : RelExpr s₁ s₂)
    (u : s₁.Label ObjLbl FeatLbl) (v : s₂.Label ObjLbl FeatLbl) :
    (SeqItem.rel R u v).Sat F V α χ ↔
      R.eval F (PolaritySort.interpLbl α χ u) (PolaritySort.interpLbl α χ v) := Iff.rfl

/-- Table clause for $a : \varphi$: satisfied iff $\alpha(a) \in \llbracket \varphi \rrbracket_V$.
-/
theorem sat_objForm_iff {F : EnrichedContext A X} {V : PropVar → Concept A X F.I}
    {α : ObjLbl → A} {χ : FeatLbl → X} {a : ObjLbl} {φ : Formula PropVar} :
    (SeqItem.objForm a φ).Sat F V α χ ↔ α a ∈ (F.eval V φ).extent :=
  EnrichedContext.forces_iff

/-- Table clause for $x :: \varphi$: satisfied iff $\chi(x) \in (\![ \varphi ]\! )_V$. -/
theorem sat_featForm_iff {F : EnrichedContext A X} {V : PropVar → Concept A X F.I}
    {α : ObjLbl → A} {χ : FeatLbl → X} {x : FeatLbl} {φ : Formula PropVar} :
    (SeqItem.featForm x φ).Sat F V α χ ↔ χ x ∈ (F.eval V φ).intent :=
  EnrichedContext.coForces_iff

/-- Table clause for $b R x \Rightarrow b I y$ (`impRelAX R y x`): satisfied iff
$\forall b \in A,\; b R \chi(x) \to b I \chi(y)$. -/
theorem sat_impRelAX_iff {F : EnrichedContext A X} {V : PropVar → Concept A X F.I}
    {α : ObjLbl → A} {χ : FeatLbl → X} {R : RelExpr .obj .feat} {y x : FeatLbl} :
    (impRelAX R y x).Sat F V α χ ↔ ∀ b : A, R.eval F b (χ x) → F.I b (χ y) := by
  simp

/-- Table clause for $y R a \Rightarrow b I y$ (`impRelXA R b a`): satisfied iff
$\forall y \in X,\; y R \alpha(a) \to \alpha(b) I y$. -/
theorem sat_impRelXA_iff {F : EnrichedContext A X} {V : PropVar → Concept A X F.I}
    {α : ObjLbl → A} {χ : FeatLbl → X} {R : RelExpr .feat .obj} {b a : ObjLbl} :
    (impRelXA R b a).Sat F V α χ ↔ ∀ y : X, R.eval F y (α a) → F.I (α b) y := by
  simp

/-- Table clause for $b R a \Rightarrow b I y$ (`impRelAA R y a`): satisfied iff
$\forall b \in A,\; b R \alpha(a) \to b I \chi(y)$. -/
theorem sat_impRelAA_iff {F : EnrichedContext A X} {V : PropVar → Concept A X F.I}
    {α : ObjLbl → A} {χ : FeatLbl → X} {R : RelExpr .obj .obj} {y : FeatLbl} {a : ObjLbl} :
    (impRelAA R y a).Sat F V α χ ↔ ∀ b : A, R.eval F b (α a) → F.I b (χ y) := by
  simp

/-- Pure-structure semantic identity `(I ; (J ; S)) = S` on `SeqItem.Sat` when `S.IsPureS`. -/
theorem sat_rel_comp_iRel_jRel_iff (F : EnrichedContext A X) (V : PropVar → Concept A X F.I)
    (α : ObjLbl → A) (χ : FeatLbl → X) {s : PolaritySort} {S : RelExpr .obj s}
    (hS : S.IsPureS) (a : ObjLbl) (u : s.Label ObjLbl FeatLbl) :
    (SeqItem.rel (.comp .iRel (.comp .jRel S)) a u).Sat F V α χ ↔
      (SeqItem.rel S a u).Sat F V α χ := by
  simpa only [sat_rel, PolaritySort.interpLbl_obj] using
    hS.eval_comp_iRel_jRel_iff F (α a) (PolaritySort.interpLbl α χ u)

/-- Pure-structure semantic identity `(J ; (I ; T)) = T` on `SeqItem.Sat` when `T.IsPureT`. -/
theorem sat_rel_comp_jRel_iRel_iff (F : EnrichedContext A X) (V : PropVar → Concept A X F.I)
    (α : ObjLbl → A) (χ : FeatLbl → X) {s : PolaritySort} {T : RelExpr .feat s}
    (hT : T.IsPureT) (x : FeatLbl) (u : s.Label ObjLbl FeatLbl) :
    (SeqItem.rel (.comp .jRel (.comp .iRel T)) x u).Sat F V α χ ↔
      (SeqItem.rel T x u).Sat F V α χ := by
  simpa only [sat_rel, PolaritySort.interpLbl_feat] using
    hT.eval_comp_jRel_iRel_iff F (χ x) (PolaritySort.interpLbl α χ u)

/-- Simultaneous formula substitution `γ.substAll σ` evaluates to `γ.Sat` under the pulled-back
concept valuation `fun p ↦ F.eval V (σ p)`. -/
@[simp, grind =]
theorem sat_substAll (F : EnrichedContext A X) (V : PropVar → Concept A X F.I)
    (α : ObjLbl → A) (χ : FeatLbl → X) (σ : PropVar → Formula PropVar)
    (γ : SeqItem ObjLbl FeatLbl PropVar) :
    (γ.substAll σ).Sat F V α χ ↔ γ.Sat F (fun p ↦ F.eval V (σ p)) α χ := by
  cases γ with
  | objForm a φ => simp [EnrichedContext.forces_iff]
  | featForm x φ => simp [EnrichedContext.coForces_iff]
  | rel R u v => rfl

/-- Single-variable formula substitution `γ.subst p ψ` evaluates to `γ.Sat` under the updated
concept valuation replacing `p` with `F.eval V ψ`. -/
@[simp, grind =]
theorem sat_subst (F : EnrichedContext A X) (V : PropVar → Concept A X F.I)
    (α : ObjLbl → A) (χ : FeatLbl → X) (γ : SeqItem ObjLbl FeatLbl PropVar) (p : PropVar)
    (ψ : Formula PropVar) :
    (γ.subst p ψ).Sat F V α χ ↔
      γ.Sat F (by classical exact Function.update V p (F.eval V ψ)) α χ := by
  cases γ with
  | objForm a φ => simp [EnrichedContext.forces_iff]
  | featForm x φ => simp [EnrichedContext.coForces_iff]
  | rel R u v => rfl

/-- Coincidence lemma for `SeqItem.Sat`: satisfaction depends only on the values of `α` and `χ`
at labels occurring free in `γ`. -/
theorem sat_congr {F : EnrichedContext A X} {V : PropVar → Concept A X F.I}
    {α α' : ObjLbl → A} {χ χ' : FeatLbl → X} {γ : SeqItem ObjLbl FeatLbl PropVar}
    (hα : ∀ a, γ.HasObjLbl a → α a = α' a) (hχ : ∀ x, γ.HasFeatLbl x → χ x = χ' x) :
    γ.Sat F V α χ ↔ γ.Sat F V α' χ' := by
  cases γ with
  | objForm a φ =>
    simp only [sat_objForm, hα a rfl]
  | featForm x φ =>
    simp only [sat_featForm, hχ x rfl]
  | rel R u v =>
    simp only [sat_rel]
    rw [PolaritySort.interpLbl_congr (fun a ha ↦ hα a (Or.inl ha))
          (fun x hx ↦ hχ x (Or.inl hx)),
        PolaritySort.interpLbl_congr (fun a ha ↦ hα a (Or.inr ha))
          (fun x hx ↦ hχ x (Or.inr hx))]

/-- Updating `α` at an object label `a` not occurring in `γ` leaves `γ.Sat` unchanged. -/
theorem sat_update_obj_of_not_hasObjLbl [DecidableEq ObjLbl] {F : EnrichedContext A X}
    {V : PropVar → Concept A X F.I} {α : ObjLbl → A} {χ : FeatLbl → X}
    {γ : SeqItem ObjLbl FeatLbl PropVar} {a : ObjLbl} (ha : ¬ γ.HasObjLbl a) (a₀ : A) :
    γ.Sat F V (Function.update α a a₀) χ ↔ γ.Sat F V α χ :=
  sat_congr
    (fun b hb ↦ Function.update_of_ne (fun hEq : b = a ↦ ha (hEq ▸ hb)) a₀ α)
    (fun _ _ ↦ rfl)

/-- Updating `χ` at a feature label `x` not occurring in `γ` leaves `γ.Sat` unchanged. -/
theorem sat_update_feat_of_not_hasFeatLbl [DecidableEq FeatLbl] {F : EnrichedContext A X}
    {V : PropVar → Concept A X F.I} {α : ObjLbl → A} {χ : FeatLbl → X}
    {γ : SeqItem ObjLbl FeatLbl PropVar} {x : FeatLbl} (hx : ¬ γ.HasFeatLbl x) (x₀ : X) :
    γ.Sat F V α (Function.update χ x x₀) ↔ γ.Sat F V α χ :=
  sat_congr
    (fun _ _ ↦ rfl)
    (fun y hy ↦ Function.update_of_ne (fun hEq : y = x ↦ hx (hEq ▸ hy)) x₀ χ)

end Semantics

end SeqItem

namespace Sequent

section Validity

variable {ObjLbl FeatLbl : Type u} {A X : Type v} {PropVar : Type w}

/-- Validity of a labelled sequent $\Gamma \vdash \Delta$ on an enriched formal context
`F : EnrichedContext A X`:
$\forall V \forall \alpha \forall \chi \left(\bigwedge_{\gamma \in \Gamma}
\iota_{(V, \alpha, \chi)}(\gamma) \Longrightarrow \bigvee_{\delta \in \Delta}
\iota_{(V, \alpha, \chi)}(\delta)\right)$. -/
def ValidOn (F : EnrichedContext A X) (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) : Prop :=
  ∀ (V : PropVar → Concept A X F.I) (α : ObjLbl → A) (χ : FeatLbl → X),
    (∀ γ ∈ Γ, γ.Sat F V α χ) → ∃ δ ∈ Δ, δ.Sat F V α χ

/-- Definitional expansion of `Sequent.ValidOn`. -/
lemma validOn_def (F : EnrichedContext A X) (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) :
    ValidOn F Γ Δ =
      ∀ (V : PropVar → Concept A X F.I) (α : ObjLbl → A) (χ : FeatLbl → X),
        (∀ γ ∈ Γ, γ.Sat F V α χ) → ∃ δ ∈ Δ, δ.Sat F V α χ := rfl

theorem validOn_iff {F : EnrichedContext A X} {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} :
    ValidOn F Γ Δ ↔
      ∀ (V : PropVar → Concept A X F.I) (α : ObjLbl → A) (χ : FeatLbl → X),
        (∀ γ ∈ Γ, γ.Sat F V α χ) → ∃ δ ∈ Δ, δ.Sat F V α χ := Iff.rfl

/-- Contrapositive introduction principle for `Sequent.ValidOn`: it suffices to derive `False`
under the assumption that every item in `Γ` is satisfied and every item in `Δ` is refuted. -/
theorem validOn_of_imp_false {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)}
    (h : ∀ (V : PropVar → Concept A X F.I) (α : ObjLbl → A) (χ : FeatLbl → X),
      (∀ γ ∈ Γ, γ.Sat F V α χ) → (∀ δ ∈ Δ, ¬ δ.Sat F V α χ) → False) :
    ValidOn F Γ Δ := by
  intro V α χ hΓ
  by_contra hΔ
  push Not at hΔ
  exact h V α χ hΓ hΔ

/-- Introduction principle for `Sequent.ValidOn F Γ (δ ::ₘ Δ)`: it suffices to prove `δ.Sat`
assuming every item in `Γ` is satisfied and every item in `Δ` is refuted. -/
theorem validOn_cons_right_of_imp {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {δ : SeqItem ObjLbl FeatLbl PropVar}
    (h : ∀ (V : PropVar → Concept A X F.I) (α : ObjLbl → A) (χ : FeatLbl → X),
      (∀ γ ∈ Γ, γ.Sat F V α χ) → (∀ ξ ∈ Δ, ¬ ξ.Sat F V α χ) → δ.Sat F V α χ) :
    ValidOn F Γ (δ ::ₘ Δ) := by
  refine validOn_of_imp_false fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons] at hΔ
  exact hΔ.1 (h V α χ hΓ hΔ.2)

/-- Weakening / monotonicity of `Sequent.ValidOn` in both antecedent and succedent multisets. -/
theorem ValidOn.mono {F : EnrichedContext A X}
    {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (SeqItem ObjLbl FeatLbl PropVar)}
    (hΓ : Γ₁ ≤ Γ₂) (hΔ : Δ₁ ≤ Δ₂) (h : ValidOn F Γ₁ Δ₁) : ValidOn F Γ₂ Δ₂ := by
  intro V α χ hΓ₂
  obtain ⟨δ, hδ, hSat⟩ := h V α χ (fun γ hγ ↦ hΓ₂ γ (Multiset.mem_of_le hΓ hγ))
  exact ⟨δ, Multiset.mem_of_le hΔ hδ, hSat⟩

/-- Left weakening of `Sequent.ValidOn` by a single sequent item. -/
theorem ValidOn.wk_left {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (γ : SeqItem ObjLbl FeatLbl PropVar)
    (h : ValidOn F Γ Δ) : ValidOn F (γ ::ₘ Γ) Δ :=
  h.mono (Multiset.le_cons_self Γ γ) le_rfl

/-- Right weakening of `Sequent.ValidOn` by a single sequent item. -/
theorem ValidOn.wk_right {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (δ : SeqItem ObjLbl FeatLbl PropVar)
    (h : ValidOn F Γ Δ) : ValidOn F Γ (δ ::ₘ Δ) :=
  h.mono le_rfl (Multiset.le_cons_self Δ δ)

/-- Identity soundness: any sequent sharing a common item `γ` in `Γ` and `Δ` is valid on `F`. -/
theorem ValidOn.id_mem {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {γ : SeqItem ObjLbl FeatLbl PropVar}
    (hΓ : γ ∈ Γ) (hΔ : γ ∈ Δ) : ValidOn F Γ Δ :=
  fun _ _ _ hSat ↦ ⟨γ, hΔ, hSat γ hΓ⟩

/-- Cut soundness for `Sequent.ValidOn`: cutting `γ` between `Γ ⊢ γ ::ₘ Δ` and `γ ::ₘ Γ' ⊢ Δ'`
yields `Γ + Γ' ⊢ Δ + Δ'`. -/
theorem ValidOn.cut {F : EnrichedContext A X}
    {Γ Δ Γ' Δ' : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {γ : SeqItem ObjLbl FeatLbl PropVar}
    (h₁ : ValidOn F Γ (γ ::ₘ Δ)) (h₂ : ValidOn F (γ ::ₘ Γ') Δ') :
    ValidOn F (Γ + Γ') (Δ + Δ') := by
  intro V α χ hΓΓ'
  obtain ⟨δ, hδ, hSat⟩ := h₁ V α χ (fun ξ hξ ↦ hΓΓ' ξ (Multiset.mem_add.mpr (Or.inl hξ)))
  rcases Multiset.mem_cons.mp hδ with rfl | hδΔ
  · obtain ⟨δ', hδ', hSat'⟩ := h₂ V α χ (by
      rw [Multiset.forall_mem_cons]
      exact ⟨hSat, fun ξ hξ ↦ hΓΓ' ξ (Multiset.mem_add.mpr (Or.inr hξ))⟩)
    exact ⟨δ', Multiset.mem_add.mpr (Or.inr hδ'), hSat'⟩
  · exact ⟨δ, Multiset.mem_add.mpr (Or.inl hδΔ), hSat⟩

/-- `Sequent.ValidOn` is closed under simultaneous formula substitution `SeqItem.substAll`. -/
theorem ValidOn.substAll {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (σ : PropVar → Formula PropVar)
    (h : ValidOn F Γ Δ) :
    ValidOn F (Γ.map (SeqItem.substAll σ)) (Δ.map (SeqItem.substAll σ)) := by
  intro V α χ hΓ
  obtain ⟨δ, hδ, hSat⟩ := h (fun p ↦ F.eval V (σ p)) α χ (fun γ hγ ↦ by
    have := hΓ (γ.substAll σ) (Multiset.mem_map_of_mem _ hγ)
    exact (SeqItem.sat_substAll F V α χ σ γ).mp this)
  exact ⟨δ.substAll σ, Multiset.mem_map_of_mem _ hδ, (SeqItem.sat_substAll F V α χ σ δ).mpr hSat⟩

/-- `Sequent.ValidOn` is closed under single-variable formula substitution `SeqItem.subst`. -/
theorem ValidOn.subst {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (p : PropVar) (ψ : Formula PropVar)
    (h : ValidOn F Γ Δ) :
    ValidOn F (Γ.map fun γ ↦ γ.subst p ψ) (Δ.map fun δ ↦ δ.subst p ψ) :=
  h.substAll _

/-- Object-eigenvariable implication extraction: if `γ ::ₘ Γ ⊢ δ ::ₘ Δ` is valid on `F` and `a` is
fresh in `Γ, Δ`, then whenever `(V, α, χ)` satisfies `Γ` and refutes `Δ`, updating `α` at `a` to
any `a₀ : A` turns `γ.Sat` into `δ.Sat`. -/
theorem ValidOn.forall_obj_imp [DecidableEq ObjLbl] {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {γ δ : SeqItem ObjLbl FeatLbl PropVar}
    {a : ObjLbl} (hValid : ValidOn F (γ ::ₘ Γ) (δ ::ₘ Δ)) (hFresh : ObjFresh a Γ Δ)
    {V : PropVar → Concept A X F.I} {α : ObjLbl → A} {χ : FeatLbl → X}
    (hΓ : ∀ ξ ∈ Γ, ξ.Sat F V α χ) (hΔ : ∀ ξ ∈ Δ, ¬ ξ.Sat F V α χ) (a₀ : A)
    (hγ : γ.Sat F V (Function.update α a a₀) χ) :
    δ.Sat F V (Function.update α a a₀) χ := by
  obtain ⟨ξ, hξ, hSat⟩ := hValid V (Function.update α a a₀) χ (by
    rw [Multiset.forall_mem_cons]
    refine ⟨hγ, fun η hη ↦ ?_⟩
    exact (SeqItem.sat_update_obj_of_not_hasObjLbl (hFresh.1 η hη) a₀).mpr (hΓ η hη))
  rcases Multiset.mem_cons.mp hξ with rfl | hξΔ
  · exact hSat
  · exact False.elim (hΔ ξ hξΔ
      ((SeqItem.sat_update_obj_of_not_hasObjLbl (hFresh.2 ξ hξΔ) a₀).mp hSat))

/-- Object-eigenvariable right extraction: if `Γ ⊢ δ ::ₘ Δ` is valid on `F` and `a` is fresh in
`Γ, Δ`, then whenever `(V, α, χ)` satisfies `Γ` and refutes `Δ`, `δ.Sat` holds at every update
`Function.update α a a₀`. -/
theorem ValidOn.forall_obj_right [DecidableEq ObjLbl] {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {δ : SeqItem ObjLbl FeatLbl PropVar}
    {a : ObjLbl} (hValid : ValidOn F Γ (δ ::ₘ Δ)) (hFresh : ObjFresh a Γ Δ)
    {V : PropVar → Concept A X F.I} {α : ObjLbl → A} {χ : FeatLbl → X}
    (hΓ : ∀ ξ ∈ Γ, ξ.Sat F V α χ) (hΔ : ∀ ξ ∈ Δ, ¬ ξ.Sat F V α χ) (a₀ : A) :
    δ.Sat F V (Function.update α a a₀) χ := by
  obtain ⟨ξ, hξ, hSat⟩ := hValid V (Function.update α a a₀) χ (fun η hη ↦
    (SeqItem.sat_update_obj_of_not_hasObjLbl (hFresh.1 η hη) a₀).mpr (hΓ η hη))
  rcases Multiset.mem_cons.mp hξ with rfl | hξΔ
  · exact hSat
  · exact False.elim (hΔ ξ hξΔ
      ((SeqItem.sat_update_obj_of_not_hasObjLbl (hFresh.2 ξ hξΔ) a₀).mp hSat))

/-- Feature-eigenvariable implication extraction: if `γ ::ₘ Γ ⊢ δ ::ₘ Δ` is valid on `F` and `x`
is fresh in `Γ, Δ`, then whenever `(V, α, χ)` satisfies `Γ` and refutes `Δ`, updating `χ` at `x`
to any `x₀ : X` turns `γ.Sat` into `δ.Sat`. -/
theorem ValidOn.forall_feat_imp [DecidableEq FeatLbl] {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {γ δ : SeqItem ObjLbl FeatLbl PropVar}
    {x : FeatLbl} (hValid : ValidOn F (γ ::ₘ Γ) (δ ::ₘ Δ)) (hFresh : FeatFresh x Γ Δ)
    {V : PropVar → Concept A X F.I} {α : ObjLbl → A} {χ : FeatLbl → X}
    (hΓ : ∀ ξ ∈ Γ, ξ.Sat F V α χ) (hΔ : ∀ ξ ∈ Δ, ¬ ξ.Sat F V α χ) (x₀ : X)
    (hγ : γ.Sat F V α (Function.update χ x x₀)) :
    δ.Sat F V α (Function.update χ x x₀) := by
  obtain ⟨ξ, hξ, hSat⟩ := hValid V α (Function.update χ x x₀) (by
    rw [Multiset.forall_mem_cons]
    refine ⟨hγ, fun η hη ↦ ?_⟩
    exact (SeqItem.sat_update_feat_of_not_hasFeatLbl (hFresh.1 η hη) x₀).mpr (hΓ η hη))
  rcases Multiset.mem_cons.mp hξ with rfl | hξΔ
  · exact hSat
  · exact False.elim (hΔ ξ hξΔ
      ((SeqItem.sat_update_feat_of_not_hasFeatLbl (hFresh.2 ξ hξΔ) x₀).mp hSat))

/-- Feature-eigenvariable right extraction: if `Γ ⊢ δ ::ₘ Δ` is valid on `F` and `x` is fresh in
`Γ, Δ`, then whenever `(V, α, χ)` satisfies `Γ` and refutes `Δ`, `δ.Sat` holds at every update
`Function.update χ x x₀`. -/
theorem ValidOn.forall_feat_right [DecidableEq FeatLbl] {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {δ : SeqItem ObjLbl FeatLbl PropVar}
    {x : FeatLbl} (hValid : ValidOn F Γ (δ ::ₘ Δ)) (hFresh : FeatFresh x Γ Δ)
    {V : PropVar → Concept A X F.I} {α : ObjLbl → A} {χ : FeatLbl → X}
    (hΓ : ∀ ξ ∈ Γ, ξ.Sat F V α χ) (hΔ : ∀ ξ ∈ Δ, ¬ ξ.Sat F V α χ) (x₀ : X) :
    δ.Sat F V α (Function.update χ x x₀) := by
  obtain ⟨ξ, hξ, hSat⟩ := hValid V α (Function.update χ x x₀) (fun η hη ↦
    (SeqItem.sat_update_feat_of_not_hasFeatLbl (hFresh.1 η hη) x₀).mpr (hΓ η hη))
  rcases Multiset.mem_cons.mp hξ with rfl | hξΔ
  · exact hSat
  · exact False.elim (hΔ ξ hξΔ
      ((SeqItem.sat_update_feat_of_not_hasFeatLbl (hFresh.2 ξ hξΔ) x₀).mp hSat))

/-- A singleton object-labelled sequent `{a : φ} ⊢ {a : ψ}` is valid on `F` iff `φ ⊢ ψ` is valid
on the enriched formal context `F`. -/
theorem validOn_singleton_objForm_iff (F : EnrichedContext A X) (a : ObjLbl)
    (φ ψ : Formula PropVar) :
    ValidOn (FeatLbl := FeatLbl) F {.objForm a φ} {.objForm a ψ} ↔ F.ValidOnFrame φ ψ := by
  constructor
  · intro h V
    by_cases hX : Nonempty X
    · obtain ⟨x₀⟩ := hX
      rw [EnrichedContext.validInModel_iff_forces]
      intro a₀ ha₀
      obtain ⟨δ, hδ, hSat⟩ := h V (fun _ ↦ a₀) (fun _ ↦ x₀) (by
        intro γ hγ
        rw [Multiset.mem_singleton.mp hγ]
        exact ha₀)
      rw [Multiset.mem_singleton.mp hδ] at hSat
      exact hSat
    · rw [not_nonempty_iff] at hX
      rw [EnrichedContext.validInModel_iff_coForces]
      exact fun x ↦ IsEmpty.elim hX x
  · intro h V α χ hΓ
    refine ⟨.objForm a ψ, Multiset.mem_singleton_self _, ?_⟩
    exact h V (hΓ (.objForm a φ) (Multiset.mem_singleton_self _))

/-- A singleton feature-labelled sequent `{x :: ψ} ⊢ {x :: φ}` is valid on `F` iff `φ ⊢ ψ` is
valid on the enriched formal context `F`. -/
theorem validOn_singleton_featForm_iff (F : EnrichedContext A X) (x : FeatLbl)
    (φ ψ : Formula PropVar) :
    ValidOn (ObjLbl := ObjLbl) F {.featForm x ψ} {.featForm x φ} ↔ F.ValidOnFrame φ ψ := by
  constructor
  · intro h V
    by_cases hA : Nonempty A
    · obtain ⟨a₀⟩ := hA
      rw [EnrichedContext.validInModel_iff_coForces]
      intro x₀ hx₀
      obtain ⟨δ, hδ, hSat⟩ := h V (fun _ ↦ a₀) (fun _ ↦ x₀) (by
        intro γ hγ
        rw [Multiset.mem_singleton.mp hγ]
        exact hx₀)
      rw [Multiset.mem_singleton.mp hδ] at hSat
      exact hSat
    · rw [not_nonempty_iff] at hA
      rw [EnrichedContext.validInModel_iff_forces]
      exact fun a ↦ IsEmpty.elim hA a
  · intro h V α χ hΓ
    refine ⟨.featForm x φ, Multiset.mem_singleton_self _, ?_⟩
    exact (EnrichedContext.validInModel_iff_coForces.mp (h V)) (χ x)
      (hΓ (.featForm x ψ) (Multiset.mem_singleton_self _))

end Validity

end Sequent

end Papers.arxiv_2401_10143
