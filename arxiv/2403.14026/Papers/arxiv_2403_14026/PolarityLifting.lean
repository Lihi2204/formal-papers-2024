module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willem Conradie, Krishna Manoorkar,
   Alessandra Palmigiano, Mattia Panettiere, "Modal reduction principles: a parametric shift to
   graphs", arXiv:2403.14026, https://arxiv.org/abs/2403.14026. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14026.RelationalApproximation
public import Papers.arxiv_2403_14026.RelationalCompositions

/-!
# Lifting Graph-Based Frames to Polarity-Based Frames

Section 6.4 (`MRP_graph.tex`, lines 2487–2583) and Section 1 table polarity row (line 272) of
Conradie, Manoorkar, Palmigiano, and Panettiere, *"Modal reduction principles: a parametric shift
to graphs"* (`arXiv:2403.14026v1`), formalized under standard Lean axioms.

## Main declarations
- `IsPolBoxCompatible`, `IsPolDiaCompatible`, `PolarityBasedFrame`: $I$-compatibility, polarity
  $\mathcal{L}$-frames, complex algebras $\mathbb{P}^+$ on `Concept`, and `ValidSequent`.
- `liftRelI`, `liftRelJ`, `PolarityBasedFrame.ofGraphBasedFrame`: lifting to
  $\mathbb{P}_{\mathbb{F}}$, Lemma 12, and $\mathbb{P}_{\mathbb{F}}^+ = \mathbb{F}^+$ (Def. 20).
- `PolarityBasedFrame.compIAX`, `PolarityBasedFrame.compIXA`, `polCompHet`, `PRelSort`,
  `PRelTerm`, `prelOfDiaWord`, `prelOfBoxWord`, `prelOfChi`, `prelOfZeta`: polarity compositions,
  4-sorted $\mathsf{PRel}_{\mathcal{L}}$ (with $R_{\blacksquare}, R_{\Diamondblack}$ from lines
  2538–2539 & Table 3, and `compHet` typing $\rho = \beta ; \delta$, $\lambda = \delta ; \beta$),
  and polarity correspondence.
- `IsILifting`, `IsJLifting`, `InductiveMRPTypeA.isJLifting`, `InductiveMRPTypeB.isILifting`:
  Def. 21, Theorem 2, and worked examples $\Box p \le p$, $\Box p \le \Box\Box p$ (Example 9).

## Source correspondence
- Lines 728–737, 2491–2516 (Def. 20, Lemma 12): `IsPolBoxCompatible`, `IsPolDiaCompatible`,
  `PolarityBasedFrame`, `liftRelI`, `liftRelJ`, `isPolBoxCompatible_liftRelI_iff`,
  `isPolDiaCompatible_liftRelJ_iff`, `PolarityBasedFrame.ofGraphBasedFrame`,
  `PolarityBasedFrame.validSequent_ofGraphBasedFrame_iff`.
- Lines 2517–2543: `PolarityBasedFrame.compIAX`, `PolarityBasedFrame.compIXA`, `polCompHet`,
  `PRelSort`, `PRelTerm`, `prelOfDiaWord`, `prelOfBoxWord`, `prelOfChi`, `prelOfZeta`,
  `InductiveMRPTypeA.validSequent_polarityBasedFrame_iff`,
  `InductiveMRPTypeB.validSequent_polarityBasedFrame_iff`.
- Lines 2546–2582 (Def. 21, Theorem 2, Example 9) & line 272: `IsILifting`, `IsJLifting`,
  `InductiveMRPTypeA.isJLifting`, `InductiveMRPTypeB.isILifting`, `isILifting_relBox_relI`,
  `isILifting_relBox_compIAX_relBox`, `PolarityBasedFrame.modelsPRelLe_relBox_compIAX_iff`,
  `IsPolBoxTransLiteral`, `not_isPolBoxTransLiteral_ofGraphBasedFrame_univ_fin2`.

## Formalization Notes
- `MRP_graph.tex` (`arXiv:2403.14026v1`, §1, line 272) writes outer $I$ instead of $R_\Box$ in the
  correspondent of $\Box p \vdash \Box\Box p$ ($R_\Box \subseteq R_\Box \, ;_I \, R_\Box$, line
  2580 and Table 3 line 2623; `PolarityBasedFrame.modelsPRelLe_relBox_compIAX_iff`), refuted on
  `(Fin 2, Set.univ)` by `not_isPolBoxTransLiteral_ofGraphBasedFrame_univ_fin2`.
- `MRP_graph.tex` (`arXiv:2403.14026v1`, §6.4, lines 2522–2526) swaps factor orders in
  $\mathsf{T}_{A \times A} \ni \rho ::= \delta ; \beta$ and $\mathsf{T}_{X \times X} \ni \lambda
  ::= \beta ; \delta$ ($\beta ; \delta \subseteq A \times A$ and $\delta ; \beta \subseteq
  X \times X$, separated on `Fin 2` by `polCompHet_relBox_relDia_ne_on_fin2`), and omits the
  $\mathcal{L}^*$ adjoint relation constants $R_{\blacksquare}, R_{\Diamondblack}$ used in lines
  2538–2539 and Table 3 (`PRelTerm.relBlackBox`, `PRelTerm.relBlackDia`).
-/

public section
namespace Papers.arxiv_2403_14026
open OrderDual Set NormalLatticeExpansion

/-! ### 1. $I$-compatibility, polarity-based $\mathcal{L}$-frames, and complex algebras -/
section PolCompatibility
variable {A X : Type*}
/-- $\Box$-$I$-compatibility of $R \subseteq A \times X$ with respect to $I$. -/
def IsPolBoxCompatible (I R : SetRel A X) : Prop :=
  (∀ x : X, roundLower I (roundUpper I (roundLower R {x})) ⊆ roundLower R {x}) ∧
    (∀ a : A, roundUpper I (roundLower I (roundUpper R {a})) ⊆ roundUpper R {a})
/-- $\Diamond$-$I$-compatibility of $T \subseteq X \times A$ with respect to $I$. -/
def IsPolDiaCompatible (I : SetRel A X) (T : SetRel X A) : Prop :=
  (∀ a : A, roundUpper I (roundLower I (roundLower T {a})) ⊆ roundLower T {a}) ∧
    (∀ x : X, roundLower I (roundUpper I (roundUpper T {x})) ⊆ roundUpper T {x})
@[simp, grind =] theorem isPolBoxCompatible_iff {I R : SetRel A X} : IsPolBoxCompatible I R ↔
    (∀ x : X, roundLower I (roundUpper I (roundLower R {x})) ⊆ roundLower R {x}) ∧
      (∀ a : A, roundUpper I (roundLower I (roundUpper R {a})) ⊆ roundUpper R {a}) := by rfl
@[simp, grind =] theorem isPolDiaCompatible_iff {I : SetRel A X} {T : SetRel X A} :
    IsPolDiaCompatible I T ↔
      (∀ a : A, roundUpper I (roundLower I (roundLower T {a})) ⊆ roundLower T {a}) ∧
        (∀ x : X, roundLower I (roundUpper I (roundUpper T {x})) ⊆ roundUpper T {x}) := by rfl
private lemma invL {I : SetRel A X} {T : SetRel X A} :
    IsPolDiaCompatible I T ↔ IsPolBoxCompatible I.inv T := by rfl
private lemma isPolDiaCompatible_inv_iff {I R : SetRel A X} :
    IsPolDiaCompatible I R.inv ↔ IsPolBoxCompatible I R := and_comm
private lemma isPolBoxCompatible_self (I : SetRel A X) : IsPolBoxCompatible I I :=
  ⟨fun x ↦ (roundLower_roundUpper_roundLower I {x}).subset,
    fun a ↦ (roundUpper_roundLower_roundUpper I {a}).subset⟩
/-- Galois stability $I^{(0)}[I^{(1)}[R^{(0)}[Y]]] = R^{(0)}[Y]$ for $\Box$-$I$-compatible $R$. -/
theorem IsPolBoxCompatible.cl10_roundLower_eq {I R : SetRel A X} (hR : IsPolBoxCompatible I R)
    (Y : Set X) : roundLower I (roundUpper I (roundLower R Y)) = roundLower R Y :=
  subset_antisymm (fun _ ha x hx ↦ mem_roundLower_singleton.mp (hR.1 x
    (roundLower_anti (roundUpper_anti (roundLower_anti (singleton_subset_iff.mpr hx))) ha)))
    (subset_roundLower_roundUpper I _)
/-- Lower polar $R^{(0)}[Y]$ of a $\Box$-$I$-compatible relation is a formal extent of $I$. -/
theorem IsPolBoxCompatible.isExtent_roundLower {I R : SetRel A X} (hR : IsPolBoxCompatible I R)
    (Y : Set X) : Order.IsExtent (fun a x ↦ (a, x) ∈ I) (roundLower R Y) :=
  Order.isExtent_iff.mpr (hR.cl10_roundLower_eq Y)
private lemma IsPolBoxCompatible.roundLower_cl01 {I R : SetRel A X} (hR : IsPolBoxCompatible I R)
    (Y : Set X) : roundLower R (roundUpper I (roundLower I Y)) = roundLower R Y := by
  ext a; simp only [← singleton_subset_iff, subset_roundLower_iff_subset_roundUpper]
  exact ⟨(subset_roundUpper_roundLower I Y).trans,
    fun h ↦ (roundUpper_anti (roundLower_anti h)).trans (hR.2 a)⟩
/-- Galois stability $I^{(1)}[I^{(0)}[T^{(0)}[B]]] = T^{(0)}[B]$ for compatible $T$. -/
theorem IsPolDiaCompatible.cl01_roundLower_eq {I : SetRel A X} {T : SetRel X A}
    (hT : IsPolDiaCompatible I T) (B : Set A) :
    roundUpper I (roundLower I (roundLower T B)) = roundLower T B :=
  (invL.mp hT).cl10_roundLower_eq B
/-- Lower polar $T^{(0)}[B]$ of a $\Diamond$-$I$-compatible relation is a formal intent of $I$. -/
theorem IsPolDiaCompatible.isIntent_roundLower {I : SetRel A X} {T : SetRel X A}
    (hT : IsPolDiaCompatible I T) (B : Set A) :
    Order.IsIntent (fun a x ↦ (a, x) ∈ I) (roundLower T B) :=
  Order.isIntent_iff.mpr (hT.cl01_roundLower_eq B)
private lemma IsPolDiaCompatible.roundLower_cl10 {I : SetRel A X} {T : SetRel X A}
    (hT : IsPolDiaCompatible I T) (B : Set A) :
    roundLower T (roundLower I (roundUpper I B)) = roundLower T B := (invL.mp hT).roundLower_cl01 B
end PolCompatibility

/-- A *polarity-based $\mathcal{L}$-frame* $\mathbb{P} = (A, X, I, R_\Diamond, R_\Box)$. -/
@[ext] structure PolarityBasedFrame (A X : Type*) where
  /-- Incidence relation $I \subseteq A \times X$ of the formal context. -/ relI : SetRel A X
  /-- Modal diamond relation $R_\Diamond \subseteq X \times A$. -/ relDia : SetRel X A
  /-- Modal box relation $R_\Box \subseteq A \times X$. -/ relBox : SetRel A X
  /-- $\Diamond$-$I$-compatibility. -/ isPolDiaCompatible_relDia : IsPolDiaCompatible relI relDia
  /-- $\Box$-$I$-compatibility. -/ isPolBoxCompatible_relBox : IsPolBoxCompatible relI relBox

namespace PolarityBasedFrame
section ComplexAlgebra
variable {A X Q : Type*} (P : PolarityBasedFrame A X)
/-- Converse incidence relation $J := I^{-1} \subseteq X \times A$. -/
def relJ : SetRel X A := P.relI.inv
/-- Converse box relation $R_{\Diamondblack} := R_\Box^{-1} \subseteq X \times A$. -/
def relBlackDia : SetRel X A := P.relBox.inv
/-- Converse diamond relation $R_{\blacksquare} := R_\Diamond^{-1} \subseteq A \times X$. -/
def relBlackBox : SetRel A X := P.relDia.inv
private abbrev dual : PolarityBasedFrame X A := ⟨P.relI.inv, P.relBox, P.relDia,
  invL.mpr (by simpa using P.isPolBoxCompatible_relBox), invL.mp P.isPolDiaCompatible_relDia⟩
@[simp, grind =] lemma mem_relJ_iff {x : X} {a : A} : (x, a) ∈ P.relJ ↔ (a, x) ∈ P.relI := by rfl
@[simp, grind =] lemma mem_relBlackDia_iff {x : X} {a : A} :
    (x, a) ∈ P.relBlackDia ↔ (a, x) ∈ P.relBox := by rfl
@[simp, grind =] lemma mem_relBlackBox_iff {a : A} {x : X} :
    (a, x) ∈ P.relBlackBox ↔ (x, a) ∈ P.relDia := by rfl
private lemma isPolDiaCompatible_relBlackDia : IsPolDiaCompatible P.relI P.relBlackDia :=
  isPolDiaCompatible_inv_iff.mpr P.isPolBoxCompatible_relBox
private lemma isPolBoxCompatible_relBlackBox : IsPolBoxCompatible P.relI P.relBlackBox :=
  and_comm.mp P.isPolDiaCompatible_relDia
private lemma isPolDiaCompatible_relJ : IsPolDiaCompatible P.relI P.relJ :=
  isPolDiaCompatible_inv_iff.mpr (isPolBoxCompatible_self P.relI)
/-- The concept lattice $\mathbb{P}^+$ of formal concepts of $(A, X, I)$. -/
abbrev ConceptLattice : Type _ := Concept A X (fun a x ↦ (a, x) ∈ P.relI)
/-- Object concepts $\mathbf{j}(a)$ are join-dense in $\mathbb{P}^+$. -/
theorem isSupDense_range_ofObject :
    IsSupDense (Set.range (Concept.ofObject (fun a x ↦ (a, x) ∈ P.relI))) := by
  refine isSupDense_iff_eq_sSup.mpr fun c ↦ le_antisymm ?_ (sSup_le fun _ hc' ↦ hc'.2)
  rw [← Concept.extent_subset_extent_iff]; intro a ha
  exact Concept.extent_subset_extent_iff.mpr
    (le_sSup (s := {d ∈ Set.range (Concept.ofObject (fun a x ↦ (a, x) ∈ P.relI)) | d ≤ c})
      ⟨⟨a, rfl⟩, Concept.ofObjects_le_iff.mpr (singleton_subset_iff.mpr ha)⟩)
    (subset_roundLower_roundUpper P.relI {a} (mem_singleton a))
/-- Attribute concepts $\mathbf{m}(x)$ are meet-dense in $\mathbb{P}^+$. -/
theorem isInfDense_range_ofAttribute :
    IsInfDense (Set.range (Concept.ofAttribute (fun a x ↦ (a, x) ∈ P.relI))) := by
  refine isInfDense_iff_eq_sInf.mpr fun c ↦ le_antisymm (le_sInf fun _ hc' ↦ hc'.2) ?_
  rw [← Concept.intent_subset_intent_iff]; intro x hx
  exact Concept.intent_subset_intent_iff.mpr
    (sInf_le (s := {d ∈ Set.range (Concept.ofAttribute (fun a x ↦ (a, x) ∈ P.relI)) | c ≤ d})
      ⟨⟨x, rfl⟩, Concept.le_ofAttributes_iff.mpr (singleton_subset_iff.mpr hx)⟩)
    (subset_roundUpper_roundLower P.relI {x} (mem_singleton x))
private def boxOfCompatible (R : SetRel A X) (hR : IsPolBoxCompatible P.relI R)
    (c : P.ConceptLattice) : P.ConceptLattice :=
  ⟨roundLower R c.intent, _, rfl, hR.cl10_roundLower_eq c.intent⟩
private def diaOfCompatible (T : SetRel X A) (hT : IsPolDiaCompatible P.relI T)
    (c : P.ConceptLattice) : P.ConceptLattice :=
  ⟨_, roundLower T c.extent, hT.cl01_roundLower_eq c.extent, rfl⟩
private lemma gc_diaOfCompatible_inv_boxOfCompatible (R : SetRel A X)
    (hR : IsPolBoxCompatible P.relI R) :
    GaloisConnection (P.diaOfCompatible R.inv (isPolDiaCompatible_inv_iff.mpr hR))
      (P.boxOfCompatible R hR) := fun c d ↦ by
  rw [← Concept.intent_subset_intent_iff, ← Concept.extent_subset_extent_iff]
  change d.intent ⊆ roundUpper R c.extent ↔ c.extent ⊆ roundLower R d.intent
  exact subset_roundLower_iff_subset_roundUpper.symm
/-- Complex-algebra box operation $[R_\Box]$ on $\mathbb{P}^+$. -/
def boxConcept : P.ConceptLattice → P.ConceptLattice :=
  P.boxOfCompatible P.relBox P.isPolBoxCompatible_relBox
/-- Complex-algebra diamond operation $\langle R_\Diamond \rangle$ on $\mathbb{P}^+$. -/
def diaConcept : P.ConceptLattice → P.ConceptLattice :=
  P.diaOfCompatible P.relDia P.isPolDiaCompatible_relDia
/-- Right-adjoint operation $[R_{\blacksquare}]$ on $\mathbb{P}^+$. -/
def blackBoxConcept : P.ConceptLattice → P.ConceptLattice :=
  P.boxOfCompatible P.relBlackBox P.isPolBoxCompatible_relBlackBox
/-- Left-adjoint operation $\langle R_{\Diamondblack} \rangle$ on $\mathbb{P}^+$. -/
def blackDiaConcept : P.ConceptLattice → P.ConceptLattice :=
  P.diaOfCompatible P.relBlackDia P.isPolDiaCompatible_relBlackDia
/-- Galois connection $\langle R_{\Diamondblack} \rangle \dashv [R_\Box]$ on $\mathbb{P}^+$. -/
theorem gc_blackDiaConcept_boxConcept : GaloisConnection P.blackDiaConcept P.boxConcept :=
  fun c d ↦ P.gc_diaOfCompatible_inv_boxOfCompatible P.relBox P.isPolBoxCompatible_relBox c d
/-- Galois connection $\langle R_\Diamond \rangle \dashv [R_{\blacksquare}]$ on $\mathbb{P}^+$. -/
theorem gc_diaConcept_blackBoxConcept : GaloisConnection P.diaConcept P.blackBoxConcept :=
  fun c d ↦ P.gc_diaOfCompatible_inv_boxOfCompatible _ P.isPolBoxCompatible_relBlackBox c d
/-- Complex algebra $\mathbb{P}^+$ of a polarity-based frame as a `NormalLatticeExpansion`. -/
instance instNormalLatticeExpansion : NormalLatticeExpansion P.ConceptLattice where
  boxOp := P.boxConcept; diaOp := P.diaConcept
  boxOp_top := P.gc_blackDiaConcept_boxConcept.u_top
  boxOp_inf _ _ := P.gc_blackDiaConcept_boxConcept.u_inf
  diaOp_bot := P.gc_diaConcept_blackBoxConcept.l_bot
  diaOp_sup _ _ := P.gc_diaConcept_blackBoxConcept.l_sup
/-- Evaluation of a `StarModalWord` on the complex algebra $\mathbb{P}^+$. -/
def evalStarWord (w : StarModalWord) (c : P.ConceptLattice) : P.ConceptLattice :=
  w.evalOp P.boxConcept P.diaConcept P.blackBoxConcept P.blackDiaConcept c
lemma evalStarWord_def (w : StarModalWord) (c : P.ConceptLattice) : P.evalStarWord w c =
    w.evalOp P.boxConcept P.diaConcept P.blackBoxConcept P.blackDiaConcept c := by rfl
@[simp] lemma evalStarWord_comp (w₁ w₂ : StarModalWord) (c : P.ConceptLattice) :
    P.evalStarWord (w₁.comp w₂) c = P.evalStarWord w₁ (P.evalStarWord w₂ c) :=
  StarModalWord.evalOp_comp _ _ _ _ w₁ w₂ c
private lemma evalLE_toNDModalFormula (V : Q → P.ConceptLattice) (w : UnaryModalWord) (p : Q) :
    (w.toNDModalFormula p).evalLE V = P.evalStarWord w.toStar (V p) := by
  induction w <;> simp_all [evalStarWord, boxOp, diaOp]
/-- Sequent validity $\mathbb{P} \models \varphi \vdash \psi$ on $\mathbb{P}^+$. -/
def ValidSequent (φ ψ : NDModalFormula Q) : Prop :=
  ∀ V : Q → P.ConceptLattice, φ.evalLE V ≤ ψ.evalLE V
@[simp, grind =] theorem validSequent_iff {φ ψ : NDModalFormula Q} :
    P.ValidSequent φ ψ ↔ ∀ V : Q → P.ConceptLattice, φ.evalLE V ≤ ψ.evalLE V := by rfl
private lemma validSequent_toNDModalFormula_iff (s t : UnaryModalWord) (p : Q) :
    P.ValidSequent (s.toNDModalFormula p) (t.toNDModalFormula p) ↔
      ∀ c : P.ConceptLattice, P.evalStarWord s.toStar c ≤ P.evalStarWord t.toStar c :=
  ⟨fun h c ↦ by simpa only [evalLE_toNDModalFormula] using h fun _ ↦ c,
    fun h V ↦ by simpa only [evalLE_toNDModalFormula] using h (V p)⟩
end ComplexAlgebra
end PolarityBasedFrame

/-! ### 2. Lifting of graph-based frames to polarity-based frames -/
section LiftingFrames
open ReflexiveGraph
variable {Z Q : Type*}
/-- Lifted polarity relation $I_{R^c} := R^c \subseteq Z_A \times Z_X$. -/
@[expose] def liftRelI (R : SetRel Z Z) : SetRel Z Z := Rᶜ
/-- Dual lifted polarity relation $J_{R^c} := R^c \subseteq Z_X \times Z_A$. -/
@[expose] def liftRelJ (R : SetRel Z Z) : SetRel Z Z := Rᶜ
@[simp, grind =] theorem mem_liftRelI_iff {R : SetRel Z Z} {a x : Z} :
    (a, x) ∈ liftRelI R ↔ (a, x) ∉ R := Iff.rfl
@[simp, grind =] theorem mem_liftRelJ_iff {R : SetRel Z Z} {x a : Z} :
    (x, a) ∈ liftRelJ R ↔ (x, a) ∉ R := Iff.rfl
/-- Agreement of `liftRelI` membership with `ReflexiveGraph.liftedRelI`. -/
theorem mem_liftRelI_iff_liftedRelI {R : SetRel Z Z} {a x : Z} :
    (a, x) ∈ liftRelI R ↔ liftedRelI R a x := Iff.rfl
/-- Agreement of `liftRelJ` membership with `ReflexiveGraph.liftedRelJ`. -/
theorem mem_liftRelJ_iff_liftedRelJ {R : SetRel Z Z} {x a : Z} :
    (x, a) ∈ liftRelJ R ↔ liftedRelJ R x a := Iff.rfl
@[simp] private lemma rl_I (R : SetRel Z Z) (Y) : roundLower (liftRelI R) Y = relSqLower R Y := rfl
@[simp] private lemma ru_I (R : SetRel Z Z) (B) : roundUpper (liftRelI R) B = relSqUpper R B := rfl
@[simp] private lemma rl_J (R : SetRel Z Z) (B) : roundLower (liftRelJ R) B = relSqLower R B := rfl
@[simp] theorem liftRelI_subset_liftRelI_iff {R S : SetRel Z Z} :
    liftRelI R ⊆ liftRelI S ↔ S ⊆ R := compl_subset_compl
@[simp] theorem liftRelJ_subset_liftRelJ_iff {R S : SetRel Z Z} :
    liftRelJ R ⊆ liftRelJ S ↔ S ⊆ R := compl_subset_compl
/-- $I_{R^c}$ is $\Box$-$I_{E^c}$-compatible iff $R$ is $\Box$-$E$-compatible. -/
theorem isPolBoxCompatible_liftRelI_iff {G : ReflexiveGraph Z} {R : SetRel Z Z} :
    IsPolBoxCompatible (liftRelI G.edge) (liftRelI R) ↔ G.IsBoxCompatible R := by rfl
/-- $J_{R^c}$ is $\Diamond$-$I_{E^c}$-compatible iff $R$ is $\Diamond$-$E$-compatible. -/
theorem isPolDiaCompatible_liftRelJ_iff {G : ReflexiveGraph Z} {R : SetRel Z Z} :
    IsPolDiaCompatible (liftRelI G.edge) (liftRelJ R) ↔ G.IsDiaCompatible R := by rfl
/-- Lifting $\mathbb{P}_{\mathbb{F}} := (Z_A, Z_X, I_{E^c}, J_{R_\Diamond^c}, I_{R_\Box^c})$ of a
graph-based $\mathcal{L}$-frame $\mathbb{F}$. -/
@[expose] def PolarityBasedFrame.ofGraphBasedFrame (F : GraphBasedFrame Z) :
    PolarityBasedFrame Z Z :=
  ⟨liftRelI F.edge, liftRelJ F.relDia, liftRelI F.relBox,
    isPolDiaCompatible_liftRelJ_iff.mpr F.isDiaCompatible_relDia,
    isPolBoxCompatible_liftRelI_iff.mpr F.isBoxCompatible_relBox⟩
namespace PolarityBasedFrame
variable (F : GraphBasedFrame Z) (c : F.ConceptLattice)
@[simp] private lemma ofGraph_relI : (ofGraphBasedFrame F).relI = liftRelI F.edge := rfl
@[simp] private lemma ofGraph_relDia : (ofGraphBasedFrame F).relDia = liftRelJ F.relDia := rfl
@[simp] private lemma ofGraph_relBox : (ofGraphBasedFrame F).relBox = liftRelI F.relBox := rfl
@[simp] private lemma ofG_relJ : (ofGraphBasedFrame F).relJ = liftRelJ F.converseEdge := by rfl
@[simp] private lemma ofGraph_relBlackDia :
    (ofGraphBasedFrame F).relBlackDia = liftRelJ F.relBlackDia := by rfl
@[simp] private lemma ofGraph_relBlackBox :
    (ofGraphBasedFrame F).relBlackBox = liftRelI F.relBlackBox := by rfl
/-- Definitional coincidence $\mathbb{P}_{\mathbb{F}}^+ = \mathbb{F}^+$ of concept lattices. -/
theorem ofGraphBasedFrame_conceptLattice_eq :
    (ofGraphBasedFrame F).ConceptLattice = F.ConceptLattice := rfl
@[simp] theorem ofGraphBasedFrame_boxConcept :
    (ofGraphBasedFrame F).boxConcept c = F.boxConcept c := by rfl
@[simp] theorem ofGraphBasedFrame_diaConcept :
    (ofGraphBasedFrame F).diaConcept c = F.diaConcept c := by rfl
@[simp] theorem ofGraphBasedFrame_blackBoxConcept :
    (ofGraphBasedFrame F).blackBoxConcept c = F.blackBoxConcept c := by rfl
@[simp] theorem ofGraphBasedFrame_blackDiaConcept :
    (ofGraphBasedFrame F).blackDiaConcept c = F.blackDiaConcept c := by rfl
@[simp] theorem ofGraphBasedFrame_evalStarWord (w : StarModalWord) :
    (ofGraphBasedFrame F).evalStarWord w c = F.evalStarWord w c := by rfl
/-- Equivalence $\mathbb{P}_{\mathbb{F}} \models \varphi \vdash \psi \iff \mathbb{F} \models
\varphi \vdash \psi$ of sequent validity on the lifted polarity frame. -/
theorem validSequent_ofGraphBasedFrame_iff (φ ψ : NDModalFormula Q) :
    (ofGraphBasedFrame F).ValidSequent φ ψ ↔ F.ValidSequent φ ψ := by
  rw [(ofGraphBasedFrame F).validSequent_iff, F.validSequent_iff_forall_evalFormula_le]; rfl
end PolarityBasedFrame
end LiftingFrames

/-! ### 3. Polarity compositions, $\mathsf{PRel}_{\mathcal{L}}$, and correspondence -/
section PolarityCompositions
variable {U W V Z : Type*}
/-- Heterogeneous polarity composition $M ; N \subseteq U \times V$. -/
def polCompHet (M : SetRel U W) (N : SetRel W V) : SetRel U V :=
  {p | p.1 ∈ roundLower M (roundLower N {p.2})}
@[simp, grind =] theorem mem_polCompHet_iff {M : SetRel U W} {N : SetRel W V} {u : U} {v : V} :
    (u, v) ∈ polCompHet M N ↔ u ∈ roundLower M (roundLower N {v}) := by rfl
@[simp] theorem roundLower_polCompHet_singleton (M : SetRel U W) (N : SetRel W V) (v : V) :
    roundLower (polCompHet M N) {v} = roundLower M (roundLower N {v}) := by ext u; simp
private lemma roundLower_singleton_subset_iff {R S : SetRel U V} :
    (∀ v : V, roundLower R {v} ⊆ roundLower S {v}) ↔ R ⊆ S :=
  ⟨fun h ⟨_, v⟩ hR ↦ mem_roundLower_singleton.mp (h v (mem_roundLower_singleton.mpr hR)),
    fun h _ _ hu ↦ mem_roundLower_singleton.mpr (h (mem_roundLower_singleton.mp hu))⟩
private lemma roundLower_singleton_eq_iff {R S : SetRel U V} :
    (∀ v : V, roundLower R {v} = roundLower S {v}) ↔ R = S :=
  ⟨fun h ↦ subset_antisymm (roundLower_singleton_subset_iff.mp fun v ↦ (h v).subset)
    (roundLower_singleton_subset_iff.mp fun v ↦ (h v).symm.subset), fun h _ ↦ h ▸ rfl⟩
@[simp] theorem polCompHet_liftRelI_liftRelJ (R S : SetRel Z Z) :
    polCompHet (liftRelI R) (liftRelJ S) = liftRelI (compAst R S) := by ext ⟨a, x⟩; simp
@[simp] theorem polCompHet_liftRelJ_liftRelI (R S : SetRel Z Z) :
    polCompHet (liftRelJ R) (liftRelI S) = liftRelJ (compAst R S) := by ext ⟨x, a⟩; simp
/-- Lifting identity $J_{R^c} ; (I_{S^c} ; J_{T^c}) = J_{(R \ast (S \ast T))^c}$. -/
theorem polCompHet_liftRelJ_liftRelI_liftRelJ (R S T : SetRel Z Z) :
    polCompHet (liftRelJ R) (polCompHet (liftRelI S) (liftRelJ T)) =
      liftRelJ (compAst R (compAst S T)) := by simp
/-- Lifting identity $I_{R^c} ; (J_{S^c} ; I_{T^c}) = I_{(R \ast (S \ast T))^c}$. -/
theorem polCompHet_liftRelI_liftRelJ_liftRelI (R S T : SetRel Z Z) :
    polCompHet (liftRelI R) (polCompHet (liftRelJ S) (liftRelI T)) =
      liftRelI (compAst R (compAst S T)) := by simp
end PolarityCompositions

namespace PolarityBasedFrame
section Compositions
variable {A X Z : Type*} (P : PolarityBasedFrame A X)
/-- Homogeneous $I$-mediated composition $R \, ;_I \, S \subseteq A \times X$. -/
def compIAX (R S : SetRel A X) : SetRel A X :=
  {p | p.1 ∈ roundLower R (roundUpper P.relI (roundLower S {p.2}))}
/-- Homogeneous $I$-mediated composition $T \, ;_I \, U \subseteq X \times A$. -/
def compIXA (T U : SetRel X A) : SetRel X A :=
  {p | p.1 ∈ roundLower T (roundLower P.relI (roundLower U {p.2}))}
@[simp, grind =] lemma mem_compIAX_iff {R S : SetRel A X} {a : A} {x : X} :
    (a, x) ∈ P.compIAX R S ↔ a ∈ roundLower R (roundUpper P.relI (roundLower S {x})) := by rfl
@[simp, grind =] lemma mem_compIXA_iff {T U : SetRel X A} {x : X} {a : A} :
    (x, a) ∈ P.compIXA T U ↔ x ∈ roundLower T (roundLower P.relI (roundLower U {a})) := by rfl
@[simp] theorem roundLower_compIAX_singleton (R S : SetRel A X) (x : X) :
    roundLower (P.compIAX R S) {x} = roundLower R (roundUpper P.relI (roundLower S {x})) := by
  ext a; simp
@[simp] theorem roundLower_compIXA_singleton (T U : SetRel X A) (a : A) :
    roundLower (P.compIXA T U) {a} = roundLower T (roundLower P.relI (roundLower U {a})) := by
  ext x; simp
@[simp] theorem ofGraphBasedFrame_compIAX_liftRelI (F : GraphBasedFrame Z) (R S : SetRel Z Z) :
    (ofGraphBasedFrame F).compIAX (liftRelI R) (liftRelI S) = liftRelI (F.compBox R S) := by
  ext ⟨a, x⟩; simp
@[simp] theorem ofGraphBasedFrame_compIXA_liftRelJ (F : GraphBasedFrame Z) (R S : SetRel Z Z) :
    (ofGraphBasedFrame F).compIXA (liftRelJ R) (liftRelJ S) = liftRelJ (F.compDia R S) := by
  ext ⟨x, a⟩; simp
/-- Right unit law $R \, ;_I \, I = R$ for $\Box$-$I$-compatible $R$. -/
theorem compIAX_relI {R : SetRel A X} (hR : IsPolBoxCompatible P.relI R) :
    P.compIAX R P.relI = R := roundLower_singleton_eq_iff.mp fun x ↦ by
  rw [P.roundLower_compIAX_singleton, hR.roundLower_cl01]
/-- Left unit law $I \, ;_I \, R = R$ for $\Box$-$I$-compatible $R$. -/
theorem relI_compIAX {R : SetRel A X} (hR : IsPolBoxCompatible P.relI R) :
    P.compIAX P.relI R = R := roundLower_singleton_eq_iff.mp fun x ↦ by
  rw [P.roundLower_compIAX_singleton, hR.cl10_roundLower_eq]
/-- Right unit law $T \, ;_I \, J = T$ for $\Diamond$-$I$-compatible $T$. -/
theorem compIXA_relJ {T : SetRel X A} (hT : IsPolDiaCompatible P.relI T) :
    P.compIXA T P.relJ = T := P.dual.compIAX_relI (invL.mp hT)
/-- Left unit law $J \, ;_I \, T = T$ for $\Diamond$-$I$-compatible $T$. -/
theorem relJ_compIXA {T : SetRel X A} (hT : IsPolDiaCompatible P.relI T) :
    P.compIXA P.relJ T = T := P.dual.relI_compIAX (invL.mp hT)
/-- Lower-polar formula $(R \, ;_I \, S)^{(0)}[Y] = R^{(0)}[I^{(1)}[S^{(0)}[Y]]]$ on subsets. -/
theorem roundLower_compIAX {R S : SetRel A X} (hR : IsPolBoxCompatible P.relI R)
    (hS : IsPolBoxCompatible P.relI S) (Y : Set X) :
    roundLower (P.compIAX R S) Y = roundLower R (roundUpper P.relI (roundLower S Y)) := by
  have hY : (⋃ y : Y, ({(y : X)} : Set X)) = Y := by ext x; simp
  conv_lhs => rw [← hY, roundLower_iUnion]
  refine (iInter_congr fun (y : Y) ↦ P.roundLower_compIAX_singleton R S y).trans ?_
  rw [← roundLower_iUnion, ← hR.roundLower_cl01, roundLower_iUnion]
  simp_rw [hS.cl10_roundLower_eq, ← roundLower_iUnion, hY]
/-- Lower-polar formula $(T \, ;_I \, U)^{(0)}[B] = T^{(0)}[I^{(0)}[U^{(0)}[B]]]$ on subsets. -/
theorem roundLower_compIXA {T U : SetRel X A} (hT : IsPolDiaCompatible P.relI T)
    (hU : IsPolDiaCompatible P.relI U) (B : Set A) :
    roundLower (P.compIXA T U) B = roundLower T (roundLower P.relI (roundLower U B)) :=
  P.dual.roundLower_compIAX (invL.mp hT) (invL.mp hU) B
/-- Closure of $\Box$-$I$-compatible relations under $;_I$. -/
theorem isPolBoxCompatible_compIAX {R S : SetRel A X} (hR : IsPolBoxCompatible P.relI R)
    (hS : IsPolBoxCompatible P.relI S) : IsPolBoxCompatible P.relI (P.compIAX R S) := by
  refine ⟨fun x ↦ (P.roundLower_compIAX_singleton R S x).symm ▸ (hR.cl10_roundLower_eq _).subset,
    fun a ↦ ?_⟩
  rw [← subset_roundLower_iff_subset_roundUpper, P.roundLower_compIAX hR hS, hS.roundLower_cl01,
    ← P.roundLower_compIAX hR hS, subset_roundLower_iff_subset_roundUpper]
/-- Closure of $\Diamond$-$I$-compatible relations under $;_I$. -/
theorem isPolDiaCompatible_compIXA {T U : SetRel X A} (hT : IsPolDiaCompatible P.relI T)
    (hU : IsPolDiaCompatible P.relI U) : IsPolDiaCompatible P.relI (P.compIXA T U) :=
  invL.mpr (P.dual.isPolBoxCompatible_compIAX (invL.mp hT) (invL.mp hU))
/-- Associativity of $;_I$ on $\Box$-$I$-compatible relations. -/
theorem compIAX_assoc {R S V : SetRel A X} (hR : IsPolBoxCompatible P.relI R)
    (hS : IsPolBoxCompatible P.relI S) (hV : IsPolBoxCompatible P.relI V) :
    P.compIAX R (P.compIAX S V) = P.compIAX (P.compIAX R S) V :=
  roundLower_singleton_eq_iff.mp fun x ↦ by
    rw [P.roundLower_compIAX hR (P.isPolBoxCompatible_compIAX hS hV), P.roundLower_compIAX hS hV,
      P.roundLower_compIAX (P.isPolBoxCompatible_compIAX hR hS) hV, P.roundLower_compIAX hR hS]
/-- Associativity of $;_I$ on $\Diamond$-$I$-compatible relations. -/
theorem compIXA_assoc {T U W : SetRel X A} (hT : IsPolDiaCompatible P.relI T)
    (hU : IsPolDiaCompatible P.relI U) (hW : IsPolDiaCompatible P.relI W) :
    P.compIXA T (P.compIXA U W) = P.compIXA (P.compIXA T U) W :=
  P.dual.compIAX_assoc (invL.mp hT) (invL.mp hU) (invL.mp hW)
end Compositions
end PolarityBasedFrame

/-- Object (`obj`) and attribute (`attr`) domain sorts of $\mathsf{PRel}_{\mathcal{L}}$. -/
inductive PRelSort : Type
  /-- Object sort $A$. -/ | obj : PRelSort
  /-- Attribute sort $X$. -/ | attr : PRelSort
  deriving DecidableEq, Inhabited
/-- Semantic carrier associated with each `PRelSort` on `(A, X)`. -/
abbrev PRelSort.Carrier.{u} (A X : Type u) : PRelSort → Type u | .obj => A | .attr => X
/-- Sort-indexed terms of $\mathsf{PRel}_{\mathcal{L}}$ over $\{I, J, R_\Box, R_{\blacksquare},
R_\Diamond, R_{\Diamondblack}\}$, with `compHet` typing $\rho = \beta ; \delta$ and
$\lambda = \delta ; \beta$. -/
inductive PRelTerm : PRelSort → PRelSort → Type
  /-- Incidence constant $I$. -/ | relI : PRelTerm .obj .attr
  /-- Converse incidence constant $J$. -/ | relJ : PRelTerm .attr .obj
  /-- Box constant $R_\Box$. -/ | relBox : PRelTerm .obj .attr
  /-- Black-box constant $R_{\blacksquare}$. -/ | relBlackBox : PRelTerm .obj .attr
  /-- Diamond constant $R_\Diamond$. -/ | relDia : PRelTerm .attr .obj
  /-- Black-diamond constant $R_{\Diamondblack}$. -/ | relBlackDia : PRelTerm .attr .obj
  /-- Box-sort $I$-mediated composition. -/
  | compIAX : PRelTerm .obj .attr → PRelTerm .obj .attr → PRelTerm .obj .attr
  /-- Diamond-sort $I$-mediated composition. -/
  | compIXA : PRelTerm .attr .obj → PRelTerm .attr .obj → PRelTerm .attr .obj
  /-- Sort-indexed heterogeneous composition. -/
  | compHet {s₁ s₂ s₃ : PRelSort} : PRelTerm s₁ s₂ → PRelTerm s₂ s₃ → PRelTerm s₁ s₃
  deriving DecidableEq
/-- Interpretation $\gamma^{\mathbb{P}}$ of a $\mathsf{PRel}_{\mathcal{L}}$-term. -/
@[expose, simp] def PRelTerm.eval.{u} {A X : Type u} (P : PolarityBasedFrame A X) :
    {s₁ s₂ : PRelSort} → PRelTerm s₁ s₂ → SetRel (s₁.Carrier A X) (s₂.Carrier A X)
  | _, _, .relI => P.relI | _, _, .relJ => P.relJ
  | _, _, .relBox => P.relBox | _, _, .relBlackBox => P.relBlackBox
  | _, _, .relDia => P.relDia | _, _, .relBlackDia => P.relBlackDia
  | _, _, .compIAX β₁ β₂ => P.compIAX (β₁.eval P) (β₂.eval P)
  | _, _, .compIXA δ₁ δ₂ => P.compIXA (δ₁.eval P) (δ₂.eval P)
  | _, _, .compHet γ₁ γ₂ => polCompHet (γ₁.eval P) (γ₂.eval P)
/-- Satisfaction $\mathbb{P} \models \gamma_1 \subseteq \gamma_2$ of a sorted inequality. -/
def PolarityBasedFrame.ModelsPRelLe.{u} {A X : Type u} (P : PolarityBasedFrame A X)
    {s₁ s₂ : PRelSort} (γ₁ γ₂ : PRelTerm s₁ s₂) : Prop := γ₁.eval P ⊆ γ₂.eval P
@[simp, grind =] theorem PolarityBasedFrame.modelsPRelLe_iff.{u} {A X : Type u}
    (P : PolarityBasedFrame A X) {s₁ s₂ : PRelSort} (γ₁ γ₂ : PRelTerm s₁ s₂) :
    P.ModelsPRelLe γ₁ γ₂ ↔ γ₁.eval P ⊆ γ₂.eval P := by rfl
/-- Polarity relational term $R_\varphi \in \mathsf{T}_{X \times A}$ for a `DiaWord`. -/
@[expose, simp] def prelOfDiaWord : DiaWord → PRelTerm .attr .obj
  | .var => .relJ | .dia .var => .relDia | .blackDia .var => .relBlackDia
  | .dia (.dia w) => .compIXA .relDia (prelOfDiaWord (.dia w))
  | .dia (.blackDia w) => .compIXA .relDia (prelOfDiaWord (.blackDia w))
  | .blackDia (.dia w) => .compIXA .relBlackDia (prelOfDiaWord (.dia w))
  | .blackDia (.blackDia w) => .compIXA .relBlackDia (prelOfDiaWord (.blackDia w))
/-- Polarity relational term $R_\psi \in \mathsf{T}_{A \times X}$ for a `BoxWord`. -/
@[expose, simp] def prelOfBoxWord : BoxWord → PRelTerm .obj .attr
  | .var => .relI | .box .var => .relBox | .blackBox .var => .relBlackBox
  | .box (.box w) => .compIAX .relBox (prelOfBoxWord (.box w))
  | .box (.blackBox w) => .compIAX .relBox (prelOfBoxWord (.blackBox w))
  | .blackBox (.box w) => .compIAX .relBlackBox (prelOfBoxWord (.box w))
  | .blackBox (.blackBox w) => .compIAX .relBlackBox (prelOfBoxWord (.blackBox w))
/-- Fuel-bounded structural recursion computing `prelOfChi`. -/
@[expose] def prelOfChiFuel : ℕ → StarModalWord → PRelTerm .attr .obj
  | 0, _ | _ + 1, .var | _ + 1, .box _ | _ + 1, .blackBox _ => .relJ
  | n + 1, w@(.dia _) | n + 1, w@(.blackDia _) =>
      if w.afterLeadDiaWord = .var then prelOfDiaWord w.leadDiaWord
      else .compHet (prelOfDiaWord w.leadDiaWord) (.compHet
        (prelOfBoxWord w.afterLeadDiaWord.leadBoxWord)
        (prelOfChiFuel n w.afterLeadDiaWord.afterLeadBoxWord))
/-- Fuel-bounded structural recursion computing `prelOfZeta`. -/
@[expose] def prelOfZetaFuel : ℕ → StarModalWord → PRelTerm .obj .attr
  | 0, _ | _ + 1, .var | _ + 1, .dia _ | _ + 1, .blackDia _ => .relI
  | n + 1, w@(.box _) | n + 1, w@(.blackBox _) =>
      if w.afterLeadBoxWord = .var then prelOfBoxWord w.leadBoxWord
      else .compHet (prelOfBoxWord w.leadBoxWord) (.compHet
        (prelOfDiaWord w.afterLeadBoxWord.leadDiaWord)
        (prelOfZetaFuel n w.afterLeadBoxWord.afterLeadDiaWord))
/-- Polarity relational term $R_\chi \in \mathsf{T}_{X \times A}$ for a $\Diamond$-headed word. -/
@[expose] def prelOfChi (w : StarModalWord) : PRelTerm .attr .obj := prelOfChiFuel w.length w
/-- Polarity relational term $R_\zeta \in \mathsf{T}_{A \times X}$ for a $\Box$-headed word. -/
@[expose] def prelOfZeta (w : StarModalWord) : PRelTerm .obj .attr := prelOfZetaFuel w.length w

section PrelWordEval
variable {Z : Type*} (F : GraphBasedFrame Z)
@[simp] theorem eval_prelOfDiaWord_ofGraphBasedFrame (φ : DiaWord) :
    (prelOfDiaWord φ).eval (.ofGraphBasedFrame F) = liftRelJ ((grelOfDiaWord φ).eval F) := by
  induction φ with | var => simp | dia w ih | blackDia w ih => cases w <;> simp_all
@[simp] theorem eval_prelOfBoxWord_ofGraphBasedFrame (ψ : BoxWord) :
    (prelOfBoxWord ψ).eval (.ofGraphBasedFrame F) = liftRelI ((grelOfBoxWord ψ).eval F) := by
  induction ψ with | var => simp | box w ih | blackBox w ih => cases w <;> simp_all
private lemma eval_prelOfChiFuel_ofGraph : ∀ (n : ℕ) (w : StarModalWord),
    (prelOfChiFuel n w).eval (.ofGraphBasedFrame F) = liftRelJ ((grelOfChiFuel n w).eval F)
  | 0, _ | _ + 1, .var | _ + 1, .box _ | _ + 1, .blackBox _ => rfl
  | n + 1, .dia _ | n + 1, .blackDia _ => by
      dsimp only [prelOfChiFuel, grelOfChiFuel]; split_ifs
      exacts [eval_prelOfDiaWord_ofGraphBasedFrame F _, by simp [eval_prelOfChiFuel_ofGraph n]]
private lemma eval_prelOfZetaFuel_ofGraph : ∀ (n : ℕ) (w : StarModalWord),
    (prelOfZetaFuel n w).eval (.ofGraphBasedFrame F) = liftRelI ((grelOfZetaFuel n w).eval F)
  | 0, _ | _ + 1, .var | _ + 1, .dia _ | _ + 1, .blackDia _ => rfl
  | n + 1, .box _ | n + 1, .blackBox _ => by
      dsimp only [prelOfZetaFuel, grelOfZetaFuel]; split_ifs
      exacts [eval_prelOfBoxWord_ofGraphBasedFrame F _, by simp [eval_prelOfZetaFuel_ofGraph n]]
@[simp] theorem eval_prelOfChi_ofGraphBasedFrame (w : StarModalWord) :
    (prelOfChi w).eval (.ofGraphBasedFrame F) = liftRelJ ((grelOfChi w).eval F) :=
  eval_prelOfChiFuel_ofGraph F w.length w
@[simp] theorem eval_prelOfZeta_ofGraphBasedFrame (w : StarModalWord) :
    (prelOfZeta w).eval (.ofGraphBasedFrame F) = liftRelI ((grelOfZeta w).eval F) :=
  eval_prelOfZetaFuel_ofGraph F w.length w
end PrelWordEval

section PolarityCorrespondence
universe u
variable {A X : Type u} (P : PolarityBasedFrame A X)
private def BoxWord.toDualDia : BoxWord → DiaWord
  | .var => .var | .box w => .dia w.toDualDia | .blackBox w => .blackDia w.toDualDia
private def PolarityBasedFrame.dualConcept (c : P.ConceptLattice) : P.dual.ConceptLattice :=
  ⟨c.intent, c.extent, c.lowerPolar_intent, c.upperPolar_extent⟩
private lemma eval_prelOfBoxWord_eq_dual (ψ : BoxWord) :
    (prelOfBoxWord ψ).eval P = (prelOfDiaWord ψ.toDualDia).eval P.dual := by
  induction ψ with
  | var => rfl | box w ih | blackBox w ih => cases w <;> simp_all [BoxWord.toDualDia] <;> rfl
private lemma eval_prelOfDiaWord_dia (φ : DiaWord) :
    (prelOfDiaWord (.dia φ)).eval P = P.compIXA P.relDia ((prelOfDiaWord φ).eval P) := by
  cases φ <;> first | exact (P.compIXA_relJ P.isPolDiaCompatible_relDia).symm | rfl
private lemma eval_prelOfDiaWord_blackDia (φ : DiaWord) : (prelOfDiaWord (.blackDia φ)).eval P =
    P.compIXA P.relBlackDia ((prelOfDiaWord φ).eval P) := by
  cases φ <;> first | exact (P.compIXA_relJ P.isPolDiaCompatible_relBlackDia).symm | rfl
private lemma isPolDiaCompatible_eval_prelOfDiaWord (φ : DiaWord) :
    IsPolDiaCompatible P.relI ((prelOfDiaWord φ).eval P) := by
  induction φ with
  | var => exact P.isPolDiaCompatible_relJ
  | dia w ih => exact eval_prelOfDiaWord_dia P w ▸
      P.isPolDiaCompatible_compIXA P.isPolDiaCompatible_relDia ih
  | blackDia w ih => exact eval_prelOfDiaWord_blackDia P w ▸
      P.isPolDiaCompatible_compIXA P.isPolDiaCompatible_relBlackDia ih
private lemma isPolBoxCompatible_eval_prelOfBoxWord (ψ : BoxWord) :
    IsPolBoxCompatible P.relI ((prelOfBoxWord ψ).eval P) := by
  rw [eval_prelOfBoxWord_eq_dual]; exact isPolDiaCompatible_eval_prelOfDiaWord P.dual ψ.toDualDia
private lemma eval_prelOfDiaWord_comp (φ₁ φ₂ : DiaWord) : (prelOfDiaWord (φ₁.comp φ₂)).eval P =
    P.compIXA ((prelOfDiaWord φ₁).eval P) ((prelOfDiaWord φ₂).eval P) := by
  have hc := isPolDiaCompatible_eval_prelOfDiaWord P
  induction φ₁ with
  | var => exact (P.relJ_compIXA (hc φ₂)).symm
  | dia w ih =>
      change (prelOfDiaWord (.dia (w.comp φ₂))).eval P = _
      rw [eval_prelOfDiaWord_dia, ih, eval_prelOfDiaWord_dia,
        P.compIXA_assoc P.isPolDiaCompatible_relDia (hc w) (hc φ₂)]
  | blackDia w ih =>
      change (prelOfDiaWord (.blackDia (w.comp φ₂))).eval P = _
      rw [eval_prelOfDiaWord_blackDia, ih, eval_prelOfDiaWord_blackDia,
        P.compIXA_assoc P.isPolDiaCompatible_relBlackDia (hc w) (hc φ₂)]
private lemma eval_prelOfBoxWord_comp (ψ₁ ψ₂ : BoxWord) : (prelOfBoxWord (ψ₁.comp ψ₂)).eval P =
    P.compIAX ((prelOfBoxWord ψ₁).eval P) ((prelOfBoxWord ψ₂).eval P) := by
  have hcomp : (ψ₁.comp ψ₂).toDualDia = ψ₁.toDualDia.comp ψ₂.toDualDia := by
    induction ψ₁ <;> simp_all [BoxWord.toDualDia]
  rw [eval_prelOfBoxWord_eq_dual, hcomp, eval_prelOfDiaWord_comp,
    ← eval_prelOfBoxWord_eq_dual, ← eval_prelOfBoxWord_eq_dual]; rfl
private lemma evalStarWord_diaWord_intent (φ : DiaWord) (c : P.ConceptLattice) :
    (P.evalStarWord φ.toStar c).intent = roundLower ((prelOfDiaWord φ).eval P) c.extent := by
  have hc := isPolDiaCompatible_eval_prelOfDiaWord P
  induction φ with
  | var => exact c.upperPolar_extent.symm
  | dia φ' ih =>
      change roundLower P.relDia (P.evalStarWord φ'.toStar c).extent = _
      rw [← (P.evalStarWord φ'.toStar c).lowerPolar_intent, ih, eval_prelOfDiaWord_dia,
        P.roundLower_compIXA P.isPolDiaCompatible_relDia (hc φ')]; rfl
  | blackDia φ' ih =>
      change roundLower P.relBlackDia (P.evalStarWord φ'.toStar c).extent = _
      rw [← (P.evalStarWord φ'.toStar c).lowerPolar_intent, ih, eval_prelOfDiaWord_blackDia,
        P.roundLower_compIXA P.isPolDiaCompatible_relBlackDia (hc φ')]; rfl
private lemma evalStarWord_boxWord_extent (ψ : BoxWord) (c : P.ConceptLattice) :
    (P.evalStarWord ψ.toStar c).extent = roundLower ((prelOfBoxWord ψ).eval P) c.intent := by
  have hd : P.dualConcept (P.evalStarWord ψ.toStar c) =
      P.dual.evalStarWord ψ.toDualDia.toStar (P.dualConcept c) := by
    induction ψ with
    | var => rfl
    | box _ ih => exact (Concept.ext rfl).trans (congrArg P.dual.diaConcept ih)
    | blackBox _ ih => exact (Concept.ext rfl).trans (congrArg P.dual.blackDiaConcept ih)
  rw [eval_prelOfBoxWord_eq_dual]
  exact (congrArg Concept.intent hd).trans (evalStarWord_diaWord_intent P.dual _ _)
private lemma evalStarWord_chiFuel_intent (a : A) :
    ∀ (n : ℕ) (w : StarModalWord), w.length ≤ n → (∀ u, w ≠ .box u ∧ w ≠ .blackBox u) →
      (P.evalStarWord w (Concept.ofObject (fun a x ↦ (a, x) ∈ P.relI) a)).intent =
        roundLower ((prelOfChiFuel n w).eval P) {a}
  | 0, w, hn, _ => by cases w <;> simp at hn; rfl
  | n + 1, w, hn, hbox => by
      by_cases hvar : w = .var
      · subst hvar; rfl
      · have hfuel : prelOfChiFuel (n + 1) w = if w.afterLeadDiaWord = .var then
            prelOfDiaWord w.leadDiaWord else .compHet (prelOfDiaWord w.leadDiaWord) (.compHet
              (prelOfBoxWord w.afterLeadDiaWord.leadBoxWord)
              (prelOfChiFuel n w.afterLeadDiaWord.afterLeadBoxWord)) := by
          cases w with
          | var => exact absurd rfl hvar | box u => exact absurd rfl (hbox u).1
          | blackBox u => exact absurd rfl (hbox u).2 | dia _ | blackDia _ => rfl
        rw [hfuel]; split_ifs with h_end
        · nth_rw 1 [show w = w.leadDiaWord.toStar by
            simpa [h_end] using w.leadDiaWord_comp_afterLeadDiaWord.symm]
          rw [evalStarWord_diaWord_intent]
          exact (isPolDiaCompatible_eval_prelOfDiaWord P w.leadDiaWord).roundLower_cl10 {a}
        · conv_lhs => rw [← w.leadDiaWord_comp_afterLeadDiaWord,
            ← w.afterLeadDiaWord.leadBoxWord_comp_afterLeadBoxWord]
          rw [P.evalStarWord_comp, P.evalStarWord_comp, evalStarWord_diaWord_intent,
            evalStarWord_boxWord_extent, evalStarWord_chiFuel_intent a n _
              (w.afterLeadDiaWord.afterLeadBoxWord_length_le.trans (Nat.le_of_lt_succ
                ((w.afterLeadDiaWord_length_lt hvar hbox).trans_le hn)))
              w.afterLeadDiaWord.afterLeadBoxWord_not_box]
          simp [roundLower_polCompHet_singleton]
private lemma evalStarWord_zetaFuel_extent (x : X) :
    ∀ (n : ℕ) (w : StarModalWord), w.length ≤ n → (∀ u, w ≠ .dia u ∧ w ≠ .blackDia u) →
      (P.evalStarWord w (Concept.ofAttribute (fun a x ↦ (a, x) ∈ P.relI) x)).extent =
        roundLower ((prelOfZetaFuel n w).eval P) {x}
  | 0, w, hn, _ => by cases w <;> simp at hn; rfl
  | n + 1, w, hn, hdia => by
      by_cases hvar : w = .var
      · subst hvar; rfl
      · have hfuel : prelOfZetaFuel (n + 1) w = if w.afterLeadBoxWord = .var then
            prelOfBoxWord w.leadBoxWord else .compHet (prelOfBoxWord w.leadBoxWord) (.compHet
              (prelOfDiaWord w.afterLeadBoxWord.leadDiaWord)
              (prelOfZetaFuel n w.afterLeadBoxWord.afterLeadDiaWord)) := by
          cases w with
          | var => exact absurd rfl hvar | dia u => exact absurd rfl (hdia u).1
          | blackDia u => exact absurd rfl (hdia u).2 | box _ | blackBox _ => rfl
        rw [hfuel]; split_ifs with h_end
        · nth_rw 1 [show w = w.leadBoxWord.toStar by
            simpa [h_end] using w.leadBoxWord_comp_afterLeadBoxWord.symm]
          rw [evalStarWord_boxWord_extent]
          exact (isPolBoxCompatible_eval_prelOfBoxWord P w.leadBoxWord).roundLower_cl01 {x}
        · conv_lhs => rw [← w.leadBoxWord_comp_afterLeadBoxWord,
            ← w.afterLeadBoxWord.leadDiaWord_comp_afterLeadDiaWord]
          rw [P.evalStarWord_comp, P.evalStarWord_comp, evalStarWord_boxWord_extent,
            evalStarWord_diaWord_intent, evalStarWord_zetaFuel_extent x n _
              (w.afterLeadBoxWord.afterLeadDiaWord_length_le.trans (Nat.le_of_lt_succ
                ((w.afterLeadBoxWord_length_lt hvar hdia).trans_le hn)))
              w.afterLeadBoxWord.afterLeadDiaWord_not_dia]
          simp [roundLower_polCompHet_singleton]
end PolarityCorrespondence

section CorrespondenceAndLifting
universe u v
variable {A X : Type u} {Q : Type v} (P : PolarityBasedFrame A X) (p : Q)
/-- Polarity frame correspondence for a type (a) inductive MRP using `albaLhsDia`. -/
theorem InductiveMRPTypeA.validSequent_polarityBasedFrame_iff_albaLhsDia (m : InductiveMRPTypeA) :
    P.ValidSequent (m.antecedent.toNDModalFormula p) (m.consequent.toNDModalFormula p) ↔
      P.ModelsPRelLe (prelOfChi m.albaRhs) (prelOfDiaWord m.albaLhsDia) := by
  rw [P.validSequent_toNDModalFormula_iff]; simp only [PolarityBasedFrame.evalStarWord_def]
  rw [m.forall_evalOp_le_iff P.gc_blackDiaConcept_boxConcept P.gc_diaConcept_blackBoxConcept
    P.isSupDense_range_ofObject, forall_mem_range, P.modelsPRelLe_iff,
    ← roundLower_singleton_subset_iff]
  refine forall_congr' fun a ↦ ?_
  change P.evalStarWord m.albaLhs _ ≤ P.evalStarWord m.albaRhs _ ↔ _
  rw [← Concept.intent_subset_intent_iff, evalStarWord_chiFuel_intent P a m.albaRhs.length
    m.albaRhs le_rfl m.albaRhs_not_box, m.albaLhs_def, evalStarWord_diaWord_intent]
  exact (isPolDiaCompatible_eval_prelOfDiaWord P m.albaLhsDia).roundLower_cl10 {a} ▸ .rfl
/-- Explicit polarity frame correspondence for a type (a) inductive MRP. -/
theorem InductiveMRPTypeA.validSequent_polarityBasedFrame_iff (m : InductiveMRPTypeA) :
    P.ValidSequent (m.antecedent.toNDModalFormula p) (m.consequent.toNDModalFormula p) ↔
      P.ModelsPRelLe (prelOfChi m.albaRhs)
        (.compIXA (prelOfDiaWord m.ψ.leftAdj) (prelOfDiaWord m.φ.toDiaWord)) := by
  rw [m.validSequent_polarityBasedFrame_iff_albaLhsDia P p, P.modelsPRelLe_iff,
    P.modelsPRelLe_iff, m.albaLhsDia_def, eval_prelOfDiaWord_comp]; rfl
/-- Polarity frame correspondence for a type (b) inductive MRP using `albaRhsBox`. -/
theorem InductiveMRPTypeB.validSequent_polarityBasedFrame_iff_albaRhsBox (m : InductiveMRPTypeB) :
    P.ValidSequent (m.antecedent.toNDModalFormula p) (m.consequent.toNDModalFormula p) ↔
      P.ModelsPRelLe (prelOfZeta m.albaLhs) (prelOfBoxWord m.albaRhsBox) := by
  rw [P.validSequent_toNDModalFormula_iff]; simp only [PolarityBasedFrame.evalStarWord_def]
  rw [m.forall_evalOp_le_iff P.gc_blackDiaConcept_boxConcept P.gc_diaConcept_blackBoxConcept
    P.isInfDense_range_ofAttribute, forall_mem_range, P.modelsPRelLe_iff,
    ← roundLower_singleton_subset_iff]
  refine forall_congr' fun x ↦ ?_
  change P.evalStarWord m.albaLhs _ ≤ P.evalStarWord m.albaRhs _ ↔ _
  rw [← Concept.extent_subset_extent_iff, evalStarWord_zetaFuel_extent P x m.albaLhs.length
    m.albaLhs le_rfl m.albaLhs_not_dia, m.albaRhs_def, evalStarWord_boxWord_extent]
  exact (isPolBoxCompatible_eval_prelOfBoxWord P m.albaRhsBox).roundLower_cl01 {x} ▸ .rfl
/-- Explicit polarity frame correspondence for a type (b) inductive MRP. -/
theorem InductiveMRPTypeB.validSequent_polarityBasedFrame_iff (m : InductiveMRPTypeB) :
    P.ValidSequent (m.antecedent.toNDModalFormula p) (m.consequent.toNDModalFormula p) ↔
      P.ModelsPRelLe (prelOfZeta m.albaLhs)
        (.compIAX (prelOfBoxWord m.φ.rightAdj) (prelOfBoxWord m.ψ.toBoxWord)) := by
  rw [m.validSequent_polarityBasedFrame_iff_albaRhsBox P p, P.modelsPRelLe_iff,
    P.modelsPRelLe_iff, m.albaRhsBox_def, eval_prelOfBoxWord_comp]; rfl

/-! ### 4. $I$-lifting, $J$-lifting, Theorem 2, worked examples, and comparison row -/
/-- $\beta_1 \subseteq \beta_2$ is the *$I$-lifting* of $\xi_1 \subseteq \xi_2$. -/
def IsILifting (β₁ β₂ : PRelTerm .obj .attr) (ξ₁ ξ₂ : GRelTerm) : Prop :=
  ∀ ⦃Z : Type u⦄ (F : GraphBasedFrame Z), β₁.eval (.ofGraphBasedFrame F) = liftRelI (ξ₂.eval F) ∧
    β₂.eval (.ofGraphBasedFrame F) = liftRelI (ξ₁.eval F)
/-- $\delta_1 \subseteq \delta_2$ is the *$J$-lifting* of $\xi_1 \subseteq \xi_2$. -/
def IsJLifting (δ₁ δ₂ : PRelTerm .attr .obj) (ξ₁ ξ₂ : GRelTerm) : Prop :=
  ∀ ⦃Z : Type u⦄ (F : GraphBasedFrame Z), δ₁.eval (.ofGraphBasedFrame F) = liftRelJ (ξ₂.eval F) ∧
    δ₂.eval (.ofGraphBasedFrame F) = liftRelJ (ξ₁.eval F)
lemma isILifting_def (β₁ β₂ : PRelTerm .obj .attr) (ξ₁ ξ₂ : GRelTerm) :
    IsILifting.{u} β₁ β₂ ξ₁ ξ₂ = ∀ ⦃Z : Type u⦄ (F : GraphBasedFrame Z),
      β₁.eval (.ofGraphBasedFrame F) = liftRelI (ξ₂.eval F) ∧
        β₂.eval (.ofGraphBasedFrame F) = liftRelI (ξ₁.eval F) := by rfl
lemma isJLifting_def (δ₁ δ₂ : PRelTerm .attr .obj) (ξ₁ ξ₂ : GRelTerm) :
    IsJLifting.{u} δ₁ δ₂ ξ₁ ξ₂ = ∀ ⦃Z : Type u⦄ (F : GraphBasedFrame Z),
      δ₁.eval (.ofGraphBasedFrame F) = liftRelJ (ξ₂.eval F) ∧
        δ₂.eval (.ofGraphBasedFrame F) = liftRelJ (ξ₁.eval F) := by rfl
@[simp, grind =] theorem isILifting_iff {β₁ β₂ : PRelTerm .obj .attr} {ξ₁ ξ₂ : GRelTerm} :
    IsILifting.{u} β₁ β₂ ξ₁ ξ₂ ↔ ∀ ⦃Z : Type u⦄ (F : GraphBasedFrame Z),
      β₁.eval (.ofGraphBasedFrame F) = liftRelI (ξ₂.eval F) ∧
        β₂.eval (.ofGraphBasedFrame F) = liftRelI (ξ₁.eval F) := by rfl
@[simp, grind =] theorem isJLifting_iff {δ₁ δ₂ : PRelTerm .attr .obj} {ξ₁ ξ₂ : GRelTerm} :
    IsJLifting.{u} δ₁ δ₂ ξ₁ ξ₂ ↔ ∀ ⦃Z : Type u⦄ (F : GraphBasedFrame Z),
      δ₁.eval (.ofGraphBasedFrame F) = liftRelJ (ξ₂.eval F) ∧
        δ₂.eval (.ofGraphBasedFrame F) = liftRelJ (ξ₁.eval F) := by rfl
/-- Order-reversing equivalence on $\mathbb{P}_{\mathbb{F}}$ along an $I$-lifting. -/
theorem IsILifting.modelsPRelLe_ofGraphBasedFrame_iff {β₁ β₂ : PRelTerm .obj .attr}
    {ξ₁ ξ₂ : GRelTerm} (h : IsILifting.{u} β₁ β₂ ξ₁ ξ₂) {Z : Type u} (F : GraphBasedFrame Z) :
    (PolarityBasedFrame.ofGraphBasedFrame F).ModelsPRelLe β₁ β₂ ↔ F.ModelsGRelLe ξ₁ ξ₂ := by
  obtain ⟨h₁, h₂⟩ := h F; rw [PolarityBasedFrame.modelsPRelLe_iff, h₁, h₂,
    liftRelI_subset_liftRelI_iff, F.modelsGRelLe_iff]
/-- Order-reversing equivalence on $\mathbb{P}_{\mathbb{F}}$ along a $J$-lifting. -/
theorem IsJLifting.modelsPRelLe_ofGraphBasedFrame_iff {δ₁ δ₂ : PRelTerm .attr .obj}
    {ξ₁ ξ₂ : GRelTerm} (h : IsJLifting.{u} δ₁ δ₂ ξ₁ ξ₂) {Z : Type u} (F : GraphBasedFrame Z) :
    (PolarityBasedFrame.ofGraphBasedFrame F).ModelsPRelLe δ₁ δ₂ ↔ F.ModelsGRelLe ξ₁ ξ₂ := by
  obtain ⟨h₁, h₂⟩ := h F; rw [PolarityBasedFrame.modelsPRelLe_iff, h₁, h₂,
    liftRelJ_subset_liftRelJ_iff, F.modelsGRelLe_iff]
/-- Polarity correspondent of a type (a) inductive MRP $J$-lifts its graph correspondent. -/
theorem InductiveMRPTypeA.isJLifting (m : InductiveMRPTypeA) :
    IsJLifting.{u} (prelOfChi m.albaRhs)
      (.compIXA (prelOfDiaWord m.ψ.leftAdj) (prelOfDiaWord m.φ.toDiaWord))
      (.compDia (grelOfDiaWord m.ψ.leftAdj) (grelOfDiaWord m.φ.toDiaWord))
      (grelOfChi m.albaRhs) := fun _ F ↦ ⟨eval_prelOfChi_ofGraphBasedFrame F m.albaRhs, by simp⟩
/-- Unit-reduced $J$-lifting property for a type (a) inductive MRP. -/
theorem InductiveMRPTypeA.isJLifting_albaLhsDia (m : InductiveMRPTypeA) :
    IsJLifting.{u} (prelOfChi m.albaRhs) (prelOfDiaWord m.albaLhsDia)
      (grelOfDiaWord m.albaLhsDia) (grelOfChi m.albaRhs) := fun _ F ↦
  ⟨eval_prelOfChi_ofGraphBasedFrame F m.albaRhs, eval_prelOfDiaWord_ofGraphBasedFrame F _⟩
/-- Polarity correspondent of a type (b) inductive MRP $I$-lifts its graph correspondent. -/
theorem InductiveMRPTypeB.isILifting (m : InductiveMRPTypeB) :
    IsILifting.{u} (prelOfZeta m.albaLhs)
      (.compIAX (prelOfBoxWord m.φ.rightAdj) (prelOfBoxWord m.ψ.toBoxWord))
      (.compBox (grelOfBoxWord m.φ.rightAdj) (grelOfBoxWord m.ψ.toBoxWord))
      (grelOfZeta m.albaLhs) := fun _ F ↦ ⟨eval_prelOfZeta_ofGraphBasedFrame F m.albaLhs, by simp⟩
/-- Unit-reduced $I$-lifting property for a type (b) inductive MRP. -/
theorem InductiveMRPTypeB.isILifting_albaRhsBox (m : InductiveMRPTypeB) :
    IsILifting.{u} (prelOfZeta m.albaLhs) (prelOfBoxWord m.albaRhsBox)
      (grelOfBoxWord m.albaRhsBox) (grelOfZeta m.albaLhs) := fun _ F ↦
  ⟨eval_prelOfZeta_ofGraphBasedFrame F m.albaLhs, eval_prelOfBoxWord_ofGraphBasedFrame F _⟩
/-- $R_\Box \subseteq I$ is the $I$-lifting of $E \subseteq R_\Box$. -/
theorem isILifting_relBox_relI : IsILifting.{u} .relBox .relI .e .relBox := fun _ _ ↦ by simp
/-- Polarity correspondence $\mathbb{P} \models \Box p \vdash p \iff R_\Box \subseteq I$. -/
theorem validSequent_box_le_var_polarity_iff :
    P.ValidSequent (.box (.var p)) (.var p) ↔ P.ModelsPRelLe .relBox .relI :=
  InductiveMRPTypeB.mk .var (.box .var) .var .var (by simp)
    |>.validSequent_polarityBasedFrame_iff_albaRhsBox P p
/-- $I$-lifting property for transitivity of $R_\Box$. -/
theorem isILifting_relBox_compIAX_relBox :
    IsILifting.{u} .relBox (.compIAX .relBox .relBox) (.compBox .relBox .relBox) .relBox :=
  fun _ _ ↦ by simp
/-- Polarity correspondence for $\Box p \vdash \Box\Box p$ via $R_\Box \, ;_I \, R_\Box$. -/
theorem validSequent_box_le_box_box_polarity_iff :
    P.ValidSequent (.box (.var p)) (.box (.box (.var p))) ↔
      P.ModelsPRelLe .relBox (.compIAX .relBox .relBox) :=
  InductiveMRPTypeB.mk .var (.box .var) (.box (.box .var)) .var (by simp)
    |>.validSequent_polarityBasedFrame_iff_albaRhsBox P p
/-- First-order unravelling of $R_\Box \subseteq R_\Box \, ;_I \, R_\Box$ on a polarity frame. -/
theorem PolarityBasedFrame.modelsPRelLe_relBox_compIAX_iff :
    P.ModelsPRelLe .relBox (.compIAX .relBox .relBox) ↔ ∀ (a : A) (x : X), (a, x) ∈ P.relBox →
      ∀ y : X, (∀ b : A, (b, x) ∈ P.relBox → (b, y) ∈ P.relI) → (a, y) ∈ P.relBox := by
  rw [PolarityBasedFrame.modelsPRelLe_iff]; change P.relBox ⊆ P.compIAX P.relBox P.relBox ↔ _
  simp only [Set.subset_def, Prod.forall, PolarityBasedFrame.mem_compIAX_iff, mem_roundLower_iff,
    mem_roundUpper_iff, mem_singleton_iff, forall_eq]
end CorrespondenceAndLifting

/-- Literal comparison-table polarity formula for $\Box p \vdash \Box\Box p$ using outer $I$. -/
def IsPolBoxTransLiteral {A X : Type*} (P : PolarityBasedFrame A X) : Prop :=
  ∀ (a : A) (x : X), (a, x) ∈ P.relI →
    ∀ y : X, (∀ b : A, (b, x) ∈ P.relBox → (b, y) ∈ P.relI) → (a, y) ∈ P.relI
@[simp, grind =] theorem isPolBoxTransLiteral_iff {A X : Type*} {P : PolarityBasedFrame A X} :
    IsPolBoxTransLiteral P ↔ ∀ (a : A) (x : X), (a, x) ∈ P.relI →
      ∀ y : X, (∀ b : A, (b, x) ∈ P.relBox → (b, y) ∈ P.relI) → (a, y) ∈ P.relI := by rfl
/-- Finite witness on `Fin 2` separating $\Box p \vdash \Box\Box p$ from `IsPolBoxTransLiteral`. -/
theorem not_isPolBoxTransLiteral_ofGraphBasedFrame_univ_fin2 :
    let P := PolarityBasedFrame.ofGraphBasedFrame
      (GraphBasedFrame.ofKripke (Set.univ : SetRel (Fin 2) (Fin 2)))
    P.ValidSequent (.box (.var ())) (.box (.box (.var ()))) ∧
      P.ModelsPRelLe .relBox (.compIAX .relBox .relBox) ∧ ¬ IsPolBoxTransLiteral P := by
  intro P; have hrel : P.ModelsPRelLe .relBox (.compIAX .relBox .relBox) := by
    rw [P.modelsPRelLe_relBox_compIAX_iff]; intro a x hax; simp [P] at hax
  refine ⟨(validSequent_box_le_box_box_polarity_iff P ()).mpr hrel, hrel, fun hlit ↦ ?_⟩
  have h := hlit 0 1 (by simp [P]) 0 (by simp [P]); simp [P] at h
/-- Lifted `PolarityBasedFrame` on `Fin 2` witnessing $\beta ; \delta \ne \delta ; \beta$. -/
theorem polCompHet_relBox_relDia_ne_on_fin2 :
    let P := PolarityBasedFrame.ofGraphBasedFrame
      (GraphBasedFrame.ofKripkeLFrame ⟨(Set.univ : SetRel (Fin 2) (Fin 2)), ∅⟩)
    polCompHet P.relBox P.relDia ≠ polCompHet P.relDia P.relBox := by
  intro P h; have hmem : ((0 : Fin 2), (0 : Fin 2)) ∈ polCompHet P.relBox P.relDia := by simp [P]
  rw [h] at hmem
  exact (by simp [P] : ((0 : Fin 2), (0 : Fin 2)) ∉ polCompHet P.relDia P.relBox) hmem
end Papers.arxiv_2403_14026
