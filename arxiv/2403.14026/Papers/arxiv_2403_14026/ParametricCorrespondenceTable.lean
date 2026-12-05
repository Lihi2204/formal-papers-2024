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

public import Papers.arxiv_2403_14026.HyperConstructivistSpaces
public import Papers.arxiv_2403_14026.InductiveCorrespondents
public import Papers.arxiv_2403_14026.PolarityLifting

/-!
# Parametric Correspondence Table and Composite Kripke-to-Polarity Lifting

Sections 6.4 (line 2516, combined Theorem 2), 7 (`MRP_graph.tex`, lines 2596–2675, Table 3
`\label{table 3}` / `\label{fig:MPS:Famous}`), and 8 (`\label{sec:conclusions}`, Figure 2
`\label{fig:CampingTent}`) of Willem Conradie, Krishna Manoorkar, Alessandra Palmigiano, and
Mattia Panettiere, *"Modal reduction principles: a parametric shift to graphs"*
(`arXiv:2403.14026v1`), formalized under standard Lean axioms.

## Main declarations
- `IsInductiveMRP.exists_correspondent_lifting`: combined Theorem 2.
- `PolarityBasedFrame.ofKripkeLFrame`, `PolarityBasedFrame.ofKripke`, `IsKripkeILifting`,
  `IsKripkeJLifting`, `IsShifting.isKripkeILifting`, `IsShifting.isKripkeJLifting`: composite
  Kripke-to-polarity lifting (§6.4 line 2516 & §8 Figure 2 `\label{fig:CampingTent}`).
- `KripkeElementaryClass`, `GraphElementaryClass`, `PolarityElementaryClass`: elementary frame
  classes $\mathbf{K}(s \le t)$, $\mathbf{G}(s \le t)$, $\mathbf{P}(s \le t)$ and pullbacks (§7).
- `reflDiaMRP`–`denseBoxMRP` and `table3_reflDia_typeA`–`table3_denseBox_typeB`: all 13 Sahlqvist
  analytic inductive MRPs, all 26 rows of Table 3, and unimodal Kripke characterizations.

## Source correspondence
- `MRP_graph.tex`, §6.4 (Theorem 2 `\label{prop: sahlqvist lifting to polarities}`) & §8
  (`\label{sec:conclusions}`, Figure 2 `\label{fig:CampingTent}`): Section 1 declarations.
- `MRP_graph.tex`, §7 (lines 2596–2674, Table 3 `\label{table 3}`): Sections 2–4 declarations.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2403_14026
open Set

/-! ### 1. Combined Theorem 2 and composite Kripke-to-polarity lifting -/

/-- For every inductive MRP $s(p) \le t(p)$, either its polarity-based correspondent of sort
$\mathsf{T}_{X \times A}$ is the $J$-lifting of its graph-based correspondent, or its
polarity-based correspondent of sort $\mathsf{T}_{A \times X}$ is the $I$-lifting of its
graph-based correspondent. -/
theorem IsInductiveMRP.exists_correspondent_lifting.{u, v} {Q : Type*}
    {s t : UnaryModalWord} (h : IsInductiveMRP s t) (p : Q) :
    (∃ (δ₁ δ₂ : PRelTerm .attr .obj) (ξ₁ ξ₂ : GRelTerm),
      (∀ ⦃A X : Type v⦄ (P : PolarityBasedFrame A X),
        P.ValidSequent (s.toNDModalFormula p) (t.toNDModalFormula p) ↔ P.ModelsPRelLe δ₁ δ₂) ∧
      (∀ ⦃Z : Type u⦄ (F : GraphBasedFrame Z),
        F.ValidSequent (s.toNDModalFormula p) (t.toNDModalFormula p) ↔ F.ModelsGRelLe ξ₁ ξ₂) ∧
      IsJLifting.{u} δ₁ δ₂ ξ₁ ξ₂) ∨
    (∃ (β₁ β₂ : PRelTerm .obj .attr) (ξ₁ ξ₂ : GRelTerm),
      (∀ ⦃A X : Type v⦄ (P : PolarityBasedFrame A X),
        P.ValidSequent (s.toNDModalFormula p) (t.toNDModalFormula p) ↔ P.ModelsPRelLe β₁ β₂) ∧
      (∀ ⦃Z : Type u⦄ (F : GraphBasedFrame Z),
        F.ValidSequent (s.toNDModalFormula p) (t.toNDModalFormula p) ↔ F.ModelsGRelLe ξ₁ ξ₂) ∧
      IsILifting.{u} β₁ β₂ ξ₁ ξ₂) := by
  rcases (isInductiveMRP_iff s t).mp h with ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
  · refine Or.inl ⟨_, _, m.grelLhsExplicit, m.grelRhs, fun _ _ P ↦
      m.validSequent_polarityBasedFrame_iff P p, fun _ F ↦
      m.validSequent_iff_modelsGRelLe_explicit F p, ?_⟩
    rw [m.grelLhsExplicit_def, m.grelRhs_def]; exact m.isJLifting
  · refine Or.inr ⟨_, _, m.grelLhsExplicit, m.grelRhs, fun _ _ P ↦
      m.validSequent_polarityBasedFrame_iff P p, fun _ F ↦
      m.validSequent_iff_modelsGRelLe_explicit F p, ?_⟩
    rw [m.grelLhsExplicit_def, m.grelRhs_def]; exact m.isILifting

namespace PolarityBasedFrame
/-- Composite lifting $\mathbb{P}_{\mathbb{F}_{\mathbb{X}}}$ of a Kripke $\mathcal{L}$-frame. -/
@[expose] def ofKripkeLFrame {W : Type*} (X : KripkeLFrame W) : PolarityBasedFrame W W :=
  .ofGraphBasedFrame (.ofKripkeLFrame X)
/-- Composite lifting $\mathbb{P}_{\mathbb{F}_{(S, R)}}$ of a unimodal Kripke frame $(S, R)$. -/
@[expose] def ofKripke {S : Type*} (R : SetRel S S) : PolarityBasedFrame S S :=
  .ofGraphBasedFrame (.ofKripke R)
lemma ofKripke_eq_ofKripkeLFrame_ofSingle {S : Type*} (R : SetRel S S) :
    ofKripke R = ofKripkeLFrame (.ofSingle R) := rfl
/-- Sequent validity preservation across $\mathbb{P}_{\mathbb{F}_{\mathbb{X}}}$. -/
theorem validSequent_ofKripkeLFrame_iff {W Q : Type*} (X : KripkeLFrame W)
    (φ ψ : NDModalFormula Q) : (ofKripkeLFrame X).ValidSequent φ ψ ↔ X.ValidSequent φ ψ :=
  (validSequent_ofGraphBasedFrame_iff (.ofKripkeLFrame X) φ ψ).trans
    (GraphBasedFrame.validSequent_ofKripkeLFrame_iff X φ ψ)
/-- Sequent validity equivalence for `ofKripke R` and `KripkeLFrame.ofSingle R`. -/
theorem validSequent_ofKripke_iff {S Q : Type*} (R : SetRel S S) (φ ψ : NDModalFormula Q) :
    (ofKripke R).ValidSequent φ ψ ↔ (KripkeLFrame.ofSingle R).ValidSequent φ ψ :=
  validSequent_ofKripkeLFrame_iff (.ofSingle R) φ ψ
private lemma evalLE_toNDModalFormula_eq {A X Q : Type*} (P : PolarityBasedFrame A X)
    (V : Q → P.ConceptLattice) (w : UnaryModalWord) (p : Q) :
    (w.toNDModalFormula p).evalLE V = P.evalStarWord w.toStar (V p) := by
  induction w <;> simp_all [PolarityBasedFrame.evalStarWord_def, NormalLatticeExpansion.boxOp,
    NormalLatticeExpansion.diaOp]
/-- Characterization of unary modal sequent validity on a polarity frame via `evalStarWord`. -/
theorem validSequent_toNDModalFormula_iff_forall {A X Q : Type*} (P : PolarityBasedFrame A X)
    (s t : UnaryModalWord) (p : Q) :
    P.ValidSequent (s.toNDModalFormula p) (t.toNDModalFormula p) ↔
      ∀ c : P.ConceptLattice, P.evalStarWord s.toStar c ≤ P.evalStarWord t.toStar c := by
  rw [P.validSequent_iff]
  exact ⟨fun h c ↦ by simpa only [evalLE_toNDModalFormula_eq] using h fun _ ↦ c,
    fun h V ↦ by simpa only [evalLE_toNDModalFormula_eq] using h (V p)⟩
end PolarityBasedFrame

section KripkeToPolarityLifting
universe u
/-- Kripke-to-polarity *$I$-lifting* of $\xi_1 \subseteq \xi_2$. -/
def IsKripkeILifting (β₁ β₂ : PRelTerm .obj .attr) (ξ₁ ξ₂ : KRelTerm) : Prop :=
  ∀ ⦃W : Type u⦄ (X : KripkeLFrame W), β₁.eval (.ofKripkeLFrame X) = liftRelI (ξ₂.eval X) ∧
    β₂.eval (.ofKripkeLFrame X) = liftRelI (ξ₁.eval X)
/-- Kripke-to-polarity *$J$-lifting* of $\xi_1 \subseteq \xi_2$. -/
def IsKripkeJLifting (δ₁ δ₂ : PRelTerm .attr .obj) (ξ₁ ξ₂ : KRelTerm) : Prop :=
  ∀ ⦃W : Type u⦄ (X : KripkeLFrame W), δ₁.eval (.ofKripkeLFrame X) = liftRelJ (ξ₂.eval X) ∧
    δ₂.eval (.ofKripkeLFrame X) = liftRelJ (ξ₁.eval X)
lemma isKripkeILifting_def (β₁ β₂ : PRelTerm .obj .attr) (ξ₁ ξ₂ : KRelTerm) :
    IsKripkeILifting.{u} β₁ β₂ ξ₁ ξ₂ = ∀ ⦃W : Type u⦄ (X : KripkeLFrame W),
      β₁.eval (.ofKripkeLFrame X) = liftRelI (ξ₂.eval X) ∧
        β₂.eval (.ofKripkeLFrame X) = liftRelI (ξ₁.eval X) := by rfl
lemma isKripkeJLifting_def (δ₁ δ₂ : PRelTerm .attr .obj) (ξ₁ ξ₂ : KRelTerm) :
    IsKripkeJLifting.{u} δ₁ δ₂ ξ₁ ξ₂ = ∀ ⦃W : Type u⦄ (X : KripkeLFrame W),
      δ₁.eval (.ofKripkeLFrame X) = liftRelJ (ξ₂.eval X) ∧
        δ₂.eval (.ofKripkeLFrame X) = liftRelJ (ξ₁.eval X) := by rfl
@[simp, grind =] theorem isKripkeILifting_iff {β₁ β₂ : PRelTerm .obj .attr}
    {ξ₁ ξ₂ : KRelTerm} : IsKripkeILifting.{u} β₁ β₂ ξ₁ ξ₂ ↔ ∀ ⦃W : Type u⦄ (X : KripkeLFrame W),
      β₁.eval (.ofKripkeLFrame X) = liftRelI (ξ₂.eval X) ∧
        β₂.eval (.ofKripkeLFrame X) = liftRelI (ξ₁.eval X) := by rfl
@[simp, grind =] theorem isKripkeJLifting_iff {δ₁ δ₂ : PRelTerm .attr .obj}
    {ξ₁ ξ₂ : KRelTerm} : IsKripkeJLifting.{u} δ₁ δ₂ ξ₁ ξ₂ ↔ ∀ ⦃W : Type u⦄ (X : KripkeLFrame W),
      δ₁.eval (.ofKripkeLFrame X) = liftRelJ (ξ₂.eval X) ∧
        δ₂.eval (.ofKripkeLFrame X) = liftRelJ (ξ₁.eval X) := by rfl
/-- Satisfaction preservation across Kripke-to-polarity $I$-lifting. -/
theorem IsKripkeILifting.modelsPRelLe_ofKripkeLFrame_iff {β₁ β₂ : PRelTerm .obj .attr}
    {ξ₁ ξ₂ : KRelTerm} (h : IsKripkeILifting.{u} β₁ β₂ ξ₁ ξ₂) {W : Type u} (X : KripkeLFrame W) :
    (PolarityBasedFrame.ofKripkeLFrame X).ModelsPRelLe β₁ β₂ ↔ X.ModelsKRelLe ξ₁ ξ₂ := by
  obtain ⟨h₁, h₂⟩ := isKripkeILifting_iff.mp h X; rw [PolarityBasedFrame.modelsPRelLe_iff, h₁, h₂,
    liftRelI_subset_liftRelI_iff, X.modelsKRelLe_iff]
/-- Satisfaction preservation across Kripke-to-polarity $J$-lifting. -/
theorem IsKripkeJLifting.modelsPRelLe_ofKripkeLFrame_iff {δ₁ δ₂ : PRelTerm .attr .obj}
    {ξ₁ ξ₂ : KRelTerm} (h : IsKripkeJLifting.{u} δ₁ δ₂ ξ₁ ξ₂) {W : Type u} (X : KripkeLFrame W) :
    (PolarityBasedFrame.ofKripkeLFrame X).ModelsPRelLe δ₁ δ₂ ↔ X.ModelsKRelLe ξ₁ ξ₂ := by
  obtain ⟨h₁, h₂⟩ := isKripkeJLifting_iff.mp h X; rw [PolarityBasedFrame.modelsPRelLe_iff, h₁, h₂,
    liftRelJ_subset_liftRelJ_iff, X.modelsKRelLe_iff]
/-- Composing shifting with graph-to-polarity $I$-lifting gives Kripke-to-polarity $I$-lifting. -/
theorem IsShifting.isKripkeILifting {β₁ β₂ : PRelTerm .obj .attr} {γ₁ γ₂ : GRelTerm}
    {ξ₁ ξ₂ : KRelTerm} (hS : IsShifting.{u} γ₁ γ₂ ξ₁ ξ₂) (hL : IsILifting.{u} β₁ β₂ γ₁ γ₂) :
    IsKripkeILifting.{u} β₁ β₂ ξ₁ ξ₂ := fun _ X ↦
  let ⟨hs₁, hs₂⟩ := isShifting_iff.mp hS X; let ⟨hl₁, hl₂⟩ := isILifting_iff.mp hL _
  ⟨hl₁.trans (congrArg liftRelI hs₂.symm), hl₂.trans (congrArg liftRelI hs₁.symm)⟩
/-- Composing shifting with graph-to-polarity $J$-lifting gives Kripke-to-polarity $J$-lifting. -/
theorem IsShifting.isKripkeJLifting {δ₁ δ₂ : PRelTerm .attr .obj} {γ₁ γ₂ : GRelTerm}
    {ξ₁ ξ₂ : KRelTerm} (hS : IsShifting.{u} γ₁ γ₂ ξ₁ ξ₂) (hL : IsJLifting.{u} δ₁ δ₂ γ₁ γ₂) :
    IsKripkeJLifting.{u} δ₁ δ₂ ξ₁ ξ₂ := fun _ X ↦
  let ⟨hs₁, hs₂⟩ := isShifting_iff.mp hS X; let ⟨hl₁, hl₂⟩ := isJLifting_iff.mp hL _
  ⟨hl₁.trans (congrArg liftRelJ hs₂.symm), hl₂.trans (congrArg liftRelJ hs₁.symm)⟩
/-- Explicit Kripke-to-polarity $J$-lifting for any type (a) inductive MRP. -/
theorem InductiveMRPTypeA.isKripkeJLifting (m : InductiveMRPTypeA) :
    IsKripkeJLifting.{u} (prelOfChi m.albaRhs)
      (.compIXA (prelOfDiaWord m.ψ.leftAdj) (prelOfDiaWord m.φ.toDiaWord))
      m.krelLhsExplicit m.krelRhs :=
  m.isShifting_correspondent_explicit.isKripkeJLifting
    (by rw [m.grelLhsExplicit_def, m.grelRhs_def]; exact m.isJLifting)
/-- Compact Kripke-to-polarity $J$-lifting for any type (a) inductive MRP. -/
theorem InductiveMRPTypeA.isKripkeJLifting_albaLhsDia (m : InductiveMRPTypeA) :
    IsKripkeJLifting.{u} (prelOfChi m.albaRhs) (prelOfDiaWord m.albaLhsDia) m.krelLhs m.krelRhs :=
  m.isShifting_correspondent.isKripkeJLifting
    (by rw [m.grelLhs_def, m.grelRhs_def]; exact m.isJLifting_albaLhsDia)
/-- Explicit Kripke-to-polarity $I$-lifting for any type (b) inductive MRP. -/
theorem InductiveMRPTypeB.isKripkeILifting (m : InductiveMRPTypeB) :
    IsKripkeILifting.{u} (prelOfZeta m.albaLhs)
      (.compIAX (prelOfBoxWord m.φ.rightAdj) (prelOfBoxWord m.ψ.toBoxWord))
      m.krelLhsExplicit m.krelRhs :=
  m.isShifting_correspondent_explicit.isKripkeILifting
    (by rw [m.grelLhsExplicit_def, m.grelRhs_def]; exact m.isILifting)
/-- Compact Kripke-to-polarity $I$-lifting for any type (b) inductive MRP. -/
theorem InductiveMRPTypeB.isKripkeILifting_albaRhsBox (m : InductiveMRPTypeB) :
    IsKripkeILifting.{u} (prelOfZeta m.albaLhs) (prelOfBoxWord m.albaRhsBox)
      m.krelLhs m.krelRhs :=
  m.isShifting_correspondent.isKripkeILifting
    (by rw [m.grelLhs_def, m.grelRhs_def]; exact m.isILifting_albaRhsBox)
end KripkeToPolarityLifting

/-! ### 2. Elementary frame classes and pullback identities -/

/-- Elementary class $\mathbf{K}(s(p) \le t(p))$ of Kripke $\mathcal{L}$-frames on `W`. -/
def KripkeElementaryClass (W : Type*) (s t : UnaryModalWord) : Set (KripkeLFrame W) :=
  {X | ∀ c : Set W, X.evalStarWord s.toStar c ⊆ X.evalStarWord t.toStar c}
/-- Elementary class $\mathbf{G}(s(p) \le t(p))$ of graph-based $\mathcal{L}$-frames on `Z`. -/
def GraphElementaryClass (Z : Type*) (s t : UnaryModalWord) : Set (GraphBasedFrame Z) :=
  {F | ∀ c : F.ConceptLattice, F.evalStarWord s.toStar c ≤ F.evalStarWord t.toStar c}
/-- Elementary class $\mathbf{P}(s(p) \le t(p))$ of polarity $\mathcal{L}$-frames on `(A, X)`. -/
def PolarityElementaryClass (A X : Type*) (s t : UnaryModalWord) : Set (PolarityBasedFrame A X) :=
  {P | ∀ c : P.ConceptLattice, P.evalStarWord s.toStar c ≤ P.evalStarWord t.toStar c}
lemma kripkeElementaryClass_def (W : Type*) (s t : UnaryModalWord) : KripkeElementaryClass W s t =
    {X | ∀ c : Set W, X.evalStarWord s.toStar c ⊆ X.evalStarWord t.toStar c} := by rfl
lemma graphElementaryClass_def (Z : Type*) (s t : UnaryModalWord) : GraphElementaryClass Z s t =
    {F | ∀ c : F.ConceptLattice, F.evalStarWord s.toStar c ≤ F.evalStarWord t.toStar c} := by rfl
lemma polarityElementaryClass_def (A X : Type*) (s t : UnaryModalWord) :
    PolarityElementaryClass A X s t =
      {P | ∀ c : P.ConceptLattice, P.evalStarWord s.toStar c ≤ P.evalStarWord t.toStar c} :=
  by rfl

section ElementaryClassBasic
variable {W Z Q A X : Type*} {s t : UnaryModalWord}
@[simp, grind =] theorem mem_kripkeElementaryClass_iff {K : KripkeLFrame W} :
    K ∈ KripkeElementaryClass W s t ↔
      ∀ c : Set W, K.evalStarWord s.toStar c ⊆ K.evalStarWord t.toStar c := by rfl
@[simp, grind =] theorem mem_graphElementaryClass_iff {F : GraphBasedFrame Z} :
    F ∈ GraphElementaryClass Z s t ↔
      ∀ c : F.ConceptLattice, F.evalStarWord s.toStar c ≤ F.evalStarWord t.toStar c := by rfl
@[simp, grind =] theorem mem_polarityElementaryClass_iff {P : PolarityBasedFrame A X} :
    P ∈ PolarityElementaryClass A X s t ↔
      ∀ c : P.ConceptLattice, P.evalStarWord s.toStar c ≤ P.evalStarWord t.toStar c := by rfl
/-- Membership in $\mathbf{K}(s(p) \le t(p))$ is equivalent to sequent validity. -/
theorem mem_kripkeElementaryClass_iff_validSequent {K : KripkeLFrame W} (p : Q) :
    K ∈ KripkeElementaryClass W s t ↔
      K.ValidSequent (s.toNDModalFormula p) (t.toNDModalFormula p) :=
  (K.validSequent_toNDModalFormula_iff s t p).symm
/-- Membership in $\mathbf{G}(s(p) \le t(p))$ is equivalent to sequent validity. -/
theorem mem_graphElementaryClass_iff_validSequent {F : GraphBasedFrame Z} (p : Q) :
    F ∈ GraphElementaryClass Z s t ↔
      F.ValidSequent (s.toNDModalFormula p) (t.toNDModalFormula p) :=
  (F.validSequent_toNDModalFormula_iff s t p).symm
/-- Membership in $\mathbf{P}(s(p) \le t(p))$ is equivalent to sequent validity. -/
theorem mem_polarityElementaryClass_iff_validSequent {P : PolarityBasedFrame A X} (p : Q) :
    P ∈ PolarityElementaryClass A X s t ↔
      P.ValidSequent (s.toNDModalFormula p) (t.toNDModalFormula p) :=
  (P.validSequent_toNDModalFormula_iff_forall s t p).symm
end ElementaryClassBasic

/-- Pullback identity $\mathbb{F}_{(\cdot)}^{-1}(\mathbf{G}(s \le t)) = \mathbf{K}(s \le t)$. -/
theorem preimage_ofKripkeLFrame_graphElementaryClass (W : Type*) (s t : UnaryModalWord) :
    GraphBasedFrame.ofKripkeLFrame ⁻¹' GraphElementaryClass W s t = KripkeElementaryClass W s t :=
  Set.ext fun _ ↦ by rw [mem_preimage, mem_graphElementaryClass_iff_validSequent (),
    mem_kripkeElementaryClass_iff_validSequent (),
    GraphBasedFrame.validSequent_ofKripkeLFrame_iff]
/-- Pullback identity $\mathbb{P}_{(\cdot)}^{-1}(\mathbf{P}(s \le t)) = \mathbf{G}(s \le t)$. -/
theorem preimage_ofGraphBasedFrame_polarityElementaryClass (Z : Type*) (s t : UnaryModalWord) :
    PolarityBasedFrame.ofGraphBasedFrame ⁻¹' PolarityElementaryClass Z Z s t =
      GraphElementaryClass Z s t :=
  Set.ext fun _ ↦ by rw [mem_preimage, mem_polarityElementaryClass_iff_validSequent (),
    mem_graphElementaryClass_iff_validSequent (),
    PolarityBasedFrame.validSequent_ofGraphBasedFrame_iff]
/-- Composite pullback $\mathbb{P}_{\mathbb{F}_{(\cdot)}}^{-1}(\mathbf{P}) = \mathbf{K}$. -/
theorem preimage_ofKripkeLFrame_polarityElementaryClass (W : Type*) (s t : UnaryModalWord) :
    PolarityBasedFrame.ofKripkeLFrame ⁻¹' PolarityElementaryClass W W s t =
      KripkeElementaryClass W s t := by
  change (PolarityBasedFrame.ofGraphBasedFrame ∘ GraphBasedFrame.ofKripkeLFrame) ⁻¹' _ = _
  rw [preimage_comp, preimage_ofGraphBasedFrame_polarityElementaryClass,
    preimage_ofKripkeLFrame_graphElementaryClass]
/-- First-order characterization of $\mathbf{K}(s \le t)$ for a type (a) inductive MRP. -/
theorem InductiveMRPTypeA.kripkeElementaryClass_eq (W : Type*) (m : InductiveMRPTypeA) :
    KripkeElementaryClass W m.antecedent m.consequent =
      {X | X.ModelsKRelLe m.krelLhs m.krelRhs} :=
  Set.ext fun _ ↦ (mem_kripkeElementaryClass_iff_validSequent ()).trans
    (m.validSequent_iff_modelsKRelLe _ ())
/-- First-order characterization of $\mathbf{K}(s \le t)$ for a type (b) inductive MRP. -/
theorem InductiveMRPTypeB.kripkeElementaryClass_eq (W : Type*) (m : InductiveMRPTypeB) :
    KripkeElementaryClass W m.antecedent m.consequent =
      {X | X.ModelsKRelLe m.krelLhs m.krelRhs} :=
  Set.ext fun _ ↦ (mem_kripkeElementaryClass_iff_validSequent ()).trans
    (m.validSequent_iff_modelsKRelLe _ ())
/-- First-order characterization of $\mathbf{G}(s \le t)$ for a type (a) inductive MRP. -/
theorem InductiveMRPTypeA.graphElementaryClass_eq (Z : Type*) (m : InductiveMRPTypeA) :
    GraphElementaryClass Z m.antecedent m.consequent = {F | F.ModelsGRelLe m.grelLhs m.grelRhs} :=
  Set.ext fun _ ↦ (mem_graphElementaryClass_iff_validSequent ()).trans
    (m.validSequent_iff_modelsGRelLe _ ())
/-- First-order characterization of $\mathbf{G}(s \le t)$ for a type (b) inductive MRP. -/
theorem InductiveMRPTypeB.graphElementaryClass_eq (Z : Type*) (m : InductiveMRPTypeB) :
    GraphElementaryClass Z m.antecedent m.consequent = {F | F.ModelsGRelLe m.grelLhs m.grelRhs} :=
  Set.ext fun _ ↦ (mem_graphElementaryClass_iff_validSequent ()).trans
    (m.validSequent_iff_modelsGRelLe _ ())
/-- First-order characterization of $\mathbf{P}(s \le t)$ for a type (a) inductive MRP. -/
theorem InductiveMRPTypeA.polarityElementaryClass_eq.{u} (A X : Type u) (m : InductiveMRPTypeA) :
    PolarityElementaryClass A X m.antecedent m.consequent =
      {P | P.ModelsPRelLe (prelOfChi m.albaRhs) (prelOfDiaWord m.albaLhsDia)} :=
  Set.ext fun _ ↦ (mem_polarityElementaryClass_iff_validSequent ()).trans
    (m.validSequent_polarityBasedFrame_iff_albaLhsDia _ ())
/-- First-order characterization of $\mathbf{P}(s \le t)$ for a type (b) inductive MRP. -/
theorem InductiveMRPTypeB.polarityElementaryClass_eq.{u} (A X : Type u) (m : InductiveMRPTypeB) :
    PolarityElementaryClass A X m.antecedent m.consequent =
      {P | P.ModelsPRelLe (prelOfZeta m.albaLhs) (prelOfBoxWord m.albaRhsBox)} :=
  Set.ext fun _ ↦ (mem_polarityElementaryClass_iff_validSequent ()).trans
    (m.validSequent_polarityBasedFrame_iff_albaRhsBox _ ())

namespace AnalyticInductiveMRP
/-- Type (a) and type (b) characterizations of $\mathbf{K}(m)$ for an analytic inductive MRP. -/
theorem kripkeElementaryClass_eq (W : Type*) (m : AnalyticInductiveMRP) :
    KripkeElementaryClass W m.antecedent m.consequent =
        {X | X.ModelsKRelLe m.toTypeA.krelLhs m.toTypeA.krelRhs} ∧
      KripkeElementaryClass W m.antecedent m.consequent =
        {X | X.ModelsKRelLe m.toTypeB.krelLhs m.toTypeB.krelRhs} :=
  ⟨m.toTypeA.kripkeElementaryClass_eq W, m.toTypeB.kripkeElementaryClass_eq W⟩
/-- Type (a) and type (b) characterizations of $\mathbf{G}(m)$ for an analytic inductive MRP. -/
theorem graphElementaryClass_eq (Z : Type*) (m : AnalyticInductiveMRP) :
    GraphElementaryClass Z m.antecedent m.consequent =
        {F | F.ModelsGRelLe m.toTypeA.grelLhs m.toTypeA.grelRhs} ∧
      GraphElementaryClass Z m.antecedent m.consequent =
        {F | F.ModelsGRelLe m.toTypeB.grelLhs m.toTypeB.grelRhs} :=
  ⟨m.toTypeA.graphElementaryClass_eq Z, m.toTypeB.graphElementaryClass_eq Z⟩
/-- Type (a) and type (b) characterizations of $\mathbf{P}(m)$ for an analytic inductive MRP. -/
theorem polarityElementaryClass_eq.{u} (A X : Type u) (m : AnalyticInductiveMRP) :
    PolarityElementaryClass A X m.antecedent m.consequent =
        {P | P.ModelsPRelLe (prelOfChi m.toTypeA.albaRhs) (prelOfDiaWord m.toTypeA.albaLhsDia)} ∧
      PolarityElementaryClass A X m.antecedent m.consequent =
        {P | P.ModelsPRelLe (prelOfZeta m.toTypeB.albaLhs)
          (prelOfBoxWord m.toTypeB.albaRhsBox)} :=
  ⟨m.toTypeA.polarityElementaryClass_eq A X, m.toTypeB.polarityElementaryClass_eq A X⟩
/-- Six-tuple of syntactic type (a) correspondents across Kripke, graph, and polarity frames. -/
@[expose] def typeACorrespondents (m : AnalyticInductiveMRP) :
    KRelTerm × KRelTerm × GRelTerm × GRelTerm × PRelTerm .attr .obj × PRelTerm .attr .obj :=
  (krelOfDiaWord m.toTypeA.albaLhsDia, krelOfChi m.toTypeA.albaRhs,
    grelOfDiaWord m.toTypeA.albaLhsDia, grelOfChi m.toTypeA.albaRhs,
    prelOfChi m.toTypeA.albaRhs, prelOfDiaWord m.toTypeA.albaLhsDia)
/-- Six-tuple of syntactic type (b) correspondents across Kripke, graph, and polarity frames. -/
@[expose] def typeBCorrespondents (m : AnalyticInductiveMRP) :
    KRelTerm × KRelTerm × GRelTerm × GRelTerm × PRelTerm .obj .attr × PRelTerm .obj .attr :=
  (krelOfBoxWord m.toTypeB.albaRhsBox, krelOfZeta m.toTypeB.albaLhs,
    grelOfBoxWord m.toTypeB.albaRhsBox, grelOfZeta m.toTypeB.albaLhs,
    prelOfZeta m.toTypeB.albaLhs, prelOfBoxWord m.toTypeB.albaRhsBox)
/-- Reusable type (a) correspondence, $D$-shifting, and $J$-lifting bundle. -/
theorem typeA_row_spec.{u, v} {W Z Q : Type*} {A X : Type v} (m : AnalyticInductiveMRP)
    (K : KripkeLFrame W) (F : GraphBasedFrame Z) (P : PolarityBasedFrame A X) (p : Q)
    {s t : UnaryModalWord} {ξ₁ ξ₂ : KRelTerm} {γ₁ γ₂ : GRelTerm} {δ₁ δ₂ : PRelTerm .attr .obj}
    (hs : m.antecedent = s := by rfl) (ht : m.consequent = t := by rfl)
    (hc : m.typeACorrespondents = (ξ₁, ξ₂, γ₁, γ₂, δ₁, δ₂) := by rfl) :
    IsAnalyticInductiveMRP s t ∧ m.typeACorrespondents = (ξ₁, ξ₂, γ₁, γ₂, δ₁, δ₂) ∧
      (K.ValidSequent (s.toNDModalFormula p) (t.toNDModalFormula p) ↔ K.ModelsKRelLe ξ₁ ξ₂) ∧
      (F.ValidSequent (s.toNDModalFormula p) (t.toNDModalFormula p) ↔ F.ModelsGRelLe γ₁ γ₂) ∧
      (P.ValidSequent (s.toNDModalFormula p) (t.toNDModalFormula p) ↔ P.ModelsPRelLe δ₁ δ₂) ∧
      IsShifting.{u} γ₁ γ₂ ξ₁ ξ₂ ∧ IsJLifting.{u} δ₁ δ₂ γ₁ γ₂ := by
  subst hs ht; rcases hc with ⟨⟩
  have hkL := m.toTypeA.krelLhs_def; have hkR := m.toTypeA.krelRhs_def
  have hgL := m.toTypeA.grelLhs_def; have hgR := m.toTypeA.grelRhs_def
  exact ⟨(isAnalyticInductiveMRP_iff _ _).mpr ⟨m, rfl, rfl⟩, rfl,
    hkL ▸ hkR ▸ m.toTypeA.validSequent_iff_modelsKRelLe K p,
    hgL ▸ hgR ▸ m.toTypeA.validSequent_iff_modelsGRelLe F p,
    m.toTypeA.validSequent_polarityBasedFrame_iff_albaLhsDia P p,
    hkL ▸ hkR ▸ hgL ▸ hgR ▸ m.toTypeA.isShifting_correspondent, m.toTypeA.isJLifting_albaLhsDia⟩
/-- Reusable type (b) correspondence, $E$-shifting, and $I$-lifting bundle. -/
theorem typeB_row_spec.{u, v} {W Z Q : Type*} {A X : Type v} (m : AnalyticInductiveMRP)
    (K : KripkeLFrame W) (F : GraphBasedFrame Z) (P : PolarityBasedFrame A X) (p : Q)
    {s t : UnaryModalWord} {ξ₁ ξ₂ : KRelTerm} {γ₁ γ₂ : GRelTerm} {β₁ β₂ : PRelTerm .obj .attr}
    (hs : m.antecedent = s := by rfl) (ht : m.consequent = t := by rfl)
    (hc : m.typeBCorrespondents = (ξ₁, ξ₂, γ₁, γ₂, β₁, β₂) := by rfl) :
    IsAnalyticInductiveMRP s t ∧ m.typeBCorrespondents = (ξ₁, ξ₂, γ₁, γ₂, β₁, β₂) ∧
      (K.ValidSequent (s.toNDModalFormula p) (t.toNDModalFormula p) ↔ K.ModelsKRelLe ξ₁ ξ₂) ∧
      (F.ValidSequent (s.toNDModalFormula p) (t.toNDModalFormula p) ↔ F.ModelsGRelLe γ₁ γ₂) ∧
      (P.ValidSequent (s.toNDModalFormula p) (t.toNDModalFormula p) ↔ P.ModelsPRelLe β₁ β₂) ∧
      IsShifting.{u} γ₁ γ₂ ξ₁ ξ₂ ∧ IsILifting.{u} β₁ β₂ γ₁ γ₂ := by
  subst hs ht; rcases hc with ⟨⟩
  have hkL := m.toTypeB.krelLhs_def; have hkR := m.toTypeB.krelRhs_def
  have hgL := m.toTypeB.grelLhs_def; have hgR := m.toTypeB.grelRhs_def
  exact ⟨(isAnalyticInductiveMRP_iff _ _).mpr ⟨m, rfl, rfl⟩, rfl,
    hkL ▸ hkR ▸ m.toTypeB.validSequent_iff_modelsKRelLe K p,
    hgL ▸ hgR ▸ m.toTypeB.validSequent_iff_modelsGRelLe F p,
    m.toTypeB.validSequent_polarityBasedFrame_iff_albaRhsBox P p,
    hkL ▸ hkR ▸ hgL ▸ hgR ▸ m.toTypeB.isShifting_correspondent, m.toTypeB.isILifting_albaRhsBox⟩
end AnalyticInductiveMRP

/-! ### 3. Table 3: all 13 Sahlqvist MRPs and all 26 relational correspondence rows -/

/-- Analytic inductive MRP $p \le \Diamond p$ (diamond reflexivity). -/
@[expose] def reflDiaMRP : AnalyticInductiveMRP := ⟨.var, .var, .var, .dia .var⟩
/-- Analytic inductive MRP $\Box p \le p$ (box reflexivity). -/
@[expose] def reflBoxMRP : AnalyticInductiveMRP := ⟨.var, .box .var, .var, .var⟩
/-- Analytic inductive MRP $\Diamond\Diamond p \le \Diamond p$ (diamond transitivity). -/
@[expose] def transDiaMRP : AnalyticInductiveMRP := ⟨.dia (.dia .var), .var, .var, .dia .var⟩
/-- Analytic inductive MRP $\Box p \le \Box\Box p$ (box transitivity). -/
@[expose] def transBoxMRP : AnalyticInductiveMRP := ⟨.var, .box .var, .box (.box .var), .var⟩
/-- Analytic inductive MRP $p \le \Box\Diamond p$ (unit symmetry). -/
@[expose] def symmDiaMRP : AnalyticInductiveMRP := ⟨.var, .var, .box .var, .dia .var⟩
/-- Analytic inductive MRP $\Diamond\Box p \le p$ (counit symmetry). -/
@[expose] def symmBoxMRP : AnalyticInductiveMRP := ⟨.dia .var, .box .var, .var, .var⟩
/-- Analytic inductive MRP $\Box p \le \Diamond p$ (seriality). -/
@[expose] def serialityMRP : AnalyticInductiveMRP := ⟨.var, .box .var, .var, .dia .var⟩
/-- Analytic inductive MRP $\Diamond p \le \Box p$ (partial functionality). -/
@[expose] def partFuncMRP : AnalyticInductiveMRP := ⟨.dia .var, .var, .box .var, .var⟩
/-- Analytic inductive MRP $\Diamond p \le \Box\Diamond p$ (diamond Euclideanness). -/
@[expose] def euclidDiaMRP : AnalyticInductiveMRP := ⟨.dia .var, .var, .box .var, .dia .var⟩
/-- Analytic inductive MRP $\Diamond\Box p \le \Box p$ (box Euclideanness). -/
@[expose] def euclidBoxMRP : AnalyticInductiveMRP := ⟨.dia .var, .box .var, .box .var, .var⟩
/-- Analytic inductive MRP $\Diamond\Box p \le \Box\Diamond p$ (confluence). -/
@[expose] def confluenceMRP : AnalyticInductiveMRP := ⟨.dia .var, .box .var, .box .var, .dia .var⟩
/-- Analytic inductive MRP $\Diamond p \le \Diamond\Diamond p$ (diamond denseness). -/
@[expose] def denseDiaMRP : AnalyticInductiveMRP := ⟨.dia .var, .var, .var, .dia (.dia .var)⟩
/-- Analytic inductive MRP $\Box\Box p \le \Box p$ (box denseness). -/
@[expose] def denseBoxMRP : AnalyticInductiveMRP := ⟨.var, .box (.box .var), .box .var, .var⟩

section Table3Rows
open NDModalFormula
local infixr:70 " ∘ₖ " => KRelTerm.comp
local infixr:70 " ;◇ " => GRelTerm.compDia
local infixr:70 " ;□ " => GRelTerm.compBox
local infixr:70 " ;J " => PRelTerm.compIXA
local infixr:70 " ;I " => PRelTerm.compIAX
universe u v
variable {W Z Q : Type*} {A X : Type v}
  (K : KripkeLFrame W) (F : GraphBasedFrame Z) (P : PolarityBasedFrame A X) (p : Q)

/-- Type (a) correspondence, shifting, and $J$-lifting for $p \le \Diamond p$. -/
theorem table3_reflDia_typeA : IsAnalyticInductiveMRP .var (.dia .var) ∧
    reflDiaMRP.typeACorrespondents = (.delta, .relDia, .d, .relDia, .relDia, .relJ) ∧
    (K.ValidSequent (var p) (var p).dia ↔ K.ModelsKRelLe .delta .relDia) ∧
    (F.ValidSequent (var p) (var p).dia ↔ F.ModelsGRelLe .d .relDia) ∧
    (P.ValidSequent (var p) (var p).dia ↔ P.ModelsPRelLe .relDia .relJ) ∧
    IsShifting.{u} .d .relDia .delta .relDia ∧
    IsJLifting.{u} .relDia .relJ .d .relDia := reflDiaMRP.typeA_row_spec K F P p
/-- Type (b) correspondence, shifting, and $I$-lifting for $p \le \Diamond p$. -/
theorem table3_reflDia_typeB : IsAnalyticInductiveMRP .var (.dia .var) ∧
    reflDiaMRP.typeBCorrespondents =
      (.delta, .relBlackBox, .e, .relBlackBox, .relBlackBox, .relI) ∧
    (K.ValidSequent (var p) (var p).dia ↔ K.ModelsKRelLe .delta .relBlackBox) ∧
    (F.ValidSequent (var p) (var p).dia ↔ F.ModelsGRelLe .e .relBlackBox) ∧
    (P.ValidSequent (var p) (var p).dia ↔ P.ModelsPRelLe .relBlackBox .relI) ∧
    IsShifting.{u} .e .relBlackBox .delta .relBlackBox ∧
    IsILifting.{u} .relBlackBox .relI .e .relBlackBox := reflDiaMRP.typeB_row_spec K F P p
/-- Type (a) correspondence, shifting, and $J$-lifting for $\Box p \le p$. -/
theorem table3_reflBox_typeA : IsAnalyticInductiveMRP (.box .var) .var ∧
    reflBoxMRP.typeACorrespondents =
      (.delta, .relBlackDia, .d, .relBlackDia, .relBlackDia, .relJ) ∧
    (K.ValidSequent (var p).box (var p) ↔ K.ModelsKRelLe .delta .relBlackDia) ∧
    (F.ValidSequent (var p).box (var p) ↔ F.ModelsGRelLe .d .relBlackDia) ∧
    (P.ValidSequent (var p).box (var p) ↔ P.ModelsPRelLe .relBlackDia .relJ) ∧
    IsShifting.{u} .d .relBlackDia .delta .relBlackDia ∧
    IsJLifting.{u} .relBlackDia .relJ .d .relBlackDia := reflBoxMRP.typeA_row_spec K F P p
/-- Type (b) correspondence, shifting, and $I$-lifting for $\Box p \le p$. -/
theorem table3_reflBox_typeB : IsAnalyticInductiveMRP (.box .var) .var ∧
    reflBoxMRP.typeBCorrespondents = (.delta, .relBox, .e, .relBox, .relBox, .relI) ∧
    (K.ValidSequent (var p).box (var p) ↔ K.ModelsKRelLe .delta .relBox) ∧
    (F.ValidSequent (var p).box (var p) ↔ F.ModelsGRelLe .e .relBox) ∧
    (P.ValidSequent (var p).box (var p) ↔ P.ModelsPRelLe .relBox .relI) ∧
    IsShifting.{u} .e .relBox .delta .relBox ∧
    IsILifting.{u} .relBox .relI .e .relBox := reflBoxMRP.typeB_row_spec K F P p
/-- Type (a) correspondence, shifting, and $J$-lifting for $\Diamond\Diamond p \le \Diamond p$. -/
theorem table3_transDia_typeA : IsAnalyticInductiveMRP (.dia (.dia .var)) (.dia .var) ∧
    transDiaMRP.typeACorrespondents =
      (.relDia ∘ₖ .relDia, .relDia, .relDia ;◇ .relDia, .relDia, .relDia, .relDia ;J .relDia) ∧
    (K.ValidSequent (var p).dia.dia (var p).dia ↔ K.ModelsKRelLe (.relDia ∘ₖ .relDia) .relDia) ∧
    (F.ValidSequent (var p).dia.dia (var p).dia ↔ F.ModelsGRelLe (.relDia ;◇ .relDia) .relDia) ∧
    (P.ValidSequent (var p).dia.dia (var p).dia ↔ P.ModelsPRelLe .relDia (.relDia ;J .relDia)) ∧
    IsShifting.{u} (.relDia ;◇ .relDia) .relDia (.relDia ∘ₖ .relDia) .relDia ∧
    IsJLifting.{u} .relDia (.relDia ;J .relDia) (.relDia ;◇ .relDia) .relDia :=
  transDiaMRP.typeA_row_spec K F P p
/-- Type (b) correspondence, shifting, and $I$-lifting for $\Diamond\Diamond p \le \Diamond p$. -/
theorem table3_transDia_typeB : IsAnalyticInductiveMRP (.dia (.dia .var)) (.dia .var) ∧
    transDiaMRP.typeBCorrespondents = (.relBlackBox ∘ₖ .relBlackBox, .relBlackBox,
      .relBlackBox ;□ .relBlackBox, .relBlackBox, .relBlackBox, .relBlackBox ;I .relBlackBox) ∧
    (K.ValidSequent (var p).dia.dia (var p).dia ↔
      K.ModelsKRelLe (.relBlackBox ∘ₖ .relBlackBox) .relBlackBox) ∧
    (F.ValidSequent (var p).dia.dia (var p).dia ↔
      F.ModelsGRelLe (.relBlackBox ;□ .relBlackBox) .relBlackBox) ∧
    (P.ValidSequent (var p).dia.dia (var p).dia ↔
      P.ModelsPRelLe .relBlackBox (.relBlackBox ;I .relBlackBox)) ∧
    IsShifting.{u} (.relBlackBox ;□ .relBlackBox) .relBlackBox
      (.relBlackBox ∘ₖ .relBlackBox) .relBlackBox ∧
    IsILifting.{u} .relBlackBox (.relBlackBox ;I .relBlackBox)
      (.relBlackBox ;□ .relBlackBox) .relBlackBox := transDiaMRP.typeB_row_spec K F P p
/-- Type (a) correspondence, shifting, and $J$-lifting for $\Box p \le \Box\Box p$. -/
theorem table3_transBox_typeA : IsAnalyticInductiveMRP (.box .var) (.box (.box .var)) ∧
    transBoxMRP.typeACorrespondents = (.relBlackDia ∘ₖ .relBlackDia, .relBlackDia,
      .relBlackDia ;◇ .relBlackDia, .relBlackDia, .relBlackDia, .relBlackDia ;J .relBlackDia) ∧
    (K.ValidSequent (var p).box (var p).box.box ↔
      K.ModelsKRelLe (.relBlackDia ∘ₖ .relBlackDia) .relBlackDia) ∧
    (F.ValidSequent (var p).box (var p).box.box ↔
      F.ModelsGRelLe (.relBlackDia ;◇ .relBlackDia) .relBlackDia) ∧
    (P.ValidSequent (var p).box (var p).box.box ↔
      P.ModelsPRelLe .relBlackDia (.relBlackDia ;J .relBlackDia)) ∧
    IsShifting.{u} (.relBlackDia ;◇ .relBlackDia) .relBlackDia
      (.relBlackDia ∘ₖ .relBlackDia) .relBlackDia ∧
    IsJLifting.{u} .relBlackDia (.relBlackDia ;J .relBlackDia)
      (.relBlackDia ;◇ .relBlackDia) .relBlackDia := transBoxMRP.typeA_row_spec K F P p
/-- Type (b) correspondence, shifting, and $I$-lifting for $\Box p \le \Box\Box p$. -/
theorem table3_transBox_typeB : IsAnalyticInductiveMRP (.box .var) (.box (.box .var)) ∧
    transBoxMRP.typeBCorrespondents =
      (.relBox ∘ₖ .relBox, .relBox, .relBox ;□ .relBox, .relBox, .relBox, .relBox ;I .relBox) ∧
    (K.ValidSequent (var p).box (var p).box.box ↔ K.ModelsKRelLe (.relBox ∘ₖ .relBox) .relBox) ∧
    (F.ValidSequent (var p).box (var p).box.box ↔ F.ModelsGRelLe (.relBox ;□ .relBox) .relBox) ∧
    (P.ValidSequent (var p).box (var p).box.box ↔ P.ModelsPRelLe .relBox (.relBox ;I .relBox)) ∧
    IsShifting.{u} (.relBox ;□ .relBox) .relBox (.relBox ∘ₖ .relBox) .relBox ∧
    IsILifting.{u} .relBox (.relBox ;I .relBox) (.relBox ;□ .relBox) .relBox :=
  transBoxMRP.typeB_row_spec K F P p
/-- Type (a) correspondence, shifting, and $J$-lifting for $p \le \Box\Diamond p$. -/
theorem table3_symmDia_typeA : IsAnalyticInductiveMRP .var (.box (.dia .var)) ∧
    symmDiaMRP.typeACorrespondents =
      (.relBlackDia, .relDia, .relBlackDia, .relDia, .relDia, .relBlackDia) ∧
    (K.ValidSequent (var p) (var p).dia.box ↔ K.ModelsKRelLe .relBlackDia .relDia) ∧
    (F.ValidSequent (var p) (var p).dia.box ↔ F.ModelsGRelLe .relBlackDia .relDia) ∧
    (P.ValidSequent (var p) (var p).dia.box ↔ P.ModelsPRelLe .relDia .relBlackDia) ∧
    IsShifting.{u} .relBlackDia .relDia .relBlackDia .relDia ∧
    IsJLifting.{u} .relDia .relBlackDia .relBlackDia .relDia := symmDiaMRP.typeA_row_spec K F P p
/-- Type (b) correspondence, shifting, and $I$-lifting for $p \le \Box\Diamond p$. -/
theorem table3_symmDia_typeB : IsAnalyticInductiveMRP .var (.box (.dia .var)) ∧
    symmDiaMRP.typeBCorrespondents =
      (.relBox, .relBlackBox, .relBox, .relBlackBox, .relBlackBox, .relBox) ∧
    (K.ValidSequent (var p) (var p).dia.box ↔ K.ModelsKRelLe .relBox .relBlackBox) ∧
    (F.ValidSequent (var p) (var p).dia.box ↔ F.ModelsGRelLe .relBox .relBlackBox) ∧
    (P.ValidSequent (var p) (var p).dia.box ↔ P.ModelsPRelLe .relBlackBox .relBox) ∧
    IsShifting.{u} .relBox .relBlackBox .relBox .relBlackBox ∧
    IsILifting.{u} .relBlackBox .relBox .relBox .relBlackBox := symmDiaMRP.typeB_row_spec K F P p
/-- Type (a) correspondence, shifting, and $J$-lifting for $\Diamond\Box p \le p$. -/
theorem table3_symmBox_typeA : IsAnalyticInductiveMRP (.dia (.box .var)) .var ∧
    symmBoxMRP.typeACorrespondents =
      (.relDia, .relBlackDia, .relDia, .relBlackDia, .relBlackDia, .relDia) ∧
    (K.ValidSequent (var p).box.dia (var p) ↔ K.ModelsKRelLe .relDia .relBlackDia) ∧
    (F.ValidSequent (var p).box.dia (var p) ↔ F.ModelsGRelLe .relDia .relBlackDia) ∧
    (P.ValidSequent (var p).box.dia (var p) ↔ P.ModelsPRelLe .relBlackDia .relDia) ∧
    IsShifting.{u} .relDia .relBlackDia .relDia .relBlackDia ∧
    IsJLifting.{u} .relBlackDia .relDia .relDia .relBlackDia := symmBoxMRP.typeA_row_spec K F P p
/-- Type (b) correspondence, shifting, and $I$-lifting for $\Diamond\Box p \le p$. -/
theorem table3_symmBox_typeB : IsAnalyticInductiveMRP (.dia (.box .var)) .var ∧
    symmBoxMRP.typeBCorrespondents =
      (.relBlackBox, .relBox, .relBlackBox, .relBox, .relBox, .relBlackBox) ∧
    (K.ValidSequent (var p).box.dia (var p) ↔ K.ModelsKRelLe .relBlackBox .relBox) ∧
    (F.ValidSequent (var p).box.dia (var p) ↔ F.ModelsGRelLe .relBlackBox .relBox) ∧
    (P.ValidSequent (var p).box.dia (var p) ↔ P.ModelsPRelLe .relBox .relBlackBox) ∧
    IsShifting.{u} .relBlackBox .relBox .relBlackBox .relBox ∧
    IsILifting.{u} .relBox .relBlackBox .relBlackBox .relBox := symmBoxMRP.typeB_row_spec K F P p
/-- Type (a) correspondence, shifting, and $J$-lifting for $\Box p \le \Diamond p$. -/
theorem table3_seriality_typeA : IsAnalyticInductiveMRP (.box .var) (.dia .var) ∧
    serialityMRP.typeACorrespondents = (.delta, .relDia ∘ₖ .relBlackDia, .d,
      .relDia ;◇ .relBlackDia, .relDia ;J .relBlackDia, .relJ) ∧
    (K.ValidSequent (var p).box (var p).dia ↔ K.ModelsKRelLe .delta (.relDia ∘ₖ .relBlackDia)) ∧
    (F.ValidSequent (var p).box (var p).dia ↔ F.ModelsGRelLe .d (.relDia ;◇ .relBlackDia)) ∧
    (P.ValidSequent (var p).box (var p).dia ↔ P.ModelsPRelLe (.relDia ;J .relBlackDia) .relJ) ∧
    IsShifting.{u} .d (.relDia ;◇ .relBlackDia) .delta (.relDia ∘ₖ .relBlackDia) ∧
    IsJLifting.{u} (.relDia ;J .relBlackDia) .relJ .d (.relDia ;◇ .relBlackDia) :=
  serialityMRP.typeA_row_spec K F P p
/-- Type (b) correspondence, shifting, and $I$-lifting for $\Box p \le \Diamond p$. -/
theorem table3_seriality_typeB : IsAnalyticInductiveMRP (.box .var) (.dia .var) ∧
    serialityMRP.typeBCorrespondents = (.delta, .relBox ∘ₖ .relBlackBox, .e,
      .relBox ;□ .relBlackBox, .relBox ;I .relBlackBox, .relI) ∧
    (K.ValidSequent (var p).box (var p).dia ↔ K.ModelsKRelLe .delta (.relBox ∘ₖ .relBlackBox)) ∧
    (F.ValidSequent (var p).box (var p).dia ↔ F.ModelsGRelLe .e (.relBox ;□ .relBlackBox)) ∧
    (P.ValidSequent (var p).box (var p).dia ↔ P.ModelsPRelLe (.relBox ;I .relBlackBox) .relI) ∧
    IsShifting.{u} .e (.relBox ;□ .relBlackBox) .delta (.relBox ∘ₖ .relBlackBox) ∧
    IsILifting.{u} (.relBox ;I .relBlackBox) .relI .e (.relBox ;□ .relBlackBox) :=
  serialityMRP.typeB_row_spec K F P p
/-- Type (a) correspondence, shifting, and $J$-lifting for $\Diamond p \le \Box p$. -/
theorem table3_partFunc_typeA : IsAnalyticInductiveMRP (.dia .var) (.box .var) ∧
    partFuncMRP.typeACorrespondents = (.relBlackDia ∘ₖ .relDia, .delta,
      .relBlackDia ;◇ .relDia, .d, .relJ, .relBlackDia ;J .relDia) ∧
    (K.ValidSequent (var p).dia (var p).box ↔ K.ModelsKRelLe (.relBlackDia ∘ₖ .relDia) .delta) ∧
    (F.ValidSequent (var p).dia (var p).box ↔ F.ModelsGRelLe (.relBlackDia ;◇ .relDia) .d) ∧
    (P.ValidSequent (var p).dia (var p).box ↔ P.ModelsPRelLe .relJ (.relBlackDia ;J .relDia)) ∧
    IsShifting.{u} (.relBlackDia ;◇ .relDia) .d (.relBlackDia ∘ₖ .relDia) .delta ∧
    IsJLifting.{u} .relJ (.relBlackDia ;J .relDia) (.relBlackDia ;◇ .relDia) .d :=
  partFuncMRP.typeA_row_spec K F P p
/-- Type (b) correspondence, shifting, and $I$-lifting for $\Diamond p \le \Box p$. -/
theorem table3_partFunc_typeB : IsAnalyticInductiveMRP (.dia .var) (.box .var) ∧
    partFuncMRP.typeBCorrespondents = (.relBlackBox ∘ₖ .relBox, .delta,
      .relBlackBox ;□ .relBox, .e, .relI, .relBlackBox ;I .relBox) ∧
    (K.ValidSequent (var p).dia (var p).box ↔ K.ModelsKRelLe (.relBlackBox ∘ₖ .relBox) .delta) ∧
    (F.ValidSequent (var p).dia (var p).box ↔ F.ModelsGRelLe (.relBlackBox ;□ .relBox) .e) ∧
    (P.ValidSequent (var p).dia (var p).box ↔ P.ModelsPRelLe .relI (.relBlackBox ;I .relBox)) ∧
    IsShifting.{u} (.relBlackBox ;□ .relBox) .e (.relBlackBox ∘ₖ .relBox) .delta ∧
    IsILifting.{u} .relI (.relBlackBox ;I .relBox) (.relBlackBox ;□ .relBox) .e :=
  partFuncMRP.typeB_row_spec K F P p
/-- Type (a) correspondence, shifting, and $J$-lifting for $\Diamond p \le \Box\Diamond p$. -/
theorem table3_euclidDia_typeA : IsAnalyticInductiveMRP (.dia .var) (.box (.dia .var)) ∧
    euclidDiaMRP.typeACorrespondents = (.relBlackDia ∘ₖ .relDia, .relDia,
      .relBlackDia ;◇ .relDia, .relDia, .relDia, .relBlackDia ;J .relDia) ∧
    (K.ValidSequent (var p).dia (var p).dia.box ↔
      K.ModelsKRelLe (.relBlackDia ∘ₖ .relDia) .relDia) ∧
    (F.ValidSequent (var p).dia (var p).dia.box ↔
      F.ModelsGRelLe (.relBlackDia ;◇ .relDia) .relDia) ∧
    (P.ValidSequent (var p).dia (var p).dia.box ↔
      P.ModelsPRelLe .relDia (.relBlackDia ;J .relDia)) ∧
    IsShifting.{u} (.relBlackDia ;◇ .relDia) .relDia (.relBlackDia ∘ₖ .relDia) .relDia ∧
    IsJLifting.{u} .relDia (.relBlackDia ;J .relDia) (.relBlackDia ;◇ .relDia) .relDia :=
  euclidDiaMRP.typeA_row_spec K F P p
/-- Type (b) correspondence, shifting, and $I$-lifting for $\Diamond p \le \Box\Diamond p$. -/
theorem table3_euclidDia_typeB : IsAnalyticInductiveMRP (.dia .var) (.box (.dia .var)) ∧
    euclidDiaMRP.typeBCorrespondents = (.relBlackBox ∘ₖ .relBox, .relBlackBox,
      .relBlackBox ;□ .relBox, .relBlackBox, .relBlackBox, .relBlackBox ;I .relBox) ∧
    (K.ValidSequent (var p).dia (var p).dia.box ↔
      K.ModelsKRelLe (.relBlackBox ∘ₖ .relBox) .relBlackBox) ∧
    (F.ValidSequent (var p).dia (var p).dia.box ↔
      F.ModelsGRelLe (.relBlackBox ;□ .relBox) .relBlackBox) ∧
    (P.ValidSequent (var p).dia (var p).dia.box ↔
      P.ModelsPRelLe .relBlackBox (.relBlackBox ;I .relBox)) ∧
    IsShifting.{u} (.relBlackBox ;□ .relBox) .relBlackBox (.relBlackBox ∘ₖ .relBox) .relBlackBox ∧
    IsILifting.{u} .relBlackBox (.relBlackBox ;I .relBox)
      (.relBlackBox ;□ .relBox) .relBlackBox := euclidDiaMRP.typeB_row_spec K F P p
/-- Type (a) correspondence, shifting, and $J$-lifting for $\Diamond\Box p \le \Box p$. -/
theorem table3_euclidBox_typeA : IsAnalyticInductiveMRP (.dia (.box .var)) (.box .var) ∧
    euclidBoxMRP.typeACorrespondents = (.relBlackDia ∘ₖ .relDia, .relBlackDia,
      .relBlackDia ;◇ .relDia, .relBlackDia, .relBlackDia, .relBlackDia ;J .relDia) ∧
    (K.ValidSequent (var p).box.dia (var p).box ↔
      K.ModelsKRelLe (.relBlackDia ∘ₖ .relDia) .relBlackDia) ∧
    (F.ValidSequent (var p).box.dia (var p).box ↔
      F.ModelsGRelLe (.relBlackDia ;◇ .relDia) .relBlackDia) ∧
    (P.ValidSequent (var p).box.dia (var p).box ↔
      P.ModelsPRelLe .relBlackDia (.relBlackDia ;J .relDia)) ∧
    IsShifting.{u} (.relBlackDia ;◇ .relDia) .relBlackDia (.relBlackDia ∘ₖ .relDia) .relBlackDia ∧
    IsJLifting.{u} .relBlackDia (.relBlackDia ;J .relDia)
      (.relBlackDia ;◇ .relDia) .relBlackDia := euclidBoxMRP.typeA_row_spec K F P p
/-- Type (b) correspondence, shifting, and $I$-lifting for $\Diamond\Box p \le \Box p$. -/
theorem table3_euclidBox_typeB : IsAnalyticInductiveMRP (.dia (.box .var)) (.box .var) ∧
    euclidBoxMRP.typeBCorrespondents = (.relBlackBox ∘ₖ .relBox, .relBox,
      .relBlackBox ;□ .relBox, .relBox, .relBox, .relBlackBox ;I .relBox) ∧
    (K.ValidSequent (var p).box.dia (var p).box ↔
      K.ModelsKRelLe (.relBlackBox ∘ₖ .relBox) .relBox) ∧
    (F.ValidSequent (var p).box.dia (var p).box ↔
      F.ModelsGRelLe (.relBlackBox ;□ .relBox) .relBox) ∧
    (P.ValidSequent (var p).box.dia (var p).box ↔
      P.ModelsPRelLe .relBox (.relBlackBox ;I .relBox)) ∧
    IsShifting.{u} (.relBlackBox ;□ .relBox) .relBox (.relBlackBox ∘ₖ .relBox) .relBox ∧
    IsILifting.{u} .relBox (.relBlackBox ;I .relBox) (.relBlackBox ;□ .relBox) .relBox :=
  euclidBoxMRP.typeB_row_spec K F P p
/-- Type (a) correspondence, shifting, and $J$-lifting for $\Diamond\Box p \le \Box\Diamond p$. -/
theorem table3_confluence_typeA : IsAnalyticInductiveMRP (.dia (.box .var)) (.box (.dia .var)) ∧
    confluenceMRP.typeACorrespondents = (.relBlackDia ∘ₖ .relDia, .relDia ∘ₖ .relBlackDia,
      .relBlackDia ;◇ .relDia, .relDia ;◇ .relBlackDia,
      .relDia ;J .relBlackDia, .relBlackDia ;J .relDia) ∧
    (K.ValidSequent (var p).box.dia (var p).dia.box ↔
      K.ModelsKRelLe (.relBlackDia ∘ₖ .relDia) (.relDia ∘ₖ .relBlackDia)) ∧
    (F.ValidSequent (var p).box.dia (var p).dia.box ↔
      F.ModelsGRelLe (.relBlackDia ;◇ .relDia) (.relDia ;◇ .relBlackDia)) ∧
    (P.ValidSequent (var p).box.dia (var p).dia.box ↔
      P.ModelsPRelLe (.relDia ;J .relBlackDia) (.relBlackDia ;J .relDia)) ∧
    IsShifting.{u} (.relBlackDia ;◇ .relDia) (.relDia ;◇ .relBlackDia)
      (.relBlackDia ∘ₖ .relDia) (.relDia ∘ₖ .relBlackDia) ∧
    IsJLifting.{u} (.relDia ;J .relBlackDia) (.relBlackDia ;J .relDia)
      (.relBlackDia ;◇ .relDia) (.relDia ;◇ .relBlackDia) := confluenceMRP.typeA_row_spec K F P p
/-- Type (b) correspondence, shifting, and $I$-lifting for $\Diamond\Box p \le \Box\Diamond p$. -/
theorem table3_confluence_typeB : IsAnalyticInductiveMRP (.dia (.box .var)) (.box (.dia .var)) ∧
    confluenceMRP.typeBCorrespondents = (.relBlackBox ∘ₖ .relBox, .relBox ∘ₖ .relBlackBox,
      .relBlackBox ;□ .relBox, .relBox ;□ .relBlackBox,
      .relBox ;I .relBlackBox, .relBlackBox ;I .relBox) ∧
    (K.ValidSequent (var p).box.dia (var p).dia.box ↔
      K.ModelsKRelLe (.relBlackBox ∘ₖ .relBox) (.relBox ∘ₖ .relBlackBox)) ∧
    (F.ValidSequent (var p).box.dia (var p).dia.box ↔
      F.ModelsGRelLe (.relBlackBox ;□ .relBox) (.relBox ;□ .relBlackBox)) ∧
    (P.ValidSequent (var p).box.dia (var p).dia.box ↔
      P.ModelsPRelLe (.relBox ;I .relBlackBox) (.relBlackBox ;I .relBox)) ∧
    IsShifting.{u} (.relBlackBox ;□ .relBox) (.relBox ;□ .relBlackBox)
      (.relBlackBox ∘ₖ .relBox) (.relBox ∘ₖ .relBlackBox) ∧
    IsILifting.{u} (.relBox ;I .relBlackBox) (.relBlackBox ;I .relBox)
      (.relBlackBox ;□ .relBox) (.relBox ;□ .relBlackBox) := confluenceMRP.typeB_row_spec K F P p
/-- Type (a) correspondence, shifting, and $J$-lifting for $\Diamond p \le \Diamond\Diamond p$. -/
theorem table3_denseDia_typeA : IsAnalyticInductiveMRP (.dia .var) (.dia (.dia .var)) ∧
    denseDiaMRP.typeACorrespondents =
      (.relDia, .relDia ∘ₖ .relDia, .relDia, .relDia ;◇ .relDia, .relDia ;J .relDia, .relDia) ∧
    (K.ValidSequent (var p).dia (var p).dia.dia ↔ K.ModelsKRelLe .relDia (.relDia ∘ₖ .relDia)) ∧
    (F.ValidSequent (var p).dia (var p).dia.dia ↔ F.ModelsGRelLe .relDia (.relDia ;◇ .relDia)) ∧
    (P.ValidSequent (var p).dia (var p).dia.dia ↔ P.ModelsPRelLe (.relDia ;J .relDia) .relDia) ∧
    IsShifting.{u} .relDia (.relDia ;◇ .relDia) .relDia (.relDia ∘ₖ .relDia) ∧
    IsJLifting.{u} (.relDia ;J .relDia) .relDia .relDia (.relDia ;◇ .relDia) :=
  denseDiaMRP.typeA_row_spec K F P p
/-- Type (b) correspondence, shifting, and $I$-lifting for $\Diamond p \le \Diamond\Diamond p$. -/
theorem table3_denseDia_typeB : IsAnalyticInductiveMRP (.dia .var) (.dia (.dia .var)) ∧
    denseDiaMRP.typeBCorrespondents = (.relBlackBox, .relBlackBox ∘ₖ .relBlackBox, .relBlackBox,
      .relBlackBox ;□ .relBlackBox, .relBlackBox ;I .relBlackBox, .relBlackBox) ∧
    (K.ValidSequent (var p).dia (var p).dia.dia ↔
      K.ModelsKRelLe .relBlackBox (.relBlackBox ∘ₖ .relBlackBox)) ∧
    (F.ValidSequent (var p).dia (var p).dia.dia ↔
      F.ModelsGRelLe .relBlackBox (.relBlackBox ;□ .relBlackBox)) ∧
    (P.ValidSequent (var p).dia (var p).dia.dia ↔
      P.ModelsPRelLe (.relBlackBox ;I .relBlackBox) .relBlackBox) ∧
    IsShifting.{u} .relBlackBox (.relBlackBox ;□ .relBlackBox)
      .relBlackBox (.relBlackBox ∘ₖ .relBlackBox) ∧
    IsILifting.{u} (.relBlackBox ;I .relBlackBox) .relBlackBox
      .relBlackBox (.relBlackBox ;□ .relBlackBox) := denseDiaMRP.typeB_row_spec K F P p
/-- Type (a) correspondence, shifting, and $J$-lifting for $\Box\Box p \le \Box p$. -/
theorem table3_denseBox_typeA : IsAnalyticInductiveMRP (.box (.box .var)) (.box .var) ∧
    denseBoxMRP.typeACorrespondents = (.relBlackDia, .relBlackDia ∘ₖ .relBlackDia, .relBlackDia,
      .relBlackDia ;◇ .relBlackDia, .relBlackDia ;J .relBlackDia, .relBlackDia) ∧
    (K.ValidSequent (var p).box.box (var p).box ↔
      K.ModelsKRelLe .relBlackDia (.relBlackDia ∘ₖ .relBlackDia)) ∧
    (F.ValidSequent (var p).box.box (var p).box ↔
      F.ModelsGRelLe .relBlackDia (.relBlackDia ;◇ .relBlackDia)) ∧
    (P.ValidSequent (var p).box.box (var p).box ↔
      P.ModelsPRelLe (.relBlackDia ;J .relBlackDia) .relBlackDia) ∧
    IsShifting.{u} .relBlackDia (.relBlackDia ;◇ .relBlackDia)
      .relBlackDia (.relBlackDia ∘ₖ .relBlackDia) ∧
    IsJLifting.{u} (.relBlackDia ;J .relBlackDia) .relBlackDia
      .relBlackDia (.relBlackDia ;◇ .relBlackDia) := denseBoxMRP.typeA_row_spec K F P p
/-- Type (b) correspondence, shifting, and $I$-lifting for $\Box\Box p \le \Box p$. -/
theorem table3_denseBox_typeB : IsAnalyticInductiveMRP (.box (.box .var)) (.box .var) ∧
    denseBoxMRP.typeBCorrespondents =
      (.relBox, .relBox ∘ₖ .relBox, .relBox, .relBox ;□ .relBox, .relBox ;I .relBox, .relBox) ∧
    (K.ValidSequent (var p).box.box (var p).box ↔ K.ModelsKRelLe .relBox (.relBox ∘ₖ .relBox)) ∧
    (F.ValidSequent (var p).box.box (var p).box ↔ F.ModelsGRelLe .relBox (.relBox ;□ .relBox)) ∧
    (P.ValidSequent (var p).box.box (var p).box ↔ P.ModelsPRelLe (.relBox ;I .relBox) .relBox) ∧
    IsShifting.{u} .relBox (.relBox ;□ .relBox) .relBox (.relBox ∘ₖ .relBox) ∧
    IsILifting.{u} (.relBox ;I .relBox) .relBox .relBox (.relBox ;□ .relBox) :=
  denseBoxMRP.typeB_row_spec K F P p
end Table3Rows

/-! ### 4. Unimodal Kripke frame characterizations on `KripkeLFrame.ofSingle` -/

section UnimodalCharacterizations
variable {W Q : Type*} (R : SetRel W W) (p : Q)
/-- On `KripkeLFrame.ofSingle R`, $\Diamond p \le \Box\Diamond p$ holds iff $R$ is Euclidean. -/
theorem validSequent_ofSingle_dia_le_box_dia_iff_isEuclidean :
    (KripkeLFrame.ofSingle R).ValidSequent (.dia (.var p)) (.box (.dia (.var p))) ↔
      R.IsEuclidean := by
  rw [(table3_euclidDia_typeA.{0, _, _, _, _} (.ofSingle R) (.ofKripke R) (.ofKripke R) p).2.2.1,
    KripkeLFrame.modelsKRelLe_iff, SetRel.isEuclidean_iff]; change R.inv.comp R ⊆ R ↔ _
  exact ⟨fun h _ _ _ hwv hwu ↦ h ⟨_, hwv, hwu⟩, fun h ⟨_, _⟩ ⟨_, hwv, hwu⟩ ↦ h hwv hwu⟩
/-- On `KripkeLFrame.ofSingle R`, $\Diamond\Box p \le \Box p$ holds iff $R$ is Euclidean. -/
theorem validSequent_ofSingle_dia_box_le_box_iff_isEuclidean :
    (KripkeLFrame.ofSingle R).ValidSequent (.dia (.box (.var p))) (.box (.var p)) ↔
      R.IsEuclidean := by
  rw [(table3_euclidBox_typeB.{0, _, _, _, _} (.ofSingle R) (.ofKripke R) (.ofKripke R) p).2.2.1,
    KripkeLFrame.modelsKRelLe_iff, SetRel.isEuclidean_iff]; change R.inv.comp R ⊆ R ↔ _
  exact ⟨fun h _ _ _ hwv hwu ↦ h ⟨_, hwv, hwu⟩, fun h ⟨_, _⟩ ⟨_, hwv, hwu⟩ ↦ h hwv hwu⟩
/-- On `KripkeLFrame.ofSingle R`, $\Diamond p \le \Box p$ holds iff $R$ is partial functional. -/
theorem validSequent_ofSingle_dia_le_box_iff_partialFunctional :
    (KripkeLFrame.ofSingle R).ValidSequent (.dia (.var p)) (.box (.var p)) ↔
      ∀ w u v : W, (w, u) ∈ R → (w, v) ∈ R → u = v := by
  rw [(table3_partFunc_typeA.{0, _, _, _, _} (.ofSingle R) (.ofKripke R) (.ofKripke R) p).2.2.1,
    KripkeLFrame.modelsKRelLe_iff]; change R.inv.comp R ⊆ SetRel.id ↔ _
  exact ⟨fun h w u v hwu hwv ↦ h (a := (u, v)) ⟨w, hwu, hwv⟩,
    fun h ⟨u, v⟩ ⟨w, hwu, hwv⟩ ↦ h w u v hwu hwv⟩
/-- On `KripkeLFrame.ofSingle R`, $\Diamond\Box p \le \Box\Diamond p$ iff $R$ is confluent. -/
theorem validSequent_ofSingle_dia_box_le_box_dia_iff_confluent :
    (KripkeLFrame.ofSingle R).ValidSequent (.dia (.box (.var p))) (.box (.dia (.var p))) ↔
      ∀ w u v : W, (w, u) ∈ R → (w, v) ∈ R → ∃ z : W, (u, z) ∈ R ∧ (v, z) ∈ R := by
  rw [(table3_confluence_typeA.{0, _, _, _, _} (.ofSingle R) (.ofKripke R) (.ofKripke R) p).2.2.1,
    KripkeLFrame.modelsKRelLe_iff]; change R.inv.comp R ⊆ R.comp R.inv ↔ _
  exact ⟨fun h w u v hwu hwv ↦ h (a := (u, v)) ⟨w, hwu, hwv⟩,
    fun h ⟨u, v⟩ ⟨w, hwu, hwv⟩ ↦ h w u v hwu hwv⟩
/-- On `KripkeLFrame.ofSingle R`, $\Diamond p \le \Diamond\Diamond p$ holds iff $R$ is dense. -/
theorem validSequent_ofSingle_dia_le_dia_dia_iff_dense :
    (KripkeLFrame.ofSingle R).ValidSequent (.dia (.var p)) (.dia (.dia (.var p))) ↔
      ∀ u v : W, (u, v) ∈ R → ∃ w : W, (u, w) ∈ R ∧ (w, v) ∈ R := by
  rw [(table3_denseDia_typeA.{0, _, _, _, _} (.ofSingle R) (.ofKripke R) (.ofKripke R) p).2.2.1,
    KripkeLFrame.modelsKRelLe_iff]; change R ⊆ R.comp R ↔ _
  exact ⟨fun h u v huv ↦ h huv, fun h ⟨u, v⟩ huv ↦ h u v huv⟩
/-- On `KripkeLFrame.ofSingle R`, $\Box\Box p \le \Box p$ holds iff $R$ is dense. -/
theorem validSequent_ofSingle_box_box_le_box_iff_dense :
    (KripkeLFrame.ofSingle R).ValidSequent (.box (.box (.var p))) (.box (.var p)) ↔
      ∀ u v : W, (u, v) ∈ R → ∃ w : W, (u, w) ∈ R ∧ (w, v) ∈ R := by
  rw [(table3_denseBox_typeB.{0, _, _, _, _} (.ofSingle R) (.ofKripke R) (.ofKripke R) p).2.2.1,
    KripkeLFrame.modelsKRelLe_iff]; change R ⊆ R.comp R ↔ _
  exact ⟨fun h u v huv ↦ h huv, fun h ⟨u, v⟩ huv ↦ h u v huv⟩
end UnimodalCharacterizations

end Papers.arxiv_2403_14026
