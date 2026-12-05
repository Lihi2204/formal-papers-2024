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

public import Papers.arxiv_2403_14026.GraphBasedFrames

/-!
# Graph-Based Models and Kripke $\mathcal{L}$-Frame Semantics

Section 2.4, Part 2 (`\label{ssec:logics}`, lines 858–949, `usualimage.tex`, lines 152–155) of
Conradie, Manoorkar, Palmigiano, and Panettiere, *"Modal reduction principles: a parametric shift
to graphs"* (`arXiv:2403.14026v1`).

## Main declarations

- `Papers.arxiv_2403_14026.GraphBasedModel`: graph-based $\mathcal{L}$-models $(\mathbb{F}, V)$
  together with compositional concept evaluation on $\mathcal{L}$ and $\mathcal{L}^*$, mutual
  satisfaction/refutation relations $\Vdash$ and $\succ$, and model/frame sequent validity.
- `Papers.arxiv_2403_14026.KripkeLFrame.evalFormula`, `KripkeLFrame.ValidSequent`: powerset
  semantics of $\mathcal{L}$ and $\mathcal{L}^*$ on Kripke $\mathcal{L}$-frames and equivalence
  with $\mathbb{F}_{\mathbb{X}}$.

## Source correspondence

- `MRP_graph.tex`, §2.4 (lines 858–949, soundness,
  `usualimage.tex`): `GraphBasedModel`, `GraphBasedModel.Satisfies`, `GraphBasedModel.Refutes`,
  `GraphBasedModel.satisfies_iff_mem_extent`, `GraphBasedModel.refutes_iff_mem_intent`,
  `GraphBasedFrame.validSequent_iff_forall_evalFormula_le`, `NDLogicDerivable.validSequent`,
  `pentagonExcludedMiddleModel_neither_satisfies_nor_refutes`, `KripkeLFrame.ValidSequent`,
  `GraphBasedFrame.validSequent_ofKripkeLFrame_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_14026
open OrderDual Set

/-! ### 1. Graph-based models, satisfaction, refutation, and frame validity -/

/-- A *graph-based $\mathcal{L}$-model* $\mathbb{M} = (\mathbb{F}, V)$ consists of a graph-based
$\mathcal{L}$-frame `frame` and a concept valuation `val : P → frame.ConceptLattice`. -/
@[ext] structure GraphBasedModel (Z P : Type*) where
  /-- Underlying graph-based $\mathcal{L}$-frame $\mathbb{F}$. -/ frame : GraphBasedFrame Z
  /-- Atomic proposition valuation $V : \mathsf{Prop} \to \mathbb{F}^+$. -/
  val : P → frame.ConceptLattice

namespace GraphBasedModel
open ReflexiveGraph
section Evaluation
variable {Z P : Type*} (M : GraphBasedModel Z P)

/-- Compositional concept valuation $V : \mathcal{L} \to \mathbb{F}^+$ extending `M.val`. -/
def evalFormula (φ : NDModalFormula P) : M.frame.ConceptLattice := φ.evalLE M.val
lemma evalFormula_def (φ : NDModalFormula P) : M.evalFormula φ = φ.evalLE M.val := rfl
@[simp] lemma evalFormula_bot : M.evalFormula .bot = ⊥ := rfl
@[simp] lemma evalFormula_top : M.evalFormula .top = ⊤ := rfl
@[simp] lemma evalFormula_var (p : P) : M.evalFormula (.var p) = M.val p := rfl
@[simp] lemma evalFormula_inf (a b : NDModalFormula P) :
    M.evalFormula (.inf a b) = M.evalFormula a ⊓ M.evalFormula b := rfl
@[simp] lemma evalFormula_sup (a b : NDModalFormula P) :
    M.evalFormula (.sup a b) = M.evalFormula a ⊔ M.evalFormula b := rfl
@[simp] lemma evalFormula_box (a : NDModalFormula P) :
    M.evalFormula (.box a) = M.frame.boxConcept (M.evalFormula a) := rfl
@[simp] lemma evalFormula_dia (a : NDModalFormula P) :
    M.evalFormula (.dia a) = M.frame.diaConcept (M.evalFormula a) := rfl

/-- Compositional concept valuation $V : \mathcal{L}^* \to \mathbb{F}^+$. -/
@[simp] def evalStarFormula (M : GraphBasedModel Z P) :
    NDModalStarFormula P → M.frame.ConceptLattice
  | .bot => ⊥ | .top => ⊤ | .var p => M.val p
  | .inf φ ψ => evalStarFormula M φ ⊓ evalStarFormula M ψ
  | .sup φ ψ => evalStarFormula M φ ⊔ evalStarFormula M ψ
  | .box φ => M.frame.boxConcept (evalStarFormula M φ)
  | .dia φ => M.frame.diaConcept (evalStarFormula M φ)
  | .blackBox φ => M.frame.blackBoxConcept (evalStarFormula M φ)
  | .blackDia φ => M.frame.blackDiaConcept (evalStarFormula M φ)

@[simp] lemma evalStarFormula_toStar (φ : NDModalFormula P) :
    M.evalStarFormula φ.toStar = M.evalFormula φ := by induction φ <;> simp_all

/-- Simultaneous recursive pair `(Satisfies, Refutes)` on `NDModalStarFormula P`. -/
def satisfiesRefutes (M : GraphBasedModel Z P) : NDModalStarFormula P → (Z → Prop) × (Z → Prop)
  | .bot => (fun _ ↦ False, fun _ ↦ True)
  | .top => (fun _ ↦ True, fun _ ↦ False)
  | .var p =>
      let s : Z → Prop := fun z ↦ z ∈ (M.val p).extent
      (s, fun z ↦ ∀ z', (z', z) ∈ M.frame.edge → ¬ s z')
  | .sup φ ψ =>
      let r : Z → Prop := fun z ↦ (satisfiesRefutes M φ).2 z ∧ (satisfiesRefutes M ψ).2 z
      (fun z ↦ ∀ z', (z, z') ∈ M.frame.edge → ¬ r z', r)
  | .inf φ ψ =>
      let s : Z → Prop := fun z ↦ (satisfiesRefutes M φ).1 z ∧ (satisfiesRefutes M ψ).1 z
      (s, fun z ↦ ∀ z', (z', z) ∈ M.frame.edge → ¬ s z')
  | .dia φ =>
      let r : Z → Prop := fun z ↦ ∀ z', (z, z') ∈ M.frame.relDia → ¬ (satisfiesRefutes M φ).1 z'
      (fun z ↦ ∀ z', (z, z') ∈ M.frame.edge → ¬ r z', r)
  | .box ψ =>
      let s : Z → Prop := fun z ↦ ∀ z', (z, z') ∈ M.frame.relBox → ¬ (satisfiesRefutes M ψ).2 z'
      (s, fun z ↦ ∀ z', (z', z) ∈ M.frame.edge → ¬ s z')
  | .blackDia φ =>
      let r : Z → Prop :=
        fun z ↦ ∀ z', (z, z') ∈ M.frame.relBlackDia → ¬ (satisfiesRefutes M φ).1 z'
      (fun z ↦ ∀ z', (z, z') ∈ M.frame.edge → ¬ r z', r)
  | .blackBox ψ =>
      let s : Z → Prop :=
        fun z ↦ ∀ z', (z, z') ∈ M.frame.relBlackBox → ¬ (satisfiesRefutes M ψ).2 z'
      (s, fun z ↦ ∀ z', (z', z) ∈ M.frame.edge → ¬ s z')

/-- Relational satisfaction $\mathbb{M}, z \Vdash \varphi$ for $\varphi \in \mathcal{L}^*$. -/
def Satisfies (z : Z) (φ : NDModalStarFormula P) : Prop := (M.satisfiesRefutes φ).1 z
/-- Relational refutation $\mathbb{M}, z \succ \varphi$ for $\varphi \in \mathcal{L}^*$. -/
def Refutes (z : Z) (φ : NDModalStarFormula P) : Prop := (M.satisfiesRefutes φ).2 z

@[simp] lemma satisfies_bot (z : Z) : ¬ M.Satisfies z .bot := id
@[simp] lemma refutes_bot (z : Z) : M.Refutes z .bot := trivial
@[simp] lemma satisfies_top (z : Z) : M.Satisfies z .top := trivial
@[simp] lemma refutes_top (z : Z) : ¬ M.Refutes z .top := id
@[simp] lemma satisfies_var (z : Z) (p : P) :
    M.Satisfies z (.var p) ↔ z ∈ (M.val p).extent := Iff.rfl
@[simp] lemma refutes_var (z : Z) (p : P) :
    M.Refutes z (.var p) ↔ ∀ z', (z', z) ∈ M.frame.edge → ¬ M.Satisfies z' (.var p) := Iff.rfl
@[simp] lemma refutes_sup (z : Z) (φ ψ : NDModalStarFormula P) :
    M.Refutes z (.sup φ ψ) ↔ M.Refutes z φ ∧ M.Refutes z ψ := Iff.rfl
@[simp] lemma satisfies_sup (z : Z) (φ ψ : NDModalStarFormula P) :
    M.Satisfies z (.sup φ ψ) ↔ ∀ z', (z, z') ∈ M.frame.edge → ¬ M.Refutes z' (.sup φ ψ) := Iff.rfl
@[simp] lemma satisfies_inf (z : Z) (φ ψ : NDModalStarFormula P) :
    M.Satisfies z (.inf φ ψ) ↔ M.Satisfies z φ ∧ M.Satisfies z ψ := Iff.rfl
@[simp] lemma refutes_inf (z : Z) (φ ψ : NDModalStarFormula P) :
    M.Refutes z (.inf φ ψ) ↔ ∀ z', (z', z) ∈ M.frame.edge → ¬ M.Satisfies z' (.inf φ ψ) := Iff.rfl
@[simp] lemma refutes_dia (z : Z) (φ : NDModalStarFormula P) :
    M.Refutes z (.dia φ) ↔ ∀ z', (z, z') ∈ M.frame.relDia → ¬ M.Satisfies z' φ := Iff.rfl
@[simp] lemma satisfies_dia (z : Z) (φ : NDModalStarFormula P) :
    M.Satisfies z (.dia φ) ↔ ∀ z', (z, z') ∈ M.frame.edge → ¬ M.Refutes z' (.dia φ) := Iff.rfl
@[simp] lemma satisfies_box (z : Z) (ψ : NDModalStarFormula P) :
    M.Satisfies z (.box ψ) ↔ ∀ z', (z, z') ∈ M.frame.relBox → ¬ M.Refutes z' ψ := Iff.rfl
@[simp] lemma refutes_box (z : Z) (ψ : NDModalStarFormula P) :
    M.Refutes z (.box ψ) ↔ ∀ z', (z', z) ∈ M.frame.edge → ¬ M.Satisfies z' (.box ψ) := Iff.rfl
@[simp] lemma refutes_blackDia (z : Z) (φ : NDModalStarFormula P) :
    M.Refutes z (.blackDia φ) ↔ ∀ z', (z, z') ∈ M.frame.relBlackDia → ¬ M.Satisfies z' φ := Iff.rfl
@[simp] lemma satisfies_blackDia (z : Z) (φ : NDModalStarFormula P) : M.Satisfies z (.blackDia φ) ↔
    ∀ z', (z, z') ∈ M.frame.edge → ¬ M.Refutes z' (.blackDia φ) := Iff.rfl
@[simp] lemma satisfies_blackBox (z : Z) (ψ : NDModalStarFormula P) :
    M.Satisfies z (.blackBox ψ) ↔ ∀ z', (z, z') ∈ M.frame.relBlackBox → ¬ M.Refutes z' ψ := Iff.rfl
@[simp] lemma refutes_blackBox (z : Z) (ψ : NDModalStarFormula P) : M.Refutes z (.blackBox ψ) ↔
    ∀ z', (z', z) ∈ M.frame.edge → ¬ M.Satisfies z' (.blackBox ψ) := Iff.rfl

private lemma intent_iff_of_extent {c : M.frame.ConceptLattice} {S : Z → Prop}
    (hS : ∀ z, S z ↔ z ∈ c.extent) (z : Z) :
    (∀ z', (z', z) ∈ M.frame.edge → ¬ S z') ↔ z ∈ c.intent := by
  rw [← c.upperPolar_extent, mem_upperPolar_iff]
  exact ⟨fun h z' hz' hE ↦ h z' hE ((hS z').mpr hz'), fun h z' hE hz' ↦ h ((hS z').mp hz') hE⟩

private lemma extent_iff_of_intent {c : M.frame.ConceptLattice} {R : Z → Prop}
    (hR : ∀ z, R z ↔ z ∈ c.intent) (z : Z) :
    (∀ z', (z, z') ∈ M.frame.edge → ¬ R z') ↔ z ∈ c.extent := by
  rw [← c.lowerPolar_intent, mem_lowerPolar_iff]
  exact ⟨fun h z' hz' hE ↦ h z' hE ((hR z').mpr hz'), fun h z' hE hz' ↦ h ((hR z').mp hz') hE⟩

private lemma relSqLower_iff_of_pred {T : SetRel Z Z} {W : Set Z} {Q : Z → Prop}
    (hQ : ∀ z, Q z ↔ z ∈ W) (z : Z) :
    (∀ z', (z, z') ∈ T → ¬ Q z') ↔ z ∈ relSqLower T W :=
  ⟨fun h z' hz' hT ↦ h z' hT ((hQ z').mpr hz'), fun h z' hT hz' ↦ h ((hQ z').mp hz') hT⟩

private lemma satisfiesRefutes_iff_mem (φ : NDModalStarFormula P) :
    (∀ z, M.Satisfies z φ ↔ z ∈ (M.evalStarFormula φ).extent) ∧
      (∀ z, M.Refutes z φ ↔ z ∈ (M.evalStarFormula φ).intent) := by
  induction φ with
  | bot => simp [M.frame.bot_extent, M.frame.bot_intent]
  | top => simp [M.frame.top_extent, M.frame.top_intent]
  | var _ => exact ⟨fun _ ↦ Iff.rfl, M.intent_iff_of_extent fun _ ↦ Iff.rfl⟩
  | inf φ ψ ih₁ ih₂ =>
      have hs (z) : M.Satisfies z (.inf φ ψ) ↔ z ∈ (M.evalStarFormula (.inf φ ψ)).extent := by
        simp [ih₁.1 z, ih₂.1 z]
      exact ⟨hs, M.intent_iff_of_extent hs⟩
  | sup φ ψ ih₁ ih₂ =>
      have hr (z) : M.Refutes z (.sup φ ψ) ↔ z ∈ (M.evalStarFormula (.sup φ ψ)).intent := by
        simp [ih₁.2 z, ih₂.2 z]
      exact ⟨M.extent_iff_of_intent hr, hr⟩
  | box _ ih | blackBox _ ih =>
      exact ⟨relSqLower_iff_of_pred ih.2, M.intent_iff_of_extent (relSqLower_iff_of_pred ih.2)⟩
  | dia _ ih | blackDia _ ih =>
      exact ⟨M.extent_iff_of_intent (relSqLower_iff_of_pred ih.1), relSqLower_iff_of_pred ih.1⟩

/-- Equivalence $\mathbb{M}, z \Vdash \varphi \iff z \in \llbracket \varphi \rrbracket$ in
$\mathcal{L}^*$. -/
theorem satisfies_iff_mem_extent (z : Z) (φ : NDModalStarFormula P) :
    M.Satisfies z φ ↔ z ∈ (M.evalStarFormula φ).extent := (M.satisfiesRefutes_iff_mem φ).1 z

/-- Equivalence $\mathbb{M}, z \succ \varphi \iff z \in (\![\varphi]\!)$ in $\mathcal{L}^*$. -/
theorem refutes_iff_mem_intent (z : Z) (φ : NDModalStarFormula P) :
    M.Refutes z φ ↔ z ∈ (M.evalStarFormula φ).intent := (M.satisfiesRefutes_iff_mem φ).2 z

lemma satisfies_toStar_iff_mem_extent (z : Z) (φ : NDModalFormula P) :
    M.Satisfies z φ.toStar ↔ z ∈ (M.evalFormula φ).extent :=
  M.evalStarFormula_toStar φ ▸ M.satisfies_iff_mem_extent z φ.toStar

lemma refutes_toStar_iff_mem_intent (z : Z) (φ : NDModalFormula P) :
    M.Refutes z φ.toStar ↔ z ∈ (M.evalFormula φ).intent :=
  M.evalStarFormula_toStar φ ▸ M.refutes_iff_mem_intent z φ.toStar

/-- Truth of an $\mathcal{L}^*$-sequent $\varphi \vdash \psi$ in $\mathbb{M}$. -/
def ValidStarSequent (φ ψ : NDModalStarFormula P) : Prop :=
  ∀ z z' : Z, M.Satisfies z φ → M.Refutes z' ψ → (z, z') ∉ M.frame.edge

/-- Truth of an $\mathcal{L}$-sequent $\varphi \vdash \psi$ in $\mathbb{M}$. -/
def ValidSequent (φ ψ : NDModalFormula P) : Prop :=
  ∀ z z' : Z, M.Satisfies z φ.toStar → M.Refutes z' ψ.toStar → (z, z') ∉ M.frame.edge

/-- Model truth of an $\mathcal{L}^*$-sequent is equivalent to $V(\varphi) \le V(\psi)$. -/
theorem validStarSequent_iff_le (φ ψ : NDModalStarFormula P) :
    M.ValidStarSequent φ ψ ↔ M.evalStarFormula φ ≤ M.evalStarFormula ψ := by
  rw [ValidStarSequent, ← Concept.extent_subset_extent_iff,
    ← (M.evalStarFormula ψ).lowerPolar_intent]
  exact ⟨fun h z hz z' hz' ↦ h z z' ((M.satisfies_iff_mem_extent z φ).mpr hz)
    ((M.refutes_iff_mem_intent z' ψ).mpr hz'), fun h z z' hz hz' ↦
      h ((M.satisfies_iff_mem_extent z φ).mp hz) ((M.refutes_iff_mem_intent z' ψ).mp hz')⟩

/-- Model truth of $\varphi \vdash \psi$ is equivalent to $V(\varphi) \le V(\psi)$. -/
theorem validSequent_iff_le (φ ψ : NDModalFormula P) :
    M.ValidSequent φ ψ ↔ M.evalFormula φ ≤ M.evalFormula ψ := by
  simpa only [ValidSequent, ValidStarSequent, evalStarFormula_toStar] using
    M.validStarSequent_iff_le φ.toStar ψ.toStar
end Evaluation
end GraphBasedModel

namespace GraphBasedFrame
section Validity
variable {Z P : Type*} (F : GraphBasedFrame Z)

/-- Validity of an $\mathcal{L}^*$-sequent $\varphi \vdash \psi$ on a graph-based frame. -/
def ValidStarSequent (φ ψ : NDModalStarFormula P) : Prop :=
  ∀ V : P → F.ConceptLattice, (GraphBasedModel.mk F V).ValidStarSequent φ ψ

/-- Validity $\mathbb{F} \models \varphi \vdash \psi$ of an $\mathcal{L}$-sequent. -/
def ValidSequent (φ ψ : NDModalFormula P) : Prop :=
  ∀ V : P → F.ConceptLattice, (GraphBasedModel.mk F V).ValidSequent φ ψ

/-- Equivalence of frame validity and complex-algebra validity for $\mathcal{L}^*$-sequents. -/
theorem validStarSequent_iff_forall_evalStarFormula_le (φ ψ : NDModalStarFormula P) :
    F.ValidStarSequent φ ψ ↔ ∀ V : P → F.ConceptLattice,
      (GraphBasedModel.mk F V).evalStarFormula φ ≤ (GraphBasedModel.mk F V).evalStarFormula ψ :=
  forall_congr' fun V ↦ (GraphBasedModel.mk F V).validStarSequent_iff_le φ ψ

/-- Equivalence $\mathbb{F} \models \varphi \vdash \psi \iff \mathbb{F}^+ \models \varphi \le \psi$
between frame validity and complex-algebra validity of $\mathcal{L}$-sequents. -/
theorem validSequent_iff_forall_evalFormula_le (φ ψ : NDModalFormula P) :
    F.ValidSequent φ ψ ↔ ∀ V : P → F.ConceptLattice,
      (GraphBasedModel.mk F V).evalFormula φ ≤ (GraphBasedModel.mk F V).evalFormula ψ :=
  forall_congr' fun V ↦ (GraphBasedModel.mk F V).validSequent_iff_le φ ψ
end Validity
end GraphBasedFrame

/-- Soundness of minimal logic $\mathbf{L}$ with respect to graph-based $\mathcal{L}$-frames. -/
theorem NDLogicDerivable.validSequent {Z P} {φ ψ : NDModalFormula P}
    (h : NDLogicDerivable φ ψ) (F : GraphBasedFrame Z) : F.ValidSequent φ ψ :=
  (F.validSequent_iff_forall_evalFormula_le φ ψ).mpr fun V ↦ h.evalLE_le V

/-- Witness model on `pentagonFrame` assigning $q \mapsto (\{0\}, \{2\})$. -/
def pentagonExcludedMiddleModel : GraphBasedModel (Fin 3) Unit :=
  ⟨GraphBasedFrame.pentagonFrame, fun _ ↦ GraphBasedFrame.pentagonGraph.atomConcept 0⟩

/-- Failure of meta-linguistic excluded middle on `pentagonExcludedMiddleModel` at state `1`. -/
theorem pentagonExcludedMiddleModel_neither_satisfies_nor_refutes :
    ¬ pentagonExcludedMiddleModel.Satisfies 1 (.var ()) ∧
      ¬ pentagonExcludedMiddleModel.Refutes 1 (.var ()) := by
  rw [GraphBasedModel.satisfies_iff_mem_extent, GraphBasedModel.refutes_iff_mem_intent]
  exact ⟨fun h ↦ h (show (2 : Fin 3) ∈ GraphBasedFrame.pentagonGraph.upPolar {0} by simp) (by simp),
    fun h ↦ h (mem_singleton 0) (by simp)⟩

/-! ### 2. Kripke $\mathcal{L}$-frame semantics and complex-algebra validity equivalence -/

namespace KripkeLFrame
variable {W P : Type*}

/-- Converse box accessibility relation $R_{\Diamondblack} := R_\Box^{-1}$ on a Kripke frame. -/
def relBlackDia (X : KripkeLFrame W) : SetRel W W := X.relBox.inv
/-- Converse diamond accessibility relation $R_{\blacksquare} := R_\Diamond^{-1}$. -/
def relBlackBox (X : KripkeLFrame W) : SetRel W W := X.relDia.inv
@[simp] lemma mem_relBlackDia_iff (X : KripkeLFrame W) {x a : W} :
    (x, a) ∈ X.relBlackDia ↔ (a, x) ∈ X.relBox := Iff.rfl
@[simp] lemma mem_relBlackBox_iff (X : KripkeLFrame W) {a x : W} :
    (a, x) ∈ X.relBlackBox ↔ (x, a) ∈ X.relDia := Iff.rfl

/-- Powerset Galois adjunction $\langle R_{\Diamondblack} \rangle \dashv [R_\Box]$ on `Set W`. -/
theorem gc_blackDia_box (X : KripkeLFrame W) :
    GaloisConnection X.relBlackDia.preimage X.relBox.core :=
  fun _ _ ↦ ⟨fun h _ ha _ hax ↦ h ⟨_, ha, hax⟩, fun h _ ⟨_, ha, hxa⟩ ↦ h ha hxa⟩

/-- Powerset Galois adjunction $\langle R_\Diamond \rangle \dashv [R_{\blacksquare}]$ on `Set W`. -/
theorem gc_dia_blackBox (X : KripkeLFrame W) :
    GaloisConnection X.relDia.preimage X.relBlackBox.core :=
  fun _ _ ↦ ⟨fun h _ ha _ hax ↦ h ⟨_, ha, hax⟩, fun h _ ⟨_, ha, hxa⟩ ↦ h ha hxa⟩

/-- Standard powerset evaluation of $\mathcal{L}$-formulas on a Kripke $\mathcal{L}$-frame. -/
@[simp] def evalFormula (X : KripkeLFrame W) (V : P → Set W) : NDModalFormula P → Set W
  | .bot => ∅ | .top => Set.univ | .var p => V p
  | .inf φ ψ => evalFormula X V φ ∩ evalFormula X V ψ
  | .sup φ ψ => evalFormula X V φ ∪ evalFormula X V ψ
  | .box φ => X.relBox.core (evalFormula X V φ) | .dia φ => X.relDia.preimage (evalFormula X V φ)

/-- Standard powerset evaluation of $\mathcal{L}^*$-formulas on a Kripke $\mathcal{L}$-frame. -/
@[simp] def evalStarFormula (X : KripkeLFrame W) (V : P → Set W) : NDModalStarFormula P → Set W
  | .bot => ∅ | .top => Set.univ | .var p => V p
  | .inf φ ψ => evalStarFormula X V φ ∩ evalStarFormula X V ψ
  | .sup φ ψ => evalStarFormula X V φ ∪ evalStarFormula X V ψ
  | .box φ => X.relBox.core (evalStarFormula X V φ)
  | .dia φ => X.relDia.preimage (evalStarFormula X V φ)
  | .blackBox φ => X.relBlackBox.core (evalStarFormula X V φ)
  | .blackDia φ => X.relBlackDia.preimage (evalStarFormula X V φ)

@[simp] lemma evalStarFormula_toStar (X : KripkeLFrame W) (V : P → Set W) (φ : NDModalFormula P) :
    X.evalStarFormula V φ.toStar = X.evalFormula V φ := by induction φ <;> simp_all

/-- Validity of an $\mathcal{L}$-sequent on a Kripke $\mathcal{L}$-frame. -/
def ValidSequent (X : KripkeLFrame W) (φ ψ : NDModalFormula P) : Prop :=
  ∀ V : P → Set W, X.evalFormula V φ ⊆ X.evalFormula V ψ

@[simp] lemma validSequent_iff (X : KripkeLFrame W) (φ ψ : NDModalFormula P) :
    X.ValidSequent φ ψ ↔ ∀ V : P → Set W, X.evalFormula V φ ⊆ X.evalFormula V ψ := Iff.rfl

/-- Validity of an $\mathcal{L}^*$-sequent on a Kripke $\mathcal{L}$-frame. -/
def ValidStarSequent (X : KripkeLFrame W) (φ ψ : NDModalStarFormula P) : Prop :=
  ∀ V : P → Set W, X.evalStarFormula V φ ⊆ X.evalStarFormula V ψ

@[simp] lemma validStarSequent_iff (X : KripkeLFrame W) (φ ψ : NDModalStarFormula P) :
    X.ValidStarSequent φ ψ ↔ ∀ V : P → Set W, X.evalStarFormula V φ ⊆ X.evalStarFormula V ψ :=
  Iff.rfl
end KripkeLFrame

namespace GraphBasedFrame
open ReflexiveGraph
section KripkeEquivalence
variable {W P : Type*} (X : KripkeLFrame W)

@[simp] lemma ofKripkeLFrame_relBlackDia : (ofKripkeLFrame X).relBlackDia = X.relBlackDia := rfl
@[simp] lemma ofKripkeLFrame_relBlackBox : (ofKripkeLFrame X).relBlackBox = X.relBlackBox := rfl

lemma discreteConceptOrderIso_blackBoxConcept_ofKripkeLFrame
    (c : (ofKripkeLFrame X).ConceptLattice) :
    discreteConceptOrderIso W ((ofKripkeLFrame X).blackBoxConcept c) =
      X.relBlackBox.core (discreteConceptOrderIso W c) :=
  discreteConceptOrderIso_boxConcept_ofKripkeLFrame ⟨X.relBlackDia, X.relBlackBox⟩ c

lemma discreteConceptOrderIso_blackDiaConcept_ofKripkeLFrame
    (c : (ofKripkeLFrame X).ConceptLattice) :
    discreteConceptOrderIso W ((ofKripkeLFrame X).blackDiaConcept c) =
      X.relBlackDia.preimage (discreteConceptOrderIso W c) :=
  discreteConceptOrderIso_diaConcept_ofKripkeLFrame ⟨X.relBlackDia, X.relBlackBox⟩ c

lemma discreteConceptOrderIso_evalStarFormula_ofKripkeLFrame
    (V : P → (ofKripkeLFrame X).ConceptLattice) (φ : NDModalStarFormula P) :
    discreteConceptOrderIso W ((GraphBasedModel.mk (ofKripkeLFrame X) V).evalStarFormula φ) =
      X.evalStarFormula (fun p ↦ discreteConceptOrderIso W (V p)) φ := by
  induction φ with
  | bot => exact (discreteConceptOrderIso W).map_bot
  | top | var _ => rfl
  | inf _ _ ih₁ ih₂ =>
      exact ((discreteConceptOrderIso W).map_inf _ _).trans (congrArg₂ (· ∩ ·) ih₁ ih₂)
  | sup _ _ ih₁ ih₂ =>
      exact ((discreteConceptOrderIso W).map_sup _ _).trans (congrArg₂ (· ∪ ·) ih₁ ih₂)
  | box _ ih => exact (discreteConceptOrderIso_boxConcept_ofKripkeLFrame X _).trans (congrArg _ ih)
  | dia _ ih => exact (discreteConceptOrderIso_diaConcept_ofKripkeLFrame X _).trans (congrArg _ ih)
  | blackBox _ ih =>
      exact (discreteConceptOrderIso_blackBoxConcept_ofKripkeLFrame X _).trans (congrArg _ ih)
  | blackDia _ ih =>
      exact (discreteConceptOrderIso_blackDiaConcept_ofKripkeLFrame X _).trans (congrArg _ ih)

lemma discreteConceptOrderIso_evalFormula_ofKripkeLFrame
    (V : P → (ofKripkeLFrame X).ConceptLattice) (φ : NDModalFormula P) :
    discreteConceptOrderIso W ((GraphBasedModel.mk (ofKripkeLFrame X) V).evalFormula φ) =
      X.evalFormula (fun p ↦ discreteConceptOrderIso W (V p)) φ := by
  simpa only [← GraphBasedModel.evalStarFormula_toStar, ← KripkeLFrame.evalStarFormula_toStar] using
    discreteConceptOrderIso_evalStarFormula_ofKripkeLFrame X V φ.toStar

/-- Equivalence $\mathbb{F}_{\mathbb{X}} \models \varphi \vdash \psi \iff \mathbb{X} \models
\varphi \vdash \psi$ for $\mathcal{L}^*$-sequents. -/
theorem validStarSequent_ofKripkeLFrame_iff (φ ψ : NDModalStarFormula P) :
    (ofKripkeLFrame X).ValidStarSequent φ ψ ↔ X.ValidStarSequent φ ψ := by
  rw [validStarSequent_iff_forall_evalStarFormula_le, KripkeLFrame.ValidStarSequent]
  refine ⟨fun h V ↦ ?_, fun h V ↦ (discreteConceptOrderIso W).le_iff_le.mp ?_⟩
  · let V' : P → (ofKripkeLFrame X).ConceptLattice :=
      fun p ↦ (discreteConceptOrderIso W).symm (V p)
    have h₁ := (discreteConceptOrderIso W).le_iff_le.mpr (h V')
    rw [discreteConceptOrderIso_evalStarFormula_ofKripkeLFrame X V' φ,
      discreteConceptOrderIso_evalStarFormula_ofKripkeLFrame X V' ψ] at h₁
    have hV : (fun p ↦ discreteConceptOrderIso W (V' p)) = V :=
      funext fun p ↦ (discreteConceptOrderIso W).apply_symm_apply (V p)
    rwa [hV] at h₁
  · rw [discreteConceptOrderIso_evalStarFormula_ofKripkeLFrame X V φ,
      discreteConceptOrderIso_evalStarFormula_ofKripkeLFrame X V ψ]
    exact h _

/-- Complex-algebra validity equivalence $\mathbb{F}_{\mathbb{X}} \models \varphi \vdash \psi \iff
\mathbb{X} \models \varphi \vdash \psi$ for $\mathcal{L}$-sequents. -/
theorem validSequent_ofKripkeLFrame_iff (φ ψ : NDModalFormula P) :
    (ofKripkeLFrame X).ValidSequent φ ψ ↔ X.ValidSequent φ ψ := by
  simpa only [ValidSequent, ValidStarSequent, GraphBasedModel.ValidSequent,
    GraphBasedModel.ValidStarSequent, KripkeLFrame.ValidSequent, KripkeLFrame.ValidStarSequent,
    KripkeLFrame.evalStarFormula_toStar] using
    validStarSequent_ofKripkeLFrame_iff X φ.toStar ψ.toStar
end KripkeEquivalence
end GraphBasedFrame

end Papers.arxiv_2403_14026
