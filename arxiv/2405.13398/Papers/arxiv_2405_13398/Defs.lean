module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Agent-Knowledge Logic for
   Alternative Epistemic Logic", arXiv:2405.13398, https://arxiv.org/abs/2405.13398, DOI:
   https://doi.org/10.4204/EPTCS.415.10. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.NeighborhoodModal.Semantics

/-!
# Definitions for Agent-Knowledge Logic and Its Parent Logics

This module formalizes the syntax, semantics, and basic semantic properties from Sections 2 and 3
of Yuki Nishimura, *Agent-Knowledge Logic for Alternative Epistemic Logic* (arXiv:2405.13398,
EPTCS 415, 2024, pp. 77–92):

- **Section 2.1 (Epistemic Logic)**: formulas `ELFormula` (Definition 2.1), Kripke models
  `ELModel` extending `MultiModal.KripkeFrame` (Definition 2.2), satisfaction (Definition 2.3),
  and validity `ValidEL` (Definition 2.4).
- **Section 2.2 (Facebook Logic)**: formulas `FBFormula`, epistemic social network models
  `FBModel`, satisfaction, and the Section 3.2 counterexample showing that `@_n K p → p` fails in
  Facebook logic even when epistemic relations are equivalence relations.
- **Section 2.3 (Logic of Hide and Seek Game)**: formulas `LHSFormula`, models `LHSModel`, and
  satisfaction.
- **Section 3 (Agent-Knowledge Logic)**: formulas `AKFormula` (Definition 3.1), AK models
  `AKModel` (Definition 3.2), satisfaction (Definition 3.3), validity `ValidAK` (Definition 3.4),
  the validity of the Andy inference from Section 3.2, and Proposition 3.5.
-/

namespace Papers.arxiv_2405_13398

public section

universe u v uA uK w wA wK

/-! ### Section 2.1: Epistemic Logic -/

/-- Formulas of epistemic logic $\mathcal{L}_{\mathrm{EL}}$ over agents `Agent` and propositional
variables `PropVar` (Definition 2.1, `main.tex:124-131`). -/
inductive ELFormula (Agent : Type u) (PropVar : Type v) : Type (max u v)
  /-- Atomic proposition $p \in \mathbf{Prop}$. -/
  | var (p : PropVar) : ELFormula Agent PropVar
  /-- Negation $\neg \varphi$. -/
  | neg (φ : ELFormula Agent PropVar) : ELFormula Agent PropVar
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : ELFormula Agent PropVar) : ELFormula Agent PropVar
  /-- Knowledge modality $K_i \varphi$ for $i \in \mathbf{A}$. -/
  | know (i : Agent) (φ : ELFormula Agent PropVar) : ELFormula Agent PropVar
  deriving DecidableEq

namespace ELFormula

variable {Agent : Type u} {PropVar : Type v}

/-- Derived disjunction $\varphi \lor \psi := \neg(\neg \varphi \land \neg \psi)$. -/
def or (φ ψ : ELFormula Agent PropVar) : ELFormula Agent PropVar :=
  .neg (.and (.neg φ) (.neg ψ))

/-- Unfolding lemma for `ELFormula.or`. -/
lemma or_def (φ ψ : ELFormula Agent PropVar) :
    φ.or ψ = .neg (.and (.neg φ) (.neg ψ)) := by rfl

/-- Derived material implication $\varphi \to \psi := \neg(\varphi \land \neg \psi)$. -/
def imp (φ ψ : ELFormula Agent PropVar) : ELFormula Agent PropVar :=
  .neg (.and φ (.neg ψ))

/-- Unfolding lemma for `ELFormula.imp`. -/
lemma imp_def (φ ψ : ELFormula Agent PropVar) :
    φ.imp ψ = .neg (.and φ (.neg ψ)) := by rfl

/-- Canonical embedding of epistemic formulas into `MultiModal.Formula`. -/
def toMultiModal : ELFormula Agent PropVar → MultiModal.Formula Agent PropVar
  | .var p => .var p
  | .neg φ => .neg φ.toMultiModal
  | .and φ ψ => .and φ.toMultiModal ψ.toMultiModal
  | .know i φ => .box i φ.toMultiModal

@[simp] theorem toMultiModal_var (p : PropVar) :
    (var p : ELFormula Agent PropVar).toMultiModal = .var p := by rfl
@[simp] theorem toMultiModal_neg (φ : ELFormula Agent PropVar) :
    φ.neg.toMultiModal = φ.toMultiModal.neg := by rfl
@[simp] theorem toMultiModal_and (φ ψ : ELFormula Agent PropVar) :
    (φ.and ψ).toMultiModal = φ.toMultiModal.and ψ.toMultiModal := by rfl
@[simp] theorem toMultiModal_know (i : Agent) (φ : ELFormula Agent PropVar) :
    (know i φ).toMultiModal = .box i φ.toMultiModal := by rfl

end ELFormula

/-- A Kripke model for epistemic logic (EL model) $\mathcal{M}_{\mathrm{EL}} = (W, (R_i)_{i \in
\mathbf{A}}, V)$ extending the canonical `MultiModal.KripkeFrame` with an atomic valuation
(Definition 2.2, `main.tex:135-142`). -/
structure ELModel (Agent : Type u) (PropVar : Type v)
    extends MultiModal.KripkeFrame.{u, w} Agent where
  /-- Valuation $V : \mathbf{Prop} \to \mathcal{P}(W)$. -/
  val : PropVar → Set World

namespace ELModel

variable {Agent : Type u} {PropVar : Type v}

/-- Satisfaction relation $\mathcal{M}_{\mathrm{EL}}, w \models \varphi$ for epistemic logic
(Definition 2.3, `main.tex:144-152`). -/
def Satisfies (M : ELModel.{u, v, w} Agent PropVar) :
    M.World → ELFormula Agent PropVar → Prop
  | w, .var p => w ∈ M.val p
  | w, .neg φ => ¬ M.Satisfies w φ
  | w, .and φ ψ => M.Satisfies w φ ∧ M.Satisfies w ψ
  | w, .know i φ => ∀ v : M.World, (w, v) ∈ M.rel i → M.Satisfies v φ

@[simp] theorem satisfies_var (M : ELModel.{u, v, w} Agent PropVar) (w : M.World) (p : PropVar) :
    M.Satisfies w (.var p) ↔ w ∈ M.val p := by rfl

@[simp] theorem satisfies_neg (M : ELModel.{u, v, w} Agent PropVar) (w : M.World)
    (φ : ELFormula Agent PropVar) :
    M.Satisfies w (.neg φ) ↔ ¬ M.Satisfies w φ := by rfl

@[simp] theorem satisfies_and (M : ELModel.{u, v, w} Agent PropVar) (w : M.World)
    (φ ψ : ELFormula Agent PropVar) :
    M.Satisfies w (.and φ ψ) ↔ M.Satisfies w φ ∧ M.Satisfies w ψ := by rfl

@[simp] theorem satisfies_know (M : ELModel.{u, v, w} Agent PropVar) (w : M.World)
    (i : Agent) (φ : ELFormula Agent PropVar) :
    M.Satisfies w (.know i φ) ↔ ∀ v : M.World, (w, v) ∈ M.rel i → M.Satisfies v φ := by rfl

@[simp] theorem satisfies_or (M : ELModel.{u, v, w} Agent PropVar) (w : M.World)
    (φ ψ : ELFormula Agent PropVar) :
    M.Satisfies w (φ.or ψ) ↔ M.Satisfies w φ ∨ M.Satisfies w ψ := by
  simp only [ELFormula.or_def, satisfies_neg, satisfies_and]
  tauto

@[simp] theorem satisfies_imp (M : ELModel.{u, v, w} Agent PropVar) (w : M.World)
    (φ ψ : ELFormula Agent PropVar) :
    M.Satisfies w (φ.imp ψ) ↔ (M.Satisfies w φ → M.Satisfies w ψ) := by
  simp only [ELFormula.imp_def, satisfies_neg, satisfies_and]
  tauto

/-- Satisfaction in an `ELModel` coincides with `MultiModal.Formula.KripkeSatisfies` on the
underlying `MultiModal.KripkeFrame`. -/
theorem satisfies_iff_multiModal (M : ELModel.{u, v, w} Agent PropVar) (w : M.World)
    (φ : ELFormula Agent PropVar) :
    M.Satisfies w φ ↔ φ.toMultiModal.KripkeSatisfies M.rel M.val w := by
  induction φ generalizing w with
  | var p => simp
  | neg φ ih => simp [ih]
  | and φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | know i φ ih =>
    simp only [satisfies_know, ELFormula.toMultiModal_know, MultiModal.Formula.kripkeSatisfies_box]
    exact forall₂_congr fun v _ => ih v

end ELModel

/-- Validity $\models_{\mathrm{EL}} \varphi$ with respect to the class of all EL models in
world universe `w` (Definition 2.4, `main.tex:156-158`). -/
def ValidEL {Agent : Type u} {PropVar : Type v} (φ : ELFormula Agent PropVar) : Prop :=
  ∀ (M : ELModel.{u, v, w} Agent PropVar) (w : M.World), M.Satisfies w φ

/-- Unfolding lemma for `ValidEL`. -/
lemma validEL_def {Agent : Type u} {PropVar : Type v} (φ : ELFormula Agent PropVar) :
    ValidEL.{u, v, w} φ =
      ∀ (M : ELModel.{u, v, w} Agent PropVar) (w : M.World), M.Satisfies w φ := by rfl

@[simp] theorem validEL_iff {Agent : Type u} {PropVar : Type v} (φ : ELFormula Agent PropVar) :
    ValidEL.{u, v, w} φ ↔
      ∀ (M : ELModel.{u, v, w} Agent PropVar) (w : M.World), M.Satisfies w φ := by rfl

/-! ### Section 2.2: Facebook Logic -/

/-- Formulas of Facebook logic over propositional variables `PropVar` and agent nominals `Nom`
(`main.tex:170-174`). -/
inductive FBFormula (PropVar : Type u) (Nom : Type v) : Type (max u v)
  /-- Personal proposition $p \in \mathbf{Prop}$. -/
  | var (p : PropVar) : FBFormula PropVar Nom
  /-- Agent nominal $n \in \mathbf{Nom}$. -/
  | nom (n : Nom) : FBFormula PropVar Nom
  /-- Negation $\neg \varphi$. -/
  | neg (φ : FBFormula PropVar Nom) : FBFormula PropVar Nom
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : FBFormula PropVar Nom) : FBFormula PropVar Nom
  /-- Epistemic modality $K \varphi$. -/
  | know (φ : FBFormula PropVar Nom) : FBFormula PropVar Nom
  /-- Friendship modality $F \varphi$. -/
  | friend (φ : FBFormula PropVar Nom) : FBFormula PropVar Nom
  /-- Satisfaction operator $@_n \varphi$. -/
  | atNom (n : Nom) (φ : FBFormula PropVar Nom) : FBFormula PropVar Nom
  deriving DecidableEq

namespace FBFormula

variable {PropVar : Type u} {Nom : Type v}

/-- Derived material implication $\varphi \to \psi$. -/
def imp (φ ψ : FBFormula PropVar Nom) : FBFormula PropVar Nom :=
  .neg (.and φ (.neg ψ))

/-- Unfolding lemma for `FBFormula.imp`. -/
lemma imp_def (φ ψ : FBFormula PropVar Nom) :
    φ.imp ψ = .neg (.and φ (.neg ψ)) := by rfl

/-- Dual epistemic modality $\langle K \rangle \varphi := \neg K \neg \varphi$. -/
def diaK (φ : FBFormula PropVar Nom) : FBFormula PropVar Nom :=
  .neg (.know (.neg φ))

/-- Dual friendship modality $\langle F \rangle \varphi := \neg F \neg \varphi$. -/
def diaF (φ : FBFormula PropVar Nom) : FBFormula PropVar Nom :=
  .neg (.friend (.neg φ))

end FBFormula

/-- Epistemic social network model $(W, A, (\sim_a)_{a \in A}, (\asymp_w)_{w \in W}, V)$ for
Facebook logic (`main.tex:176-183`). -/
structure FBModel (PropVar : Type u) (Nom : Type v) where
  /-- Set of epistemic alternatives $W$. -/
  World : Type wK
  /-- Set of agents $A$. -/
  Agent : Type wA
  /-- Epistemic equivalence relation $\sim_a$ on $W$ for each agent $a \in A$. -/
  epistemic : Agent → SetRel World World
  /-- Each $\sim_a$ is an equivalence relation. -/
  epistemic_equiv : ∀ a : Agent, Equivalence (fun w v => (w, v) ∈ epistemic a)
  /-- Irreflexive symmetric friendship relation $\asymp_w$ on $A$ for each $w \in W$. -/
  friendship : World → SetRel Agent Agent
  /-- Each $\asymp_w$ is irreflexive. -/
  friendship_irrefl : ∀ (w : World) (a : Agent), (a, a) ∉ friendship w
  /-- Each $\asymp_w$ is symmetric. -/
  friendship_symm : ∀ (w : World) {a b : Agent}, (a, b) ∈ friendship w → (b, a) ∈ friendship w
  /-- Propositional valuation $V : \mathbf{Prop} \to \mathcal{P}(W \times A)$. -/
  val : PropVar → Set (World × Agent)
  /-- Nominal denotation $n^V \in A$ (representing $V(n) = W \times \{n^V\}$). -/
  nomVal : Nom → Agent

namespace FBModel

variable {PropVar : Type u} {Nom : Type v}

/-- Satisfaction relation $\mathcal{M}, w, a \models \varphi$ for Facebook logic
(`main.tex:186-193`). -/
def Satisfies (M : FBModel.{u, v, wA, wK} PropVar Nom) :
    M.World → M.Agent → FBFormula PropVar Nom → Prop
  | w, a, .var p => (w, a) ∈ M.val p
  | _, a, .nom n => M.nomVal n = a
  | w, a, .neg φ => ¬ M.Satisfies w a φ
  | w, a, .and φ ψ => M.Satisfies w a φ ∧ M.Satisfies w a ψ
  | w, a, .know φ => ∀ v : M.World, (w, v) ∈ M.epistemic a → M.Satisfies v a φ
  | w, a, .friend φ => ∀ b : M.Agent, (a, b) ∈ M.friendship w → M.Satisfies w b φ
  | w, _, .atNom n φ => M.Satisfies w (M.nomVal n) φ

@[simp] theorem satisfies_var (M : FBModel.{u, v, wA, wK} PropVar Nom) (w : M.World) (a : M.Agent)
    (p : PropVar) : M.Satisfies w a (.var p) ↔ (w, a) ∈ M.val p := by rfl

@[simp] theorem satisfies_nom (M : FBModel.{u, v, wA, wK} PropVar Nom) (w : M.World) (a : M.Agent)
    (n : Nom) : M.Satisfies w a (.nom n) ↔ M.nomVal n = a := by rfl

@[simp] theorem satisfies_neg (M : FBModel.{u, v, wA, wK} PropVar Nom) (w : M.World) (a : M.Agent)
    (φ : FBFormula PropVar Nom) : M.Satisfies w a (.neg φ) ↔ ¬ M.Satisfies w a φ := by rfl

@[simp] theorem satisfies_and (M : FBModel.{u, v, wA, wK} PropVar Nom) (w : M.World) (a : M.Agent)
    (φ ψ : FBFormula PropVar Nom) :
    M.Satisfies w a (.and φ ψ) ↔ M.Satisfies w a φ ∧ M.Satisfies w a ψ := by rfl

@[simp] theorem satisfies_know (M : FBModel.{u, v, wA, wK} PropVar Nom) (w : M.World) (a : M.Agent)
    (φ : FBFormula PropVar Nom) :
    M.Satisfies w a (.know φ) ↔ ∀ v : M.World, (w, v) ∈ M.epistemic a → M.Satisfies v a φ := by rfl

@[simp] theorem satisfies_friend (M : FBModel.{u, v, wA, wK} PropVar Nom) (w : M.World)
    (a : M.Agent) (φ : FBFormula PropVar Nom) :
    M.Satisfies w a (.friend φ) ↔
      ∀ b : M.Agent, (a, b) ∈ M.friendship w → M.Satisfies w b φ := by rfl

@[simp] theorem satisfies_atNom (M : FBModel.{u, v, wA, wK} PropVar Nom) (w : M.World)
    (a : M.Agent) (n : Nom) (φ : FBFormula PropVar Nom) :
    M.Satisfies w a (.atNom n φ) ↔ M.Satisfies w (M.nomVal n) φ := by rfl

@[simp] theorem satisfies_imp (M : FBModel.{u, v, wA, wK} PropVar Nom) (w : M.World) (a : M.Agent)
    (φ ψ : FBFormula PropVar Nom) :
    M.Satisfies w a (φ.imp ψ) ↔ (M.Satisfies w a φ → M.Satisfies w a ψ) := by
  simp only [FBFormula.imp_def, M.satisfies_neg, M.satisfies_and]
  tauto

end FBModel

/-- Section 3.2 counterexample (`main.tex:329-338`): in Facebook logic, $@_n K p \to p$ is not
valid (with $W = \{0, 1\}$, $A = \{0, 1\}$, $\sim_a = W \times W$, $\asymp_w = \emptyset$,
$V(p) = \{(0, 1), (1, 1)\}$, and $n^V = 1$). -/
theorem exists_fbModel_not_atNom_know_imp_var {PropVar : Type u} {Nom : Type v}
    (p : PropVar) (n : Nom) :
    ∃ (M : FBModel.{u, v, 0, 0} PropVar Nom) (w : M.World) (a : M.Agent),
      ¬ M.Satisfies w a ((FBFormula.atNom n (.know (.var p))).imp (.var p)) := by
  let M : FBModel.{u, v, 0, 0} PropVar Nom :=
    { World := Fin 2
      Agent := Fin 2
      epistemic := fun _ => Set.univ
      epistemic_equiv := fun _ => ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
      friendship := fun _ => ∅
      friendship_irrefl := fun _ _ h => h
      friendship_symm := fun _ _ _ h => h
      val := fun _ => {(0, 1), (1, 1)}
      nomVal := fun _ => 1 }
  refine ⟨M, 0, 0, ?_⟩
  simp only [FBModel.satisfies_imp, FBModel.satisfies_atNom, FBModel.satisfies_know,
    FBModel.satisfies_var, not_imp]
  constructor
  · intro v _
    match v with
    | ⟨0, _⟩ => simp [M]
    | ⟨1, _⟩ => simp [M]
  · simp [M]

/-! ### Section 2.3: Logic of Hide and Seek Game (LHS) -/

/-- Formulas of the Logic of Hide and Seek Game (`main.tex:216-219`). -/
inductive LHSFormula (PropH : Type u) (PropS : Type v) : Type (max u v)
  /-- Hider proposition $p_H \in \mathbf{Prop}_H$. -/
  | varH (p : PropH) : LHSFormula PropH PropS
  /-- Seeker proposition $p_S \in \mathbf{Prop}_S$. -/
  | varS (p : PropS) : LHSFormula PropH PropS
  /-- Coincidence atom $I$ ("I find you!"). -/
  | find : LHSFormula PropH PropS
  /-- Negation $\neg \varphi$. -/
  | neg (φ : LHSFormula PropH PropS) : LHSFormula PropH PropS
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : LHSFormula PropH PropS) : LHSFormula PropH PropS
  /-- Hider possibility $\Diamond_H \varphi$. -/
  | diaH (φ : LHSFormula PropH PropS) : LHSFormula PropH PropS
  /-- Seeker possibility $\Diamond_S \varphi$. -/
  | diaS (φ : LHSFormula PropH PropS) : LHSFormula PropH PropS
  deriving DecidableEq

/-- Kripke model $(W, R, V_H, V_S)$ for the Logic of Hide and Seek Game (`main.tex:214-228`). -/
structure LHSModel (PropH : Type u) (PropS : Type v) where
  /-- Board positions $W$. -/
  World : Type w
  /-- Move relation $R$ on $W$. -/
  rel : SetRel World World
  /-- Valuation for hider propositions. -/
  valH : PropH → Set World
  /-- Valuation for seeker propositions. -/
  valS : PropS → Set World

namespace LHSModel

/-- Satisfaction relation $\mathcal{M}, x, y \models \varphi$ for LHS (`main.tex:221-228`). -/
def Satisfies {PropH : Type u} {PropS : Type v} (M : LHSModel.{u, v, w} PropH PropS) :
    M.World → M.World → LHSFormula PropH PropS → Prop
  | x, _, .varH p => x ∈ M.valH p
  | _, y, .varS p => y ∈ M.valS p
  | x, y, .find => x = y
  | x, y, .neg φ => ¬ M.Satisfies x y φ
  | x, y, .and φ ψ => M.Satisfies x y φ ∧ M.Satisfies x y ψ
  | x, y, .diaH φ => ∃ x' : M.World, (x, x') ∈ M.rel ∧ M.Satisfies x' y φ
  | x, y, .diaS φ => ∃ y' : M.World, (y, y') ∈ M.rel ∧ M.Satisfies x y' φ

@[simp] theorem satisfies_varH {PropH : Type u} {PropS : Type v}
    (M : LHSModel.{u, v, w} PropH PropS) (x y : M.World) (p : PropH) :
    M.Satisfies x y (.varH p) ↔ x ∈ M.valH p := by rfl

@[simp] theorem satisfies_varS {PropH : Type u} {PropS : Type v}
    (M : LHSModel.{u, v, w} PropH PropS) (x y : M.World) (p : PropS) :
    M.Satisfies x y (.varS p) ↔ y ∈ M.valS p := by rfl

@[simp] theorem satisfies_find {PropH : Type u} {PropS : Type v}
    (M : LHSModel.{u, v, w} PropH PropS) (x y : M.World) :
    M.Satisfies x y .find ↔ x = y := by rfl

@[simp] theorem satisfies_neg {PropH : Type u} {PropS : Type v}
    (M : LHSModel.{u, v, w} PropH PropS) (x y : M.World) (φ : LHSFormula PropH PropS) :
    M.Satisfies x y (.neg φ) ↔ ¬ M.Satisfies x y φ := by rfl

@[simp] theorem satisfies_and {PropH : Type u} {PropS : Type v}
    (M : LHSModel.{u, v, w} PropH PropS) (x y : M.World) (φ ψ : LHSFormula PropH PropS) :
    M.Satisfies x y (.and φ ψ) ↔ M.Satisfies x y φ ∧ M.Satisfies x y ψ := by rfl

@[simp] theorem satisfies_diaH {PropH : Type u} {PropS : Type v}
    (M : LHSModel.{u, v, w} PropH PropS) (x y : M.World) (φ : LHSFormula PropH PropS) :
    M.Satisfies x y (.diaH φ) ↔ ∃ x' : M.World, (x, x') ∈ M.rel ∧ M.Satisfies x' y φ := by rfl

@[simp] theorem satisfies_diaS {PropH : Type u} {PropS : Type v}
    (M : LHSModel.{u, v, w} PropH PropS) (x y : M.World) (φ : LHSFormula PropH PropS) :
    M.Satisfies x y (.diaS φ) ↔ ∃ y' : M.World, (y, y') ∈ M.rel ∧ M.Satisfies x y' φ := by rfl

end LHSModel

/-! ### Section 3: Agent-Knowledge Logic -/

/-- Formulas of agent-knowledge logic $\mathcal{L}_{\mathrm{AK}}$ over the four disjoint types
`PropA` ($\mathbf{Prop}_A$), `PropK` ($\mathbf{Prop}_K$), `NomA` ($\mathbf{Nom}_A$), and
`NomK` ($\mathbf{Nom}_K$) (Definition 3.1, `main.tex:240-246`). -/
inductive AKFormula (PropA : Type u) (PropK : Type v) (NomA : Type uA) (NomK : Type uK) :
    Type (max u v uA uK)
  /-- Agent-dependent proposition $p_A \in \mathbf{Prop}_A$. -/
  | varA (p : PropA) : AKFormula PropA PropK NomA NomK
  /-- Agent-free (knowledge) proposition $p_K \in \mathbf{Prop}_K$. -/
  | varK (p : PropK) : AKFormula PropA PropK NomA NomK
  /-- Agent nominal $a \in \mathbf{Nom}_A$. -/
  | nomA (a : NomA) : AKFormula PropA PropK NomA NomK
  /-- Epistemic-alternative nominal $k \in \mathbf{Nom}_K$. -/
  | nomK (k : NomK) : AKFormula PropA PropK NomA NomK
  /-- Negation $\neg \varphi$. -/
  | neg (φ : AKFormula PropA PropK NomA NomK) : AKFormula PropA PropK NomA NomK
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : AKFormula PropA PropK NomA NomK) : AKFormula PropA PropK NomA NomK
  /-- Agent-relation necessity $\Box_A \varphi$. -/
  | boxA (φ : AKFormula PropA PropK NomA NomK) : AKFormula PropA PropK NomA NomK
  /-- Epistemic necessity $\Box_K \varphi$. -/
  | boxK (φ : AKFormula PropA PropK NomA NomK) : AKFormula PropA PropK NomA NomK
  /-- Agent satisfaction operator $@_a \varphi$. -/
  | atA (a : NomA) (φ : AKFormula PropA PropK NomA NomK) : AKFormula PropA PropK NomA NomK
  /-- Epistemic-alternative satisfaction operator $@_k \varphi$. -/
  | atK (k : NomK) (φ : AKFormula PropA PropK NomA NomK) : AKFormula PropA PropK NomA NomK
  deriving DecidableEq

namespace AKFormula

variable {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}

/-- Derived disjunction $\varphi \lor \psi := \neg(\neg \varphi \land \neg \psi)$. -/
def or (φ ψ : AKFormula PropA PropK NomA NomK) : AKFormula PropA PropK NomA NomK :=
  .neg (.and (.neg φ) (.neg ψ))

/-- Unfolding lemma for `AKFormula.or`. -/
lemma or_def (φ ψ : AKFormula PropA PropK NomA NomK) :
    φ.or ψ = .neg (.and (.neg φ) (.neg ψ)) := by rfl

/-- Derived material implication $\varphi \to \psi := \neg(\varphi \land \neg \psi)$. -/
def imp (φ ψ : AKFormula PropA PropK NomA NomK) : AKFormula PropA PropK NomA NomK :=
  .neg (.and φ (.neg ψ))

/-- Unfolding lemma for `AKFormula.imp`. -/
lemma imp_def (φ ψ : AKFormula PropA PropK NomA NomK) :
    φ.imp ψ = .neg (.and φ (.neg ψ)) := by rfl

/-- Derived agent-relation possibility $\Diamond_A \varphi := \neg \Box_A \neg \varphi$. -/
def diaA (φ : AKFormula PropA PropK NomA NomK) : AKFormula PropA PropK NomA NomK :=
  .neg (.boxA (.neg φ))

/-- Unfolding lemma for `AKFormula.diaA`. -/
lemma diaA_def (φ : AKFormula PropA PropK NomA NomK) :
    φ.diaA = .neg (.boxA (.neg φ)) := by rfl

/-- Derived epistemic possibility $\Diamond_K \varphi := \neg \Box_K \neg \varphi$. -/
def diaK (φ : AKFormula PropA PropK NomA NomK) : AKFormula PropA PropK NomA NomK :=
  .neg (.boxK (.neg φ))

/-- Unfolding lemma for `AKFormula.diaK`. -/
lemma diaK_def (φ : AKFormula PropA PropK NomA NomK) :
    φ.diaK = .neg (.boxK (.neg φ)) := by rfl

/-- Whether an agent nominal `a` occurs in an `AKFormula`. -/
def nomAOccurs (a : NomA) : AKFormula PropA PropK NomA NomK → Prop
  | .varA _ => False
  | .varK _ => False
  | .nomA b => a = b
  | .nomK _ => False
  | .neg φ => nomAOccurs a φ
  | .and φ ψ => nomAOccurs a φ ∨ nomAOccurs a ψ
  | .boxA φ => nomAOccurs a φ
  | .boxK φ => nomAOccurs a φ
  | .atA b φ => a = b ∨ nomAOccurs a φ
  | .atK _ φ => nomAOccurs a φ

@[simp] theorem nomAOccurs_varA (a : NomA) (p : PropA) :
    (varA p : AKFormula PropA PropK NomA NomK).nomAOccurs a ↔ False := by rfl
@[simp] theorem nomAOccurs_varK (a : NomA) (p : PropK) :
    (varK p : AKFormula PropA PropK NomA NomK).nomAOccurs a ↔ False := by rfl
@[simp] theorem nomAOccurs_nomA (a b : NomA) :
    (nomA b : AKFormula PropA PropK NomA NomK).nomAOccurs a ↔ a = b := by rfl
@[simp] theorem nomAOccurs_nomK (a : NomA) (k : NomK) :
    (nomK k : AKFormula PropA PropK NomA NomK).nomAOccurs a ↔ False := by rfl
@[simp] theorem nomAOccurs_neg (a : NomA) (φ : AKFormula PropA PropK NomA NomK) :
    φ.neg.nomAOccurs a ↔ φ.nomAOccurs a := by rfl
@[simp] theorem nomAOccurs_and (a : NomA) (φ ψ : AKFormula PropA PropK NomA NomK) :
    (φ.and ψ).nomAOccurs a ↔ φ.nomAOccurs a ∨ ψ.nomAOccurs a := by rfl
@[simp] theorem nomAOccurs_boxA (a : NomA) (φ : AKFormula PropA PropK NomA NomK) :
    φ.boxA.nomAOccurs a ↔ φ.nomAOccurs a := by rfl
@[simp] theorem nomAOccurs_boxK (a : NomA) (φ : AKFormula PropA PropK NomA NomK) :
    φ.boxK.nomAOccurs a ↔ φ.nomAOccurs a := by rfl
@[simp] theorem nomAOccurs_atA (a b : NomA) (φ : AKFormula PropA PropK NomA NomK) :
    (atA b φ).nomAOccurs a ↔ a = b ∨ φ.nomAOccurs a := by rfl
@[simp] theorem nomAOccurs_atK (a : NomA) (k : NomK) (φ : AKFormula PropA PropK NomA NomK) :
    (atK k φ).nomAOccurs a ↔ φ.nomAOccurs a := by rfl

/-- Whether an epistemic-alternative nominal `k` occurs in an `AKFormula`. -/
def nomKOccurs (k : NomK) : AKFormula PropA PropK NomA NomK → Prop
  | .varA _ => False
  | .varK _ => False
  | .nomA _ => False
  | .nomK l => k = l
  | .neg φ => nomKOccurs k φ
  | .and φ ψ => nomKOccurs k φ ∨ nomKOccurs k ψ
  | .boxA φ => nomKOccurs k φ
  | .boxK φ => nomKOccurs k φ
  | .atA _ φ => nomKOccurs k φ
  | .atK l φ => k = l ∨ nomKOccurs k φ

@[simp] theorem nomKOccurs_varA (k : NomK) (p : PropA) :
    (varA p : AKFormula PropA PropK NomA NomK).nomKOccurs k ↔ False := by rfl
@[simp] theorem nomKOccurs_varK (k : NomK) (p : PropK) :
    (varK p : AKFormula PropA PropK NomA NomK).nomKOccurs k ↔ False := by rfl
@[simp] theorem nomKOccurs_nomA (k : NomK) (a : NomA) :
    (nomA a : AKFormula PropA PropK NomA NomK).nomKOccurs k ↔ False := by rfl
@[simp] theorem nomKOccurs_nomK (k l : NomK) :
    (nomK l : AKFormula PropA PropK NomA NomK).nomKOccurs k ↔ k = l := by rfl
@[simp] theorem nomKOccurs_neg (k : NomK) (φ : AKFormula PropA PropK NomA NomK) :
    φ.neg.nomKOccurs k ↔ φ.nomKOccurs k := by rfl
@[simp] theorem nomKOccurs_and (k : NomK) (φ ψ : AKFormula PropA PropK NomA NomK) :
    (φ.and ψ).nomKOccurs k ↔ φ.nomKOccurs k ∨ ψ.nomKOccurs k := by rfl
@[simp] theorem nomKOccurs_boxA (k : NomK) (φ : AKFormula PropA PropK NomA NomK) :
    φ.boxA.nomKOccurs k ↔ φ.nomKOccurs k := by rfl
@[simp] theorem nomKOccurs_boxK (k : NomK) (φ : AKFormula PropA PropK NomA NomK) :
    φ.boxK.nomKOccurs k ↔ φ.nomKOccurs k := by rfl
@[simp] theorem nomKOccurs_atA (k : NomK) (a : NomA) (φ : AKFormula PropA PropK NomA NomK) :
    (atA a φ).nomKOccurs k ↔ φ.nomKOccurs k := by rfl
@[simp] theorem nomKOccurs_atK (k l : NomK) (φ : AKFormula PropA PropK NomA NomK) :
    (atK l φ).nomKOccurs k ↔ k = l ∨ φ.nomKOccurs k := by rfl

end AKFormula

/-- An agent-knowledge model (AK model)
$\mathcal{M}_{\mathrm{AK}} = (W_A, W_K, (R_y)_{y \in W_K}, (S_x)_{x \in W_A}, V_A, V_K)$
(Definition 3.2, `main.tex:250-259`). Nominal valuations $V_A(a) = \{a^V\}$ and
$V_K(k) = \{k^V\}$ are stored directly via their unique witnesses `nomValA : NomA → WorldA` and
`nomValK : NomK → WorldK`. -/
structure AKModel (PropA : Type u) (PropK : Type v) (NomA : Type uA) (NomK : Type uK) where
  /-- Nonempty set of agents $W_A$. -/
  WorldA : Type wA
  /-- Nonempty set of epistemic alternatives $W_K$. -/
  WorldK : Type wK
  /-- Nonemptiness witness for $W_A$. -/
  [nonemptyA : Nonempty WorldA]
  /-- Nonemptiness witness for $W_K$. -/
  [nonemptyK : Nonempty WorldK]
  /-- For each $y \in W_K$, binary relation $R_y$ on $W_A$. -/
  relA : WorldK → SetRel WorldA WorldA
  /-- For each $x \in W_A$, binary relation $S_x$ on $W_K$. -/
  relK : WorldA → SetRel WorldK WorldK
  /-- Valuation on $\mathbf{Prop}_A$. -/
  valA : PropA → Set WorldA
  /-- Valuation on $\mathbf{Prop}_K$. -/
  valK : PropK → Set WorldK
  /-- Singleton valuation witness $a^V \in W_A$ for $a \in \mathbf{Nom}_A$. -/
  nomValA : NomA → WorldA
  /-- Singleton valuation witness $k^V \in W_K$ for $k \in \mathbf{Nom}_K$. -/
  nomValK : NomK → WorldK

attribute [local instance] AKModel.nonemptyA AKModel.nonemptyK

namespace AKModel

variable {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}

/-- Combined valuation $V_A : \mathbf{Prop}_A \oplus \mathbf{Nom}_A \to \mathcal{P}(W_A)$ with
singleton images on nominals (Definition 3.2). -/
def valASet (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK) :
    PropA ⊕ NomA → Set M.WorldA
  | .inl p => M.valA p
  | .inr a => {M.nomValA a}

/-- Combined valuation $V_K : \mathbf{Prop}_K \oplus \mathbf{Nom}_K \to \mathcal{P}(W_K)$ with
singleton images on nominals (Definition 3.2). -/
def valKSet (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK) :
    PropK ⊕ NomK → Set M.WorldK
  | .inl p => M.valK p
  | .inr k => {M.nomValK k}

/-- Satisfaction relation $\mathcal{M}_{\mathrm{AK}}, (x, y) \models \varphi$ for agent-knowledge
logic (Definition 3.3, `main.tex:286-300`). -/
def Satisfies (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK) :
    M.WorldA × M.WorldK → AKFormula PropA PropK NomA NomK → Prop
  | (x, _), .varA p => x ∈ M.valA p
  | (_, y), .varK p => y ∈ M.valK p
  | (x, _), .nomA a => x = M.nomValA a
  | (_, y), .nomK k => y = M.nomValK k
  | p, .neg φ => ¬ M.Satisfies p φ
  | p, .and φ ψ => M.Satisfies p φ ∧ M.Satisfies p ψ
  | (x, y), .boxA φ => ∀ x' : M.WorldA, (x, x') ∈ M.relA y → M.Satisfies (x', y) φ
  | (x, y), .boxK φ => ∀ y' : M.WorldK, (y, y') ∈ M.relK x → M.Satisfies (x, y') φ
  | (_, y), .atA a φ => M.Satisfies (M.nomValA a, y) φ
  | (x, _), .atK k φ => M.Satisfies (x, M.nomValK k) φ

@[simp] theorem satisfies_varA (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (x : M.WorldA) (y : M.WorldK) (p : PropA) :
    M.Satisfies (x, y) (.varA p) ↔ x ∈ M.valA p := by rfl

@[simp] theorem satisfies_varK (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (x : M.WorldA) (y : M.WorldK) (p : PropK) :
    M.Satisfies (x, y) (.varK p) ↔ y ∈ M.valK p := by rfl

@[simp] theorem satisfies_nomA (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (x : M.WorldA) (y : M.WorldK) (a : NomA) :
    M.Satisfies (x, y) (.nomA a) ↔ x = M.nomValA a := by rfl

@[simp] theorem satisfies_nomK (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (x : M.WorldA) (y : M.WorldK) (k : NomK) :
    M.Satisfies (x, y) (.nomK k) ↔ y = M.nomValK k := by rfl

@[simp] theorem satisfies_neg (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (p : M.WorldA × M.WorldK) (φ : AKFormula PropA PropK NomA NomK) :
    M.Satisfies p (.neg φ) ↔ ¬ M.Satisfies p φ := by rfl

@[simp] theorem satisfies_and (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (p : M.WorldA × M.WorldK) (φ ψ : AKFormula PropA PropK NomA NomK) :
    M.Satisfies p (.and φ ψ) ↔ M.Satisfies p φ ∧ M.Satisfies p ψ := by rfl

@[simp] theorem satisfies_boxA (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (x : M.WorldA) (y : M.WorldK) (φ : AKFormula PropA PropK NomA NomK) :
    M.Satisfies (x, y) (.boxA φ) ↔
      ∀ x' : M.WorldA, (x, x') ∈ M.relA y → M.Satisfies (x', y) φ := by rfl

@[simp] theorem satisfies_boxK (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (x : M.WorldA) (y : M.WorldK) (φ : AKFormula PropA PropK NomA NomK) :
    M.Satisfies (x, y) (.boxK φ) ↔
      ∀ y' : M.WorldK, (y, y') ∈ M.relK x → M.Satisfies (x, y') φ := by rfl

@[simp] theorem satisfies_atA (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (x : M.WorldA) (y : M.WorldK) (a : NomA) (φ : AKFormula PropA PropK NomA NomK) :
    M.Satisfies (x, y) (.atA a φ) ↔ M.Satisfies (M.nomValA a, y) φ := by rfl

@[simp] theorem satisfies_atK (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (x : M.WorldA) (y : M.WorldK) (k : NomK) (φ : AKFormula PropA PropK NomA NomK) :
    M.Satisfies (x, y) (.atK k φ) ↔ M.Satisfies (x, M.nomValK k) φ := by rfl

@[simp] theorem satisfies_or (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (p : M.WorldA × M.WorldK) (φ ψ : AKFormula PropA PropK NomA NomK) :
    M.Satisfies p (φ.or ψ) ↔ M.Satisfies p φ ∨ M.Satisfies p ψ := by
  simp only [AKFormula.or_def, M.satisfies_neg, M.satisfies_and]
  tauto

@[simp] theorem satisfies_imp (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (p : M.WorldA × M.WorldK) (φ ψ : AKFormula PropA PropK NomA NomK) :
    M.Satisfies p (φ.imp ψ) ↔ (M.Satisfies p φ → M.Satisfies p ψ) := by
  simp only [AKFormula.imp_def, M.satisfies_neg, M.satisfies_and]
  tauto

@[simp] theorem satisfies_diaA (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (x : M.WorldA) (y : M.WorldK) (φ : AKFormula PropA PropK NomA NomK) :
    M.Satisfies (x, y) φ.diaA ↔
      ∃ x' : M.WorldA, (x, x') ∈ M.relA y ∧ M.Satisfies (x', y) φ := by
  simp only [AKFormula.diaA_def, M.satisfies_neg, M.satisfies_boxA,
    not_forall, not_not, exists_prop]

@[simp] theorem satisfies_diaK (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (x : M.WorldA) (y : M.WorldK) (φ : AKFormula PropA PropK NomA NomK) :
    M.Satisfies (x, y) φ.diaK ↔
      ∃ y' : M.WorldK, (y, y') ∈ M.relK x ∧ M.Satisfies (x, y') φ := by
  simp only [AKFormula.diaK_def, M.satisfies_neg, M.satisfies_boxK,
    not_forall, not_not, exists_prop]

/-- Negation commutes with $@_a$ (`main.tex:510-513`). -/
theorem satisfies_atA_neg_iff (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (x : M.WorldA) (y : M.WorldK) (a : NomA) (φ : AKFormula PropA PropK NomA NomK) :
    M.Satisfies (x, y) (.atA a (.neg φ)) ↔ M.Satisfies (x, y) (.neg (.atA a φ)) := by rfl

/-- Negation commutes with $@_k$ (`main.tex:514`). -/
theorem satisfies_atK_neg_iff (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (x : M.WorldA) (y : M.WorldK) (k : NomK) (φ : AKFormula PropA PropK NomA NomK) :
    M.Satisfies (x, y) (.atK k (.neg φ)) ↔ M.Satisfies (x, y) (.neg (.atK k φ)) := by rfl

/-- Predicate that all epistemic accessibility relations $S_x$ in an AK model are equivalence
relations (used in Proposition 3.5). -/
def HasEquivRelK (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK) : Prop :=
  ∀ x : M.WorldA, Equivalence (fun y y' => (y, y') ∈ M.relK x)

/-- Unfolding lemma for `AKModel.HasEquivRelK`. -/
lemma hasEquivRelK_def (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK) :
    M.HasEquivRelK = ∀ x : M.WorldA, Equivalence (fun y y' => (y, y') ∈ M.relK x) := by rfl

end AKModel

/-- Validity $\models_{\mathrm{AK}} \varphi$ with respect to the class of all AK models in
world universes `wA, wK` (Definition 3.4, `main.tex:306-308`). -/
def ValidAK {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (φ : AKFormula PropA PropK NomA NomK) : Prop :=
  ∀ (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK) (x : M.WorldA) (y : M.WorldK),
    M.Satisfies (x, y) φ

/-- Unfolding lemma for `ValidAK`. -/
lemma validAK_def {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (φ : AKFormula PropA PropK NomA NomK) :
    ValidAK.{u, v, uA, uK, wA, wK} φ =
      ∀ (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
        (x : M.WorldA) (y : M.WorldK), M.Satisfies (x, y) φ := by rfl

@[simp] theorem validAK_iff {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (φ : AKFormula PropA PropK NomA NomK) :
    ValidAK.{u, v, uA, uK, wA, wK} φ ↔
      ∀ (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
        (x : M.WorldA) (y : M.WorldK), M.Satisfies (x, y) φ := by rfl

/-- **Proposition 3.5** (`main.tex:339-344`): The formula $@_a \Box_K p_K \to p_K$ is valid with
respect to the class of AK models in which every epistemic relation $S_x$ is an equivalence
relation. -/
theorem prop_3_5 {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (a : NomA) (p : PropK) (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (hEquiv : M.HasEquivRelK) (x : M.WorldA) (y : M.WorldK) :
    M.Satisfies (x, y) ((AKFormula.atA a (.boxK (.varK p))).imp (.varK p)) := by
  simp only [AKModel.satisfies_imp, AKModel.satisfies_atA, AKModel.satisfies_boxK,
    AKModel.satisfies_varK]
  intro h
  exact h y ((hEquiv (M.nomValA a)).refl y)

/-- Section 3.2 inference (`main.tex:325`):
$\Diamond_A a \land @_a \Box_K p_K \to \Diamond_A \Box_K p_K$ is valid in all AK models. -/
theorem validAK_andy_inference {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (a : NomA) (p : PropK) :
    ValidAK.{u, v, uA, uK, wA, wK}
      ((((AKFormula.nomA a).diaA.and (.atA a (.boxK (.varK p)))).imp
        (AKFormula.boxK (.varK p)).diaA) : AKFormula PropA PropK NomA NomK) := by
  intro M x y
  simp only [AKModel.satisfies_imp, AKModel.satisfies_and, AKModel.satisfies_diaA,
    AKModel.satisfies_nomA, AKModel.satisfies_atA, AKModel.satisfies_boxK,
    AKModel.satisfies_varK]
  rintro ⟨⟨x', hx', rfl⟩, hknow⟩
  exact ⟨M.nomValA a, hx', hknow⟩

/-- Non-vacuity witness: there exists a nontrivial AK model satisfying `HasEquivRelK` on `Fin 2`
carriers. -/
theorem exists_nontrivial_akModel_hasEquivRelK :
    ∃ (M : AKModel.{0, 0, 0, 0, 0, 0} ℕ ℕ ℕ ℕ),
      Nontrivial M.WorldA ∧ Nontrivial M.WorldK ∧ M.HasEquivRelK := by
  refine ⟨{
    WorldA := Fin 2
    WorldK := Fin 2
    relA := fun _ => Set.univ
    relK := fun _ => Set.univ
    valA := fun _ => {0}
    valK := fun _ => {0}
    nomValA := fun n => if n = 0 then 0 else 1
    nomValK := fun n => if n = 0 then 0 else 1
  }, inferInstance, inferInstance, ?_⟩
  intro _
  exact ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩

end

end Papers.arxiv_2405_13398
