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

public import PaperLib.Order.CompleteLattice.FormalConcept
public import Mathlib.Basic.Rel

/-!
# Basic Normal Non-Distributive Modal Logic and Graph-Based Frames

Section 2.4, Part 1 (`MRP_graph.tex`, lines 663–857) of Conradie, Manoorkar, Palmigiano, and
Panettiere, *"Modal reduction principles: a parametric shift to graphs"* (`arXiv:2403.14026v1`).

## Main declarations
- `NDModalFormula`, `NDModalStarFormula`, `NDLogicDerivable`, `NormalLatticeExpansion`: modal
  languages $\mathcal{L}$ and $\mathcal{L}^*$, minimal sequent logic $\mathbf{L}$, and algebraic
  lattice semantics.
- `ReflexiveGraph`, `GraphBasedFrame`, `KripkeLFrame`, `GraphBasedFrame.ofKripke`: reflexive
  graphs, concept lattices $\mathbb{G}^+$, $E$-compatible graph-based $\mathcal{L}$-frames,
  complex-algebra adjoints, and Kripke frame embeddings.

## Source correspondence
- `MRP_graph.tex`, §2.4: `NDModalFormula`, `NDModalStarFormula`,
  `NDLogicDerivable`, `IsNDLogicExtension`, `NDLogicExtDerivable`, `NormalLatticeExpansion`,
  `NDLogicDerivable.evalLE_le`.
- Lemma 3 & Proposition 3: `ReflexiveGraph`,
  `ReflexiveGraph.lowerPolar_liftedRelI`, `ReflexiveGraph.isSupDense_range_atomConcept`,
  `ReflexiveGraph.isInfDense_range_coatomConcept`.
- Definition 10, Lemma 4, and Lemma 5:
  `ReflexiveGraph.IsBoxCompatible`, `ReflexiveGraph.IsDiaCompatible`,
  `ReflexiveGraph.cl10_relSqLower_singleton_iff_forall`,
  `ReflexiveGraph.cl10_relSqLower_singleton_iff_relSqUpper_cl10`, `GraphBasedFrame`,
  `GraphBasedFrame.relSqLower_relBlackDia`, `GraphBasedFrame.gc_blackDiaConcept_boxConcept`,
  `GraphBasedFrame.gc_diaConcept_blackBoxConcept`.
- Definition 11, Proposition 4, and Proposition 5: `KripkeLFrame`, `GraphBasedFrame.ofKripke`,
  `GraphBasedFrame.toKripke`, `ReflexiveGraph.discreteConceptOrderIso`,
  `GraphBasedFrame.discreteConceptOrderIso_boxConcept`,
  `GraphBasedFrame.discreteConceptOrderIso_diaConcept`, `GraphBasedFrame.Iso`,
  `GraphBasedFrame.toKripke_ofKripke`, `GraphBasedFrame.ofKripke_toKripke`,
  `GraphBasedFrame.pentagonFrame`, `GraphBasedFrame.isEmpty_iso_ofKripke_pentagonFrame`.

## Formalization notes
- Proposition 5 (§2.4, lines 848–856) leaves implicit $E = \Delta$ and
  $R_\Diamond = R_\Box$ from Definition 11 (§2.4, lines 837–840) for
  $\mathbb{F}_{\mathbb{X}_{\mathbb{F}}} \cong \mathbb{F}$ (`GraphBasedFrame.ofKripke_toKripke`,
  refuted on `pentagonFrame` by `GraphBasedFrame.isEmpty_iso_ofKripke_pentagonFrame`).
-/

@[expose] public section

namespace Papers.arxiv_2403_14026
open OrderDual Set

/-! ### 1. Basic normal non-distributive modal languages and minimal logic -/

/-- Formulas of the basic normal non-distributive modal language $\mathcal{L}$ over `P`. -/
inductive NDModalFormula (P : Type*) : Type _
  /-- Falsum. -/ | bot : NDModalFormula P
  /-- Verum. -/ | top : NDModalFormula P
  /-- Variable. -/ | var (p : P) : NDModalFormula P
  /-- Meet. -/ | inf (φ ψ : NDModalFormula P) : NDModalFormula P
  /-- Join. -/ | sup (φ ψ : NDModalFormula P) : NDModalFormula P
  /-- Box. -/ | box (φ : NDModalFormula P) : NDModalFormula P
  /-- Diamond. -/ | dia (φ : NDModalFormula P) : NDModalFormula P
  deriving DecidableEq

/-- Formulas of the expanded language $\mathcal{L}^*$ adding $\blacksquare$ and $\Diamondblack$. -/
inductive NDModalStarFormula (P : Type*) : Type _
  /-- Falsum. -/ | bot : NDModalStarFormula P
  /-- Verum. -/ | top : NDModalStarFormula P
  /-- Variable. -/ | var (p : P) : NDModalStarFormula P
  /-- Meet. -/ | inf (φ ψ : NDModalStarFormula P) : NDModalStarFormula P
  /-- Join. -/ | sup (φ ψ : NDModalStarFormula P) : NDModalStarFormula P
  /-- Box. -/ | box (φ : NDModalStarFormula P) : NDModalStarFormula P
  /-- Diamond. -/ | dia (φ : NDModalStarFormula P) : NDModalStarFormula P
  /-- Right adjoint. -/ | blackBox (φ : NDModalStarFormula P) : NDModalStarFormula P
  /-- Left adjoint. -/ | blackDia (φ : NDModalStarFormula P) : NDModalStarFormula P
  deriving DecidableEq

/-- Default formula $\top$ of `NDModalStarFormula P`. -/
instance NDModalStarFormula.instInhabited (P : Type*) : Inhabited (NDModalStarFormula P) := ⟨.top⟩

namespace NDModalFormula
/-- Default formula $\top$ of `NDModalFormula P`. -/
instance instInhabited (P : Type*) : Inhabited (NDModalFormula P) := ⟨.top⟩
variable {P : Type*}
/-- Simultaneous uniform substitution of $\mathcal{L}$-formulas for atomic propositions. -/
@[simp] def subst : NDModalFormula P → (P → NDModalFormula P) → NDModalFormula P
  | .bot, _ => .bot | .top, _ => .top | .var p, σ => σ p
  | .inf φ ψ, σ => .inf (φ.subst σ) (ψ.subst σ) | .sup φ ψ, σ => .sup (φ.subst σ) (ψ.subst σ)
  | .box φ, σ => .box (φ.subst σ) | .dia φ, σ => .dia (φ.subst σ)
@[simp] lemma subst_var_id (φ : NDModalFormula P) : φ.subst var = φ := by induction φ <;> simp_all
lemma subst_comp (φ : NDModalFormula P) (σ τ : P → NDModalFormula P) :
    (φ.subst σ).subst τ = φ.subst (fun p ↦ (σ p).subst τ) := by induction φ <;> simp_all
/-- Single-variable substitution $\varphi(\chi / p)$ in $\mathcal{L}$. -/
noncomputable def substOne (φ : NDModalFormula P) (p : P) (χ : NDModalFormula P) :
    NDModalFormula P := by classical exact φ.subst (Function.update var p χ)
lemma substOne_def (φ : NDModalFormula P) (p) (χ) :
    φ.substOne p χ = (by classical exact φ.subst (Function.update var p χ)) := rfl
@[simp] lemma substOne_var_self (p : P) (χ) : (var p).substOne p χ = χ := by
  classical simp [substOne_def]
@[simp] lemma substOne_var_of_ne {p q : P} (h : q ≠ p) (χ) : (var q).substOne p χ = .var q := by
  classical simp [substOne_def, h]
/-- Canonical syntactic embedding of $\mathcal{L}$-formulas into $\mathcal{L}^*$-formulas. -/
@[simp] def toStar : NDModalFormula P → NDModalStarFormula P
  | .bot => .bot | .top => .top | .var p => .var p
  | .inf φ ψ => .inf φ.toStar ψ.toStar | .sup φ ψ => .sup φ.toStar ψ.toStar
  | .box φ => .box φ.toStar | .dia φ => .dia φ.toStar
lemma toStar_injective : Function.Injective (toStar (P := P)) := by
  intro φ ψ h; induction φ generalizing ψ with
  | bot | top | var _ => cases ψ <;> simp_all
  | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ =>
      cases ψ <;> simp only [toStar, reduceCtorEq, NDModalStarFormula.inf.injEq,
        NDModalStarFormula.sup.injEq] at h; exact congrArg₂ _ (ih₁ h.1) (ih₂ h.2)
  | box _ ih | dia _ ih =>
      cases ψ <;> simp only [toStar, reduceCtorEq, NDModalStarFormula.box.injEq,
        NDModalStarFormula.dia.injEq] at h; exact congrArg _ (ih h)
end NDModalFormula

/-- Sequent derivability $\varphi \vdash_{\mathbf{L}} \psi$ in minimal logic $\mathbf{L}$. -/
inductive NDLogicDerivable {P : Type*} : NDModalFormula P → NDModalFormula P → Prop
  /-- Reflexivity. -/ | ax_refl (φ) : NDLogicDerivable φ φ
  /-- Bottom. -/ | ax_bot (φ) : NDLogicDerivable .bot φ
  /-- Top. -/ | ax_top (φ) : NDLogicDerivable φ .top
  /-- Left join. -/ | ax_sup_left (φ ψ) : NDLogicDerivable φ (.sup φ ψ)
  /-- Right join. -/ | ax_sup_right (φ ψ) : NDLogicDerivable ψ (.sup φ ψ)
  /-- Left meet. -/ | ax_inf_left (φ ψ) : NDLogicDerivable (.inf φ ψ) φ
  /-- Right meet. -/ | ax_inf_right (φ ψ) : NDLogicDerivable (.inf φ ψ) ψ
  /-- $\Box$-top. -/ | ax_box_top : NDLogicDerivable .top (.box .top)
  /-- $\Diamond$-bottom. -/ | ax_dia_bot : NDLogicDerivable (.dia .bot) .bot
  /-- $\Box$-meet. -/
  | ax_box_inf (φ ψ) : NDLogicDerivable (.inf (.box φ) (.box ψ)) (.box (.inf φ ψ))
  /-- $\Diamond$-join. -/
  | ax_dia_sup (φ ψ) : NDLogicDerivable (.dia (.sup φ ψ)) (.sup (.dia φ) (.dia ψ))
  /-- Cut. -/ | cut {φ χ ψ} : NDLogicDerivable φ χ → NDLogicDerivable χ ψ → NDLogicDerivable φ ψ
  /-- Substitution. -/
  | subst {φ ψ} : NDLogicDerivable φ ψ → (σ : P → NDModalFormula P) →
      NDLogicDerivable (φ.subst σ) (ψ.subst σ)
  /-- Meet-right. -/
  | inf_right {χ φ ψ} : NDLogicDerivable χ φ → NDLogicDerivable χ ψ → NDLogicDerivable χ (.inf φ ψ)
  /-- Join-left. -/
  | sup_left {φ ψ χ} : NDLogicDerivable φ χ → NDLogicDerivable ψ χ → NDLogicDerivable (.sup φ ψ) χ
  /-- $\Box$-mono. -/ | box_mono {φ ψ} : NDLogicDerivable φ ψ → NDLogicDerivable (.box φ) (.box ψ)
  /-- $\Diamond$-mono. -/
  | dia_mono {φ ψ} : NDLogicDerivable φ ψ → NDLogicDerivable (.dia φ) (.dia ψ)

lemma NDLogicDerivable.substOne {P : Type*} {φ ψ : NDModalFormula P}
    (h : NDLogicDerivable φ ψ) (p : P) (χ : NDModalFormula P) :
    NDLogicDerivable (φ.substOne p χ) (ψ.substOne p χ) := by
  classical exact h.subst (Function.update NDModalFormula.var p χ)

/-- An *$\mathcal{L}$-logic* extends $\mathbf{L}$ and is closed under its inference rules. -/
def IsNDLogicExtension {P : Type*} (L : NDModalFormula P → NDModalFormula P → Prop) : Prop :=
  (∀ φ ψ, NDLogicDerivable φ ψ → L φ ψ) ∧ (∀ {φ χ ψ}, L φ χ → L χ ψ → L φ ψ) ∧
    (∀ {φ ψ} (σ : P → NDModalFormula P), L φ ψ → L (φ.subst σ) (ψ.subst σ)) ∧
    (∀ {χ φ ψ}, L χ φ → L χ ψ → L χ (.inf φ ψ)) ∧ (∀ {φ ψ χ}, L φ χ → L ψ χ → L (.sup φ ψ) χ) ∧
    (∀ {φ ψ}, L φ ψ → L (.box φ) (.box ψ)) ∧ (∀ {φ ψ}, L φ ψ → L (.dia φ) (.dia ψ))
lemma isNDLogicExtension_ndLogicDerivable (P : Type*) :
    IsNDLogicExtension (NDLogicDerivable (P := P)) :=
  ⟨fun _ _ h ↦ h, fun h₁ h₂ ↦ h₁.cut h₂, fun σ h ↦ h.subst σ, fun h₁ h₂ ↦ h₁.inf_right h₂,
    fun h₁ h₂ ↦ h₁.sup_left h₂, fun h ↦ h.box_mono, fun h ↦ h.dia_mono⟩

/-- The $\mathcal{L}$-logic generated by extending $\mathbf{L}$ with an axiom set `Ax`. -/
inductive NDLogicExtDerivable {P : Type*} (Ax : NDModalFormula P → NDModalFormula P → Prop) :
    NDModalFormula P → NDModalFormula P → Prop
  /-- Base theorems. -/ | base {φ ψ} : NDLogicDerivable φ ψ → NDLogicExtDerivable Ax φ ψ
  /-- Extra axioms. -/ | ax {φ ψ} : Ax φ ψ → NDLogicExtDerivable Ax φ ψ
  /-- Cut. -/ | cut {φ χ ψ} : NDLogicExtDerivable Ax φ χ → NDLogicExtDerivable Ax χ ψ →
      NDLogicExtDerivable Ax φ ψ
  /-- Substitution. -/ | subst {φ ψ} : NDLogicExtDerivable Ax φ ψ → (σ : P → NDModalFormula P) →
      NDLogicExtDerivable Ax (φ.subst σ) (ψ.subst σ)
  /-- Meet-right. -/ | inf_right {χ φ ψ} : NDLogicExtDerivable Ax χ φ → NDLogicExtDerivable Ax χ ψ →
      NDLogicExtDerivable Ax χ (.inf φ ψ)
  /-- Join-left. -/ | sup_left {φ ψ χ} : NDLogicExtDerivable Ax φ χ → NDLogicExtDerivable Ax ψ χ →
      NDLogicExtDerivable Ax (.sup φ ψ) χ
  /-- $\Box$-mono. -/
  | box_mono {φ ψ} : NDLogicExtDerivable Ax φ ψ → NDLogicExtDerivable Ax (.box φ) (.box ψ)
  /-- $\Diamond$-mono. -/
  | dia_mono {φ ψ} : NDLogicExtDerivable Ax φ ψ → NDLogicExtDerivable Ax (.dia φ) (.dia ψ)
lemma isNDLogicExtension_ndLogicExtDerivable {P : Type*}
    (Ax : NDModalFormula P → NDModalFormula P → Prop) :
    IsNDLogicExtension (NDLogicExtDerivable Ax) :=
  ⟨fun _ _ h ↦ .base h, fun h₁ h₂ ↦ h₁.cut h₂, fun σ h ↦ h.subst σ, fun h₁ h₂ ↦ h₁.inf_right h₂,
    fun h₁ h₂ ↦ h₁.sup_left h₂, fun h ↦ h.box_mono, fun h ↦ h.dia_mono⟩

/-- A *normal lattice expansion* ($\mathcal{L}$-algebra) is a bounded lattice with meet-preserving
`boxOp` and join-preserving `diaOp`. -/
class NormalLatticeExpansion (L : Type*) extends Lattice L, BoundedOrder L where
  /-- Algebraic $\Box$. -/ boxOp : L → L
  /-- Algebraic $\Diamond$. -/ diaOp : L → L
  /-- Preservation of top. -/ boxOp_top : boxOp ⊤ = ⊤
  /-- Preservation of binary meets. -/ boxOp_inf (a b : L) : boxOp (a ⊓ b) = boxOp a ⊓ boxOp b
  /-- Preservation of bottom. -/ diaOp_bot : diaOp ⊥ = ⊥
  /-- Preservation of binary joins. -/ diaOp_sup (a b : L) : diaOp (a ⊔ b) = diaOp a ⊔ diaOp b

namespace NormalLatticeExpansion
attribute [simp] boxOp_top boxOp_inf diaOp_bot diaOp_sup
lemma boxOp_mono {L : Type*} [NormalLatticeExpansion L] : Monotone (boxOp (L := L)) :=
  fun a b hab ↦ inf_eq_left.mp ((boxOp_inf a b).symm.trans (by rw [inf_eq_left.mpr hab]))
lemma diaOp_mono {L : Type*} [NormalLatticeExpansion L] : Monotone (diaOp (L := L)) :=
  fun a b hab ↦ sup_eq_right.mp ((diaOp_sup a b).symm.trans (by rw [sup_eq_right.mpr hab]))
end NormalLatticeExpansion

/-- Algebraic evaluation of an $\mathcal{L}$-formula in a normal lattice expansion `L`. -/
@[simp] def NDModalFormula.evalLE {P L : Type*} [NormalLatticeExpansion L]
    (v : P → L) : NDModalFormula P → L
  | .bot => ⊥ | .top => ⊤ | .var p => v p
  | .inf φ ψ => φ.evalLE v ⊓ ψ.evalLE v | .sup φ ψ => φ.evalLE v ⊔ ψ.evalLE v
  | .box φ => NormalLatticeExpansion.boxOp (φ.evalLE v)
  | .dia φ => NormalLatticeExpansion.diaOp (φ.evalLE v)
lemma NDModalFormula.evalLE_subst {P L : Type*} [NormalLatticeExpansion L] (v : P → L)
    (φ : NDModalFormula P) (σ : P → NDModalFormula P) :
    (φ.subst σ).evalLE v = φ.evalLE (fun p ↦ (σ p).evalLE v) := by induction φ <;> simp_all
/-- Algebraic soundness of $\mathbf{L}$ with respect to every `NormalLatticeExpansion`. -/
theorem NDLogicDerivable.evalLE_le {P L : Type*} [NormalLatticeExpansion L]
    {φ ψ : NDModalFormula P} (h : NDLogicDerivable φ ψ) (v : P → L) :
    φ.evalLE v ≤ ψ.evalLE v := by
  induction h generalizing v with
  | ax_refl => exact le_rfl | ax_bot => exact bot_le | ax_top => exact le_top
  | ax_sup_left => exact le_sup_left | ax_sup_right => exact le_sup_right
  | ax_inf_left => exact inf_le_left | ax_inf_right => exact inf_le_right
  | ax_box_top | ax_dia_bot | ax_box_inf | ax_dia_sup => simp
  | cut _ _ ih₁ ih₂ => exact (ih₁ v).trans (ih₂ v)
  | subst _ σ ih => simpa only [NDModalFormula.evalLE_subst] using ih (fun p ↦ (σ p).evalLE v)
  | inf_right _ _ ih₁ ih₂ => exact le_inf (ih₁ v) (ih₂ v)
  | sup_left _ _ ih₁ ih₂ => exact sup_le (ih₁ v) (ih₂ v)
  | box_mono _ ih => exact NormalLatticeExpansion.boxOp_mono (ih v)
  | dia_mono _ ih => exact NormalLatticeExpansion.diaOp_mono (ih v)

/-! ### 2. Reflexive graphs, lifted polarities, and concept lattices -/

/-- A *reflexive graph* $\mathbb{G} = (Z, E)$ on `Z` is a reflexive relation `edge : SetRel Z Z`. -/
@[ext] structure ReflexiveGraph (Z : Type*) where
  /-- Inherent indiscernibility relation $E \subseteq Z \times Z$. -/ edge : SetRel Z Z
  /-- Reflexivity of $E$. -/ isRefl : edge.IsRefl

namespace ReflexiveGraph
section Basic
variable {U V Z S : Type*} (G : ReflexiveGraph Z)
/-- Reflexivity typeclass instance for `G.edge`. -/
instance instIsReflEdge : G.edge.IsRefl := G.isRefl
/-- Converse edge relation $D := E^{-1}$ of a reflexive graph. -/
def converseEdge : SetRel Z Z := G.edge.inv
@[simp] lemma mem_converseEdge_iff {x a : Z} : (x, a) ∈ G.converseEdge ↔ (a, x) ∈ G.edge := Iff.rfl
/-- Reflexivity of $D = E^{-1}$. -/
instance instIsReflConverseEdge : G.converseEdge.IsRefl := ⟨fun z ↦ G.edge.refl z⟩
/-- Dual reflexive graph $(Z, D)$ with converse edge relation $D = E^{-1}$. -/
def dualGraph : ReflexiveGraph Z := ⟨G.converseEdge, inferInstance⟩
@[simp] lemma dualGraph_edge : G.dualGraph.edge = G.converseEdge := rfl
/-- Discrete reflexive graph $\mathbb{G}_S = (S, \Delta_S)$ with identity edge relation. -/
def discrete (S : Type*) : ReflexiveGraph S := ⟨SetRel.id, ⟨fun _ ↦ rfl⟩⟩
@[simp] lemma discrete_edge (S : Type*) : (discrete S).edge = SetRel.id := rfl
@[simp] lemma discrete_converseEdge (S : Type*) : (discrete S).converseEdge = SetRel.id :=
  SetRel.inv_id
/-- Complement lower polar operator $R^{[0]}[Y] = \{a \mid \forall x \in Y, (a, x) \notin R\}$. -/
def relSqLower (R : SetRel U V) (Y : Set V) : Set U := lowerPolar (fun a x ↦ (a, x) ∉ R) Y
/-- Complement upper polar operator $R^{[1]}[B] = \{x \mid \forall a \in B, (a, x) \notin R\}$. -/
def relSqUpper (R : SetRel U V) (B : Set U) : Set V := upperPolar (fun a x ↦ (a, x) ∉ R) B
@[simp] lemma mem_relSqLower_iff {R : SetRel U V} {Y} {a} :
    a ∈ relSqLower R Y ↔ ∀ ⦃x⦄, x ∈ Y → (a, x) ∉ R := Iff.rfl
@[simp] lemma mem_relSqUpper_iff {R : SetRel U V} {B} {x} :
    x ∈ relSqUpper R B ↔ ∀ ⦃a⦄, a ∈ B → (a, x) ∉ R := Iff.rfl
@[simp] lemma relSqLower_empty (R : SetRel U V) : relSqLower R ∅ = Set.univ := lowerPolar_empty _
@[simp] lemma relSqUpper_empty (R : SetRel U V) : relSqUpper R ∅ = Set.univ := upperPolar_empty _
@[simp] lemma relSqLower_univ (R : SetRel Z Z) [R.IsRefl] : relSqLower R Set.univ = ∅ :=
  eq_empty_of_forall_notMem fun z hz ↦ hz (mem_univ z) (R.refl z)
@[simp] lemma relSqUpper_univ (R : SetRel Z Z) [R.IsRefl] : relSqUpper R Set.univ = ∅ :=
  eq_empty_of_forall_notMem fun z hz ↦ hz (mem_univ z) (R.refl z)
@[simp] lemma relSqLower_inv (R : SetRel U V) (B) : relSqLower R.inv B = relSqUpper R B := rfl
@[simp] lemma relSqUpper_inv (R : SetRel U V) (Y) : relSqUpper R.inv Y = relSqLower R Y := rfl
@[simp] lemma relSqLower_id (Y : Set S) : relSqLower SetRel.id Y = Yᶜ := by
  ext a; simp only [mem_relSqLower_iff, SetRel.mem_id, mem_compl_iff]
  exact ⟨fun h ha ↦ h ha rfl, fun ha _ hx hax ↦ ha (hax ▸ hx)⟩
@[simp] lemma relSqUpper_id (B : Set S) : relSqUpper SetRel.id B = Bᶜ := by
  rw [← relSqLower_inv, SetRel.inv_id, relSqLower_id]
lemma mem_relSqLower_singleton {R : SetRel U V} {x : V} {a : U} :
    a ∈ relSqLower R {x} ↔ (a, x) ∉ R := mem_lowerPolar_singleton _
lemma mem_relSqUpper_singleton {R : SetRel U V} {a : U} {x : V} :
    x ∈ relSqUpper R {a} ↔ (a, x) ∉ R := mem_upperPolar_singleton _
lemma subset_relSqLower_iff_subset_relSqUpper {R : SetRel U V} {B : Set U} {Y : Set V} :
    B ⊆ relSqLower R Y ↔ Y ⊆ relSqUpper R B := subset_upperPolar_iff_subset_lowerPolar.symm
lemma relSqLower_anti (R : SetRel U V) : Antitone (relSqLower R) := lowerPolar_anti _
lemma relSqUpper_anti (R : SetRel U V) : Antitone (relSqUpper R) := upperPolar_anti _
lemma relSqLower_sUnion (R : SetRel U V) (𝒜 : Set (Set V)) :
    relSqLower R (⋃₀ 𝒜) = ⋂ Y ∈ 𝒜, relSqLower R Y := by
  ext a; simp only [mem_relSqLower_iff, mem_sUnion, mem_iInter]
  exact ⟨fun h Y hY _ hx ↦ h ⟨Y, hY, hx⟩, fun h _ ⟨Y, hY, hx⟩ ↦ h Y hY hx⟩
lemma relSqLower_iUnion {ι : Sort*} (R : SetRel U V) (f : ι → Set V) :
    relSqLower R (⋃ i, f i) = ⋂ i, relSqLower R (f i) := by
  ext a; simp only [mem_relSqLower_iff, mem_iUnion, mem_iInter]
  exact ⟨fun h i _ hx ↦ h ⟨i, hx⟩, fun h _ ⟨i, hx⟩ ↦ h i hx⟩
lemma relSqUpper_sUnion (R : SetRel U V) (ℬ : Set (Set U)) :
    relSqUpper R (⋃₀ ℬ) = ⋂ B ∈ ℬ, relSqUpper R B := relSqLower_sUnion R.inv ℬ
lemma relSqUpper_iUnion {ι : Sort*} (R : SetRel U V) (f : ι → Set U) :
    relSqUpper R (⋃ i, f i) = ⋂ i, relSqUpper R (f i) := relSqLower_iUnion R.inv f
/-- Contravariant order-reflection via singletons:
$(\forall x, R^{[0]}[\{x\}] \subseteq T^{[0]}[\{x\}]) \iff T \subseteq R$. -/
theorem relSqLower_singleton_subset_iff {R T : SetRel U V} :
    (∀ x : V, relSqLower R {x} ⊆ relSqLower T {x}) ↔ T ⊆ R :=
  ⟨fun h ⟨_, x⟩ hT ↦ by_contra fun hR ↦ mem_relSqLower_singleton.mp
    (h x (mem_relSqLower_singleton.mpr hR)) hT,
    fun h _ _ ha _ hx hT ↦ mem_relSqLower_singleton.mp ha (h (hx ▸ hT))⟩
lemma relSqUpper_singleton_subset_iff {R T : SetRel U V} :
    (∀ a : U, relSqUpper R {a} ⊆ relSqUpper T {a}) ↔ T ⊆ R :=
  (relSqLower_singleton_subset_iff (R := R.inv) (T := T.inv)).trans
    ⟨fun h ⟨a, x⟩ hp ↦ h (a := (x, a)) hp, fun h ⟨x, a⟩ hp ↦ h (a := (a, x)) hp⟩
lemma relSqLower_singleton_eq_iff {R T : SetRel U V} :
    (∀ x : V, relSqLower R {x} = relSqLower T {x}) ↔ R = T :=
  ⟨fun h ↦ subset_antisymm (relSqLower_singleton_subset_iff.mp fun x ↦ (h x).symm.subset)
    (relSqLower_singleton_subset_iff.mp fun x ↦ (h x).subset), fun h _ ↦ h ▸ rfl⟩
lemma relSqLower_compl_eq_core (R : SetRel U V) (W : Set V) : relSqLower R Wᶜ = R.core W := by
  ext u; simp only [mem_relSqLower_iff, mem_compl_iff, SetRel.mem_core]
  exact ⟨fun h v huv ↦ by_contra fun hvW ↦ h hvW huv, fun h v hvW huv ↦ hvW (h huv)⟩
lemma compl_relSqLower_eq_preimage (R : SetRel U V) (W : Set V) :
    (relSqLower R W)ᶜ = R.preimage W := by
  ext u; simp only [mem_compl_iff, mem_relSqLower_iff, SetRel.mem_preimage]; push Not; rfl

/-- Lifted polarity relation $I_{R^c}(a, x) \iff (a, x) \notin R$. -/
def liftedRelI (R : SetRel Z Z) (a x : Z) : Prop := (a, x) ∉ R
/-- Dual lifted polarity relation $J_{R^c}(x, a) \iff (x, a) \notin R$. -/
def liftedRelJ (R : SetRel Z Z) (x a : Z) : Prop := (x, a) ∉ R
/-- Identity $I_{R^c}^{(0)}[Y] = R^{[0]}[Y]$. -/
@[simp] theorem lowerPolar_liftedRelI (R : SetRel Z Z) (Y) :
    lowerPolar (liftedRelI R) Y = relSqLower R Y := rfl
@[simp] lemma upperPolar_liftedRelI (R : SetRel Z Z) (B) :
    upperPolar (liftedRelI R) B = relSqUpper R B := rfl
@[simp] lemma lowerPolar_liftedRelJ (R : SetRel Z Z) (B) :
    lowerPolar (liftedRelJ R) B = relSqLower R B := rfl
@[simp] lemma upperPolar_liftedRelJ (R : SetRel Z Z) (Y) :
    upperPolar (liftedRelJ R) Y = relSqUpper R Y := rfl
end Basic

section GraphPolars
variable {Z : Type*} (G : ReflexiveGraph Z)
/-- Graph lower polar $Y^{[0]} := E^{[0]}[Y] = Y^\downarrow$. -/
def downPolar (Y : Set Z) : Set Z := relSqLower G.edge Y
/-- Graph upper polar $B^{[1]} := E^{[1]}[B] = B^\uparrow$. -/
def upPolar (B : Set Z) : Set Z := relSqUpper G.edge B
/-- Extent Galois closure $B^{[10]} := (B^{[1]})^{[0]}$. -/
def cl10 (B : Set Z) : Set Z := G.downPolar (G.upPolar B)
/-- Intent Galois closure $Y^{[01]} := (Y^{[0]})^{[1]}$. -/
def cl01 (Y : Set Z) : Set Z := G.upPolar (G.downPolar Y)
lemma cl10_def (B : Set Z) : G.cl10 B = G.downPolar (G.upPolar B) := rfl
lemma cl01_def (Y : Set Z) : G.cl01 Y = G.upPolar (G.downPolar Y) := rfl
@[simp] lemma mem_downPolar_iff {Y : Set Z} {a : Z} :
    a ∈ G.downPolar Y ↔ ∀ ⦃x⦄, x ∈ Y → (a, x) ∉ G.edge := Iff.rfl
@[simp] lemma mem_upPolar_iff {B : Set Z} {x : Z} :
    x ∈ G.upPolar B ↔ ∀ ⦃a⦄, a ∈ B → (a, x) ∉ G.edge := Iff.rfl
@[simp] lemma downPolar_empty : G.downPolar ∅ = Set.univ := relSqLower_empty G.edge
@[simp] lemma upPolar_empty : G.upPolar ∅ = Set.univ := relSqUpper_empty G.edge
@[simp] lemma downPolar_univ : G.downPolar Set.univ = ∅ := relSqLower_univ G.edge
@[simp] lemma upPolar_univ : G.upPolar Set.univ = ∅ := relSqUpper_univ G.edge
@[simp] lemma dualGraph_downPolar (B : Set Z) : G.dualGraph.downPolar B = G.upPolar B := rfl
@[simp] lemma dualGraph_upPolar (Y : Set Z) : G.dualGraph.upPolar Y = G.downPolar Y := rfl
@[simp] lemma dualGraph_cl10 (Y : Set Z) : G.dualGraph.cl10 Y = G.cl01 Y := rfl
@[simp] lemma dualGraph_cl01 (B : Set Z) : G.dualGraph.cl01 B = G.cl10 B := rfl
lemma subset_downPolar_iff_subset_upPolar {B Y : Set Z} :
    B ⊆ G.downPolar Y ↔ Y ⊆ G.upPolar B := subset_relSqLower_iff_subset_relSqUpper
lemma subset_cl10 (B : Set Z) : B ⊆ G.cl10 B := subset_lowerPolar_upperPolar _ B
lemma subset_cl01 (Y : Set Z) : Y ⊆ G.cl01 Y := subset_upperPolar_lowerPolar _ Y
lemma cl10_mono : Monotone G.cl10 := lowerPolar_upperPolar_monotone _
lemma cl01_mono : Monotone G.cl01 := upperPolar_lowerPolar_monotone _
@[simp] lemma upPolar_cl10 (B) : G.upPolar (G.cl10 B) = G.upPolar B :=
  upperPolar_lowerPolar_upperPolar _ B
@[simp] lemma downPolar_cl01 (Y) : G.downPolar (G.cl01 Y) = G.downPolar Y :=
  lowerPolar_upperPolar_lowerPolar _ Y
@[simp] lemma cl10_cl10 (B) : G.cl10 (G.cl10 B) = G.cl10 B := by rw [cl10_def, upPolar_cl10]; rfl
@[simp] lemma cl01_cl01 (Y) : G.cl01 (G.cl01 Y) = G.cl01 Y := by rw [cl01_def, downPolar_cl01]; rfl
/-- The concept lattice $\mathbb{G}^+ = \mathbb{P}_{\mathbb{G}}^+$ of $(Z, Z, E^c)$. -/
abbrev ConceptLattice : Type _ := Concept Z Z (fun a x ↦ (a, x) ∉ G.edge)
@[simp] lemma concept_cl10_extent (c : G.ConceptLattice) : G.cl10 c.extent = c.extent :=
  (congrArg G.downPolar c.upperPolar_extent).trans c.lowerPolar_intent
@[simp] lemma concept_cl01_intent (c : G.ConceptLattice) : G.cl01 c.intent = c.intent :=
  (congrArg G.upPolar c.lowerPolar_intent).trans c.upperPolar_extent
lemma top_extent : (⊤ : G.ConceptLattice).extent = Set.univ := rfl
lemma top_intent : (⊤ : G.ConceptLattice).intent = ∅ := G.upPolar_univ
lemma bot_extent : (⊥ : G.ConceptLattice).extent = ∅ := G.downPolar_univ
lemma bot_intent : (⊥ : G.ConceptLattice).intent = Set.univ := rfl
/-- Object generator $\mathbf{z}_A = (z^{[10]}, z^{[1]})$ in $\mathbb{G}^+$. -/
def atomConcept (z : Z) : G.ConceptLattice := Concept.ofObject (fun a x ↦ (a, x) ∉ G.edge) z
/-- Attribute generator $\mathbf{z}_X = (z^{[0]}, z^{[01]})$ in $\mathbb{G}^+$. -/
def coatomConcept (z : Z) : G.ConceptLattice := Concept.ofAttribute (fun a x ↦ (a, x) ∉ G.edge) z
@[simp] lemma atomConcept_extent (z : Z) : (G.atomConcept z).extent = G.cl10 {z} := rfl
@[simp] lemma atomConcept_intent (z : Z) : (G.atomConcept z).intent = G.upPolar {z} := rfl
@[simp] lemma coatomConcept_extent (z : Z) : (G.coatomConcept z).extent = G.downPolar {z} := rfl
@[simp] lemma coatomConcept_intent (z : Z) : (G.coatomConcept z).intent = G.cl01 {z} := rfl
@[simp] lemma atomConcept_le_iff {z : Z} {c : G.ConceptLattice} :
    G.atomConcept z ≤ c ↔ z ∈ c.extent := Concept.ofObjects_le_iff.trans singleton_subset_iff
@[simp] lemma le_coatomConcept_iff {z : Z} {c : G.ConceptLattice} :
    c ≤ G.coatomConcept z ↔ z ∈ c.intent := Concept.le_ofAttributes_iff.trans singleton_subset_iff
lemma eq_biSup_atomConcept (c : G.ConceptLattice) : c = ⨆ z ∈ c.extent, G.atomConcept z := by
  refine le_antisymm ?_ (iSup₂_le fun z hz ↦ G.atomConcept_le_iff.mpr hz)
  rw [← Concept.extent_subset_extent_iff]; intro z hz
  exact Concept.extent_subset_extent_iff.mpr (le_iSup₂ (f := fun z _ ↦ G.atomConcept z) z hz)
    (G.subset_cl10 {z} (mem_singleton z))
lemma eq_biInf_coatomConcept (c : G.ConceptLattice) : c = ⨅ z ∈ c.intent, G.coatomConcept z := by
  refine le_antisymm (le_iInf₂ fun z hz ↦ G.le_coatomConcept_iff.mpr hz) ?_
  rw [← Concept.intent_subset_intent_iff]; intro z hz
  exact Concept.intent_subset_intent_iff.mpr (iInf₂_le (f := fun z _ ↦ G.coatomConcept z) z hz)
    (G.subset_cl01 {z} (mem_singleton z))
/-- Complete join-generation of $\mathbb{G}^+$ by $\{\mathbf{z}_A \mid z \in Z\}$. -/
theorem isSupDense_range_atomConcept : IsSupDense (Set.range G.atomConcept) := by
  refine isSupDense_iff_eq_sSup.mpr fun c ↦ le_antisymm ?_ (sSup_le fun _ hx ↦ hx.2)
  nth_rw 1 [G.eq_biSup_atomConcept c]
  exact iSup₂_le fun z hz ↦ le_sSup (s := {x ∈ Set.range G.atomConcept | x ≤ c})
    ⟨⟨z, rfl⟩, G.atomConcept_le_iff.mpr hz⟩
/-- Complete meet-generation of $\mathbb{G}^+$ by $\{\mathbf{z}_X \mid z \in Z\}$. -/
theorem isInfDense_range_coatomConcept : IsInfDense (Set.range G.coatomConcept) := by
  refine isInfDense_iff_eq_sInf.mpr fun c ↦ le_antisymm (le_sInf fun _ hy ↦ hy.2) ?_
  nth_rw 2 [G.eq_biInf_coatomConcept c]
  exact le_iInf₂ fun z hz ↦ sInf_le (s := {y ∈ Set.range G.coatomConcept | c ≤ y})
    ⟨⟨z, rfl⟩, G.le_coatomConcept_iff.mpr hz⟩
end GraphPolars

@[simp] lemma discrete_downPolar {S} (Y : Set S) : (discrete S).downPolar Y = Yᶜ := relSqLower_id Y
@[simp] lemma discrete_upPolar {S} (B : Set S) : (discrete S).upPolar B = Bᶜ := relSqUpper_id B
@[simp] lemma discrete_cl10 {S} (B : Set S) : (discrete S).cl10 B = B := by simp [cl10]
@[simp] lemma discrete_cl01 {S} (Y : Set S) : (discrete S).cl01 Y = Y := by simp [cl01]
/-- Canonical order isomorphism $\mathbb{G}_S^+ \cong \mathcal{P}(S)$ via extent. -/
def discreteConceptOrderIso (S : Type*) : (discrete S).ConceptLattice ≃o Set S where
  toFun c := c.extent
  invFun A := ⟨A, Aᶜ, discrete_upPolar A, by
    change (discrete S).downPolar Aᶜ = A; rw [discrete_downPolar, compl_compl]⟩
  left_inv _ := Concept.ext rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl
@[simp] lemma discreteConceptOrderIso_apply {S} (c : (discrete S).ConceptLattice) :
    discreteConceptOrderIso S c = c.extent := rfl
@[simp] lemma discreteConceptOrderIso_symm_apply_extent {S : Type*} (A : Set S) :
    ((discreteConceptOrderIso S).symm A).extent = A := rfl
@[simp] lemma discreteConceptOrderIso_symm_apply_intent {S : Type*} (A : Set S) :
    ((discreteConceptOrderIso S).symm A).intent = Aᶜ := rfl

/-! ### 3. $E$-compatibility, graph-based $\mathcal{L}$-frames, complex algebras, and adjoints -/

section Compatibility
variable {Z : Type*} (G : ReflexiveGraph Z) {R : SetRel Z Z}
/-- $\Box$-$E$-compatibility of $R \subseteq Z \times Z$. -/
def IsBoxCompatible (R : SetRel Z Z) : Prop :=
  (∀ y, G.cl10 (relSqLower R {y}) ⊆ relSqLower R {y}) ∧
    (∀ b, G.cl01 (relSqUpper R {b}) ⊆ relSqUpper R {b})
/-- $\Diamond$-$E$-compatibility of $R \subseteq Z \times Z$. -/
def IsDiaCompatible (R : SetRel Z Z) : Prop :=
  (∀ b, G.cl01 (relSqLower R {b}) ⊆ relSqLower R {b}) ∧
    (∀ y, G.cl10 (relSqUpper R {y}) ⊆ relSqUpper R {y})
@[simp] lemma isBoxCompatible_iff : G.IsBoxCompatible R ↔
    (∀ y, G.cl10 (relSqLower R {y}) ⊆ relSqLower R {y}) ∧
      (∀ b, G.cl01 (relSqUpper R {b}) ⊆ relSqUpper R {b}) := Iff.rfl
@[simp] lemma isDiaCompatible_iff : G.IsDiaCompatible R ↔
    (∀ b, G.cl01 (relSqLower R {b}) ⊆ relSqLower R {b}) ∧
      (∀ y, G.cl10 (relSqUpper R {y}) ⊆ relSqUpper R {y}) := Iff.rfl
/-- Equivalence of singleton and arbitrary subset stability `(R^{[0]}[Y])^{[10]} ⊆ R^{[0]}[Y]`. -/
theorem cl10_relSqLower_singleton_iff_forall :
    (∀ y, G.cl10 (relSqLower R {y}) ⊆ relSqLower R {y}) ↔
      ∀ Y, G.cl10 (relSqLower R Y) ⊆ relSqLower R Y :=
  ⟨fun h _ _ ha y hy ↦ mem_relSqLower_singleton.mp
    (h y (G.cl10_mono (relSqLower_anti R (singleton_subset_iff.mpr hy)) ha)), fun h y ↦ h {y}⟩
/-- Equivalence of `(R^{[0]}[y])^{[10]} ⊆ R^{[0]}[y]` and `R^{[1]}[B] = R^{[1]}[B^{[10]}]`. -/
theorem cl10_relSqLower_singleton_iff_relSqUpper_cl10 :
    (∀ y, G.cl10 (relSqLower R {y}) ⊆ relSqLower R {y}) ↔
      ∀ B, relSqUpper R B = relSqUpper R (G.cl10 B) := by
  rw [cl10_relSqLower_singleton_iff_forall]
  refine ⟨fun h B ↦ subset_antisymm ?_ (relSqUpper_anti R (G.subset_cl10 B)), fun h Y ↦ ?_⟩
  · rw [← subset_relSqLower_iff_subset_relSqUpper]
    exact (G.cl10_mono (subset_relSqLower_iff_subset_relSqUpper.mpr Subset.rfl)).trans (h _)
  · rw [subset_relSqLower_iff_subset_relSqUpper, ← h]
    exact subset_relSqLower_iff_subset_relSqUpper.mp Subset.rfl
lemma cl01_relSqUpper_singleton_iff_forall :
    (∀ b, G.cl01 (relSqUpper R {b}) ⊆ relSqUpper R {b}) ↔
      ∀ B, G.cl01 (relSqUpper R B) ⊆ relSqUpper R B :=
  G.dualGraph.cl10_relSqLower_singleton_iff_forall (R := R.inv)
lemma cl01_relSqUpper_singleton_iff_relSqLower_cl01 :
    (∀ b, G.cl01 (relSqUpper R {b}) ⊆ relSqUpper R {b}) ↔
      ∀ Y, relSqLower R Y = relSqLower R (G.cl01 Y) :=
  G.dualGraph.cl10_relSqLower_singleton_iff_relSqUpper_cl10 (R := R.inv)

section CompatMethods
variable {G : ReflexiveGraph Z}
lemma IsBoxCompatible.cl10_relSqLower_eq (hR : G.IsBoxCompatible R) (Y) :
    G.cl10 (relSqLower R Y) = relSqLower R Y :=
  subset_antisymm ((G.cl10_relSqLower_singleton_iff_forall.mp hR.1) Y) (G.subset_cl10 _)
lemma IsBoxCompatible.cl01_relSqUpper_eq (hR : G.IsBoxCompatible R) (B) :
    G.cl01 (relSqUpper R B) = relSqUpper R B :=
  subset_antisymm ((G.cl01_relSqUpper_singleton_iff_forall.mp hR.2) B) (G.subset_cl01 _)
lemma IsBoxCompatible.relSqUpper_cl10 (hR : G.IsBoxCompatible R) (B) :
    relSqUpper R (G.cl10 B) = relSqUpper R B :=
  ((G.cl10_relSqLower_singleton_iff_relSqUpper_cl10.mp hR.1) B).symm
lemma IsBoxCompatible.relSqLower_cl01 (hR : G.IsBoxCompatible R) (Y) :
    relSqLower R (G.cl01 Y) = relSqLower R Y :=
  ((G.cl01_relSqUpper_singleton_iff_relSqLower_cl01.mp hR.2) Y).symm
lemma IsDiaCompatible.cl01_relSqLower_eq (hR : G.IsDiaCompatible R) (B) :
    G.cl01 (relSqLower R B) = relSqLower R B :=
  (show G.dualGraph.IsBoxCompatible R from hR).cl10_relSqLower_eq B
lemma IsDiaCompatible.cl10_relSqUpper_eq (hR : G.IsDiaCompatible R) (Y) :
    G.cl10 (relSqUpper R Y) = relSqUpper R Y :=
  (show G.dualGraph.IsBoxCompatible R from hR).cl01_relSqUpper_eq Y
lemma IsDiaCompatible.relSqUpper_cl01 (hR : G.IsDiaCompatible R) (Y) :
    relSqUpper R (G.cl01 Y) = relSqUpper R Y :=
  (show G.dualGraph.IsBoxCompatible R from hR).relSqUpper_cl10 Y
lemma IsDiaCompatible.relSqLower_cl10 (hR : G.IsDiaCompatible R) (B) :
    relSqLower R (G.cl10 B) = relSqLower R B :=
  (show G.dualGraph.IsBoxCompatible R from hR).relSqLower_cl01 B
end CompatMethods

lemma isDiaCompatible_inv_iff : G.IsDiaCompatible R.inv ↔ G.IsBoxCompatible R := and_comm
lemma isBoxCompatible_inv_iff : G.IsBoxCompatible R.inv ↔ G.IsDiaCompatible R := and_comm
lemma dualGraph_isDiaCompatible_iff :
    G.dualGraph.IsDiaCompatible R ↔ G.IsBoxCompatible R := Iff.rfl
lemma dualGraph_isBoxCompatible_iff :
    G.dualGraph.IsBoxCompatible R ↔ G.IsDiaCompatible R := Iff.rfl
lemma isBoxCompatible_edge : G.IsBoxCompatible G.edge :=
  ⟨fun y ↦ (G.downPolar_cl01 {y}).le, fun b ↦ (G.upPolar_cl10 {b}).le⟩
lemma isDiaCompatible_converseEdge : G.IsDiaCompatible G.converseEdge :=
  G.isDiaCompatible_inv_iff.mpr G.isBoxCompatible_edge
lemma isBoxCompatible_empty : G.IsBoxCompatible ∅ := ⟨fun _ _ _ _ _ h ↦ h, fun _ _ _ _ _ h ↦ h⟩
lemma isDiaCompatible_empty : G.IsDiaCompatible ∅ := ⟨fun _ _ _ _ _ h ↦ h, fun _ _ _ _ _ h ↦ h⟩

/-- Modal box operation $[R] : \mathbb{G}^+ \to \mathbb{G}^+$ for $\Box$-$E$-compatible $R$. -/
def boxOfCompatible (R : SetRel Z Z) (hR : G.IsBoxCompatible R) (c : G.ConceptLattice) :
    G.ConceptLattice :=
  ⟨relSqLower R c.intent, G.upPolar (relSqLower R c.intent), rfl, hR.cl10_relSqLower_eq c.intent⟩
/-- Modal diamond operation $\langle R \rangle : \mathbb{G}^+ \to \mathbb{G}^+$ for
$\Diamond$-$E$-compatible $R$. -/
def diaOfCompatible (R : SetRel Z Z) (hR : G.IsDiaCompatible R) (c : G.ConceptLattice) :
    G.ConceptLattice :=
  ⟨G.downPolar (relSqLower R c.extent), relSqLower R c.extent, hR.cl01_relSqLower_eq c.extent, rfl⟩
@[simp] lemma boxOfCompatible_extent (R) (hR : G.IsBoxCompatible R) (c) :
    (G.boxOfCompatible R hR c).extent = relSqLower R c.intent := rfl
@[simp] lemma boxOfCompatible_intent (R) (hR : G.IsBoxCompatible R) (c) :
    (G.boxOfCompatible R hR c).intent = G.upPolar (relSqLower R c.intent) := rfl
@[simp] lemma diaOfCompatible_extent (R) (hR : G.IsDiaCompatible R) (c) :
    (G.diaOfCompatible R hR c).extent = G.downPolar (relSqLower R c.extent) := rfl
@[simp] lemma diaOfCompatible_intent (R) (hR : G.IsDiaCompatible R) (c) :
    (G.diaOfCompatible R hR c).intent = relSqLower R c.extent := rfl
lemma gc_diaOfCompatible_inv_boxOfCompatible (R : SetRel Z Z) (hR : G.IsBoxCompatible R) :
    GaloisConnection (G.diaOfCompatible R.inv (G.isDiaCompatible_inv_iff.mpr hR))
      (G.boxOfCompatible R hR) := fun c d ↦ by
  rw [← Concept.intent_subset_intent_iff, diaOfCompatible_intent, relSqLower_inv,
    ← subset_relSqLower_iff_subset_relSqUpper, ← G.boxOfCompatible_extent R hR,
    Concept.extent_subset_extent_iff]
lemma gc_diaOfCompatible_boxOfCompatible_inv (R : SetRel Z Z) (hR : G.IsDiaCompatible R) :
    GaloisConnection (G.diaOfCompatible R hR)
      (G.boxOfCompatible R.inv (G.isBoxCompatible_inv_iff.mpr hR)) :=
  G.gc_diaOfCompatible_inv_boxOfCompatible R.inv (G.isBoxCompatible_inv_iff.mpr hR)
end Compatibility

lemma isBoxCompatible_discrete {S : Type*} (R : SetRel S S) : (discrete S).IsBoxCompatible R := by
  simp [IsBoxCompatible]
lemma isDiaCompatible_discrete {S : Type*} (R : SetRel S S) : (discrete S).IsDiaCompatible R := by
  simp [IsDiaCompatible]
end ReflexiveGraph

/-- A *graph-based $\mathcal{L}$-frame* $\mathbb{F} = (\mathbb{G}, R_\Diamond, R_\Box)$. -/
@[ext] structure GraphBasedFrame (Z : Type*) extends ReflexiveGraph Z where
  /-- Modal diamond relation $R_\Diamond \subseteq Z \times Z$. -/ relDia : SetRel Z Z
  /-- Modal box relation $R_\Box \subseteq Z \times Z$. -/ relBox : SetRel Z Z
  /-- $\Diamond$-$E$-compatibility of $R_\Diamond$. -/
  isDiaCompatible_relDia : toReflexiveGraph.IsDiaCompatible relDia
  /-- $\Box$-$E$-compatibility of $R_\Box$. -/
  isBoxCompatible_relBox : toReflexiveGraph.IsBoxCompatible relBox

namespace GraphBasedFrame
open ReflexiveGraph
section Basic
variable {Z : Type*} (F : GraphBasedFrame Z)
/-- Converse relation $R_{\Diamondblack} := R_\Box^{-1}$. -/
def relBlackDia : SetRel Z Z := F.relBox.inv
/-- Converse relation $R_{\blacksquare} := R_\Diamond^{-1}$. -/
def relBlackBox : SetRel Z Z := F.relDia.inv
@[simp] lemma mem_relBlackDia_iff {x a : Z} : (x, a) ∈ F.relBlackDia ↔ (a, x) ∈ F.relBox := Iff.rfl
@[simp] lemma mem_relBlackBox_iff {a x : Z} : (a, x) ∈ F.relBlackBox ↔ (x, a) ∈ F.relDia := Iff.rfl
/-- Converse polar identity $R_{\Diamondblack}^{[0]}[B] = R_\Box^{[1]}[B]$. -/
@[simp] theorem relSqLower_relBlackDia (B) : relSqLower F.relBlackDia B = relSqUpper F.relBox B :=
  rfl
@[simp] lemma relSqUpper_relBlackDia (Y) : relSqUpper F.relBlackDia Y = relSqLower F.relBox Y := rfl
@[simp] lemma relSqLower_relBlackBox (Y) : relSqLower F.relBlackBox Y = relSqUpper F.relDia Y := rfl
@[simp] lemma relSqUpper_relBlackBox (B) : relSqUpper F.relBlackBox B = relSqLower F.relDia B := rfl
lemma isDiaCompatible_relBlackDia : F.toReflexiveGraph.IsDiaCompatible F.relBlackDia :=
  F.toReflexiveGraph.isDiaCompatible_inv_iff.mpr F.isBoxCompatible_relBox
lemma isBoxCompatible_relBlackBox : F.toReflexiveGraph.IsBoxCompatible F.relBlackBox :=
  F.toReflexiveGraph.isBoxCompatible_inv_iff.mpr F.isDiaCompatible_relDia
/-- Complex algebra $[R_\Box]$ operation on $\mathbb{G}^+$. -/
def boxConcept (c : F.ConceptLattice) : F.ConceptLattice :=
  F.boxOfCompatible F.relBox F.isBoxCompatible_relBox c
/-- Complex algebra $\langle R_\Diamond \rangle$ operation on $\mathbb{G}^+$. -/
def diaConcept (c : F.ConceptLattice) : F.ConceptLattice :=
  F.diaOfCompatible F.relDia F.isDiaCompatible_relDia c
/-- Right-adjoint operation $[R_{\blacksquare}]$ on $\mathbb{G}^+$. -/
def blackBoxConcept (c : F.ConceptLattice) : F.ConceptLattice :=
  F.boxOfCompatible F.relBlackBox F.isBoxCompatible_relBlackBox c
/-- Left-adjoint operation $\langle R_{\Diamondblack} \rangle$ on $\mathbb{G}^+$. -/
def blackDiaConcept (c : F.ConceptLattice) : F.ConceptLattice :=
  F.diaOfCompatible F.relBlackDia F.isDiaCompatible_relBlackDia c
@[simp] lemma boxConcept_extent (c) : (F.boxConcept c).extent = relSqLower F.relBox c.intent := rfl
@[simp] lemma boxConcept_intent (c) :
    (F.boxConcept c).intent = F.upPolar (relSqLower F.relBox c.intent) := rfl
@[simp] lemma diaConcept_extent (c) :
    (F.diaConcept c).extent = F.downPolar (relSqLower F.relDia c.extent) := rfl
@[simp] lemma diaConcept_intent (c) : (F.diaConcept c).intent = relSqLower F.relDia c.extent := rfl
@[simp] lemma blackBoxConcept_extent (c) :
    (F.blackBoxConcept c).extent = relSqLower F.relBlackBox c.intent := rfl
@[simp] lemma blackBoxConcept_intent (c) :
    (F.blackBoxConcept c).intent = F.upPolar (relSqLower F.relBlackBox c.intent) := rfl
@[simp] lemma blackDiaConcept_extent (c) :
    (F.blackDiaConcept c).extent = F.downPolar (relSqLower F.relBlackDia c.extent) := rfl
@[simp] lemma blackDiaConcept_intent (c) :
    (F.blackDiaConcept c).intent = relSqLower F.relBlackDia c.extent := rfl
/-- Galois adjunction $\langle R_{\Diamondblack} \rangle \dashv [R_\Box]$ on $\mathbb{F}^+$. -/
theorem gc_blackDiaConcept_boxConcept : GaloisConnection F.blackDiaConcept F.boxConcept :=
  F.gc_diaOfCompatible_inv_boxOfCompatible F.relBox F.isBoxCompatible_relBox
/-- Galois adjunction $\langle R_\Diamond \rangle \dashv [R_{\blacksquare}]$ on $\mathbb{F}^+$. -/
theorem gc_diaConcept_blackBoxConcept : GaloisConnection F.diaConcept F.blackBoxConcept :=
  F.gc_diaOfCompatible_boxOfCompatible_inv F.relDia F.isDiaCompatible_relDia
lemma boxConcept_sInf (S) : F.boxConcept (sInf S) = ⨅ c ∈ S, F.boxConcept c :=
  F.gc_blackDiaConcept_boxConcept.u_sInf
lemma blackBoxConcept_sInf (S) : F.blackBoxConcept (sInf S) = ⨅ c ∈ S, F.blackBoxConcept c :=
  F.gc_diaConcept_blackBoxConcept.u_sInf
lemma diaConcept_sSup (S) : F.diaConcept (sSup S) = ⨆ c ∈ S, F.diaConcept c :=
  F.gc_diaConcept_blackBoxConcept.l_sSup
lemma blackDiaConcept_sSup (S) : F.blackDiaConcept (sSup S) = ⨆ c ∈ S, F.blackDiaConcept c :=
  F.gc_blackDiaConcept_boxConcept.l_sSup
@[simp] lemma boxConcept_top : F.boxConcept ⊤ = ⊤ := F.gc_blackDiaConcept_boxConcept.u_top
@[simp] lemma boxConcept_inf (a b) : F.boxConcept (a ⊓ b) = F.boxConcept a ⊓ F.boxConcept b :=
  F.gc_blackDiaConcept_boxConcept.u_inf
@[simp] lemma diaConcept_bot : F.diaConcept ⊥ = ⊥ := F.gc_diaConcept_blackBoxConcept.l_bot
@[simp] lemma diaConcept_sup (a b) : F.diaConcept (a ⊔ b) = F.diaConcept a ⊔ F.diaConcept b :=
  F.gc_diaConcept_blackBoxConcept.l_sup
/-- Complex algebra $\mathbb{F}^+$ as a `NormalLatticeExpansion`. -/
instance instNormalLatticeExpansion : NormalLatticeExpansion F.ConceptLattice where
  boxOp := F.boxConcept; diaOp := F.diaConcept
  boxOp_top := F.boxConcept_top; boxOp_inf := F.boxConcept_inf
  diaOp_bot := F.diaConcept_bot; diaOp_sup := F.diaConcept_sup
end Basic
end GraphBasedFrame

/-! ### 4. Kripke frame and graph-based frame bridge -/

/-- A *Kripke $\mathcal{L}$-frame* $\mathbb{X} = (W, R_\Diamond, R_\Box)$. -/
@[ext] structure KripkeLFrame (W : Type*) where
  /-- Diamond accessibility relation $R_\Diamond \subseteq W \times W$. -/ relDia : SetRel W W
  /-- Box accessibility relation $R_\Box \subseteq W \times W$. -/ relBox : SetRel W W

namespace KripkeLFrame
/-- Unimodal Kripke frame $(S, R)$ viewed as a Kripke $\mathcal{L}$-frame. -/
def ofSingle {S : Type*} (R : SetRel S S) : KripkeLFrame S := ⟨R, R⟩
@[simp] lemma ofSingle_relDia {S : Type*} (R : SetRel S S) : (ofSingle R).relDia = R := rfl
@[simp] lemma ofSingle_relBox {S : Type*} (R : SetRel S S) : (ofSingle R).relBox = R := rfl
end KripkeLFrame

namespace GraphBasedFrame
open ReflexiveGraph
section KripkeBridge
variable {S Z : Type*} (X : KripkeLFrame S) (R : SetRel S S)
/-- Graph-based frame $\mathbb{F}_{\mathbb{X}}$ associated with a Kripke $\mathcal{L}$-frame. -/
def ofKripkeLFrame : GraphBasedFrame S :=
  ⟨discrete S, X.relDia, X.relBox, isDiaCompatible_discrete _, isBoxCompatible_discrete _⟩
/-- Graph-based frame $\mathbb{F}_{\mathbb{X}}$ associated with a unimodal Kripke frame $(S, R)$. -/
def ofKripke : GraphBasedFrame S := ofKripkeLFrame (.ofSingle R)
/-- Associated Kripke $\mathcal{L}$-frame $(Z, R_\Diamond, R_\Box)$ of a graph-based frame. -/
def toKripkeLFrame (F : GraphBasedFrame Z) : KripkeLFrame Z := ⟨F.relDia, F.relBox⟩
/-- Associated unimodal Kripke relation $\mathbb{X}_{\mathbb{F}} = (Z, R_\Box)$ of a frame. -/
def toKripke (F : GraphBasedFrame Z) : SetRel Z Z := F.relBox
@[simp] lemma ofKripkeLFrame_toReflexiveGraph : (ofKripkeLFrame X).toReflexiveGraph = discrete S :=
  rfl
@[simp] lemma ofKripkeLFrame_edge : (ofKripkeLFrame X).edge = SetRel.id := rfl
@[simp] lemma ofKripkeLFrame_relDia : (ofKripkeLFrame X).relDia = X.relDia := rfl
@[simp] lemma ofKripkeLFrame_relBox : (ofKripkeLFrame X).relBox = X.relBox := rfl
@[simp] lemma ofKripke_toReflexiveGraph : (ofKripke R).toReflexiveGraph = discrete S := rfl
@[simp] lemma ofKripke_edge : (ofKripke R).edge = SetRel.id := rfl
@[simp] lemma ofKripke_relDia : (ofKripke R).relDia = R := rfl
@[simp] lemma ofKripke_relBox : (ofKripke R).relBox = R := rfl
lemma discreteConceptOrderIso_boxConcept_ofKripkeLFrame (c : (ofKripkeLFrame X).ConceptLattice) :
    discreteConceptOrderIso S ((ofKripkeLFrame X).boxConcept c) =
      X.relBox.core (discreteConceptOrderIso S c) := by
  change relSqLower X.relBox c.intent = X.relBox.core c.extent
  rw [(c.upperPolar_extent.symm).trans (discrete_upPolar c.extent), relSqLower_compl_eq_core]
lemma discreteConceptOrderIso_diaConcept_ofKripkeLFrame (c : (ofKripkeLFrame X).ConceptLattice) :
    discreteConceptOrderIso S ((ofKripkeLFrame X).diaConcept c) =
      X.relDia.preimage (discreteConceptOrderIso S c) := by
  change (discrete S).downPolar (relSqLower X.relDia c.extent) = X.relDia.preimage c.extent
  rw [discrete_downPolar, compl_relSqLower_eq_preimage]
/-- Complex-algebra box intertwining $\mathbb{F}_{\mathbb{X}}^+ \cong \mathbb{X}^+$ for $(S, R)$. -/
theorem discreteConceptOrderIso_boxConcept (c : (ofKripke R).ConceptLattice) :
    discreteConceptOrderIso S ((ofKripke R).boxConcept c) = R.core (discreteConceptOrderIso S c) :=
  discreteConceptOrderIso_boxConcept_ofKripkeLFrame (.ofSingle R) c
/-- Complex-algebra diamond intertwining $\mathbb{F}_{\mathbb{X}}^+ \cong \mathbb{X}^+$ for
$(S, R)$. -/
theorem discreteConceptOrderIso_diaConcept (c : (ofKripke R).ConceptLattice) :
    discreteConceptOrderIso S ((ofKripke R).diaConcept c) =
      R.preimage (discreteConceptOrderIso S c) :=
  discreteConceptOrderIso_diaConcept_ofKripkeLFrame (.ofSingle R) c
end KripkeBridge

/-- An isomorphism $\mathbb{F}_1 \cong \mathbb{F}_2$ of graph-based $\mathcal{L}$-frames. -/
structure Iso {Z₁ Z₂ : Type*} (F₁ : GraphBasedFrame Z₁) (F₂ : GraphBasedFrame Z₂) where
  /-- Underlying bijection. -/ equiv : Z₁ ≃ Z₂
  /-- Preservation of $E$. -/ map_edge {x y : Z₁} : (x, y) ∈ F₁.edge ↔ (equiv x, equiv y) ∈ F₂.edge
  /-- Preservation of $R_\Diamond$. -/
  map_relDia {x y : Z₁} : (x, y) ∈ F₁.relDia ↔ (equiv x, equiv y) ∈ F₂.relDia
  /-- Preservation of $R_\Box$. -/
  map_relBox {x y : Z₁} : (x, y) ∈ F₁.relBox ↔ (equiv x, equiv y) ∈ F₂.relBox

namespace Iso
section IsoOps
variable {Z Z₁ Z₂ Z₃ : Type*} {F₁ : GraphBasedFrame Z₁} {F₂ : GraphBasedFrame Z₂}
  {F₃ : GraphBasedFrame Z₃}
/-- Identity isomorphism of a graph-based $\mathcal{L}$-frame. -/
def refl (F : GraphBasedFrame Z) : Iso F F := ⟨Equiv.refl Z, Iff.rfl, Iff.rfl, Iff.rfl⟩
/-- Inverse isomorphism of a graph-based $\mathcal{L}$-frame isomorphism. -/
def symm (e : Iso F₁ F₂) : Iso F₂ F₁ where
  equiv := e.equiv.symm
  map_edge {x y} := by simpa using (e.map_edge (x := e.equiv.symm x) (y := e.equiv.symm y)).symm
  map_relDia {x y} := by simpa using (e.map_relDia (x := e.equiv.symm x) (y := e.equiv.symm y)).symm
  map_relBox {x y} := by simpa using (e.map_relBox (x := e.equiv.symm x) (y := e.equiv.symm y)).symm
/-- Composition of graph-based $\mathcal{L}$-frame isomorphisms. -/
def trans (e₁ : Iso F₁ F₂) (e₂ : Iso F₂ F₃) : Iso F₁ F₃ :=
  ⟨e₁.equiv.trans e₂.equiv, e₁.map_edge.trans e₂.map_edge, e₁.map_relDia.trans e₂.map_relDia,
    e₁.map_relBox.trans e₂.map_relBox⟩
/-- Order isomorphism $\mathbb{F}_1^+ \simeq_o \mathbb{F}_2^+$ induced by a frame isomorphism. -/
def conceptOrderIso (e : Iso F₁ F₂) : F₁.ConceptLattice ≃o F₂.ConceptLattice :=
  Concept.orderIsoCongr e.equiv e.equiv fun _ _ ↦ e.map_edge.not
lemma conceptOrderIso_boxConcept (e : Iso F₁ F₂) (c : F₁.ConceptLattice) :
    e.conceptOrderIso (F₁.boxConcept c) = F₂.boxConcept (e.conceptOrderIso c) := by
  apply Concept.ext; ext z₂; obtain ⟨z₁, rfl⟩ := e.equiv.surjective z₂
  simp only [conceptOrderIso, Concept.orderIsoCongr_apply_extent, e.equiv.injective.mem_set_image,
    Concept.orderIsoCongr_apply_intent, boxConcept_extent, mem_relSqLower_iff, mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, ← e.map_relBox]
lemma conceptOrderIso_diaConcept (e : Iso F₁ F₂) (c : F₁.ConceptLattice) :
    e.conceptOrderIso (F₁.diaConcept c) = F₂.diaConcept (e.conceptOrderIso c) := by
  apply Concept.ext'; ext z₂; obtain ⟨z₁, rfl⟩ := e.equiv.surjective z₂
  simp only [conceptOrderIso, Concept.orderIsoCongr_apply_intent, e.equiv.injective.mem_set_image,
    Concept.orderIsoCongr_apply_extent, diaConcept_intent, mem_relSqLower_iff, mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, ← e.map_relDia]
end IsoOps
end Iso

/-- Round-trip identity $\mathbb{X}_{\mathbb{F}_{\mathbb{X}}} = \mathbb{X}$ for Kripke frames. -/
@[simp] theorem toKripke_ofKripke {S} (R : SetRel S S) : (ofKripke R).toKripke = R := rfl
@[simp] lemma toKripkeLFrame_ofKripkeLFrame {S} (X : KripkeLFrame S) :
    (ofKripkeLFrame X).toKripkeLFrame = X := rfl
/-- Round-trip identity $\mathbb{F}_{\mathbb{X}_{\mathbb{F}}} = \mathbb{F}$ under $E = \Delta$ and
$R_\Diamond = R_\Box$. -/
theorem ofKripke_toKripke {Z} {F : GraphBasedFrame Z} (hE : F.edge = SetRel.id)
    (hR : F.relDia = F.relBox) : ofKripke F.toKripke = F := GraphBasedFrame.ext hE.symm hR.symm rfl
lemma nonempty_iso_ofKripke_toKripke {Z} {F : GraphBasedFrame Z} (hE : F.edge = SetRel.id)
    (hR : F.relDia = F.relBox) : Nonempty (Iso (ofKripke F.toKripke) F) :=
  ⟨ofKripke_toKripke hE hR ▸ Iso.refl F⟩
/-- The 3-state reflexive graph on `Fin 3` with path `0 → 1 → 2` and pentagon lattice $N_5$. -/
def pentagonGraph : ReflexiveGraph (Fin 3) :=
  ⟨{p : Fin 3 × Fin 3 | p.1 = p.2 ∨ (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 2)},
    ⟨fun _ ↦ Or.inl rfl⟩⟩
/-- Finite graph-based $\mathcal{L}$-frame on `pentagonGraph` with empty modal relations. -/
def pentagonFrame : GraphBasedFrame (Fin 3) :=
  ⟨pentagonGraph, ∅, ∅, pentagonGraph.isDiaCompatible_empty, pentagonGraph.isBoxCompatible_empty⟩
@[simp] lemma mem_pentagonGraph_edge {u v : Fin 3} :
    (u, v) ∈ pentagonGraph.edge ↔ u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := Iff.rfl
private lemma pentagonFrame_non_distrib :
    ∃ a b c : pentagonFrame.ConceptLattice, (a ⊔ b) ⊓ c ≠ (a ⊓ c) ⊔ (b ⊓ c) := by
  let a : pentagonFrame.ConceptLattice := pentagonGraph.atomConcept 2
  let b : pentagonFrame.ConceptLattice := pentagonGraph.atomConcept 0
  let c : pentagonFrame.ConceptLattice := pentagonGraph.coatomConcept 0
  have hac : a ≤ c := by change pentagonGraph.atomConcept 2 ≤ pentagonGraph.coatomConcept 0; simp
  have hab : a ⊔ b = ⊤ := Concept.ext' <| ((Concept.intent_sup a b).trans <|
    eq_empty_of_forall_notMem fun x hx ↦ by
      simp only [a, b, atomConcept_intent, mem_inter_iff, mem_upPolar_iff, mem_singleton_iff,
        forall_eq, mem_pentagonGraph_edge] at hx
      match x with | 0 | 1 | 2 => revert hx; decide).trans pentagonGraph.top_intent.symm
  have hbc : b ⊓ c = ⊥ := Concept.ext <| ((Concept.extent_inf b c).trans <|
    eq_empty_of_forall_notMem fun x hx ↦ by
      simp only [b, c, atomConcept_extent, coatomConcept_extent, cl10_def, mem_inter_iff,
        mem_downPolar_iff, mem_upPolar_iff, mem_singleton_iff, forall_eq] at hx
      have hx2 := hx.1 (x := 2) (by simp); have hx0 := hx.2
      simp only [mem_pentagonGraph_edge] at hx0 hx2
      match x with | 0 | 1 | 2 => revert hx0 hx2; decide).trans pentagonGraph.bot_extent.symm
  refine ⟨a, b, c, fun hEq ↦ ?_⟩
  rw [hab, top_inf_eq, inf_eq_left.mpr hac, hbc, sup_bot_eq] at hEq
  have h1a : (1 : Fin 3) ∈ a.extent := (congrArg Concept.extent hEq) ▸ (by simp [c])
  exact h1a (show (1 : Fin 3) ∈ pentagonGraph.upPolar {2} by simp) (Or.inl rfl)
lemma isEmpty_orderIso_ofKripke_pentagonFrame (S : Type*) (R : SetRel S S) :
    IsEmpty ((ofKripke R).ConceptLattice ≃o pentagonFrame.ConceptLattice) :=
  ⟨fun e ↦ let f : Set S ≃o pentagonFrame.ConceptLattice := (discreteConceptOrderIso S).symm.trans e
    let ⟨a, b, c, hne⟩ := pentagonFrame_non_distrib
    hne (by simpa only [map_inf, map_sup, OrderIso.apply_symm_apply] using
      congrArg f (inf_sup_right (f.symm a) (f.symm b) (f.symm c)))⟩
/-- No Kripke frame $(S, R)$ has associated graph-based frame isomorphic to `pentagonFrame`. -/
theorem isEmpty_iso_ofKripke_pentagonFrame (S : Type*) (R : SetRel S S) :
    IsEmpty (Iso (ofKripke R) pentagonFrame) :=
  ⟨fun e ↦ (isEmpty_orderIso_ofKripke_pentagonFrame S R).false e.conceptOrderIso⟩
end GraphBasedFrame

end Papers.arxiv_2403_14026
