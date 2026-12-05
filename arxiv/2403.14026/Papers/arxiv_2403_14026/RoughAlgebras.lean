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

public import PaperLib.Order.CompleteLattice.CompleteIrreducible
public import PaperLib.Order.Lattice.InvolutionLattice
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Probability.UniformOn
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2403_14026.RelationalApproximation

/-!
# Algebraic, Poset, Probabilistic, and Fuzzy Approaches to Rough Set Theory

Section 2.3 of Conradie, Manoorkar, Palmigiano, and Panettiere,
*"Modal reduction principles: a parametric shift to graphs"* (`arXiv:2403.14026v1`).

## Main declarations

- `TopologicalQuasiBooleanAlgebra`, `TqBa5`, `IntermediateAlgebra1`, `IntermediateAlgebra2`,
  `IntermediateAlgebra3`, `PreRoughAlgebra`, `RoughAlgebra`, `RoughLattice`, `RoughHeytingAlgebra`.
- `AbstractConceptualRoughAlgebra`, `ConceptualRoughAlgebra`, `ConceptualTqBa`, `ConceptualTqBa5`,
  `ConceptualIA1`, `ConceptualIA2`, `ConceptualPreRoughAlgebra`, `AbstractApproximationSpace`.
- `equivClass`, `roughMembership`, `probLowerAppr`, `probUpperAppr`, `fuzzyUpper`, `fuzzyLower`,
  `IsFuzzyReflexive`, `IsFuzzySymmetric`, `IsFuzzyTransitive`, `IsFuzzySerial`.

## Source correspondence

- `MRP_graph.tex`, §2.3 (`\label{ssec:algebraic review}`, `def:rough lattice`,
  `prop:correspondence Kripke`): rough algebra hierarchies, Cattaneo poset spaces, Yao rough
  membership and probabilistic approximations, and Wu–Zhang fuzzy approximation correspondences.

## Formalization Notes

In `MRP_graph.tex` (`arXiv:2403.14026v1`), lines 634–635 contain two subscript slips:
1. Line 634 writes "$R(x,y) = R(y,z)$" instead of "$R(x,y) = R(y,x)$" (`IsFuzzySymmetricLiteral`,
   `IsFuzzySymmetricLiteral.const_rel`, `not_isFuzzySymmetricLiteral_crispIdFuzzyRel`,
   `crispIdFuzzyRel_fuzzyLower_and_fuzzyUpper_symm`).
2. Line 635 writes "$\bigvee_y (R(x,y) \wedge R(y,x))$" instead of "$\bigvee_y (R(x,y) \wedge
   R(y,z))$" (`IsFuzzyTransitiveLiteral`, `isFuzzyTransitiveLiteral_chainFuzzyRel`,
   `not_fuzzyUpper_idempotent_chainFuzzyRel`).
-/

@[expose] public section
namespace Papers.arxiv_2403_14026

section KleenePreliminaries
/-- Scoped complete linear order structure on the three-element Kleene chain $\mathcal{L}_3$. -/
noncomputable scoped instance instCompleteLinearOrderKleeneThreeChain :
    CompleteLinearOrder KleeneThreeChain := Fintype.toCompleteLinearOrder KleeneThreeChain
/-- Interior operator on `KleeneThreeChain` sending `.top` to `.top` and others to `.bot`. -/
def kleeneRoughIntOp : KleeneThreeChain → KleeneThreeChain | .bot | .mid => .bot | .top => .top
/-- Closure operator on `KleeneThreeChain` sending `.bot` to `.bot` and others to `.top`. -/
def kleeneRoughClosOp : KleeneThreeChain → KleeneThreeChain | .bot => .bot | .mid | .top => .top
@[simp] lemma kleeneRoughIntOp_bot : kleeneRoughIntOp .bot = .bot := rfl
@[simp] lemma kleeneRoughIntOp_mid : kleeneRoughIntOp .mid = .bot := rfl
@[simp] lemma kleeneRoughIntOp_top : kleeneRoughIntOp .top = .top := rfl
@[simp] lemma kleeneRoughClosOp_bot : kleeneRoughClosOp .bot = .bot := rfl
@[simp] lemma kleeneRoughClosOp_mid : kleeneRoughClosOp .mid = .top := rfl
@[simp] lemma kleeneRoughClosOp_top : kleeneRoughClosOp .top = .top := rfl
private lemma kleene_himp_eval (a b : KleeneThreeChain) :
    a ⇨ b = if a ≤ b then .top else b := by
  refine le_antisymm ?_
    (le_himp_iff.mpr (by split_ifs with hab; exacts [inf_le_right.trans hab, inf_le_left]))
  split_ifs with hab
  · exact le_top
  · have hinf : a ⊓ (a ⇨ b) ≤ b := inf_himp_le
    exact (le_total (a ⇨ b) a).elim (fun h ↦ (inf_eq_right.mpr h) ▸ hinf) fun h ↦
      False.elim (not_le_of_gt (lt_of_not_ge hab) ((inf_eq_left.mpr h) ▸ hinf))
/-- The complete join-irreducible elements `{.mid, .top}` of `KleeneThreeChain` are join-dense. -/
theorem isSupDense_completeSupIrred_kleeneThreeChain :
    IsSupDense {x : KleeneThreeChain | CompleteSupIrred x} := by
  have hmid : CompleteSupIrred KleeneThreeChain.mid := by
    rw [completeSupIrred_iff]; intro S hS; by_contra hnot
    refine absurd (hS ▸ sSup_le fun y hy ↦ ?_ : KleeneThreeChain.mid ≤ .bot) (by decide)
    cases y with
    | bot => rfl | mid => exact False.elim (hnot hy)
    | top => exact False.elim (absurd (hS ▸ le_sSup hy : KleeneThreeChain.top ≤ .mid) (by decide))
  have htop : CompleteSupIrred KleeneThreeChain.top := by
    rw [completeSupIrred_iff]; intro S hS; by_contra hnot
    refine absurd (hS ▸ sSup_le fun y hy ↦ ?_ : KleeneThreeChain.top ≤ .mid) (by decide)
    cases y with | bot | mid => decide | top => exact False.elim (hnot hy)
  rw [isSupDense_iff]; rintro (_ | _ | _)
  · exact ⟨∅, Set.empty_subset _, sSup_empty.symm⟩
  · exact ⟨{.mid}, Set.singleton_subset_iff.mpr hmid, sSup_singleton.symm⟩
  · exact ⟨{.top}, Set.singleton_subset_iff.mpr htop, sSup_singleton.symm⟩
private lemma kleene_map_sInf {f : KleeneThreeChain → KleeneThreeChain} (hf : Monotone f)
    (htop : f ⊤ = ⊤) (A : Set KleeneThreeChain) : f (sInf A) = sInf (f '' A) := by
  rcases A.eq_empty_or_nonempty with rfl | hne; · simp [htop]
  obtain ⟨x, hmin⟩ := A.toFinite.exists_minimal hne
  have hle : ∀ y ∈ A, x ≤ y := fun y hy ↦ (le_total x y).elim id fun hyx ↦ hmin.2 hy hyx
  rw [le_antisymm (sInf_le hmin.1) (le_sInf hle)]
  exact le_antisymm (le_sInf fun _ ⟨y, hy, heq⟩ ↦ heq ▸ hf (hle y hy))
    (sInf_le (Set.mem_image_of_mem f hmin.1))
private lemma kleene_map_sSup {f : KleeneThreeChain → KleeneThreeChain} (hf : Monotone f)
    (hbot : f ⊥ = ⊥) (A : Set KleeneThreeChain) : f (sSup A) = sSup (f '' A) := by
  rcases A.eq_empty_or_nonempty with rfl | hne; · simp [hbot]
  obtain ⟨x, hmax⟩ := A.toFinite.exists_maximal hne
  have hge : ∀ y ∈ A, y ≤ x := fun y hy ↦ (le_total y x).elim id fun hxy ↦ hmax.2 hy hxy
  rw [le_antisymm (sSup_le hge) (le_sSup hmax.1)]
  exact le_antisymm (le_sSup (Set.mem_image_of_mem f hmax.1))
    (sSup_le fun _ ⟨y, hy, heq⟩ ↦ heq ▸ hf (hge y hy))
end KleenePreliminaries

/-- A Chakraborty–Banerjee **topological quasi-Boolean algebra** (`tqBa`). -/
class TopologicalQuasiBooleanAlgebra (L : Type*) extends InvolutionLattice.DeMorganAlgebra L where
  /-- Interior operator $I : L \to L$. -/
  intOp : L → L
  /-- Finite meet preservation $I(a \wedge b) = Ia \wedge Ib$. -/
  intOp_inf : ∀ a b : L, intOp (a ⊓ b) = intOp a ⊓ intOp b
  /-- Idempotence $I(Ia) = Ia$. -/
  intOp_idem : ∀ a : L, intOp (intOp a) = intOp a
  /-- Deflation $Ia \le a$. -/
  intOp_le : ∀ a : L, intOp a ≤ a
  /-- Top preservation $I\top = \top$. -/
  intOp_top : intOp ⊤ = ⊤

namespace TopologicalQuasiBooleanAlgebra
variable {L : Type*} [TopologicalQuasiBooleanAlgebra L]
attribute [simp] intOp_idem intOp_top
/-- Derived De Morgan closure operator $Ca := \neg I \neg a$. -/
def closOp (a : L) : L := InvolutionLattice.inv (intOp (InvolutionLattice.inv a))
lemma closOp_def (a : L) : closOp a = InvolutionLattice.inv (intOp (InvolutionLattice.inv a)) := rfl
/-- Monotonicity of `intOp`. -/
theorem intOp_mono : Monotone (intOp : L → L) := fun a b hab ↦
  inf_eq_left.mp ((intOp_inf a b).symm.trans (congrArg intOp (inf_eq_left.mpr hab)))
/-- Finite join preservation $C(a \vee b) = Ca \vee Cb$. -/
theorem closOp_sup (a b : L) : closOp (a ⊔ b) = closOp a ⊔ closOp b := by
  rw [closOp_def, InvolutionLattice.inv_sup, intOp_inf, InvolutionLattice.inv_inf]; rfl
@[simp] theorem closOp_bot : closOp (⊥ : L) = ⊥ := by
  rw [closOp_def, InvolutionLattice.inv_bot, intOp_top, InvolutionLattice.inv_top]
/-- Inflation law $a \le Ca$. -/
theorem le_closOp (a : L) : a ≤ closOp a := by
  rw [closOp_def, InvolutionLattice.le_inv_iff_inv_le]; exact intOp_le _
@[simp] theorem closOp_idem (a : L) : closOp (closOp a) = closOp a := by
  rw [closOp_def, closOp_def, InvolutionLattice.inv_inv, intOp_idem]
/-- Monotonicity of `closOp`. -/
theorem closOp_mono : Monotone (closOp : L → L) :=
  fun _ _ hab ↦ InvolutionLattice.inv_antitone (intOp_mono (InvolutionLattice.inv_antitone hab))
end TopologicalQuasiBooleanAlgebra

/-- A **topological quasi-Boolean algebra 5** (`tqBa5`) satisfies $C(Ia) = Ia$. -/
class TqBa5 (L : Type*) extends TopologicalQuasiBooleanAlgebra L where
  /-- Clopenness of interior elements $C(Ia) = Ia$. -/
  closOp_intOp : ∀ a : L, TopologicalQuasiBooleanAlgebra.closOp (intOp a) = intOp a
@[simp] theorem TqBa5.intOp_closOp {L : Type*} [TqBa5 L] (a : L) :
    TopologicalQuasiBooleanAlgebra.intOp (TopologicalQuasiBooleanAlgebra.closOp a) =
      TopologicalQuasiBooleanAlgebra.closOp a := by
  apply InvolutionLattice.inv_involutive.injective
  have h := TqBa5.closOp_intOp (InvolutionLattice.inv a)
  rw [TopologicalQuasiBooleanAlgebra.closOp_def] at h ⊢; rw [InvolutionLattice.inv_inv]; exact h
/-- An **intermediate algebra of type 1** (`IA1`) satisfies $Ia \vee \neg Ia = \top$. -/
class IntermediateAlgebra1 (L : Type*) extends TqBa5 L where
  /-- Excluded middle on interior elements $Ia \vee \neg Ia = \top$. -/
  intOp_sup_inv : ∀ a : L, intOp a ⊔ InvolutionLattice.inv (intOp a) = ⊤
/-- An **intermediate algebra of type 2** (`IA2`) satisfies $I(a \vee b) = Ia \vee Ib$. -/
class IntermediateAlgebra2 (L : Type*) extends TqBa5 L where
  /-- Finite join preservation $I(a \vee b) = Ia \vee Ib$. -/
  intOp_sup : ∀ a b : L, intOp (a ⊔ b) = intOp a ⊔ intOp b
/-- An **intermediate algebra of type 3** (`IA3`) determines order via $I$ and $C$. -/
class IntermediateAlgebra3 (L : Type*) extends TqBa5 L where
  /-- Order determination from interior and closure: $Ia \le Ib$ and $Ca \le Cb$ imply $a \le b$. -/
  le_of_intOp_le_of_closOp_le : ∀ {a b : L}, intOp a ≤ intOp b →
    TopologicalQuasiBooleanAlgebra.closOp a ≤ TopologicalQuasiBooleanAlgebra.closOp b → a ≤ b
/-- A **pre-rough algebra** (`pra`) is simultaneously `IA1`, `IA2`, and `IA3`. -/
class PreRoughAlgebra (L : Type*) extends
  IntermediateAlgebra1 L, IntermediateAlgebra2 L, IntermediateAlgebra3 L
/-- A **rough algebra** is a complete and completely distributive pre-rough algebra. -/
class RoughAlgebra (L : Type*) extends CompletelyDistribLattice L, PreRoughAlgebra L
/-- Non-Boolean `RoughAlgebra` instance on `KleeneThreeChain` ($\mathcal{L}_3$). -/
noncomputable instance instRoughAlgebraKleeneThreeChain : RoughAlgebra KleeneThreeChain where
  __ := (inferInstance : CompletelyDistribLattice KleeneThreeChain)
  __ := (inferInstance : InvolutionLattice.DeMorganAlgebra KleeneThreeChain)
  intOp := kleeneRoughIntOp; intOp_top := rfl; intOp_idem a := (by cases a <;> rfl)
  intOp_inf a b := (by cases a <;> cases b <;> rfl); intOp_le a := (by cases a <;> decide)
  closOp_intOp a := (by cases a <;> rfl); intOp_sup_inv a := (by cases a <;> rfl)
  intOp_sup a b := (by cases a <;> cases b <;> rfl)
  le_of_intOp_le_of_closOp_le {a b} := (by cases a <;> cases b <;> decide)

/-- A Kumar–Banerjee **rough lattice**. -/
class RoughLattice (L : Type*) extends CompletelyDistribLattice L where
  /-- Complete join-irreducibles join-generate $L$. -/
  isSupDense_completeSupIrred : IsSupDense {x : L | CompleteSupIrred x}
  /-- Lower approximation $I : L \to L$. -/
  intOp : L → L
  /-- Upper approximation $C : L \to L$. -/
  closOp : L → L
  /-- Complete meet preservation of $I$. -/
  intOp_sInf : ∀ A : Set L, intOp (sInf A) = sInf (intOp '' A)
  /-- Complete join preservation of $C$. -/
  closOp_sSup : ∀ A : Set L, closOp (sSup A) = sSup (closOp '' A)
  /-- Complete meet preservation of $C$. -/
  closOp_sInf : ∀ A : Set L, closOp (sInf A) = sInf (closOp '' A)
  /-- Complete join preservation of $I$. -/
  intOp_sSup : ∀ A : Set L, intOp (sSup A) = sSup (intOp '' A)
  /-- Deflation $Ia \le a$. -/
  intOp_le : ∀ a : L, intOp a ≤ a
  /-- Inflation $a \le Ca$. -/
  le_closOp : ∀ a : L, a ≤ closOp a
  /-- Top preservation $I\top = \top$. -/
  intOp_top : intOp ⊤ = ⊤
  /-- Bottom preservation $C\bot = \bot$. -/
  closOp_bot : closOp ⊥ = ⊥
  /-- Idempotence $I(Ia) = Ia$. -/
  intOp_idem : ∀ a : L, intOp (intOp a) = intOp a
  /-- Idempotence $C(Ca) = Ca$. -/
  closOp_idem : ∀ a : L, closOp (closOp a) = closOp a
  /-- Cross-idempotence $I(Ca) = Ca$. -/
  intOp_closOp : ∀ a : L, intOp (closOp a) = closOp a
  /-- Cross-idempotence $C(Ia) = Ia$. -/
  closOp_intOp : ∀ a : L, closOp (intOp a) = intOp a
  /-- Order determination: $Ia \le Ib$ and $Ca \le Cb$ imply $a \le b$. -/
  le_of_intOp_le_of_closOp_le : ∀ {a b : L}, intOp a ≤ intOp b → closOp a ≤ closOp b → a ≤ b
/-- A Kumar **rough Heyting algebra**. -/
class RoughHeytingAlgebra (L : Type*) extends RoughLattice L where
  /-- Lower approximation of Heyting implication $I(a \to b) = (Ia \to Ib) \wedge (Ca \to Cb)$. -/
  intOp_himp : ∀ a b : L, intOp (a ⇨ b) = (intOp a ⇨ intOp b) ⊓ (closOp a ⇨ closOp b)
  /-- Upper approximation of Heyting implication $C(a \to b) = Ca \to Cb$. -/
  closOp_himp : ∀ a b : L, closOp (a ⇨ b) = closOp a ⇨ closOp b
/-- Non-Boolean `RoughHeytingAlgebra` instance on `KleeneThreeChain` ($\mathcal{L}_3$). -/
noncomputable instance instRoughHeytingAlgebraKleeneThreeChain :
    RoughHeytingAlgebra KleeneThreeChain where
  __ := (inferInstance : CompletelyDistribLattice KleeneThreeChain)
  isSupDense_completeSupIrred := isSupDense_completeSupIrred_kleeneThreeChain
  intOp := kleeneRoughIntOp; closOp := kleeneRoughClosOp; intOp_top := rfl; closOp_bot := rfl
  intOp_sInf := (by exact kleene_map_sInf (fun a b ↦ by cases a <;> cases b <;> decide) rfl)
  closOp_sSup := (by exact kleene_map_sSup (fun a b ↦ by cases a <;> cases b <;> decide) rfl)
  closOp_sInf := (by exact kleene_map_sInf (fun a b ↦ by cases a <;> cases b <;> decide) rfl)
  intOp_sSup := (by exact kleene_map_sSup (fun a b ↦ by cases a <;> cases b <;> decide) rfl)
  intOp_le a := (by cases a <;> decide); le_closOp a := (by cases a <;> decide)
  intOp_idem a := (by cases a <;> rfl); closOp_idem a := (by cases a <;> rfl)
  intOp_closOp a := (by cases a <;> rfl); closOp_intOp a := (by cases a <;> rfl)
  le_of_intOp_le_of_closOp_le {a b} := (by cases a <;> cases b <;> decide)
  intOp_himp a b := (by simp only [kleene_himp_eval]; cases a <;> cases b <;> decide)
  closOp_himp a b := (by simp only [kleene_himp_eval]; cases a <;> cases b <;> decide)

/-- An **abstract conceptual rough algebra** (`acra`). -/
class AbstractConceptualRoughAlgebra (L : Type*) extends Lattice L, BoundedOrder L where
  /-- Lower modal operator $\Box : L \to L$. -/
  boxOp : L → L
  /-- Upper modal operator $\Diamond : L \to L$. -/
  diaOp : L → L
  /-- Top preservation $\Box \top = \top$. -/
  boxOp_top : boxOp ⊤ = ⊤
  /-- Binary meet preservation $\Box(a \wedge b) = \Box a \wedge \Box b$. -/
  boxOp_inf : ∀ a b : L, boxOp (a ⊓ b) = boxOp a ⊓ boxOp b
  /-- Bottom preservation $\Diamond \bot = \bot$. -/
  diaOp_bot : diaOp ⊥ = ⊥
  /-- Binary join preservation $\Diamond(a \vee b) = \Diamond a \vee \Diamond b$. -/
  diaOp_sup : ∀ a b : L, diaOp (a ⊔ b) = diaOp a ⊔ diaOp b
  /-- Modal dominance $\Box a \le \Diamond a$. -/
  boxOp_le_diaOp : ∀ a : L, boxOp a ≤ diaOp a
/-- A **conceptual rough algebra** (`cra`). -/
class ConceptualRoughAlgebra (L : Type*) extends
    CompleteLattice L, AbstractConceptualRoughAlgebra L where
  /-- Complete meet preservation $\Box(\bigwedge A) = \bigwedge \{\Box a \mid a \in A\}$. -/
  boxOp_sInf : ∀ A : Set L, boxOp (sInf A) = sInf (boxOp '' A)
  /-- Complete join preservation $\Diamond(\bigvee A) = \bigvee \{\Diamond a \mid a \in A\}$. -/
  diaOp_sSup : ∀ A : Set L, diaOp (sSup A) = sSup (diaOp '' A)
/-- Build a `ConceptualRoughAlgebra` from complete preservation laws and $\Box a \le \Diamond a$. -/
@[instance_reducible]
def ConceptualRoughAlgebra.ofCompletePreserving {L : Type*} [CompleteLattice L]
    (boxOp diaOp : L → L) (hbox : ∀ A : Set L, boxOp (sInf A) = sInf (boxOp '' A))
    (hdia : ∀ A : Set L, diaOp (sSup A) = sSup (diaOp '' A))
    (hle : ∀ a : L, boxOp a ≤ diaOp a) : ConceptualRoughAlgebra L where
  boxOp := boxOp; diaOp := diaOp; boxOp_le_diaOp := hle; boxOp_sInf := hbox; diaOp_sSup := hdia
  boxOp_top := (by simpa using hbox ∅); diaOp_bot := (by simpa using hdia ∅)
  boxOp_inf a b := (by have h := hbox {a, b}; rwa [sInf_pair, Set.image_pair, sInf_pair] at h)
  diaOp_sup a b := (by have h := hdia {a, b}; rwa [sSup_pair, Set.image_pair, sSup_pair] at h)

namespace AbstractConceptualRoughAlgebra
/-- Reflexive `acra` / `cra`: $\Box a \le a$ and $a \le \Diamond a$. -/
class IsReflexive (L : Type*) [AbstractConceptualRoughAlgebra L] : Prop where
  /-- Deflation $\Box a \le a$. -/
  boxOp_le : ∀ a : L, boxOp a ≤ a
  /-- Inflation $a \le \Diamond a$. -/
  le_diaOp : ∀ a : L, a ≤ diaOp a
/-- Transitive `acra` / `cra`: $\Box a \le \Box\Box a$ and $\Diamond\Diamond a \le \Diamond a$. -/
class IsTransitive (L : Type*) [AbstractConceptualRoughAlgebra L] : Prop where
  /-- Positive introspection $\Box a \le \Box\Box a$. -/
  boxOp_le_boxOp_boxOp : ∀ a : L, boxOp a ≤ boxOp (boxOp a)
  /-- Closure transitivity $\Diamond\Diamond a \le \Diamond a$. -/
  diaOp_diaOp_le_diaOp : ∀ a : L, diaOp (diaOp a) ≤ diaOp a
/-- Symmetric `acra` / `cra`: $a \le \Box\Diamond a$ and $\Diamond\Box a \le a$. -/
class IsSymmetric (L : Type*) [AbstractConceptualRoughAlgebra L] : Prop where
  /-- Brouwer inflation $a \le \Box\Diamond a$. -/
  le_boxOp_diaOp : ∀ a : L, a ≤ boxOp (diaOp a)
  /-- Brouwer deflation $\Diamond\Box a \le a$. -/
  diaOp_boxOp_le : ∀ a : L, diaOp (boxOp a) ≤ a
/-- Dense `acra` / `cra`: $\Box\Box a \le \Box a$ and $\Diamond a \le \Diamond\Diamond a$. -/
class IsDense (L : Type*) [AbstractConceptualRoughAlgebra L] : Prop where
  /-- Box density $\Box\Box a \le \Box a$. -/
  boxOp_boxOp_le_boxOp : ∀ a : L, boxOp (boxOp a) ≤ boxOp a
  /-- Diamond density $\Diamond a \le \Diamond\Diamond a$. -/
  diaOp_le_diaOp_diaOp : ∀ a : L, diaOp a ≤ diaOp (diaOp a)
end AbstractConceptualRoughAlgebra

/-- A **conceptual tqBa** is a reflexive and transitive abstract conceptual rough algebra. -/
class ConceptualTqBa (L : Type*) extends AbstractConceptualRoughAlgebra L where
  /-- Deflation $\Box a \le a$. -/
  boxOp_le : ∀ a : L, boxOp a ≤ a
  /-- Inflation $a \le \Diamond a$. -/
  le_diaOp : ∀ a : L, a ≤ diaOp a
  /-- Interior co-idempotence $\Box a \le \Box\Box a$. -/
  boxOp_le_boxOp_boxOp : ∀ a : L, boxOp a ≤ boxOp (boxOp a)
  /-- Closure idempotence $\Diamond\Diamond a \le \Diamond a$. -/
  diaOp_diaOp_le_diaOp : ∀ a : L, diaOp (diaOp a) ≤ diaOp a
/-- Every `ConceptualTqBa` is reflexive. -/
instance ConceptualTqBa.toIsReflexive {L : Type*} [ConceptualTqBa L] :
    AbstractConceptualRoughAlgebra.IsReflexive L := ⟨boxOp_le, le_diaOp⟩
/-- Every `ConceptualTqBa` is transitive. -/
instance ConceptualTqBa.toIsTransitive {L : Type*} [ConceptualTqBa L] :
    AbstractConceptualRoughAlgebra.IsTransitive L := ⟨boxOp_le_boxOp_boxOp, diaOp_diaOp_le_diaOp⟩
/-- Every `ConceptualTqBa` is dense. -/
instance ConceptualTqBa.toIsDense {L : Type*} [ConceptualTqBa L] :
    AbstractConceptualRoughAlgebra.IsDense L := ⟨fun _ ↦ boxOp_le _, fun _ ↦ le_diaOp _⟩
/-- A **conceptual tqBa5** has $\Diamond\Box a \le \Box a$ and $\Diamond a \le \Box\Diamond a$. -/
class ConceptualTqBa5 (L : Type*) extends ConceptualTqBa L where
  /-- Closure stability of box elements $\Diamond\Box a \le \Box a$. -/
  diaOp_boxOp_le_boxOp : ∀ a : L, diaOp (boxOp a) ≤ boxOp a
  /-- Interior stability of diamond elements $\Diamond a \le \Box\Diamond a$. -/
  diaOp_le_boxOp_diaOp : ∀ a : L, diaOp a ≤ boxOp (diaOp a)
/-- Every `ConceptualTqBa5` is symmetric. -/
instance ConceptualTqBa5.toIsSymmetric {L : Type*} [ConceptualTqBa5 L] :
    AbstractConceptualRoughAlgebra.IsSymmetric L :=
  ⟨fun a ↦ (ConceptualTqBa.le_diaOp a).trans (diaOp_le_boxOp_diaOp a),
    fun a ↦ (diaOp_boxOp_le_boxOp a).trans (ConceptualTqBa.boxOp_le a)⟩
/-- A **conceptual IA1** has subadditive $\Box$ and supermultiplicative $\Diamond$. -/
class ConceptualIA1 (L : Type*) extends ConceptualTqBa L where
  /-- Subadditivity $\Box(a \vee b) \le \Box a \vee \Box b$. -/
  boxOp_sup_le : ∀ a b : L, boxOp (a ⊔ b) ≤ boxOp a ⊔ boxOp b
  /-- Supermultiplicativity $\Diamond a \wedge \Diamond b \le \Diamond(a \wedge b)$. -/
  inf_diaOp_le : ∀ a b : L, diaOp a ⊓ diaOp b ≤ diaOp (a ⊓ b)
/-- A **conceptual IA2** determines order from $\Box$ and $\Diamond$. -/
class ConceptualIA2 (L : Type*) extends ConceptualTqBa L where
  /-- Order determination: $\Box a \le \Box b$ and $\Diamond a \le \Diamond b$ imply $a \le b$. -/
  le_of_boxOp_le_of_diaOp_le : ∀ {a b : L}, boxOp a ≤ boxOp b → diaOp a ≤ diaOp b → a ≤ b
/-- A **conceptual pre-rough algebra** joins `ConceptualTqBa5`, `ConceptualIA1`, `ConceptualIA2`. -/
class ConceptualPreRoughAlgebra (L : Type*) extends
  ConceptualTqBa5 L, ConceptualIA1 L, ConceptualIA2 L
/-- Non-Boolean `ConceptualRoughAlgebra` instance on `KleeneThreeChain` ($\mathcal{L}_3$). -/
noncomputable instance instConceptualRoughAlgebraKleeneThreeChain :
    ConceptualRoughAlgebra KleeneThreeChain where
  boxOp := kleeneRoughIntOp; diaOp := kleeneRoughClosOp; boxOp_top := rfl; diaOp_bot := rfl
  boxOp_inf a b := (by cases a <;> cases b <;> rfl); boxOp_le_diaOp a := (by cases a <;> decide)
  diaOp_sup a b := (by cases a <;> cases b <;> rfl)
  boxOp_sInf := (by exact kleene_map_sInf (fun a b ↦ by cases a <;> cases b <;> decide) rfl)
  diaOp_sSup := (by exact kleene_map_sSup (fun a b ↦ by cases a <;> cases b <;> decide) rfl)
/-- Non-Boolean `ConceptualPreRoughAlgebra` instance on `KleeneThreeChain` ($\mathcal{L}_3$). -/
noncomputable instance instConceptualPreRoughAlgebraKleeneThreeChain :
    ConceptualPreRoughAlgebra KleeneThreeChain where
  __ := instConceptualRoughAlgebraKleeneThreeChain.toAbstractConceptualRoughAlgebra
  boxOp_le a := (by cases a <;> decide); le_diaOp a := (by cases a <;> decide)
  boxOp_le_boxOp_boxOp a := (by cases a <;> decide)
  diaOp_diaOp_le_diaOp a := (by cases a <;> decide)
  diaOp_boxOp_le_boxOp a := (by cases a <;> decide)
  diaOp_le_boxOp_diaOp a := (by cases a <;> decide)
  boxOp_sup_le a b := (by cases a <;> cases b <;> decide)
  inf_diaOp_le a b := (by cases a <;> cases b <;> decide)
  le_of_boxOp_le_of_diaOp_le {a b} := (by cases a <;> cases b <;> decide)
/-- Every reflexive frame $(U, R)$ equips `Set U` with a `ConceptualRoughAlgebra` structure. -/
@[instance_reducible]
def setRelConceptualRoughAlgebra {U : Type*} (R : SetRel U U) [R.IsRefl] :
    ConceptualRoughAlgebra (Set U) :=
  ConceptualRoughAlgebra.ofCompletePreserving (relModalBox R) (relModalDia R)
    (fun A ↦ by rw [sInf_image]; ext u; simp only [Set.sInf_eq_sInter, Set.sInter_eq_biInter,
      relModalBox_iInter R, Set.iInf_eq_iInter])
    (fun A ↦ by rw [sSup_image]; ext u; simp only [Set.sSup_eq_sUnion, Set.sUnion_eq_biUnion,
      relModalDia_iUnion R, Set.iSup_eq_iUnion])
    (fun _ u hu ↦ ⟨u, mem_relModalBox_iff.mp hu u (R.refl u), R.refl u⟩)
/-- Every Pawlak approximation space $(U, R)$ equips `Set U` with a `ConceptualTqBa5` structure. -/
@[instance_reducible]
def setRelConceptualTqBa5 {U : Type*} (R : SetRel U U) [R.IsRefl] [R.IsSymm] [R.IsTrans] :
    ConceptualTqBa5 (Set U) where
  __ := (setRelConceptualRoughAlgebra R).toAbstractConceptualRoughAlgebra
  boxOp_le _ u hu := mem_relModalBox_iff.mp hu u (R.refl u); le_diaOp _ u hu := ⟨u, hu, R.refl u⟩
  boxOp_le_boxOp_boxOp _ _ hu := mem_relModalBox_iff.mpr fun _ huv ↦
    mem_relModalBox_iff.mpr fun _ hvw ↦ mem_relModalBox_iff.mp hu _ (R.trans huv hvw)
  diaOp_diaOp_le_diaOp := (by rintro _ _ ⟨_, ⟨w, hw, hvw⟩, huv⟩; exact ⟨w, hw, R.trans huv hvw⟩)
  diaOp_boxOp_le_boxOp _ _ := fun ⟨_, hv, huv⟩ ↦
    mem_relModalBox_iff.mpr fun _ huw ↦ mem_relModalBox_iff.mp hv _ (R.trans (R.symm huv) huw)
  diaOp_le_boxOp_diaOp _ _ := fun ⟨v, hv, huv⟩ ↦
    mem_relModalBox_iff.mpr fun _ huw ↦ ⟨v, hv, R.trans (R.symm huw) huv⟩

/-- Cattaneo's **abstract approximation space** on a bounded poset $(P, \le, \bot, \top)$. -/
@[ext]
structure AbstractApproximationSpace (P : Type*) [PartialOrder P] [BoundedOrder P] where
  /-- Subposet $\mathbb{O}(P)$ of open elements. -/
  openSet : Set P
  /-- Subposet $\mathbb{C}(P)$ of closed elements. -/
  closedSet : Set P
  /-- Membership $\bot \in \mathbb{O}(P)$. -/
  bot_mem_open : ⊥ ∈ openSet
  /-- Membership $\top \in \mathbb{O}(P)$. -/
  top_mem_open : ⊤ ∈ openSet
  /-- Membership $\bot \in \mathbb{C}(P)$. -/
  bot_mem_closed : ⊥ ∈ closedSet
  /-- Membership $\top \in \mathbb{C}(P)$. -/
  top_mem_closed : ⊤ ∈ closedSet
  /-- Inner approximation map $i : P \to P$. -/
  inner : P → P
  /-- Outer approximation map $c : P \to P$. -/
  outer : P → P
  /-- Every inner approximation lies in $\mathbb{O}(P)$. -/
  inner_mem : ∀ x : P, inner x ∈ openSet
  /-- Every outer approximation lies in $\mathbb{C}(P)$. -/
  outer_mem : ∀ x : P, outer x ∈ closedSet
  /-- Deflation $i(x) \le x$. -/
  inner_le : ∀ x : P, inner x ≤ x
  /-- Inflation $x \le c(x)$. -/
  le_outer : ∀ x : P, x ≤ outer x
  /-- Largest open lower bound property. -/
  le_inner_of_open : ∀ {α x : P}, α ∈ openSet → α ≤ x → α ≤ inner x
  /-- Least closed upper bound property. -/
  outer_le_of_closed : ∀ {γ x : P}, γ ∈ closedSet → x ≤ γ → outer x ≤ γ

namespace AbstractApproximationSpace
variable {P : Type*} [PartialOrder P] [BoundedOrder P] (𝒰 : AbstractApproximationSpace P)
/-- Characterization $i(x) = x \iff x \in \mathbb{O}(P)$ of open elements. -/
theorem inner_eq_self_iff {x : P} : 𝒰.inner x = x ↔ x ∈ 𝒰.openSet :=
  ⟨fun h ↦ h ▸ 𝒰.inner_mem x, fun hx ↦ le_antisymm (𝒰.inner_le x) (𝒰.le_inner_of_open hx le_rfl)⟩
/-- Characterization $c(x) = x \iff x \in \mathbb{C}(P)$ of closed elements. -/
theorem outer_eq_self_iff {x : P} : 𝒰.outer x = x ↔ x ∈ 𝒰.closedSet :=
  ⟨fun h ↦ h ▸ 𝒰.outer_mem x, fun hx ↦ le_antisymm (𝒰.outer_le_of_closed hx le_rfl) (𝒰.le_outer x)⟩
@[simp] theorem inner_idem (x : P) : 𝒰.inner (𝒰.inner x) = 𝒰.inner x :=
  𝒰.inner_eq_self_iff.mpr (𝒰.inner_mem x)
@[simp] theorem outer_idem (x : P) : 𝒰.outer (𝒰.outer x) = 𝒰.outer x :=
  𝒰.outer_eq_self_iff.mpr (𝒰.outer_mem x)
end AbstractApproximationSpace

/-- Cattaneo `AbstractApproximationSpace` induced on `Set S` by a reflexive transitive relation. -/
def setRelAbstractApproximationSpace {S : Type*} (R : SetRel S S) [R.IsRefl] [R.IsTrans] :
    AbstractApproximationSpace (Set S) where
  openSet := {Z : Set S | relModalBox R Z = Z}; closedSet := {Z : Set S | relModalDia R Z = Z}
  bot_mem_open :=
    Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ mem_relModalBox_iff.mp hs s (R.refl s)
  top_mem_open := relModalBox_univ R; bot_mem_closed := relModalDia_empty R
  top_mem_closed := Set.eq_univ_iff_forall.mpr fun s ↦ ⟨s, trivial, R.refl s⟩
  inner := relModalBox R; outer := relModalDia R
  inner_mem _ := Set.Subset.antisymm (fun u hu ↦ mem_relModalBox_iff.mp hu u (R.refl u))
    (fun _ hu ↦ mem_relModalBox_iff.mpr fun _ huv ↦
      mem_relModalBox_iff.mpr fun _ hvw ↦ mem_relModalBox_iff.mp hu _ (R.trans huv hvw))
  outer_mem _ := Set.Subset.antisymm (fun _ ⟨_, ⟨w, hw, hvw⟩, huv⟩ ↦ ⟨w, hw, R.trans huv hvw⟩)
    (fun u hu ↦ ⟨u, hu, R.refl u⟩)
  inner_le _ u hu := mem_relModalBox_iff.mp hu u (R.refl u); le_outer _ u hu := ⟨u, hu, R.refl u⟩
  le_inner_of_open hα hle := hα ▸ relModalBox_mono R hle
  outer_le_of_closed hγ hle := hγ ▸ relModalDia_mono R hle
/-- Cattaneo `AbstractApproximationSpace` on `KleeneThreeChain`. -/
def kleeneAbstractApproximationSpace :
    @AbstractApproximationSpace KleeneThreeChain _ KleeneThreeChain.instBoundedOrder where
  openSet := {.bot, .top}; closedSet := {.bot, .top}; inner := kleeneRoughIntOp
  outer := kleeneRoughClosOp; bot_mem_open := Or.inl rfl; top_mem_open := Or.inr rfl
  bot_mem_closed := Or.inl rfl; top_mem_closed := Or.inr rfl
  inner_mem x := (by cases x <;> simp); outer_mem x := (by cases x <;> simp)
  inner_le x := (by cases x <;> decide); le_outer x := (by cases x <;> decide)
  le_inner_of_open {α x} hα hle := by rcases hα with rfl | rfl <;> cases x <;> revert hle <;> decide
  outer_le_of_closed {γ x} hγ hle := by
    rcases hγ with rfl | rfl <;> cases x <;> revert hle <;> decide

section ProbabilisticApproximation
open MeasureTheory ProbabilityTheory
open scoped unitInterval
variable {U : Type*}
/-- Relational class $[x]_E := \{y \in U \mid (x, y) \in E\}$ of $x \in U$. -/
def equivClass (E : SetRel U U) (x : U) : Set U := {y : U | (x, y) ∈ E}
lemma equivClass_def (E : SetRel U U) (x : U) : equivClass E x = {y : U | (x, y) ∈ E} := rfl
@[simp, grind =] theorem mem_equivClass_iff {E : SetRel U U} {x y : U} :
    y ∈ equivClass E x ↔ (x, y) ∈ E := Iff.rfl
/-- Under symmetry and transitivity of $E$, $(x, y) \in E$ implies $[x]_E = [y]_E$. -/
theorem equivClass_eq_of_mem {E : SetRel U U} [E.IsSymm] [E.IsTrans] {x y : U}
    (hxy : (x, y) ∈ E) : equivClass E x = equivClass E y :=
  Set.ext fun _ ↦ ⟨fun hxz ↦ E.trans (E.symm hxy) hxz, fun hyz ↦ E.trans hxy hyz⟩

variable [MeasurableSpace U]
section RoughMembershipAPI
variable (P : Measure U) (E : SetRel U U)
/-- Yao's **rough membership** $\mu_A(x) := P(A \mid [x]_E)$ of $x \in U$ in $A \subseteq U$. -/
noncomputable def roughMembership (A : Set U) (x : U) : ℝ := (cond P (equivClass E x)).real A
lemma roughMembership_def (A : Set U) (x : U) :
    roughMembership P E A x = (cond P (equivClass E x)).real A := rfl
/-- Rough membership values are nonnegative. -/
theorem roughMembership_nonneg (A : Set U) (x : U) : 0 ≤ roughMembership P E A x :=
  ENNReal.toReal_nonneg
/-- Rough membership values are bounded above by $1$. -/
theorem roughMembership_le_one (A : Set U) (x : U) : roughMembership P E A x ≤ 1 := by
  rw [roughMembership_def, measureReal_def]
  rcases eq_zero_or_isProbabilityMeasure (cond P (equivClass E x)) with h0 | hprob
  · simp [h0]
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
/-- When $P$ is a probability measure and $P([x]_E) \ne 0$, $\mu_U(x) = 1$. -/
theorem roughMembership_univ [IsProbabilityMeasure P] {x : U} (hpos : P (equivClass E x) ≠ 0) :
    roughMembership P E Set.univ x = 1 :=
  let hprob : IsProbabilityMeasure (cond P (equivClass E x)) := cond_isProbabilityMeasure hpos
  @probReal_univ _ _ _ hprob
/-- Conditional probability ratio formula with positive denominator when $P([x]_E) \ne 0$. -/
theorem roughMembership_eq_div [IsFiniteMeasure P] (A : Set U) {x : U}
    (hms : MeasurableSet (equivClass E x)) (hpos : P (equivClass E x) ≠ 0) :
    0 < P.real (equivClass E x) ∧
      roughMembership P E A x = P.real (equivClass E x ∩ A) / P.real (equivClass E x) := by
  refine ⟨ENNReal.toReal_pos hpos (measure_ne_top P _), ?_⟩
  rw [roughMembership_def, measureReal_def, cond_apply hms, ENNReal.toReal_mul, ENNReal.toReal_inv,
    inv_mul_eq_div, measureReal_def, measureReal_def]
/-- Yao's parametric probabilistic lower approximation $\underline{\mathrm{appr}}_\alpha(A)$. -/
noncomputable def probLowerAppr (α β : I) (A : Set U) : Set U :=
  if β < α then {x : U | (α : ℝ) ≤ roughMembership P E A x}
  else if α = β ∧ α ≠ 0 then {x : U | (α : ℝ) < roughMembership P E A x} else ∅
/-- Yao's parametric probabilistic upper approximation $\overline{\mathrm{appr}}_\beta(A)$. -/
noncomputable def probUpperAppr (α β : I) (A : Set U) : Set U :=
  if β < α then {x : U | roughMembership P E A x < (β : ℝ)}
  else if α = β ∧ α ≠ 0 then {x : U | roughMembership P E A x ≤ (α : ℝ)} else ∅
@[simp] theorem probLowerAppr_of_lt {α β : I} (h : β < α) (A : Set U) :
    probLowerAppr P E α β A = {x | (α : ℝ) ≤ roughMembership P E A x} := by simp [probLowerAppr, h]
@[simp] theorem probUpperAppr_of_lt {α β : I} (h : β < α) (A : Set U) :
    probUpperAppr P E α β A = {x | roughMembership P E A x < (β : ℝ)} := by simp [probUpperAppr, h]
@[simp] theorem probLowerAppr_diag {α : I} (hα : α ≠ 0) (A : Set U) :
    probLowerAppr P E α α A = {x | (α : ℝ) < roughMembership P E A x} := by simp [probLowerAppr, hα]
@[simp] theorem probUpperAppr_diag {α : I} (hα : α ≠ 0) (A : Set U) :
    probUpperAppr P E α α A = {x | roughMembership P E A x ≤ (α : ℝ)} := by simp [probUpperAppr, hα]
end RoughMembershipAPI
/-- Concrete two-block equivalence relation `{{0, 1}, {2, 3}}` on `Fin 4`. -/
def fin4TwoBlockRel : SetRel (Fin 4) (Fin 4) := {(x, y) | x.val / 2 = y.val / 2}
/-- Reflexivity of `fin4TwoBlockRel`. -/
instance instIsReflFin4TwoBlockRel : fin4TwoBlockRel.IsRefl := ⟨fun _ ↦ rfl⟩
/-- Symmetry of `fin4TwoBlockRel`. -/
instance instIsSymmFin4TwoBlockRel : fin4TwoBlockRel.IsSymm := ⟨fun _ _ h ↦ h.symm⟩
/-- Transitivity of `fin4TwoBlockRel`. -/
instance instIsTransFin4TwoBlockRel : fin4TwoBlockRel.IsTrans := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
/-- Every equivalence class of `fin4TwoBlockRel` has nonzero uniform probability on `Fin 4`. -/
theorem uniformOn_fin4TwoBlockRel_equivClass_ne_zero (x : Fin 4) :
    uniformOn (Set.univ : Set (Fin 4)) (equivClass fin4TwoBlockRel x) ≠ 0 := by
  rw [ne_eq, uniformOn_eq_zero_iff Set.finite_univ, Set.univ_inter]
  exact Set.nonempty_iff_ne_empty.mp ⟨x, rfl⟩
end ProbabilisticApproximation

section FuzzyApproximation
open scoped unitInterval
/-- Scoped witness that $0 \le 1$ in $\mathbb{R}$, activating `CompleteLinearOrder unitInterval`. -/
scoped instance instFactZeroLEOneReal : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
private def symmDualIso : I ≃o Iᵒᵈ :=
  ⟨⟨fun x ↦ OrderDual.toDual (σ x), fun x ↦ σ (OrderDual.ofDual x), unitInterval.symm_symm,
    fun x ↦ congrArg OrderDual.toDual (unitInterval.symm_symm (OrderDual.ofDual x))⟩,
    unitInterval.symm_le_symm⟩
private lemma symm_inf (a b : I) : σ (a ⊓ b) = σ a ⊔ σ b :=
  congrArg OrderDual.ofDual (symmDualIso.map_inf a b)
private lemma symm_iSup {ι : Sort*} (f : ι → I) : σ (⨆ i, f i) = ⨅ i, σ (f i) :=
  congrArg OrderDual.ofDual (symmDualIso.map_iSup f)

variable {U W : Type*}
/-- Constant fuzzy subset $\hat{\alpha}(x) := \alpha$ on $W$. -/
def constFuzzy (α : I) : W → I := fun _ ↦ α
lemma constFuzzy_def (α : I) : (constFuzzy α : W → I) = fun _ ↦ α := rfl
@[simp, grind =] theorem constFuzzy_apply (α : I) (x : W) : constFuzzy α x = α := rfl
/-- Standard involutive fuzzy complement $(\neg A)(x) := 1 - A(x)$ on `W → unitInterval`. -/
def fuzzyNeg (A : W → I) : W → I := fun x ↦ σ (A x)
lemma fuzzyNeg_def (A : W → I) : fuzzyNeg A = fun x ↦ σ (A x) := rfl
@[simp, grind =] theorem fuzzyNeg_apply (A : W → I) (x : W) : fuzzyNeg A x = σ (A x) := rfl
@[simp] theorem fuzzyNeg_fuzzyNeg (A : W → I) : fuzzyNeg (fuzzyNeg A) = A :=
  funext fun x ↦ unitInterval.symm_symm (A x)
@[simp] theorem fuzzyNeg_le_fuzzyNeg_iff {A B : W → I} : fuzzyNeg A ≤ fuzzyNeg B ↔ B ≤ A :=
  ⟨fun h x ↦ unitInterval.symm_le_symm.mp (h x), fun h x ↦ unitInterval.symm_le_symm.mpr (h x)⟩
private lemma le_fuzzyNeg_iff {A B : W → I} : A ≤ fuzzyNeg B ↔ B ≤ fuzzyNeg A := by
  rw [← fuzzyNeg_le_fuzzyNeg_iff, fuzzyNeg_fuzzyNeg]
private lemma fuzzyNeg_le_iff {A B : W → I} : fuzzyNeg A ≤ B ↔ fuzzyNeg B ≤ A := by
  rw [← fuzzyNeg_le_fuzzyNeg_iff, fuzzyNeg_fuzzyNeg]
/-- Crisp indicator fuzzy subset $1_Y : W \to [0, 1]$ assigning $1$ on $Y$ and $0$ on $Y^c$. -/
noncomputable def crispFuzzy (Y : Set W) : W → I := Set.indicator Y (fun _ ↦ 1)
lemma crispFuzzy_def (Y : Set W) : crispFuzzy Y = Set.indicator Y (fun _ ↦ 1) := rfl
@[simp] theorem crispFuzzy_of_mem {Y : Set W} {y : W} (hy : y ∈ Y) : crispFuzzy Y y = 1 :=
  Set.indicator_of_mem hy _
@[simp] theorem crispFuzzy_of_notMem {Y : Set W} {y : W} (hy : y ∉ Y) : crispFuzzy Y y = 0 :=
  Set.indicator_of_notMem hy _
@[simp] theorem crispFuzzy_empty : crispFuzzy (∅ : Set W) = ⊥ := Set.indicator_empty _
@[simp] theorem crispFuzzy_univ : crispFuzzy (Set.univ : Set W) = ⊤ := Set.indicator_univ _
@[simp] theorem fuzzyNeg_crispFuzzy (Y : Set W) : fuzzyNeg (crispFuzzy Y) = crispFuzzy Yᶜ := by
  funext y; classical by_cases hy : y ∈ Y <;> simp [hy]

section FuzzyOperators
variable (R : U → W → I)
/-- Wu–Zhang fuzzy upper approximation $\overline{R}(A)(x) := \bigvee_y (R(x, y) \wedge A(y))$. -/
noncomputable def fuzzyUpper (A : W → I) (x : U) : I := ⨆ y : W, R x y ⊓ A y
/-- Wu–Zhang fuzzy lower approximation on `W → unitInterval`. -/
noncomputable def fuzzyLower (A : W → I) (x : U) : I := ⨅ y : W, σ (R x y) ⊔ A y
lemma fuzzyUpper_def (A : W → I) (x : U) : fuzzyUpper R A x = ⨆ y, R x y ⊓ A y := rfl
lemma fuzzyLower_def (A : W → I) (x : U) : fuzzyLower R A x = ⨅ y, σ (R x y) ⊔ A y := rfl
/-- De Morgan duality $\underline{R}(A) = \neg \overline{R}(\neg A)$ for fuzzy approximations. -/
theorem fuzzyLower_eq_fuzzyNeg_fuzzyUpper_fuzzyNeg (A : W → I) :
    fuzzyLower R A = fuzzyNeg (fuzzyUpper R (fuzzyNeg A)) := by
  funext x; simp only [fuzzyLower_def, fuzzyNeg_apply, fuzzyUpper_def, symm_iSup, symm_inf,
    unitInterval.symm_symm]
/-- De Morgan duality $\overline{R}(A) = \neg \underline{R}(\neg A)$ for fuzzy approximations. -/
theorem fuzzyUpper_eq_fuzzyNeg_fuzzyLower_fuzzyNeg (A : W → I) :
    fuzzyUpper R A = fuzzyNeg (fuzzyLower R (fuzzyNeg A)) := by
  rw [fuzzyLower_eq_fuzzyNeg_fuzzyUpper_fuzzyNeg, fuzzyNeg_fuzzyNeg, fuzzyNeg_fuzzyNeg]
/-- Constant-shift law $\underline{R}(A \vee \hat{\alpha}) = \underline{R}(A) \vee \hat{\alpha}$. -/
theorem fuzzyLower_sup_constFuzzy (A : W → I) (α : I) :
    fuzzyLower R (A ⊔ constFuzzy α) = fuzzyLower R A ⊔ constFuzzy α := by
  funext x; simp only [fuzzyLower_def, Pi.sup_apply, constFuzzy_apply, ← sup_assoc, iInf_sup_eq]
/-- Constant-shift law for `fuzzyUpper` with constant fuzzy sets. -/
theorem fuzzyUpper_inf_constFuzzy (A : W → I) (α : I) :
    fuzzyUpper R (A ⊓ constFuzzy α) = fuzzyUpper R A ⊓ constFuzzy α := by
  funext x; simp only [fuzzyUpper_def, Pi.inf_apply, constFuzzy_apply, ← inf_assoc, iSup_inf_eq]
/-- Binary meet preservation of `fuzzyLower`. -/
theorem fuzzyLower_inf (A B : W → I) : fuzzyLower R (A ⊓ B) = fuzzyLower R A ⊓ fuzzyLower R B := by
  funext x; simp only [fuzzyLower_def, Pi.inf_apply, sup_inf_left, iInf_inf_eq]
/-- Binary join preservation of `fuzzyUpper`. -/
theorem fuzzyUpper_sup (A B : W → I) : fuzzyUpper R (A ⊔ B) = fuzzyUpper R A ⊔ fuzzyUpper R B := by
  funext x; simp only [fuzzyUpper_def, Pi.sup_apply, inf_sup_left, iSup_sup_eq]
/-- Complete indexed meet preservation of `fuzzyLower`. -/
theorem fuzzyLower_iInf {ι : Sort*} (f : ι → W → I) :
    fuzzyLower R (⨅ i, f i) = ⨅ i, fuzzyLower R (f i) := by
  funext x; simp only [fuzzyLower_def, iInf_apply, sup_iInf_eq]; exact iInf_comm
/-- Complete indexed join preservation of `fuzzyUpper`. -/
theorem fuzzyUpper_iSup {ι : Sort*} (f : ι → W → I) :
    fuzzyUpper R (⨆ i, f i) = ⨆ i, fuzzyUpper R (f i) := by
  funext x; simp only [fuzzyUpper_def, iSup_apply, inf_iSup_eq]; exact iSup_comm
@[simp] theorem fuzzyUpper_crispFuzzy_singleton (z : W) (x : U) :
    fuzzyUpper R (crispFuzzy {z}) x = R x z := by
  have h1 : (1 : I) = ⊤ := rfl
  refine le_antisymm (iSup_le fun y ↦ ?_) (le_iSup_of_le z (by simp [h1]))
  classical by_cases hy : y = z; · exact hy ▸ inf_le_left
  simp [crispFuzzy_of_notMem (Set.mem_singleton_iff.not.mpr hy)]
@[simp] theorem fuzzyLower_crispFuzzy_compl_singleton (z : W) (x : U) :
    fuzzyLower R (crispFuzzy {z}ᶜ) x = σ (R x z) := by
  rw [fuzzyLower_eq_fuzzyNeg_fuzzyUpper_fuzzyNeg, fuzzyNeg_apply, fuzzyNeg_crispFuzzy, compl_compl,
    fuzzyUpper_crispFuzzy_singleton]
@[simp] theorem fuzzyUpper_bot : fuzzyUpper R ⊥ = ⊥ := funext fun _ ↦ by simp [fuzzyUpper_def]
@[simp] theorem fuzzyLower_top : fuzzyLower R ⊤ = ⊤ := funext fun _ ↦ by simp [fuzzyLower_def]
end FuzzyOperators

/-- A fuzzy relation $R : W \to W \to [0, 1]$ is **reflexive** if $\forall x,\, R(x, x) = 1$. -/
def IsFuzzyReflexive (R : W → W → I) : Prop := ∀ x : W, R x x = 1
/-- A fuzzy relation $R : W \to W \to [0, 1]$ is **symmetric** if $R(x, y) = R(y, x)$ everywhere. -/
def IsFuzzySymmetric (R : W → W → I) : Prop := ∀ x y : W, R x y = R y x
/-- A fuzzy relation is **transitive** if $\bigvee_y (R(x, y) \wedge R(y, z)) \le R(x, z)$. -/
def IsFuzzyTransitive (R : W → W → I) : Prop := ∀ x z : W, (⨆ y : W, R x y ⊓ R y z) ≤ R x z
/-- A fuzzy relation is **serial** if every $x \in W$ admits some $y \in W$ with $R(x, y) = 1$. -/
def IsFuzzySerial (R : W → W → I) : Prop := ∀ x : W, ∃ y : W, R x y = 1

section FuzzyCorrespondence
variable {R : W → W → I}
@[simp, grind =] theorem isFuzzyReflexive_iff : IsFuzzyReflexive R ↔ ∀ x, R x x = 1 := Iff.rfl
@[simp, grind =] theorem isFuzzySymmetric_iff : IsFuzzySymmetric R ↔ ∀ x y, R x y = R y x := Iff.rfl
@[simp, grind =] theorem isFuzzyTransitive_iff :
    IsFuzzyTransitive R ↔ ∀ x z, (⨆ y, R x y ⊓ R y z) ≤ R x z := Iff.rfl
@[simp, grind =] theorem isFuzzySerial_iff : IsFuzzySerial R ↔ ∀ x, ∃ y, R x y = 1 := Iff.rfl

/-- Fuzzy reflexivity correspondence via upper approximations: $A \le \overline{R}(A)$. -/
theorem isFuzzyReflexive_iff_le_fuzzyUpper : IsFuzzyReflexive R ↔ ∀ A, A ≤ fuzzyUpper R A := by
  have h1 : (1 : I) = ⊤ := rfl
  refine ⟨fun hR A x ↦ le_iSup_of_le x (by rw [hR x, h1, top_inf_eq]), fun h x ↦ ?_⟩
  have hx := h (crispFuzzy {x}) x
  rw [crispFuzzy_of_mem (Set.mem_singleton x), fuzzyUpper_crispFuzzy_singleton, h1] at hx
  exact top_unique hx
/-- Fuzzy reflexivity correspondence via lower approximations: $\underline{R}(A) \le A$. -/
theorem isFuzzyReflexive_iff_fuzzyLower_le : IsFuzzyReflexive R ↔ ∀ A, fuzzyLower R A ≤ A := by
  rw [isFuzzyReflexive_iff_le_fuzzyUpper]; refine ⟨fun h A ↦ ?_, fun h A ↦ ?_⟩
  · rw [fuzzyLower_eq_fuzzyNeg_fuzzyUpper_fuzzyNeg, fuzzyNeg_le_iff]; exact h (fuzzyNeg A)
  · rw [fuzzyUpper_eq_fuzzyNeg_fuzzyLower_fuzzyNeg, le_fuzzyNeg_iff]; exact h (fuzzyNeg A)
/-- Fuzzy symmetry correspondence via lower approximations of singleton complements. -/
theorem isFuzzySymmetric_iff_fuzzyLower_compl_singleton :
    IsFuzzySymmetric R ↔ ∀ x y : W, fuzzyLower R (crispFuzzy {x}ᶜ) y =
      fuzzyLower R (crispFuzzy {y}ᶜ) x := by
  simp only [isFuzzySymmetric_iff, fuzzyLower_crispFuzzy_compl_singleton, unitInterval.symm_inj]
  exact ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩
/-- Fuzzy symmetry correspondence via upper approximations of singletons. -/
theorem isFuzzySymmetric_iff_fuzzyUpper_singleton :
    IsFuzzySymmetric R ↔ ∀ x y : W, fuzzyUpper R (crispFuzzy {x}) y =
      fuzzyUpper R (crispFuzzy {y}) x := by
  simp only [isFuzzySymmetric_iff, fuzzyUpper_crispFuzzy_singleton]
  exact ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩
/-- Fuzzy transitivity correspondence via $\overline{R}(\overline{R}(A)) \le \overline{R}(A)$. -/
theorem isFuzzyTransitive_iff_fuzzyUpper_fuzzyUpper_le :
    IsFuzzyTransitive R ↔ ∀ A, fuzzyUpper R (fuzzyUpper R A) ≤ fuzzyUpper R A := by
  refine ⟨fun hR A x ↦ iSup_le fun y ↦ ?_, fun h x z ↦ ?_⟩
  · rw [fuzzyUpper_def, inf_iSup_eq]; refine iSup_le fun z ↦ le_iSup_of_le z ?_
    rw [← inf_assoc]
    exact inf_le_inf_right (A z) ((le_iSup (fun y' ↦ R x y' ⊓ R y' z) y).trans (hR x z))
  · have hxz := h (crispFuzzy {z}) x
    rwa [funext (fuzzyUpper_crispFuzzy_singleton R z), fuzzyUpper_def] at hxz
/-- Fuzzy transitivity correspondence via $\underline{R}(A) \le \underline{R}(\underline{R}(A))$. -/
theorem isFuzzyTransitive_iff_fuzzyLower_le_fuzzyLower :
    IsFuzzyTransitive R ↔ ∀ A, fuzzyLower R A ≤ fuzzyLower R (fuzzyLower R A) := by
  rw [isFuzzyTransitive_iff_fuzzyUpper_fuzzyUpper_le]
  have hiter : ∀ B : W → I,
      fuzzyLower R (fuzzyLower R B) = fuzzyNeg (fuzzyUpper R (fuzzyUpper R (fuzzyNeg B))) :=
    fun B ↦ (fuzzyLower_eq_fuzzyNeg_fuzzyUpper_fuzzyNeg R _).trans
      (by rw [fuzzyLower_eq_fuzzyNeg_fuzzyUpper_fuzzyNeg R B, fuzzyNeg_fuzzyNeg])
  refine ⟨fun h A ↦ ?_, fun h A ↦ ?_⟩
  · rw [hiter A, fuzzyLower_eq_fuzzyNeg_fuzzyUpper_fuzzyNeg R A, fuzzyNeg_le_fuzzyNeg_iff]
    exact h (fuzzyNeg A)
  · have h' := h (fuzzyNeg A)
    rwa [hiter (fuzzyNeg A), fuzzyLower_eq_fuzzyNeg_fuzzyUpper_fuzzyNeg R (fuzzyNeg A),
      fuzzyNeg_fuzzyNeg, fuzzyNeg_le_fuzzyNeg_iff] at h'
/-- On a finite universe $W$, $R$ is fuzzy-serial iff $\overline{R}(\top) = \top$. -/
theorem isFuzzySerial_iff_fuzzyUpper_top [Finite W] : IsFuzzySerial R ↔ fuzzyUpper R ⊤ = ⊤ := by
  have h1 : (1 : I) = ⊤ := rfl
  refine ⟨fun hR ↦ funext fun x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hR x; exact top_unique (le_iSup_of_le y (by simp [hy, h1]))
  · have hx : (⨆ y : W, R x y) = ⊤ := by simpa [fuzzyUpper_def] using congr_fun h x
    obtain ⟨_, ⟨y, rfl⟩, hmax⟩ := (Set.finite_range (R x)).exists_maximal ⟨R x x, x, rfl⟩
    exact ⟨y, top_unique (hx ▸ iSup_le fun z ↦
      (le_total (R x z) (R x y)).elim id fun hyz ↦ hmax ⟨z, rfl⟩ hyz)⟩
/-- On a finite universe $W$, $R$ is fuzzy-serial iff $\underline{R}(\bot) = \bot$. -/
theorem isFuzzySerial_iff_fuzzyLower_bot [Finite W] : IsFuzzySerial R ↔ fuzzyLower R ⊥ = ⊥ := by
  rw [isFuzzySerial_iff_fuzzyUpper_top]
  have hbot : fuzzyNeg (⊥ : W → I) = ⊤ := funext fun _ ↦ unitInterval.symm_zero
  have htop : fuzzyNeg (⊤ : W → I) = ⊥ := funext fun _ ↦ unitInterval.symm_one
  rw [fuzzyLower_eq_fuzzyNeg_fuzzyUpper_fuzzyNeg, hbot]
  exact ⟨fun h ↦ by rw [h, htop], fun h ↦ by
    have h' := congrArg fuzzyNeg h; rwa [fuzzyNeg_fuzzyNeg, hbot] at h'⟩
/-- On finite $W$, fuzzy seriality is equivalent to $\overline{R}(\hat{\alpha}) = \hat{\alpha}$. -/
theorem isFuzzySerial_iff_fuzzyUpper_constFuzzy [Finite W] :
    IsFuzzySerial R ↔ ∀ α, fuzzyUpper R (constFuzzy α) = constFuzzy α := by
  have h1 : (1 : I) = ⊤ := rfl
  refine ⟨fun hR α ↦ funext fun x ↦ ?_, fun h ↦ isFuzzySerial_iff_fuzzyUpper_top.mpr (h ⊤)⟩
  obtain ⟨y, hy⟩ := hR x
  exact le_antisymm (iSup_le fun _ ↦ inf_le_right) (le_iSup_of_le y (by simp [hy, h1]))
/-- On finite $W$, fuzzy seriality is equivalent to $\underline{R}(\hat{\alpha}) = \hat{\alpha}$. -/
theorem isFuzzySerial_iff_fuzzyLower_constFuzzy [Finite W] :
    IsFuzzySerial R ↔ ∀ α, fuzzyLower R (constFuzzy α) = constFuzzy α := by
  rw [isFuzzySerial_iff_fuzzyUpper_constFuzzy]
  have hneg : ∀ α : I, fuzzyNeg (constFuzzy α : W → I) = constFuzzy (σ α) := fun _ ↦ rfl
  have hss : ∀ α : I, fuzzyNeg (constFuzzy (σ α) : W → I) = constFuzzy α :=
    fun α ↦ funext fun _ ↦ unitInterval.symm_symm α
  exact ⟨fun h α ↦ by rw [fuzzyLower_eq_fuzzyNeg_fuzzyUpper_fuzzyNeg, hneg, h, hss],
    fun h α ↦ by rw [fuzzyUpper_eq_fuzzyNeg_fuzzyLower_fuzzyNeg, hneg, h, hss]⟩
/-- On finite $W$, $R$ is fuzzy-serial iff $\underline{R}(A) \le \overline{R}(A)$ for every $A$. -/
theorem isFuzzySerial_iff_fuzzyLower_le_fuzzyUpper [Finite W] :
    IsFuzzySerial R ↔ ∀ A, fuzzyLower R A ≤ fuzzyUpper R A := by
  have h0 : (0 : I) = ⊥ := rfl; have h1 : (1 : I) = ⊤ := rfl
  refine ⟨fun hR A x ↦ ?_, fun h ↦ isFuzzySerial_iff_fuzzyLower_bot.mpr
    (le_bot_iff.mp (by simpa [fuzzyUpper_bot] using h ⊥))⟩
  obtain ⟨y, hy⟩ := hR x
  have hlo : fuzzyLower R A x ≤ A y := (iInf_le _ y).trans (by simp [hy, h0])
  exact hlo.trans (le_iSup_of_le y (by simp [hy, h1]))
end FuzzyCorrespondence

/-- Universally quantified three-variable condition $\forall x\, y\, z,\, R(x, y) = R(y, z)$. -/
def IsFuzzySymmetricLiteral (R : W → W → I) : Prop := ∀ x y z : W, R x y = R y z
/-- Under `IsFuzzySymmetricLiteral`, every pair of entries of $R$ is equal. -/
theorem IsFuzzySymmetricLiteral.const_rel {R : W → W → I} (h : IsFuzzySymmetricLiteral R)
    (x₁ y₁ x₂ y₂ : W) : R x₁ y₁ = R x₂ y₂ := (h x₁ y₁ x₂).trans (h y₁ x₂ y₂)
/-- Crisp identity fuzzy relation on `Fin 2`. -/
def crispIdFuzzyRel : Fin 2 → Fin 2 → I := fun x y ↦ if x = y then 1 else 0
/-- `crispIdFuzzyRel` satisfies both singleton-approximation characterizations of fuzzy symmetry. -/
theorem crispIdFuzzyRel_fuzzyLower_and_fuzzyUpper_symm :
    (∀ x y : Fin 2, fuzzyLower crispIdFuzzyRel (crispFuzzy {x}ᶜ) y =
        fuzzyLower crispIdFuzzyRel (crispFuzzy {y}ᶜ) x) ∧
    (∀ x y : Fin 2, fuzzyUpper crispIdFuzzyRel (crispFuzzy {x}) y =
        fuzzyUpper crispIdFuzzyRel (crispFuzzy {y}) x) := by
  have hsymm : IsFuzzySymmetric crispIdFuzzyRel := fun x y ↦ by simp [crispIdFuzzyRel, eq_comm]
  exact ⟨isFuzzySymmetric_iff_fuzzyLower_compl_singleton.mp hsymm,
    isFuzzySymmetric_iff_fuzzyUpper_singleton.mp hsymm⟩
/-- The crisp identity relation `crispIdFuzzyRel` on `Fin 2` refutes `IsFuzzySymmetricLiteral`. -/
theorem not_isFuzzySymmetricLiteral_crispIdFuzzyRel : ¬ IsFuzzySymmetricLiteral crispIdFuzzyRel :=
  fun h ↦ by have h01 := h 0 0 1; simp [crispIdFuzzyRel] at h01
/-- Symmetric two-step supremum condition $(\bigvee_y (R(x, y) \wedge R(y, x))) \le R(x, z)$. -/
def IsFuzzyTransitiveLiteral (R : W → W → I) : Prop := ∀ x z : W, (⨆ y, R x y ⊓ R y x) ≤ R x z
/-- Directed two-step chain $0 \to 1 \to 2$ as a fuzzy relation on `Fin 3`. -/
def chainFuzzyRel : Fin 3 → Fin 3 → I :=
  fun x y ↦ if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) then 1 else 0
/-- On `Fin 3`, the directed chain `chainFuzzyRel` satisfies `IsFuzzyTransitiveLiteral`. -/
theorem isFuzzyTransitiveLiteral_chainFuzzyRel : IsFuzzyTransitiveLiteral chainFuzzyRel := by
  have h0 : (0 : I) = ⊥ := rfl
  refine fun x z ↦ iSup_le fun y ↦ le_trans ?_ bot_le
  fin_cases x <;> fin_cases y <;> simp [chainFuzzyRel, h0]
/-- On `Fin 3`, `chainFuzzyRel` refutes idempotent closure at $A = 1_{\{2\}}$. -/
theorem not_fuzzyUpper_idempotent_chainFuzzyRel :
    ¬ ∀ A : Fin 3 → I,
      fuzzyUpper chainFuzzyRel (fuzzyUpper chainFuzzyRel A) ≤ fuzzyUpper chainFuzzyRel A := by
  intro h; have hle := h (crispFuzzy {2}) 0
  rw [funext (fuzzyUpper_crispFuzzy_singleton chainFuzzyRel 2)] at hle
  have h1 : (1 : I) ≤ fuzzyUpper chainFuzzyRel (fun y ↦ chainFuzzyRel y 2) 0 :=
    le_iSup_of_le 1 (by simp [chainFuzzyRel])
  have h0 : (fun y : Fin 3 ↦ chainFuzzyRel y 2) 0 = 0 := by simp [chainFuzzyRel]
  rw [h0] at hle; exact one_ne_zero (le_bot_iff.mp (h1.trans hle))
end FuzzyApproximation

end Papers.arxiv_2403_14026
