module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter F. Faul, Zurab Janelidze, Gideo
   Joubert, "The Reverse Representation Problem", arXiv:2410.00146v1,
   https://arxiv.org/abs/2410.00146. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2410_00146.HeapOfUnrepresentations
public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.Algebra.Group.Opposite
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Classes of Faithful Semigroups: Groups and Monoids

This module formalizes the results on groups, monoids, pseudounits, and torsors of
unrepresentations from *The Reverse Representation Problem* (`arXiv:2410.00146v1`) by
Peter F. Faul, Zurab Janelidze, and Gideo Joubert.

## Source correspondence
- **Proposition 4.1** (`ReverseRepresentation.tex`, L386–396):
  `IsTransformationMonoid`, `IsTransformationGroup`, `Pseudounit.apply_eq_mul_one`,
  `Pseudounit.ext_one`, `pseudounitToUnits`, `unitsToPseudounit`, `pseudounitMulEquivUnitsOp`,
  `pseudounitMulEquivUnits`, `transformationMonoidPseudounitMulEquivUnitsOp`,
  `transformationMonoidPseudounitMulEquivUnits`.
- **Corollary 4.2** (`ReverseRepresentation.tex`, L398–400):
  `actionIsoToPseudounit`, `pseudounitToActionIso`, `actionIsoEquivPseudounit`,
  `actionIsoBaseMul`, `ActionIso.basedGroup`, `Unrepresentation.basedGroup`,
  `unrepresentationMonoidMulEquivUnits`, `actionIsoMonoidEquivUnits`,
  `actionIsoMonoidMulEquivUnits`, `unrepresentationMonoidEquivUnits`,
  `unrepresentationBasedMulEquivUnits`.
- **Corollary 4.3** (`ReverseRepresentation.tex`, L402–404):
  `pseudounitGroupMulEquivSelf`, `unrepresentationGroupMulEquivSelf`,
  `actionIsoGroupEquivSelf`, `actionIsoGroupMulEquivSelf`,
  `unrepresentationGroupEquivSelf`, `unrepresentationGroupBasedMulEquivSelf`.
- **Corollary 4.4** (`ReverseRepresentation.tex`, L406–408):
  `isCyclic_pseudounit_of_isCyclic`, `isCyclic_actionIsoBasedGroup_of_isCyclic`,
  `isCyclic_unrepresentationBasedGroup_of_isCyclic`,
  `isCyclic_unrepresentationGroup_of_singleCycle`,
  `instIsTransformationGroupCyclicTransSubsemigroup`,
  `cyclicTransSubsemigroup_isCyclic`,
  `isCyclic_unrepresentationGroup_cyclicTransSubsemigroup`.
- **Proposition 4.5** (`ReverseRepresentation.tex`, L412–419):
  `actionIso_symm_apply_eq_eval_one`, `actionIso_ext_of_symm_one_eq`,
  `unrepresentation_ext_of_symm_one_eq`.
- **Definition 4.6** and the heap-to-torsor correspondence (`ReverseRepresentation.tex`,
  L425–430): `torsorShearMap`, `IsGroupTorsor`, `isGroupTorsor_self`, `Heap.retractGroup`,
  `Heap.retractMulAction`, `isGroupTorsor_of_heap`, `isBijective_heapShearMap`.
- Unrepresentation torsor action, commutative diagram, and the group case
  (`ReverseRepresentation.tex`, L431–441):
  `ActionIso.instMulActionUnits`, `monoidTorsorBeta`, `monoidTorsorBeta_injective`,
  `monoidTorsorBeta_smul`, `isGroupTorsor_actionIso_monoid`, `groupTorsorBeta_surjective`,
  `groupTorsorBeta_bijective`, `groupTorsorEquiv`.
-/

public section

namespace Papers.arxiv_2410_00146

universe u v

variable {X : Type u}

/-! ### 1. Transformation Monoids, Transformation Groups, and Pseudounits (Proposition 4.1) -/

/-- A *transformation monoid* over $X$ is a subsemigroup $\mathbf{M} \le (\mathrm{End}(X), \circ)$
that is a monoid under its inherited composition operation (whose identity element
$1 \in \mathbf{M}$ may differ from $\mathrm{id}_X$; `ReverseRepresentation.tex`, L260–261, L385). -/
class IsTransformationMonoid (S : Subsemigroup (Function.End X)) extends One S where
  /-- Left identity law $1 \circ f = f$ in $S$. -/
  one_mul : ∀ a : S, 1 * a = a
  /-- Right identity law $f \circ 1 = f$ in $S$. -/
  mul_one : ∀ a : S, a * 1 = a

/-- A transformation monoid inherits a `Monoid` structure on its subtype. -/
scoped instance IsTransformationMonoid.toMonoid (S : Subsemigroup (Function.End X))
    [IsTransformationMonoid S] : Monoid S :=
  { (inferInstance : Semigroup S), (inferInstance : One S) with
    one_mul := IsTransformationMonoid.one_mul
    mul_one := IsTransformationMonoid.mul_one }

/-- Every submonoid of $\mathrm{End}(X)$ is a transformation monoid in the paper's sense. -/
instance IsTransformationMonoid.ofSubmonoid (M : Submonoid (Function.End X)) :
    IsTransformationMonoid M.toSubsemigroup where
  one := ⟨1, M.one_mem⟩
  one_mul a := Subtype.ext (_root_.one_mul a.1)
  mul_one a := Subtype.ext (_root_.mul_one a.1)

open scoped IsTransformationMonoid

/-- A *transformation group* over $X$ is a subsemigroup $\mathbf{G} \le (\mathrm{End}(X), \circ)$
that is a group under its inherited composition operation (`ReverseRepresentation.tex`, L260–261,
L385). -/
class IsTransformationGroup (G : Subsemigroup (Function.End X))
    extends IsTransformationMonoid G, Inv G where
  /-- Left inverse law $g^{-1} \circ g = 1$ in $G$. -/
  inv_mul_cancel : ∀ a : G, a⁻¹ * a = 1

/-- A transformation group inherits a `Group` structure on its subtype. -/
scoped instance IsTransformationGroup.toGroup (G : Subsemigroup (Function.End X))
    [IsTransformationGroup G] : Group G :=
  { (inferInstance : Monoid G), (inferInstance : Inv G) with
    inv_mul_cancel := IsTransformationGroup.inv_mul_cancel }

open scoped IsTransformationGroup

/-- Every pseudounit $\alpha$ of a monoid $M$ satisfies $\alpha(x) = x \cdot \alpha(1)$ for all
$x \in M$. -/
theorem Pseudounit.apply_eq_mul_one {M : Type u} [Monoid M] (α : Pseudounit M) (x : M) :
    α x = x * α 1 := by
  calc
    α x = α (x * 1) := by rw [mul_one]
    _ = x * α 1 := α.map_mul x 1

/-- Two pseudounits of a monoid are equal if and only if they agree at $1$. -/
theorem Pseudounit.ext_one {M : Type u} [Monoid M] {α β : Pseudounit M} (h : α 1 = β 1) :
    α = β := by
  ext x
  rw [α.apply_eq_mul_one, β.apply_eq_mul_one, h]

/-- For any pseudounit $\alpha$ of a monoid $M$, $\alpha(1) \cdot \alpha^{-1}(1) = 1$. -/
theorem Pseudounit.apply_one_mul_inv_apply_one {M : Type u} [Monoid M] (α : Pseudounit M) :
    α 1 * α⁻¹ 1 = 1 := by
  calc
    α 1 * α⁻¹ 1 = α⁻¹ (α 1 * 1) := (α.inv_map_mul (α 1) 1).symm
    _ = α⁻¹ (α 1) := by rw [mul_one]
    _ = 1 := α.toEquiv.symm_apply_apply 1

/-- For any pseudounit $\alpha$ of a monoid $M$, $\alpha^{-1}(1) \cdot \alpha(1) = 1$. -/
theorem Pseudounit.inv_apply_one_mul_apply_one {M : Type u} [Monoid M] (α : Pseudounit M) :
    α⁻¹ 1 * α 1 = 1 := by
  calc
    α⁻¹ 1 * α 1 = α (α⁻¹ 1 * 1) := (α.map_mul (α⁻¹ 1) 1).symm
    _ = α (α⁻¹ 1) := by rw [mul_one]
    _ = 1 := α.toEquiv.apply_symm_apply 1

/-- Evaluation at $1$ sends a pseudounit $\alpha \in P(\mathbf{M})$ of a monoid $M$ to the
invertible element $\alpha(1) \in \mathrm{Inv}(\mathbf{M}) = M^{\times}$. -/
def pseudounitToUnits {M : Type u} [Monoid M] (α : Pseudounit M) : Mˣ where
  val := α 1
  inv := α⁻¹ 1
  val_inv := α.apply_one_mul_inv_apply_one
  inv_val := α.inv_apply_one_mul_apply_one

@[simp, grind =]
theorem pseudounitToUnits_coe {M : Type u} [Monoid M] (α : Pseudounit M) :
    (pseudounitToUnits α : M) = α 1 := by rfl

@[simp, grind =]
theorem pseudounitToUnits_inv_coe {M : Type u} [Monoid M] (α : Pseudounit M) :
    (↑(pseudounitToUnits α)⁻¹ : M) = α⁻¹ 1 := by rfl

/-- The evaluation map $k : P(\mathbf{M}) \to \mathrm{Inv}(\mathbf{M})$, $\alpha \mapsto \alpha(1)$
reverses multiplication: $k(\alpha \beta) = k(\beta) k(\alpha)$. -/
theorem pseudounitToUnits_mul {M : Type u} [Monoid M] (α β : Pseudounit M) :
    pseudounitToUnits (α * β) = pseudounitToUnits β * pseudounitToUnits α := by
  ext
  change α (β 1) = β 1 * α 1
  exact α.apply_eq_mul_one (β 1)

@[simp, grind =]
theorem pseudounitToUnits_one (M : Type u) [Monoid M] :
    pseudounitToUnits (1 : Pseudounit M) = 1 :=
  Units.ext (show ((1 : Pseudounit M) 1 : M) = 1 from rfl)

@[simp, grind =]
theorem pseudounitToUnits_inv {M : Type u} [Monoid M] (α : Pseudounit M) :
    pseudounitToUnits α⁻¹ = (pseudounitToUnits α)⁻¹ := by
  ext
  rfl

/-- Right multiplication $y \mapsto y \cdot u$ by an invertible element $u \in M^{\times}$ defines
a pseudounit of the monoid $M$. -/
def unitsToPseudounit {M : Type u} [Monoid M] (u : Mˣ) : Pseudounit M where
  toEquiv :=
    { toFun := fun y ↦ y * (u : M)
      invFun := fun y ↦ y * (↑u⁻¹ : M)
      left_inv := fun y ↦ by simp [mul_assoc]
      right_inv := fun y ↦ by simp [mul_assoc] }
  map_mul_right' x y := mul_assoc x y (u : M)

@[simp, grind =]
theorem unitsToPseudounit_apply {M : Type u} [Monoid M] (u : Mˣ) (y : M) :
    unitsToPseudounit u y = y * (u : M) := by rfl

@[simp, grind =]
theorem unitsToPseudounit_symm_apply {M : Type u} [Monoid M] (u : Mˣ) (y : M) :
    (unitsToPseudounit u).toEquiv.symm y = y * (↑u⁻¹ : M) := by rfl

@[simp, grind =]
theorem pseudounitToUnits_unitsToPseudounit {M : Type u} [Monoid M] (u : Mˣ) :
    pseudounitToUnits (unitsToPseudounit u) = u := by
  ext
  exact one_mul (u : M)

@[simp, grind =]
theorem unitsToPseudounit_pseudounitToUnits {M : Type u} [Monoid M] (α : Pseudounit M) :
    unitsToPseudounit (pseudounitToUnits α) = α := by
  apply Pseudounit.ext_one
  exact one_mul (α 1)

/-- For any monoid $M$, the group of pseudounits $P(\mathbf{M})$ is dually isomorphic to the group
of invertible elements $\mathrm{Inv}(\mathbf{M}) = M^{\times}$ via $\alpha \mapsto \alpha(1)$. -/
def pseudounitMulEquivUnitsOp (M : Type u) [Monoid M] : Pseudounit M ≃* Mˣᵐᵒᵖ where
  toFun α := MulOpposite.op (pseudounitToUnits α)
  invFun u := unitsToPseudounit (MulOpposite.unop u)
  left_inv := unitsToPseudounit_pseudounitToUnits
  right_inv u :=
    MulOpposite.unop_injective (pseudounitToUnits_unitsToPseudounit u.unop)
  map_mul' α β := by
    rw [pseudounitToUnits_mul, MulOpposite.op_mul]

@[simp, grind =]
theorem pseudounitMulEquivUnitsOp_apply {M : Type u} [Monoid M] (α : Pseudounit M) :
    pseudounitMulEquivUnitsOp M α = MulOpposite.op (pseudounitToUnits α) := by rfl

@[simp, grind =]
theorem pseudounitMulEquivUnitsOp_symm_apply {M : Type u} [Monoid M] (u : Mˣᵐᵒᵖ) :
    (pseudounitMulEquivUnitsOp M).symm u = unitsToPseudounit (MulOpposite.unop u) := by rfl

/-- Composing the dual isomorphism $P(\mathbf{M}) \simeq^{*} (M^{\times})^{\mathrm{op}}$ with group
inversion $u \mapsto u^{-1}$ yields a direct group isomorphism $P(\mathbf{M}) \simeq^{*} M^{\times}$
sending $\alpha \mapsto (\alpha(1))^{-1} = \alpha^{-1}(1)$. -/
def pseudounitMulEquivUnits (M : Type u) [Monoid M] : Pseudounit M ≃* Mˣ :=
  (pseudounitMulEquivUnitsOp M).trans (MulEquiv.inv' Mˣ).symm

@[simp, grind =]
theorem pseudounitMulEquivUnits_apply {M : Type u} [Monoid M] (α : Pseudounit M) :
    pseudounitMulEquivUnits M α = (pseudounitToUnits α)⁻¹ := by rfl

theorem pseudounitMulEquivUnits_coe_apply {M : Type u} [Monoid M] (α : Pseudounit M) :
    (pseudounitMulEquivUnits M α : M) = α⁻¹ 1 := by rfl

@[simp, grind =]
theorem pseudounitMulEquivUnits_symm_apply {M : Type u} [Monoid M] (u : Mˣ) :
    (pseudounitMulEquivUnits M).symm u = unitsToPseudounit u⁻¹ := by rfl

/-- Dual group isomorphism $P(\mathbf{M}) \simeq^{*} (\mathrm{Inv}(\mathbf{M}))^{\mathrm{op}}$ for a
transformation monoid $S \le (\mathrm{End}(X), \circ)$. -/
def transformationMonoidPseudounitMulEquivUnitsOp
    (S : Subsemigroup (Function.End X)) [IsTransformationMonoid S] : Pseudounit S ≃* Sˣᵐᵒᵖ :=
  pseudounitMulEquivUnitsOp S

/-- Direct group isomorphism $P(\mathbf{M}) \simeq^{*} \mathrm{Inv}(\mathbf{M})$ for a
transformation monoid $S \le (\mathrm{End}(X), \circ)$. -/
def transformationMonoidPseudounitMulEquivUnits
    (S : Subsemigroup (Function.End X)) [IsTransformationMonoid S] : Pseudounit S ≃* Sˣ :=
  pseudounitMulEquivUnits S

/-! ### 2. Basepointed Group Structure on Unrepresentations and Corollary 4.2 -/

/-- Fixing a basepoint action isomorphism $e \in \mathrm{Iso}(\varepsilon_{\mathbf{S}},
\circ_{\mathbf{S}})$, every $f \in \mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$
induces a pseudounit $f \circ e^{-1} \in P(\mathbf{S})$. -/
def actionIsoToPseudounit {S : Subsemigroup (Function.End X)} (e f : ActionIso S) :
    Pseudounit S where
  toEquiv := e.toEquiv.symm.trans f.toEquiv
  map_mul_right' x y := by
    change f (e.toEquiv.symm (x * y)) = x * f (e.toEquiv.symm y)
    rw [e.symm_map_mul, f.map_eval]

@[simp, grind =]
theorem actionIsoToPseudounit_apply {S : Subsemigroup (Function.End X)} (e f : ActionIso S)
    (s : S) : actionIsoToPseudounit e f s = f (e.toEquiv.symm s) := by rfl

/-- Post-composing a basepoint action isomorphism $e \in \mathrm{Iso}(\varepsilon_{\mathbf{S}},
\circ_{\mathbf{S}})$ with a pseudounit $\alpha \in P(\mathbf{S})$ yields an action isomorphism
$\alpha \circ e \in \mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$. -/
def pseudounitToActionIso {S : Subsemigroup (Function.End X)} (e : ActionIso S)
    (α : Pseudounit S) : ActionIso S where
  toEquiv := e.toEquiv.trans α.toEquiv
  map_smul' s x := by
    simp only [evalAction_apply, compAction_apply, Equiv.trans_apply]
    change α (e (s.1 x)) = s * α (e x)
    rw [e.map_eval, α.map_mul]

@[simp, grind =]
theorem pseudounitToActionIso_apply {S : Subsemigroup (Function.End X)} (e : ActionIso S)
    (α : Pseudounit S) (x : X) : pseudounitToActionIso e α x = α (e x) := by rfl

@[simp, grind =]
theorem pseudounitToActionIso_symm_apply {S : Subsemigroup (Function.End X)} (e : ActionIso S)
    (α : Pseudounit S) (s : S) :
    (pseudounitToActionIso e α).toEquiv.symm s = e.toEquiv.symm (α⁻¹ s) := by rfl

/-- Bijection $\mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}}) \simeq P(\mathbf{S})$
determined by a chosen basepoint $e \in \mathrm{Iso}(\varepsilon_{\mathbf{S}},
\circ_{\mathbf{S}})$. -/
def actionIsoEquivPseudounit {S : Subsemigroup (Function.End X)} (e : ActionIso S) :
    ActionIso S ≃ Pseudounit S where
  toFun := actionIsoToPseudounit e
  invFun := pseudounitToActionIso e
  left_inv f := by
    apply ActionIso.ext
    intro x
    exact congrArg f (e.symm_apply_apply x)
  right_inv α := by
    apply Pseudounit.ext
    intro s
    exact congrArg α (e.apply_symm_apply s)

@[simp, grind =]
theorem actionIsoEquivPseudounit_apply {S : Subsemigroup (Function.End X)} (e f : ActionIso S) :
    actionIsoEquivPseudounit e f = actionIsoToPseudounit e f := by rfl

@[simp, grind =]
theorem actionIsoEquivPseudounit_symm_apply {S : Subsemigroup (Function.End X)} (e : ActionIso S)
    (α : Pseudounit S) :
    (actionIsoEquivPseudounit e).symm α = pseudounitToActionIso e α := by rfl

/-- The $e$-based group multiplication $f \cdot_e g = f \circ e^{-1} \circ g$ on
$\mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$. -/
def actionIsoBaseMul {S : Subsemigroup (Function.End X)} (e f g : ActionIso S) : ActionIso S where
  toEquiv := g.toEquiv.trans (e.toEquiv.symm.trans f.toEquiv)
  map_smul' s x := by
    simp only [evalAction_apply, compAction_apply, Equiv.trans_apply]
    change f (e.toEquiv.symm (g (s.1 x))) = s * f (e.toEquiv.symm (g x))
    rw [g.map_eval, e.symm_map_mul, f.map_eval]

@[simp, grind =]
theorem actionIsoBaseMul_apply {S : Subsemigroup (Function.End X)} (e f g : ActionIso S)
    (x : X) : actionIsoBaseMul e f g x = f (e.toEquiv.symm (g x)) := by rfl

/-- The $e$-based group inverse $f^{-1_e} = e \circ f^{-1} \circ e$ on
$\mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$. -/
def actionIsoBaseInv {S : Subsemigroup (Function.End X)} (e f : ActionIso S) : ActionIso S where
  toEquiv := e.toEquiv.trans (f.toEquiv.symm.trans e.toEquiv)
  map_smul' s x := by
    simp only [evalAction_apply, compAction_apply, Equiv.trans_apply]
    change e (f.toEquiv.symm (e (s.1 x))) = s * e (f.toEquiv.symm (e x))
    rw [e.map_eval, f.symm_map_mul, e.map_eval]

@[simp, grind =]
theorem actionIsoBaseInv_apply {S : Subsemigroup (Function.End X)} (e f : ActionIso S)
    (x : X) : actionIsoBaseInv e f x = e (f.toEquiv.symm (e x)) := by rfl

/-- Under `actionIsoEquivPseudounit e`, the $e$-based multiplication $f \circ e^{-1} \circ g$ on
$\mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$ corresponds to composition of
pseudounits in $P(\mathbf{S})$. -/
@[simp, grind =]
theorem actionIsoToPseudounit_baseMul {S : Subsemigroup (Function.End X)} (e f g : ActionIso S) :
    actionIsoToPseudounit e (actionIsoBaseMul e f g) =
      actionIsoToPseudounit e f * actionIsoToPseudounit e g := by
  apply Pseudounit.ext
  intro s
  rfl

/-- Fixing a basepoint $e \in \mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$ endows
$\mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$ with a group structure with
multiplication $f \cdot_e g = f \circ e^{-1} \circ g$ and identity $e$. -/
@[instance_reducible]
def ActionIso.basedGroup {S : Subsemigroup (Function.End X)} (e : ActionIso S) :
    Group (ActionIso S) where
  mul := actionIsoBaseMul e
  one := e
  inv := actionIsoBaseInv e
  mul_assoc f g h := by
    apply ActionIso.ext
    intro x
    rfl
  one_mul f := by
    apply ActionIso.ext
    intro x
    exact e.apply_symm_apply (f x)
  mul_one f := by
    apply ActionIso.ext
    intro x
    exact congrArg f (e.symm_apply_apply x)
  inv_mul_cancel f := by
    apply ActionIso.ext
    intro x
    change e (f.toEquiv.symm (e (e.toEquiv.symm (f x)))) = e x
    rw [e.apply_symm_apply, f.symm_apply_apply]

/-- Fixing a basepoint $e \in \mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$, the
group $(\mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}}), \cdot_e, e)$ is isomorphic to
the group of pseudounits $P(\mathbf{S})$. -/
def actionIsoBasedMulEquivPseudounit {S : Subsemigroup (Function.End X)} (e : ActionIso S) :
    @MulEquiv (ActionIso S) (Pseudounit S) (ActionIso.basedGroup e).toMul _ :=
  @MulEquiv.mk (ActionIso S) (Pseudounit S) (ActionIso.basedGroup e).toMul _
    (actionIsoEquivPseudounit e) (actionIsoToPseudounit_baseMul e)

/-- Fixing a basepoint unrepresentation $U_0 \in \mathcal{S}(\mathbf{S})$ endows
$\mathcal{S}(\mathbf{S})$ with a group structure transferred across the canonical bijection
$\mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}}) \simeq \mathcal{S}(\mathbf{S})$. -/
@[instance_reducible]
noncomputable def Unrepresentation.basedGroup {S : Subsemigroup (Function.End X)}
    (U₀ : Unrepresentation S) : Group (Unrepresentation S) where
  mul U₁ U₂ := Unrepresentation.heapOp U₁ U₀ U₂
  one := U₀
  inv U := Unrepresentation.heapOp U₀ U U₀
  mul_assoc U₁ U₂ U₃ := (Unrepresentation.heapOp_assoc U₁ U₀ U₂ U₀ U₃).symm
  one_mul U := Unrepresentation.heapOp_self_left U₀ U
  mul_one U := Unrepresentation.heapOp_self_right U₀ U
  inv_mul_cancel U := by
    change Unrepresentation.heapOp (Unrepresentation.heapOp U₀ U U₀) U₀ U = U₀
    rw [← Unrepresentation.heapOp_assoc, Unrepresentation.heapOp_self_left,
      Unrepresentation.heapOp_self_right]

/-- Fixing a basepoint unrepresentation $U_0 \in \mathcal{S}(\mathbf{S})$, the group
$\mathcal{S}(\mathbf{S})$ is isomorphic to $P(\mathbf{S})$. -/
noncomputable def unrepresentationBasedMulEquivPseudounit {S : Subsemigroup (Function.End X)}
    (U₀ : Unrepresentation S) :
    @MulEquiv (Unrepresentation S) (Pseudounit S) (Unrepresentation.basedGroup U₀).toMul _ :=
  let e := unrepToActionIso U₀
  let _ : Group (ActionIso S) := ActionIso.basedGroup e
  let _ : Group (Unrepresentation S) := Unrepresentation.basedGroup U₀
  have e₁ : Unrepresentation S ≃* ActionIso S :=
    { toEquiv := (actionIsoEquivUnrep S).symm
      map_mul' := fun U₁ U₂ ↦ by
        change (actionIsoEquivUnrep S).symm (Unrepresentation.heapOp U₁ U₀ U₂) =
          actionIsoBaseMul e ((actionIsoEquivUnrep S).symm U₁) ((actionIsoEquivUnrep S).symm U₂)
        simp only [actionIsoEquivUnrep_symm_apply, unrepToActionIso_heapOp]
        apply ActionIso.ext
        intro x
        exact ActionIso.heapOp_apply (unrepToActionIso U₁) e (unrepToActionIso U₂) x }
  e₁.trans (actionIsoBasedMulEquivPseudounit e)

/-- For a transformation monoid $S$ over $X$, its pseudounit group $P(\mathbf{S})$ is isomorphic to
the group of invertible elements $\mathrm{Inv}(\mathbf{S}) = S^{\times}$. -/
def unrepresentationMonoidMulEquivUnits {S : Subsemigroup (Function.End X)}
    [IsTransformationMonoid S] : Pseudounit S ≃* Sˣ :=
  pseudounitMulEquivUnits S

/-- Equivalence $\mathrm{Iso}(\varepsilon_{\mathbf{M}}, \circ_{\mathbf{M}}) \simeq M^{\times}$
for a transformation monoid $S$ with basepoint $e \in \mathrm{Iso}(\varepsilon_{\mathbf{M}},
\circ_{\mathbf{M}})$. -/
def actionIsoMonoidEquivUnits {S : Subsemigroup (Function.End X)} [IsTransformationMonoid S]
    (e : ActionIso S) : ActionIso S ≃ Sˣ :=
  (actionIsoEquivPseudounit e).trans (pseudounitMulEquivUnits S).toEquiv

@[simp, grind =]
theorem actionIsoMonoidEquivUnits_apply {S : Subsemigroup (Function.End X)}
    [IsTransformationMonoid S] (e f : ActionIso S) :
    actionIsoMonoidEquivUnits e f =
      pseudounitMulEquivUnits S (actionIsoToPseudounit e f) := by rfl

/-- The equivalence `actionIsoMonoidEquivUnits e` is a group isomorphism from the $e$-based group on
$\mathrm{Iso}(\varepsilon_{\mathbf{M}}, \circ_{\mathbf{M}})$ to $S^{\times}$. -/
theorem actionIsoMonoidEquivUnits_map_baseMul {S : Subsemigroup (Function.End X)}
    [IsTransformationMonoid S] (e f g : ActionIso S) :
    actionIsoMonoidEquivUnits e (actionIsoBaseMul e f g) =
      actionIsoMonoidEquivUnits e f * actionIsoMonoidEquivUnits e g := by
  change pseudounitMulEquivUnits S (actionIsoToPseudounit e (actionIsoBaseMul e f g)) =
    pseudounitMulEquivUnits S (actionIsoToPseudounit e f) *
      pseudounitMulEquivUnits S (actionIsoToPseudounit e g)
  rw [actionIsoToPseudounit_baseMul, map_mul]

/-- Group isomorphism between $(\mathrm{Iso}(\varepsilon_{\mathbf{M}}, \circ_{\mathbf{M}}),
\cdot_e)$ and $\mathrm{Inv}(\mathbf{M}) = S^{\times}$ for a transformation monoid $S$. -/
def actionIsoMonoidMulEquivUnits {S : Subsemigroup (Function.End X)} [IsTransformationMonoid S]
    (e : ActionIso S) :
    @MulEquiv (ActionIso S) Sˣ (ActionIso.basedGroup e).toMul _ :=
  let hG : Group (ActionIso S) := ActionIso.basedGroup e
  @MulEquiv.trans (ActionIso S) (Pseudounit S) Sˣ hG.toMul _ _
    (actionIsoBasedMulEquivPseudounit e) (pseudounitMulEquivUnits S)

/-- Bijection between the set of unrepresentations $\mathcal{S}(\mathbf{M})$ of a transformation
monoid $S$ (with basepoint $U_0$) and $\mathrm{Inv}(\mathbf{M}) = S^{\times}$. -/
noncomputable def unrepresentationMonoidEquivUnits {S : Subsemigroup (Function.End X)}
    [IsTransformationMonoid S] (U₀ : Unrepresentation S) : Unrepresentation S ≃ Sˣ :=
  (actionIsoEquivUnrep S).symm.trans (actionIsoMonoidEquivUnits (unrepToActionIso U₀))

/-- Group isomorphism between $\mathcal{S}(\mathbf{M})$ (with basepoint $U_0$) and
$\mathrm{Inv}(\mathbf{M}) = S^{\times}$ for a transformation monoid $S$. -/
noncomputable def unrepresentationBasedMulEquivUnits {S : Subsemigroup (Function.End X)}
    [IsTransformationMonoid S] (U₀ : Unrepresentation S) :
    @MulEquiv (Unrepresentation S) Sˣ (Unrepresentation.basedGroup U₀).toMul _ :=
  let hU : Group (Unrepresentation S) := Unrepresentation.basedGroup U₀
  @MulEquiv.trans (Unrepresentation S) (Pseudounit S) Sˣ hU.toMul _ _
    (unrepresentationBasedMulEquivPseudounit U₀) (pseudounitMulEquivUnits S)

/-! ### 3. Unrepresentations of Transformation Groups and Cyclic Groups (Corollaries 4.3 & 4.4) -/

/-- For any group $G$, the group of pseudounits $P(\mathbf{G})$ is isomorphic to $G$ via
$\alpha \mapsto (\alpha(1))^{-1} = \alpha^{-1}(1)$. -/
def pseudounitGroupMulEquivSelf (G : Type u) [Group G] : Pseudounit G ≃* G :=
  (pseudounitMulEquivUnits G).trans toUnits.symm

@[simp, grind =]
theorem pseudounitGroupMulEquivSelf_apply {G : Type u} [Group G] (α : Pseudounit G) :
    pseudounitGroupMulEquivSelf G α = α⁻¹ 1 := by rfl

@[simp, grind =]
theorem pseudounitGroupMulEquivSelf_symm_apply {G : Type u} [Group G] (g : G) (y : G) :
    (pseudounitGroupMulEquivSelf G).symm g y = y * g⁻¹ := by rfl

/-- For a transformation group $G$ over $X$, its pseudounit group $P(\mathbf{G})$ is isomorphic to
$G$. -/
def unrepresentationGroupMulEquivSelf {G : Subsemigroup (Function.End X)}
    [IsTransformationGroup G] : Pseudounit G ≃* G :=
  pseudounitGroupMulEquivSelf G

/-- Bijection $\mathrm{Iso}(\varepsilon_{\mathbf{G}}, \circ_{\mathbf{G}}) \simeq G$ for a
transformation group $G$ with basepoint $e \in \mathrm{Iso}(\varepsilon_{\mathbf{G}},
\circ_{\mathbf{G}})$. -/
def actionIsoGroupEquivSelf {G : Subsemigroup (Function.End X)} [IsTransformationGroup G]
    (e : ActionIso G) : ActionIso G ≃ G :=
  (actionIsoMonoidEquivUnits e).trans toUnits.symm.toEquiv

/-- The equivalence `actionIsoGroupEquivSelf e` preserves the $e$-based group multiplication. -/
theorem actionIsoGroupEquivSelf_map_baseMul {G : Subsemigroup (Function.End X)}
    [IsTransformationGroup G] (e f g : ActionIso G) :
    actionIsoGroupEquivSelf e (actionIsoBaseMul e f g) =
      actionIsoGroupEquivSelf e f * actionIsoGroupEquivSelf e g := by
  change toUnits.symm (actionIsoMonoidEquivUnits e (actionIsoBaseMul e f g)) =
    toUnits.symm (actionIsoMonoidEquivUnits e f) * toUnits.symm (actionIsoMonoidEquivUnits e g)
  rw [actionIsoMonoidEquivUnits_map_baseMul, map_mul]

/-- Group isomorphism between $(\mathrm{Iso}(\varepsilon_{\mathbf{G}}, \circ_{\mathbf{G}}),
\cdot_e)$ and $G$ for a transformation group $G$. -/
def actionIsoGroupMulEquivSelf {G : Subsemigroup (Function.End X)} [IsTransformationGroup G]
    (e : ActionIso G) :
    @MulEquiv (ActionIso G) G (ActionIso.basedGroup e).toMul _ :=
  let hG : Group (ActionIso G) := ActionIso.basedGroup e
  @MulEquiv.trans (ActionIso G) Gˣ G hG.toMul _ _
    (actionIsoMonoidMulEquivUnits e) toUnits.symm

/-- Bijection $\mathcal{S}(\mathbf{G}) \simeq G$ for a transformation group $G$ with basepoint
$U_0 \in \mathcal{S}(\mathbf{G})$. -/
noncomputable def unrepresentationGroupEquivSelf {G : Subsemigroup (Function.End X)}
    [IsTransformationGroup G] (U₀ : Unrepresentation G) : Unrepresentation G ≃ G :=
  (unrepresentationMonoidEquivUnits U₀).trans toUnits.symm.toEquiv

/-- Group isomorphism between $\mathcal{S}(\mathbf{G})$ (with basepoint $U_0$) and $G$ for a
transformation group $G$. -/
noncomputable def unrepresentationGroupBasedMulEquivSelf
    {G : Subsemigroup (Function.End X)} [IsTransformationGroup G] (U₀ : Unrepresentation G) :
    @MulEquiv (Unrepresentation G) G (Unrepresentation.basedGroup U₀).toMul _ :=
  let hU : Group (Unrepresentation G) := Unrepresentation.basedGroup U₀
  @MulEquiv.trans (Unrepresentation G) Gˣ G hU.toMul _ _
    (unrepresentationBasedMulEquivUnits U₀) toUnits.symm

/-- If $G$ is a cyclic group, then its group of pseudounits $P(\mathbf{G})$ is cyclic. -/
theorem isCyclic_pseudounit_of_isCyclic (G : Type u) [Group G] [IsCyclic G] :
    IsCyclic (Pseudounit G) :=
  (pseudounitGroupMulEquivSelf G).isCyclic.mpr ‹IsCyclic G›

/-- If $G$ is a cyclic transformation group over $X$ with basepoint $e \in
\mathrm{Iso}(\varepsilon_{\mathbf{G}}, \circ_{\mathbf{G}})$, then the $e$-based group on
$\mathrm{Iso}(\varepsilon_{\mathbf{G}}, \circ_{\mathbf{G}})$ is cyclic. -/
theorem isCyclic_actionIsoBasedGroup_of_isCyclic {G : Subsemigroup (Function.End X)}
    [IsTransformationGroup G] [IsCyclic G] (e : ActionIso G) :
    @IsCyclic (ActionIso G) (ActionIso.basedGroup e).toDivInvMonoid.toPow := by
  let _ : Group (ActionIso G) := ActionIso.basedGroup e
  exact (actionIsoGroupMulEquivSelf e).isCyclic.mpr ‹IsCyclic G›

/-- If $G$ is a cyclic transformation group over $X$ with basepoint $U_0 \in
\mathcal{S}(\mathbf{G})$, then the $U_0$-based group of unrepresentations $\mathcal{S}(\mathbf{G})$
is cyclic. -/
theorem isCyclic_unrepresentationBasedGroup_of_isCyclic {G : Subsemigroup (Function.End X)}
    [IsTransformationGroup G] [IsCyclic G] (U₀ : Unrepresentation G) :
    @IsCyclic (Unrepresentation G) (Unrepresentation.basedGroup U₀).toDivInvMonoid.toPow := by
  let _ : Group (Unrepresentation G) := Unrepresentation.basedGroup U₀
  exact (unrepresentationGroupBasedMulEquivSelf U₀).isCyclic.mpr ‹IsCyclic G›

/-- For a cyclic transformation group $G = \{p^n : n \in \mathbb{Z}\}$ generated by a single-cycle
permutation $p$ over $X$ (so that $G$ is cyclic and admits an unrepresentation $U_0$), the group of
unrepresentations $\mathcal{S}(\mathbf{G})$ is cyclic. -/
theorem isCyclic_unrepresentationGroup_of_singleCycle {G : Subsemigroup (Function.End X)}
    [IsTransformationGroup G] (hp : ∃ p : G, ∀ g : G, ∃ n : ℤ, p ^ n = g)
    (U₀ : Unrepresentation G) :
    IsCyclic (Pseudounit G) ∧
      @IsCyclic (Unrepresentation G) (Unrepresentation.basedGroup U₀).toDivInvMonoid.toPow := by
  have _ : IsCyclic G := ⟨hp⟩
  exact ⟨isCyclic_pseudounit_of_isCyclic G, isCyclic_unrepresentationBasedGroup_of_isCyclic U₀⟩

private theorem cyclicTransElem_add (p : Equiv.Perm X) (m n : ℤ) :
    cyclicTransElem p (m + n) = cyclicTransElem p m * cyclicTransElem p n := by
  apply Subtype.ext
  funext x
  change (cyclicTransElem p (m + n)).1 x =
    (cyclicTransElem p m).1 ((cyclicTransElem p n).1 x)
  simp only [cyclicTransElem_coe_apply, zpow_add, Equiv.Perm.coe_mul, Function.comp_apply]

private theorem cyclicTransElem_eq_of_permZPowEnd {p : Equiv.Perm X} {a : cyclicTransSubsemigroup p}
    {n : ℤ} (hn : permZPowEnd p n = a.1) :
    cyclicTransElem p n = a := by
  apply Subtype.ext
  funext x
  rw [cyclicTransElem_coe_apply, ← hn, permZPowEnd_apply]

/-- The cyclic transformation subsemigroup $\mathbf{G} = \{p^n : n \in \mathbb{Z}\}$ generated by a
permutation $p \in \mathrm{Perm}(X)$ is a transformation group (`ReverseRepresentation.tex`,
L358–360, L406–408). -/
noncomputable instance instIsTransformationGroupCyclicTransSubsemigroup (p : Equiv.Perm X) :
    IsTransformationGroup (cyclicTransSubsemigroup p) where
  one := cyclicTransElem p 0
  one_mul a := by
    rcases mem_cyclicTransSubsemigroup_iff.mp a.2 with ⟨n, hn⟩
    rw [← cyclicTransElem_eq_of_permZPowEnd hn]
    change cyclicTransElem p 0 * cyclicTransElem p n = cyclicTransElem p n
    rw [← cyclicTransElem_add, zero_add]
  mul_one a := by
    rcases mem_cyclicTransSubsemigroup_iff.mp a.2 with ⟨n, hn⟩
    rw [← cyclicTransElem_eq_of_permZPowEnd hn]
    change cyclicTransElem p n * cyclicTransElem p 0 = cyclicTransElem p n
    rw [← cyclicTransElem_add, add_zero]
  inv a := cyclicTransElem p (-Classical.choose (mem_cyclicTransSubsemigroup_iff.mp a.2))
  inv_mul_cancel a := by
    let n := Classical.choose (mem_cyclicTransSubsemigroup_iff.mp a.2)
    have hn : permZPowEnd p n = a.1 :=
      Classical.choose_spec (mem_cyclicTransSubsemigroup_iff.mp a.2)
    change cyclicTransElem p (-n) * a = cyclicTransElem p 0
    rw [← cyclicTransElem_eq_of_permZPowEnd hn, ← cyclicTransElem_add, neg_add_cancel]

private def cyclicTransZPowHom (p : Equiv.Perm X) :
    Multiplicative ℤ →* cyclicTransSubsemigroup p where
  toFun m := cyclicTransElem p (Multiplicative.toAdd m)
  map_one' := rfl
  map_mul' x y :=
    cyclicTransElem_add p (Multiplicative.toAdd x) (Multiplicative.toAdd y)

/-- The transformation group $\mathbf{G} = \{p^n : n \in \mathbb{Z}\}$ is cyclic, generated by
$p = p^1$. -/
instance cyclicTransSubsemigroup_isCyclic (p : Equiv.Perm X) :
    IsCyclic (cyclicTransSubsemigroup p) := by
  refine ⟨cyclicTransElem p 1, ?_⟩
  intro a
  rcases mem_cyclicTransSubsemigroup_iff.mp a.2 with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  rw [← cyclicTransElem_eq_of_permZPowEnd hn]
  have h1 : (cyclicTransElem p 1) ^ n =
      cyclicTransZPowHom p ((Multiplicative.ofAdd (1 : ℤ)) ^ n) := by
    exact (map_zpow (cyclicTransZPowHom p) (Multiplicative.ofAdd (1 : ℤ)) n).symm
  change (cyclicTransElem p 1) ^ n = cyclicTransElem p n
  rw [h1]
  change cyclicTransElem p (n • (1 : ℤ)) = cyclicTransElem p n
  rw [zsmul_eq_mul, mul_one]
  rfl

/-- **Corollary 4.4** (concrete form on `cyclicTransSubsemigroup p`, `ReverseRepresentation.tex`,
L406–408):
For a cyclic transformation group $\mathbf{G} = \{p^n \mid n \in \mathbb{Z}\}$ where $p$ is a
permutation having only one cycle, $\mathbf{G}$ has an unrepresentation $U_0$ and the group of
unrepresentations $(\mathcal{S}(\mathbf{G}), \cdot_{U_0})$ (and $P(\mathbf{G})$) is cyclic. -/
theorem isCyclic_unrepresentationGroup_cyclicTransSubsemigroup {p : Equiv.Perm X}
    (hp : IsSingleCyclePerm p) :
    IsCyclic (Pseudounit (cyclicTransSubsemigroup p)) ∧
      ∃ U₀ : Unrepresentation (cyclicTransSubsemigroup p),
        @IsCyclic (Unrepresentation (cyclicTransSubsemigroup p))
          (Unrepresentation.basedGroup U₀).toDivInvMonoid.toPow := by
  rcases nonempty_unrepresentation_of_singleCycle hp with ⟨U₀⟩
  exact ⟨isCyclic_pseudounit_of_isCyclic (cyclicTransSubsemigroup p),
    ⟨U₀, isCyclic_unrepresentationBasedGroup_of_isCyclic U₀⟩⟩

/-! ### 4. Uniqueness of Unrepresentations of Monoids from the Identity (Proposition 4.5) -/

/-- For any transformation monoid $S$ over $X$ and any action isomorphism $\varphi \in
\mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$, every $f \in S$ satisfies
$\varphi^{-1}(f) = f(\varphi^{-1}(1))$. -/
theorem actionIso_symm_apply_eq_eval_one {S : Subsemigroup (Function.End X)}
    [IsTransformationMonoid S] (φ : ActionIso S) (f : S) :
    φ.toEquiv.symm f = f.1 (φ.toEquiv.symm 1) := by
  calc
    φ.toEquiv.symm f = φ.toEquiv.symm (f * 1) := by rw [mul_one]
    _ = f.1 (φ.toEquiv.symm 1) := φ.symm_map_mul f 1

/-- Any action isomorphism $\varphi \in \mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$
of a transformation monoid $S$ is completely determined by $\varphi^{-1}(1)$. -/
theorem actionIso_ext_of_symm_one_eq {S : Subsemigroup (Function.End X)} [IsTransformationMonoid S]
    {φ₁ φ₂ : ActionIso S} (h : φ₁.toEquiv.symm 1 = φ₂.toEquiv.symm 1) :
    φ₁ = φ₂ := by
  have hsymm : φ₁.toEquiv.symm = φ₂.toEquiv.symm := by
    ext f
    rw [actionIso_symm_apply_eq_eval_one φ₁ f, actionIso_symm_apply_eq_eval_one φ₂ f, h]
  apply ActionIso.ext
  intro x
  exact Equiv.symm_bijective.injective hsymm |> fun hEq ↦ congrFun (congrArg DFunLike.coe hEq) x

/-- Any unrepresentation of a transformation monoid $S$ is completely determined by which element of
$X$ is mapped to $1$ by its representing action isomorphism. -/
theorem unrepresentation_ext_of_symm_one_eq {S : Subsemigroup (Function.End X)}
    [IsTransformationMonoid S] {U₁ U₂ : Unrepresentation S}
    (h : (unrepToActionIso U₁).toEquiv.symm 1 = (unrepToActionIso U₂).toEquiv.symm 1) :
    U₁ = U₂ := by
  apply (actionIsoEquivUnrep S).symm.injective
  rw [actionIsoEquivUnrep_symm_apply, actionIsoEquivUnrep_symm_apply]
  exact actionIso_ext_of_symm_one_eq h

/-! ### 5. Torsors, the Heap-to-Torsor Correspondence, and the Unrepresentation Torsor
(Definition 4.6 & L425–441) -/

/-- The shear map $G \times Y \to Y \times Y$, $(g, x) \mapsto (g \cdot x, x)$ of an action of $G$
on $Y$. -/
def torsorShearMap (G : Type u) (Y : Type v) [SMul G Y] (p : G × Y) : Y × Y :=
  (p.1 • p.2, p.2)

lemma torsorShearMap_def (G : Type u) (Y : Type v) [SMul G Y] :
    torsorShearMap G Y = fun p : G × Y ↦ (p.1 • p.2, p.2) := by rfl

@[simp, grind =]
theorem torsorShearMap_apply (G : Type u) (Y : Type v) [SMul G Y] (g : G) (x : Y) :
    torsorShearMap G Y (g, x) = (g • x, x) := by rfl

/-- A $G$-torsor is an action of a group $G$ on a set $Y$ such that the shear map
$G \times Y \to Y \times Y$, $(g, x) \mapsto (g \cdot x, x)$ is a bijection. -/
def IsGroupTorsor (G : Type u) (Y : Type v) [Group G] [MulAction G Y] : Prop :=
  Function.Bijective (fun p : G × Y ↦ (p.1 • p.2, p.2))

lemma isGroupTorsor_def (G : Type u) (Y : Type v) [Group G] [MulAction G Y] :
    IsGroupTorsor G Y = Function.Bijective (fun p : G × Y ↦ (p.1 • p.2, p.2)) := by rfl

@[simp, grind =]
theorem isGroupTorsor_iff (G : Type u) (Y : Type v) [Group G] [MulAction G Y] :
    IsGroupTorsor G Y ↔ Function.Bijective (torsorShearMap G Y) := Iff.rfl

/-- Equivalence $G \times G \simeq G \times G$, $(g, x) \mapsto (g \cdot x, x)$ for the left
multiplication action of a group $G$ on itself. -/
def groupShearEquiv (G : Type u) [Group G] : G × G ≃ G × G where
  toFun p := (p.1 * p.2, p.2)
  invFun q := (q.1 * q.2⁻¹, q.2)
  left_inv p := by simp
  right_inv q := by simp

/-- Every group $G$ acting on itself by left multiplication $(x, y) \mapsto x \cdot y$ is a
$G$-torsor. -/
theorem isGroupTorsor_self (G : Type u) [Group G] : IsGroupTorsor G G :=
  (groupShearEquiv G).bijective

/-- Given a heap $(H, t)$ and a chosen element $e \in H$, the retract multiplication
$x \cdot y = t(x, e, y)$ with identity $e$ and inverse $x^{-1} = t(e, x, e)$ makes $H$ a group. -/
@[instance_reducible]
def Heap.retractGroup (H : Type u) [Heap H] (e : H) : Group H where
  mul x y := Ternar.br x e y
  one := e
  inv x := Ternar.br e x e
  mul_assoc x y z := Semiheap.br_assoc_right x e y e z
  one_mul x := Heap.br_self_left e x
  mul_one x := Heap.br_self_right e x
  inv_mul_cancel x := by
    calc
      Ternar.br (Ternar.br e x e) e x = Ternar.br e (Ternar.br e e x) x :=
        Semiheap.br_assoc_left e x e e x
      _ = Ternar.br e x x := by rw [Heap.br_self_left]
      _ = e := Heap.br_self_right x e

/-- Left-multiplication action $(x, y) \mapsto t(x, e, y)$ of `(H, Heap.retractGroup H e)` on
$H$. -/
@[instance_reducible]
def Heap.retractMulAction (H : Type u) [Heap H] (e : H) :
    @MulAction H H (Heap.retractGroup H e).toMonoid :=
  let _ : Group H := Heap.retractGroup H e
  inferInstance

/-- Equivalence $H \times H \simeq H \times H$, $(x, y) \mapsto (t(x, e, y), y)$ with inverse
$(u, y) \mapsto (t(u, y, e), y)$ for any heap $(H, t)$ and basepoint $e \in H$. -/
def heapShearEquiv {H : Type u} [Heap H] (e : H) : H × H ≃ H × H where
  toFun p := (Ternar.br p.1 e p.2, p.2)
  invFun q := (Ternar.br q.1 q.2 e, q.2)
  left_inv := by
    rintro ⟨x, y⟩
    ext
    · calc
        Ternar.br (Ternar.br x e y) y e = Ternar.br x e (Ternar.br y y e) :=
          Semiheap.br_assoc_right x e y y e
        _ = Ternar.br x e e := by rw [Heap.br_self_left]
        _ = x := Heap.br_self_right e x
    · rfl
  right_inv := by
    rintro ⟨u, y⟩
    ext
    · calc
        Ternar.br (Ternar.br u y e) e y = Ternar.br u y (Ternar.br e e y) :=
          Semiheap.br_assoc_right u y e e y
        _ = Ternar.br u y y := by rw [Heap.br_self_left]
        _ = u := Heap.br_self_right y u
    · rfl

/-- The shear map $(x, y) \mapsto (t(x, e, y), y)$ of a heap $(H, t)$ with basepoint $e \in H$ is
bijective. -/
theorem isBijective_heapShearMap {H : Type u} [Heap H] (e : H) :
    Function.Bijective (fun p : H × H ↦ (Ternar.br p.1 e p.2, p.2)) :=
  (heapShearEquiv e).bijective

/-- Given a heap $(H, t)$ and a chosen identity $e \in H$, the group multiplication
$x \cdot y = t(x, e, y)$ makes the action $(x, y) \mapsto x \cdot y$ of $H$ on itself a torsor. -/
theorem isGroupTorsor_of_heap {H : Type u} [Heap H] (e : H) :
    @IsGroupTorsor H H (Heap.retractGroup H e) (Heap.retractMulAction H e) :=
  isBijective_heapShearMap e

/-- Action of the group of invertible elements $\mathrm{Inv}(\mathbf{M}) = S^{\times}$ of a
transformation monoid $S$ on $\mathrm{Iso}(\varepsilon_{\mathbf{M}}, \circ_{\mathbf{M}})$, given by
$(u \cdot \varphi)(x) = \varphi(x) \cdot u^{-1}$ (so that
$(u \cdot \varphi)^{-1}(f) = \varphi^{-1}(f \cdot u)$). -/
instance ActionIso.instMulActionUnits {S : Subsemigroup (Function.End X)}
    [IsTransformationMonoid S] : MulAction Sˣ (ActionIso S) where
  smul u φ := pseudounitToActionIso φ (unitsToPseudounit u⁻¹)
  one_smul φ := by
    apply ActionIso.ext
    intro x
    change φ x * 1 = φ x
    exact mul_one (φ x)
  mul_smul u v φ := by
    apply ActionIso.ext
    intro x
    change φ x * (↑(u * v)⁻¹ : S) = (φ x * (↑v⁻¹ : S)) * (↑u⁻¹ : S)
    rw [mul_inv_rev, Units.val_mul, mul_assoc]

@[simp, grind =]
theorem ActionIso.units_smul_apply {S : Subsemigroup (Function.End X)} [IsTransformationMonoid S]
    (u : Sˣ) (φ : ActionIso S) (x : X) :
    (u • φ) x = φ x * (↑u⁻¹ : S) := by rfl

@[simp, grind =]
theorem ActionIso.units_smul_symm_apply {S : Subsemigroup (Function.End X)}
    [IsTransformationMonoid S] (u : Sˣ) (φ : ActionIso S) (f : S) :
    (u • φ).toEquiv.symm f = φ.toEquiv.symm (f * (u : S)) := by rfl

/-- The canonical map $\beta : \mathrm{Iso}(\varepsilon_{\mathbf{M}}, \circ_{\mathbf{M}}) \to X$
defined by $\beta(\varphi) = \varphi^{-1}(1)$. -/
def monoidTorsorBeta {S : Subsemigroup (Function.End X)} [IsTransformationMonoid S]
    (φ : ActionIso S) : X :=
  φ.toEquiv.symm 1

lemma monoidTorsorBeta_def {S : Subsemigroup (Function.End X)} [IsTransformationMonoid S] :
    monoidTorsorBeta (S := S) = fun φ : ActionIso S ↦ φ.toEquiv.symm 1 := by rfl

@[simp, grind =]
theorem monoidTorsorBeta_apply {S : Subsemigroup (Function.End X)} [IsTransformationMonoid S]
    (φ : ActionIso S) : monoidTorsorBeta φ = φ.toEquiv.symm 1 := by rfl

/-- For any transformation monoid $S$, the map $\beta(\varphi) = \varphi^{-1}(1)$ is injective. -/
theorem monoidTorsorBeta_injective {S : Subsemigroup (Function.End X)} [IsTransformationMonoid S] :
    Function.Injective (monoidTorsorBeta (S := S)) :=
  fun _ _ h ↦ actionIso_ext_of_symm_one_eq h

/-- Commutativity of the torsor action square (`ReverseRepresentation.tex`, L435–439):
$\beta(u \cdot \varphi) = \varepsilon_{\mathbf{M}}(i(u), \beta(\varphi))$ for all
$u \in \mathrm{Inv}(\mathbf{M}) = S^{\times}$ and $\varphi \in
\mathrm{Iso}(\varepsilon_{\mathbf{M}}, \circ_{\mathbf{M}})$. -/
theorem monoidTorsorBeta_smul {S : Subsemigroup (Function.End X)} [IsTransformationMonoid S]
    (u : Sˣ) (φ : ActionIso S) :
    monoidTorsorBeta (u • φ) = evalAction S (u : S) (monoidTorsorBeta φ) := by
  calc
    monoidTorsorBeta (u • φ) = φ.toEquiv.symm (1 * (u : S)) := by rfl
    _ = φ.toEquiv.symm ((u : S) * 1) := by rw [one_mul, mul_one]
    _ = (u : S).1 (φ.toEquiv.symm 1) := φ.symm_map_mul (u : S) 1
    _ = evalAction S (u : S) (monoidTorsorBeta φ) := by
      rw [evalAction_apply, monoidTorsorBeta_apply]

/-- The action of $\mathrm{Inv}(\mathbf{M}) = S^{\times}$ on
$\mathrm{Iso}(\varepsilon_{\mathbf{M}}, \circ_{\mathbf{M}})$ makes
$\mathrm{Iso}(\varepsilon_{\mathbf{M}}, \circ_{\mathbf{M}})$ an $S^{\times}$-torsor. -/
theorem isGroupTorsor_actionIso_monoid (S : Subsemigroup (Function.End X))
    [IsTransformationMonoid S] : IsGroupTorsor Sˣ (ActionIso S) := by
  constructor
  · rintro ⟨u₁, φ₁⟩ ⟨u₂, φ₂⟩ h
    injection h with hsmul hφ
    subst hφ
    congr 1
    have h1 : (u₁ • φ₁) (φ₁.toEquiv.symm 1) = (u₂ • φ₁) (φ₁.toEquiv.symm 1) :=
      congrArg (fun ψ : ActionIso S ↦ ψ (φ₁.toEquiv.symm 1)) hsmul
    simp only [ActionIso.units_smul_apply, ActionIso.apply_symm_apply, one_mul] at h1
    exact inv_injective (Units.ext h1)
  · rintro ⟨ψ, φ⟩
    let u : Sˣ := pseudounitMulEquivUnits S (actionIsoToPseudounit φ ψ)
    refine ⟨(u, φ), Prod.ext ?_ rfl⟩
    change pseudounitToActionIso φ (unitsToPseudounit u⁻¹) = ψ
    have hu : unitsToPseudounit u⁻¹ = actionIsoToPseudounit φ ψ :=
      (pseudounitMulEquivUnits S).symm_apply_apply (actionIsoToPseudounit φ ψ)
    rw [hu]
    exact (actionIsoEquivPseudounit φ).left_inv ψ

/-- For a transformation group $G$ over $X$ with at least one unrepresentation,
$\beta : \mathrm{Iso}(\varepsilon_{\mathbf{G}}, \circ_{\mathbf{G}}) \to X$ is surjective. -/
theorem groupTorsorBeta_surjective {G : Subsemigroup (Function.End X)} [IsTransformationGroup G]
    (hG : Nonempty (ActionIso G)) :
    Function.Surjective (monoidTorsorBeta (S := G)) := by
  rcases hG with ⟨φ₀⟩
  intro x
  refine ⟨toUnits (φ₀ x) • φ₀, ?_⟩
  simp [monoidTorsorBeta_apply, ActionIso.units_smul_symm_apply]

/-- For a transformation group $G$ over $X$ with at least one unrepresentation,
$\beta : \mathrm{Iso}(\varepsilon_{\mathbf{G}}, \circ_{\mathbf{G}}) \to X$ is bijective, so the
unrepresentation torsor is isomorphic to $\varepsilon_{\mathbf{G}}$ (`ReverseRepresentation.tex`,
L441). -/
theorem groupTorsorBeta_bijective {G : Subsemigroup (Function.End X)} [IsTransformationGroup G]
    (hG : Nonempty (ActionIso G)) :
    Function.Bijective (monoidTorsorBeta (S := G)) :=
  ⟨monoidTorsorBeta_injective, groupTorsorBeta_surjective hG⟩

/-- For a transformation group $G$ over $X$ with a basepoint unrepresentation $\varphi_0$,
$\beta : \mathrm{Iso}(\varepsilon_{\mathbf{G}}, \circ_{\mathbf{G}}) \simeq X$ is an explicit
equivariant bijection with inverse $x \mapsto \mathrm{toUnits}(\varphi_0(x)) \cdot \varphi_0$. -/
def groupTorsorEquiv {G : Subsemigroup (Function.End X)} [IsTransformationGroup G]
    (φ₀ : ActionIso G) : ActionIso G ≃ X where
  toFun := monoidTorsorBeta
  invFun x := toUnits (φ₀ x) • φ₀
  left_inv φ := by
    apply monoidTorsorBeta_injective
    simp [monoidTorsorBeta_apply, ActionIso.units_smul_symm_apply]
  right_inv x := by
    simp [monoidTorsorBeta_apply, ActionIso.units_smul_symm_apply]

@[simp, grind =]
theorem groupTorsorEquiv_apply {G : Subsemigroup (Function.End X)} [IsTransformationGroup G]
    (φ₀ φ : ActionIso G) :
    groupTorsorEquiv φ₀ φ = monoidTorsorBeta φ := by rfl

theorem groupTorsorEquiv_smul {G : Subsemigroup (Function.End X)} [IsTransformationGroup G]
    (φ₀ : ActionIso G) (g : G) (φ : ActionIso G) :
    groupTorsorEquiv φ₀ (toUnits g • φ) = evalAction G g (groupTorsorEquiv φ₀ φ) :=
  monoidTorsorBeta_smul (toUnits g) φ

end Papers.arxiv_2410_00146
