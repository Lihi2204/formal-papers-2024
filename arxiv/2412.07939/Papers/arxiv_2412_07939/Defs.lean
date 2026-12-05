module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sotirios Henning, "A Monadic Calculus with
   Episodic Flows", arXiv:2412.07939, https://arxiv.org/abs/2412.07939. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Data.Matrix.Basic

/-!
# Core Definitions for the Monadic Calculus with Episodic Flows

Core categorical structures, process lattices, recursive inspection, and episodic inverses
formalizing Sections 1 and 2 of Sotirios Henning, *A Monadic Calculus with Episodic Flows*
(`arXiv:2412.07939`, `main.tex:51-312`).

## Main definitions

- `Episodic`, `EpHom`, and the groupoid structure on **Ep** (`def:Nul`, `main.tex:59-68`).
- `Succeeds` and `Fails` (`ax:SuccessAndFailure`, `main.tex:70-72`).
- `Episode` ($E(\mathcal{C})$) and `reduction` ($\delta$) (`def:Episode`, `def:Reduction`,
  `main.tex:82-116`).
- `ReducibleCategory`, `IsInspectible`, `CollectibleStructure`, `EpisodicStructure`,
  `ActionCategory`, `IsFlow`, `EpisodicFlowCategory`, and `IsEpisodicFlow` (`main.tex:94-161`).
- `FlowVertex`, `FlowArrow`, and `FlowCat` encoding the grid category of a flow
  (`prop:EpFlowCat`, `main.tex:163-176`).
- `Action`, `ProcessLattice`, `Action.toCat`, `inspectWalk`, `Action.inspect`,
  `ProcessLattice.failureCount` ($F$), `ProcessLattice.successCount` ($S$),
  `Action.epInverse`, `ProcessLattice.epInverse`, `ProcessLattice.compose`, `pairLattice`,
  and `unwrapEpisode` (`main.tex:195-312`).
-/

public section

namespace Papers.arxiv_2412_07939

open CategoryTheory

/-! ### Section 1: Episodics, Episodes, and Action Categories -/

/-- The two objects `ω` (failure) and `ω*` (success) of the category **Ep**
(Definition 1.1, `def:Nul`, `main.tex:59-61`). -/
inductive Episodic : Type
  | omega : Episodic
  | omegaStar : Episodic
  deriving DecidableEq, Inhabited

/-- The episodic involution `ω ↦ ω*`, `ω* ↦ ω` on **Ep**
(Definition 2.7, `def:EpInverse`, `main.tex:269`). -/
def Episodic.inv : Episodic → Episodic
  | .omega => .omegaStar
  | .omegaStar => .omega

@[simp]
theorem Episodic.inv_omega : Episodic.omega.inv = .omegaStar := by rfl

@[simp]
theorem Episodic.inv_omegaStar : Episodic.omegaStar.inv = .omega := by rfl

@[simp]
theorem Episodic.inv_inv (e : Episodic) : e.inv.inv = e := by
  cases e <;> rfl

/-- Boolean interpretation of episodics: `ω* ↦ true` and `ω ↦ false` (`main.tex:374`). -/
def Episodic.toBool : Episodic → Bool
  | .omega => false
  | .omegaStar => true

/-- Inverse of `Episodic.toBool`: `true ↦ ω*` and `false ↦ ω`. -/
def Episodic.ofBool : Bool → Episodic
  | false => .omega
  | true => .omegaStar

@[simp]
theorem Episodic.toBool_omega : Episodic.omega.toBool = false := by rfl

@[simp]
theorem Episodic.toBool_omegaStar : Episodic.omegaStar.toBool = true := by rfl

@[simp]
theorem Episodic.ofBool_false : Episodic.ofBool false = .omega := by rfl

@[simp]
theorem Episodic.ofBool_true : Episodic.ofBool true = .omegaStar := by rfl

@[simp]
theorem Episodic.ofBool_toBool (e : Episodic) : Episodic.ofBool e.toBool = e := by
  cases e <;> rfl

@[simp]
theorem Episodic.toBool_ofBool (b : Bool) : (Episodic.ofBool b).toBool = b := by
  cases b <;> rfl

/-- Equivalence between `Episodic` and `Bool`. -/
def Episodic.equivBool : Episodic ≃ Bool where
  toFun := Episodic.toBool
  invFun := Episodic.ofBool
  left_inv := Episodic.ofBool_toBool
  right_inv := Episodic.toBool_ofBool

@[simp]
theorem Episodic.equivBool_apply (e : Episodic) : Episodic.equivBool e = e.toBool := by rfl

@[simp]
theorem Episodic.equivBool_symm_apply (b : Bool) :
    Episodic.equivBool.symm b = Episodic.ofBool b := by rfl

instance instFintypeEpisodic : Fintype Episodic :=
  Fintype.ofEquiv Bool Episodic.equivBool.symm

@[simp]
theorem Episodic.card : Fintype.card Episodic = 2 := by
  rw [Fintype.card_congr Episodic.equivBool, Fintype.card_bool]

/-- Morphisms of the category **Ep** (Definition 1.1, `def:Nul`, `main.tex:65-67`).
For each source `x`, `delta x` is the unique morphism `x ⟶ ω` and `deltaInv x` is the
unique morphism `x ⟶ ω*`. -/
inductive EpHom : Episodic → Episodic → Type
  | delta (x : Episodic) : EpHom x .omega
  | deltaInv (x : Episodic) : EpHom x .omegaStar
  deriving DecidableEq

instance instUniqueEpHom (x y : Episodic) : Unique (EpHom x y) where
  default := match y with
    | .omega => .delta x
    | .omegaStar => .deltaInv x
  uniq f := by cases f <;> rfl

instance instCategoryEpisodic : Category.{0} Episodic where
  Hom := EpHom
  id x := match x with
    | .omega => .delta .omega
    | .omegaStar => .deltaInv .omegaStar
  comp {_ _ z} _ _ := match z with
    | .omega => .delta _
    | .omegaStar => .deltaInv _
  id_comp {_ _} f := Subsingleton.elim _ f
  comp_id {_ _} f := Subsingleton.elim _ f
  assoc _ _ _ := Subsingleton.elim _ _

instance instGroupoidEpisodic : Groupoid.{0} Episodic :=
  Groupoid.ofHomUnique (fun {x y} => instUniqueEpHom x y)

/-- A map `f : X → Episodic` succeeds under inspection of `x` when `f x = ω*`
(Axiom 3, `ax:SuccessAndFailure`, `main.tex:70-72`). -/
def Succeeds {X : Type*} (f : X → Episodic) (x : X) : Prop :=
  f x = .omegaStar

/-- A map `f : X → Episodic` fails under inspection of `x` when `f x = ω`
(Axiom 3, `ax:SuccessAndFailure`, `main.tex:70-72`). -/
def Fails {X : Type*} (f : X → Episodic) (x : X) : Prop :=
  f x = .omega

/-- Characterization of `Succeeds`. -/
theorem succeeds_iff {X : Type*} (f : X → Episodic) (x : X) :
    Succeeds f x ↔ f x = .omegaStar := by rfl

/-- Characterization of `Fails`. -/
theorem fails_iff {X : Type*} (f : X → Episodic) (x : X) :
    Fails f x ↔ f x = .omega := by rfl

/-- Every inspection either succeeds or fails (`ax:SuccessAndFailure`, `main.tex:70-72`). -/
theorem succeeds_or_fails {X : Type*} (f : X → Episodic) (x : X) :
    Succeeds f x ∨ Fails f x := by
  unfold Succeeds Fails
  cases h : f x
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Failure is equivalent to not succeeding (`ax:SuccessAndFailure`, `main.tex:70-72`). -/
theorem fails_iff_not_succeeds {X : Type*} (f : X → Episodic) (x : X) :
    Fails f x ↔ ¬Succeeds f x := by
  unfold Succeeds Fails
  cases h : f x <;> simp

/-- The episode $E(\mathcal{C}) = \{\omega\} \cup \{\omega^*\} \times \mathrm{ob}(\mathcal{C})$
associated to a carrier of objects (Definition 1.2, `def:Episode`, `main.tex:82-88`). -/
inductive Episode (α : Type*) : Type _
  | fail : Episode α
  | succeed (val : α) : Episode α
  deriving DecidableEq

/-- Equivalence between `Episode α` and `Option α` (`Maybe := Just(flow) | None`,
`main.tex:108`). -/
def Episode.equivOption (α : Type*) : Episode α ≃ Option α where
  toFun
    | .fail => none
    | .succeed a => some a
  invFun
    | none => .fail
    | some a => .succeed a
  left_inv e := by cases e <;> rfl
  right_inv o := by cases o <;> rfl

@[simp]
theorem Episode.equivOption_fail (α : Type*) :
    Episode.equivOption α .fail = none := by rfl

@[simp]
theorem Episode.equivOption_succeed {α : Type*} (a : α) :
    Episode.equivOption α (.succeed a) = some a := by rfl

instance instFintypeEpisode {α : Type*} [Fintype α] : Fintype (Episode α) :=
  Fintype.ofEquiv (Option α) (Episode.equivOption α).symm

/-- Equivalence between `Episode α` and `PUnit ⊕ α`, matching
$\{\omega\} \cup \{\omega^*\} \times \alpha$ (`eq:Episode`, `main.tex:87`). -/
def Episode.equivSum (α : Type*) : Episode α ≃ PUnit ⊕ α where
  toFun
    | .fail => Sum.inl PUnit.unit
    | .succeed a => Sum.inr a
  invFun
    | Sum.inl _ => .fail
    | Sum.inr a => .succeed a
  left_inv e := by cases e <;> rfl
  right_inv s := by cases s <;> rfl

@[simp]
theorem Episode.equivSum_fail (α : Type*) :
    Episode.equivSum α .fail = Sum.inl PUnit.unit := by rfl

@[simp]
theorem Episode.equivSum_succeed {α : Type*} (a : α) :
    Episode.equivSum α (.succeed a) = Sum.inr a := by rfl

/-- The reduction (reductor) operator $\delta : E(\mathcal{C}) \to \mathrm{ob}(\mathbf{Ep})$
sending $(\omega^*, \varphi) \mapsto \omega^*$ and $\omega \mapsto \omega$
(Definition 1.3, `def:Reduction`, `eq:Reduction_1`, `eq:Reduction_2`, `main.tex:90-116`). -/
def reduction {α : Type*} : Episode α → Episodic
  | .fail => .omega
  | .succeed _ => .omegaStar

@[simp]
theorem reduction_fail {α : Type*} : reduction (Episode.fail : Episode α) = .omega := by rfl

@[simp]
theorem reduction_succeed {α : Type*} (a : α) :
    reduction (Episode.succeed a) = .omegaStar := by rfl

/-- Reduction equals `ω*` if and only if the episode succeeded. -/
theorem reduction_eq_omegaStar_iff {α : Type*} (e : Episode α) :
    reduction e = .omegaStar ↔ ∃ a, e = .succeed a := by
  cases e with
  | fail => simp
  | succeed a => exact ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩

/-- Reduction equals `ω` if and only if the episode failed. -/
@[simp]
theorem reduction_eq_omega_iff {α : Type*} (e : Episode α) :
    reduction e = .omega ↔ e = .fail := by
  cases e <;> simp

/-- A category $\mathcal{C}$ is **reducible** when **Ep** embeds as a full subcategory of
$\mathcal{C}$ (Definition 1.4, `def:ReducibleProperty`, `main.tex:94-96`). -/
structure ReducibleCategory (C : Type*) [Category C] where
  /-- Full subcategory inclusion functor $\mathbf{Ep} \hookrightarrow \mathcal{C}$. -/
  incl : Episodic ⥤ C
  /-- The inclusion functor is fully faithful. -/
  fullyFaithful : incl.FullyFaithful
  /-- The inclusion functor is injective on objects. -/
  obj_injective : Function.Injective incl.obj

/-- Image of `ω` in a reducible category. -/
abbrev ReducibleCategory.omega {C : Type*} [Category C] (R : ReducibleCategory C) : C :=
  R.incl.obj .omega

/-- Image of `ω*` in a reducible category. -/
abbrev ReducibleCategory.omegaStar {C : Type*} [Category C] (R : ReducibleCategory C) : C :=
  R.incl.obj .omegaStar

/-- The embedded objects `ω` and `ω*` in a reducible category are distinct. -/
theorem ReducibleCategory.omega_ne_omegaStar {C : Type*} [Category C]
    (R : ReducibleCategory C) : R.omega ≠ R.omegaStar := by
  intro h
  have := R.obj_injective h
  exact Episodic.noConfusion this

/-- A reducible category $\mathcal{C}$ is **inspectible** when every object $\alpha$ admits
morphisms $\alpha \to \omega^*$ and $\alpha \to \omega$
(Definition 1.5, `def:InspectibleProperty`, `main.tex:98-100`). -/
def IsInspectible {C : Type*} [Category C] (R : ReducibleCategory C) : Prop :=
  ∀ α : C, Nonempty (α ⟶ R.omegaStar) ∧ Nonempty (α ⟶ R.omega)

/-- Characterization of `IsInspectible`. -/
theorem isInspectible_iff {C : Type*} [Category C] (R : ReducibleCategory C) :
    IsInspectible R ↔ ∀ α : C, Nonempty (α ⟶ R.omegaStar) ∧ Nonempty (α ⟶ R.omega) := by rfl

/-- Inspectibility is equivalent to every object being the vertex of a cone over **Ep**
(Remark at `main.tex:78-80` and Definition 1.10 at `main.tex:150`). -/
theorem isInspectible_iff_cone {C : Type*} [Category C] (R : ReducibleCategory C) :
    IsInspectible R ↔ ∀ α : C, ∃ c : Limits.Cone R.incl, c.pt = α := by
  constructor
  · intro h α
    rcases (h α).2 with ⟨f⟩
    refine ⟨{
      pt := α
      π := {
        app := fun e => match e with
          | .omega => f
          | .omegaStar => f ≫ R.incl.map (.deltaInv .omega)
        naturality := fun {X Y} g => by
          simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
          cases X <;> cases Y <;> cases g
          · dsimp only
            have hid : (EpHom.delta Episodic.omega : Episodic.omega ⟶ Episodic.omega) =
                𝟙 Episodic.omega := rfl
            rw [hid, R.incl.map_id, Category.comp_id]
          · rfl
          · dsimp only
            rw [Category.assoc, ← R.incl.map_comp]
            have hcomp :
                (EpHom.deltaInv Episodic.omega ≫ EpHom.delta Episodic.omegaStar :
                  Episodic.omega ⟶ Episodic.omega) = 𝟙 Episodic.omega := rfl
            rw [hcomp, R.incl.map_id, Category.comp_id]
          · dsimp only
            have hid :
                (EpHom.deltaInv Episodic.omegaStar : Episodic.omegaStar ⟶ Episodic.omegaStar) =
                  𝟙 Episodic.omegaStar := rfl
            rw [hid, R.incl.map_id, Category.comp_id]
      }
    }, rfl⟩
  · intro h α
    rcases h α with ⟨c, rfl⟩
    exact ⟨⟨c.π.app .omegaStar⟩, ⟨c.π.app .omega⟩⟩

/-- Collectible structure on a reducible category $\mathcal{C}$
(Definition 1.6, `def:CollectibleProperty`, `eq:IndexOperationSuccess`,
`eq:IndexOperationFailure`, `main.tex:120-135`).
The operation `collect p q φ` models $p\omega \circ_\varphi q\omega^* \in E(\mathcal{C})$. -/
structure CollectibleStructure {C : Type*} [Category C] (R : ReducibleCategory C) where
  /-- Containment relation $\alpha \in \varphi$ between objects of $\mathcal{C}$. -/
  mem : C → C → Prop
  /-- Double-index collection operation $p\omega \circ_\varphi q\omega^*$. -/
  collect : ℕ → ℕ → C → Episode C
  /-- An action $\alpha$ belongs to $\varphi$ iff some index pair yields $(\omega^*, \alpha)$. -/
  mem_iff_exists_collect : ∀ α φ, mem α φ ↔ ∃ p q : ℕ, collect p q φ = .succeed α

/-- Single-index notation `0ω ∘_φ iω*` (Remark at `main.tex:133-135`). -/
def CollectibleStructure.singleIndex {C : Type*} [Category C] {R : ReducibleCategory C}
    (col : CollectibleStructure R) (i : ℕ) (φ : C) : Episode C :=
  col.collect 0 i φ

/-- An action $\alpha$ does not belong to $\varphi$ iff no index pair yields
$(\omega^*, \alpha)$. -/
theorem CollectibleStructure.not_mem_iff {C : Type*} [Category C] {R : ReducibleCategory C}
    (col : CollectibleStructure R) (α φ : C) :
    ¬col.mem α φ ↔ ∀ p q : ℕ, col.collect p q φ ≠ .succeed α := by
  rw [col.mem_iff_exists_collect]
  push Not
  rfl

/-- An episodic structure on a reducible category $\mathcal{C}$, witnessing
$E(\mathcal{C}) \subseteq \mathrm{ob}(\mathcal{C})$ with $\omega \in E(\mathcal{C})$
identified with $\omega \in \mathrm{ob}(\mathbf{Ep}) \subseteq \mathrm{ob}(\mathcal{C})$
(Definition 1.7, `def:EpisodicProperty`, `main.tex:137-139`). -/
structure EpisodicStructure {C : Type*} [Category C] (R : ReducibleCategory C) where
  /-- Injective embedding $E(\mathcal{C}) \hookrightarrow \mathrm{ob}(\mathcal{C})$. -/
  embed : Episode C ↪ C
  /-- The failure episode $\omega$ maps to the embedded object $\omega$ of **Ep**. -/
  embed_fail : embed .fail = R.omega

/-- An **action category** is a reducible category that is inspectible and collectible
(Definition 1.8, `def:ActionCategory`, `main.tex:141-143`). -/
structure ActionCategory (C : Type*) [Category C] extends ReducibleCategory C where
  /-- Inspectibility witness. -/
  inspectible : IsInspectible toReducibleCategory
  /-- Collectible indexing structure. -/
  collectible : CollectibleStructure toReducibleCategory

/-- A **flow** in an action category is an object not belonging to $\mathrm{ob}(\mathbf{Ep})$
(Definitions 1.9–1.10, `def:Action`, `def:Flow`, `main.tex:145-151`). -/
def IsFlow {C : Type*} [Category C] (A : ActionCategory C) (α : C) : Prop :=
  α ≠ A.omega ∧ α ≠ A.omegaStar

/-- Every flow in an action category forms the vertex of a cone over **Ep**
(Definition 1.10 remark, `main.tex:150`). -/
theorem IsFlow.exists_cone {C : Type*} [Category C] {A : ActionCategory C} {α : C}
    (_ : IsFlow A α) : ∃ c : Limits.Cone A.incl, c.pt = α :=
  (isInspectible_iff_cone A.toReducibleCategory).mp A.inspectible α

/-- An **episodic flow category** is an episodic action category equipped with an inspection
operation $\langle \cdot \rangle : \mathrm{ob}(\mathcal{E}) \to E(\mathcal{E})$
(Definition 1.11, `def:EpisodicFlowCategory`, `main.tex:155-157`). -/
structure EpisodicFlowCategory (C : Type*) [Category C] extends ActionCategory C where
  /-- Episodic embedding $E(\mathcal{E}) \hookrightarrow \mathrm{ob}(\mathcal{E})$. -/
  episodic : EpisodicStructure toReducibleCategory
  /-- Inspection map $\langle \cdot \rangle : \mathrm{ob}(\mathcal{E}) \to E(\mathcal{E})$. -/
  inspect : C → Episode C

/-- The reduced inspection $\delta\langle \alpha \rangle \in \mathrm{ob}(\mathbf{Ep})$ in an
episodic flow category (`main.tex:156`). -/
def EpisodicFlowCategory.reducedInspect {C : Type*} [Category C]
    (E : EpisodicFlowCategory C) (α : C) : Episodic :=
  reduction (E.inspect α)

/-- Evaluation of `EpisodicFlowCategory.reducedInspect`. -/
theorem EpisodicFlowCategory.reducedInspect_eq {C : Type*} [Category C]
    (E : EpisodicFlowCategory C) (α : C) :
    E.reducedInspect α = reduction (E.inspect α) := by rfl

/-- An **episodic flow** is a flow in an episodic flow category
(Definition 1.12, `def:EpisodicFlow`, `main.tex:159-161`). -/
def IsEpisodicFlow {C : Type*} [Category C] (E : EpisodicFlowCategory C) (α : C) : Prop :=
  IsFlow E.toActionCategory α

/-- Characterization of `IsEpisodicFlow`. -/
theorem isEpisodicFlow_iff {C : Type*} [Category C] (E : EpisodicFlowCategory C) (α : C) :
    IsEpisodicFlow E α ↔ IsFlow E.toActionCategory α := by rfl

/-! ### Grid Flow Categories (Proposition 1.1 Diagram) -/

/-- Vertices of the grid category associated to an $m \times n$ flow
(Proposition 1.1 diagram, `main.tex:169-175`; empty case per Remark at `main.tex:253-255`). -/
inductive FlowVertex (m n : ℕ) : Type
  | node (i : Fin m) (j : Fin n) : FlowVertex m n
  | successExit (i : Fin m) : FlowVertex m n
  | failExit : FlowVertex m n
  | emptyExit : FlowVertex m n
  deriving DecidableEq

/-- Generating arrows $\sigma_{ij}, \theta_{ij}, \Sigma_i, \Theta_j$ of an $m \times n$ flow
quiver (Proposition 1.1 diagram, `main.tex:169-175`). -/
inductive FlowArrow (m n : ℕ) : FlowVertex m n → FlowVertex m n → Type
  | sigma (i : Fin m) (j : Fin n) (hj : j.val + 1 < n) :
      FlowArrow m n (.node i j) (.node i ⟨j.val + 1, hj⟩)
  | theta (i : Fin m) (j : Fin n) (hi : i.val + 1 < m) :
      FlowArrow m n (.node i j) (.node ⟨i.val + 1, hi⟩ j)
  | bigSigma (i : Fin m) (hn : 0 < n) :
      FlowArrow m n (.node i ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) (.successExit i)
  | bigTheta (j : Fin n) (hm : 0 < m) :
      FlowArrow m n (.node ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ j) .failExit

instance instQuiverFlowVertex (m n : ℕ) : Quiver (FlowVertex m n) where
  Hom := FlowArrow m n

/-- The free category generated by the $m \times n$ flow quiver
(Proposition 1.1, `prop:EpFlowCat`, `main.tex:163-176`). -/
abbrev FlowCat (m n : ℕ) : Type :=
  Paths (FlowVertex m n)

/-- Canonical discrete terminal category representing a single episodic object `e` in **Cat**. -/
abbrev EpTerminalCat (e : Episodic) : Type :=
  Discrete { x : Episodic // x = e }

/-! ### Section 2: Concrete Actions, Process Lattices, Inspection, and Episodic Inverse -/

/-- Concrete actions of the episodic flow category $\Phi$: either an episodic $\omega, \omega^*$
or an $m \times n$ flow whose cells are actions (Section 2, `main.tex:195-223`). -/
inductive Action : Type
  | episodic (e : Episodic) : Action
  | flow (rows cols : ℕ) (entries : Fin rows → Fin cols → Action) : Action

/-- A **process lattice** $\Lambda \in \mathbb{L}$: an $m \times n$ matrix of actions modeling a
flow in $\Phi$ (Definitions 2.2–2.3, `def:ProcessMatroid`, `main.tex:205-223`). -/
structure ProcessLattice : Type where
  /-- Number of rows $m$. -/
  rows : ℕ
  /-- Number of columns $n$. -/
  cols : ℕ
  /-- The $m \times n$ matrix of entry actions. -/
  entries : Matrix (Fin rows) (Fin cols) Action

/-- View a process lattice $\Lambda$ as its modeled flow action in $\Phi$
($\Lambda \cong \varphi$). -/
@[expose]
def ProcessLattice.toAction (Λ : ProcessLattice) : Action :=
  .flow Λ.rows Λ.cols Λ.entries

/-- Extensionality for process lattices. -/
theorem ProcessLattice.ext {Λ₁ Λ₂ : ProcessLattice}
    (hrows : Λ₁.rows = Λ₂.rows) (hcols : Λ₁.cols = Λ₂.cols)
    (hentries : ∀ (i : Fin Λ₁.rows) (j : Fin Λ₁.cols),
      Λ₁.entries i j = Λ₂.entries (i.cast hrows) (j.cast hcols)) :
    Λ₁ = Λ₂ := by
  cases Λ₁ with
  | mk m₁ n₁ E₁ =>
    cases Λ₂ with
    | mk m₂ n₂ E₂ =>
      dsimp only at hrows hcols hentries
      subst hrows
      subst hcols
      congr 1
      funext i j
      exact hentries i j

/-- `ProcessLattice.toAction` is injective. -/
theorem ProcessLattice.toAction_injective : Function.Injective ProcessLattice.toAction := by
  intro Λ₁ Λ₂ h
  cases Λ₁ with
  | mk m₁ n₁ E₁ =>
    cases Λ₂ with
    | mk m₂ n₂ E₂ =>
      injection h with hrows hcols hentries
      subst hrows
      subst hcols
      cases hentries
      rfl

/-- A process lattice is empty when it has zero elements (`rows = 0 ∨ cols = 0`). -/
def ProcessLattice.IsEmpty (Λ : ProcessLattice) : Prop :=
  Λ.rows = 0 ∨ Λ.cols = 0

/-- Characterization of `ProcessLattice.IsEmpty`. -/
theorem ProcessLattice.isEmpty_iff (Λ : ProcessLattice) :
    Λ.IsEmpty ↔ Λ.rows = 0 ∨ Λ.cols = 0 := by rfl

/-- Characterization of `IsFlow`. -/
theorem isFlow_iff {C : Type*} [Category C] (A : ActionCategory C) (α : C) :
    IsFlow A α ↔ α ≠ A.omega ∧ α ≠ A.omegaStar := by rfl

/-- The canonical $0 \times 0$ empty process lattice `()`. -/
abbrev ProcessLattice.empty : ProcessLattice :=
  ProcessLattice.mk 0 0 (fun i => Fin.elim0 i)

theorem ProcessLattice.empty_isEmpty : ProcessLattice.empty.IsEmpty :=
  Or.inl rfl

/-- Construct a $1 \times n$ row process lattice. -/
abbrev ProcessLattice.row (n : ℕ) (f : Fin n → Action) : ProcessLattice :=
  ProcessLattice.mk 1 n (fun _ j => f j)

/-- Construct an $m \times 1$ column process lattice. -/
abbrev ProcessLattice.col (m : ℕ) (f : Fin m → Action) : ProcessLattice :=
  ProcessLattice.mk m 1 (fun i _ => f i)

/-- The $1 \times 1$ singleton process lattice `(α)`. -/
abbrev singletonLattice (α : Action) : ProcessLattice :=
  ProcessLattice.row 1 (fun _ => α)

/-- The $1 \times 2$ lifted-episode process lattice `(ω*  α)`
(Definition 2.10, `main.tex:302-306`). -/
abbrev pairLattice (α : Action) : ProcessLattice :=
  ProcessLattice.row 2 (fun j => if j.val = 0 then .episodic .omegaStar else α)

/-- Map each concrete action in $\Phi$ to its small category in **Cat**:
`ω` and `ω*` map to distinct 1-object discrete categories, and an $m \times n$ flow maps to its
grid path category `FlowCat m n`. -/
@[expose]
def Action.toCat : Action → Cat.{0, 0}
  | .episodic e => Cat.of (EpTerminalCat e)
  | .flow m n _ => Cat.of (FlowCat m n)

/-- Category structure on `Action` making $\Phi$ a full subcategory of **Cat**. -/
instance instCategoryAction : Category.{0} Action where
  Hom α β := Action.toCat α ⟶ Action.toCat β
  id α := 𝟙 (Action.toCat α)
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

/-- The faithful, full inclusion functor $\Phi \hookrightarrow \mathbf{Cat}$. -/
@[expose]
def actionToCatFunctor : Action ⥤ Cat.{0, 0} where
  obj := Action.toCat
  map f := f

/-- The inclusion $\Phi \hookrightarrow \mathbf{Cat}$ is fully faithful. -/
def actionToCatFunctor_fullyFaithful : actionToCatFunctor.FullyFaithful where
  preimage f := f

/-- Execute the 0-indexed inspection walk on an $m \times n$ grid with cell decisions
`entryDec i j : Episodic`, starting at `(r, c)`. At each in-bounds cell, `ω` increments the row
and `ω*` increments the column until `r = m` or `c = n`
(Definition 2.4, `def:Inspection`, `main.tex:225-241`). -/
def inspectWalk {m n : ℕ} (entryDec : Fin m → Fin n → Episodic) : ℕ → ℕ → ℕ × ℕ :=
  fun r c =>
    if hr : r < m then
      if hc : c < n then
        match entryDec ⟨r, hr⟩ ⟨c, hc⟩ with
        | .omega => inspectWalk entryDec (r + 1) c
        | .omegaStar => inspectWalk entryDec r (c + 1)
      else (r, c)
    else (r, c)
termination_by r c => (m - r) + (n - c)

/-- Unfolding equation for `inspectWalk` at an out-of-bounds row. -/
theorem inspectWalk_of_ge_rows {m n : ℕ} (entryDec : Fin m → Fin n → Episodic)
    {r c : ℕ} (hr : m ≤ r) : inspectWalk entryDec r c = (r, c) := by
  rw [inspectWalk]
  simp [Nat.not_lt.mpr hr]

/-- Unfolding equation for `inspectWalk` at an out-of-bounds column. -/
theorem inspectWalk_of_ge_cols {m n : ℕ} (entryDec : Fin m → Fin n → Episodic)
    {r c : ℕ} (hc : n ≤ c) : inspectWalk entryDec r c = (r, c) := by
  rw [inspectWalk]
  by_cases hr : r < m
  · simp [hr, Nat.not_lt.mpr hc]
  · simp [hr]

/-- Unfolding equation for `inspectWalk` when the current cell reduces to `ω`. -/
theorem inspectWalk_step_omega {m n : ℕ} (entryDec : Fin m → Fin n → Episodic)
    {r c : ℕ} (hr : r < m) (hc : c < n) (h : entryDec ⟨r, hr⟩ ⟨c, hc⟩ = .omega) :
    inspectWalk entryDec r c = inspectWalk entryDec (r + 1) c := by
  rw [inspectWalk]
  simp [hr, hc, h]

/-- Unfolding equation for `inspectWalk` when the current cell reduces to `ω*`. -/
theorem inspectWalk_step_omegaStar {m n : ℕ} (entryDec : Fin m → Fin n → Episodic)
    {r c : ℕ} (hr : r < m) (hc : c < n) (h : entryDec ⟨r, hr⟩ ⟨c, hc⟩ = .omegaStar) :
    inspectWalk entryDec r c = inspectWalk entryDec r (c + 1) := by
  rw [inspectWalk]
  simp [hr, hc, h]

/-- Recursive **inspection** $\langle \alpha \rangle \in E(\Phi)$ of an action
(Definition 2.4, `def:Inspection`, `main.tex:225-241`). -/
def Action.inspect : Action → Episode Action
  | .episodic .omega => .fail
  | .episodic .omegaStar => .succeed (.episodic .omega)
  | .flow m n entries =>
    if m = 0 then
      .succeed (.episodic .omega)
    else if hn : n = 0 then
      .succeed (.episodic .omega)
    else
      let entryDec : Fin m → Fin n → Episodic :=
        fun i j => reduction (Action.inspect (entries i j))
      let res := inspectWalk entryDec 0 0
      if h : res.2 = n ∧ res.1 < m then
        .succeed (entries ⟨res.1, h.2⟩ ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos⟩)
      else
        .fail
termination_by structural a => a

@[simp]
theorem Action.inspect_omega : Action.inspect (.episodic .omega) = .fail := by rfl

@[simp]
theorem Action.inspect_omegaStar :
    Action.inspect (.episodic .omegaStar) = .succeed (.episodic .omega) := by rfl

/-- Inspection of a process lattice $\langle \Lambda \rangle := \langle \varphi \rangle$
for $\Lambda \cong \varphi$ (`main.tex:238`). -/
def ProcessLattice.inspect (Λ : ProcessLattice) : Episode Action :=
  Action.inspect Λ.toAction

/-- Inspecting `Λ.toAction` equals `Λ.inspect`. -/
theorem ProcessLattice.inspect_toAction (Λ : ProcessLattice) :
    Action.inspect Λ.toAction = Λ.inspect := by rfl

/-- Inspecting a flow action coincides with inspecting its process lattice. -/
theorem Action.inspect_flow (m n : ℕ) (entries : Fin m → Fin n → Action) :
    Action.inspect (.flow m n entries) = (ProcessLattice.mk m n entries).inspect := by rfl

/-- Cell-level reduction table for a process lattice. -/
def ProcessLattice.entryDecisions (Λ : ProcessLattice) : Fin Λ.rows → Fin Λ.cols → Episodic :=
  fun i j => reduction (Action.inspect (Λ.entries i j))

/-- Evaluate the cell-level reduction table of a process lattice at `(i, j)`. -/
theorem ProcessLattice.entryDecisions_apply (Λ : ProcessLattice)
    (i : Fin Λ.rows) (j : Fin Λ.cols) :
    Λ.entryDecisions i j = reduction (Action.inspect (Λ.entries i j)) := by rfl

/-- Terminal 0-indexed coordinates `(p' - 1, q' - 1)` of inspecting a process lattice. -/
def ProcessLattice.inspectEnd (Λ : ProcessLattice) : ℕ × ℕ :=
  inspectWalk Λ.entryDecisions 0 0

/-- Terminal coordinates equal `inspectWalk Λ.entryDecisions 0 0`. -/
theorem ProcessLattice.inspectEnd_eq_walk (Λ : ProcessLattice) :
    Λ.inspectEnd = inspectWalk Λ.entryDecisions 0 0 := by rfl

/-- Number of failures $F(\Lambda) = p' - 1$ encountered during inspection
(Definition 2.6, `main.tex:261-263`). -/
def ProcessLattice.failureCount (Λ : ProcessLattice) : ℕ :=
  Λ.inspectEnd.1

/-- Failure count equals `Λ.inspectEnd.1`. -/
theorem ProcessLattice.failureCount_eq_inspectEnd_fst (Λ : ProcessLattice) :
    Λ.failureCount = Λ.inspectEnd.1 := by rfl

/-- Failure count equals the first coordinate of `inspectWalk`. -/
theorem ProcessLattice.failureCount_eq_fst (Λ : ProcessLattice) :
    Λ.failureCount = (inspectWalk Λ.entryDecisions 0 0).1 := by rfl

/-- Number of successes $S(\Lambda) = q' - 1$ encountered during inspection
(Definition 2.6, `main.tex:261-263`). -/
def ProcessLattice.successCount (Λ : ProcessLattice) : ℕ :=
  Λ.inspectEnd.2

/-- Success count equals `Λ.inspectEnd.2`. -/
theorem ProcessLattice.successCount_eq_inspectEnd_snd (Λ : ProcessLattice) :
    Λ.successCount = Λ.inspectEnd.2 := by rfl

/-- Success count equals the second coordinate of `inspectWalk`. -/
theorem ProcessLattice.successCount_eq_snd (Λ : ProcessLattice) :
    Λ.successCount = (inspectWalk Λ.entryDecisions 0 0).2 := by rfl

/-- Equation lemma for inspecting an empty process lattice (`main.tex:240`). -/
theorem ProcessLattice.inspect_of_isEmpty {Λ : ProcessLattice} (h : Λ.IsEmpty) :
    Λ.inspect = .succeed (.episodic .omega) := by
  unfold ProcessLattice.inspect ProcessLattice.toAction
  rcases h with hm | hn
  · simp [Action.inspect, hm]
  · by_cases hm : Λ.rows = 0
    · simp [Action.inspect, hm]
    · simp [Action.inspect, hm, hn]

/-- Equation lemma for inspecting a non-empty process lattice. -/
theorem ProcessLattice.inspect_of_nonempty {Λ : ProcessLattice}
    (hm : Λ.rows ≠ 0) (hn : Λ.cols ≠ 0) :
    Λ.inspect =
      if h : Λ.successCount = Λ.cols ∧ Λ.failureCount < Λ.rows then
        .succeed
          (Λ.entries ⟨Λ.failureCount, h.2⟩
            ⟨Λ.cols - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos⟩)
      else
        .fail := by
  unfold ProcessLattice.inspect ProcessLattice.toAction ProcessLattice.successCount
    ProcessLattice.failureCount ProcessLattice.inspectEnd ProcessLattice.entryDecisions
  rw [Action.inspect.eq_def]
  simp [hm, hn]

/-- The **episodic inverse** $\alpha^*$ of an action: swaps `ω` and `ω*`, and transposes flows
while recursively inverting each entry (Definition 2.7, `def:EpInverse`, `main.tex:265-271`). -/
def Action.epInverse : Action → Action
  | .episodic e => .episodic e.inv
  | .flow m n entries => .flow n m (fun i j => (entries j i).epInverse)
termination_by structural a => a

@[simp]
theorem Action.epInverse_episodic (e : Episodic) :
    (Action.episodic e).epInverse = .episodic e.inv := by rfl

@[simp]
theorem Action.epInverse_flow (m n : ℕ) (entries : Fin m → Fin n → Action) :
    (Action.flow m n entries).epInverse =
      .flow n m (fun i j => (entries j i).epInverse) := by rfl

/-- Episodic inverse is an involution on `Action`. -/
@[simp]
theorem Action.epInverse_epInverse (a : Action) : a.epInverse.epInverse = a := by
  induction a with
  | episodic e => simp
  | flow m n entries ih =>
    simp only [Action.epInverse_flow]
    congr 1
    funext i j
    exact ih i j

/-- The **episodic inverse** $\Lambda^*$ of a process lattice, defined via `Matrix.transpose`
as $\Lambda^*_{ij} = (\Lambda^T_{ij})^*$ (Definition 2.7, `def:EpInverse`, `main.tex:268`). -/
abbrev ProcessLattice.epInverse (Λ : ProcessLattice) : ProcessLattice :=
  ProcessLattice.mk Λ.cols Λ.rows
    (Matrix.of (fun i j => (Matrix.transpose Λ.entries i j).epInverse))

theorem ProcessLattice.toAction_epInverse (Λ : ProcessLattice) :
    Λ.epInverse.toAction = Λ.toAction.epInverse := by
  rfl

theorem ProcessLattice.epInverse_epInverse (Λ : ProcessLattice) :
    Λ.epInverse.epInverse = Λ := by
  refine ProcessLattice.ext rfl rfl ?_
  intro i j
  exact Action.epInverse_epInverse (Λ.entries i j)

/-- Left-associative **composition** $\Lambda_1 \setminus \Lambda_2 := \Lambda_2(\Lambda_1)$
of a process lattice with a process-lattice map $\mathbb{L} \to \mathbb{L}$
(Definition 2.8, `main.tex:291-293`). -/
def ProcessLattice.compose (Λ₁ : ProcessLattice) (Λ₂ : ProcessLattice → ProcessLattice) :
    ProcessLattice :=
  Λ₂ Λ₁

/-- Evaluation of composition `Λ₁.compose Λ₂`. -/
theorem ProcessLattice.compose_eq (Λ₁ : ProcessLattice)
    (Λ₂ : ProcessLattice → ProcessLattice) :
    Λ₁.compose Λ₂ = Λ₂ Λ₁ := by rfl

/-- Left-associativity of composition (`main.tex:292`). -/
theorem ProcessLattice.compose_assoc (Λ₁ : ProcessLattice)
    (Λ₂ Λ₃ : ProcessLattice → ProcessLattice) :
    (Λ₁.compose Λ₂).compose Λ₃ = Λ₃ (Λ₂ Λ₁) := by rfl

/-- Extract the payload $\hat{\rho} = \alpha$ from an episode $\rho = (\omega^*, \alpha)$
(Definition 2.11, `main.tex:308-312`), returning `none` on failure `ω`. -/
def unwrapEpisode : Episode Action → Option Action
  | .fail => none
  | .succeed α => some α

@[simp]
theorem unwrapEpisode_succeed (α : Action) : unwrapEpisode (.succeed α) = some α := by rfl

@[simp]
theorem unwrapEpisode_fail : unwrapEpisode .fail = none := by rfl

/-- Extract the payload $\hat{\bar{\rho}} = \alpha$ from a $1 \times 2$ process lattice
$\bar{\rho} = (\omega^*\;\alpha)$ (Definition 2.11, `main.tex:308-312`). -/
def unwrapPairLattice (Λ : ProcessLattice) : Option Action :=
  if h : Λ.rows = 1 ∧ Λ.cols = 2 then
    some (Λ.entries ⟨0, by omega⟩ ⟨1, by omega⟩)
  else
    none

/-- Unwrapping a lifted episode lattice `(ω*  α)` recovers `some α`. -/
theorem unwrapPairLattice_pairLattice (α : Action) :
    unwrapPairLattice (pairLattice α) = some α := by
  simp [unwrapPairLattice]

end Papers.arxiv_2412_07939

end
