module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Gruszczyński, Zhiguang Zhao, "Hybrid
   logic for strict betweenness", arXiv:2410.20837 (v1), https://arxiv.org/abs/2410.20837v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.SetNotation
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Hybrid Syntax and Polyadic Kripke Semantics

Polyadic modal similarity types, Kripke frames, hybrid languages $\mathcal{L}_\tau$,
$\mathcal{H}_\tau$, $\mathcal{H}_\tau(@)$, $\mathcal{H}_\tau(\mathsf{E})$, and
$\mathcal{H}_\tau(@, \mathsf{E})$, Tarskian semantics, validity, definability predicates, and
symbol-renaming invariance (`arXiv:2410.20837v1`, Section 3), all under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_20837

universe u v v' w w₁ w₂

section SimilarityAndFrames

/-- A modal similarity type consisting of an operator index type and an arity function. -/
structure SimilarityType : Type (u + 1) where
  /-- Index type of modal operators. -/
  Op : Type u
  /-- Arity of each modal operator. -/
  arity : Op → ℕ

/-- The binary modal similarity type $\beta$ with a single operator of arity $2$. -/
@[expose, reducible] def betaType : SimilarityType.{0} := ⟨PUnit, fun _ ↦ 2⟩
theorem betaType_def : betaType = ⟨PUnit, fun _ ↦ 2⟩ := by rfl
@[simp] theorem betaType_arity (Δ : betaType.Op) : betaType.arity Δ = 2 := by rfl

/-- The unary modal similarity type with a single operator of arity $1$. -/
@[expose, reducible] def unaryType : SimilarityType.{0} := ⟨PUnit, fun _ ↦ 1⟩
theorem unaryType_def : unaryType = ⟨PUnit, fun _ ↦ 1⟩ := by rfl
@[simp] theorem unaryType_arity (Δ : unaryType.Op) : unaryType.arity Δ = 1 := by rfl

/-- A polyadic Kripke frame of modal similarity type `τ`, with a nonempty domain of worlds. -/
structure Frame (τ : SimilarityType.{u}) : Type (max u (w + 1)) where
  /-- Carrier type of worlds of the frame. -/
  World : Type w
  [nonempty : Nonempty World]
  /-- Accessibility relation `(arity Δ + 1)`-ary for each operator `Δ`, stored as a set of
  `(world, argument-tuple)` pairs. -/
  relSet : ∀ Δ : τ.Op, Set (World × (Fin (τ.arity Δ) → World))

attribute [scoped instance] Frame.nonempty

/-- The `(arity Δ + 1)`-ary accessibility relation predicate `(w, args) ∈ F.relSet Δ`. -/
@[expose] def Frame.rel {τ : SimilarityType.{u}} (F : Frame.{u, w} τ) (Δ : τ.Op)
    (w : F.World) (args : Fin (τ.arity Δ) → F.World) : Prop :=
  (w, args) ∈ F.relSet Δ

theorem Frame.rel_def {τ : SimilarityType.{u}} (F : Frame.{u, w} τ) (Δ : τ.Op)
    (w : F.World) (args : Fin (τ.arity Δ) → F.World) :
    F.rel Δ w args = ((w, args) ∈ F.relSet Δ) := by rfl

/-- View a ternary betweenness relation `B` as a `betaType`-frame (`B (args 0) w (args 1)`). -/
@[expose, reducible] def Frame.ofBetweenness {W : Type w} [Nonempty W]
    (B : W → W → W → Prop) : Frame.{0, w} betaType where
  World := W
  relSet _ := {p | B (p.2 0) p.1 (p.2 1)}

theorem Frame.ofBetweenness_def {W : Type w} [Nonempty W] (B : W → W → W → Prop) :
    Frame.ofBetweenness B = ⟨W, fun _ ↦ {p | B (p.2 0) p.1 (p.2 1)}⟩ := by rfl
@[simp] theorem Frame.ofBetweenness_rel {W : Type w} [Nonempty W] (B : W → W → W → Prop)
    (Δ : betaType.Op) (w : W) (args : Fin 2 → W) :
    (Frame.ofBetweenness B).rel Δ w args ↔ B (args 0) w (args 1) := by rfl

/-- View a binary relation `R` as a `unaryType`-frame. -/
@[expose, reducible] def Frame.ofBinaryRel {W : Type w} [Nonempty W]
    (R : W → W → Prop) : Frame.{0, w} unaryType where
  World := W
  relSet _ := {p | R p.1 (p.2 0)}

theorem Frame.ofBinaryRel_def {W : Type w} [Nonempty W] (R : W → W → Prop) :
    Frame.ofBinaryRel R = ⟨W, fun _ ↦ {p | R p.1 (p.2 0)}⟩ := by rfl
@[simp] theorem Frame.ofBinaryRel_rel {W : Type w} [Nonempty W] (R : W → W → Prop)
    (Δ : unaryType.Op) (w : W) (args : Fin 1 → W) :
    (Frame.ofBinaryRel R).rel Δ w args ↔ R w (args 0) := by rfl

end SimilarityAndFrames

section HybridSyntax

/-- Formulas of the polyadic hybrid language $\mathcal{H}_\tau(@, \mathsf{E})$. -/
inductive PolyFormula (τ : SimilarityType.{u}) (P : Type v) (Ω : Type v') : Type (max u v v')
  | top : PolyFormula τ P Ω
  | var (p : P) : PolyFormula τ P Ω
  | nom (i : Ω) : PolyFormula τ P Ω
  | neg (φ : PolyFormula τ P Ω) : PolyFormula τ P Ω
  | and (φ ψ : PolyFormula τ P Ω) : PolyFormula τ P Ω
  | modal (Δ : τ.Op) (args : Fin (τ.arity Δ) → PolyFormula τ P Ω) : PolyFormula τ P Ω
  | at (i : Ω) (φ : PolyFormula τ P Ω) : PolyFormula τ P Ω
  | ex (φ : PolyFormula τ P Ω) : PolyFormula τ P Ω

namespace PolyFormula

instance instInhabited (τ : SimilarityType.{u}) (P : Type v) (Ω : Type v') :
    Inhabited (PolyFormula τ P Ω) := ⟨.top⟩

instance instNontrivial (τ : SimilarityType.{u}) (P : Type v) (Ω : Type v') :
    Nontrivial (PolyFormula τ P Ω) := ⟨⟨.top, .neg .top, by rintro ⟨⟩⟩⟩

variable {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}

/-- Falsum `⊥`. -/
def bot : PolyFormula τ P Ω := neg top
theorem bot_def : (bot : PolyFormula τ P Ω) = neg top := by rfl
/-- Disjunction `φ ∨ ψ`. -/
def or (φ ψ : PolyFormula τ P Ω) : PolyFormula τ P Ω := neg (and (neg φ) (neg ψ))
theorem or_def (φ ψ : PolyFormula τ P Ω) : or φ ψ = neg (and (neg φ) (neg ψ)) := by rfl
/-- Implication `φ → ψ`. -/
def imp (φ ψ : PolyFormula τ P Ω) : PolyFormula τ P Ω := neg (and φ (neg ψ))
theorem imp_def (φ ψ : PolyFormula τ P Ω) : imp φ ψ = neg (and φ (neg ψ)) := by rfl
/-- Biconditional `φ ↔ ψ`. -/
def iff (φ ψ : PolyFormula τ P Ω) : PolyFormula τ P Ω := and (imp φ ψ) (imp ψ φ)
theorem iff_def (φ ψ : PolyFormula τ P Ω) : iff φ ψ = and (imp φ ψ) (imp ψ φ) := by rfl
/-- Universal modality `∀ φ`. -/
def all (φ : PolyFormula τ P Ω) : PolyFormula τ P Ω := neg (ex (neg φ))
theorem all_def (φ : PolyFormula τ P Ω) : all φ = neg (ex (neg φ)) := by rfl
/-- Coordinate-wise necessity box $\Box_k^\Delta \varphi$. -/
def boxAt (Δ : τ.Op) (k : Fin (τ.arity Δ)) (φ : PolyFormula τ P Ω) : PolyFormula τ P Ω :=
  neg (modal Δ (fun j ↦ if j = k then neg φ else top))
theorem boxAt_def (Δ : τ.Op) (k : Fin (τ.arity Δ)) (φ : PolyFormula τ P Ω) :
    boxAt Δ k φ = neg (modal Δ (fun j ↦ if j = k then neg φ else top)) := by rfl
/-- Binary betweenness modality `B(φ, ψ)`. -/
def bmod (φ ψ : PolyFormula betaType P Ω) : PolyFormula betaType P Ω :=
  modal PUnit.unit (fun j ↦ if j = 0 then φ else ψ)
theorem bmod_def (φ ψ : PolyFormula betaType P Ω) :
    bmod φ ψ = modal PUnit.unit (fun j ↦ if j = 0 then φ else ψ) := by rfl
/-- Unary convexity modality `C φ := B(φ, φ)`. -/
def conv (φ : PolyFormula betaType P Ω) : PolyFormula betaType P Ω := bmod φ φ
theorem conv_def (φ : PolyFormula betaType P Ω) : conv φ = bmod φ φ := by rfl

/-- Purely modal fragment $\mathcal{L}_\tau$. -/
def IsModalOnly : PolyFormula τ P Ω → Prop
  | .top | .var _ => True
  | .nom _ | .at _ _ | .ex _ => False
  | .neg φ => IsModalOnly φ
  | .and φ ψ => IsModalOnly φ ∧ IsModalOnly ψ
  | .modal _ args => ∀ j, IsModalOnly (args j)

@[simp] theorem isModalOnly_top : (top : PolyFormula τ P Ω).IsModalOnly := by trivial
@[simp] theorem isModalOnly_var (p : P) : (var p : PolyFormula τ P Ω).IsModalOnly := by trivial
@[simp] theorem isModalOnly_nom (i : Ω) : ¬ (nom i : PolyFormula τ P Ω).IsModalOnly := fun h ↦ h
@[simp, grind =] theorem isModalOnly_neg {φ : PolyFormula τ P Ω} :
    φ.neg.IsModalOnly ↔ φ.IsModalOnly := by rfl
@[simp, grind =] theorem isModalOnly_and {φ ψ : PolyFormula τ P Ω} :
    (φ.and ψ).IsModalOnly ↔ φ.IsModalOnly ∧ ψ.IsModalOnly := by rfl
@[simp, grind =] theorem isModalOnly_modal {Δ : τ.Op}
    {args : Fin (τ.arity Δ) → PolyFormula τ P Ω} :
    (modal Δ args).IsModalOnly ↔ ∀ j, (args j).IsModalOnly := by rfl
@[simp] theorem isModalOnly_at (i : Ω) (φ : PolyFormula τ P Ω) :
    ¬ (PolyFormula.at i φ).IsModalOnly := fun h ↦ h
@[simp] theorem isModalOnly_ex (φ : PolyFormula τ P Ω) : ¬ φ.ex.IsModalOnly := fun h ↦ h
@[simp] theorem isModalOnly_bot : (bot : PolyFormula τ P Ω).IsModalOnly := by rw [bot_def]; simp
@[simp, grind =] theorem isModalOnly_or {φ ψ : PolyFormula τ P Ω} :
    (or φ ψ).IsModalOnly ↔ φ.IsModalOnly ∧ ψ.IsModalOnly := by rw [or_def]; simp
@[simp, grind =] theorem isModalOnly_imp {φ ψ : PolyFormula τ P Ω} :
    (imp φ ψ).IsModalOnly ↔ φ.IsModalOnly ∧ ψ.IsModalOnly := by rw [imp_def]; simp
@[simp, grind =] theorem isModalOnly_iff {φ ψ : PolyFormula τ P Ω} :
    (iff φ ψ).IsModalOnly ↔ φ.IsModalOnly ∧ ψ.IsModalOnly := by
  rw [iff_def]; simp only [isModalOnly_and, isModalOnly_imp]; tauto
@[simp, grind =] theorem isModalOnly_boxAt {Δ : τ.Op} {k : Fin (τ.arity Δ)}
    {φ : PolyFormula τ P Ω} : (boxAt Δ k φ).IsModalOnly ↔ φ.IsModalOnly := by
  rw [boxAt_def]; simp only [isModalOnly_neg, isModalOnly_modal]
  exact ⟨fun h ↦ by simpa using h k, fun h j ↦ by split_ifs <;> simp [h]⟩
@[simp] theorem isModalOnly_bmod {φ ψ : PolyFormula betaType P Ω} :
    (bmod φ ψ).IsModalOnly ↔ φ.IsModalOnly ∧ ψ.IsModalOnly := by
  rw [bmod_def]; simp [Fin.forall_fin_two]
@[simp] theorem isModalOnly_conv {φ : PolyFormula betaType P Ω} :
    (conv φ).IsModalOnly ↔ φ.IsModalOnly := by rw [conv_def]; simp

/-- Basic hybrid fragment $\mathcal{H}_\tau$. -/
def IsBasicHybrid : PolyFormula τ P Ω → Prop
  | .top | .var _ | .nom _ => True
  | .at _ _ | .ex _ => False
  | .neg φ => IsBasicHybrid φ
  | .and φ ψ => IsBasicHybrid φ ∧ IsBasicHybrid ψ
  | .modal _ args => ∀ j, IsBasicHybrid (args j)

@[simp] theorem isBasicHybrid_top : (top : PolyFormula τ P Ω).IsBasicHybrid := by trivial
@[simp] theorem isBasicHybrid_var (p : P) : (var p : PolyFormula τ P Ω).IsBasicHybrid := by trivial
@[simp] theorem isBasicHybrid_nom (i : Ω) : (nom i : PolyFormula τ P Ω).IsBasicHybrid := by trivial
@[simp, grind =] theorem isBasicHybrid_neg {φ : PolyFormula τ P Ω} :
    φ.neg.IsBasicHybrid ↔ φ.IsBasicHybrid := by rfl
@[simp, grind =] theorem isBasicHybrid_and {φ ψ : PolyFormula τ P Ω} :
    (φ.and ψ).IsBasicHybrid ↔ φ.IsBasicHybrid ∧ ψ.IsBasicHybrid := by rfl
@[simp, grind =] theorem isBasicHybrid_modal {Δ : τ.Op}
    {args : Fin (τ.arity Δ) → PolyFormula τ P Ω} :
    (modal Δ args).IsBasicHybrid ↔ ∀ j, (args j).IsBasicHybrid := by rfl
@[simp] theorem isBasicHybrid_at (i : Ω) (φ : PolyFormula τ P Ω) :
    ¬ (PolyFormula.at i φ).IsBasicHybrid := fun h ↦ h
@[simp] theorem isBasicHybrid_ex (φ : PolyFormula τ P Ω) : ¬ φ.ex.IsBasicHybrid := fun h ↦ h

theorem IsModalOnly.isBasicHybrid {φ : PolyFormula τ P Ω} (h : φ.IsModalOnly) :
    φ.IsBasicHybrid := by
  induction φ <;> simp_all

/-- Hybrid fragment $\mathcal{H}_\tau(@)$. -/
def IsHybridAt : PolyFormula τ P Ω → Prop
  | .top | .var _ | .nom _ => True
  | .ex _ => False
  | .neg φ | .at _ φ => IsHybridAt φ
  | .and φ ψ => IsHybridAt φ ∧ IsHybridAt ψ
  | .modal _ args => ∀ j, IsHybridAt (args j)

@[simp] theorem isHybridAt_top : (top : PolyFormula τ P Ω).IsHybridAt := by trivial
@[simp] theorem isHybridAt_var (p : P) : (var p : PolyFormula τ P Ω).IsHybridAt := by trivial
@[simp] theorem isHybridAt_nom (i : Ω) : (nom i : PolyFormula τ P Ω).IsHybridAt := by trivial
@[simp, grind =] theorem isHybridAt_neg {φ : PolyFormula τ P Ω} :
    φ.neg.IsHybridAt ↔ φ.IsHybridAt := by rfl
@[simp, grind =] theorem isHybridAt_and {φ ψ : PolyFormula τ P Ω} :
    (φ.and ψ).IsHybridAt ↔ φ.IsHybridAt ∧ ψ.IsHybridAt := by rfl
@[simp, grind =] theorem isHybridAt_modal {Δ : τ.Op}
    {args : Fin (τ.arity Δ) → PolyFormula τ P Ω} :
    (modal Δ args).IsHybridAt ↔ ∀ j, (args j).IsHybridAt := by rfl
@[simp, grind =] theorem isHybridAt_at {i : Ω} {φ : PolyFormula τ P Ω} :
    (PolyFormula.at i φ).IsHybridAt ↔ φ.IsHybridAt := by rfl
@[simp] theorem isHybridAt_ex (φ : PolyFormula τ P Ω) : ¬ φ.ex.IsHybridAt := fun h ↦ h
@[simp] theorem isHybridAt_bot : (bot : PolyFormula τ P Ω).IsHybridAt := by rw [bot_def]; simp
@[simp, grind =] theorem isHybridAt_or {φ ψ : PolyFormula τ P Ω} :
    (or φ ψ).IsHybridAt ↔ φ.IsHybridAt ∧ ψ.IsHybridAt := by rw [or_def]; simp
@[simp, grind =] theorem isHybridAt_imp {φ ψ : PolyFormula τ P Ω} :
    (imp φ ψ).IsHybridAt ↔ φ.IsHybridAt ∧ ψ.IsHybridAt := by rw [imp_def]; simp
@[simp, grind =] theorem isHybridAt_iff {φ ψ : PolyFormula τ P Ω} :
    (iff φ ψ).IsHybridAt ↔ φ.IsHybridAt ∧ ψ.IsHybridAt := by
  rw [iff_def]; simp only [isHybridAt_and, isHybridAt_imp]; tauto
@[simp, grind =] theorem isHybridAt_boxAt {Δ : τ.Op} {k : Fin (τ.arity Δ)}
    {φ : PolyFormula τ P Ω} : (boxAt Δ k φ).IsHybridAt ↔ φ.IsHybridAt := by
  rw [boxAt_def]; simp only [isHybridAt_neg, isHybridAt_modal]
  exact ⟨fun h ↦ by simpa using h k, fun h j ↦ by split_ifs <;> simp [h]⟩
@[simp] theorem isHybridAt_bmod {φ ψ : PolyFormula betaType P Ω} :
    (bmod φ ψ).IsHybridAt ↔ φ.IsHybridAt ∧ ψ.IsHybridAt := by
  rw [bmod_def]; simp [Fin.forall_fin_two]
@[simp] theorem isHybridAt_conv {φ : PolyFormula betaType P Ω} :
    (conv φ).IsHybridAt ↔ φ.IsHybridAt := by rw [conv_def]; simp

theorem IsBasicHybrid.isHybridAt {φ : PolyFormula τ P Ω} (h : φ.IsBasicHybrid) : φ.IsHybridAt := by
  induction φ <;> simp_all

theorem IsModalOnly.isHybridAt {φ : PolyFormula τ P Ω} (h : φ.IsModalOnly) : φ.IsHybridAt :=
  h.isBasicHybrid.isHybridAt

/-- Hybrid fragment $\mathcal{H}_\tau(\mathsf{E})$. -/
def IsHybridEx : PolyFormula τ P Ω → Prop
  | .top | .var _ | .nom _ => True
  | .at _ _ => False
  | .neg φ | .ex φ => IsHybridEx φ
  | .and φ ψ => IsHybridEx φ ∧ IsHybridEx ψ
  | .modal _ args => ∀ j, IsHybridEx (args j)

@[simp] theorem isHybridEx_top : (top : PolyFormula τ P Ω).IsHybridEx := by trivial
@[simp] theorem isHybridEx_var (p : P) : (var p : PolyFormula τ P Ω).IsHybridEx := by trivial
@[simp] theorem isHybridEx_nom (i : Ω) : (nom i : PolyFormula τ P Ω).IsHybridEx := by trivial
@[simp, grind =] theorem isHybridEx_neg {φ : PolyFormula τ P Ω} :
    φ.neg.IsHybridEx ↔ φ.IsHybridEx := by rfl
@[simp, grind =] theorem isHybridEx_and {φ ψ : PolyFormula τ P Ω} :
    (φ.and ψ).IsHybridEx ↔ φ.IsHybridEx ∧ ψ.IsHybridEx := by rfl
@[simp, grind =] theorem isHybridEx_modal {Δ : τ.Op}
    {args : Fin (τ.arity Δ) → PolyFormula τ P Ω} :
    (modal Δ args).IsHybridEx ↔ ∀ j, (args j).IsHybridEx := by rfl
@[simp] theorem isHybridEx_at (i : Ω) (φ : PolyFormula τ P Ω) :
    ¬ (PolyFormula.at i φ).IsHybridEx := fun h ↦ h
@[simp, grind =] theorem isHybridEx_ex {φ : PolyFormula τ P Ω} :
    φ.ex.IsHybridEx ↔ φ.IsHybridEx := by rfl
@[simp, grind =] theorem isHybridEx_all {φ : PolyFormula τ P Ω} :
    (all φ).IsHybridEx ↔ φ.IsHybridEx := by rw [all_def]; simp

theorem IsBasicHybrid.isHybridEx {φ : PolyFormula τ P Ω} (h : φ.IsBasicHybrid) : φ.IsHybridEx := by
  induction φ <;> simp_all

/-- Pure formulas (without propositional variables). -/
def IsPure : PolyFormula τ P Ω → Prop
  | .top | .nom _ => True
  | .var _ => False
  | .neg φ | .at _ φ | .ex φ => IsPure φ
  | .and φ ψ => IsPure φ ∧ IsPure ψ
  | .modal _ args => ∀ j, IsPure (args j)

@[simp] theorem isPure_top : (top : PolyFormula τ P Ω).IsPure := by trivial
@[simp] theorem isPure_var (p : P) : ¬ (var p : PolyFormula τ P Ω).IsPure := fun h ↦ h
@[simp] theorem isPure_nom (i : Ω) : (nom i : PolyFormula τ P Ω).IsPure := by trivial
@[simp, grind =] theorem isPure_neg {φ : PolyFormula τ P Ω} : φ.neg.IsPure ↔ φ.IsPure := by rfl
@[simp, grind =] theorem isPure_and {φ ψ : PolyFormula τ P Ω} :
    (φ.and ψ).IsPure ↔ φ.IsPure ∧ ψ.IsPure := by rfl
@[simp, grind =] theorem isPure_modal {Δ : τ.Op}
    {args : Fin (τ.arity Δ) → PolyFormula τ P Ω} :
    (modal Δ args).IsPure ↔ ∀ j, (args j).IsPure := by rfl
@[simp, grind =] theorem isPure_at {i : Ω} {φ : PolyFormula τ P Ω} :
    (PolyFormula.at i φ).IsPure ↔ φ.IsPure := by rfl
@[simp, grind =] theorem isPure_ex {φ : PolyFormula τ P Ω} : φ.ex.IsPure ↔ φ.IsPure := by rfl
@[simp] theorem isPure_bot : (bot : PolyFormula τ P Ω).IsPure := by rw [bot_def]; simp
@[simp, grind =] theorem isPure_or {φ ψ : PolyFormula τ P Ω} :
    (or φ ψ).IsPure ↔ φ.IsPure ∧ ψ.IsPure := by rw [or_def]; simp
@[simp, grind =] theorem isPure_imp {φ ψ : PolyFormula τ P Ω} :
    (imp φ ψ).IsPure ↔ φ.IsPure ∧ ψ.IsPure := by rw [imp_def]; simp
@[simp, grind =] theorem isPure_iff {φ ψ : PolyFormula τ P Ω} :
    (iff φ ψ).IsPure ↔ φ.IsPure ∧ ψ.IsPure := by
  rw [iff_def]; simp only [isPure_and, isPure_imp]; tauto
@[simp, grind =] theorem isPure_all {φ : PolyFormula τ P Ω} :
    (all φ).IsPure ↔ φ.IsPure := by rw [all_def]; simp
@[simp] theorem isPure_bmod {φ ψ : PolyFormula betaType P Ω} :
    (bmod φ ψ).IsPure ↔ φ.IsPure ∧ ψ.IsPure := by rw [bmod_def]; simp [Fin.forall_fin_two]
@[simp] theorem isPure_conv {φ : PolyFormula betaType P Ω} :
    (conv φ).IsPure ↔ φ.IsPure := by rw [conv_def]; simp

/-- Pure formulas of $\mathcal{H}_\tau(@)$. -/
def IsPureHybridAt (φ : PolyFormula τ P Ω) : Prop := φ.IsPure ∧ φ.IsHybridAt
theorem isPureHybridAt_def (φ : PolyFormula τ P Ω) :
    φ.IsPureHybridAt = (φ.IsPure ∧ φ.IsHybridAt) := by rfl
@[simp, grind =] theorem isPureHybridAt_iff (φ : PolyFormula τ P Ω) :
    φ.IsPureHybridAt ↔ φ.IsPure ∧ φ.IsHybridAt := by rfl

/-- Propositional variables occurring in a formula. -/
def vars : PolyFormula τ P Ω → Set P
  | .top | .nom _ => ∅
  | .var p => {p}
  | .neg φ | .at _ φ | .ex φ => vars φ
  | .and φ ψ => vars φ ∪ vars ψ
  | .modal _ args => ⋃ j, vars (args j)

@[simp] theorem vars_top : (top : PolyFormula τ P Ω).vars = ∅ := by rfl
@[simp] theorem vars_var (p : P) : (var p : PolyFormula τ P Ω).vars = {p} := by rfl
@[simp] theorem vars_nom (i : Ω) : (nom i : PolyFormula τ P Ω).vars = ∅ := by rfl
@[simp, grind =] theorem vars_neg (φ : PolyFormula τ P Ω) : φ.neg.vars = φ.vars := by rfl
@[simp, grind =] theorem vars_and (φ ψ : PolyFormula τ P Ω) :
    (φ.and ψ).vars = φ.vars ∪ ψ.vars := by rfl
@[simp, grind =] theorem vars_modal (Δ : τ.Op) (args : Fin (τ.arity Δ) → PolyFormula τ P Ω) :
    (modal Δ args).vars = ⋃ j, (args j).vars := by rfl
@[simp, grind =] theorem vars_at (i : Ω) (φ : PolyFormula τ P Ω) :
    (PolyFormula.at i φ).vars = φ.vars := by rfl
@[simp, grind =] theorem vars_ex (φ : PolyFormula τ P Ω) : φ.ex.vars = φ.vars := by rfl

theorem finite_vars (φ : PolyFormula τ P Ω) : φ.vars.Finite := by
  induction φ with
  | top | nom | var => simp
  | neg _ ih | «at» _ _ ih | ex _ ih => simpa using ih
  | and _ _ ih₁ ih₂ => simpa using ih₁.union ih₂
  | modal _ _ ih => simpa using Set.finite_iUnion ih

/-- Nominals occurring in a formula. -/
def noms : PolyFormula τ P Ω → Set Ω
  | .top | .var _ => ∅
  | .nom i => {i}
  | .neg φ | .ex φ => noms φ
  | .and φ ψ => noms φ ∪ noms ψ
  | .modal _ args => ⋃ j, noms (args j)
  | .at i φ => insert i (noms φ)

@[simp] theorem noms_top : (top : PolyFormula τ P Ω).noms = ∅ := by rfl
@[simp] theorem noms_var (p : P) : (var p : PolyFormula τ P Ω).noms = ∅ := by rfl
@[simp] theorem noms_nom (i : Ω) : (nom i : PolyFormula τ P Ω).noms = {i} := by rfl
@[simp, grind =] theorem noms_neg (φ : PolyFormula τ P Ω) : φ.neg.noms = φ.noms := by rfl
@[simp, grind =] theorem noms_and (φ ψ : PolyFormula τ P Ω) :
    (φ.and ψ).noms = φ.noms ∪ ψ.noms := by rfl
@[simp, grind =] theorem noms_modal (Δ : τ.Op) (args : Fin (τ.arity Δ) → PolyFormula τ P Ω) :
    (modal Δ args).noms = ⋃ j, (args j).noms := by rfl
@[simp, grind =] theorem noms_at (i : Ω) (φ : PolyFormula τ P Ω) :
    (PolyFormula.at i φ).noms = insert i φ.noms := by rfl
@[simp, grind =] theorem noms_ex (φ : PolyFormula τ P Ω) : φ.ex.noms = φ.noms := by rfl

theorem finite_noms (φ : PolyFormula τ P Ω) : φ.noms.Finite := by
  induction φ with
  | top | var | nom => simp
  | neg _ ih | ex _ ih => simpa using ih
  | and _ _ ih₁ ih₂ => simpa using ih₁.union ih₂
  | modal _ _ ih => simpa using Set.finite_iUnion ih
  | «at» i _ ih => simpa using ih.insert i

/-- Rename propositional variables and nominals along `fP` and `fΩ`. -/
def mapSymbols {P' : Type*} {Ω' : Type*} (fP : P → P') (fΩ : Ω → Ω') :
    PolyFormula τ P Ω → PolyFormula τ P' Ω'
  | .top => .top
  | .var p => .var (fP p)
  | .nom i => .nom (fΩ i)
  | .neg φ => .neg (mapSymbols fP fΩ φ)
  | .and φ ψ => .and (mapSymbols fP fΩ φ) (mapSymbols fP fΩ ψ)
  | .modal Δ args => .modal Δ (fun j ↦ mapSymbols fP fΩ (args j))
  | .at i φ => .at (fΩ i) (mapSymbols fP fΩ φ)
  | .ex φ => .ex (mapSymbols fP fΩ φ)

section MapSymbols
variable {P' : Type*} {Ω' : Type*} (fP : P → P') (fΩ : Ω → Ω')

@[simp] theorem mapSymbols_top : (top : PolyFormula τ P Ω).mapSymbols fP fΩ = top := by rfl
@[simp, grind =] theorem mapSymbols_var (p : P) :
    (var p : PolyFormula τ P Ω).mapSymbols fP fΩ = var (fP p) := by rfl
@[simp, grind =] theorem mapSymbols_nom (i : Ω) :
    (nom i : PolyFormula τ P Ω).mapSymbols fP fΩ = nom (fΩ i) := by rfl
@[simp, grind =] theorem mapSymbols_neg (φ : PolyFormula τ P Ω) :
    φ.neg.mapSymbols fP fΩ = (φ.mapSymbols fP fΩ).neg := by rfl
@[simp, grind =] theorem mapSymbols_and (φ ψ : PolyFormula τ P Ω) :
    (φ.and ψ).mapSymbols fP fΩ = (φ.mapSymbols fP fΩ).and (ψ.mapSymbols fP fΩ) := by rfl
@[simp, grind =] theorem mapSymbols_modal (Δ : τ.Op)
    (args : Fin (τ.arity Δ) → PolyFormula τ P Ω) :
    (modal Δ args).mapSymbols fP fΩ = modal Δ (fun j ↦ (args j).mapSymbols fP fΩ) := by rfl
@[simp, grind =] theorem mapSymbols_at (i : Ω) (φ : PolyFormula τ P Ω) :
    (PolyFormula.at i φ).mapSymbols fP fΩ = PolyFormula.at (fΩ i) (φ.mapSymbols fP fΩ) := by rfl
@[simp, grind =] theorem mapSymbols_ex (φ : PolyFormula τ P Ω) :
    φ.ex.mapSymbols fP fΩ = (φ.mapSymbols fP fΩ).ex := by rfl

@[simp, grind =] theorem isModalOnly_mapSymbols {φ : PolyFormula τ P Ω} :
    (φ.mapSymbols fP fΩ).IsModalOnly ↔ φ.IsModalOnly := by induction φ <;> simp [*]
@[simp, grind =] theorem isHybridAt_mapSymbols {φ : PolyFormula τ P Ω} :
    (φ.mapSymbols fP fΩ).IsHybridAt ↔ φ.IsHybridAt := by induction φ <;> simp [*]
@[simp, grind =] theorem isHybridEx_mapSymbols {φ : PolyFormula τ P Ω} :
    (φ.mapSymbols fP fΩ).IsHybridEx ↔ φ.IsHybridEx := by induction φ <;> simp [*]
@[simp, grind =] theorem isPure_mapSymbols {φ : PolyFormula τ P Ω} :
    (φ.mapSymbols fP fΩ).IsPure ↔ φ.IsPure := by induction φ <;> simp [*]

end MapSymbols
end PolyFormula
end HybridSyntax

section SemanticsAndValidity

/-- A hybrid valuation on a polyadic frame `F`. -/
@[ext] structure Valuation {τ : SimilarityType.{u}} (F : Frame.{u, w} τ)
    (P : Type v) (Ω : Type v') : Type (max v v' w) where
  /-- Truth set assigned to each propositional variable. -/
  propVal : P → Set F.World
  /-- World denoted by each nominal. -/
  nomVal : Ω → F.World

/-- Pull back a valuation along symbol-renaming maps `fP` and `fΩ`. -/
def Valuation.comap {τ : SimilarityType.{u}} {F : Frame.{u, w} τ} {P : Type v} {Ω : Type v'}
    {P' : Type*} {Ω' : Type*} (V : Valuation F P' Ω') (fP : P → P') (fΩ : Ω → Ω') :
    Valuation F P Ω where
  propVal p := V.propVal (fP p)
  nomVal i := V.nomVal (fΩ i)

@[simp, grind =] theorem Valuation.comap_propVal {τ : SimilarityType.{u}} {F : Frame.{u, w} τ}
    {P : Type v} {Ω : Type v'} {P' : Type*} {Ω' : Type*} (V : Valuation F P' Ω')
    (fP : P → P') (fΩ : Ω → Ω') (p : P) :
    (V.comap fP fΩ).propVal p = V.propVal (fP p) := by rfl
@[simp, grind =] theorem Valuation.comap_nomVal {τ : SimilarityType.{u}} {F : Frame.{u, w} τ}
    {P : Type v} {Ω : Type v'} {P' : Type*} {Ω' : Type*} (V : Valuation F P' Ω')
    (fP : P → P') (fΩ : Ω → Ω') (i : Ω) :
    (V.comap fP fΩ).nomVal i = V.nomVal (fΩ i) := by rfl

/-- Pull back a valuation on propositional variables along `f : F.World → G.World`. -/
noncomputable def Valuation.preimage {τ : SimilarityType.{u}} {F : Frame.{u, w₁} τ}
    {G : Frame.{u, w₂} τ} {P : Type v} {Ω : Type v'} (f : F.World → G.World)
    (VG : Valuation G P Ω) : Valuation F P Ω where
  propVal p := f ⁻¹' VG.propVal p
  nomVal _ := Classical.arbitrary F.World

@[simp, grind =] theorem Valuation.preimage_propVal {τ : SimilarityType.{u}}
    {F : Frame.{u, w₁} τ} {G : Frame.{u, w₂} τ} {P : Type v} {Ω : Type v'}
    (f : F.World → G.World) (VG : Valuation G P Ω) (p : P) :
    (VG.preimage f).propVal p = f ⁻¹' VG.propVal p := by rfl

/-- A hybrid Kripke model consisting of a polyadic frame and a valuation. -/
structure Model (τ : SimilarityType.{u}) (P : Type v) (Ω : Type v') :
    Type (max u v v' (w + 1)) where
  /-- Underlying polyadic Kripke frame. -/
  frame : Frame.{u, w} τ
  /-- Hybrid valuation on `frame`. -/
  val : Valuation frame P Ω

namespace PolyFormula

variable {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}

/-- Tarskian satisfaction $M, w \Vdash \varphi$. -/
def Satisfies (M : Model.{u, v, v', w} τ P Ω) (w : M.frame.World) :
    PolyFormula τ P Ω → Prop
  | .top => True
  | .var p => w ∈ M.val.propVal p
  | .nom i => w = M.val.nomVal i
  | .neg φ => ¬ Satisfies M w φ
  | .and φ ψ => Satisfies M w φ ∧ Satisfies M w ψ
  | .modal Δ args => ∃ xs : Fin (τ.arity Δ) → M.frame.World,
      M.frame.rel Δ w xs ∧ ∀ j, Satisfies M (xs j) (args j)
  | .at i φ => Satisfies M (M.val.nomVal i) φ
  | .ex φ => ∃ u : M.frame.World, Satisfies M u φ

/-- Truth set $\llbracket \varphi \rrbracket_M \subseteq W$ of a formula in a model `M`. -/
def truthSet (M : Model.{u, v, v', w} τ P Ω) (φ : PolyFormula τ P Ω) : Set M.frame.World :=
  {w : M.frame.World | Satisfies M w φ}

theorem truthSet_def (M : Model.{u, v, v', w} τ P Ω) (φ : PolyFormula τ P Ω) :
    φ.truthSet M = {w : M.frame.World | Satisfies M w φ} := by rfl
@[simp, grind =] theorem mem_truthSet_iff {M : Model.{u, v, v', w} τ P Ω}
    {w : M.frame.World} {φ : PolyFormula τ P Ω} : w ∈ φ.truthSet M ↔ Satisfies M w φ := by rfl

@[simp] theorem satisfies_top (M : Model.{u, v, v', w} τ P Ω) (w : M.frame.World) :
    Satisfies M w .top := by trivial
@[simp, grind =] theorem satisfies_var {M : Model.{u, v, v', w} τ P Ω} {w : M.frame.World}
    {p : P} : Satisfies M w (.var p) ↔ w ∈ M.val.propVal p := by rfl
@[simp, grind =] theorem satisfies_nom {M : Model.{u, v, v', w} τ P Ω} {w : M.frame.World}
    {i : Ω} : Satisfies M w (.nom i) ↔ w = M.val.nomVal i := by rfl
@[simp, grind =] theorem satisfies_neg {M : Model.{u, v, v', w} τ P Ω} {w : M.frame.World}
    {φ : PolyFormula τ P Ω} : Satisfies M w φ.neg ↔ ¬ Satisfies M w φ := by rfl
@[simp, grind =] theorem satisfies_and {M : Model.{u, v, v', w} τ P Ω} {w : M.frame.World}
    {φ ψ : PolyFormula τ P Ω} :
    Satisfies M w (φ.and ψ) ↔ Satisfies M w φ ∧ Satisfies M w ψ := by rfl
@[simp, grind =] theorem satisfies_modal {M : Model.{u, v, v', w} τ P Ω} {w : M.frame.World}
    {Δ : τ.Op} {args : Fin (τ.arity Δ) → PolyFormula τ P Ω} :
    Satisfies M w (.modal Δ args) ↔ ∃ xs : Fin (τ.arity Δ) → M.frame.World,
      M.frame.rel Δ w xs ∧ ∀ j, Satisfies M (xs j) (args j) := by rfl
@[simp, grind =] theorem satisfies_at {M : Model.{u, v, v', w} τ P Ω} {w : M.frame.World}
    {i : Ω} {φ : PolyFormula τ P Ω} :
    Satisfies M w (.at i φ) ↔ Satisfies M (M.val.nomVal i) φ := by rfl
@[simp, grind =] theorem satisfies_ex {M : Model.{u, v, v', w} τ P Ω} {w : M.frame.World}
    {φ : PolyFormula τ P Ω} :
    Satisfies M w (.ex φ) ↔ ∃ u : M.frame.World, Satisfies M u φ := by rfl
@[simp] theorem satisfies_bot (M : Model.{u, v, v', w} τ P Ω) (w : M.frame.World) :
    ¬ Satisfies M w .bot := by rw [bot_def]; simp
@[simp, grind =] theorem satisfies_or {M : Model.{u, v, v', w} τ P Ω} {w : M.frame.World}
    {φ ψ : PolyFormula τ P Ω} :
    Satisfies M w (or φ ψ) ↔ Satisfies M w φ ∨ Satisfies M w ψ := by
  rw [or_def]; simp only [satisfies_neg, satisfies_and]; tauto
@[simp, grind =] theorem satisfies_imp {M : Model.{u, v, v', w} τ P Ω} {w : M.frame.World}
    {φ ψ : PolyFormula τ P Ω} :
    Satisfies M w (imp φ ψ) ↔ (Satisfies M w φ → Satisfies M w ψ) := by
  rw [imp_def]; simp only [satisfies_neg, satisfies_and]; tauto
@[simp, grind =] theorem satisfies_iff {M : Model.{u, v, v', w} τ P Ω} {w : M.frame.World}
    {φ ψ : PolyFormula τ P Ω} :
    Satisfies M w (iff φ ψ) ↔ (Satisfies M w φ ↔ Satisfies M w ψ) := by
  rw [iff_def]; simp only [satisfies_and, satisfies_imp]; tauto
@[simp, grind =] theorem satisfies_all {M : Model.{u, v, v', w} τ P Ω} {w : M.frame.World}
    {φ : PolyFormula τ P Ω} :
    Satisfies M w (all φ) ↔ ∀ u : M.frame.World, Satisfies M u φ := by rw [all_def]; simp

@[simp, grind =] theorem satisfies_boxAt {M : Model.{u, v, v', w} τ P Ω} {w : M.frame.World}
    {Δ : τ.Op} {k : Fin (τ.arity Δ)} {φ : PolyFormula τ P Ω} :
    Satisfies M w (boxAt Δ k φ) ↔
      ∀ xs : Fin (τ.arity Δ) → M.frame.World, M.frame.rel Δ w xs → Satisfies M (xs k) φ := by
  rw [boxAt_def]; simp only [satisfies_neg, satisfies_modal, not_exists, not_and]
  refine ⟨fun h xs hrel ↦ ?_, fun h xs hrel hxs ↦ ?_⟩
  · by_contra hnot; refine h xs hrel fun j ↦ ?_
    split_ifs with hj
    · subst hj; simpa using hnot
    · exact satisfies_top M (xs j)
  · have hk := hxs k; simp only [↓reduceIte, satisfies_neg] at hk; exact hk (h xs hrel)

@[simp] theorem satisfies_bmod {M : Model.{0, v, v', w} betaType P Ω} {w : M.frame.World}
    {φ ψ : PolyFormula betaType P Ω} :
    Satisfies M w (bmod φ ψ) ↔
      ∃ x y : M.frame.World,
        M.frame.rel PUnit.unit w (fun j ↦ if j = 0 then x else y) ∧
          Satisfies M x φ ∧ Satisfies M y ψ := by
  rw [bmod_def]; simp only [satisfies_modal]
  refine ⟨fun ⟨xs, hrel, hxs⟩ ↦ ⟨xs 0, xs 1, ?_, by simpa using hxs 0, by simpa using hxs 1⟩,
    fun ⟨x, y, hrel, hx, hy⟩ ↦ ⟨fun j ↦ if j = 0 then x else y, hrel, fun j ↦ ?_⟩⟩
  · have heq : (fun j : Fin 2 ↦ if j = 0 then xs 0 else xs 1) = xs :=
      funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    rwa [heq]
  · rcases j with ⟨_ | _ | _, hj⟩
    · simpa using hx
    · simpa using hy
    · omega

@[simp] theorem satisfies_conv {M : Model.{0, v, v', w} betaType P Ω} {w : M.frame.World}
    {φ : PolyFormula betaType P Ω} :
    Satisfies M w (conv φ) ↔
      ∃ x y : M.frame.World,
        M.frame.rel PUnit.unit w (fun j ↦ if j = 0 then x else y) ∧
          Satisfies M x φ ∧ Satisfies M y φ := by rw [conv_def]; exact satisfies_bmod

theorem satisfies_bmod_ofBetweenness {W : Type w} [Nonempty W] {B : W → W → W → Prop}
    {V : Valuation (Frame.ofBetweenness B) P Ω} {w : W} {φ ψ : PolyFormula betaType P Ω} :
    Satisfies ⟨Frame.ofBetweenness B, V⟩ w (bmod φ ψ) ↔
      ∃ x y : W, B x w y ∧
        Satisfies ⟨Frame.ofBetweenness B, V⟩ x φ ∧ Satisfies ⟨Frame.ofBetweenness B, V⟩ y ψ := by
  rw [satisfies_bmod]; simp

theorem satisfies_conv_ofBetweenness {W : Type w} [Nonempty W] {B : W → W → W → Prop}
    {V : Valuation (Frame.ofBetweenness B) P Ω} {w : W} {φ : PolyFormula betaType P Ω} :
    Satisfies ⟨Frame.ofBetweenness B, V⟩ w (conv φ) ↔
      ∃ x y : W, B x w y ∧
        Satisfies ⟨Frame.ofBetweenness B, V⟩ x φ ∧ Satisfies ⟨Frame.ofBetweenness B, V⟩ y φ := by
  rw [satisfies_conv]; simp

end PolyFormula

section ValidityDefs
variable {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}

/-- Validity of `φ` throughout a model `M`. -/
def ValidInModel (M : Model.{u, v, v', w} τ P Ω) (φ : PolyFormula τ P Ω) : Prop :=
  ∀ w : M.frame.World, PolyFormula.Satisfies M w φ
theorem validInModel_def (M : Model.{u, v, v', w} τ P Ω) (φ : PolyFormula τ P Ω) :
    ValidInModel M φ = ∀ w : M.frame.World, PolyFormula.Satisfies M w φ := by rfl
@[simp, grind =] theorem validInModel_iff {M : Model.{u, v, v', w} τ P Ω}
    {φ : PolyFormula τ P Ω} :
    ValidInModel M φ ↔ ∀ w : M.frame.World, PolyFormula.Satisfies M w φ := by rfl

/-- Validity of `φ` on a frame `F`. -/
def ValidOnFrame (F : Frame.{u, w} τ) (φ : PolyFormula τ P Ω) : Prop :=
  ∀ V : Valuation F P Ω, ValidInModel ⟨F, V⟩ φ
theorem validOnFrame_def (F : Frame.{u, w} τ) (φ : PolyFormula τ P Ω) :
    ValidOnFrame F φ = ∀ V : Valuation F P Ω, ValidInModel ⟨F, V⟩ φ := by rfl
@[simp, grind =] theorem validOnFrame_iff {F : Frame.{u, w} τ} {φ : PolyFormula τ P Ω} :
    ValidOnFrame F φ ↔ ∀ (V : Valuation F P Ω) (w : F.World),
      PolyFormula.Satisfies ⟨F, V⟩ w φ := by rfl

/-- Validity of a set of formulas `Φ` on a frame `F`. -/
def ValidOnFrameSet (F : Frame.{u, w} τ) (Φ : Set (PolyFormula τ P Ω)) : Prop :=
  ∀ φ ∈ Φ, ValidOnFrame F φ
theorem validOnFrameSet_def (F : Frame.{u, w} τ) (Φ : Set (PolyFormula τ P Ω)) :
    ValidOnFrameSet F Φ = ∀ φ ∈ Φ, ValidOnFrame F φ := by rfl
@[simp, grind =] theorem validOnFrameSet_iff {F : Frame.{u, w} τ} {Φ : Set (PolyFormula τ P Ω)} :
    ValidOnFrameSet F Φ ↔ ∀ φ ∈ Φ, ValidOnFrame F φ := by rfl

/-- Validity of `φ` on a class of frames `K`. -/
def ValidOnClass (K : Set (Frame.{u, w} τ)) (φ : PolyFormula τ P Ω) : Prop :=
  ∀ F ∈ K, ValidOnFrame F φ
theorem validOnClass_def (K : Set (Frame.{u, w} τ)) (φ : PolyFormula τ P Ω) :
    ValidOnClass K φ = ∀ F ∈ K, ValidOnFrame F φ := by rfl
@[simp, grind =] theorem validOnClass_iff {K : Set (Frame.{u, w} τ)} {φ : PolyFormula τ P Ω} :
    ValidOnClass K φ ↔ ∀ F ∈ K, ValidOnFrame F φ := by rfl

/-- Modal definability ($\mathcal{L}_\tau$-definability) of a frame class `K`. -/
def IsModalDefinableOn (K : Set (Frame.{u, w} τ)) (P : Type v) (Ω : Type v') : Prop :=
  ∃ Φ : Set (PolyFormula τ P Ω), (∀ φ ∈ Φ, φ.IsModalOnly) ∧
    ∀ F : Frame.{u, w} τ, F ∈ K ↔ ValidOnFrameSet F Φ
theorem isModalDefinableOn_def (K : Set (Frame.{u, w} τ)) (P : Type v) (Ω : Type v') :
    IsModalDefinableOn K P Ω = (∃ Φ : Set (PolyFormula τ P Ω), (∀ φ ∈ Φ, φ.IsModalOnly) ∧
      ∀ F : Frame.{u, w} τ, F ∈ K ↔ ValidOnFrameSet F Φ) := by rfl
@[simp, grind =] theorem isModalDefinableOn_iff {K : Set (Frame.{u, w} τ)} {P : Type v}
    {Ω : Type v'} :
    IsModalDefinableOn K P Ω ↔ ∃ Φ : Set (PolyFormula τ P Ω), (∀ φ ∈ Φ, φ.IsModalOnly) ∧
      ∀ F : Frame.{u, w} τ, F ∈ K ↔ ValidOnFrameSet F Φ := by rfl

/-- $\mathcal{H}_\tau(@)$-definability of a frame class `K`. -/
def IsHybridAtDefinableOn (K : Set (Frame.{u, w} τ)) (P : Type v) (Ω : Type v') : Prop :=
  ∃ Φ : Set (PolyFormula τ P Ω), (∀ φ ∈ Φ, φ.IsHybridAt) ∧
    ∀ F : Frame.{u, w} τ, F ∈ K ↔ ValidOnFrameSet F Φ
theorem isHybridAtDefinableOn_def (K : Set (Frame.{u, w} τ)) (P : Type v) (Ω : Type v') :
    IsHybridAtDefinableOn K P Ω = (∃ Φ : Set (PolyFormula τ P Ω), (∀ φ ∈ Φ, φ.IsHybridAt) ∧
      ∀ F : Frame.{u, w} τ, F ∈ K ↔ ValidOnFrameSet F Φ) := by rfl
@[simp, grind =] theorem isHybridAtDefinableOn_iff {K : Set (Frame.{u, w} τ)} {P : Type v}
    {Ω : Type v'} :
    IsHybridAtDefinableOn K P Ω ↔ ∃ Φ : Set (PolyFormula τ P Ω), (∀ φ ∈ Φ, φ.IsHybridAt) ∧
      ∀ F : Frame.{u, w} τ, F ∈ K ↔ ValidOnFrameSet F Φ := by rfl

/-- Pure $\mathcal{H}_\tau(@, \mathsf{E})$-definability of a frame class `K`. -/
def IsPureHybridAtExDefinableOn (K : Set (Frame.{u, w} τ)) (P : Type v) (Ω : Type v') : Prop :=
  ∃ Φ : Set (PolyFormula τ P Ω), (∀ φ ∈ Φ, φ.IsPure) ∧
    ∀ F : Frame.{u, w} τ, F ∈ K ↔ ValidOnFrameSet F Φ
theorem isPureHybridAtExDefinableOn_def (K : Set (Frame.{u, w} τ)) (P : Type v) (Ω : Type v') :
    IsPureHybridAtExDefinableOn K P Ω = (∃ Φ : Set (PolyFormula τ P Ω), (∀ φ ∈ Φ, φ.IsPure) ∧
      ∀ F : Frame.{u, w} τ, F ∈ K ↔ ValidOnFrameSet F Φ) := by rfl
@[simp, grind =] theorem isPureHybridAtExDefinableOn_iff {K : Set (Frame.{u, w} τ)} {P : Type v}
    {Ω : Type v'} :
    IsPureHybridAtExDefinableOn K P Ω ↔ ∃ Φ : Set (PolyFormula τ P Ω), (∀ φ ∈ Φ, φ.IsPure) ∧
      ∀ F : Frame.{u, w} τ, F ∈ K ↔ ValidOnFrameSet F Φ := by rfl

/-- Relative $\mathcal{H}_\tau(@)$-definability of `K` within a class `L`. -/
def IsRelativelyHybridAtDefinableOn (K L : Set (Frame.{u, w} τ)) (P : Type v)
    (Ω : Type v') : Prop :=
  ∃ Φ : Set (PolyFormula τ P Ω), (∀ φ ∈ Φ, φ.IsHybridAt) ∧
    ∀ F ∈ L, F ∈ K ↔ ValidOnFrameSet F Φ
theorem isRelativelyHybridAtDefinableOn_def (K L : Set (Frame.{u, w} τ)) (P : Type v)
    (Ω : Type v') :
    IsRelativelyHybridAtDefinableOn K L P Ω = (∃ Φ : Set (PolyFormula τ P Ω),
      (∀ φ ∈ Φ, φ.IsHybridAt) ∧ ∀ F ∈ L, F ∈ K ↔ ValidOnFrameSet F Φ) := by rfl
@[simp, grind =] theorem isRelativelyHybridAtDefinableOn_iff {K L : Set (Frame.{u, w} τ)}
    {P : Type v} {Ω : Type v'} :
    IsRelativelyHybridAtDefinableOn K L P Ω ↔ ∃ Φ : Set (PolyFormula τ P Ω),
      (∀ φ ∈ Φ, φ.IsHybridAt) ∧ ∀ F ∈ L, F ∈ K ↔ ValidOnFrameSet F Φ := by rfl

end ValidityDefs

theorem PolyFormula.satisfies_congr_of_eqOn {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    {F : Frame.{u, w} τ} {V₁ V₂ : Valuation F P Ω} {φ : PolyFormula τ P Ω}
    (hP : ∀ p ∈ φ.vars, V₁.propVal p = V₂.propVal p)
    (hΩ : ∀ i ∈ φ.noms, V₁.nomVal i = V₂.nomVal i) (w : F.World) :
    PolyFormula.Satisfies ⟨F, V₁⟩ w φ ↔ PolyFormula.Satisfies ⟨F, V₂⟩ w φ := by
  induction φ generalizing w with
  | top => simp
  | var p => simp only [PolyFormula.satisfies_var]; rw [hP p (by simp)]
  | nom i => simp only [PolyFormula.satisfies_nom]; rw [hΩ i (by simp)]
  | neg _ ih => simp only [PolyFormula.satisfies_neg]; exact not_congr (ih hP hΩ w)
  | and _ _ ih₁ ih₂ =>
      simp only [PolyFormula.satisfies_and]
      exact and_congr (ih₁ (fun p hp ↦ hP p (by simp [hp])) (fun i hi ↦ hΩ i (by simp [hi])) w)
        (ih₂ (fun p hp ↦ hP p (by simp [hp])) (fun i hi ↦ hΩ i (by simp [hi])) w)
  | modal Δ args ih =>
      simp only [PolyFormula.satisfies_modal]
      have hP' : ∀ j p, p ∈ (args j).vars → V₁.propVal p = V₂.propVal p :=
        fun j p hp ↦ hP p (by simp only [PolyFormula.vars_modal, Set.mem_iUnion]; exact ⟨j, hp⟩)
      have hΩ' : ∀ j i, i ∈ (args j).noms → V₁.nomVal i = V₂.nomVal i :=
        fun j i hi ↦ hΩ i (by simp only [PolyFormula.noms_modal, Set.mem_iUnion]; exact ⟨j, hi⟩)
      constructor <;> rintro ⟨xs, hrel, hxs⟩ <;> exact ⟨xs, hrel, fun j ↦ by
        first | exact (ih j (hP' j) (hΩ' j) (xs j)).1 (hxs j)
              | exact (ih j (hP' j) (hΩ' j) (xs j)).2 (hxs j)⟩
  | «at» i _ ih =>
      have hi : V₁.nomVal i = V₂.nomVal i := hΩ i (by simp)
      simp only [PolyFormula.satisfies_at, hi]
      exact ih (fun p hp ↦ hP p (by simp [hp])) (fun j hj ↦ hΩ j (by simp [hj])) (V₂.nomVal i)
  | ex _ ih =>
      simp only [PolyFormula.satisfies_ex]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, (ih hP hΩ u).1 hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, (ih hP hΩ u).2 hu⟩⟩

theorem PolyFormula.satisfies_mapSymbols_comap {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    {P' : Type*} {Ω' : Type*} {F : Frame.{u, w} τ} (V' : Valuation F P' Ω')
    (fP : P → P') (fΩ : Ω → Ω') (w : F.World) (φ : PolyFormula τ P Ω) :
    PolyFormula.Satisfies ⟨F, V'.comap fP fΩ⟩ w φ ↔
      PolyFormula.Satisfies ⟨F, V'⟩ w (φ.mapSymbols fP fΩ) := by
  induction φ generalizing w with
  | top | var | nom => simp
  | neg _ ih | «at» _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | modal _ _ ih =>
      simp only [PolyFormula.mapSymbols_modal, PolyFormula.satisfies_modal]
      exact ⟨fun ⟨xs, h, hxs⟩ ↦ ⟨xs, h, fun j ↦ (ih j (xs j)).1 (hxs j)⟩,
        fun ⟨xs, h, hxs⟩ ↦ ⟨xs, h, fun j ↦ (ih j (xs j)).2 (hxs j)⟩⟩
  | ex _ ih =>
      simp only [PolyFormula.mapSymbols_ex, PolyFormula.satisfies_ex]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, (ih u).1 hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, (ih u).2 hu⟩⟩

theorem validOnFrame_mapSymbols_of_injOn {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    {P' : Type*} {Ω' : Type*} {F : Frame.{u, w} τ} {fP : P → P'} {fΩ : Ω → Ω'}
    {φ : PolyFormula τ P Ω} (hP : Set.InjOn fP φ.vars) (hΩ : Set.InjOn fΩ φ.noms) :
    ValidOnFrame F (φ.mapSymbols fP fΩ) ↔ ValidOnFrame F φ := by
  classical
  refine ⟨fun h V w ↦ ?_, fun h V' w ↦
    (PolyFormula.satisfies_mapSymbols_comap V' fP fΩ w φ).1 (h (V'.comap fP fΩ) w)⟩
  let V' : Valuation F P' Ω' :=
    ⟨fun p' ↦ if hp : ∃ p ∈ φ.vars, fP p = p' then V.propVal hp.choose else ∅,
     fun i' ↦ if hi : ∃ i ∈ φ.noms, fΩ i = i' then V.nomVal hi.choose
       else Classical.arbitrary F.World⟩
  refine (PolyFormula.satisfies_congr_of_eqOn ?_ ?_ w).1
    ((PolyFormula.satisfies_mapSymbols_comap V' fP fΩ w φ).2 (h V' w))
  · intro p hp
    have hex : ∃ q ∈ φ.vars, fP q = fP p := ⟨p, hp, rfl⟩
    simp only [V', Valuation.comap_propVal, hex, ↓reduceDIte]
    exact congrArg V.propVal (hP hex.choose_spec.1 hp hex.choose_spec.2)
  · intro i hi
    have hex : ∃ j ∈ φ.noms, fΩ j = fΩ i := ⟨i, hi, rfl⟩
    simp only [V', Valuation.comap_nomVal, hex, ↓reduceDIte]
    exact congrArg V.nomVal (hΩ hex.choose_spec.1 hi hex.choose_spec.2)

theorem validOnFrame_mapSymbols_iff {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    {P' : Type*} {Ω' : Type*} {F : Frame.{u, w} τ} {fP : P → P'} {fΩ : Ω → Ω'}
    (hfP : Function.Injective fP) (hfΩ : Function.Injective fΩ) (φ : PolyFormula τ P Ω) :
    ValidOnFrame F (φ.mapSymbols fP fΩ) ↔ ValidOnFrame F φ :=
  validOnFrame_mapSymbols_of_injOn hfP.injOn hfΩ.injOn

private theorem exists_injOn_of_finite {α β : Type*} [Infinite α] {s : Set β} (hs : s.Finite) :
    ∃ f : β → α, Set.InjOn f s := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨fun _ ↦ Classical.arbitrary α, Set.injOn_empty _⟩
  | @insert x s hx hs ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨a, ha⟩ := (Set.infinite_univ.sdiff (hs.image f)).nonempty
      refine ⟨fun y ↦ if y = x then a else f y, fun y hy z hz hyz ↦ ?_⟩
      simp only [Set.mem_insert_iff] at hy hz
      rcases hy with hyx | hys <;> rcases hz with hzx | hzs
      · exact hyx.trans hzx.symm
      · exfalso; have hne : z ≠ x := fun h ↦ hx (h ▸ hzs)
        simp only [hyx, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hyz
        exact ha.2 ⟨z, hzs, hyz.symm⟩
      · exfalso; have hne : y ≠ x := fun h ↦ hx (h ▸ hys)
        simp only [hzx, ite_eq_right_iff.mpr fun h ↦ absurd h hne, ↓reduceIte] at hyz
        exact ha.2 ⟨y, hys, hyz⟩
      · have hney : y ≠ x := fun h ↦ hx (h ▸ hys)
        have hnez : z ≠ x := fun h ↦ hx (h ▸ hzs)
        simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hney,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnez] at hyz
        exact hf hys hzs hyz

theorem exists_mapSymbols_validOnFrame_iff {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    [Infinite P] [Infinite Ω] {P' : Type*} {Ω' : Type*} (φ : PolyFormula τ P' Ω') :
    ∃ ψ : PolyFormula τ P Ω,
      (∀ (F : Frame.{u, w} τ), ValidOnFrame F ψ ↔ ValidOnFrame F φ) ∧
      (ψ.IsModalOnly ↔ φ.IsModalOnly) ∧ (ψ.IsHybridAt ↔ φ.IsHybridAt) ∧
      (ψ.IsHybridEx ↔ φ.IsHybridEx) ∧ (ψ.IsPure ↔ φ.IsPure) := by
  obtain ⟨fP, hP⟩ := exists_injOn_of_finite (α := P) φ.finite_vars
  obtain ⟨fΩ, hΩ⟩ := exists_injOn_of_finite (α := Ω) φ.finite_noms
  exact ⟨φ.mapSymbols fP fΩ, fun _ ↦ validOnFrame_mapSymbols_of_injOn hP hΩ,
    by simp, by simp, by simp, by simp⟩

end SemanticsAndValidity

end Papers.arxiv_2410_20837

end
