module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chrysafis Hartonas, "Distribution-Free
   Normal Modal Logics", arXiv:2412.15736 (v1), https://arxiv.org/abs/2412.15736v1, DOI:
   https://doi.org/10.3390/logics3020003. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15736.Algebras
public import Mathlib.Basic.SetLike.Basic

/-!
# Propositional Languages, Logics, and Algebraic Semantics

Languages, proof systems, Lindenbaum-Tarski algebras, algebraic soundness and completeness, and
the complete-lattice dual isomorphism between logic extensions and subvarieties of normal lattice
expansions from Chrysafis Hartonas, *Distribution-Free Normal Modal Logics*
(`arXiv:2412.15736v1`).

## Main definitions and results

* `Formula`, `ModalFormula`, `Formula.subst`, `Formula.substVar`, `Formula.eval`: propositional
  languages over an arbitrary similarity type `τ`, substitutions, and algebraic evaluation.
* `ValidSequentInAlg`, `ValidEqInAlg`, `NLEAlg`, `ValidSequentInNLE`, `ValidSequentInClass`:
  algebraic validity of sequents and equations in normal lattice expansions and classes thereof.
* `Derives`, `Derives.subst`: the minimal proof system for normal lattice expansions with
  repaired co-distribution axioms and admissible simultaneous substitution.
* `PrintedTable1Derives`, `printedTable1_incomplete_one_dual`,
  `printedTable1_incomplete_dual_one`: counterexamples showing incompleteness of the printed
  co-distribution axioms on `Bool × Bool`.
* `DerivesEquiv`, `derivesSetoid`, `LindenbaumAlg`, `soundness_derives`, `completeness_derives`,
  `minimal_algebraic_completeness`: Lindenbaum-Tarski algebra construction and algebraic
  completeness of the minimal logic.
* `LogicExt`, `Subvariety`, `varOfLogic`, `logicOfVar`, `definability`, `completeness`,
  `logicVarietyDualIso`: complete lattices of logic extensions and subvarieties and their dual
  isomorphism.
* `axK`, `axD`, `axTBox`, `axTDia`, `axB`, `axS4Box`, `axS4Dia`, `axS5`, `axDistrib`, `axHeyting`:
  syntactic modal and lattice axiom sets and their exact algebraic characterizations.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_15736

universe u v

/-! ### Propositional languages, substitution, and algebraic semantics -/

/-- Propositional formulas over a normal lattice expansion similarity type `τ`. -/
inductive Formula {J : Type u} (τ : SimilarityType J) : Type u
  | var (n : ℕ) : Formula τ
  | top : Formula τ
  | bot : Formula τ
  | and (φ ψ : Formula τ) : Formula τ
  | or (φ ψ : Formula τ) : Formula τ
  | op (j : J) (args : Fin (τ j).arity → Formula τ) : Formula τ

/-- Propositional modal formulas over the implicative modal similarity type `modalSimType`. -/
abbrev ModalFormula : Type := Formula modalSimType

/-- Necessity formula `□φ`. -/
def ModalFormula.box (φ : ModalFormula) : ModalFormula := Formula.op .box (fun _ => φ)

/-- Possibility formula `◇φ`. -/
def ModalFormula.dia (φ : ModalFormula) : ModalFormula := Formula.op .dia (fun _ => φ)

/-- Implication formula `φ → ψ`. -/
def ModalFormula.imp (φ ψ : ModalFormula) : ModalFormula :=
  Formula.op .imp (fun i => if i = 0 then φ else ψ)

theorem ModalFormula.box_apply (φ : ModalFormula) :
    ModalFormula.box φ = Formula.op .box (fun _ => φ) := by simp only [ModalFormula.box]
theorem ModalFormula.box_def : ModalFormula.box = fun φ => Formula.op .box (fun _ => φ) :=
  funext box_apply
theorem ModalFormula.dia_apply (φ : ModalFormula) :
    ModalFormula.dia φ = Formula.op .dia (fun _ => φ) := by simp only [ModalFormula.dia]
theorem ModalFormula.dia_def : ModalFormula.dia = fun φ => Formula.op .dia (fun _ => φ) :=
  funext dia_apply
theorem ModalFormula.imp_apply (φ ψ : ModalFormula) :
    ModalFormula.imp φ ψ = Formula.op .imp (fun i => if i = 0 then φ else ψ) := by
  simp only [ModalFormula.imp]
theorem ModalFormula.imp_def :
    ModalFormula.imp = fun φ ψ => Formula.op .imp (fun i => if i = 0 then φ else ψ) :=
  funext fun φ => funext fun ψ => imp_apply φ ψ

/-- Simultaneous substitution of formulas for propositional variables. -/
def Formula.subst {J : Type u} {τ : SimilarityType J} (σ : ℕ → Formula τ) :
    Formula τ → Formula τ
  | .var n => σ n
  | .top => .top
  | .bot => .bot
  | .and φ ψ => .and (φ.subst σ) (ψ.subst σ)
  | .or φ ψ => .or (φ.subst σ) (ψ.subst σ)
  | .op j args => .op j (fun k => (args k).subst σ)

/-- Single-variable substitution `φ[ϑ/p]`. -/
def Formula.substVar {J : Type u} {τ : SimilarityType J} :
    Formula τ → ℕ → Formula τ → Formula τ
  | .var n, p, ϑ => if n = p then ϑ else .var n
  | .top, _, _ => .top
  | .bot, _, _ => .bot
  | .and φ ψ, p, ϑ => .and (φ.substVar p ϑ) (ψ.substVar p ϑ)
  | .or φ ψ, p, ϑ => .or (φ.substVar p ϑ) (ψ.substVar p ϑ)
  | .op j args, p, ϑ => .op j (fun k => (args k).substVar p ϑ)

section SubstAPI
variable {J : Type u} {τ : SimilarityType J}

@[simp] theorem Formula.subst_var (σ : ℕ → Formula τ) (n : ℕ) :
    (Formula.var n).subst σ = σ n := by simp only [Formula.subst]
@[simp] theorem Formula.subst_top (σ : ℕ → Formula τ) :
    (Formula.top : Formula τ).subst σ = .top := by simp only [Formula.subst]
@[simp] theorem Formula.subst_bot (σ : ℕ → Formula τ) :
    (Formula.bot : Formula τ).subst σ = .bot := by simp only [Formula.subst]
@[simp] theorem Formula.subst_and (σ : ℕ → Formula τ) (φ ψ : Formula τ) :
    (Formula.and φ ψ).subst σ = .and (φ.subst σ) (ψ.subst σ) := by simp only [Formula.subst]
@[simp] theorem Formula.subst_or (σ : ℕ → Formula τ) (φ ψ : Formula τ) :
    (Formula.or φ ψ).subst σ = .or (φ.subst σ) (ψ.subst σ) := by simp only [Formula.subst]
@[simp] theorem Formula.subst_op (σ : ℕ → Formula τ) (j : J)
    (args : Fin (τ j).arity → Formula τ) :
    (Formula.op j args).subst σ = .op j (fun k => (args k).subst σ) := by
  simp only [Formula.subst]

@[simp] theorem Formula.substVar_var (n p : ℕ) (ϑ : Formula τ) :
    (Formula.var n).substVar p ϑ = if n = p then ϑ else .var n := by simp only [Formula.substVar]
@[simp] theorem Formula.substVar_top (p : ℕ) (ϑ : Formula τ) :
    (Formula.top : Formula τ).substVar p ϑ = .top := by simp only [Formula.substVar]
@[simp] theorem Formula.substVar_bot (p : ℕ) (ϑ : Formula τ) :
    (Formula.bot : Formula τ).substVar p ϑ = .bot := by simp only [Formula.substVar]
@[simp] theorem Formula.substVar_and (φ ψ : Formula τ) (p : ℕ) (ϑ : Formula τ) :
    (Formula.and φ ψ).substVar p ϑ = .and (φ.substVar p ϑ) (ψ.substVar p ϑ) := by
  simp only [Formula.substVar]
@[simp] theorem Formula.substVar_or (φ ψ : Formula τ) (p : ℕ) (ϑ : Formula τ) :
    (Formula.or φ ψ).substVar p ϑ = .or (φ.substVar p ϑ) (ψ.substVar p ϑ) := by
  simp only [Formula.substVar]
@[simp] theorem Formula.substVar_op (j : J) (args : Fin (τ j).arity → Formula τ)
    (p : ℕ) (ϑ : Formula τ) :
    (Formula.op j args).substVar p ϑ = .op j (fun k => (args k).substVar p ϑ) := by
  simp only [Formula.substVar]

theorem Formula.substVar_eq_subst (φ : Formula τ) (p : ℕ) (ϑ : Formula τ) :
    φ.substVar p ϑ = φ.subst (fun n => if n = p then ϑ else .var n) := by induction φ <;> simp [*]

@[simp] theorem Formula.subst_id (φ : Formula τ) : φ.subst Formula.var = φ := by
  induction φ <;> simp [*]

theorem Formula.subst_subst (σ₁ σ₂ : ℕ → Formula τ) (φ : Formula τ) :
    (φ.subst σ₁).subst σ₂ = φ.subst (fun n => (σ₁ n).subst σ₂) := by induction φ <;> simp [*]

@[simp] theorem ModalFormula.subst_box (σ : ℕ → ModalFormula) (φ : ModalFormula) :
    (ModalFormula.box φ).subst σ = ModalFormula.box (φ.subst σ) := by
  rw [ModalFormula.box_apply, ModalFormula.box_apply, Formula.subst_op]
@[simp] theorem ModalFormula.subst_dia (σ : ℕ → ModalFormula) (φ : ModalFormula) :
    (ModalFormula.dia φ).subst σ = ModalFormula.dia (φ.subst σ) := by
  rw [ModalFormula.dia_apply, ModalFormula.dia_apply, Formula.subst_op]
@[simp] theorem ModalFormula.subst_imp (σ : ℕ → ModalFormula) (φ ψ : ModalFormula) :
    (ModalFormula.imp φ ψ).subst σ = ModalFormula.imp (φ.subst σ) (ψ.subst σ) := by
  rw [ModalFormula.imp_apply, ModalFormula.imp_apply, Formula.subst_op]
  congr 1; ext i; split_ifs <;> rfl
@[simp] theorem ModalFormula.substVar_box (φ : ModalFormula) (p : ℕ) (ϑ : ModalFormula) :
    (ModalFormula.box φ).substVar p ϑ = ModalFormula.box (φ.substVar p ϑ) := by
  rw [ModalFormula.box_apply, ModalFormula.box_apply, Formula.substVar_op]
@[simp] theorem ModalFormula.substVar_dia (φ : ModalFormula) (p : ℕ) (ϑ : ModalFormula) :
    (ModalFormula.dia φ).substVar p ϑ = ModalFormula.dia (φ.substVar p ϑ) := by
  rw [ModalFormula.dia_apply, ModalFormula.dia_apply, Formula.substVar_op]
@[simp] theorem ModalFormula.substVar_imp (φ ψ : ModalFormula) (p : ℕ) (ϑ : ModalFormula) :
    (ModalFormula.imp φ ψ).substVar p ϑ =
      ModalFormula.imp (φ.substVar p ϑ) (ψ.substVar p ϑ) := by
  rw [ModalFormula.imp_apply, ModalFormula.imp_apply, Formula.substVar_op]
  congr 1; ext i; split_ifs <;> rfl

end SubstAPI

/-- Homomorphic evaluation of a formula in a normal lattice expansion `L` under `v`. -/
def Formula.eval {J : Type u} {τ : SimilarityType J} {L : Type v}
    [Lattice L] [BoundedOrder L] [NormalLatticeExpansion τ L] (v : ℕ → L) : Formula τ → L
  | .var n => v n
  | .top => ⊤
  | .bot => ⊥
  | .and φ ψ => φ.eval v ⊓ ψ.eval v
  | .or φ ψ => φ.eval v ⊔ ψ.eval v
  | .op j args => NormalLatticeExpansion.op (τ := τ) j (fun k => (args k).eval v)

section EvalAPI
variable {J : Type u} {τ : SimilarityType J} {L : Type v}
variable [Lattice L] [BoundedOrder L] [NormalLatticeExpansion τ L]

@[simp] theorem Formula.eval_var (v : ℕ → L) (n : ℕ) :
    (Formula.var (τ := τ) n).eval v = v n := by simp only [Formula.eval]
@[simp] theorem Formula.eval_top (v : ℕ → L) :
    (Formula.top : Formula τ).eval v = (⊤ : L) := by simp only [Formula.eval]
@[simp] theorem Formula.eval_bot (v : ℕ → L) :
    (Formula.bot : Formula τ).eval v = (⊥ : L) := by simp only [Formula.eval]
@[simp] theorem Formula.eval_and (v : ℕ → L) (φ ψ : Formula τ) :
    (Formula.and φ ψ).eval v = φ.eval v ⊓ ψ.eval v := by simp only [Formula.eval]
@[simp] theorem Formula.eval_or (v : ℕ → L) (φ ψ : Formula τ) :
    (Formula.or φ ψ).eval v = φ.eval v ⊔ ψ.eval v := by simp only [Formula.eval]
@[simp] theorem Formula.eval_op (v : ℕ → L) (j : J) (args : Fin (τ j).arity → Formula τ) :
    (Formula.op j args).eval v =
      NormalLatticeExpansion.op (τ := τ) j (fun k => (args k).eval v) := by
  simp only [Formula.eval]

theorem Formula.eval_subst (v : ℕ → L) (σ : ℕ → Formula τ) (φ : Formula τ) :
    (φ.subst σ).eval v = φ.eval (fun n => (σ n).eval v) := by
  induction φ <;> simp [*]

theorem Formula.eval_substVar (v : ℕ → L) (φ : Formula τ) (p : ℕ) (ϑ : Formula τ) :
    (φ.substVar p ϑ).eval v = φ.eval (fun n => if n = p then ϑ.eval v else v n) := by
  rw [Formula.substVar_eq_subst, Formula.eval_subst]; congr 1; ext n; split_ifs <;> simp

theorem Formula.eval_update (v : ℕ → L) {n : ℕ}
    (args : Fin n → Formula τ) (k : Fin n) (φ : Formula τ) :
    (fun i => (Function.update args k φ i).eval v) =
      Function.update (fun i => (args i).eval v) k (φ.eval v) := by
  ext i; by_cases hi : i = k
  · subst hi; simp
  · simp [Function.update, hi]

end EvalAPI

section ModalEvalAPI
variable {L : Type v} [Lattice L] [BoundedOrder L] [ImplicativeModalLattice L]

@[simp] theorem ModalFormula.eval_box (v : ℕ → L) (φ : ModalFormula) :
    @Formula.eval _ _ L _ _ (ImplicativeModalLattice.toNLE L) v (ModalFormula.box φ) =
      ImplicativeModalLattice.box
        (@Formula.eval _ _ L _ _ (ImplicativeModalLattice.toNLE L) v φ) := by
  let _ := ImplicativeModalLattice.toNLE L
  rw [ModalFormula.box_apply, Formula.eval_op, ImplicativeModalLattice.toNLE_op_box]

@[simp] theorem ModalFormula.eval_dia (v : ℕ → L) (φ : ModalFormula) :
    @Formula.eval _ _ L _ _ (ImplicativeModalLattice.toNLE L) v (ModalFormula.dia φ) =
      ImplicativeModalLattice.dia
        (@Formula.eval _ _ L _ _ (ImplicativeModalLattice.toNLE L) v φ) := by
  let _ := ImplicativeModalLattice.toNLE L
  rw [ModalFormula.dia_apply, Formula.eval_op, ImplicativeModalLattice.toNLE_op_dia]

@[simp] theorem ModalFormula.eval_imp (v : ℕ → L) (φ ψ : ModalFormula) :
    @Formula.eval _ _ L _ _ (ImplicativeModalLattice.toNLE L) v (ModalFormula.imp φ ψ) =
      ImplicativeLattice.imp
        (@Formula.eval _ _ L _ _ (ImplicativeModalLattice.toNLE L) v φ)
        (@Formula.eval _ _ L _ _ (ImplicativeModalLattice.toNLE L) v ψ) := by
  let _ := ImplicativeModalLattice.toNLE L
  rw [ModalFormula.imp_apply, Formula.eval_op, ImplicativeModalLattice.toNLE_op_imp]
  simp only [↓reduceIte]
  have hne : (1 : Fin 2) ≠ 0 := by decide
  rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]

end ModalEvalAPI

/-- Validity of a formal equation `φ ≈ ψ` in a normal lattice expansion `L`. -/
def ValidEqInAlg {J : Type u} {τ : SimilarityType J}
    (L : Type v) [Lattice L] [BoundedOrder L] [NormalLatticeExpansion τ L]
    (φ ψ : Formula τ) : Prop := ∀ v : ℕ → L, φ.eval v = ψ.eval v

@[simp] theorem validEqInAlg_iff {J : Type u} {τ : SimilarityType J}
    (L : Type v) [Lattice L] [BoundedOrder L] [NormalLatticeExpansion τ L]
    (φ ψ : Formula τ) : ValidEqInAlg L φ ψ ↔ ∀ v : ℕ → L, φ.eval v = ψ.eval v := by
  simp only [ValidEqInAlg]

/-- Validity of a sequent `φ ⊢ ψ` in a normal lattice expansion `L`. -/
def ValidSequentInAlg {J : Type u} {τ : SimilarityType J}
    (L : Type v) [Lattice L] [BoundedOrder L] [NormalLatticeExpansion τ L]
    (φ ψ : Formula τ) : Prop := ∀ v : ℕ → L, φ.eval v ≤ ψ.eval v

@[simp] theorem validSequentInAlg_iff {J : Type u} {τ : SimilarityType J}
    (L : Type v) [Lattice L] [BoundedOrder L] [NormalLatticeExpansion τ L]
    (φ ψ : Formula τ) : ValidSequentInAlg L φ ψ ↔ ∀ v : ℕ → L, φ.eval v ≤ ψ.eval v := by
  simp only [ValidSequentInAlg]

/-- Sequent validity `φ ⊢ ψ` coincides with equational validity of `φ ≈ φ ∧ ψ`. -/
theorem validSequentInAlg_iff_validEqInAlg {J : Type u} {τ : SimilarityType J}
    (L : Type v) [Lattice L] [BoundedOrder L] [NormalLatticeExpansion τ L]
    (φ ψ : Formula τ) : ValidSequentInAlg L φ ψ ↔ ValidEqInAlg L φ (.and φ ψ) := by simp

/-- A bundled normal lattice expansion of similarity type `τ` in universe `u`. -/
structure NLEAlg {J : Type u} (τ : SimilarityType J) : Type (u + 1) where
  /-- Underlying carrier set of the algebra. -/
  carrier : Type u
  /-- Lattice structure on `carrier`. -/
  instLattice : Lattice carrier
  /-- Bounded order structure on `carrier`. -/
  instBoundedOrder : BoundedOrder carrier
  /-- Normal lattice expansion structure of type `τ` on `carrier`. -/
  instNLE : NormalLatticeExpansion τ carrier

instance {J : Type u} {τ : SimilarityType J} (A : NLEAlg τ) : Lattice A.carrier := A.instLattice
instance {J : Type u} {τ : SimilarityType J} (A : NLEAlg τ) : BoundedOrder A.carrier :=
  A.instBoundedOrder
instance {J : Type u} {τ : SimilarityType J} (A : NLEAlg τ) :
    NormalLatticeExpansion τ A.carrier := A.instNLE

/-- Bundle a normal lattice expansion `L : Type u` as an `NLEAlg τ`. -/
@[expose] def NLEAlg.of {J : Type u} (τ : SimilarityType J) (L : Type u)
    [Lattice L] [BoundedOrder L] [NormalLatticeExpansion τ L] : NLEAlg τ :=
  ⟨L, inferInstance, inferInstance, inferInstance⟩

/-- Validity of a sequent `φ ⊢ ψ` in a bundled normal lattice expansion `A`. -/
def ValidSequentInNLE {J : Type u} {τ : SimilarityType J}
    (A : NLEAlg τ) (φ ψ : Formula τ) : Prop := ValidSequentInAlg A.carrier φ ψ

theorem validSequentInNLE_def {J : Type u} {τ : SimilarityType J}
    (A : NLEAlg τ) (φ ψ : Formula τ) :
    ValidSequentInNLE A φ ψ = ValidSequentInAlg A.carrier φ ψ := by simp only [ValidSequentInNLE]

@[simp] theorem validSequentInNLE_iff {J : Type u} {τ : SimilarityType J}
    (A : NLEAlg τ) (φ ψ : Formula τ) :
    ValidSequentInNLE A φ ψ ↔ ∀ v : ℕ → A.carrier, φ.eval v ≤ ψ.eval v := by
  simp only [ValidSequentInNLE, validSequentInAlg_iff]

theorem validSequentInNLE_of_iff {J : Type u} {τ : SimilarityType J} (L : Type u)
    [Lattice L] [BoundedOrder L] [NormalLatticeExpansion τ L] (φ ψ : Formula τ) :
    ValidSequentInNLE (NLEAlg.of τ L) φ ψ ↔ ValidSequentInAlg L φ ψ := by
  rw [validSequentInNLE_def]; rfl

/-- Validity of a sequent `φ ⊢ ψ` in a class `C` of normal lattice expansions. -/
def ValidSequentInClass {J : Type u} {τ : SimilarityType J}
    (C : Set (NLEAlg τ)) (φ ψ : Formula τ) : Prop := ∀ A ∈ C, ValidSequentInNLE A φ ψ

@[simp] theorem validSequentInClass_iff {J : Type u} {τ : SimilarityType J}
    (C : Set (NLEAlg τ)) (φ ψ : Formula τ) :
    ValidSequentInClass C φ ψ ↔ ∀ A ∈ C, ValidSequentInNLE A φ ψ := by
  simp only [ValidSequentInClass]

/-! ### Proof system for normal lattice expansions and simultaneous substitution -/

/-- Derivability `φ ⊢ ψ` in the minimal logic `Λ_τ` extended by a set `Γ` of extra initial
sequents, with repaired co-distribution axioms matching the algebraic semantics of normal lattice
expansions. -/
inductive Derives {J : Type u} (τ : SimilarityType J) (Γ : Set (Formula τ × Formula τ)) :
    Formula τ → Formula τ → Prop
  | ax {φ ψ} (h : (φ, ψ) ∈ Γ) : Derives τ Γ φ ψ
  | refl (φ : Formula τ) : Derives τ Γ φ φ
  | and_elim_left {φ ψ ϑ} : Derives τ Γ φ ϑ → Derives τ Γ (.and φ ψ) ϑ
  | and_elim_right {φ ψ ϑ} : Derives τ Γ ψ ϑ → Derives τ Γ (.and φ ψ) ϑ
  | and_intro {φ ψ ϑ} : Derives τ Γ φ ψ → Derives τ Γ φ ϑ → Derives τ Γ φ (.and ψ ϑ)
  | cut {φ ψ ϑ} : Derives τ Γ φ ψ → Derives τ Γ ψ ϑ → Derives τ Γ φ ϑ
  | bot_elim (φ : Formula τ) : Derives τ Γ .bot φ
  | top_intro (φ : Formula τ) : Derives τ Γ φ .top
  | or_intro_left {ϑ φ ψ} : Derives τ Γ ϑ φ → Derives τ Γ ϑ (.or φ ψ)
  | or_intro_right {ϑ φ ψ} : Derives τ Γ ϑ ψ → Derives τ Γ ϑ (.or φ ψ)
  | or_elim {φ ψ ϑ} : Derives τ Γ φ ϑ → Derives τ Γ ψ ϑ → Derives τ Γ (.or φ ψ) ϑ
  | substVar {φ ψ} (p : ℕ) (ϑ : Formula τ) :
      Derives τ Γ φ ψ → Derives τ Γ (φ.substVar p ϑ) (ψ.substVar p ϑ)
  | mono {j : J} (k : Fin (τ j).arity) (args : Fin (τ j).arity → Formula τ) {ψ ϑ : Formula τ} :
      (τ j).input k = (τ j).output → Derives τ Γ ψ ϑ →
      Derives τ Γ (.op j (Function.update args k ψ)) (.op j (Function.update args k ϑ))
  | anti {j : J} (k : Fin (τ j).arity) (args : Fin (τ j).arity → Formula τ) {ψ ϑ : Formula τ} :
      (τ j).input k ≠ (τ j).output → Derives τ Γ ψ ϑ →
      Derives τ Γ (.op j (Function.update args k ϑ)) (.op j (Function.update args k ψ))
  | dist_one {j : J} (k : Fin (τ j).arity) (args : Fin (τ j).arity → Formula τ) (ψ χ) :
      (τ j).input k = .one → (τ j).output = .one →
      Derives τ Γ (.op j (Function.update args k (.or ψ χ)))
        (.or (.op j (Function.update args k ψ)) (.op j (Function.update args k χ)))
  | dist_dual {j : J} (k : Fin (τ j).arity) (args : Fin (τ j).arity → Formula τ) (ψ χ) :
      (τ j).input k = .dual → (τ j).output = .dual →
      Derives τ Γ (.and (.op j (Function.update args k ψ)) (.op j (Function.update args k χ)))
        (.op j (Function.update args k (.and ψ χ)))
  | codist_one_dual {j : J} (k : Fin (τ j).arity) (args : Fin (τ j).arity → Formula τ) (ψ χ) :
      (τ j).input k = .one → (τ j).output = .dual →
      Derives τ Γ (.and (.op j (Function.update args k ψ)) (.op j (Function.update args k χ)))
        (.op j (Function.update args k (.or ψ χ)))
  | codist_dual_one {j : J} (k : Fin (τ j).arity) (args : Fin (τ j).arity → Formula τ) (ψ χ) :
      (τ j).input k = .dual → (τ j).output = .one →
      Derives τ Γ (.op j (Function.update args k (.and ψ χ)))
        (.or (.op j (Function.update args k ψ)) (.op j (Function.update args k χ)))
  | norm_one_one {j} (k : Fin (τ j).arity) (args) : (τ j).input k = .one → (τ j).output = .one →
      Derives τ Γ (.op j (Function.update args k .bot)) .bot
  | norm_dual_dual {j} (k : Fin (τ j).arity) (args) : (τ j).input k = .dual →
      (τ j).output = .dual → Derives τ Γ .top (.op j (Function.update args k .top))
  | norm_one_dual {j} (k : Fin (τ j).arity) (args) : (τ j).input k = .one →
      (τ j).output = .dual → Derives τ Γ .top (.op j (Function.update args k .bot))
  | norm_dual_one {j} (k : Fin (τ j).arity) (args) : (τ j).input k = .dual →
      (τ j).output = .one → Derives τ Γ (.op j (Function.update args k .top)) .bot

section DerivesHelpers
variable {J : Type u} {τ : SimilarityType J} {Γ : Set (Formula τ × Formula τ)}

theorem Derives.and_left (φ ψ : Formula τ) : Derives τ Γ (.and φ ψ) φ := .and_elim_left (.refl φ)
theorem Derives.and_right (φ ψ : Formula τ) : Derives τ Γ (.and φ ψ) ψ :=
  .and_elim_right (.refl ψ)
theorem Derives.or_left (φ ψ : Formula τ) : Derives τ Γ φ (.or φ ψ) := .or_intro_left (.refl φ)
theorem Derives.or_right (φ ψ : Formula τ) : Derives τ Γ ψ (.or φ ψ) := .or_intro_right (.refl ψ)

/-- Transitivity (idempotence) of deductive closure under `Derives`. -/
theorem Derives.trans_axioms {Γ₁ Γ₂ : Set (Formula τ × Formula τ)}
    (hΓ : ∀ s ∈ Γ₁, Derives τ Γ₂ s.1 s.2)
    {φ ψ : Formula τ} (h : Derives τ Γ₁ φ ψ) : Derives τ Γ₂ φ ψ := by
  induction h with
  | ax hmem => exact hΓ _ hmem
  | refl φ => exact .refl φ
  | and_elim_left _ ih => exact .and_elim_left ih
  | and_elim_right _ ih => exact .and_elim_right ih
  | and_intro _ _ ih₁ ih₂ => exact .and_intro ih₁ ih₂
  | cut _ _ ih₁ ih₂ => exact .cut ih₁ ih₂
  | bot_elim φ => exact .bot_elim φ
  | top_intro φ => exact .top_intro φ
  | or_intro_left _ ih => exact .or_intro_left ih
  | or_intro_right _ ih => exact .or_intro_right ih
  | or_elim _ _ ih₁ ih₂ => exact .or_elim ih₁ ih₂
  | substVar p ϑ _ ih => exact .substVar p ϑ ih
  | mono k args heq _ ih => exact .mono k args heq ih
  | anti k args hne _ ih => exact .anti k args hne ih
  | dist_one k args ψ χ h₁ h₂ => exact .dist_one k args ψ χ h₁ h₂
  | dist_dual k args ψ χ h₁ h₂ => exact .dist_dual k args ψ χ h₁ h₂
  | codist_one_dual k args ψ χ h₁ h₂ => exact .codist_one_dual k args ψ χ h₁ h₂
  | codist_dual_one k args ψ χ h₁ h₂ => exact .codist_dual_one k args ψ χ h₁ h₂
  | norm_one_one k args h₁ h₂ => exact .norm_one_one k args h₁ h₂
  | norm_dual_dual k args h₁ h₂ => exact .norm_dual_dual k args h₁ h₂
  | norm_one_dual k args h₁ h₂ => exact .norm_one_dual k args h₁ h₂
  | norm_dual_one k args h₁ h₂ => exact .norm_dual_one k args h₁ h₂

/-- Monotonicity of derivability with respect to inclusion of axiom sets. -/
theorem Derives.mono_axioms {Γ₁ Γ₂ : Set (Formula τ × Formula τ)} (hsub : Γ₁ ⊆ Γ₂)
    {φ ψ : Formula τ} (h : Derives τ Γ₁ φ ψ) : Derives τ Γ₂ φ ψ :=
  Derives.trans_axioms (fun _ hs => .ax (hsub hs)) h

private def finMax : ∀ {n : ℕ}, (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => max (f 0) (finMax (fun i => f i.succ))

private theorem le_finMax : ∀ {n : ℕ} (f : Fin n → ℕ) (k : Fin n), f k ≤ finMax f
  | 0, _, k => Fin.elim0 k
  | _ + 1, f, k =>
    Fin.cases (le_max_left _ _)
      (fun i => le_trans (le_finMax (fun j => f j.succ) i) (le_max_right _ _)) k

private def prefixMax (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => max (prefixMax f n) (f n)

private theorem le_prefixMax (f : ℕ → ℕ) {i n : ℕ} (hi : i < n) : f i ≤ prefixMax f n := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact le_trans (ih hlt) (le_max_left _ _)
    · exact le_max_right _ _

private def Formula.boundVar : Formula τ → ℕ
  | .var n => n + 1
  | .top | .bot => 0
  | .and φ ψ | .or φ ψ => max φ.boundVar ψ.boundVar
  | .op _ args => finMax (fun k => (args k).boundVar)

private theorem Formula.subst_congr_of_boundVar {σ₁ σ₂ : ℕ → Formula τ} {φ : Formula τ}
    (h : ∀ n < φ.boundVar, σ₁ n = σ₂ n) : φ.subst σ₁ = φ.subst σ₂ := by
  induction φ with
  | var n => exact h n (Nat.lt_succ_self n)
  | top | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    simp only [Formula.subst_and, Formula.subst_or]
    rw [ih₁ (fun n hn => h n (lt_of_lt_of_le hn (le_max_left _ _))),
      ih₂ (fun n hn => h n (lt_of_lt_of_le hn (le_max_right _ _)))]
  | op _ args ih =>
    simp only [Formula.subst_op]; congr 1; ext k
    exact ih k (fun n hn => h n (lt_of_lt_of_le hn (le_finMax (fun i => (args i).boundVar) k)))

private theorem Formula.substVar_eq_self_of_boundVar_le {φ : Formula τ} {p : ℕ}
    (hp : φ.boundVar ≤ p) (ϑ : Formula τ) : φ.substVar p ϑ = φ := by
  rw [Formula.substVar_eq_subst]
  calc φ.subst (fun n => if n = p then ϑ else .var n)
      = φ.subst Formula.var := Formula.subst_congr_of_boundVar fun n hn => by
          have hne : n ≠ p := Nat.ne_of_lt (lt_of_lt_of_le hn hp)
          simp [hne]
    _ = φ := Formula.subst_id φ

/-- Admissibility of simultaneous substitution in `Derives`, proved via fresh variable renaming
and iterated single-variable substitution. -/
theorem Derives.subst {φ ψ : Formula τ} (h : Derives τ Γ φ ψ) (σ : ℕ → Formula τ) :
    Derives τ Γ (φ.subst σ) (ψ.subst σ) := by
  let N := max φ.boundVar ψ.boundVar
  let M := max N (prefixMax (fun i => (σ i).boundVar) N)
  have hNM : N ≤ M := le_max_left _ _
  have hσM : ∀ i < N, (σ i).boundVar ≤ M := fun i hi =>
    le_trans (le_prefixMax (fun j => (σ j).boundVar) hi) (le_max_right _ _)
  let shiftSub : ℕ → ℕ → Formula τ := fun m n => if n < m then .var (M + n) else .var n
  have hshift : ∀ m ≤ N, Derives τ Γ (φ.subst (shiftSub m)) (ψ.subst (shiftSub m)) := by
    intro m hm
    induction m with
    | zero =>
      have h0 : shiftSub 0 = Formula.var := by ext n; simp [shiftSub]
      simpa [h0] using h
    | succ m ih =>
      have hm' : m < N := Nat.lt_of_succ_le hm
      have hstep : ∀ χ : Formula τ,
          (χ.subst (shiftSub m)).substVar m (.var (M + m)) = χ.subst (shiftSub (m + 1)) := by
        intro χ; rw [Formula.substVar_eq_subst, Formula.subst_subst]; congr 1; ext n
        by_cases hlt : n < m
        · have hne : M + n ≠ m := by omega
          have hlt' : n < m + 1 := by omega
          simp [shiftSub, hlt, hne, hlt']
        · by_cases heq : n = m
          · subst heq; simp [shiftSub]
          · have hlt' : ¬ (n < m + 1) := by omega
            simp [shiftSub, hlt, heq, hlt']
      have hd := Derives.substVar m (.var (M + m)) (ih (Nat.le_of_lt hm'))
      rwa [hstep φ, hstep ψ] at hd
  let applySub : ℕ → ℕ → Formula τ :=
    fun m n => if n < m then σ n else if n < N then .var (M + n) else .var n
  have happly : ∀ m ≤ N, Derives τ Γ (φ.subst (applySub m)) (ψ.subst (applySub m)) := by
    intro m hm
    induction m with
    | zero =>
      have h0 : applySub 0 = shiftSub N := by ext n; simp [applySub, shiftSub]
      simpa [h0] using hshift N le_rfl
    | succ m ih =>
      have hm' : m < N := Nat.lt_of_succ_le hm
      have hstep : ∀ χ : Formula τ, χ.boundVar ≤ N →
          (χ.subst (applySub m)).substVar (M + m) (σ m) = χ.subst (applySub (m + 1)) := by
        intro χ hχ; rw [Formula.substVar_eq_subst, Formula.subst_subst]
        refine Formula.subst_congr_of_boundVar fun n hn => ?_
        have hnN : n < N := lt_of_lt_of_le hn hχ
        by_cases hlt : n < m
        · have hlt' : n < m + 1 := by omega
          have hbound : (σ n).boundVar ≤ M + m :=
            le_trans (hσM n (lt_trans hlt hm')) (Nat.le_add_right M m)
          have hfix : (σ n).subst (fun k => if k = M + m then σ m else .var k) = σ n := by
            rw [← Formula.substVar_eq_subst]
            exact Formula.substVar_eq_self_of_boundVar_le hbound (σ m)
          simp [applySub, hlt, hlt', hfix]
        · by_cases heq : n = m
          · subst heq; simp [applySub, hnN]
          · have hlt' : ¬ (n < m + 1) := by omega
            simp [applySub, hlt, hnN, hlt', heq]
      have hd := Derives.substVar (M + m) (σ m) (ih (Nat.le_of_lt hm'))
      rwa [hstep φ (le_max_left _ _), hstep ψ (le_max_right _ _)] at hd
  have hfin : ∀ χ : Formula τ, χ.boundVar ≤ N → χ.subst (applySub N) = χ.subst σ :=
    fun χ hχ => Formula.subst_congr_of_boundVar fun n hn => by
      simp [applySub, lt_of_lt_of_le hn hχ]
  have hd := happly N le_rfl
  rwa [hfin φ (le_max_left _ _), hfin ψ (le_max_right _ _)] at hd

/-- Joint signed monotonicity of an `n`-ary operation symbol in `Derives`. -/
theorem Derives.op_mono_all (j : J) {args₁ args₂ : Fin (τ j).arity → Formula τ}
    (h : ∀ k : Fin (τ j).arity,
      if (τ j).input k = (τ j).output then Derives τ Γ (args₁ k) (args₂ k)
      else Derives τ Γ (args₂ k) (args₁ k)) :
    Derives τ Γ (.op j args₁) (.op j args₂) := by
  let u : ℕ → Fin (τ j).arity → Formula τ := fun m k => if k.1 < m then args₂ k else args₁ k
  have hstep : ∀ m ≤ (τ j).arity, Derives τ Γ (.op j (u 0)) (.op j (u m)) := by
    intro m hm
    induction m with
    | zero => exact .refl _
    | succ m ih =>
      have hm' : m < (τ j).arity := Nat.lt_of_succ_le hm
      let k₀ : Fin (τ j).arity := ⟨m, hm'⟩
      have hu_m : Function.update (u m) k₀ (args₁ k₀) = u m := by
        ext k; by_cases hk : k = k₀
        · subst hk; simp [u, k₀]
        · simp [Function.update, hk]
      have hu_succ : Function.update (u m) k₀ (args₂ k₀) = u (m + 1) := by
        ext k; by_cases hk : k = k₀
        · subst hk; simp [u, k₀]
        · have hne : k.1 ≠ m := fun hkm => hk (Fin.ext hkm)
          have hlt : k.1 < m + 1 ↔ k.1 < m := by omega
          simp [Function.update, hk, u, hlt]
      have hcoord : Derives τ Γ (.op j (u m)) (.op j (u (m + 1))) := by
        have hk₀ := h k₀
        by_cases heq : (τ j).input k₀ = (τ j).output
        · simp only [heq, ↓reduceIte] at hk₀
          have hd := Derives.mono (τ := τ) (Γ := Γ) k₀ (u m) heq hk₀
          rwa [hu_m, hu_succ] at hd
        · simp only [heq, ↓reduceIte] at hk₀
          have hd := Derives.anti (τ := τ) (Γ := Γ) k₀ (u m) heq hk₀
          rwa [hu_m, hu_succ] at hd
      exact .cut (ih (Nat.le_of_lt hm')) hcoord
  have h0 : u 0 = args₁ := by ext k; simp [u]
  have hn : u (τ j).arity = args₂ := by ext k; simp [u, k.isLt]
  simpa [h0, hn] using hstep (τ j).arity le_rfl

end DerivesHelpers

/-! ### Printed proof system and incompleteness counterexamples -/

/-- The verbatim printed proof system whose co-distribution axioms have reversed entailment
direction relative to normal lattice expansions. -/
inductive PrintedTable1Derives {J : Type u} (τ : SimilarityType J)
    (Γ : Set (Formula τ × Formula τ)) : Formula τ → Formula τ → Prop
  | ax {φ ψ} (h : (φ, ψ) ∈ Γ) : PrintedTable1Derives τ Γ φ ψ
  | refl (φ : Formula τ) : PrintedTable1Derives τ Γ φ φ
  | and_elim_left {φ ψ ϑ} : PrintedTable1Derives τ Γ φ ϑ → PrintedTable1Derives τ Γ (.and φ ψ) ϑ
  | and_elim_right {φ ψ ϑ} : PrintedTable1Derives τ Γ ψ ϑ → PrintedTable1Derives τ Γ (.and φ ψ) ϑ
  | and_intro {φ ψ ϑ} : PrintedTable1Derives τ Γ φ ψ → PrintedTable1Derives τ Γ φ ϑ →
      PrintedTable1Derives τ Γ φ (.and ψ ϑ)
  | cut {φ ψ ϑ} : PrintedTable1Derives τ Γ φ ψ → PrintedTable1Derives τ Γ ψ ϑ →
      PrintedTable1Derives τ Γ φ ϑ
  | bot_elim (φ : Formula τ) : PrintedTable1Derives τ Γ .bot φ
  | top_intro (φ : Formula τ) : PrintedTable1Derives τ Γ φ .top
  | or_intro_left {ϑ φ ψ} : PrintedTable1Derives τ Γ ϑ φ → PrintedTable1Derives τ Γ ϑ (.or φ ψ)
  | or_intro_right {ϑ φ ψ} : PrintedTable1Derives τ Γ ϑ ψ → PrintedTable1Derives τ Γ ϑ (.or φ ψ)
  | or_elim {φ ψ ϑ} : PrintedTable1Derives τ Γ φ ϑ → PrintedTable1Derives τ Γ ψ ϑ →
      PrintedTable1Derives τ Γ (.or φ ψ) ϑ
  | substVar {φ ψ} (p : ℕ) (ϑ : Formula τ) : PrintedTable1Derives τ Γ φ ψ →
      PrintedTable1Derives τ Γ (φ.substVar p ϑ) (ψ.substVar p ϑ)
  | mono {j : J} (k : Fin (τ j).arity) (args : Fin (τ j).arity → Formula τ) {ψ ϑ : Formula τ} :
      (τ j).input k = (τ j).output → PrintedTable1Derives τ Γ ψ ϑ →
      PrintedTable1Derives τ Γ
        (.op j (Function.update args k ψ)) (.op j (Function.update args k ϑ))
  | anti {j : J} (k : Fin (τ j).arity) (args : Fin (τ j).arity → Formula τ) {ψ ϑ : Formula τ} :
      (τ j).input k ≠ (τ j).output → PrintedTable1Derives τ Γ ψ ϑ →
      PrintedTable1Derives τ Γ
        (.op j (Function.update args k ϑ)) (.op j (Function.update args k ψ))
  | dist_one {j : J} (k : Fin (τ j).arity) (args : Fin (τ j).arity → Formula τ) (ψ χ) :
      (τ j).input k = .one → (τ j).output = .one →
      PrintedTable1Derives τ Γ (.op j (Function.update args k (.or ψ χ)))
        (.or (.op j (Function.update args k ψ)) (.op j (Function.update args k χ)))
  | dist_dual {j : J} (k : Fin (τ j).arity) (args : Fin (τ j).arity → Formula τ) (ψ χ) :
      (τ j).input k = .dual → (τ j).output = .dual →
      PrintedTable1Derives τ Γ
        (.and (.op j (Function.update args k ψ)) (.op j (Function.update args k χ)))
        (.op j (Function.update args k (.and ψ χ)))
  | codist_one_dual_printed {j : J} (k : Fin (τ j).arity) (args : Fin (τ j).arity → Formula τ)
      (ψ χ) : (τ j).input k = .one → (τ j).output = .dual →
      PrintedTable1Derives τ Γ (.op j (Function.update args k (.or ψ χ)))
        (.and (.op j (Function.update args k ψ)) (.op j (Function.update args k χ)))
  | codist_dual_one_printed {j : J} (k : Fin (τ j).arity) (args : Fin (τ j).arity → Formula τ)
      (ψ χ) : (τ j).input k = .dual → (τ j).output = .one →
      PrintedTable1Derives τ Γ
        (.or (.op j (Function.update args k ψ)) (.op j (Function.update args k χ)))
        (.op j (Function.update args k (.and ψ χ)))
  | norm_one_one {j} (k : Fin (τ j).arity) (args) : (τ j).input k = .one → (τ j).output = .one →
      PrintedTable1Derives τ Γ (.op j (Function.update args k .bot)) .bot
  | norm_dual_dual {j} (k : Fin (τ j).arity) (args) : (τ j).input k = .dual →
      (τ j).output = .dual → PrintedTable1Derives τ Γ .top (.op j (Function.update args k .top))
  | norm_one_dual {j} (k : Fin (τ j).arity) (args) : (τ j).input k = .one →
      (τ j).output = .dual → PrintedTable1Derives τ Γ .top (.op j (Function.update args k .bot))
  | norm_dual_one {j} (k : Fin (τ j).arity) (args) : (τ j).input k = .dual →
      (τ j).output = .one → PrintedTable1Derives τ Γ (.op j (Function.update args k .top)) .bot

private def evalUnary {s₁ s₂ : SortSign} {L : Type*} [Lattice L] [BoundedOrder L]
    (f : L → L) (v : ℕ → L) : Formula (fun _ : Unit => ⟨1, fun _ => s₁, s₂⟩) → L
  | .var n => v n
  | .top => ⊤
  | .bot => ⊥
  | .and φ ψ => evalUnary f v φ ⊓ evalUnary f v ψ
  | .or φ ψ => evalUnary f v φ ⊔ evalUnary f v ψ
  | .op () args => f (evalUnary f v (args 0))

private theorem evalUnary_substVar {s₁ s₂ : SortSign} {L : Type*} [Lattice L] [BoundedOrder L]
    (f : L → L) (v : ℕ → L) (φ : Formula (fun _ : Unit => ⟨1, fun _ => s₁, s₂⟩))
    (p : ℕ) (ϑ) :
    evalUnary f v (φ.substVar p ϑ) =
      evalUnary f (fun n => if n = p then evalUnary f v ϑ else v n) φ := by
  induction φ with
  | var n => simp only [Formula.substVar_var, evalUnary]; split_ifs <;> rfl
  | top | bot => simp [evalUnary]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [evalUnary, ih₁, ih₂]
  | op j args ih => cases j; simp [evalUnary, ih]

private theorem printedTable1_sound_unary_anti {s₁ s₂ : SortSign} (hne : s₁ ≠ s₂)
    {L : Type*} [Lattice L] [BoundedOrder L] (f : L → L)
    (hanti : ∀ x y : L, x ≤ y → f y ≤ f x)
    (hnorm_od : s₁ = .one → s₂ = .dual → (⊤ : L) ≤ f ⊥)
    (hnorm_do : s₁ = .dual → s₂ = .one → f ⊤ ≤ (⊥ : L))
    {φ ψ : Formula (fun _ : Unit => ⟨1, fun _ => s₁, s₂⟩)}
    (hd : PrintedTable1Derives (fun _ : Unit => ⟨1, fun _ => s₁, s₂⟩) ∅ φ ψ)
    (v : ℕ → L) : evalUnary f v φ ≤ evalUnary f v ψ := by
  have hup : ∀ (args : Fin 1 → Formula (fun _ : Unit => ⟨1, fun _ => s₁, s₂⟩)) (k : Fin 1) x,
      Function.update args k x 0 = x := fun args k x => by
    have hk : k = 0 := Subsingleton.elim k 0; subst hk; simp
  induction hd generalizing v with
  | ax hmem => exact False.elim hmem
  | refl _ => exact le_rfl
  | and_elim_left _ ih => exact le_trans inf_le_left (ih v)
  | and_elim_right _ ih => exact le_trans inf_le_right (ih v)
  | and_intro _ _ ih₁ ih₂ => exact le_inf (ih₁ v) (ih₂ v)
  | cut _ _ ih₁ ih₂ => exact le_trans (ih₁ v) (ih₂ v)
  | bot_elim _ => exact bot_le
  | top_intro _ => exact le_top
  | or_intro_left _ ih => exact le_trans (ih v) le_sup_left
  | or_intro_right _ ih => exact le_trans (ih v) le_sup_right
  | or_elim _ _ ih₁ ih₂ => exact sup_le (ih₁ v) (ih₂ v)
  | substVar p ϑ _ ih => rw [evalUnary_substVar, evalUnary_substVar]; exact ih _
  | mono _ _ heq => exact absurd heq hne
  | anti k args _ _ ih => simpa [evalUnary, hup] using hanti _ _ (ih v)
  | dist_one _ _ _ _ h₁ h₂ | dist_dual _ _ _ _ h₁ h₂
  | norm_one_one _ _ h₁ h₂ | norm_dual_dual _ _ h₁ h₂ => exact absurd (h₁.trans h₂.symm) hne
  | codist_one_dual_printed k args _ _ _ _ =>
    simp only [evalUnary, hup]; exact le_inf (hanti _ _ le_sup_left) (hanti _ _ le_sup_right)
  | codist_dual_one_printed k args _ _ _ _ =>
    simp only [evalUnary, hup]; exact sup_le (hanti _ _ inf_le_left) (hanti _ _ inf_le_right)
  | norm_one_dual k args h₁ h₂ => simpa [evalUnary, hup] using hnorm_od h₁ h₂
  | norm_dual_one k args h₁ h₂ => simpa [evalUnary, hup] using hnorm_do h₁ h₂

/-- Incompleteness of the printed proof system for a `(1; ∂)` unary operator: the co-distribution
sequent `f(p₀) ∧ f(p₁) ⊢ f(p₀ ∨ p₁)` is valid in every normal lattice expansion of that type, yet
is unprovable in `PrintedTable1Derives`, witnessed on `Bool × Bool`. -/
theorem printedTable1_incomplete_one_dual :
    (∀ (L : Type v) [Lattice L] [BoundedOrder L]
      [NormalLatticeExpansion (fun _ : Unit => ⟨1, fun _ => .one, .dual⟩) L],
      ValidSequentInAlg (τ := fun _ : Unit => ⟨1, fun _ => .one, .dual⟩) L
        (.and (.op () (fun _ => .var 0)) (.op () (fun _ => .var 1)))
        (.op () (fun _ => .or (.var 0) (.var 1)))) ∧
    ¬ PrintedTable1Derives (fun _ : Unit => ⟨1, fun _ => .one, .dual⟩) ∅
        (.and (.op () (fun _ => .var 0)) (.op () (fun _ => .var 1)))
        (.op () (fun _ => .or (.var 0) (.var 1))) := by
  let τ : SimilarityType Unit := fun _ => ⟨1, fun _ => .one, .dual⟩
  refine ⟨?_, ?_⟩
  · intro L _ _ _ v
    have hjoin := (NormalLatticeExpansion.isNormal (τ := τ) (L := L) ()).map_join
      0 (fun _ => v 0) (v 0) (v 1)
    have hu : ∀ x : L, Function.update (fun _ : Fin 1 => v 0) 0 x = fun _ => x := fun x => by
      ext i; rw [Subsingleton.elim i 0]; rfl
    simp only [τ, hu, SortSign.join_one, SortSign.join_dual] at hjoin
    simpa [Formula.eval_and, Formula.eval_op, Formula.eval_or, Formula.eval_var] using
      le_of_eq hjoin.symm
  · intro hder
    let f : Bool × Bool → Bool × Bool :=
      fun p => if p.1 && p.2 then (false, false) else (true, true)
    have hanti : ∀ x y : Bool × Bool, x ≤ y → f y ≤ f x := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha, hb⟩
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp_all [f]
    have hbad := printedTable1_sound_unary_anti (by decide) f hanti
      (fun _ _ => by decide) (fun h _ => by cases h) hder
      (fun n => if n = 0 then (true, false) else (false, true))
    simp only [evalUnary, f] at hbad; exact absurd hbad.1 (by decide)

/-- Incompleteness of the printed proof system for a `(∂; 1)` unary operator: the co-distribution
sequent `g(p₀ ∧ p₁) ⊢ g(p₀) ∨ g(p₁)` is valid in every normal lattice expansion of that type, yet
is unprovable in `PrintedTable1Derives`, witnessed on `Bool × Bool`. -/
theorem printedTable1_incomplete_dual_one :
    (∀ (L : Type v) [Lattice L] [BoundedOrder L]
      [NormalLatticeExpansion (fun _ : Unit => ⟨1, fun _ => .dual, .one⟩) L],
      ValidSequentInAlg (τ := fun _ : Unit => ⟨1, fun _ => .dual, .one⟩) L
        (.op () (fun _ => .and (.var 0) (.var 1)))
        (.or (.op () (fun _ => .var 0)) (.op () (fun _ => .var 1)))) ∧
    ¬ PrintedTable1Derives (fun _ : Unit => ⟨1, fun _ => .dual, .one⟩) ∅
        (.op () (fun _ => .and (.var 0) (.var 1)))
        (.or (.op () (fun _ => .var 0)) (.op () (fun _ => .var 1))) := by
  let τ : SimilarityType Unit := fun _ => ⟨1, fun _ => .dual, .one⟩
  refine ⟨?_, ?_⟩
  · intro L _ _ _ v
    have hjoin := (NormalLatticeExpansion.isNormal (τ := τ) (L := L) ()).map_join
      0 (fun _ => v 0) (v 0) (v 1)
    have hu : ∀ x : L, Function.update (fun _ : Fin 1 => v 0) 0 x = fun _ => x := fun x => by
      ext i; rw [Subsingleton.elim i 0]; rfl
    simp only [τ, hu, SortSign.join_one, SortSign.join_dual] at hjoin
    simpa [Formula.eval_or, Formula.eval_op, Formula.eval_and, Formula.eval_var] using
      le_of_eq hjoin
  · intro hder
    let g : Bool × Bool → Bool × Bool :=
      fun p => if p.1 || p.2 then (false, false) else (true, true)
    have hanti : ∀ x y : Bool × Bool, x ≤ y → g y ≤ g x := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha, hb⟩
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp_all [g]
    have hbad := printedTable1_sound_unary_anti (by decide) g hanti
      (fun h _ => by cases h) (fun _ _ => by decide) hder
      (fun n => if n = 0 then (true, false) else (false, true))
    simp only [evalUnary, g] at hbad; exact absurd hbad.1 (by decide)

/-! ### Lindenbaum-Tarski algebra, soundness, and algebraic completeness -/

/-- Provable interderivability `φ ≡ ψ` relative to extra axioms `Γ`. -/
@[expose] def DerivesEquiv {J : Type u} (τ : SimilarityType J)
    (Γ : Set (Formula τ × Formula τ)) (φ ψ : Formula τ) : Prop :=
  Derives τ Γ φ ψ ∧ Derives τ Γ ψ φ

@[simp] theorem derivesEquiv_iff {J : Type u} {τ : SimilarityType J}
    {Γ : Set (Formula τ × Formula τ)} {φ ψ : Formula τ} :
    DerivesEquiv τ Γ φ ψ ↔ Derives τ Γ φ ψ ∧ Derives τ Γ ψ φ := Iff.rfl

/-- Setoid of formulas modulo provable interderivability in `Λ_τ + Γ`. -/
@[expose] def derivesSetoid {J : Type u} (τ : SimilarityType J)
    (Γ : Set (Formula τ × Formula τ)) : Setoid (Formula τ) where
  r := DerivesEquiv τ Γ
  iseqv :=
    { refl := fun φ => ⟨.refl φ, .refl φ⟩
      symm := fun ⟨h₁, h₂⟩ => ⟨h₂, h₁⟩
      trans := fun ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ => ⟨.cut h₁ h₃, .cut h₄ h₂⟩ }

/-- Congruence of `n`-ary operation symbols under `DerivesEquiv`. -/
theorem DerivesEquiv.op_congr {J : Type u} {τ : SimilarityType J}
    {Γ : Set (Formula τ × Formula τ)} (j : J)
    {args₁ args₂ : Fin (τ j).arity → Formula τ}
    (h : ∀ k : Fin (τ j).arity, DerivesEquiv τ Γ (args₁ k) (args₂ k)) :
    DerivesEquiv τ Γ (.op j args₁) (.op j args₂) := by
  refine ⟨Derives.op_mono_all j fun k => ?_, Derives.op_mono_all j fun k => ?_⟩
  · split_ifs
    · exact (h k).1
    · exact (h k).2
  · split_ifs
    · exact (h k).2
    · exact (h k).1

/-- The Lindenbaum-Tarski algebra of `Λ_τ + Γ`. -/
@[expose] def LindenbaumAlg {J : Type u} (τ : SimilarityType J)
    (Γ : Set (Formula τ × Formula τ)) : Type u :=
  Quotient (derivesSetoid τ Γ)

/-- Equivalence class `[φ]` of a formula `φ` in the Lindenbaum-Tarski algebra. -/
@[expose] def LindenbaumAlg.mk {J : Type u} {τ : SimilarityType J}
    {Γ : Set (Formula τ × Formula τ)} (φ : Formula τ) : LindenbaumAlg τ Γ :=
  Quotient.mk (derivesSetoid τ Γ) φ

/-- Lifted `n`-ary operation on the Lindenbaum-Tarski algebra. -/
noncomputable def LindenbaumAlg.op {J : Type u} {τ : SimilarityType J}
    {Γ : Set (Formula τ × Formula τ)} (j : J)
    (q : Fin (τ j).arity → LindenbaumAlg τ Γ) : LindenbaumAlg τ Γ :=
  LindenbaumAlg.mk (.op j (fun k => Quotient.out (q k)))

section LindenbaumInstances
variable {J : Type u} {τ : SimilarityType J} {Γ : Set (Formula τ × Formula τ)}

theorem LindenbaumAlg.ind {p : LindenbaumAlg τ Γ → Prop}
    (h : ∀ φ : Formula τ, p (LindenbaumAlg.mk φ)) (x : LindenbaumAlg τ Γ) : p x :=
  Quotient.ind h x

theorem LindenbaumAlg.exists_rep (x : LindenbaumAlg τ Γ) :
    ∃ φ : Formula τ, LindenbaumAlg.mk φ = x :=
  Quotient.exists_rep x

@[simp] theorem LindenbaumAlg.mk_eq_mk_iff {φ ψ : Formula τ} :
    LindenbaumAlg.mk (Γ := Γ) φ = LindenbaumAlg.mk (Γ := Γ) ψ ↔ DerivesEquiv τ Γ φ ψ :=
  Quotient.eq (r := derivesSetoid τ Γ)

instance : Lattice (LindenbaumAlg τ Γ) where
  le := Quotient.lift₂ (Derives τ Γ) fun _ _ _ _ ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ =>
    propext ⟨fun h => .cut h₂ (.cut h h₃), fun h => .cut h₁ (.cut h h₄)⟩
  le_refl x := by rcases Quotient.exists_rep x with ⟨φ, rfl⟩; exact Derives.refl φ
  le_trans x y z := by
    rcases Quotient.exists_rep x with ⟨_, rfl⟩; rcases Quotient.exists_rep y with ⟨_, rfl⟩
    rcases Quotient.exists_rep z with ⟨_, rfl⟩; exact Derives.cut
  le_antisymm x y := by
    rcases Quotient.exists_rep x with ⟨_, rfl⟩; rcases Quotient.exists_rep y with ⟨_, rfl⟩
    exact fun h₁ h₂ => Quotient.sound ⟨h₁, h₂⟩
  sup := Quotient.lift₂ (fun φ ψ => LindenbaumAlg.mk (.or φ ψ))
    fun _ _ _ _ ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ => Quotient.sound
      ⟨.or_elim (.or_intro_left h₁) (.or_intro_right h₃),
        .or_elim (.or_intro_left h₂) (.or_intro_right h₄)⟩
  le_sup_left x y := by
    rcases Quotient.exists_rep x with ⟨φ, rfl⟩; rcases Quotient.exists_rep y with ⟨ψ, rfl⟩
    exact Derives.or_left φ ψ
  le_sup_right x y := by
    rcases Quotient.exists_rep x with ⟨φ, rfl⟩; rcases Quotient.exists_rep y with ⟨ψ, rfl⟩
    exact Derives.or_right φ ψ
  sup_le x y z := by
    rcases Quotient.exists_rep x with ⟨_, rfl⟩; rcases Quotient.exists_rep y with ⟨_, rfl⟩
    rcases Quotient.exists_rep z with ⟨_, rfl⟩; exact Derives.or_elim
  inf := Quotient.lift₂ (fun φ ψ => LindenbaumAlg.mk (.and φ ψ))
    fun _ _ _ _ ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ => Quotient.sound
      ⟨.and_intro (.and_elim_left h₁) (.and_elim_right h₃),
        .and_intro (.and_elim_left h₂) (.and_elim_right h₄)⟩
  inf_le_left x y := by
    rcases Quotient.exists_rep x with ⟨φ, rfl⟩; rcases Quotient.exists_rep y with ⟨ψ, rfl⟩
    exact Derives.and_left φ ψ
  inf_le_right x y := by
    rcases Quotient.exists_rep x with ⟨φ, rfl⟩; rcases Quotient.exists_rep y with ⟨ψ, rfl⟩
    exact Derives.and_right φ ψ
  le_inf x y z := by
    rcases Quotient.exists_rep x with ⟨_, rfl⟩; rcases Quotient.exists_rep y with ⟨_, rfl⟩
    rcases Quotient.exists_rep z with ⟨_, rfl⟩; exact Derives.and_intro

instance : BoundedOrder (LindenbaumAlg τ Γ) where
  top := LindenbaumAlg.mk .top
  bot := LindenbaumAlg.mk .bot
  le_top x := by rcases Quotient.exists_rep x with ⟨φ, rfl⟩; exact Derives.top_intro φ
  bot_le x := by rcases Quotient.exists_rep x with ⟨φ, rfl⟩; exact Derives.bot_elim φ

@[simp] theorem LindenbaumAlg.mk_le_mk_iff {φ ψ : Formula τ} :
    LindenbaumAlg.mk (Γ := Γ) φ ≤ LindenbaumAlg.mk (Γ := Γ) ψ ↔ Derives τ Γ φ ψ := Iff.rfl
@[simp] theorem LindenbaumAlg.mk_top :
    LindenbaumAlg.mk (τ := τ) (Γ := Γ) .top = (⊤ : LindenbaumAlg τ Γ) := rfl
@[simp] theorem LindenbaumAlg.mk_bot :
    LindenbaumAlg.mk (τ := τ) (Γ := Γ) .bot = (⊥ : LindenbaumAlg τ Γ) := rfl
@[simp] theorem LindenbaumAlg.mk_and (φ ψ : Formula τ) :
    LindenbaumAlg.mk (Γ := Γ) (.and φ ψ) = LindenbaumAlg.mk φ ⊓ LindenbaumAlg.mk ψ := rfl
@[simp] theorem LindenbaumAlg.mk_or (φ ψ : Formula τ) :
    LindenbaumAlg.mk (Γ := Γ) (.or φ ψ) = LindenbaumAlg.mk φ ⊔ LindenbaumAlg.mk ψ := rfl

private theorem lindenbaumOp_mk (j : J) (args : Fin (τ j).arity → Formula τ) :
    LindenbaumAlg.op (Γ := Γ) j (fun k => LindenbaumAlg.mk (args k)) =
      LindenbaumAlg.mk (.op j args) := by
  simp only [LindenbaumAlg.op, LindenbaumAlg.mk_eq_mk_iff]
  exact DerivesEquiv.op_congr j fun k =>
    Quotient.exact (Quotient.out_eq (LindenbaumAlg.mk (Γ := Γ) (args k)))

private theorem mk_update {n : ℕ} (args : Fin n → Formula τ) (k : Fin n) (φ : Formula τ) :
    Function.update (fun i => LindenbaumAlg.mk (Γ := Γ) (args i)) k (LindenbaumAlg.mk φ) =
      fun i => LindenbaumAlg.mk (Function.update args k φ i) := by
  ext i; by_cases hi : i = k
  · subst hi; simp
  · simp [Function.update, hi]

noncomputable instance : NormalLatticeExpansion τ (LindenbaumAlg τ Γ) where
  op := LindenbaumAlg.op
  isNormal j :=
    { map_join := fun k q a b => by
        let args : Fin (τ j).arity → Formula τ := fun i => Quotient.out (q i)
        let φ : Formula τ := Quotient.out a; let ψ : Formula τ := Quotient.out b
        have ha : a = LindenbaumAlg.mk φ := (Quotient.out_eq a).symm
        have hb : b = LindenbaumAlg.mk ψ := (Quotient.out_eq b).symm
        rw [show q = fun i => LindenbaumAlg.mk (args i) from funext fun i =>
          (Quotient.out_eq (q i)).symm, ha, hb]
        cases hin : (τ j).input k <;> cases hout : (τ j).output
        · simp only [SortSign.join_one, ← LindenbaumAlg.mk_or, mk_update, lindenbaumOp_mk,
            LindenbaumAlg.mk_eq_mk_iff, derivesEquiv_iff]
          exact ⟨.dist_one k args φ ψ hin hout,
            .or_elim (.mono k args (hin.trans hout.symm) (.or_left φ ψ))
              (.mono k args (hin.trans hout.symm) (.or_right φ ψ))⟩
        · simp only [SortSign.join_one, SortSign.join_dual, ← LindenbaumAlg.mk_or,
            ← LindenbaumAlg.mk_and, mk_update, lindenbaumOp_mk,
            LindenbaumAlg.mk_eq_mk_iff, derivesEquiv_iff]
          have hne : (τ j).input k ≠ (τ j).output := by simp [hin, hout]
          exact ⟨.and_intro (.anti k args hne (.or_left φ ψ)) (.anti k args hne (.or_right φ ψ)),
            .codist_one_dual k args φ ψ hin hout⟩
        · simp only [SortSign.join_one, SortSign.join_dual, ← LindenbaumAlg.mk_and,
            ← LindenbaumAlg.mk_or, mk_update, lindenbaumOp_mk,
            LindenbaumAlg.mk_eq_mk_iff, derivesEquiv_iff]
          have hne : (τ j).input k ≠ (τ j).output := by simp [hin, hout]
          exact ⟨.codist_dual_one k args φ ψ hin hout,
            .or_elim (.anti k args hne (.and_left φ ψ)) (.anti k args hne (.and_right φ ψ))⟩
        · simp only [SortSign.join_dual, ← LindenbaumAlg.mk_and, mk_update, lindenbaumOp_mk,
            LindenbaumAlg.mk_eq_mk_iff, derivesEquiv_iff]
          exact ⟨.and_intro (.mono k args (hin.trans hout.symm) (.and_left φ ψ))
              (.mono k args (hin.trans hout.symm) (.and_right φ ψ)),
            .dist_dual k args φ ψ hin hout⟩
      map_zero := fun k q => by
        let args : Fin (τ j).arity → Formula τ := fun i => Quotient.out (q i)
        rw [show q = fun i => LindenbaumAlg.mk (args i) from funext fun i =>
          (Quotient.out_eq (q i)).symm]
        cases hin : (τ j).input k <;> cases hout : (τ j).output
        · simp only [SortSign.zero_one, ← LindenbaumAlg.mk_bot, mk_update, lindenbaumOp_mk,
            LindenbaumAlg.mk_eq_mk_iff, derivesEquiv_iff]
          exact ⟨.norm_one_one k args hin hout, .bot_elim _⟩
        · simp only [SortSign.zero_one, SortSign.zero_dual, ← LindenbaumAlg.mk_bot,
            ← LindenbaumAlg.mk_top, mk_update, lindenbaumOp_mk,
            LindenbaumAlg.mk_eq_mk_iff, derivesEquiv_iff]
          exact ⟨.top_intro _, .norm_one_dual k args hin hout⟩
        · simp only [SortSign.zero_one, SortSign.zero_dual, ← LindenbaumAlg.mk_top,
            ← LindenbaumAlg.mk_bot, mk_update, lindenbaumOp_mk,
            LindenbaumAlg.mk_eq_mk_iff, derivesEquiv_iff]
          exact ⟨.norm_dual_one k args hin hout, .bot_elim _⟩
        · simp only [SortSign.zero_dual, ← LindenbaumAlg.mk_top, mk_update, lindenbaumOp_mk,
            LindenbaumAlg.mk_eq_mk_iff, derivesEquiv_iff]
          exact ⟨.top_intro _, .norm_dual_dual k args hin hout⟩ }

@[simp] theorem LindenbaumAlg.mk_op (j : J) (args : Fin (τ j).arity → Formula τ) :
    LindenbaumAlg.mk (Γ := Γ) (.op j args) =
      NormalLatticeExpansion.op (τ := τ) j (fun k => LindenbaumAlg.mk (args k)) :=
  (lindenbaumOp_mk j args).symm

end LindenbaumInstances

/-- Canonical valuation sending each variable `pₙ` to its equivalence class `[pₙ]` in the
Lindenbaum-Tarski algebra. -/
def lindenbaumVal {J : Type u} (τ : SimilarityType J) (Γ : Set (Formula τ × Formula τ))
    (n : ℕ) : LindenbaumAlg τ Γ :=
  LindenbaumAlg.mk (.var n)

@[simp] theorem lindenbaumVal_apply {J : Type u} (τ : SimilarityType J)
    (Γ : Set (Formula τ × Formula τ)) (n : ℕ) :
    lindenbaumVal τ Γ n = LindenbaumAlg.mk (.var n) := by simp only [lindenbaumVal]

theorem lindenbaumVal_def {J : Type u} (τ : SimilarityType J)
    (Γ : Set (Formula τ × Formula τ)) :
    lindenbaumVal τ Γ = fun n => LindenbaumAlg.mk (.var n) := funext (lindenbaumVal_apply τ Γ)

/-- Evaluating a formula under the canonical Lindenbaum valuation yields its equivalence class. -/
@[simp] theorem eval_lindenbaumVal {J : Type u} (τ : SimilarityType J)
    (Γ : Set (Formula τ × Formula τ)) (φ : Formula τ) :
    φ.eval (lindenbaumVal τ Γ) = LindenbaumAlg.mk φ := by
  induction φ <;> simp [*]

/-- The Lindenbaum-Tarski algebra of `Λ_τ + Γ` validates every axiom in `Γ`. -/
theorem lindenbaumAlg_valid_axiom {J : Type u} {τ : SimilarityType J}
    {Γ : Set (Formula τ × Formula τ)} {φ ψ : Formula τ} (h : (φ, ψ) ∈ Γ) :
    ValidSequentInAlg (LindenbaumAlg τ Γ) φ ψ := by
  intro v
  let σ : ℕ → Formula τ := fun n => Quotient.out (v n)
  have hv : v = fun n => (σ n).eval (lindenbaumVal τ Γ) := by
    ext n; rw [eval_lindenbaumVal]; exact (Quotient.out_eq (v n)).symm
  rw [hv, ← Formula.eval_subst, ← Formula.eval_subst, eval_lindenbaumVal, eval_lindenbaumVal,
    LindenbaumAlg.mk_le_mk_iff]
  exact Derives.subst (.ax h) σ

/-- Soundness of `Derives` in any normal lattice expansion validating the extra axioms `Γ`. -/
theorem soundness_derives {J : Type u} {τ : SimilarityType J}
    {Γ : Set (Formula τ × Formula τ)} {L : Type v}
    [Lattice L] [BoundedOrder L] [NormalLatticeExpansion τ L]
    (hΓ : ∀ s ∈ Γ, ValidSequentInAlg L s.1 s.2)
    {φ ψ : Formula τ} (h : Derives τ Γ φ ψ) :
    ValidSequentInAlg L φ ψ := by
  induction h with
  | ax hmem => exact hΓ _ hmem
  | refl _ => intro _; exact le_rfl
  | and_elim_left _ ih => intro v; exact le_trans inf_le_left (ih v)
  | and_elim_right _ ih => intro v; exact le_trans inf_le_right (ih v)
  | and_intro _ _ ih₁ ih₂ => intro v; exact le_inf (ih₁ v) (ih₂ v)
  | cut _ _ ih₁ ih₂ => intro v; exact le_trans (ih₁ v) (ih₂ v)
  | bot_elim _ => intro _; exact bot_le
  | top_intro _ => intro _; exact le_top
  | or_intro_left _ ih => intro v; exact le_trans (ih v) le_sup_left
  | or_intro_right _ ih => intro v; exact le_trans (ih v) le_sup_right
  | or_elim _ _ ih₁ ih₂ => intro v; exact sup_le (ih₁ v) (ih₂ v)
  | substVar p ϑ _ ih => intro v; rw [Formula.eval_substVar, Formula.eval_substVar]; exact ih _
  | @mono j k args ψ ϑ heq _ ih =>
    intro v; simp only [Formula.eval_op, Formula.eval_update]
    have hnorm := NormalLatticeExpansion.isNormal (τ := τ) (L := L) j
    cases hout : (τ j).output
    · have hm := hnorm.mono_coord k (fun i => (args i).eval v) (a := ψ.eval v) (b := ϑ.eval v)
      rw [heq.trans hout, hout] at hm; exact hm (ih v)
    · have hm := hnorm.mono_coord k (fun i => (args i).eval v) (a := ϑ.eval v) (b := ψ.eval v)
      rw [heq.trans hout, hout] at hm; exact hm (ih v)
  | @anti j k args ψ ϑ hne _ ih =>
    intro v; simp only [Formula.eval_op, Formula.eval_update]
    have hnorm := NormalLatticeExpansion.isNormal (τ := τ) (L := L) j
    cases hin : (τ j).input k <;> cases hout : (τ j).output
    · exact absurd (hin.trans hout.symm) hne
    · have hm := hnorm.mono_coord k (fun i => (args i).eval v) (a := ψ.eval v) (b := ϑ.eval v)
      rw [hin, hout] at hm; exact hm (ih v)
    · have hm := hnorm.mono_coord k (fun i => (args i).eval v) (a := ϑ.eval v) (b := ψ.eval v)
      rw [hin, hout] at hm; exact hm (ih v)
    · exact absurd (hin.trans hout.symm) hne
  | @dist_one j k args ψ χ hin hout | @codist_dual_one j k args ψ χ hin hout =>
    intro v; have h := (NormalLatticeExpansion.isNormal (τ := τ) (L := L) j).map_join
      k (fun i => (args i).eval v) (ψ.eval v) (χ.eval v)
    rw [hin, hout] at h; simpa [Formula.eval_update] using le_of_eq h
  | @dist_dual j k args ψ χ hin hout | @codist_one_dual j k args ψ χ hin hout =>
    intro v; have h := (NormalLatticeExpansion.isNormal (τ := τ) (L := L) j).map_join
      k (fun i => (args i).eval v) (ψ.eval v) (χ.eval v)
    rw [hin, hout] at h; simpa [Formula.eval_update] using le_of_eq h.symm
  | @norm_one_one j k args hin hout | @norm_dual_one j k args hin hout =>
    intro v; have h := (NormalLatticeExpansion.isNormal (τ := τ) (L := L) j).map_zero
      k (fun i => (args i).eval v)
    rw [hin, hout] at h; simpa [Formula.eval_update] using le_of_eq h
  | @norm_dual_dual j k args hin hout | @norm_one_dual j k args hin hout =>
    intro v; have h := (NormalLatticeExpansion.isNormal (τ := τ) (L := L) j).map_zero
      k (fun i => (args i).eval v)
    rw [hin, hout] at h; simpa [Formula.eval_update] using le_of_eq h.symm

/-- Algebraic completeness of `Λ_τ + Γ`: any sequent valid in all normal lattice expansions
validating `Γ` is derivable from `Γ`. -/
theorem completeness_derives {J : Type u} {τ : SimilarityType J}
    {Γ : Set (Formula τ × Formula τ)} {φ ψ : Formula τ}
    (h : ∀ A : NLEAlg τ, (∀ s ∈ Γ, ValidSequentInNLE A s.1 s.2) → ValidSequentInNLE A φ ψ) :
    Derives τ Γ φ ψ := by
  have hL : ValidSequentInAlg (LindenbaumAlg τ Γ) φ ψ :=
    (validSequentInNLE_of_iff _ _ _).mp <| h (NLEAlg.of τ (LindenbaumAlg τ Γ))
      (fun _ hs => (validSequentInNLE_of_iff _ _ _).mpr (lindenbaumAlg_valid_axiom hs))
  have hv := validSequentInAlg_iff _ _ _ |>.mp hL (lindenbaumVal τ Γ)
  rwa [eval_lindenbaumVal, eval_lindenbaumVal, LindenbaumAlg.mk_le_mk_iff] at hv

/-- Universe-polymorphic soundness of the minimal logic `Λ_τ`. -/
theorem minimal_soundness {J : Type u} {τ : SimilarityType J} {φ ψ : Formula τ}
    (h : Derives τ ∅ φ ψ) {L : Type v}
    [Lattice L] [BoundedOrder L] [NormalLatticeExpansion τ L] :
    ValidSequentInAlg L φ ψ :=
  soundness_derives (fun _ hs => False.elim hs) h

/-- Soundness and completeness of the minimal logic `Λ_τ` in the variety of normal lattice
expansions of similarity type `τ`. -/
theorem minimal_algebraic_completeness {J : Type u} {τ : SimilarityType J} (φ ψ : Formula τ) :
    Derives τ ∅ φ ψ ↔ ∀ A : NLEAlg τ, ValidSequentInNLE A φ ψ :=
  ⟨fun h _ => minimal_soundness h, fun h => completeness_derives fun A _ => h A⟩

/-! ### Logic extensions, subvarieties, definability, completeness, and duality -/

/-- A set of sequents is a logic extension of `Λ_τ` if it is closed under `Derives`. -/
def IsLogicExt {J : Type u} (τ : SimilarityType J) (S : Set (Formula τ × Formula τ)) : Prop :=
  ∀ φ ψ, Derives τ S φ ψ → (φ, ψ) ∈ S

@[simp] theorem isLogicExt_iff {J : Type u} {τ : SimilarityType J}
    {S : Set (Formula τ × Formula τ)} :
    IsLogicExt τ S ↔ ∀ φ ψ, Derives τ S φ ψ → (φ, ψ) ∈ S := by simp only [IsLogicExt]

/-- An axiomatic extension of the minimal logic `Λ_τ`. -/
structure LogicExt {J : Type u} (τ : SimilarityType J) where
  /-- Set of provable sequents of the logic. -/
  carrier : Set (Formula τ × Formula τ)
  /-- Closure under derivability in `Λ_τ`. -/
  closed : IsLogicExt τ carrier

instance {J : Type u} {τ : SimilarityType J} :
    SetLike (LogicExt τ) (Formula τ × Formula τ) where
  coe Λ := Λ.carrier
  coe_injective Λ₁ Λ₂ h := by cases Λ₁; cases Λ₂; congr

instance {J : Type u} {τ : SimilarityType J} : PartialOrder (LogicExt τ) :=
  .ofSetLike (LogicExt τ)

@[ext] theorem LogicExt.ext {J : Type u} {τ : SimilarityType J} {Λ₁ Λ₂ : LogicExt τ}
    (h : ∀ s, s ∈ Λ₁ ↔ s ∈ Λ₂) : Λ₁ = Λ₂ := SetLike.ext h

@[simp] theorem LogicExt.mem_carrier {J : Type u} {τ : SimilarityType J}
    {Λ : LogicExt τ} {s : Formula τ × Formula τ} : s ∈ Λ.carrier ↔ s ∈ Λ := Iff.rfl

/-- The logic extension `Λ_τ + Γ` generated by a set of extra axioms `Γ`. -/
def logicExtOf {J : Type u} (τ : SimilarityType J) (Γ : Set (Formula τ × Formula τ)) :
    LogicExt τ where
  carrier := {s | Derives τ Γ s.1 s.2}
  closed := isLogicExt_iff.mpr fun _ _ h => Derives.trans_axioms (fun _ hs => hs) h

@[simp] theorem mem_logicExtOf_iff {J : Type u} {τ : SimilarityType J}
    {Γ : Set (Formula τ × Formula τ)} {s : Formula τ × Formula τ} :
    s ∈ logicExtOf τ Γ ↔ Derives τ Γ s.1 s.2 := by
  simp only [logicExtOf, ← LogicExt.mem_carrier]; rfl

instance {J : Type u} {τ : SimilarityType J} : InfSet (LogicExt τ) where
  sInf 𝒮 :=
    { carrier := {s | ∀ Λ ∈ 𝒮, s ∈ Λ}
      closed := isLogicExt_iff.mpr fun _ _ h Λ hΛ => isLogicExt_iff.mp Λ.closed _ _ <|
        Derives.mono_axioms (Γ₁ := {s | ∀ Λ' ∈ 𝒮, s ∈ Λ'}) (fun _ hs => hs Λ hΛ) h }

@[simp] theorem LogicExt.mem_sInf_iff {J : Type u} {τ : SimilarityType J}
    {𝒮 : Set (LogicExt τ)} {s : Formula τ × Formula τ} :
    s ∈ sInf 𝒮 ↔ ∀ Λ ∈ 𝒮, s ∈ Λ := by change s ∈ {s | ∀ Λ ∈ 𝒮, s ∈ Λ} ↔ _; rfl

instance {J : Type u} {τ : SimilarityType J} : CompleteLattice (LogicExt τ) :=
  completeLatticeOfInf (LogicExt τ) fun _ =>
    ⟨fun Λ hΛ _ hs => (LogicExt.mem_sInf_iff.mp hs) Λ hΛ,
      fun _ h _ hs => LogicExt.mem_sInf_iff.mpr fun _ hΛ => h hΛ hs⟩

@[simp] theorem LogicExt.mem_inf_iff {J : Type u} {τ : SimilarityType J}
    {Λ₁ Λ₂ : LogicExt τ} {s : Formula τ × Formula τ} :
    s ∈ Λ₁ ⊓ Λ₂ ↔ s ∈ Λ₁ ∧ s ∈ Λ₂ := by rw [← sInf_pair, LogicExt.mem_sInf_iff]; simp

@[simp] theorem LogicExt.mem_bot_iff {J : Type u} {τ : SimilarityType J}
    {s : Formula τ × Formula τ} :
    s ∈ (⊥ : LogicExt τ) ↔ Derives τ ∅ s.1 s.2 := by
  rw [← sInf_univ, LogicExt.mem_sInf_iff]
  exact ⟨fun h => (mem_logicExtOf_iff (Γ := ∅)).mp (h (logicExtOf τ ∅) trivial),
    fun h Λ _ => isLogicExt_iff.mp Λ.closed _ _ (Derives.mono_axioms (Set.empty_subset _) h)⟩

@[simp] theorem LogicExt.mem_top {J : Type u} {τ : SimilarityType J}
    (s : Formula τ × Formula τ) : s ∈ (⊤ : LogicExt τ) := by
  rw [← sInf_empty, LogicExt.mem_sInf_iff]; simp

/-- A class of normal lattice expansions is a subvariety if it is defined by a set of sequents. -/
def IsSubvariety {J : Type u} {τ : SimilarityType J} (C : Set (NLEAlg τ)) : Prop :=
  ∃ E : Set (Formula τ × Formula τ), C = {A | ∀ s ∈ E, ValidSequentInNLE A s.1 s.2}

@[simp] theorem isSubvariety_iff {J : Type u} {τ : SimilarityType J} {C : Set (NLEAlg τ)} :
    IsSubvariety C ↔
      ∃ E : Set (Formula τ × Formula τ), C = {A | ∀ s ∈ E, ValidSequentInNLE A s.1 s.2} := by
  simp only [IsSubvariety]

/-- A subvariety of the variety of normal lattice expansions of similarity type `τ`. -/
structure Subvariety {J : Type u} (τ : SimilarityType J) where
  /-- Class of algebras belonging to the subvariety. -/
  carrier : Set (NLEAlg τ)
  /-- Equational definability of the class. -/
  isSubvariety : IsSubvariety carrier

instance {J : Type u} {τ : SimilarityType J} : SetLike (Subvariety τ) (NLEAlg τ) where
  coe V := V.carrier
  coe_injective V₁ V₂ h := by cases V₁; cases V₂; congr

instance {J : Type u} {τ : SimilarityType J} : PartialOrder (Subvariety τ) :=
  .ofSetLike (Subvariety τ)

@[ext] theorem Subvariety.ext {J : Type u} {τ : SimilarityType J} {V₁ V₂ : Subvariety τ}
    (h : ∀ A, A ∈ V₁ ↔ A ∈ V₂) : V₁ = V₂ := SetLike.ext h

@[simp] theorem Subvariety.mem_carrier {J : Type u} {τ : SimilarityType J}
    {V : Subvariety τ} {A : NLEAlg τ} : A ∈ V.carrier ↔ A ∈ V := Iff.rfl

instance {J : Type u} {τ : SimilarityType J} : InfSet (Subvariety τ) where
  sInf 𝒮 :=
    { carrier := {A | ∀ V ∈ 𝒮, A ∈ V}
      isSubvariety := isSubvariety_iff.mpr
        ⟨⋃ V ∈ 𝒮, {s | ValidSequentInClass (V : Set _) s.1 s.2}, by
          ext A; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
          constructor
          · intro hA s ⟨V, hV, hs⟩; exact validSequentInClass_iff _ _ _ |>.mp hs A (hA V hV)
          · intro hA V hV
            rcases isSubvariety_iff.mp V.isSubvariety with ⟨E, hE⟩
            change A ∈ V.carrier; rw [hE]
            intro s hs
            refine hA s ⟨V, hV, validSequentInClass_iff _ _ _ |>.mpr fun B hB => ?_⟩
            have hBV : B ∈ V.carrier := hB
            rw [hE] at hBV; exact hBV s hs⟩ }

@[simp] theorem Subvariety.mem_sInf_iff {J : Type u} {τ : SimilarityType J}
    {𝒮 : Set (Subvariety τ)} {A : NLEAlg τ} :
    A ∈ sInf 𝒮 ↔ ∀ V ∈ 𝒮, A ∈ V := by change A ∈ {A | ∀ V ∈ 𝒮, A ∈ V} ↔ _; rfl

instance {J : Type u} {τ : SimilarityType J} : CompleteLattice (Subvariety τ) :=
  completeLatticeOfInf (Subvariety τ) fun _ =>
    ⟨fun V hV _ hA => (Subvariety.mem_sInf_iff.mp hA) V hV,
      fun _ h _ hA => Subvariety.mem_sInf_iff.mpr fun _ hV => h hV hA⟩

@[simp] theorem Subvariety.mem_inf_iff {J : Type u} {τ : SimilarityType J}
    {V₁ V₂ : Subvariety τ} {A : NLEAlg τ} :
    A ∈ V₁ ⊓ V₂ ↔ A ∈ V₁ ∧ A ∈ V₂ := by rw [← sInf_pair, Subvariety.mem_sInf_iff]; simp

@[simp] theorem Subvariety.mem_top {J : Type u} {τ : SimilarityType J} (A : NLEAlg τ) :
    A ∈ (⊤ : Subvariety τ) := by rw [← sInf_empty, Subvariety.mem_sInf_iff]; simp

/-- The subvariety `V(Λ)` of all normal lattice expansions validating every sequent in `Λ`. -/
def varOfLogic {J : Type u} {τ : SimilarityType J} (Λ : LogicExt τ) : Subvariety τ where
  carrier := {A : NLEAlg τ | ∀ s ∈ Λ, ValidSequentInNLE A s.1 s.2}
  isSubvariety := isSubvariety_iff.mpr ⟨(Λ : Set _), rfl⟩

/-- The logic `Λ(V)` of all sequents valid in every algebra of the subvariety `V`. -/
def logicOfVar {J : Type u} {τ : SimilarityType J} (V : Subvariety τ) : LogicExt τ where
  carrier := {s : Formula τ × Formula τ | ValidSequentInClass (V : Set (NLEAlg τ)) s.1 s.2}
  closed := isLogicExt_iff.mpr fun _ _ h => validSequentInClass_iff _ _ _ |>.mpr fun A hA =>
    soundness_derives (fun _ hs => validSequentInClass_iff _ _ _ |>.mp hs A hA) h

@[simp] theorem mem_varOfLogic_iff {J : Type u} {τ : SimilarityType J}
    {Λ : LogicExt τ} {A : NLEAlg τ} :
    A ∈ varOfLogic Λ ↔ ∀ s ∈ Λ, ValidSequentInNLE A s.1 s.2 := by
  simp only [varOfLogic, ← Subvariety.mem_carrier]; rfl

@[simp] theorem mem_logicOfVar_iff {J : Type u} {τ : SimilarityType J}
    {V : Subvariety τ} {s : Formula τ × Formula τ} :
    s ∈ logicOfVar V ↔ ValidSequentInClass (V : Set (NLEAlg τ)) s.1 s.2 := by
  simp only [logicOfVar, ← LogicExt.mem_carrier]; rfl

theorem varOfLogic_anti {J : Type u} {τ : SimilarityType J} : Antitone (varOfLogic (τ := τ)) :=
  fun _ _ h _ hA => mem_varOfLogic_iff.mpr fun s hs => (mem_varOfLogic_iff.mp hA) s (h hs)

theorem logicOfVar_anti {J : Type u} {τ : SimilarityType J} : Antitone (logicOfVar (τ := τ)) :=
  fun _ _ h _ hs => mem_logicOfVar_iff.mpr <| validSequentInClass_iff _ _ _ |>.mpr fun A hA =>
    validSequentInClass_iff _ _ _ |>.mp (mem_logicOfVar_iff.mp hs) A (h hA)

/-- Definability: every subvariety `V` equals `V(Λ(V))`. -/
theorem definability {J : Type u} {τ : SimilarityType J} (V : Subvariety τ) :
    varOfLogic (logicOfVar V) = V := by
  ext A; simp only [mem_varOfLogic_iff, mem_logicOfVar_iff, validSequentInClass_iff]
  refine ⟨fun hA => ?_, fun hA s hs => hs A hA⟩
  rcases isSubvariety_iff.mp V.isSubvariety with ⟨E, hE⟩
  change A ∈ V.carrier; rw [hE]; intro s hs
  refine hA s fun B hB => ?_
  have hBV : B ∈ V.carrier := hB; rw [hE] at hBV; exact hBV s hs

/-- Pointwise definability: `A ∈ V` if and only if `A` validates every sequent in `Λ(V)`. -/
theorem mem_subvariety_iff_valid_logicOfVar {J : Type u} {τ : SimilarityType J}
    (V : Subvariety τ) (A : NLEAlg τ) :
    A ∈ V ↔ ∀ s ∈ logicOfVar V, ValidSequentInNLE A s.1 s.2 := by
  rw [← mem_varOfLogic_iff, definability]

/-- Completeness: every logic extension `Λ` equals `Λ(V(Λ))`. -/
theorem completeness {J : Type u} {τ : SimilarityType J} (Λ : LogicExt τ) :
    logicOfVar (varOfLogic Λ) = Λ := by
  ext ⟨φ, ψ⟩
  simp only [mem_logicOfVar_iff, validSequentInClass_iff, SetLike.mem_coe, mem_varOfLogic_iff]
  exact ⟨fun h => isLogicExt_iff.mp Λ.closed φ ψ (completeness_derives h),
    fun h A hA => hA (φ, ψ) h⟩

/-- Pointwise completeness: `(φ, ψ) ∈ Λ` if and only if `φ ⊢ ψ` is valid in `V(Λ)`. -/
theorem mem_logicExt_iff_valid_varOfLogic {J : Type u} {τ : SimilarityType J}
    (Λ : LogicExt τ) (φ ψ : Formula τ) :
    (φ, ψ) ∈ Λ ↔ ValidSequentInClass (varOfLogic Λ : Set (NLEAlg τ)) φ ψ := by
  rw [← mem_logicOfVar_iff (s := (φ, ψ)), completeness]

/-- Duality: `V` and `Λ` constitute an order isomorphism between the complete lattice of
axiomatic extensions of `Λ_τ` and the order dual of the complete lattice of subvarieties of
normal lattice expansions of type `τ`. -/
def logicVarietyDualIso {J : Type u} (τ : SimilarityType J) :
    LogicExt τ ≃o (Subvariety τ)ᵒᵈ where
  toFun Λ := OrderDual.toDual (varOfLogic Λ)
  invFun V := logicOfVar (OrderDual.ofDual V)
  left_inv := completeness
  right_inv V := by
    change OrderDual.toDual (varOfLogic (logicOfVar (OrderDual.ofDual V))) = V
    rw [definability]; rfl
  map_rel_iff' {Λ₁ Λ₂} := ⟨fun h => by
    have h' : varOfLogic Λ₂ ≤ varOfLogic Λ₁ := h
    rw [← completeness Λ₁, ← completeness Λ₂]; exact logicOfVar_anti h',
    fun h => varOfLogic_anti h⟩

@[simp] theorem logicVarietyDualIso_apply {J : Type u} (τ : SimilarityType J) (Λ : LogicExt τ) :
    logicVarietyDualIso τ Λ = OrderDual.toDual (varOfLogic Λ) := by
  simp only [logicVarietyDualIso]; rfl

@[simp] theorem logicVarietyDualIso_symm_apply {J : Type u} (τ : SimilarityType J)
    (V : (Subvariety τ)ᵒᵈ) :
    (logicVarietyDualIso τ).symm V = logicOfVar (OrderDual.ofDual V) := by
  simp only [logicVarietyDualIso]; rfl

/-- The dual isomorphism sends arbitrary joins of logics to intersections of subvarieties. -/
theorem varOfLogic_sSup {J : Type u} {τ : SimilarityType J} (𝒮 : Set (LogicExt τ)) :
    varOfLogic (sSup 𝒮) = sInf (varOfLogic '' 𝒮) := by
  simpa [sInf_image] using congrArg OrderDual.ofDual ((logicVarietyDualIso τ).map_sSup 𝒮)

/-- The dual isomorphism sends arbitrary intersections of logics to joins of subvarieties. -/
theorem varOfLogic_sInf {J : Type u} {τ : SimilarityType J} (𝒮 : Set (LogicExt τ)) :
    varOfLogic (sInf 𝒮) = sSup (varOfLogic '' 𝒮) := by
  simpa [sSup_image] using congrArg OrderDual.ofDual ((logicVarietyDualIso τ).map_sInf 𝒮)

/-! ### Modal logic axiom sets and algebraic characterizations -/

/-- Syntactic axiom set `(K)`: `□(p₀ → p₁) ⊢ □p₀ → □p₁`. -/
def axK : Set (ModalFormula × ModalFormula) :=
  {(ModalFormula.box (ModalFormula.imp (.var 0) (.var 1)),
    ModalFormula.imp (ModalFormula.box (.var 0)) (ModalFormula.box (.var 1)))}
theorem axK_def : axK = {(ModalFormula.box (ModalFormula.imp (.var 0) (.var 1)),
    ModalFormula.imp (ModalFormula.box (.var 0)) (ModalFormula.box (.var 1)))} := by
  simp only [axK]

/-- Syntactic axiom set `(D)`: `□p₀ ⊢ ◇p₀`. -/
def axD : Set (ModalFormula × ModalFormula) :=
  {(ModalFormula.box (.var 0), ModalFormula.dia (.var 0))}
theorem axD_def : axD = {(ModalFormula.box (.var 0), ModalFormula.dia (.var 0))} := by
  simp only [axD]

/-- Syntactic axiom set `(T□)`: `□p₀ ⊢ p₀`. -/
def axTBox : Set (ModalFormula × ModalFormula) := {(ModalFormula.box (.var 0), .var 0)}
theorem axTBox_def : axTBox = {(ModalFormula.box (.var 0), .var 0)} := by simp only [axTBox]

/-- Syntactic axiom set `(T◇)`: `p₀ ⊢ ◇p₀`. -/
def axTDia : Set (ModalFormula × ModalFormula) := {(.var 0, ModalFormula.dia (.var 0))}
theorem axTDia_def : axTDia = {(.var 0, ModalFormula.dia (.var 0))} := by simp only [axTDia]

/-- Syntactic axiom set `(B)`: `p₀ ⊢ □◇p₀` and `◇□p₀ ⊢ p₀`. -/
def axB : Set (ModalFormula × ModalFormula) :=
  {(.var 0, ModalFormula.box (ModalFormula.dia (.var 0))),
   (ModalFormula.dia (ModalFormula.box (.var 0)), .var 0)}
theorem axB_def : axB = {(.var 0, ModalFormula.box (ModalFormula.dia (.var 0))),
    (ModalFormula.dia (ModalFormula.box (.var 0)), .var 0)} := by simp only [axB]

/-- Syntactic axiom set `(S4□)`: `□p₀ ⊢ □□p₀`. -/
def axS4Box : Set (ModalFormula × ModalFormula) :=
  {(ModalFormula.box (.var 0), ModalFormula.box (ModalFormula.box (.var 0)))}
theorem axS4Box_def :
    axS4Box = {(ModalFormula.box (.var 0), ModalFormula.box (ModalFormula.box (.var 0)))} := by
  simp only [axS4Box]

/-- Syntactic axiom set `(S4◇)`: `◇◇p₀ ⊢ ◇p₀`. -/
def axS4Dia : Set (ModalFormula × ModalFormula) :=
  {(ModalFormula.dia (ModalFormula.dia (.var 0)), ModalFormula.dia (.var 0))}
theorem axS4Dia_def :
    axS4Dia = {(ModalFormula.dia (ModalFormula.dia (.var 0)), ModalFormula.dia (.var 0))} := by
  simp only [axS4Dia]

/-- Syntactic axiom set `(S5)`: `◇p₀ ⊢ □◇p₀` and `◇□p₀ ⊢ □p₀`. -/
def axS5 : Set (ModalFormula × ModalFormula) :=
  {(ModalFormula.dia (.var 0), ModalFormula.box (ModalFormula.dia (.var 0))),
   (ModalFormula.dia (ModalFormula.box (.var 0)), ModalFormula.box (.var 0))}
theorem axS5_def :
    axS5 = {(ModalFormula.dia (.var 0), ModalFormula.box (ModalFormula.dia (.var 0))),
      (ModalFormula.dia (ModalFormula.box (.var 0)), ModalFormula.box (.var 0))} := by
  simp only [axS5]

/-- Syntactic distributivity axiom: `p₀ ∧ (p₁ ∨ p₂) ⊢ (p₀ ∧ p₁) ∨ (p₀ ∧ p₂)`. -/
def axDistrib : Set (ModalFormula × ModalFormula) :=
  {(.and (.var 0) (.or (.var 1) (.var 2)),
    .or (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2)))}
theorem axDistrib_def : axDistrib = {(.and (.var 0) (.or (.var 1) (.var 2)),
    .or (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2)))} := by simp only [axDistrib]

/-- Syntactic Heyting axioms: `p₀ ∧ (p₀ → p₁) ⊢ p₁` and `p₁ ⊢ p₀ → (p₀ ∧ p₁)`. -/
def axHeyting : Set (ModalFormula × ModalFormula) :=
  {(.and (.var 0) (ModalFormula.imp (.var 0) (.var 1)), .var 1),
   (.var 1, ModalFormula.imp (.var 0) (.and (.var 0) (.var 1)))}
theorem axHeyting_def : axHeyting =
    {(.and (.var 0) (ModalFormula.imp (.var 0) (.var 1)), .var 1),
      (.var 1, ModalFormula.imp (.var 0) (.and (.var 0) (.var 1)))} := by simp only [axHeyting]

section ModalAxiomEquivs
variable (L : Type v) [Lattice L] [BoundedOrder L] [ImplicativeModalLattice L]

theorem valid_axK_iff :
    (∀ s ∈ axK, @ValidSequentInAlg _ _ L _ _ (ImplicativeModalLattice.toNLE L) s.1 s.2) ↔
      SatisfiesK L := by
  let _ := ImplicativeModalLattice.toNLE L; rw [axK_def, satisfiesK_iff]; simp only [forall_eq,
    Set.mem_singleton_iff, validSequentInAlg_iff, ModalFormula.eval_box, ModalFormula.eval_imp,
    Formula.eval_var]
  exact ⟨fun h a b => h (fun n => if n = 0 then a else b), fun h v => h (v 0) (v 1)⟩

theorem valid_axD_iff :
    (∀ s ∈ axD, @ValidSequentInAlg _ _ L _ _ (ImplicativeModalLattice.toNLE L) s.1 s.2) ↔
      SatisfiesD L := by
  let _ := ImplicativeModalLattice.toNLE L; rw [axD_def, satisfiesD_iff]; simp only [forall_eq,
    Set.mem_singleton_iff, validSequentInAlg_iff, ModalFormula.eval_box, ModalFormula.eval_dia,
    Formula.eval_var]
  exact ⟨fun h a => h (fun _ => a), fun h v => h (v 0)⟩

theorem valid_axTBox_iff :
    (∀ s ∈ axTBox, @ValidSequentInAlg _ _ L _ _ (ImplicativeModalLattice.toNLE L) s.1 s.2) ↔
      SatisfiesTBox L := by
  let _ := ImplicativeModalLattice.toNLE L; rw [axTBox_def, satisfiesTBox_iff]
  simp only [Set.mem_singleton_iff, forall_eq, validSequentInAlg_iff, ModalFormula.eval_box,
    Formula.eval_var]
  exact ⟨fun h a => h (fun _ => a), fun h v => h (v 0)⟩

theorem valid_axTDia_iff :
    (∀ s ∈ axTDia, @ValidSequentInAlg _ _ L _ _ (ImplicativeModalLattice.toNLE L) s.1 s.2) ↔
      SatisfiesTDia L := by
  let _ := ImplicativeModalLattice.toNLE L; rw [axTDia_def, satisfiesTDia_iff]
  simp only [Set.mem_singleton_iff, forall_eq, validSequentInAlg_iff, ModalFormula.eval_dia,
    Formula.eval_var]
  exact ⟨fun h a => h (fun _ => a), fun h v => h (v 0)⟩

theorem valid_axB_iff :
    (∀ s ∈ axB, @ValidSequentInAlg _ _ L _ _ (ImplicativeModalLattice.toNLE L) s.1 s.2) ↔
      SatisfiesB L := by
  let _ := ImplicativeModalLattice.toNLE L; rw [axB_def, satisfiesB_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    validSequentInAlg_iff, ModalFormula.eval_box, ModalFormula.eval_dia, Formula.eval_var]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨fun a => h₁ (fun _ => a), fun a => h₂ (fun _ => a)⟩,
    fun ⟨h₁, h₂⟩ => ⟨fun v => h₁ (v 0), fun v => h₂ (v 0)⟩⟩

theorem valid_axS4Box_iff :
    (∀ s ∈ axS4Box, @ValidSequentInAlg _ _ L _ _ (ImplicativeModalLattice.toNLE L) s.1 s.2) ↔
      SatisfiesS4Box L := by
  let _ := ImplicativeModalLattice.toNLE L; rw [axS4Box_def, satisfiesS4Box_iff]
  simp only [Set.mem_singleton_iff, forall_eq, validSequentInAlg_iff, ModalFormula.eval_box,
    Formula.eval_var]
  exact ⟨fun h a => h (fun _ => a), fun h v => h (v 0)⟩

theorem valid_axS4Dia_iff :
    (∀ s ∈ axS4Dia, @ValidSequentInAlg _ _ L _ _ (ImplicativeModalLattice.toNLE L) s.1 s.2) ↔
      SatisfiesS4Dia L := by
  let _ := ImplicativeModalLattice.toNLE L; rw [axS4Dia_def, satisfiesS4Dia_iff]
  simp only [Set.mem_singleton_iff, forall_eq, validSequentInAlg_iff, ModalFormula.eval_dia,
    Formula.eval_var]
  exact ⟨fun h a => h (fun _ => a), fun h v => h (v 0)⟩

theorem valid_axS5_iff :
    (∀ s ∈ axS5, @ValidSequentInAlg _ _ L _ _ (ImplicativeModalLattice.toNLE L) s.1 s.2) ↔
      SatisfiesS5 L := by
  let _ := ImplicativeModalLattice.toNLE L; rw [axS5_def, satisfiesS5_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    validSequentInAlg_iff, ModalFormula.eval_box, ModalFormula.eval_dia, Formula.eval_var]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨fun a => h₁ (fun _ => a), fun a => h₂ (fun _ => a)⟩,
    fun ⟨h₁, h₂⟩ => ⟨fun v => h₁ (v 0), fun v => h₂ (v 0)⟩⟩

theorem valid_axDistrib_iff :
    (∀ s ∈ axDistrib, @ValidSequentInAlg _ _ L _ _ (ImplicativeModalLattice.toNLE L) s.1 s.2) ↔
      ∀ a b c : L, a ⊓ (b ⊔ c) ≤ (a ⊓ b) ⊔ (a ⊓ c) := by
  let _ := ImplicativeModalLattice.toNLE L; rw [axDistrib_def]
  simp only [Set.mem_singleton_iff, forall_eq, validSequentInAlg_iff, Formula.eval_and,
    Formula.eval_or, Formula.eval_var]
  exact ⟨fun h a b c => h (fun n => match n with | 0 => a | 1 => b | _ => c),
    fun h v => h (v 0) (v 1) (v 2)⟩

/-- Construct a `DistribLattice` structure from validity of `axDistrib`. -/
@[expose, instance_reducible] def distribLatticeOfValidAxDistrib
    (h : ∀ s ∈ axDistrib,
      @ValidSequentInAlg _ _ L _ _ (ImplicativeModalLattice.toNLE L) s.1 s.2) :
    DistribLattice L :=
  DistribLattice.ofInfSupLe ((valid_axDistrib_iff L).mp h)

theorem valid_axHeyting_iff :
    (∀ s ∈ axHeyting, @ValidSequentInAlg _ _ L _ _ (ImplicativeModalLattice.toNLE L) s.1 s.2) ↔
      SatisfiesHeyting L := by
  let _ := ImplicativeModalLattice.toNLE L; rw [axHeyting_def, satisfiesHeyting_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    validSequentInAlg_iff, Formula.eval_and, ModalFormula.eval_imp, Formula.eval_var]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨fun a b => h₁ (fun n => if n = 0 then a else b),
      fun a b => h₂ (fun n => if n = 0 then a else b)⟩,
    fun ⟨h₁, h₂⟩ => ⟨fun v => h₁ (v 0) (v 1), fun v => h₂ (v 0) (v 1)⟩⟩

end ModalAxiomEquivs

/-- Every distributive implicative modal lattice validates `axDistrib`. -/
theorem valid_axDistrib_of_distribLattice (L : Type v) [DistribLattice L] [BoundedOrder L]
    [ImplicativeModalLattice L] :
    ∀ s ∈ axDistrib, @ValidSequentInAlg _ _ L _ _ (ImplicativeModalLattice.toNLE L) s.1 s.2 :=
  (valid_axDistrib_iff L).mpr fun a b c => le_of_eq (inf_sup_left a b c)

/-- The non-distributive diamond lattice `M₃` validates all modal axioms `K`, `D`, `T`, `B`,
`S4`, and `S5`, while refuting `axDistrib` and `axHeyting`. -/
theorem diamondM3_valid_modal_axioms :
    (∀ s ∈ axK ∪ axD ∪ axTBox ∪ axTDia ∪ axB ∪ axS4Box ∪ axS4Dia ∪ axS5,
      @ValidSequentInAlg _ _ DiamondM3 _ _
        (ImplicativeModalLattice.toNLE DiamondM3) s.1 s.2) ∧
    (¬ ∀ s ∈ axDistrib,
      @ValidSequentInAlg _ _ DiamondM3 _ _
        (ImplicativeModalLattice.toNLE DiamondM3) s.1 s.2) ∧
    (¬ ∀ s ∈ axHeyting,
      @ValidSequentInAlg _ _ DiamondM3 _ _
        (ImplicativeModalLattice.toNLE DiamondM3) s.1 s.2) := by
  have ⟨hK, hD, hTB, hTD, hB, h4B, h4D, h5⟩ := diamondM3_satisfies_all
  refine ⟨fun s hs => ?_, fun h => not_distrib_diamondM3
    (le_antisymm ((valid_axDistrib_iff DiamondM3).mp h .a .b .c) le_inf_sup),
    fun h => not_satisfiesHeyting_diamondM3 ((valid_axHeyting_iff DiamondM3).mp h)⟩
  simp only [Set.mem_union] at hs
  rcases hs with (((((((h | h) | h) | h) | h) | h) | h) | h)
  · exact (valid_axK_iff DiamondM3).mpr hK s h
  · exact (valid_axD_iff DiamondM3).mpr hD s h
  · exact (valid_axTBox_iff DiamondM3).mpr hTB s h
  · exact (valid_axTDia_iff DiamondM3).mpr hTD s h
  · exact (valid_axB_iff DiamondM3).mpr hB s h
  · exact (valid_axS4Box_iff DiamondM3).mpr h4B s h
  · exact (valid_axS4Dia_iff DiamondM3).mpr h4D s h
  · exact (valid_axS5_iff DiamondM3).mpr h5 s h

end Papers.arxiv_2412_15736
