module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ineke van der Berg, Andrea De Domenico, Giuseppe Greco, Krishna B. Manoorkar, Alessandra
Palmigiano, and Mattia Panettiere, "Labelled calculi for the logics of rough concepts",
arXiv:2401.10143 (v1), https://arxiv.org/abs/2401.10143v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Basic Normal Non-Distributive Modal Logic and Axiomatic Extensions

Syntax and proof theory of the basic normal non-distributive modal logic $\mathbf{L}$ in the
modal signature $\{\Box, \Diamond, {\rhd}\}$ over an arbitrary type `PropVar` of propositional
variables, together with its $\{\Box, \Diamond\}$-free fragment $\mathcal{L}_{\rhd}$ and the
axiomatic extensions $\mathbf{L}.\Sigma$.

## Main declarations

- `Papers.arxiv_2401_10143.Formula`: inductive syntax of $\mathcal{L}$-formulas with
  `Formula.substAll` and single-variable substitution `Formula.subst`.
- `Papers.arxiv_2401_10143.RhdFormula`: inductive syntax of the $\{\Box, \Diamond\}$-free
  fragment $\mathcal{L}_{\rhd}$, with injective embedding `RhdFormula.toFormula`.
- `Papers.arxiv_2401_10143.ExtensionAxiom`, `Papers.arxiv_2401_10143.ExtensionAxiom.sequent`,
  `Papers.arxiv_2401_10143.ExtensionAxiom.axioms`, `Papers.arxiv_2401_10143.roughAxioms`: the
  seven modal extension axiom schemas and the three axioms for rough formal contexts.
- `Papers.arxiv_2401_10143.Derives`, `Papers.arxiv_2401_10143.DerivesExt`: sequent-style Hilbert
  calculus $\mathbf{L}$ and axiomatic extensions $\mathbf{L}.\Sigma$, with monotonicity
  (`Derives.mono`) and closure under simultaneous substitution (`Derives.substAll_of_closed`,
  `DerivesExt.substAll`).

## Source correspondence

- `main.tex`,
  `arXiv:2401.10143v1`: `Formula`, `Formula.substAll`, `Formula.subst`, `RhdFormula`,
  `RhdFormula.toFormula`, `ExtensionAxiom`, `roughAxioms`, `Derives`, `DerivesExt`,
  `Derives.mono`, `Derives.substAll_of_closed`, `ExtensionAxiom.axioms_substAll_closed`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_10143

universe u

/-- Formulas of the basic normal non-distributive modal language $\mathcal{L}$ in signature
$\{\Box, \Diamond, {\rhd}\}$ over a type `PropVar` of propositional variables. -/
inductive Formula (PropVar : Type u) : Type u
  /-- Falsum $\bot$. -/
  | bot : Formula PropVar
  /-- Verum $\top$. -/
  | top : Formula PropVar
  /-- Propositional variable $p \in \mathrm{Prop}$. -/
  | var (p : PropVar) : Formula PropVar
  /-- Conjunction $\varphi \wedge \psi$. -/
  | and (φ ψ : Formula PropVar) : Formula PropVar
  /-- Disjunction $\varphi \vee \psi$. -/
  | or (φ ψ : Formula PropVar) : Formula PropVar
  /-- Box modality $\Box \varphi$. -/
  | box (φ : Formula PropVar) : Formula PropVar
  /-- Diamond modality $\Diamond \varphi$. -/
  | dia (φ : Formula PropVar) : Formula PropVar
  /-- Negative triangle modality ${\rhd} \varphi$. -/
  | rhd (φ : Formula PropVar) : Formula PropVar
  deriving DecidableEq

namespace Formula

/-- Default formula $\top$ in `Formula PropVar`. -/
instance instInhabited (PropVar : Type u) : Inhabited (Formula PropVar) := ⟨.top⟩

/-- `Formula PropVar` is nontrivial ($\top \neq \bot$). -/
instance instNontrivial (PropVar : Type u) : Nontrivial (Formula PropVar) :=
  ⟨⟨.top, .bot, by rintro ⟨⟩⟩⟩

variable {PropVar : Type u}

/-- Simultaneous substitution of propositional variables along `σ : PropVar → Formula PropVar`. -/
def substAll (σ : PropVar → Formula PropVar) : Formula PropVar → Formula PropVar
  | .bot => .bot
  | .top => .top
  | .var p => σ p
  | .and φ ψ => .and (φ.substAll σ) (ψ.substAll σ)
  | .or φ ψ => .or (φ.substAll σ) (ψ.substAll σ)
  | .box φ => .box (φ.substAll σ)
  | .dia φ => .dia (φ.substAll σ)
  | .rhd φ => .rhd (φ.substAll σ)

/-- Structural match expansion of `Formula.substAll`. -/
lemma substAll_def (σ : PropVar → Formula PropVar) (φ : Formula PropVar) :
    φ.substAll σ = match φ with
      | .bot => .bot
      | .top => .top
      | .var p => σ p
      | .and ψ χ => .and (ψ.substAll σ) (χ.substAll σ)
      | .or ψ χ => .or (ψ.substAll σ) (χ.substAll σ)
      | .box ψ => .box (ψ.substAll σ)
      | .dia ψ => .dia (ψ.substAll σ)
      | .rhd ψ => .rhd (ψ.substAll σ) := by
  cases φ <;> rfl

@[simp, grind =]
theorem substAll_bot (σ : PropVar → Formula PropVar) :
    (.bot : Formula PropVar).substAll σ = .bot := rfl

@[simp, grind =]
theorem substAll_top (σ : PropVar → Formula PropVar) :
    (.top : Formula PropVar).substAll σ = .top := rfl

@[simp, grind =]
theorem substAll_var (σ : PropVar → Formula PropVar) (p : PropVar) :
    (.var p : Formula PropVar).substAll σ = σ p := rfl

@[simp, grind =]
theorem substAll_and (σ : PropVar → Formula PropVar) (φ ψ : Formula PropVar) :
    (φ.and ψ).substAll σ = (φ.substAll σ).and (ψ.substAll σ) := rfl

@[simp, grind =]
theorem substAll_or (σ : PropVar → Formula PropVar) (φ ψ : Formula PropVar) :
    (φ.or ψ).substAll σ = (φ.substAll σ).or (ψ.substAll σ) := rfl

@[simp, grind =]
theorem substAll_box (σ : PropVar → Formula PropVar) (φ : Formula PropVar) :
    φ.box.substAll σ = (φ.substAll σ).box := rfl

@[simp, grind =]
theorem substAll_dia (σ : PropVar → Formula PropVar) (φ : Formula PropVar) :
    φ.dia.substAll σ = (φ.substAll σ).dia := rfl

@[simp, grind =]
theorem substAll_rhd (σ : PropVar → Formula PropVar) (φ : Formula PropVar) :
    φ.rhd.substAll σ = (φ.substAll σ).rhd := rfl

/-- Simultaneous substitution by `Formula.var` fixes every formula. -/
@[simp, grind =]
theorem substAll_var_self (φ : Formula PropVar) : φ.substAll Formula.var = φ := by
  induction φ <;> simp_all

/-- Simultaneous substitution is associative under Kleisli composition. -/
@[simp, grind =]
theorem substAll_comp (σ τ : PropVar → Formula PropVar) (φ : Formula PropVar) :
    (φ.substAll σ).substAll τ = φ.substAll (fun p ↦ (σ p).substAll τ) := by
  induction φ <;> simp_all

/-- Single-variable substitution $\varphi(\chi / p)$, replacing `p` with `χ` and fixing all other
propositional variables. -/
noncomputable def subst (φ : Formula PropVar) (p : PropVar) (χ : Formula PropVar) :
    Formula PropVar :=
  φ.substAll (by classical exact Function.update Formula.var p χ)

/-- Definitional expansion of `Formula.subst` via `Formula.substAll` and `Function.update`. -/
lemma subst_def (φ : Formula PropVar) (p : PropVar) (χ : Formula PropVar) :
    φ.subst p χ = φ.substAll (by classical exact Function.update Formula.var p χ) := rfl

@[simp, grind =]
theorem subst_bot (p : PropVar) (χ : Formula PropVar) :
    (.bot : Formula PropVar).subst p χ = .bot := rfl

@[simp, grind =]
theorem subst_top (p : PropVar) (χ : Formula PropVar) :
    (.top : Formula PropVar).subst p χ = .top := rfl

@[simp, grind =]
theorem subst_var_self (p : PropVar) (χ : Formula PropVar) :
    (.var p : Formula PropVar).subst p χ = χ := by
  classical
  simp [subst_def]

@[simp]
theorem subst_var_ne {p q : PropVar} (h : q ≠ p) (χ : Formula PropVar) :
    (.var q : Formula PropVar).subst p χ = .var q := by
  classical
  simp [subst_def, h]

@[simp, grind =]
theorem subst_and (φ ψ : Formula PropVar) (p : PropVar) (χ : Formula PropVar) :
    (φ.and ψ).subst p χ = (φ.subst p χ).and (ψ.subst p χ) := rfl

@[simp, grind =]
theorem subst_or (φ ψ : Formula PropVar) (p : PropVar) (χ : Formula PropVar) :
    (φ.or ψ).subst p χ = (φ.subst p χ).or (ψ.subst p χ) := rfl

@[simp, grind =]
theorem subst_box (φ : Formula PropVar) (p : PropVar) (χ : Formula PropVar) :
    φ.box.subst p χ = (φ.subst p χ).box := rfl

@[simp, grind =]
theorem subst_dia (φ : Formula PropVar) (p : PropVar) (χ : Formula PropVar) :
    φ.dia.subst p χ = (φ.subst p χ).dia := rfl

@[simp, grind =]
theorem subst_rhd (φ : Formula PropVar) (p : PropVar) (χ : Formula PropVar) :
    φ.rhd.subst p χ = (φ.subst p χ).rhd := rfl

/-- Substituting `Formula.var p` for `p` leaves every formula unchanged. -/
@[simp, grind =]
theorem subst_self (φ : Formula PropVar) (p : PropVar) : φ.subst p (.var p) = φ := by
  induction φ with
  | var q =>
    classical
    by_cases h : q = p
    · subst h; simp
    · simp [h]
  | _ => simp_all

end Formula

/-- Formulas of the $\{\Box, \Diamond\}$-free fragment $\mathcal{L}_{\rhd}$ over `PropVar`. -/
inductive RhdFormula (PropVar : Type u) : Type u
  /-- Falsum $\bot$. -/
  | bot : RhdFormula PropVar
  /-- Verum $\top$. -/
  | top : RhdFormula PropVar
  /-- Propositional variable $p \in \mathrm{Prop}$. -/
  | var (p : PropVar) : RhdFormula PropVar
  /-- Conjunction $\varphi \wedge \psi$. -/
  | and (φ ψ : RhdFormula PropVar) : RhdFormula PropVar
  /-- Disjunction $\varphi \vee \psi$. -/
  | or (φ ψ : RhdFormula PropVar) : RhdFormula PropVar
  /-- Negative triangle modality ${\rhd} \varphi$. -/
  | rhd (φ : RhdFormula PropVar) : RhdFormula PropVar
  deriving DecidableEq

namespace RhdFormula

/-- Default formula $\top$ in `RhdFormula PropVar`. -/
instance instInhabited (PropVar : Type u) : Inhabited (RhdFormula PropVar) := ⟨.top⟩

/-- `RhdFormula PropVar` is nontrivial ($\top \neq \bot$). -/
instance instNontrivial (PropVar : Type u) : Nontrivial (RhdFormula PropVar) :=
  ⟨⟨.top, .bot, by rintro ⟨⟩⟩⟩

variable {PropVar : Type u}

/-- Syntactic embedding of $\mathcal{L}_{\rhd}$ into the full language $\mathcal{L}$. -/
def toFormula : RhdFormula PropVar → Formula PropVar
  | .bot => .bot
  | .top => .top
  | .var p => .var p
  | .and φ ψ => .and φ.toFormula ψ.toFormula
  | .or φ ψ => .or φ.toFormula ψ.toFormula
  | .rhd φ => .rhd φ.toFormula

/-- Structural match expansion of `RhdFormula.toFormula`. -/
lemma toFormula_def (φ : RhdFormula PropVar) :
    φ.toFormula = match φ with
      | .bot => .bot
      | .top => .top
      | .var p => .var p
      | .and ψ χ => .and ψ.toFormula χ.toFormula
      | .or ψ χ => .or ψ.toFormula χ.toFormula
      | .rhd ψ => .rhd ψ.toFormula := by
  cases φ <;> rfl

@[simp, grind =]
theorem toFormula_bot : (.bot : RhdFormula PropVar).toFormula = .bot := rfl

@[simp, grind =]
theorem toFormula_top : (.top : RhdFormula PropVar).toFormula = .top := rfl

@[simp, grind =]
theorem toFormula_var (p : PropVar) : (.var p : RhdFormula PropVar).toFormula = .var p := rfl

@[simp, grind =]
theorem toFormula_and (φ ψ : RhdFormula PropVar) :
    (φ.and ψ).toFormula = φ.toFormula.and ψ.toFormula := rfl

@[simp, grind =]
theorem toFormula_or (φ ψ : RhdFormula PropVar) :
    (φ.or ψ).toFormula = φ.toFormula.or ψ.toFormula := rfl

@[simp, grind =]
theorem toFormula_rhd (φ : RhdFormula PropVar) :
    φ.rhd.toFormula = φ.toFormula.rhd := rfl

/-- The syntactic embedding `RhdFormula.toFormula` is injective. -/
theorem toFormula_injective : Function.Injective (toFormula (PropVar := PropVar)) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | bot | top | var _ => cases ψ <;> simp_all
  | and _ _ ih₁ ih₂ =>
    cases ψ with
    | and _ _ =>
      simp only [toFormula_and, Formula.and.injEq] at h
      exact congrArg₂ _ (ih₁ h.1) (ih₂ h.2)
    | _ => simp at h
  | or _ _ ih₁ ih₂ =>
    cases ψ with
    | or _ _ =>
      simp only [toFormula_or, Formula.or.injEq] at h
      exact congrArg₂ _ (ih₁ h.1) (ih₂ h.2)
    | _ => simp at h
  | rhd _ ih =>
    cases ψ with
    | rhd _ =>
      simp only [toFormula_rhd, Formula.rhd.injEq] at h
      exact congrArg _ (ih h)
    | _ => simp at h

end RhdFormula

/-- The seven modal extension axiom schemas considered for axiomatic extensions of $\mathbf{L}$.
-/
inductive ExtensionAxiom : Type
  /-- Reflexivity axiom $\Box A \vdash A$. -/
  | boxRefl
  /-- Reflexivity axiom $A \vdash \Diamond A$. -/
  | diaRefl
  /-- Transitivity axiom $\Box A \vdash \Box\Box A$. -/
  | boxTrans
  /-- Transitivity axiom $\Diamond\Diamond A \vdash \Diamond A$ (per the preliminary axiom table
  and correspondence proposition; Table 1 later reverses the sequent orientation). -/
  | diaTrans
  /-- Symmetry axiom $A \vdash \Box\Diamond A$. -/
  | boxDiaSymm
  /-- Symmetry axiom $\Diamond\Box A \vdash A$. -/
  | diaBoxSymm
  /-- Symmetry axiom $A \vdash {\rhd}{\rhd} A$. -/
  | rhdSymm
  deriving DecidableEq

namespace ExtensionAxiom

/-- Default extension axiom `ExtensionAxiom.boxRefl`. -/
instance instInhabited : Inhabited ExtensionAxiom := ⟨.boxRefl⟩

/-- `ExtensionAxiom` is nontrivial (`boxRefl ≠ diaRefl`). -/
instance instNontrivial : Nontrivial ExtensionAxiom := ⟨⟨.boxRefl, .diaRefl, by rintro ⟨⟩⟩⟩

variable {PropVar : Type u}

/-- Instantiates an `ExtensionAxiom` schema at a formula `φ`, producing a sequent pair. -/
def sequent (ax : ExtensionAxiom) (φ : Formula PropVar) : Formula PropVar × Formula PropVar :=
  match ax with
  | .boxRefl => (.box φ, φ)
  | .diaRefl => (φ, .dia φ)
  | .boxTrans => (.box φ, .box (.box φ))
  | .diaTrans => (.dia (.dia φ), .dia φ)
  | .boxDiaSymm => (φ, .box (.dia φ))
  | .diaBoxSymm => (.dia (.box φ), φ)
  | .rhdSymm => (φ, .rhd (.rhd φ))

@[simp, grind =]
theorem sequent_boxRefl (φ : Formula PropVar) :
    ExtensionAxiom.boxRefl.sequent φ = (.box φ, φ) := rfl

@[simp, grind =]
theorem sequent_diaRefl (φ : Formula PropVar) :
    ExtensionAxiom.diaRefl.sequent φ = (φ, .dia φ) := rfl

@[simp, grind =]
theorem sequent_boxTrans (φ : Formula PropVar) :
    ExtensionAxiom.boxTrans.sequent φ = (.box φ, .box (.box φ)) := rfl

@[simp, grind =]
theorem sequent_diaTrans (φ : Formula PropVar) :
    ExtensionAxiom.diaTrans.sequent φ = (.dia (.dia φ), .dia φ) := rfl

@[simp, grind =]
theorem sequent_boxDiaSymm (φ : Formula PropVar) :
    ExtensionAxiom.boxDiaSymm.sequent φ = (φ, .box (.dia φ)) := rfl

@[simp, grind =]
theorem sequent_diaBoxSymm (φ : Formula PropVar) :
    ExtensionAxiom.diaBoxSymm.sequent φ = (.dia (.box φ), φ) := rfl

@[simp, grind =]
theorem sequent_rhdSymm (φ : Formula PropVar) :
    ExtensionAxiom.rhdSymm.sequent φ = (φ, .rhd (.rhd φ)) := rfl

/-- Definitional expansion of `ExtensionAxiom.sequent`. -/
lemma sequent_def (ax : ExtensionAxiom) (φ : Formula PropVar) :
    ax.sequent φ = match ax with
      | .boxRefl => (.box φ, φ)
      | .diaRefl => (φ, .dia φ)
      | .boxTrans => (.box φ, .box (.box φ))
      | .diaTrans => (.dia (.dia φ), .dia φ)
      | .boxDiaSymm => (φ, .box (.dia φ))
      | .diaBoxSymm => (.dia (.box φ), φ)
      | .rhdSymm => (φ, .rhd (.rhd φ)) := rfl

/-- Simultaneous substitution commutes with schema instantiation `ExtensionAxiom.sequent`. -/
@[simp, grind =]
theorem sequent_substAll (ax : ExtensionAxiom) (σ : PropVar → Formula PropVar)
    (φ : Formula PropVar) :
    ((ax.sequent φ).1.substAll σ, (ax.sequent φ).2.substAll σ) = ax.sequent (φ.substAll σ) := by
  cases ax <;> rfl

/-- The set of all formula instances of extension axiom schemas in `S`. -/
def axioms (S : Set ExtensionAxiom) : Set (Formula PropVar × Formula PropVar) :=
  {s | ∃ ax ∈ S, ∃ φ, s = ax.sequent φ}

/-- Definitional expansion of `ExtensionAxiom.axioms`. -/
lemma axioms_def (S : Set ExtensionAxiom) :
    axioms (PropVar := PropVar) S = {s | ∃ ax ∈ S, ∃ φ, s = ax.sequent φ} := rfl

@[simp, grind =]
theorem mem_axioms_iff {S : Set ExtensionAxiom} {s : Formula PropVar × Formula PropVar} :
    s ∈ axioms S ↔ ∃ ax ∈ S, ∃ φ, s = ax.sequent φ := Iff.rfl

/-- `ExtensionAxiom.axioms` is monotone in the schema set `S`. -/
theorem axioms_mono {S₁ S₂ : Set ExtensionAxiom} (h : S₁ ⊆ S₂) :
    (axioms (PropVar := PropVar) S₁) ⊆ axioms S₂ :=
  fun _ ⟨ax, hax, φ, hEq⟩ ↦ ⟨ax, h hax, φ, hEq⟩

/-- `ExtensionAxiom.axioms S` is closed under simultaneous formula substitution `substAll`. -/
theorem axioms_substAll_closed (S : Set ExtensionAxiom) {φ ψ : Formula PropVar}
    (σ : PropVar → Formula PropVar) (h : (φ, ψ) ∈ axioms S) :
    (φ.substAll σ, ψ.substAll σ) ∈ axioms S := by
  rcases h with ⟨ax, hax, χ, hEq⟩
  refine ⟨ax, hax, χ.substAll σ, ?_⟩
  have h1 : φ = (ax.sequent χ).1 := congrArg Prod.fst hEq
  have h2 : ψ = (ax.sequent χ).2 := congrArg Prod.snd hEq
  subst h1 h2
  exact sequent_substAll ax σ χ

end ExtensionAxiom

/-- The three modal axioms characterizing the logic of rough formal contexts:
$\Box \varphi \vdash \varphi$, $\Box \varphi \vdash \Box\Box \varphi$, and
$\varphi \vdash {\rhd}{\rhd} \varphi$. -/
def roughAxioms : Set ExtensionAxiom := {.boxRefl, .boxTrans, .rhdSymm}

/-- Definitional expansion of `roughAxioms`. -/
lemma roughAxioms_def : roughAxioms = {.boxRefl, .boxTrans, .rhdSymm} := rfl

@[simp, grind =]
theorem mem_roughAxioms_iff {ax : ExtensionAxiom} :
    ax ∈ roughAxioms ↔ ax = .boxRefl ∨ ax = .boxTrans ∨ ax = .rhdSymm := Iff.rfl

/-- Sequent-style deductive system $\mathbf{L}.\Sigma$ extending the minimal normal
non-distributive modal logic $\mathbf{L}$ by extra sequent axioms `Ax`. -/
inductive Derives {PropVar : Type u} (Ax : Set (Formula PropVar × Formula PropVar)) :
    Formula PropVar → Formula PropVar → Prop
  /-- Reflexivity axiom $\varphi \vdash \varphi$. -/
  | id (φ : Formula PropVar) : Derives Ax φ φ
  /-- Bottom elimination axiom $\bot \vdash \varphi$. -/
  | bot_le (φ : Formula PropVar) : Derives Ax .bot φ
  /-- Top introduction axiom $\varphi \vdash \top$. -/
  | le_top (φ : Formula PropVar) : Derives Ax φ .top
  /-- Left disjunction introduction $\varphi \vdash \varphi \vee \psi$. -/
  | le_or_left (φ ψ : Formula PropVar) : Derives Ax φ (.or φ ψ)
  /-- Right disjunction introduction $\psi \vdash \varphi \vee \psi$. -/
  | le_or_right (φ ψ : Formula PropVar) : Derives Ax ψ (.or φ ψ)
  /-- Left conjunction elimination $\varphi \wedge \psi \vdash \varphi$. -/
  | and_le_left (φ ψ : Formula PropVar) : Derives Ax (.and φ ψ) φ
  /-- Right conjunction elimination $\varphi \wedge \psi \vdash \psi$. -/
  | and_le_right (φ ψ : Formula PropVar) : Derives Ax (.and φ ψ) ψ
  /-- Normality of $\Box$ on top: $\top \vdash \Box \top$. -/
  | top_le_box_top : Derives Ax .top (.box .top)
  /-- Normality of $\Diamond$ on bottom: $\Diamond \bot \vdash \bot$. -/
  | dia_bot_le_bot : Derives Ax (.dia .bot) .bot
  /-- Normality of ${\rhd}$ on bottom: $\top \vdash {\rhd} \bot$. -/
  | top_le_rhd_bot : Derives Ax .top (.rhd .bot)
  /-- Meet preservation of $\Box$: $\Box \varphi \wedge \Box \psi \vdash \Box(\varphi \wedge \psi)$.
  -/
  | box_and (φ ψ : Formula PropVar) : Derives Ax (.and (.box φ) (.box ψ)) (.box (.and φ ψ))
  /-- Join preservation of $\Diamond$:
  $\Diamond(\varphi \vee \psi) \vdash \Diamond \varphi \vee \Diamond \psi$. -/
  | dia_or (φ ψ : Formula PropVar) : Derives Ax (.dia (.or φ ψ)) (.or (.dia φ) (.dia ψ))
  /-- Join-to-meet antitonicity of ${\rhd}$:
  ${\rhd} \varphi \wedge {\rhd} \psi \vdash {\rhd}(\varphi \vee \psi)$. -/
  | rhd_or (φ ψ : Formula PropVar) : Derives Ax (.and (.rhd φ) (.rhd ψ)) (.rhd (.or φ ψ))
  /-- Extra axiom rule from `Ax`. -/
  | extra {φ ψ : Formula PropVar} (h : (φ, ψ) ∈ Ax) : Derives Ax φ ψ
  /-- Cut / transitivity rule. -/
  | trans {φ χ ψ : Formula PropVar} : Derives Ax φ χ → Derives Ax χ ψ → Derives Ax φ ψ
  /-- Single-variable uniform substitution rule. -/
  | subst {φ ψ : Formula PropVar} (p : PropVar) (χ : Formula PropVar) :
      Derives Ax φ ψ → Derives Ax (φ.subst p χ) (ψ.subst p χ)
  /-- Right conjunction introduction rule. -/
  | and_right {χ φ ψ : Formula PropVar} :
      Derives Ax χ φ → Derives Ax χ ψ → Derives Ax χ (.and φ ψ)
  /-- Left disjunction elimination rule. -/
  | or_left {φ ψ χ : Formula PropVar} : Derives Ax φ χ → Derives Ax ψ χ → Derives Ax (.or φ ψ) χ
  /-- Monotonicity rule for $\Box$. -/
  | box_mono {φ ψ : Formula PropVar} : Derives Ax φ ψ → Derives Ax (.box φ) (.box ψ)
  /-- Monotonicity rule for $\Diamond$. -/
  | dia_mono {φ ψ : Formula PropVar} : Derives Ax φ ψ → Derives Ax (.dia φ) (.dia ψ)
  /-- Antitonicity rule for ${\rhd}$. -/
  | rhd_anti {φ ψ : Formula PropVar} : Derives Ax φ ψ → Derives Ax (.rhd ψ) (.rhd φ)

/-- Derivability in the axiomatic extension of $\mathbf{L}$ generated by a set `S` of extension
axiom schemas. -/
def DerivesExt {PropVar : Type u} (S : Set ExtensionAxiom) (φ ψ : Formula PropVar) : Prop :=
  Derives (ExtensionAxiom.axioms S) φ ψ

/-- Definitional expansion of `DerivesExt`. -/
lemma derivesExt_def {PropVar : Type u} (S : Set ExtensionAxiom) (φ ψ : Formula PropVar) :
    DerivesExt S φ ψ = Derives (ExtensionAxiom.axioms S) φ ψ := rfl

@[simp, grind =]
theorem derivesExt_iff {PropVar : Type u} {S : Set ExtensionAxiom} {φ ψ : Formula PropVar} :
    DerivesExt S φ ψ ↔ Derives (ExtensionAxiom.axioms S) φ ψ := Iff.rfl

/-- Derivability `Derives Ax` is monotone in the extra axiom set `Ax`. -/
theorem Derives.mono {PropVar : Type u} {Ax₁ Ax₂ : Set (Formula PropVar × Formula PropVar)}
    (hsub : Ax₁ ⊆ Ax₂) {φ ψ : Formula PropVar} (h : Derives Ax₁ φ ψ) : Derives Ax₂ φ ψ := by
  induction h with
  | id φ => exact .id φ
  | bot_le φ => exact .bot_le φ
  | le_top φ => exact .le_top φ
  | le_or_left φ ψ => exact .le_or_left φ ψ
  | le_or_right φ ψ => exact .le_or_right φ ψ
  | and_le_left φ ψ => exact .and_le_left φ ψ
  | and_le_right φ ψ => exact .and_le_right φ ψ
  | top_le_box_top => exact .top_le_box_top
  | dia_bot_le_bot => exact .dia_bot_le_bot
  | top_le_rhd_bot => exact .top_le_rhd_bot
  | box_and φ ψ => exact .box_and φ ψ
  | dia_or φ ψ => exact .dia_or φ ψ
  | rhd_or φ ψ => exact .rhd_or φ ψ
  | extra h => exact .extra (hsub h)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | subst p χ _ ih => exact .subst p χ ih
  | and_right _ _ ih₁ ih₂ => exact .and_right ih₁ ih₂
  | or_left _ _ ih₁ ih₂ => exact .or_left ih₁ ih₂
  | box_mono _ ih => exact .box_mono ih
  | dia_mono _ ih => exact .dia_mono ih
  | rhd_anti _ ih => exact .rhd_anti ih

private theorem derives_substAll_forall {PropVar : Type u}
    {Ax : Set (Formula PropVar × Formula PropVar)}
    (hclosed : ∀ ⦃φ ψ⦄ (τ : PropVar → Formula PropVar),
      (φ, ψ) ∈ Ax → (φ.substAll τ, ψ.substAll τ) ∈ Ax)
    {φ ψ : Formula PropVar} (h : Derives Ax φ ψ) :
    ∀ σ : PropVar → Formula PropVar, Derives Ax (φ.substAll σ) (ψ.substAll σ) := by
  induction h with
  | id φ => intro σ; exact .id (φ.substAll σ)
  | bot_le φ => intro σ; exact .bot_le (φ.substAll σ)
  | le_top φ => intro σ; exact .le_top (φ.substAll σ)
  | le_or_left φ ψ => intro σ; exact .le_or_left (φ.substAll σ) (ψ.substAll σ)
  | le_or_right φ ψ => intro σ; exact .le_or_right (φ.substAll σ) (ψ.substAll σ)
  | and_le_left φ ψ => intro σ; exact .and_le_left (φ.substAll σ) (ψ.substAll σ)
  | and_le_right φ ψ => intro σ; exact .and_le_right (φ.substAll σ) (ψ.substAll σ)
  | top_le_box_top => intro _; exact .top_le_box_top
  | dia_bot_le_bot => intro _; exact .dia_bot_le_bot
  | top_le_rhd_bot => intro _; exact .top_le_rhd_bot
  | box_and φ ψ => intro σ; exact .box_and (φ.substAll σ) (ψ.substAll σ)
  | dia_or φ ψ => intro σ; exact .dia_or (φ.substAll σ) (ψ.substAll σ)
  | rhd_or φ ψ => intro σ; exact .rhd_or (φ.substAll σ) (ψ.substAll σ)
  | extra h => intro σ; exact .extra (hclosed σ h)
  | trans _ _ ih₁ ih₂ => intro σ; exact .trans (ih₁ σ) (ih₂ σ)
  | subst p χ _ ih =>
    intro σ
    rw [Formula.subst_def, Formula.subst_def, Formula.substAll_comp, Formula.substAll_comp]
    exact ih _
  | and_right _ _ ih₁ ih₂ => intro σ; exact .and_right (ih₁ σ) (ih₂ σ)
  | or_left _ _ ih₁ ih₂ => intro σ; exact .or_left (ih₁ σ) (ih₂ σ)
  | box_mono _ ih => intro σ; exact .box_mono (ih σ)
  | dia_mono _ ih => intro σ; exact .dia_mono (ih σ)
  | rhd_anti _ ih => intro σ; exact .rhd_anti (ih σ)

/-- If `Ax` is closed under simultaneous substitutions, then `Derives Ax` is closed under
simultaneous substitution `Formula.substAll`. -/
theorem Derives.substAll_of_closed {PropVar : Type u}
    {Ax : Set (Formula PropVar × Formula PropVar)}
    (hclosed : ∀ ⦃φ ψ⦄ (τ : PropVar → Formula PropVar),
      (φ, ψ) ∈ Ax → (φ.substAll τ, ψ.substAll τ) ∈ Ax)
    {φ ψ : Formula PropVar} (h : Derives Ax φ ψ) (σ : PropVar → Formula PropVar) :
    Derives Ax (φ.substAll σ) (ψ.substAll σ) :=
  derives_substAll_forall hclosed h σ

/-- `DerivesExt S` is monotone in the extension schema set `S`. -/
theorem DerivesExt.mono {PropVar : Type u} {S₁ S₂ : Set ExtensionAxiom} (hsub : S₁ ⊆ S₂)
    {φ ψ : Formula PropVar} (h : DerivesExt S₁ φ ψ) : DerivesExt S₂ φ ψ :=
  Derives.mono (ExtensionAxiom.axioms_mono hsub) h

/-- `DerivesExt S` is closed under simultaneous formula substitution `Formula.substAll`. -/
theorem DerivesExt.substAll {PropVar : Type u} {S : Set ExtensionAxiom}
    {φ ψ : Formula PropVar} (h : DerivesExt S φ ψ) (σ : PropVar → Formula PropVar) :
    DerivesExt S (φ.substAll σ) (ψ.substAll σ) :=
  Derives.substAll_of_closed (fun _ _ τ hτ ↦ ExtensionAxiom.axioms_substAll_closed S τ hτ) h σ

end Papers.arxiv_2401_10143
